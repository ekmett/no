import OpenLawChecks
import RefinementSignature
import RawPreflight

/- A single supplied proof between ordinary type declarations and open
   equalities. Each family equation is read before adding its own name.
   The source also supplies the complete telescopes of the later proofs. -/
namespace No.OpenLaw
set_option autoImplicit false
open EventText hiding Signature
open Explicit (Raw)
open Eliminators (Signature Telescope products)

-- Types and families use the ordinary key spaces. There are no object
-- postulates. The first object is available only in the continuation.
def callerKey := objectKey 0
def keys : Foundation.Keys := ⟨objectKey 1, objectKey 2, objectKey 3, objectKey 4⟩

inductive Object : Signature → Raw → Prop where
  | leaf {σ : Signature} {a u} : σ.check .universe a = some u → Object σ a
  | pi {σ : Signature} {q a b} : Object σ a → Object {σ with locals := (q,a) :: σ.locals} b →
      Object σ (.pi q a b)
  | both {σ : Signature} {a b} : Object σ a → Object σ b → Object σ (.both a b)

private def object (σ : Signature) : (t : Raw) → Option (PLift (Object σ t))
  | .pi q a b => do
    let l ← object σ a
    let r ← object {σ with locals := (q,a) :: σ.locals} b
    return ⟨.pi l.down r.down⟩
  | .both a b => do return ⟨.both (← object σ a).down (← object σ b).down⟩
  | t => do
    let ⟨_,typed⟩ ← (σ.check .universe t).attach
    return ⟨.leaf typed⟩

private abbrev Context := List (String × Bool)

private def fresh (seen : Std.HashSet String) (name : String) :=
  LFSyntax.constantName name && !seen.contains name && seen.size < 4096

private def names (xs : List String) :=
  xs.length ≤ 256 && xs.all (fun x => LFSyntax.identifier x && x != "_") && xs.Nodup

private def lambdas (arity : Nat) (body : List String) : Option (List String × List String) := do
  if arity = 0 then return ([],body)
  let (xs,"=>" :: rest) := (← LFSyntax.lambdaBody body).span LFSyntax.identifier | failure
  guard (xs.length = arity && names xs)
  return (xs,rest)

def prior (h : Header) : Signature :=
  ⟨Foundation.initial.env,Foundation.symbols h keys,[],0⟩

-- Check dimensions before projecting away visibility. The term
-- reader accepts explicit operands throughout the telescope.
def readForm (h : Header) (locals : List (String × Bool)) (input : List String) :
    Option (Form × List String) := do
  let (t,tail) ← openForm h locals input
  let _ ← remaining 256 t 32768
  guard (!((Subject.visibility t).contains "implicit"))
  return (t,tail)

structure Alias where
  name : String
  key : Nat
  arity : Nat
  value : Form
  written : ∃ h, ∃ xs : List String, ∃ input tail, xs.length = arity ∧
    readForm h (xs.reverse.map (·,true)) input = some (value,";" :: tail) ∧
    Object {prior h with locals := List.replicate arity (.many,.nat)} value.dataRaw

def Alias.body (a : Alias) := closeLams a.arity a.value.dataRaw
def Alias.binding (a : Alias) := (a.name,a.body,Subject.visibility a.value)

structure Layout where
  header : Header
  aliases : List Alias
  seen : Std.HashSet String
  remaining : Nat
  formed : Object (prior header) header.target.dataRaw

-- Keep the exact equation at the declaring name. Its kind fixes
-- how many names to resolve, including a lambda after the equals sign.
private def definition (name : String) (arity : Nat) (rest : List String) :
    Option (Option (List String × List String) × List String) := do
  if let "=" :: body := rest then
    let (xs,body) ← lambdas arity body
    return (some (xs,body),[])
  let ";" :: after := rest | failure
  if let n :: tail := after then
    if n = name then
      let (xs,"=" :: body) := tail.span LFSyntax.identifier | failure
      guard (names xs)
      return (some (xs,body),[])
  return (none,after)

private def declarations (tokens : List String) : Option (Layout × List String) := do
  let mut seen := Std.HashSet.ofList Foundation.reserved
  let mut sig : SignaturePrefix := {}
  let mut aliases := []
  let mut rest := tokens
  for _ in [:4096] do
    let name :: ":" :: fields := rest | break
    guard (fresh seen name)
    seen := seen.insert name
    let mut args := fields
    let mut arity := 0
    for _ in [:256] do
      let "nat" :: "->" :: next := args | break
      args := next
      arity := arity + 1
    let "type" :: endTy := args | failure
    let (body,after) ← definition name arity endTy
    guard (arity < 256 ∧ arity + 1 ≤ sig.budget)
    let mut left := sig.budget - (arity + 1)
    rest := after
    let key := if arity = 0 then 3*sig.atoms.length else 3*sig.families.length+1
    if let some (xs,rhs) := body then
      let some len := (if eq : xs.length = arity then some (PLift.up eq) else none) | failure
      let scope := xs.reverse.map (·,true)
      let h := sig.header name (.atom 0)
      let ⟨(ty,";" :: tail),hit⟩ ← (readForm h scope rhs).attach | failure
      left ← CoreReduct.visit (closeLams arity ty.dataRaw) left
      let ⟨valid⟩ ← object {prior h with locals := List.replicate arity (.many,.nat)} ty.dataRaw
      let a : Alias := ⟨name,key,arity,ty,h,xs,rhs,tail,len.down,hit,valid⟩
      aliases := a :: aliases
      rest := tail
    sig := if arity = 0 then {sig with atoms := name :: sig.atoms,budget := left}
      else {sig with families := (name,List.replicate arity .nat) :: sig.families,budget := left}
  let "%synth" :: name :: ":" :: fields := rest | failure
  guard (fresh seen name)
  let (target,";" :: laws) ← readForm (sig.header name (.atom 0)) [] fields | failure
  let left ← CoreReduct.visit target.dataRaw sig.budget
  let h := sig.header name target
  let ⟨valid⟩ ← object (prior h) target.dataRaw
  return (⟨h,aliases.reverse,seen.insert name,left,valid⟩,laws)

-- A projection takes one atom. Juxtaposition outside it applies the
-- selected function. Only locals and the supplied caller are in scope.
private def atom (caller : String) (locals : List String)
    (nested : List String → Option (Raw × List String)) (ts : List String) :
    Option (Raw × List String) := do
  let (ops,rest) := ts.span fun x => x == "fst" || x == "snd"
  guard (ops.length ≤ 256)
  let (x,tail) ← match rest with
    | "(" :: body => do
      let (x,")" :: tail) ← nested body | failure
      pure (x,tail)
    | name :: tail => do
      if let some i := locals.idxOf? name then pure (Raw.var i,tail)
      else
        guard (name = caller)
        pure (Raw.atom callerKey,tail)
    | _ => failure
  return (ops.foldr (fun op t => .proj (op == "fst") t) x,tail)

private def term (caller : String) (locals : List String) :
    Nat → List String → Option (Raw × List String)
  | 0,_ => none
  | n+1,ts => do
    let next := atom caller locals (term caller locals n)
    let (x,xs) ← next ts
    let mut t := x
    let mut tail := xs
    for _ in [:255] do
      if tail.head? == some ")" then break
      let (y,ys) ← next tail
      t := .app t y
      tail := ys
    return (t,tail)

private def operand (caller : String) (locals : List String) :=
  atom caller locals (term caller locals 255)

private def carrier (h : Header) (scope : Context) (input : List String) :
    Option (Raw × List String) := do
  let (f,tail) ← readForm h scope input
  guard (input.head? == some "(" || match f with | .atom _ => true | _ => false)
  return (f.dataRaw,tail)

structure Claim where
  name : String
  bs : Telescope
  carrier : Raw
  lhs : Raw
  rhs : Raw
  witness : Raw

def Claim.equation (c : Claim) (domains : Telescope) : Equation :=
  ⟨c.bs,domains,c.carrier,c.lhs,c.rhs,c.witness⟩

private def readClaim (h : Header) (name : String) (fields : List String)
    (budget : Nat) : Option (Claim × Nat × List String) := do
  let mut bs : Telescope := []
  let mut locals : Context := []
  let mut tail := fields
  let mut left := budget
  for _ in [:256] do
    tail ← LFSyntax.telescope tail
    let some (stop,q,xs,more) := LFSyntax.namedBinder tail | break
    guard (q == .zero && names xs && locals.length + xs.length ≤ 256)
    let (domain,rest) ← readForm h locals more
    tail ← LFSyntax.binderTail stop rest
    let raw := domain.dataRaw
    let _ ← object {prior h with locals := bs} raw
    for (x,i) in xs.zipIdx do
      let d := if i = 0 then raw else Eliminators.lift i 0 raw
      left ← CoreReduct.visit d left
      bs := (q,d) :: bs
      locals := (x,domain == .atom 0) :: locals
  let "eq" :: body := tail | failure
  let args := locals.map Prod.fst
  guard ("eq" ∉ args)
  let (a,more) ← carrier h locals body
  let (lhs,more) ← operand h.name args more
  let (rhs,"=" :: proof) ← operand h.name args more | failure
  let (vars,"refl" :: proof) ← lambdas bs.length proof | failure
  guard ("refl" ∉ vars)
  let scope := vars.reverse.zip (locals.map Prod.snd)
  let (ty,more) ← carrier h scope proof
  guard (a = ty)
  let (witness,";" :: rest) ← operand h.name vars.reverse more | failure
  left ← CoreReduct.visit (products bs.reverse (Foundation.equal keys a lhs rhs)) left
  left ← CoreReduct.visit (closeLams bs.length (Foundation.witness keys a witness)) left
  return (⟨name,bs.reverse,a,lhs,rhs,witness⟩,left,rest)

structure Request where
  layout : Layout
  claims : List Claim

def parse (src : ModuleSource.Source) : Option Request := do
  guard (src.files = [] ∧ src.entry.imports = [] ∧ src.entry.opens = [] ∧ src.entry.owner = none)
  let "%use" :: "foundation" :: ";" :: fields := src.entry.tokens | failure
  let (layout,tail) ← declarations fields
  guard (!tail.isEmpty)
  let mut seen := layout.seen
  let mut rest := tail
  let mut left := layout.remaining
  let mut claims := []
  for _ in [:4096] do
    if rest.isEmpty then break
    let name :: ":" :: fields := rest | failure
    guard (fresh seen name)
    seen := seen.insert name
    let (law,budget,more) ← readClaim layout.header name fields left
    claims := law :: claims
    rest := more
    left := budget
  guard rest.isEmpty
  return (⟨layout,claims.reverse⟩)

#print axioms parse
end No.OpenLaw
