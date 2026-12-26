import ModuleClassAssembly
import FoundationSamples

/- Parse the refinement on the entry's layout tokens. Only the caller's
   goal changes for class checking. All sibling declarations, imports,
   opens and the entry's class and instance blocks stay in place. -/
namespace No.RefineSource
open EventText
open ModuleAssembly (Scope bind resolve qualifier)
open ModuleClassAssembly (Assembly State install finish assemble)
open Explicit (Raw)
open Foundation (Samples)
set_option autoImplicit false

inductive Expr where
  | name (s : String)
  | app (f x : Expr)
  | linear (a b : Expr)
  | lam (x : String) (body : Expr)
  | both (left right : Expr)

private def identifier (s : String) :=
  match s.splitOn "::" with
  | [x] => LFSyntax.identifier x
  | [m,x] => LFSyntax.identifier m && LFSyntax.constantName x
  | _ => false

private def product (prev : Option Expr) (term : Expr) : Expr :=
  match prev with
  | none => term
  | some left => .both left term

-- Application binds tighter than &, which folds to the left before
-- the linear arrow. A lambda binds to the end of its group.
def expression : Nat → List String → Option (Expr × List String)
  | 0,_ => none
  | n+1,ts => do
    if let x :: "=>" :: rest := ← LFSyntax.lambdaBody ts then
      guard (LFSyntax.identifier x)
      let (body,tail) ← expression n rest
      return (.lam x body,tail)
    let operand : List String → Option (Expr × List String) := fun
      | "(" :: rest => do
        let (term,")" :: tail) ← expression n rest | failure
        return (term,tail)
      | x :: rest => do
        guard (identifier x)
        return (.name x,rest)
      | [] => none
    let (head,rest) ← operand ts
    let mut term := head
    let mut tail := rest
    let mut prev := none
    let mut arity := 0
    -- Each continuing step consumes at least one token. The first
    -- operand accounts for the final stop, as for a bare name.
    for _ in ts do
      match tail with
      | ")" :: _ | ";" :: _ | [] => return (product prev term,tail)
      | "-o" :: more =>
        let (result,left) ← expression n more
        return (.linear (product prev term) result,left)
      | "&" :: more =>
        let (next,after) ← operand more
        prev := some (product prev term)
        term := next
        tail := after
        arity := 0
      | _ =>
        guard (arity < 255)
        let (arg,more) ← operand tail
        term := .app term arg
        arity := arity+1
        tail := more
    failure

def equation (f t x y : String) : Expr :=
  .app (.app (.app (.name "eq") (.name t)) (.app (.name f) (.name x))) (.name y)

def refinement (a b f : String) (predicate : Expr) : Expr :=
  .app (.app (.name "refine") (.linear (.name a) (.name b))) (.lam f predicate)

structure Claim where
  members : List String
  name : String
  domain : String
  codomain : String
  binder : String
  predicate : Expr
  body : List String
  parsed : expression 257 body =
    some (refinement domain codomain binder predicate,[";"])

def Claim.tokens (p : Claim) :=
  ["%use","foundation",";"] ++ p.members ++ ["%synth",p.name,":"] ++ p.body

def Claim.lower (p : Claim) (src : ModuleSource.Source) : ModuleSource.Source :=
  { src with entry := { src.entry with tokens := p.members ++
    ["%synth",p.name,":",p.domain,"-o",p.codomain,";"] } }

private def parse (tokens : List String) : Option Claim := do
  let "%use" :: "foundation" :: ";" :: rest := tokens | failure
  let (members,"%synth" :: name :: ":" :: body) := rest.span (· != "%synth") | failure
  let ⟨(term,[";"]),ok⟩ ← (expression 257 body).attach | failure
  match term with
  | .app (.app (.name "refine") (.linear (.name a) (.name b))) (.lam f pred) =>
    return ⟨members,name,a,b,f,pred,body,ok⟩
  | _ => failure

abbrev Claim.fresh (p : Claim) : Prop :=
  LFSyntax.identifier p.binder = true ∧ p.binder ∉ "_" :: Foundation.reserved

-- Refinements and ordinary equalities use the same public library.
abbrev LibraryNames (src : ModuleSource.Source) (members : List String) (name : String)
    (s : Scope) (visible : List String) : Prop :=
  "%use" ∉ members ∧ (∀ u ∈ src.files, "%use" ∉ u.tokens) ∧
    ∀ n ∈ Foundation.reserved, n ∉ name :: visible ∧ n ∉ s.2.map Prod.snd

abbrev Library (src : ModuleSource.Source) (members : List String) (name : String)
    (s : Scope) (a : Assembly) : Prop :=
  LibraryNames src members name s a.visible

abbrev Authority (src : ModuleSource.Source) (p : Claim) (s : Scope) (a : Assembly) : Prop :=
  Library src p.members p.name s a

structure Goal (src : ModuleSource.Source) where
  claim : Claim
  written : src.entry.tokens = claim.tokens
  fresh : claim.fresh
  caller : ModuleSource.Source
  lowered : caller = claim.lower src
  assembly : Assembly
  assembled : assemble caller = some assembly
  state : State
  loaded : src.files.foldlM install {} = some state
  scope : Scope
  bound : bind state.exports src.entry = some scope
  authority : Authority src claim scope assembly
  atom : Nat
  data : DataBlock
  declared : data ∈ assembly.probe.header.data
  head : data.head = .atom atom
  simple : data.params = []
  nullary : ∀ ctor ∈ data.ctors, ctor.2 = .atom atom
  named : assembly.probe.header.atoms[atom]? = some data.name
  goalName : assembly.probe.header.name = claim.name
  goal : assembly.probe.header.target = .arr false .one (.atom atom) (.atom atom)
  types : ∀ t ∈ [claim.domain,claim.codomain],
    resolve scope (qualifier src.entry) t = some data.name
  visible : data.name ∈ assembly.visible

variable {src : ModuleSource.Source}

-- Preserve both the spelling and the resolved object for each occurrence.
-- The same binder and carrier are shared by every leaf.
structure Endpoint (g : Goal src) (written name : String) (i : Nat) : Prop where
  resolved : resolve g.scope (qualifier src.entry) written = some name
  visible : name ∈ g.assembly.visible
  ctor : g.data.ctors[i]? = some (name,.atom g.atom)

inductive Observed (g : Goal src) : Expr → Samples Nat → Prop where
  | leaf {t x y a b : String} {i j : Nat} :
      g.claim.binder ∉ [t,x,y] →
      resolve g.scope (qualifier src.entry) t = some g.data.name →
      Endpoint g x a i → Endpoint g y b j →
      Observed g (equation g.claim.binder t x y) (.leaf i j)
  | both {l r : Expr} {s t : Samples Nat} :
      Observed g l s → Observed g r t → Observed g (.both l r) (.both s t)

structure Request (src : ModuleSource.Source) extends Goal src where
  samples : Samples Nat
  observations : Observed toGoal claim.predicate samples
  depth : samples.depth ≤ 256

def Request.color (q : Request src) : Raw := (Form.atom q.atom).dataRaw
def Request.keys (q : Request src) := q.samples.map fun i => objectKey (q.data.first+i)
def Request.points (q : Request src) := q.keys.map Raw.atom

theorem Request.imports (q : Request src) : q.caller.entry.imports = src.entry.imports := by
  rw [q.lowered]; rfl

theorem Request.files (q : Request src) : q.caller.files = src.files := by
  rw [q.lowered]; rfl

theorem Request.color_eq (q : Request src) : q.color = .atom q.data.family.id := by
  rw [Request.color,← q.head]
  exact q.data.checkedCase.1

theorem Request.action_eq (q : Request src) :
    q.assembly.probe.header.target.dataRaw = Foundation.action q.color := by
  rw [q.goal]; rfl

variable {g : Goal src} {e : Expr} {s : Samples Nat}

theorem Observed.endpoints (ok : Observed g e s) :
    ∀ p ∈ s.pairs, ∃ x y a b, Endpoint g x a p.1 ∧ Endpoint g y b p.2 := by
  induction ok with
  | leaf _ _ input output =>
    intro p h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,_,_,_,input,output⟩
  | both _ _ left right =>
    intro p h
    exact (List.mem_append.mp h).elim (left p) (right p)

theorem Request.bounds (q : Request src) :
    ∀ p ∈ q.samples.pairs, p.1 < q.data.ctors.length ∧ p.2 < q.data.ctors.length := by
  intro p h
  obtain ⟨_,_,_,_,x,y⟩ := q.observations.endpoints p h
  exact ⟨(List.getElem?_eq_some_iff.mp x.ctor).choose,
    (List.getElem?_eq_some_iff.mp y.ctor).choose⟩

theorem Request.slots (q : Request src) :
    ∀ p ∈ q.samples.pairs, ∃ x y,
      q.assembly.probe.header.objects[q.data.first+p.1]? = some (x,.atom q.atom) ∧
      q.assembly.probe.header.objects[q.data.first+p.2]? = some (y,.atom q.atom) := by
  intro p h
  obtain ⟨_,_,_,_,x,y⟩ := q.observations.endpoints p h
  have slots := q.assembly.probe.header.history.slots q.data q.declared
  exact ⟨_,_,slots.ctorAt x.ctor,slots.ctorAt y.ctor⟩

-- Build the two import indexes once. Reversing before insert gives
-- the same first-match rule as lexical lookup, even for shadowed names.
private def opens (xs : List (String × String)) : Std.HashMap String (String × String) :=
  xs.reverse.foldl (fun m p => m.insert p.2 p) ∅

private theorem opens_eq (xs : List (String × String)) (x : String) :
    (opens xs)[x]? = xs.find? (·.2 == x) := by
  induction xs with
  | nil => simp [opens]
  | cons p ps ih =>
    unfold opens at *
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Std.HashMap.getElem?_insert,ih,List.find?_cons]
    cases p.2 == x <;> simp

private def lookup (direct : Std.HashSet (String × String))
    (opened : Std.HashMap String (String × String)) (pre x : String) : Option String :=
  match x.splitOn "::" with
  | [m,n] => if (m,n) ∈ direct then some (ModuleAssembly.qualify (m,n)) else none
  | [_] =>
    if ["nat","int","add","mul"].contains x then some x else
    match opened[x]? with
    | some p => some (ModuleAssembly.qualify p)
    | none => some (pre ++ x)
  | _ => none

private theorem lookup_eq (s : Scope) (pre x : String) :
    lookup (Std.HashSet.ofList s.1) (opens s.2) pre x = resolve s pre x := by
  unfold lookup resolve
  simp only [Std.HashSet.mem_ofList,List.contains_iff_mem,opens_eq]
  generalize x.splitOn "::" = parts
  rcases parts with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl

-- Declaration checking and endpoint selection share this lexical
-- index. Keep the concrete positions in the original enum, including
-- when input and output constructors come from different declarations.
structure Access (src : ModuleSource.Source) (scope : Scope) (visible : List String) where
  find : String → Option String
  admits : String → Bool
  resolved : ∀ x, find x = resolve scope (qualifier src.entry) x
  allowed : ∀ x, admits x = true ↔ x ∈ visible

def access (src : ModuleSource.Source) (scope : Scope) (visible : List String) :
    Access src scope visible :=
  let names := Std.HashSet.ofList visible
  ⟨lookup (Std.HashSet.ofList scope.1) (opens scope.2) (qualifier src.entry),
    names.contains,lookup_eq _ _,by simp [names,Std.HashSet.contains_ofList]⟩

structure Positions (d : DataBlock) where
  position : Std.HashMap String Nat
  ctor : Nat → Option (String × Form)
  atIndex : ∀ j, ctor j = d.ctors[j]?

def positions (d : DataBlock) : Positions d :=
  let table := d.ctors.toArray
  ⟨Std.HashMap.ofList (d.ctors.zipIdx.map fun (c,i) => (c.1,i)),
    fun j => table[j]?,by simp [table]⟩

def Access.endpoint {scope visible d} (idx : Access src scope visible)
    (table : Positions d) (k : Nat) (x : String) :
    Option {i : Nat // ∃ name, resolve scope (qualifier src.entry) x = some name ∧
      name ∈ visible ∧ d.ctors[i]? = some (name,.atom k)} := do
  let ⟨a,hit⟩ ← (idx.find x).attach
  let i ← table.position[a]?
  if ok : idx.admits a = true ∧ table.ctor i = some (a,.atom k) then
    return ⟨i,a,(idx.resolved x).symm.trans hit,(idx.allowed a).mp ok.1,
      (table.atIndex i).symm.trans ok.2⟩
  failure

-- Each node visits just its immediate children. Only a leaf's
-- endpoint witnesses depend on the two types and the declaration table.
def observations {P : Expr → Samples Nat → Prop} (binder : String)
    (leaf : ∀ t x y, binder ∉ [t,x,y] →
      Option {p : Nat × Nat // P (equation binder t x y) (.leaf p.1 p.2)})
    (both : ∀ {l r a b}, P l a → P r b → P (.both l r) (.both a b)) :
    (depth : Nat) → (term : Expr) → Option {s : Samples Nat // P term s ∧ s.depth ≤ depth}
  | 0,_ => none
  | n+1,.both l r => do
    let ⟨a,ha⟩ ← observations binder leaf both n l
    let ⟨b,hb⟩ ← observations binder leaf both n r
    return ⟨.both a b,both ha.1 hb.1,Nat.succ_le_succ (Nat.max_le.mpr ⟨ha.2,hb.2⟩)⟩
  | n+1,.app (.app (.app (.name "eq") (.name t)) (.app (.name f) (.name x))) (.name y) => do
    if ok : f = binder ∧ binder ∉ [t,x,y] then
      let ⟨p,hit⟩ ← leaf t x y ok.2
      return ⟨.leaf p.1 p.2,ok.1.symm ▸ hit,Nat.succ_le_succ (Nat.zero_le n)⟩
    failure
  | _,_ => none

private def unaryObservations (g : Goal src) :=
  let idx := access src g.scope g.assembly.visible
  let table := positions g.data
  observations (P := Observed g) g.claim.binder (fun t x y fresh => do
    if carrier : idx.find t = some g.data.name then
      let ⟨i,hx⟩ ← idx.endpoint table g.atom x
      let ⟨j,hy⟩ ← idx.endpoint table g.atom y
      return ⟨(i,j),by
        obtain ⟨_,a,b,c⟩ := hx
        obtain ⟨_,u,v,w⟩ := hy
        exact .leaf fresh ((idx.resolved t).symm.trans carrier) ⟨a,b,c⟩ ⟨u,v,w⟩⟩
    failure) Observed.both

structure Draft (src : ModuleSource.Source) where
  claim : Claim
  written : src.entry.tokens = claim.tokens
  fresh : claim.fresh

def draft (src : ModuleSource.Source) : Option (Draft src) := do
  let p ← parse src.entry.tokens
  if ok : src.entry.tokens = p.tokens ∧ p.fresh then return ⟨p,ok.1,ok.2⟩
  failure

structure Frame (d : Draft src) where
  assembly : Assembly
  assembled : assemble (d.claim.lower src) = some assembly
  state : State
  loaded : src.files.foldlM install {} = some state
  scope : Scope
  bound : bind state.exports src.entry = some scope

def frame (d : Draft src) : Option (Frame d) := do
  let ⟨st,loaded⟩ ← (src.files.foldlM install ({} : State)).attach
  let ⟨s,bound⟩ ← (bind st.exports src.entry).attach
  let ⟨a,done⟩ ← (finish st (d.claim.lower src).entry).attach
  have assembled : assemble (d.claim.lower src) = some a := by
    simp only [assemble,Claim.lower,loaded,Option.bind_eq_bind,Option.bind_some]
    exact done
  return ⟨a,assembled,st,loaded,s,bound⟩

def Frame.request {d : Draft src} (fr : Frame d) : Option (Request src) := do
  let p := d.claim
  let s := fr.scope
  let a := fr.assembly
  if auth : Authority src p s a then
    let h := a.probe.header
    let find := resolve s (qualifier src.entry)
    let name ← find p.domain
    let i ← h.atoms.idxOf? name
    let ⟨d',member⟩ ← (h.data.find? (·.name == name)).attach
    if valid : d'.head = .atom i ∧ d'.params = [] ∧ (∀ c ∈ d'.ctors, c.2 = .atom i) ∧
        h.atoms[i]? = some d'.name ∧ h.name = p.name ∧
        h.target = .arr false .one (.atom i) (.atom i) then
      if names : (∀ t ∈ [p.domain,p.codomain], find t = some d'.name) ∧
          d'.name ∈ a.visible then
        let g : Goal src := {
          claim := p, written := d.written, fresh := d.fresh, caller := p.lower src, lowered := rfl,
          assembly := a, assembled := fr.assembled, state := fr.state, loaded := fr.loaded, scope := s,
          bound := fr.bound, authority := auth, atom := i, data := d',
          declared := List.mem_of_find?_eq_some member, head := valid.1
          simple := valid.2.1, nullary := valid.2.2.1, named := valid.2.2.2.1
          goalName := valid.2.2.2.2.1, goal := valid.2.2.2.2.2
          types := names.1, visible := names.2 }
        let ⟨samples,proof⟩ ← unaryObservations g 256 p.predicate
        return ⟨g,samples,proof.1,proof.2⟩
  failure

def read (src : ModuleSource.Source) : Option (Request src) := do
  let d ← draft src
  (← frame d).request

-- Select by the parsed source, before inspecting the proposed proof.
def hasClaim (src : ModuleSource.Source) := (parse src.entry.tokens).isSome

theorem hasClaim_of_read {q : Request src} (ok : read src = some q) : hasClaim src := by
  obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,yes,_⟩ := Option.bind_eq_some_iff.mp hit
  exact Option.isSome_iff_exists.mpr ⟨_,yes⟩

#print axioms hasClaim_of_read

-- Pair the written equations and the resolved coordinates in source
-- order, retaining repeated occurrences. The stronger tree correspondence
-- is carried by Request.observations itself.
def Expr.leaves : Expr → List Expr
  | .both l r => l.leaves ++ r.leaves
  | term => [term]

def Goal.Located (a : Goal src) (term : Expr) (pair : Nat × Nat) : Prop :=
  let allowed := ModuleAssembly.Allowed a.state.exports src.entry
  let h := a.assembly.probe.header
  ∃ t x y start finish, term = equation a.claim.binder t x y ∧
    a.claim.binder ∉ [t,x,y] ∧ allowed t a.data.name ∧
    allowed x start ∧ allowed y finish ∧
    ModuleClassAssembly.Visible a.caller start ∧ ModuleClassAssembly.Visible a.caller finish ∧
    h.objects[a.data.first+pair.1]? = some (start,.atom a.atom) ∧
    h.objects[a.data.first+pair.2]? = some (finish,.atom a.atom)

theorem Observed.aligned (ok : Observed g e s) :
    e.leaves.length = s.pairs.length ∧
    ∀ z ∈ e.leaves.zip s.pairs, g.Located z.1 z.2 := by
  induction ok with
  | leaf fresh ty input output =>
    refine ⟨rfl,?_⟩
    intro z hit
    obtain rfl := List.mem_singleton.mp hit
    have slots := g.assembly.probe.header.history.slots g.data g.declared
    exact ⟨_,_,_,_,_,rfl,fresh,ModuleAssembly.resolved g.bound ty,
      ModuleAssembly.resolved g.bound input.resolved,
      ModuleAssembly.resolved g.bound output.resolved,
      ModuleClassAssembly.assembled g.assembled _ input.visible,
      ModuleClassAssembly.assembled g.assembled _ output.visible,
      slots.ctorAt input.ctor,slots.ctorAt output.ctor⟩
  | both _ _ left right =>
    simp only [Expr.leaves,Samples.pairs,List.zip_append left.1,List.length_append,
      left.1,right.1]
    exact ⟨trivial,fun z hit => (List.mem_append.mp hit).elim (left.2 z) (right.2 z)⟩

theorem Request.origin (q : Request src) :
    let allowed := ModuleAssembly.Allowed q.state.exports src.entry
    (∀ t ∈ [q.claim.domain,q.claim.codomain], allowed t q.data.name) ∧
    ModuleClassAssembly.Visible q.caller q.data.name ∧
    q.claim.predicate.leaves.length = q.samples.pairs.length ∧
    ∀ z ∈ q.claim.predicate.leaves.zip q.samples.pairs, q.toGoal.Located z.1 z.2 :=
  ⟨fun t hit => ModuleAssembly.resolved q.bound (q.types t hit),
    ModuleClassAssembly.assembled q.assembled _ q.visible,q.observations.aligned⟩


-- One visit per fork or equation, including duplicates. At each leaf
-- all lookups use the same index. No constructor list is rescanned.
def Expr.visits : Expr → Nat
  | .both l r => l.visits + r.visits + 1
  | _ => 1

theorem Observed.visits (ok : Observed g e s) :
    e.visits + 1 = 2 * s.count := by
  induction ok with
  | leaf => rfl
  | both _ _ left right =>
    simp only [Expr.visits,Samples.count]
    omega

-- Parenthesizing applications preserves the resolved carrier. Product
-- grouping and repeated occurrences are part of the public request.
#guard Id.run do
  let code := "%use foundation\n%data lamp : type where\n  on : lamp\n  off : lamp\n" ++
    "%class switch a where\n  flip : a -o a\n%instance switch lamp where\n  flip x = x\n" ++
    "%synth test : "
  let endpoints := fun body => do
    let entry ← (ModuleSource.parse none (code ++ body)).toOption
    let q ← read ⟨[],entry⟩
    return q.samples
  let plain := fun p => endpoints ("refine (lamp -o lamp) (f => " ++ p ++ ")")
  let grouped := "(refine ((lamp) -o lamp)) ((g => ((eq lamp) ((g) on) (off))))"
  let x := "eq lamp (f on) off"
  let y := "eq lamp (f off) on"
  let a : Samples Nat := .leaf 0 1
  let b : Samples Nat := .leaf 1 0
  return plain x == some a && endpoints grouped == some a &&
    plain (x ++ " & " ++ y ++ " & " ++ x) == some (.both (.both a b) a) &&
    plain (x ++ " & (" ++ y ++ " & " ++ x ++ ")") == some (.both a (.both b a)) &&
    (plain (x ++ " & eq lamp (flip on) off")).isNone &&
    (plain (x ++ " & eq lamp (f off) f")).isNone &&
    (plain (x ++ " & eq nat (f off) on")).isNone &&
    (endpoints "refine (lamp -o lamp) (on => eq lamp (on on) off)").isNone

#print axioms read
#print axioms Request.origin
#print axioms Observed.visits
#print axioms Request.slots
#print axioms Request.bounds
#print axioms Request.color_eq
#print axioms Request.action_eq

end No.RefineSource
