import EventText
import IndexTyping
import UseCount

/- Decode dependent applications against the source. Graph indices use
   the mixed telescope. An index argument is read only in a natural slot,
   and a proof variable only in an object slot. -/
namespace No.IndexEvents
open Index EventText
open Kernel (Grade)
open CheckEvents (Row UsesList)

abbrev Roles := List Kind

def readIx (ks : Roles) : Ix → Option Ix
  | .lit n => some (.lit n)
  | .var i => do
    guard (ks[i]? = some .index)
    return .var ((ks.take i).count .index)
  | _ => none

def atom : Nat → Ty
  | 0 => .base .nat
  | n+1 => .base (.atom (n+1))

-- Seeing an actual natural domain decides whether an application
-- substitutes an index. A proof binder never shifts the index stack.
def readTy (ks : Roles) : Form → Option Ty
  | .atom i => some (atom i)
  | .fiber p x => return .pred p (← readIx ks x)
  | .implicitNat b => return .pi .zero (← readTy (.index::ks) b)
  | .arr _ q (.atom 0) b => return .pi q (← readTy (.index::ks) b)
  | .arr _ q a b => do
    guard (q ≠ .zero)
    return .arr q (← readTy ks a) (← readTy (.proof::ks) b)
  | .both a b => return .both (← readTy ks a) (← readTy ks b)
  | _ => none

structure Statement where
  graph : Graph
  globals : List Ty
  goal : Ty

def statement (s : Header) (dag : String) : Option Statement := do
  guard s.indexed
  let globals ← s.objects.mapM fun obj => readTy [] obj.2
  let goal ← readTy [] s.target
  return ⟨← readGraph s dag,globals,goal⟩

def argument (g : Graph) (ks : Roles) (id : Nat) := (g.index id).bind (readIx ks)

inductive Reads (g : Graph) : Roles → Nat → Proof → Prop where
  | var : g.code k = some (.var i) → d[i]? = some .proof →
      Reads g d k (.localVar ((d.take i).count .proof))
  | global : g.code k = some (.global i) → Reads g d k (.localVar (d.count .proof+i))
  | lam : g.code k = some (.lam i) → Reads g (.proof::d) i t → Reads g d k (.lam q t)
  | intro : g.code k = some (.lam i) → Reads g (.index::d) i t → Reads g d k (.intro q t)
  | app : g.code k = some (.app i j) → Reads g d i f → Reads g d j x →
      Reads g d k (.app q a f x)
  | atNat : g.code k = some (.app i j) → Reads g d i f → argument g d j = some x →
      Reads g d k (.atNat q b f x)
  | pair : g.code k = some (.pair i j) → Reads g d i x → Reads g d j y →
      Reads g d k (.pair x y)
  | fst : g.code k = some (.proj true i) → Reads g d i p → Reads g d k (.fst b p)
  | snd : g.code k = some (.proj false i) → Reads g d i p → Reads g d k (.snd a p)

private structure Fragment (g : Graph) (ks : Roles) (id : Nat) where
  ty : Ty
  term : Proof
  source : Reads g ks id term

private def annotate (g : Graph) : Nat → (ks : Roles) → List Ty → (id : Nat) → Option Ty →
    Option (Fragment g ks id)
  | 0,_,_,_,_ => none
  | fuel+1,ks,Γ,id,expected => do
    match h : g.code id with
    | some (.var i) =>
      if hit : ks[i]? = some .proof then
        let j := (ks.take i).count .proof
        return ⟨← Γ[j]?, .localVar j, .var h hit⟩
      else failure
    | some (.global i) =>
      let j := ks.count .proof+i
      return ⟨← Γ[j]?, .localVar j, .global h⟩
    | some (.lam i) =>
      match expected with
      | some (.arr q a b) =>
        let t ← annotate g fuel (.proof::ks) (a::Γ) i (some b)
        return ⟨.arr q a b, .lam q t.term, .lam h t.source⟩
      | some (.pi q b) =>
        let t ← annotate g fuel (.index::ks) (Γ.map weaken) i (some b)
        return ⟨.pi q b, .intro q t.term, .intro h t.source⟩
      | _ => failure
    | some (.app i j) =>
      let f ← annotate g fuel ks Γ i none
      match f.ty with
      | .arr q a b =>
        let t ← annotate g fuel ks Γ j (some a)
        return ⟨b,.app q a f.term t.term,.app h f.source t.source⟩
      | .pi q b =>
        match hx : argument g ks j with
        | some x => return ⟨inst b x,.atNat q b f.term x,.atNat h f.source hx⟩
        | none => failure
      | _ => failure
    | some (.pair i j) =>
      let (l,r) := match expected with
        | some (.both a b) => (some a,some b)
        | _ => (none,none)
      let x ← annotate g fuel ks Γ i l
      let y ← annotate g fuel ks Γ j r
      return ⟨.both x.ty y.ty,.pair x.term y.term,.pair h x.source y.source⟩
    | some (.proj first i) =>
      let p ← annotate g fuel ks Γ i none
      let .both a b := p.ty | failure
      match first with
      | true => return ⟨a,.fst b p.term,.fst h p.source⟩
      | false => return ⟨b,.snd a p.term,.snd h p.source⟩
    | _ => failure

structure Program (s : Statement) where
  term : Proof
  source : Reads s.graph [] s.graph.root term
  fits : s.globals.all (Ty.fits 0) && s.goal.fits 0 && term.fits 0

def program (s : Statement) : Option (Program s) := do
  let t ← annotate s.graph 256 [] s.globals s.graph.root (some s.goal)
  if h : s.globals.all (Ty.fits 0) && s.goal.fits 0 && t.term.fits 0 then
    return ⟨t.term,t.source,h⟩
  else failure

def Program.flow {s} (p : Program s) := p.term.flow (Index.signature s.globals)
def Program.tags {s} (p : Program s) := IndexTyping.demand s.globals s.goal p.term ∅

theorem verified {s} (p : Program s) (tags : EventTyping.Agree p.tags)
    (used : Footprint.Uses p.flow Footprint.zero) : verify s.globals s.goal p.term = true := by
  obtain ⟨rest,run,len⟩ := Footprint.runs used (r:=[]) (fun _ => Nat.zero_le _)
  rw [List.length_eq_zero_iff.mp len] at run
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨p.fits,
    (IndexTyping.typed tags).1⟩,decide_eq_true run⟩

-- Replay decoded rows independently of the graph annotation pass. Each
-- immutable value is tagged by its sort. Index and proof bindings retain
-- distinct lexical addresses, but share one ordered list of linear keys.
private structure Binding where
  id : Nat
  grade : Grade
  ty : Option Ty
  deriving DecidableEq

private abbrev Scope := List Binding

private def extend (id : Nat) (q : Grade) (domain : Option Ty) (cs : Scope) :=
  ⟨id,q,domain⟩ :: (if domain.isNone then cs.map fun b => { b with ty := b.ty.map weaken }
    else cs)

private structure Result where
  code : Nat
  ty : Ty
  uses : UsesList

private inductive Entry where
  | ty (a : Ty)
  | ix (x : Ix)
  | bind (cs : Scope)
  | usage (xs : UsesList)
  | merged
  | arg (cs : Scope) (code : Nat) (q : Grade) (x : Ix) (uses : UsesList)
  | term (cs : Scope) (out : Result)

private abbrev Table := Array Entry

private def get (db : Table) : Nat → Option Entry
  | 0 => none
  | i+1 => db[i]?

private def typeAt (db : Table) (i : Nat) : Option Ty := do
  let .ty a ← get db i | failure
  return a

private def ixAt (db : Table) (i : Nat) : Option Ix := do
  let .ix x ← get db i | failure
  return x

private def envAt (db : Table) (i : Nat) : Option Scope := do
  if i = 0 then return []
  let .bind cs ← get db i | failure
  return cs

private def useAt (db : Table) (i : Nat) : Option UsesList := do
  if i = 0 then return []
  let .usage xs ← get db i | failure
  return xs

private def termAt (db : Table) (cs : Scope) (i : Nat) : Option Result := do
  let .term d out ← get db i | failure
  guard (d = cs)
  return out

private def grade : Nat → Option Grade
  | 0 => some .zero
  | 1 => some .one
  | 2 => some .many
  | _ => none

private def save (db : Table) (r : Row) (cs : Scope) (a : Ty) (uses : UsesList) :
    Option Entry := do
  guard ((← typeAt db r.ty) = a ∧ (← useAt db r.uses) = uses)
  return .term cs ⟨r.code,a,uses⟩

private def argRow (g : Graph) (db : Table) (r : Row) (cs : Scope) : Option Entry := do
  let q ← grade r.ty
  let x ← ixAt db r.left
  let uses ← useAt db r.uses
  match ← g.index r.code with
  | .lit n => guard (x = .lit n ∧ r.right = 0 ∧ uses = [])
  | .var i =>
    let b ← cs[i]?
    guard (b.ty = none ∧ r.right = b.id)
    guard (x = .var ((cs.take i).countP fun u => u.ty.isNone))
    -- Erasure permits an in-scope index even if it is not available
    -- in live computation. Unrestricted arguments must have empty use.
    match q,b.grade with
    | .zero,_ | _,.many => guard (uses = [])
    | .one,.one => guard (uses = [b.id])
    | _,_ => failure
  | _ => failure
  return .arg cs r.code q x uses

private def abstractRow (s : Statement) (db : Table) (r : Row) (cs : Scope) :
    Option Entry := do
  let a ← typeAt db r.ty
  let (q,dom,b) ← match r.rule,a with
    | .lam,.arr q d b => some (q,some d,b)
    | .nintro,.pi q b => some (q,none,b)
    | _,_ => none
  let inner := extend r.left q dom cs
  guard ((← envAt db r.left) = inner)
  let body ← termAt db inner r.right
  guard (s.graph.code r.code = some (.lam body.code) ∧ body.ty = b)
  if q = .one then
    let head :: tail := body.uses | failure
    guard (head = r.left)
    save db r cs a tail
  else save db r cs a body.uses

private def step (s : Statement) (db : Table) (r : Row) : Option Entry := do
  let g := s.graph
  let cs ← envAt db r.env
  match r.rule with
  | .atom =>
    let .atom i ← g.atom r.code | failure
    return .ty (atom i)
  | .nvar => return .ix (.var r.left)
  | .nlit =>
    let .lit n ← g.index r.code | failure
    return .ix (.lit n)
  | .fiber => return .ty (.pred (← g.family r.code) (← ixAt db r.left))
  | .npi => return .ty (.pi (← grade r.ty) (← typeAt db r.left))
  | .arrow =>
    let q ← grade r.ty
    let a ← typeAt db r.left
    guard (q ≠ .zero ∧ a ≠ .base .nat)
    return .ty (.arr q a (← typeAt db r.right))
  | .both => return .ty (.both (← typeAt db r.left) (← typeAt db r.right))
  | .bind =>
    let .arr q a _ ← typeAt db r.ty | failure
    guard (grade r.right = some q ∧ (← typeAt db r.left) = a)
    return .bind (extend (db.size+1) q (some a) cs)
  | .nbind =>
    let .pi q _ ← typeAt db r.ty | failure
    guard (grade r.right = some q)
    return .bind (extend (db.size+1) q none cs)
  | .use =>
    let b :: _ ← envAt db r.left | failure
    let xs ← useAt db r.right
    guard (b.grade = .one ∧ ∀ k ∈ xs, k < r.left)
    return .usage (r.left::xs)
  | .merge =>
    let x ← useAt db r.left
    let y ← useAt db r.right
    guard (CheckEvents.union x y = some (← useAt db r.uses))
    return .merged
  | .var =>
    let .var i ← g.code r.code | failure
    let b ← cs[i]?
    let some a := b.ty | failure
    guard (b.id = r.left ∧ b.grade ≠ .zero)
    save db r cs a (if b.grade = .one then [b.id] else [])
  | .global =>
    let .global i ← g.code r.code | failure
    save db r cs (← s.globals[i]?) []
  | .lam | .nintro => abstractRow s db r cs
  | .narg => argRow g db r cs
  | .app =>
    let f ← termAt db cs r.left
    let x ← termAt db cs r.right
    let .arr q a b := f.ty | failure
    guard (g.code r.code = some (.app f.code x.code) ∧ x.ty = a)
    guard (q = .one ∨ x.uses = [])
    save db r cs b (← CheckEvents.union f.uses x.uses)
  | .napp =>
    let f ← termAt db cs r.left
    let .pi q b := f.ty | failure
    let .arg d code p x uses ← get db r.right | failure
    guard (cs = d ∧ q = p ∧ g.code r.code = some (.app f.code code))
    save db r cs (inst b x) (← CheckEvents.union f.uses uses)
  | .pair =>
    let x ← termAt db cs r.left
    let y ← termAt db cs r.right
    guard (g.code r.code = some (.pair x.code y.code) ∧ x.uses = y.uses)
    save db r cs (.both x.ty y.ty) x.uses
  | .proj first =>
    let p ← termAt db cs r.left
    let .both a b := p.ty | failure
    guard (g.code r.code = some (.proj first p.code))
    save db r cs (if first then a else b) p.uses
  | _ => failure

private def collect (cs : Scope) (xs : UsesList) (double : Bool) (tail : List Nat) :=
  let ks := (cs.filter (·.grade == .one)).map Binding.id
  let w := xs.foldl (fun n id => n + 2 ^ ks.idxOf id) 0
  w :: xs.length :: (if double then (w+w)::tail else tail)

def witness (s : Statement) (rows : String) : Option (List Nat) := do
  let mut db : Table := #[]
  let mut inputs := []
  for r in ← indexRows rows do
    let e ← step s db r
    match e with
    | .arg cs _ _ _ xs => inputs := collect cs xs false inputs
    | .term cs out =>
      match r.rule,out.ty with
      | .lam,.arr .one .. | .nintro,.pi .one _ => inputs := collect cs out.uses true inputs
      | .lam,_ | .nintro,_ | .proj _,_ => pure ()
      | _,_ => inputs := collect cs out.uses false inputs
    | _ => pure ()
    db := db.push e
  let last ← termAt db [] db.size
  guard (last.code = s.graph.root ∧ last.ty = s.goal ∧ last.uses = [])
  return inputs

def validate (rows dag source : String) : Bool :=
  (do
    let s ← statement (← header source) dag
    let p ← program s
    let _ ← witness s rows
    pure (verify s.globals s.goal p.term)) == some true

theorem sound {rows dag source} (ok : validate rows dag source = true) :
    ∃ h s p, header source = some h ∧ statement h dag = some s ∧
      program s = some p ∧ (witness s rows).isSome ∧
      Reads s.graph [] s.graph.root p.term ∧ verify s.globals s.goal p.term = true := by
  simp [validate,Option.bind_eq_some_iff] at ok
  obtain ⟨h,src,s,stmt,p,built,⟨_,record⟩,checked⟩ := ok
  exact ⟨h,s,p,src,stmt,built,by simp [record],p.source,checked⟩

#print axioms verified
#print axioms sound
end No.IndexEvents
