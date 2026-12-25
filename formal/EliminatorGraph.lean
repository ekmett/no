import CaseConversion
import CoreText
import Quotient

/- The dependency graph is authenticated by checking the source and
   replaying the canonical evidence in Rust. Keep declaration addresses
   in the graph, including gaps occupied by ordinary syntax rows. -/
namespace No.Eliminators.Graph
open Explicit (Entry Raw node)

structure Declaration where
  ty : Raw
  body : Option Raw
  info : List String

structure Table where
  decls : Array (Option Declaration)
  names : Std.HashMap String Nat
  ctors : Std.HashMap Nat ((Nat × Raw) × Nat)
  unrelated : List Raw
  goal : Raw
  proof : Raw

private def constant (tag name : String) (ty : Raw) (info : List String)
    (slot : Nat) : Option Raw := do
  match name with
  | "nat" =>
    guard (tag = "const" ∧ info = [] ∧ ty = .universe)
    return .nat
  | "add" | "mul" =>
    guard (tag = "const" ∧ info = [] ∧ ty = .pi .one .nat (.pi .one .nat .nat))
    return if name == "add" then .add else .mul
  | _ => return .atom slot

def read (lines : List String) : Option Table := do
  let "NO-LF-1" :: body := lines | failure
  let footer :: rest := body.reverse | failure
  let ["bind",_,goal,proof] := footer.splitOn " " | failure
  let mut nodes : Array Entry := #[]
  let mut names : Std.HashMap String Nat := ∅
  let mut decls := #[]
  let mut ctors : Std.HashMap Nat ((Nat × Raw) × Nat) := ∅
  let mut unrelated := []
  for line in rest.reverse do
    let fields := line.splitOn " "
    let get := fun (s : String) => do return (← nodes[← s.toNat?]?).raw
    let mut decl := none
    let e ← match fields with
      | tag :: name :: ty :: info => do
        if tag == "const" || tag == "def" then
          let a ← get ty
          guard (!names.contains name)
          names := names.insert name nodes.size
          if tag == "def" then
            let [b] := info | failure
            let t ← get b
            decl := some (Declaration.mk a (some t) info)
            unrelated := a :: t :: unrelated
          else
            decl := some (Declaration.mk a none info)
            match info with
            | ["constructor",position,count] =>
              let i ← position.toNat?
              guard (!ctors.contains i)
              ctors := ctors.insert i ((nodes.size,a),← count.toNat?)
            | ["eliminator",_] => pure ()
            | ["class"] | ["lift"] => pure ()
            | [] => unrelated := a :: unrelated
            | _ => failure
          pure ⟨← constant tag name a info nodes.size,1,1⟩
        else
          let row := if tag == "implicit" || tag == "arrow" then "pi" :: fields.tail else fields
          node nodes [] (fun _ _ => none) row
      | _ => node nodes [] (fun _ _ => none) fields
    guard (nodes.size < 16384 && e.size ≤ 32768 && e.depth ≤ 256)
    nodes := nodes.push e
    decls := decls.push decl
  return ⟨decls,names,ctors,unrelated,(← nodes[← goal.toNat?]?).raw,(← nodes[← proof.toNat?]?).raw⟩

def Table.atSlot (g : Table) (i : Nat) := g.decls[i]?.join

def Table.named (g : Table) (name : String) : Option (Nat × Raw × List String) := do
  let i ← g.names[name]?
  let d ← g.atSlot i
  return (i,d.ty,d.info)

def Table.before (g : Table) (stop i : Nat) : Option Declaration :=
  if i < stop then g.atSlot i else none

def Table.marked (g : Table) (tag : String) :=
  (List.range g.decls.size).filter fun i =>
    (g.atSlot i).any fun d => d.body.isNone && d.info == [tag]

-- The comparison has exactly one foundation installation. Search the
-- entire graph for duplicates, then require both identities in scope.
def Table.installed (g : Table) (stop : Nat) : Option (Nat × Nat) := do
  let [l] := g.marked "lift" | failure
  let [c] := g.marked "class" | failure
  guard (l < stop ∧ c < stop)
  return (l,c)

theorem installed_iff {g : Table} {stop l c : Nat} :
    g.installed stop = some (l,c) ↔
      g.marked "lift" = [l] ∧ g.marked "class" = [c] ∧ l < stop ∧ c < stop := by
  unfold Table.installed
  split <;> simp_all
  split <;> simp_all [guard,Option.bind_eq_some_iff] <;> omega

-- No type or body of the selected declaration or its suffix can
-- participate in exposing either head or checking the operands.
def Table.signature (g : Table) (stop : Nat) : Signature where
  env := ⟨id,fun i => (g.before stop i).bind Declaration.body,fun _ => none,g.installed stop⟩
  globals := fun i => (g.before stop i).map Declaration.ty
  locals := []
  fuel := stop

theorem unavailable (g : Table) {stop i : Nat} (late : stop ≤ i) :
    (g.signature stop).globals i = none ∧ (g.signature stop).env.body i = none := by
  simp [Table.signature,Table.before,Nat.not_lt.mpr late]

def Table.prior (g : Table) (i : Nat) (t : Raw) : Bool :=
  (refs 0 t).all fun
    | .bound _ => false
    | .global j => j < i && (g.atSlot j).isSome

def Table.scoped (g : Table) : Bool :=
  (List.range g.decls.size).all fun i =>
    (g.atSlot i).all fun d => g.prior i d.ty && d.body.all (g.prior i)

theorem closed {g : Table} {i d} (ok : g.scoped) (slot : g.atSlot i = some d) :
    g.prior i d.ty ∧ ∀ b, d.body = some b → g.prior i b := by
  have bound : i < g.decls.size := by
    by_cases h : i < g.decls.size
    · exact h
    simp [Table.atSlot,Array.getElem?_eq_none (Nat.le_of_not_lt h)] at slot
  have valid := List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  simpa [slot,Option.all_eq_true] using valid

theorem ordered {g : Table} (ok : g.scoped) (stop : Nat) :
    Ordered (g.signature stop).env stop := by
  constructor
  · intro i t body
    simp only [Table.signature,Option.bind_eq_some_iff] at body
    obtain ⟨d,hit,defn⟩ := body
    unfold Table.before at hit
    split at hit <;> try contradiction
    have earlier := List.all_eq_true.mp ((closed ok hit).2 _ defn)
    refine ⟨by assumption,fun j use => ?_,fun j use => ?_⟩
    · simpa [Table.signature] using (Bool.and_eq_true_iff.mp (earlier (.global j) use)).1
    · have impossible := earlier (.bound j) use
      contradiction
  · intro i family m h
    contradiction
  · intro l c h
    exact (installed_iff.mp h).2.2

end No.Eliminators.Graph

namespace No.Quotient
open Explicit (Raw)
open Eliminators Eliminators.Graph Usage

-- Introduction ends in the quotient family. The fifth domain of
-- lift is its erased transport obligation, ending in equality.
-- Read both heads at their actual slots before comparing products.
private def headOf (ty : Raw) : Option Nat := do
  let .atom i := (spine (telescope ty).2).1 | failure
  return i

def identify (g : Table) (stop : Nat) : Option Ids := do
  let (l,c) ← g.installed stop
  let q ← headOf (← g.before stop c).ty
  let (_,respect) ← (telescope (← g.before stop l).ty).1[4]?
  let e ← headOf respect
  return ⟨e,q,c,l⟩

theorem identities {g stop d} (ok : identify g stop = some d) :
    g.marked "lift" = [d.elim] ∧ g.marked "class" = [d.intro] ∧
    d.elim < stop ∧ d.intro < stop := by
  simp [identify,Option.bind_eq_some_iff] at ok
  obtain ⟨l,c,installed,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  exact installed_iff.mp installed

private def opaqueType (slot : Option Declaration) (tag : List String) : Option Raw := do
  let d ← slot
  guard (d.body = none ∧ d.info = tag)
  return d.ty

def productsAt (g : Table) (stop : Nat) (d : Ids) : Option Products := do
  let eq ← g.before stop d.eq
  return ⟨eq.ty,← eq.body,← opaqueType (g.before stop d.quot) [],
    ← opaqueType (g.before stop d.intro) ["class"],
    ← opaqueType (g.before stop d.elim) ["lift"]⟩

private theorem opaque_iff {slot tag ty} :
    opaqueType slot tag = some ty ↔ slot = some ⟨ty,none,tag⟩ := by
  cases slot with
  | none => simp [opaqueType]
  | some row =>
    cases row
    simp [opaqueType,guard,Option.bind_eq_some_iff,and_comm]

-- A separate observer may retain a soundness annotation, including
-- a row reached after the selected declaration in dependency order.
def annotation (g : Table) (i : Nat) (d : Ids) :=
  opaqueType (g.atSlot i) [] == some (soundType d)

theorem annotation_iff (g : Table) (i : Nat) (d : Ids) :
    annotation g i d ↔ g.atSlot i = some ⟨soundType d,none,[]⟩ := by
  simp [annotation,opaque_iff]

theorem declarations {g stop d s} (ok : productsAt g stop d = some s) :
    g.before stop d.quot = some ⟨s.formation,none,[]⟩ ∧
    g.before stop d.intro = some ⟨s.intro,none,["class"]⟩ ∧
    g.before stop d.elim = some ⟨s.elim,none,["lift"]⟩ ∧
    ∃ info, g.before stop d.eq = some ⟨s.equality,some s.transport,info⟩ := by
  simp [productsAt,Option.bind_eq_some_iff,opaque_iff] at ok
  obtain ⟨⟨ty,b,info⟩,eq,t,body,_,kind,_,intro,_,elim,rfl⟩ := ok
  exact ⟨kind,intro,elim,info,by simpa [show b = some t from body] using eq⟩

def target (σ : Signature) (a : Raw) := expose σ.env σ.fuel a

def liftAt (g : Table) (i : Nat) : Option (Ids × Raw) := do
  guard g.scoped
  let d ← identify g i
  let s ← productsAt g i d
  let decl ← g.atSlot i
  let σ := g.signature i
  return (d,← checkedLift d s σ (target σ decl.ty) (← decl.body))

-- Recover the actual binder prefix and the innermost call, without
-- guessing a telescope from the result type (itself possibly a product).
theorem opened {d s σ goal lhs rhs u}
    (ok : Signature.under (certify d s) σ goal lhs = some (rhs,u)) :
    s = expected d ∧ ∃ bs : Telescope, ∃ cod t c w f x,
      goal = products bs cod ∧ lhs = EventText.closeLams bs.length t ∧
      rhs = EventText.closeLams bs.length (.app c.f c.x) ∧
      u = bs.foldr (fun b a => Quantitative.scope b.1 a) w ∧
      matchCall d σ.env σ.fuel t = some c ∧
      Operands {σ with locals := bs.reverse ++ σ.locals} d c cod w f x := by
  induction σ, goal, lhs using Signature.under.induct generalizing rhs u with
  | case1 σ body q a b ih =>
    simp [Signature.under,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,typed,rfl,rfl⟩ := ok
    obtain ⟨same,bs,cod,t,c,w,f,x,rfl,rfl,rfl,rfl,found,ops⟩ := ih typed
    refine ⟨same,(q,a)::bs,cod,t,c,w,f,x,rfl,rfl,rfl,rfl,found,?_⟩
    simpa using ops
  | case2 goal σ body h =>
    rw [Signature.under.eq_2 _ _ _ _ h] at ok
    contradiction
  | case3 goal σ t h =>
    rw [Signature.under.eq_3 _ _ _ t h] at ok
    obtain ⟨hit,_,c,found,rfl,_,f,x,args,_⟩ := preserve ok
    exact ⟨(checked hit).1,[],goal,t,c,u,f,x,rfl,rfl,rfl,rfl,found,args⟩

-- The candidate reduct is not an input to the reader. Its check at
-- the same exposed target and its exact residual follow from the
-- incoming application under the declaration's leading binders.
theorem liftAt_sound {g i d rhs} (ok : liftAt g i = some (d,rhs)) :
    let σ := g.signature i
    g.scoped ∧ Ordered σ.env i ∧ ∃ decl lhs u product v,
      identify g i = some d ∧ productsAt g i d = some (expected d) ∧
      g.atSlot i = some decl ∧ decl.body = some lhs ∧
      Forward σ.env decl.ty (target σ decl.ty) ∧
      Signature.under (certify d (expected d)) σ (target σ decl.ty) lhs = some (rhs,u) ∧
      Forward σ.env lhs rhs ∧
      Signature.under (Signature.ascribed product) σ (target σ decl.ty) rhs = some (rhs,v) ∧
      run v = run u ∧ run u [] = some [] := by
  simp [liftAt,checkedLift,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨scope,d,found,s,rows,decl,atDecl,lhs,body,⟨_,u,typed,used,rfl⟩,rfl⟩ := ok
  obtain rfl := (opened typed).1
  obtain ⟨forward,product,v,output,eq⟩ := under_preserves typed
  exact ⟨scope,Graph.ordered scope i,decl,lhs,u,product,v,found,rows,atDecl,body,
    exposed ..,typed,forward,output,eq,used⟩

-- An ordinary graph can bind the checked declaration directly. Its
-- dependency closure need not contain any observation or comparison.
def binding (lines : List String) : Option (Ids × Raw) := do
  let g ← Graph.read lines
  let .atom i := g.proof | failure
  guard ((← g.atSlot i).ty = g.goal)
  liftAt g i

theorem binding_sound {lines d rhs} (ok : binding lines = some (d,rhs)) :
    ∃ g i decl, Graph.read lines = some g ∧ g.proof = .atom i ∧
      g.atSlot i = some decl ∧ decl.ty = g.goal ∧ liftAt g i = some (d,rhs) := by
  simp [binding,Option.bind_eq_some_iff] at ok
  obtain ⟨g,graph,ok⟩ := ok
  split at ok <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨decl,slot,ty,lifted⟩ := ok
  exact ⟨g,_,decl,graph,by assumption,slot,ty,lifted⟩

#print axioms Graph.installed_iff
#print axioms Graph.unavailable
#print axioms Graph.ordered
#print axioms identities
#print axioms annotation_iff
#print axioms declarations
#print axioms opened
#print axioms liftAt_sound
#print axioms binding_sound
end No.Quotient
