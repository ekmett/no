import FamilyModel

/- Retain one constructor tree at each family address. The fields
   describe exactly the observations available to the indexed model.
   An independent premise carries its grade and requires its original
   proposition. No identity for an arbitrary opaque proof is assumed. -/
namespace No.IndexPositive
open EventText Index IndexEvents
open Kernel (Grade)

inductive Field (α : Type) where
  | natural (q : Grade) (value : Nat)
  | typeArg (p : Prop)
  | motiveArg (width : Nat) (p : List Nat → Prop)
  | premise (q : Grade)
  | child (q : Grade) (index : Address) (value : α)

inductive Subject where
  | node (family slot : Nat) (fields : List (Field Subject))

namespace Subject

abbrev Fiber := Address → Subject → Prop

-- A direct child records the argument vector evaluated under exactly
-- its preceding fields. Its original grade is available to induction
-- even when the child itself is erased in a generated method.
inductive Build (k : Nat) (W : World) (X : Fiber) (i : Address) :
    Env → Props → Motives → Ty → List (Field Subject) → Prop where
  | result : At k a xs → FreeArgs k xs → arguments (atoms W) (families W) ρ δ μ xs = i →
      Build k W X i ρ δ μ a []
  | natural : Build k W X i (Core.cons x ρ) δ μ b fields →
      Build k W X i ρ δ μ (.pi q b) (.natural q x :: fields)
  | typeArg : Build k W X i ρ (Core.cons p δ) μ b fields →
      Build k W X i ρ δ μ (.allTy b) (.typeArg p :: fields)
  | motiveArg : Build k W X i ρ δ (Core.cons p μ) b fields →
      Build k W X i ρ δ μ (.allMotive n b) (.motiveArg n p :: fields)
  | premise : Free k a → holds (atoms W) (families W) ρ a δ μ →
      Build k W X i ρ δ μ b fields →
      Build k W X i ρ δ μ (.arr q a b) (.premise q :: fields)
  | child : At k a xs → FreeArgs k xs →
      X (arguments (atoms W) (families W) ρ δ μ xs) v →
      Build k W X i ρ δ μ b fields →
      Build k W X i ρ δ μ (.arr q a b)
        (.child q (arguments (atoms W) (families W) ρ δ μ xs) v :: fields)

variable {d : DataBlock} {k : Nat} {W : World} {X Y : Fiber} {i : Address} {v : Subject}
  {ρ : Env} {δ : Props} {μ : Motives} {a : Ty} {fs : List (Field Subject)}

theorem Build.mono (le : ∀ i v, X i v → Y i v) (hit : Build k W X i ρ δ μ a fs) :
    Build k W Y i ρ δ μ a fs := by
  induction hit with
  | result pos free eq => exact .result pos free eq
  | natural _ ih => exact .natural ih
  | typeArg _ ih => exact .typeArg ih
  | motiveArg _ ih => exact .motiveArg ih
  | premise f h _ ih => exact .premise f h ih
  | child pos f h _ ih => exact .child pos f (le _ _ h) ih

def layer (d : DataBlock) (W : World) (X : Fiber) : Fiber := fun i v =>
  ∃ (j : Nat) (name : String), ∃ f a ρ δ μ fs,
    d.ctors[j]? = some (name,f) ∧ readTy [] f = some a ∧
    v = .node d.family.id (d.first+j) fs ∧ Build d.family.id W X i ρ δ μ a fs

theorem layer_mono (le : ∀ i v, X i v → Y i v) (hit : layer d W X i v) :
    layer d W Y i v := by
  obtain ⟨j,name,f,a,ρ,δ,μ,fs,slot,read,rfl,build⟩ := hit
  exact ⟨j,name,f,a,ρ,δ,μ,fs,slot,read,rfl,build.mono le⟩

private def next (d : DataBlock) (W : World) (X : Address × Subject → Prop) :=
  fun z : Address × Subject => layer d W (fun i v => X (i,v)) z.1 z.2

private theorem monotone (d W) : Monotone (next d W) :=
  fun _ _ le _ hit => layer_mono (fun i v => le (i,v)) hit

def member (d : DataBlock) (W : World) : Fiber :=
  fun i v => least (next d W) (i,v)

theorem member_iff : member d W i v ↔ layer d W (member d W) i v :=
  fixed (monotone d W) (i,v)

theorem cases {P : Fiber}
    (branch : ∀ i v, layer d W (member d W) i v → P i v) :
    ∀ i v, member d W i v → P i v :=
  fun i v hit => branch i v (member_iff.mp hit)

theorem induction {P : Fiber}
    (branch : ∀ i v, layer d W (fun i v => member d W i v ∧ P i v) i v → P i v) :
    ∀ i v, member d W i v → P i v := by
  let both := fun z : Address × Subject => member d W z.1 z.2 ∧ P z.1 z.2
  have closed : Sub (next d W both) both :=
    fun z hit => ⟨member_iff.mpr (layer_mono (fun _ _ h => h.1) hit),branch _ _ hit⟩
  exact fun i v hit => (least_sub closed (i,v) hit).2


def erase (X : Fiber) : IndexPositive.Fiber := fun i => ∃ v, X i v

theorem Build.forget (build : Build k W X i ρ δ μ a fs) :
    Produces k (update W k (erase X)) i ρ δ μ a := by
  induction build with
  | result hit free eq =>
    rw [hit.produces,arguments_free _ free]
    exact eq
  | natural _ ih | typeArg _ ih | motiveArg _ ih => exact ⟨_,ih⟩
  | premise free ready _ ih =>
    exact ⟨(holds_free _ free ..).mpr ready,ih⟩
  | child pos free child _ ih =>
    refine ⟨?_,ih⟩
    rw [pos.meaning,arguments_free _ free,update,if_pos rfl]
    exact ⟨_,child⟩

-- Positivity is needed in this direction. A recursive premise can
-- supply its child at the original address because no argument in
-- that address mentions the family being built.
theorem builds {n} (pos : Positive k n a)
    (p : Produces k (update W k (erase X)) i ρ δ μ a) :
    ∃ fs, Build k W X i ρ δ μ a fs := by
  induction pos generalizing ρ δ μ with
  | result hit free =>
    rw [hit.produces,arguments_free _ free] at p
    exact ⟨[],.result hit free p⟩
  | nat _ ih | ty _ ih | motive _ ih =>
    rw [Produces] at p
    obtain ⟨x,next⟩ := p
    obtain ⟨fields,read⟩ := ih next
    first | exact ⟨_,.natural read⟩ | exact ⟨_,.typeArg read⟩ | exact ⟨_,.motiveArg read⟩
  | field arg _ ih =>
    rw [Produces] at p
    obtain ⟨ready,tail⟩ := p
    obtain ⟨fields,read⟩ := ih tail
    rcases arg with free | ⟨xs,hit,free⟩
    · rw [holds_free _ free] at ready
      exact ⟨_,.premise free ready read⟩
    · rw [hit.meaning,arguments_free _ free,update,if_pos rfl] at ready
      obtain ⟨v,child⟩ := ready
      exact ⟨_,.child hit free child read⟩

theorem erase_layer (d W X i) :
    erase (layer d W X) i ↔ step d W (erase X) i := by
  constructor
  · rintro ⟨v,j,name,f,a,ρ,δ,μ,fs,slot,read,_,build⟩
    exact ⟨j,name,f,a,ρ,δ,μ,slot,read,build.forget⟩
  · rintro ⟨j,name,f,a,ρ,δ,μ,slot,read,ready⟩
    obtain ⟨fs,build⟩ := builds (positive slot read) ready
    exact ⟨_,j,name,f,a,ρ,δ,μ,fs,slot,read,rfl,build⟩

-- The two least fixed points agree exactly after existential erasure.
-- One inclusion closes the erased tree model. The other interprets
-- every tree in the old fiber and uses leastness on trees.
theorem erase_member (d W) : erase (member d W) = least (step d W) := by
  let Y := least (step d W)
  have left : Sub (next d W (fun z => Y z.1)) (fun z => Y z.1) := by
    intro z stepAt
    have old := (erase_layer d W (fun i _ => Y i) z.1).mp ⟨z.2,stepAt⟩
    apply (fixed (IndexPositive.monotone d W) z.1).mpr
    exact IndexPositive.monotone d W _ Y (fun _ ⟨_,h⟩ => h) _ old
  have right : Sub (step d W (erase (member d W))) (erase (member d W)) := by
    intro i ready
    obtain ⟨v,entry⟩ := (erase_layer ..).mpr ready
    exact ⟨v,member_iff.mpr entry⟩
  funext i
  apply propext
  exact ⟨fun ⟨v,hit⟩ => least_sub left (i,v) hit,least_sub right i⟩

#print axioms member_iff
#print axioms cases
#print axioms induction
#print axioms erase_layer
#print axioms erase_member
end Subject

theorem Realizes.subjects {d : DataBlock} {W ds} (ok : Realizes W ds) (mem : d ∈ ds) (i) :
    W d.family.id i ↔ ∃ v, Subject.member d W i v := by
  rw [ok d mem,← Subject.erase_member]
  rfl

theorem Realizes.subject_image {d : DataBlock} {W ds} (ok : Realizes W ds) (mem : d ∈ ds) (i) :
    Image d W i ↔ ∃ v, Subject.layer d W (Subject.member d W) i v := by
  rw [← ok.image mem i,ok.subjects mem i]
  exact exists_congr fun _ => Subject.member_iff

#print axioms Realizes.subjects
#print axioms Realizes.subject_image
end No.IndexPositive
