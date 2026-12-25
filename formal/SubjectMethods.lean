import SubjectModel

/- Interpret a method over its constructor's telescope. A recursive
   premise receives the original child at its own address. Only after
   the fields do we ask for hypotheses in declaration order. -/
namespace No.IndexPositive.Subject
open EventText Index IndexEvents
open Kernel (Grade)
open Eliminators (Rule)

abbrev Fields := List (Field Subject)
abbrev Goal := Address → Fields → Prop

def direct (k : Nat) : Ty → Option Args
  | .base (.atom i) => if 3*i = k then some .nil else none
  | .family i xs => if 3*i+1 = k then some xs else none
  | _ => none

variable {k n : Nat} {a : Ty} {xs : Args} {W : World}
  {ρ : Env} {δ : Props} {μ : Motives} {X P : Fiber} {i : Address}
  {fs : Fields} {Q : Goal} {d : DataBlock} {mode : Rule}

theorem direct_hit (hit : At k a xs) : direct k a = some xs := by
  cases hit <;> simp_all [direct]

theorem direct_free (h : Free k a) : direct k a = none := by
  cases a with
  | base t =>
    rcases h with rfl | ⟨j,rfl,diff⟩
    · rfl
    · exact if_neg diff
  | family => exact if_neg h.1
  | _ => rfl

-- The continuation receives all arguments, including erased parameters,
-- in the source order. It can inspect the subject as well as its indices.
def Telescope (k : Nat) (W : World) (X : Fiber) : Ty → Env → Props → Motives → Goal → Prop
  | .base (.atom h), _, _, _, Q => 3*h = k ∧ Q [] []
  | .family h xs, ρ, δ, μ, Q =>
    3*h+1 = k ∧ Q (arguments (atoms W) (families W) ρ δ μ xs) []
  | .pi q b, ρ, δ, μ, Q => ∀ x, Telescope k W X b (Core.cons x ρ) δ μ
      (fun i fs => Q i (.natural q x :: fs))
  | .allTy b, ρ, δ, μ, Q => ∀ t, Telescope k W X b ρ (Core.cons t δ) μ
      (fun i fs => Q i (.typeArg t :: fs))
  | .allMotive n b, ρ, δ, μ, Q => ∀ t, Telescope k W X b ρ δ (Core.cons t μ)
      (fun i fs => Q i (.motiveArg n t :: fs))
  | .arr q a b, ρ, δ, μ, Q =>
    match direct k a with
    | none => holds (atoms W) (families W) ρ a δ μ →
        Telescope k W X b ρ δ μ (fun i fs => Q i (.premise q :: fs))
    | some xs =>
      let j := arguments (atoms W) (families W) ρ δ μ xs
      ∀ v, X j v → Telescope k W X b ρ δ μ (fun i fs => Q i (.child q j v :: fs))
  | _, _, _, _, _ => False

theorem Build.apply (h : Build k W X i ρ δ μ a fs)
    (method : Telescope k W X a ρ δ μ Q) : Q i fs := by
  induction h generalizing Q with
  | result hit _ eq =>
    subst i
    cases hit <;> exact method.2
  | natural _ ih | typeArg _ ih | motiveArg _ ih => exact ih (method _)
  | premise free ok _ ih =>
    rw [Telescope,direct_free free] at method
    exact ih (method ok)
  | child hit _ live _ ih =>
    rw [Telescope,direct_hit hit] at method
    exact ih (method _ live)

-- The reverse implication needs the positivity fact. In particular
-- an independent domain cannot masquerade as a recursive child.
theorem telescope_iff (pos : Positive k n a) :
    Telescope k W X a ρ δ μ Q ↔ ∀ i fs, Build k W X i ρ δ μ a fs → Q i fs := by
  refine ⟨fun method _ _ h => h.apply method,?_⟩
  induction pos generalizing ρ δ μ Q with
  | result hit clear =>
    intro all
    have done := all _ _ (.result hit clear rfl)
    cases hit <;> exact ⟨by assumption,done⟩
  | nat _ ih => exact fun all _ => ih (fun _ _ h => all _ _ (.natural h))
  | ty _ ih => exact fun all _ => ih (fun _ _ h => all _ _ (.typeArg h))
  | motive _ ih => exact fun all _ => ih (fun _ _ h => all _ _ (.motiveArg h))
  | field cls _ ih =>
    intro all
    rcases cls with free | ⟨ys,hit,clear⟩
    · rw [Telescope,direct_free free]
      exact fun ok => ih (fun _ _ h => all _ _ (.premise free ok h))
    · rw [Telescope,direct_hit hit]
      exact fun _ live => ih (fun _ _ h => all _ _ (.child hit clear live h))

structure Request where
  grade : Grade
  index : Address
  value : Subject

private def children (fs : Fields) : List Request := fs.filterMap fun
  | .child q j x => some ⟨q,j,x⟩
  | _ => none

def requests (m : Rule) (fs : Fields) := if m = .induction then children fs else []

-- These implications concern truth. The grade remains in the method
-- request and the subject, without assuming linear use in Prop.
def After (P : Fiber) : List Request → Prop → Prop
  | [], goal => goal
  | r::rs, goal => P r.index r.value → After P rs goal

def Method (d : DataBlock) (W : World) (mode : Rule) (P : Fiber)
    (j : Nat) (a : Ty) (ρ δ μ) :=
  Telescope d.family.id W (member d W) a ρ δ μ fun i fs =>
    After P (requests mode fs) (P i (.node d.family.id (d.first+j) fs))

def Methods (d : DataBlock) (W : World) (mode : Rule) (P : Fiber) :=
  ∀ j name f a, d.ctors[j]? = some (name,f) → readTy [] f = some a →
    ∀ ρ δ μ, Method d W mode P j a ρ δ μ

private theorem available {result : Prop}
    (ok : Build k W (fun j x => X j x ∧ P j x) i ρ δ μ a fs) :
    After P (children fs) result → result := by
  induction ok with
  | result => exact id
  | natural _ ih | typeArg _ ih | motiveArg _ ih | premise _ _ _ ih => exact ih
  | child _ _ has _ ih => exact fun f => ih (f has.2)

theorem Methods.eliminate (methods : Methods d W mode P) :
    ∀ i x, member d W i x → P i x := by
  by_cases m : mode = .induction
  · apply induction
    rintro i _ ⟨j,name,f,a,ρ,δ,μ,fs,slot,read,rfl,build⟩
    have base := build.mono (Y:=member d W) (fun _ _ h => h.1)
    have arm := base.apply (methods _ _ _ _ slot read ρ δ μ)
    rw [requests,if_pos m] at arm
    exact available build arm
  · apply cases
    rintro i _ ⟨j,name,f,a,ρ,δ,μ,fs,slot,read,rfl,build⟩
    have arm := build.apply (methods _ _ _ _ slot read ρ δ μ)
    rw [requests,if_neg m] at arm
    exact arm

private theorem After.of_result {result : Prop} (h : result) (xs : List Request) :
    After P xs result := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact fun _ => ih

-- Each constructor slot is required with its own fields. No address
-- needs a method for a subject outside the generated family.
theorem methods_iff : Methods d W mode P ↔ ∀ i x, member d W i x → P i x := by
  refine ⟨Methods.eliminate,?_⟩
  intro all j name f a slot read ρ δ μ
  apply (telescope_iff (positive slot read)).mpr
  intro i fs build
  exact .of_result (all i _ (member_iff.mpr ⟨j,name,f,a,ρ,δ,μ,fs,slot,read,rfl,build⟩)) _

-- For address-only motives the method interpretation is exactly the
-- old one, including at fibers with no subjects.
theorem address_methods {ds} {R : IndexPositive.Fiber} (world : Realizes W ds) (mem : d ∈ ds) :
    Methods d W mode (fun i _ => R i) ↔ Sub (W d.family.id) R := by
  rw [methods_iff]
  constructor
  · intro apply i live
    obtain ⟨x,h⟩ := (world.subjects mem i).mp live
    exact apply i x h
  · exact fun sub i x h => sub i ((world.subjects mem i).mpr ⟨x,h⟩)

theorem methods_of_induction {ds} {R : IndexPositive.Fiber} (world : Realizes W ds)
    (mem : d ∈ ds) (premises : Sub (step d W (strengthen W d.family.id R)) R) :
    Methods d W .induction (fun i _ => R i) :=
  (address_methods world mem).mpr (world.induction mem premises)

-- Read the original recursive grades directly from the checked type,
-- before a subject or its arguments have been supplied.
def childGrades (k : Nat) : Ty → List Grade
  | .pi _ b | .allTy b | .allMotive _ b => childGrades k b
  | .arr q a b => if (direct k a).isSome then q :: childGrades k b else childGrades k b
  | _ => []

theorem Build.request_grades (ok : Build k W X i ρ δ μ a fs) :
    (requests .induction fs).map Request.grade = childGrades k a := by
  change (children fs).map Request.grade = childGrades k a
  induction ok with
  | result hit => cases hit <;> rfl
  | natural _ ih | typeArg _ ih | motiveArg _ ih => exact ih
  | premise free _ _ ih => rw [childGrades,direct_free free]; exact ih
  | child hit _ _ _ ih =>
    rw [childGrades,direct_hit hit]
    exact congrArg (List.cons _) ih

#print axioms telescope_iff
#print axioms Methods.eliminate
#print axioms methods_iff
#print axioms address_methods
#print axioms methods_of_induction
#print axioms Build.request_grades
end No.IndexPositive.Subject
