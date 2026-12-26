import ProtectedBranch
import DependentMixture
import ProtectedBatch

/- The bits root selects the field. Only then do the two native roots
   enter the outside draw. The five labels' trees are shared by all
   claims, query paths and external oracle lookups in this execution. -/
namespace No.ProtectedSelection
open NativeProjection (Selection)
open SaltedBatch (Word Site Parents Key)
open SaltedBatch.Schedule (Roots)
open LinkedComplete (Field generator)
open ProtectedBatch (schedule)
open Goldilocks (F)
open GoldCubic (E)
noncomputable section
set_option exponentiation.threshold 520

-- Fixed before the label tape is read. Native coordinates and the
-- late reserve layout can depend on the selected field, never on u.
structure Layout where
  base : Air.Encoding F Goldilocks.p
  reserve : Nat
  earlyPoint : Nat → F
  late : (sel : Selection) → PaddingMask.Schedule (Field sel)
  b : (sel : Selection) → Field sel
  shift : (sel : Selection) → Field sel
  latePoint : (sel : Selection) → Nat → Field sel

def Layout.used (d : Layout) (sel : Selection) :=
  (d.late sel).active.length + (d.late sel).reserve.length

structure Run (d : Layout) (P : Record.Plan) (A : Type) (l g n : Nat)
    (sel : Selection) (u : Field sel) where
  c : ProtectedBranch.Config P sel F E A n (schedule l g)
  base : c.p.base = d.base
  reserve : c.p.reserve = d.reserve
  late : c.p.late.s = d.late sel
  root : c.p.late.b = d.b sel
  point : c.p.late.u = u
  scale : c.p.late.scale = TwoCoset.scale sel (d.used sel) (d.shift sel)
  domain : c.p.late.domain = CausalFri.extension (d.late sel).n
    (generator sel (d.used sel)) (d.shift sel)
  eligible : TwoCoset.eligible (d.late sel).n (d.shift sel) c.p.late.scale u
  codec : c.codec = ProtectedBatch.codec sel (d.latePoint sel) d.earlyPoint

-- The same functions are used in both worlds. They may close over
-- independently fixed public oracle replies. No uniformity assumption
-- about the resulting field or point is required for privacy.
structure Protocol (P : Record.Plan) (A : Type) (l g n : Nat) where
  layout : Layout
  field : Word → Option Selection
  outside : (sel : Selection) → Word → Word → Word → Option (Field sel)
  run : (sel : Selection) → (u : Field sel) → Option (Run layout P A l g n sel u)

inductive Report (A : Type) where
  | noField (bits : Word)
  | noPoint (bits : Word) (sel : Selection) (trace aux : Word)
  | unsupported (bits : Word) (sel : Selection) (trace aux : Word) (point : Nat)
  | done (roots : Roots) (sel : Selection) (point : Nat) (observation : A)

variable {P : Record.Plan} {A : Type} {l g n : Nat} (p : Protocol P A l g n)
    (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
    (background : Key → Word) (node : Parents)

namespace Protocol

abbrev Labels := Site → Word

def path (roots : Roots)
    (finish : ∀ sel u, Run p.layout P A l g n sel u → List A) : List (Report A) :=
  let bits := roots[0]?.getD 0
  let trace := roots[1]?.getD 0
  let aux := roots[2]?.getD 0
  match p.field bits with
  | none => [.noField bits]
  | some sel =>
    match p.outside sel bits trace aux with
    | none => [.noPoint bits sel trace aux]
    | some u =>
      match p.run sel u with
      | none => [.unsupported bits sel trace aux (PrimeField.val sel.field u)]
      | some a => (finish sel u a).map (Report.done roots sel (PrimeField.val sel.field u))

-- The selectors receive the very roots obtained from the salted rows,
-- including for a script whose sample locations depend on those roots.
theorem path_commit (labels salts : Labels) (rows : SaltedBatch.Rows)
    (finish : ∀ sel u, Run p.layout P A l g n sel u → List A) :
    p.path ((schedule l g).commit ⟨salts,labels,background,node⟩ rows salts) finish =
      p.path ((schedule l g).roots labels node) finish := by
  rw [SaltedBatch.Schedule.commit_eq]

def realAt (labels : Labels) := p.path ((schedule l g).roots labels node)
  (fun _ _ a => a.c.real r valid labels background node)

def modelAt (labels : Labels) := p.path ((schedule l g).roots labels node)
  (fun _ _ a => a.c.model labels background node)

abbrev cost (n : Nat) := 3*2^254 + 2^256*n

private theorem same {T : Type} (x : T) :
    0 < [x].length ∧ 0 < [x].length ∧ LateMask.Close 1 (cost n) [x] [x] :=
  ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _,fun _ => Nat.le_add_right _ _⟩

theorem branch (checked : Record.check (Compare.compile P) r.inputs = true) (labels : Labels) :
    0 < (p.realAt r valid background node labels).length ∧
    0 < (p.modelAt background node labels).length ∧
    LateMask.Close 1 (cost n) (p.realAt r valid background node labels)
      (p.modelAt background node labels) := by
  unfold realAt modelAt path
  dsimp only
  split
  · exact same _
  split
  · exact same _
  split
  · exact same _
  rename_i sel _ _ u _ _ a _
  obtain ⟨left,right⟩ := a.c.live r valid labels background node
  rw [List.length_map,List.length_map]
  refine ⟨left,right,?_⟩
  apply LateMask.Close.map
  have le : sel.field.q ≤ 2^254 :=
    Nat.le_of_lt (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  intro event
  apply Nat.le_trans (a.c.law r valid labels background node checked event)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 1 (Nat.add_le_add_right (Nat.mul_le_mul_left 3 le) _)))) _

-- Each ideal label tape has the same mass. A larger selected field
-- has more possible mask tapes and must not get a larger probability.
def real := DependentMixture.mix (schedule l g).independent (p.realAt r valid background node)
def model := DependentMixture.mix (schedule l g).independent (p.modelAt background node)

theorem joint (checked : Record.check (Compare.compile P) r.inputs = true) :
    0 < (p.real r valid background node).length ∧ 0 < (p.model background node).length ∧
    LateMask.Close 1 (cost n) (p.real r valid background node) (p.model background node) := by
  have law := p.branch r valid background node checked
  have live := (schedule l g).live_salts
  exact ⟨DependentMixture.positive live (fun i _ => (law i).1),
    DependentMixture.positive live (fun i _ => (law i).2.1),
    DependentMixture.combine _ _ _ (fun i _ => ⟨(law i).1,(law i).2.1⟩)
      (fun i _ => (law i).2.2)⟩
end Protocol
end
#print axioms Protocol.path_commit
#print axioms Protocol.branch
#print axioms Protocol.joint
end No.ProtectedSelection
