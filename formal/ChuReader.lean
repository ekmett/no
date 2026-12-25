import Chu
import CoreText
import IndexedUsage
import CaseConversion

/- A linear natural reader is challenged by evaluating it at a natural.
   Use the unsimplified syntax in the exported graph for both the usage
   check and the two observations. -/
namespace No.Chu.Reader
open Index
open Explicit (Raw)
open EventText (indexRaw parseIndex parseIndex_iff)

def reader : Space Nat := ⟨Nat,Nat → Nat,fun x k => k x⟩

structure Offer where
  left : Ix
  right : Ix

private def binary := Raw.pi .one .nat (.pi .one .nat .nat)
def goal := Raw.both binary binary

def Offer.raw (o : Offer) :=
  Raw.pair (.lam (.lam (indexRaw o.left))) (.lam (.lam (indexRaw o.right)))

private def action := Ty.pi .one (.pi .one (.base .nat))
def typeOfOffer := Ty.both action action
private def branch (e : Ix) := Proof.intro .one (.intro .one (.natural e))
def Offer.evidence (o : Offer) := Proof.pair (branch o.left) (branch o.right)

-- Both branches have the same type. The left binds y before x, while
-- the right binds x before y. In each body slot zero is the later input.
private def values (inner outer : Nat) := Core.cons inner (Core.cons outer (fun _ => 0))
def Offer.first (o : Offer) (x y : Nat) := eval (values x y) o.left
def Offer.second (o : Offer) (x y : Nat) := eval (values y x) o.right

def Offer.Realizes (o : Offer) (h : (tensor reader reader).Neg) :=
  (∀ x y, h.pos x y = o.second x y) ∧ (∀ x y, h.neg y x = o.first x y)

def Offer.Agrees (o : Offer) := ∀ x y, o.first x y = o.second x y

theorem Offer.agrees_iff (o : Offer) :
    o.Agrees ↔ ∃ h, o.Realizes h ∧ ∀ g, o.Realizes g → g = h := by
  constructor
  · intro eq
    let h : (tensor reader reader).Neg := ⟨o.second,fun y x => o.first x y,fun x y => (eq x y).symm⟩
    exact ⟨h,⟨fun _ _ => rfl,fun _ _ => rfl⟩,
      fun _ law => Map.ext (fun x => funext (law.1 x)) (fun y => funext (fun x => law.2 x y))⟩
  · rintro ⟨h,⟨pos,neg⟩,_⟩ x y
    rw [←pos,←neg]
    exact (tensor_cut (A := reader) (B := reader) x y h).symm

private def readOffer : Raw → Option Offer
  | .pair (.lam (.lam l)) (.lam (.lam r)) => return ⟨← parseIndex l,← parseIndex r⟩
  | _ => none

private theorem readOffer_iff {t o} : readOffer t = some o ↔ t = Offer.raw o := by
  constructor
  · unfold readOffer
    split
    · simp [Option.bind_eq_some_iff,parseIndex_iff]
      rintro _ rfl _ rfl rfl
      rfl
    · intro h; contradiction
  · rintro rfl
    simp [Offer.raw,readOffer,parseIndex_iff.mpr (rfl : indexRaw o.left = _),
      parseIndex_iff.mpr (rfl : indexRaw o.right = _)]

def read (text : String) : Option Offer := do
  let (ty,t) ← Explicit.decode text
  guard (ty = goal)
  let o ← readOffer t
  guard (verify [] typeOfOffer o.evidence)
  return o

theorem read_iff {text o} :
    read text = some o ↔ Explicit.decode text = some (goal,o.raw) ∧
      verify [] typeOfOffer o.evidence = true := by
  simp [read,Option.bind_eq_some_iff,guard,readOffer_iff]
  constructor
  · rintro ⟨_,_,decoded,rfl,rfl,ok⟩
    exact ⟨decoded,ok⟩
  · rintro ⟨decoded,ok⟩
    exact ⟨_,_,decoded,rfl,rfl,ok⟩

private def slots : Grades := [(.index,.one),(.index,.one)]

private def count : Ix → Usage.Counts
  | .lit _ => fun _ => 0
  | .var i => fun j => if j = i then 1 else 0
  | .add l r | .mul l r => fun i => count l i + count r i

private theorem usage {e : Ix} (scope : e.fits 2 = true) :
    Usage.Path (e.flow slots) (count e) := by
  induction e with
  | lit => exact .skip
  | var i =>
    simp only [Ix.fits,decide_eq_true_eq] at scope
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> exact .read
  | add l r ih jh | mul l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp scope
    exact .seq (ih a) (jh b)

private def Linear (e : Ix) := e.fits 2 = true ∧ count e 0 = 1 ∧ count e 1 = 1

private theorem linear {o : Offer} (ok : verify [] typeOfOffer o.evidence = true) :
    Linear o.left ∧ Linear o.right := by
  have bounds := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1).2
  have pair := (verified ok).2
  obtain ⟨a,left,rest⟩ := Option.bind_eq_some_iff.mp pair
  obtain ⟨b,right,last⟩ := Option.bind_eq_some_iff.mp rest
  simp at last
  obtain ⟨rfl,rfl⟩ := last
  have used {e : Ix} (scope : e.fits 2 = true)
      (done : Usage.run ((branch e).flow []) [] = some []) : Linear e := by
    have both := Usage.open_binder (Usage.open_binder done)
    have once := Usage.balance both (usage scope)
    exact ⟨scope,by simpa [Usage.units] using once 0,by simpa [Usage.units] using once 1⟩
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp bounds
  exact ⟨used l left,used r right⟩

-- Both observations really are computations of the decoded LF term.
-- After projection the first beta step crosses one intervening lambda.
open Eliminators (Prefix Forward instantiate)

def observe (side : Bool) (term : Raw) (x y : Nat) :=
  if side then Raw.app (.app (.proj true term) (.num y)) (.num x)
  else Raw.app (.app (.proj false term) (.num x)) (.num y)

private theorem arithmetic (p : Prefix) {e : Ix} (scope : e.fits 2 = true) (x y : Nat) :
    Forward p (instantiate [.num x] 0 (instantiate [.num y] 1 (indexRaw e)))
      (.num (eval (values x y) e)) := by
  induction e with
  | var i =>
    simp only [Ix.fits,decide_eq_true_eq] at scope
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> exact .refl
  | lit => exact .refl
  | add l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp scope
    exact .trans (.app (.app .refl (ih a)) (jh b)) .add
  | mul l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp scope
    exact .trans (.app (.app .refl (ih a)) (jh b)) .mul

theorem observations {text o} (ok : read text = some o) (p : Prefix) (x y : Nat) :
    Forward p (observe true o.raw x y) (.num (o.first x y)) ∧
    Forward p (observe false o.raw x y) (.num (o.second x y)) := by
  obtain ⟨l,r⟩ := linear (read_iff.mp ok).2
  constructor
  · exact .trans (.app (.app .left .refl) .refl)
      (.trans (.app .beta .refl) (.trans .beta (arithmetic p l.1 x y)))
  · exact .trans (.app (.app .right .refl) .refl)
      (.trans (.app .beta .refl) (.trans .beta (arithmetic p r.1 y x)))

private def Affine (f : Nat → Nat) := ∃ a b, ∀ t, f t = a*t+b

-- The coefficient vanishes when the variable is absent. In a product
-- the single read must belong to at most one factor.
private theorem slope {e : Ix} (i : Nat) (env : Nat → Env)
    (selected : ∀ t, env t i = t)
    (fixed : ∀ j, j ≠ i → ∀ t, env t j = env 0 j)
    (one : count e i ≤ 1) :
    ∃ a b, (count e i = 0 → a = 0) ∧ ∀ t, eval (env t) e = a*t+b := by
  induction e with
  | lit n => exact ⟨0,n,fun _ => rfl,by simp [eval]⟩
  | var j =>
    by_cases eq : j = i
    · subst j
      exact ⟨1,0,by simp [count],by simp [eval,selected]⟩
    · exact ⟨0,env 0 j,fun _ => rfl,by simpa [eval] using fixed j eq⟩
  | add l r ih jh =>
    simp only [count] at one
    obtain ⟨a,b,fa,la⟩ := ih (by omega)
    obtain ⟨c,d,fc,rc⟩ := jh (by omega)
    refine ⟨a+c,b+d,?_,?_⟩
    · simp only [count]; intro h; omega
    · intro t; simp only [eval,la,rc,Nat.add_mul]; omega
  | mul l r ih jh =>
    simp only [count] at one
    obtain ⟨a,b,fa,la⟩ := ih (by omega)
    obtain ⟨c,d,fc,rc⟩ := jh (by omega)
    by_cases zero : count l i = 0
    · obtain rfl : a = 0 := fa zero
      refine ⟨b*c,b*d,?_,?_⟩
      · simp only [count]; intro h; rw [fc (by omega),Nat.mul_zero]
      · simp [eval,la,rc,Nat.mul_add,Nat.mul_assoc]
    · obtain rfl : c = 0 := fc (by omega)
      refine ⟨a*d,b*d,?_,?_⟩
      · simp only [count]; omega
      · intro t
        simp only [eval,la,rc,Nat.zero_mul,Nat.zero_add,Nat.add_mul]
        rw [Nat.mul_assoc,Nat.mul_comm t d,←Nat.mul_assoc]

private theorem independent {e : Ix} (ok : Linear e) (z : Nat) :
    Affine (fun t => eval (values t z) e) ∧ Affine (fun t => eval (values z t) e) := by
  constructor
  · obtain ⟨a,b,_,eq⟩ := slope (e:=e) 0 (values · z) (fun _ => rfl)
      (by rintro (_|j) h t; contradiction; rfl) (Nat.le_of_eq ok.2.1)
    exact ⟨a,b,eq⟩
  · obtain ⟨a,b,_,eq⟩ := slope (e:=e) 1 (values z) (fun _ => rfl)
      (by rintro (_|_|j) h t <;> first | contradiction | rfl) (Nat.le_of_eq ok.2.2)
    exact ⟨a,b,eq⟩

private theorem interpolate {f g : Nat → Nat} (hf : Affine f) (hg : Affine g)
    (atZero : f 0 = g 0) (atOne : f 1 = g 1) : ∀ t, f t = g t := by
  obtain ⟨a,b,left⟩ := hf
  obtain ⟨c,d,right⟩ := hg
  simp only [left,right,Nat.mul_zero,Nat.mul_one,Nat.zero_add] at atZero atOne
  have eq : a = c := by omega
  exact fun t => by rw [left,right,eq,atZero]

def corners := [(0,0),(0,1),(1,0),(1,1)]

theorem four_corners {text o} (ok : read text = some o) :
    o.Agrees ↔ ∀ z ∈ corners, o.first z.1 z.2 = o.second z.1 z.2 := by
  refine ⟨fun h z _ => h z.1 z.2,?_⟩
  obtain ⟨l,r⟩ := linear (read_iff.mp ok).2
  intro test
  have along (y : Nat) (lo : (0,y) ∈ corners) (hi : (1,y) ∈ corners) :
      ∀ x, o.first x y = o.second x y :=
    interpolate (independent l y).1 (independent r y).2 (test _ lo) (test _ hi)
  intro x y
  exact interpolate (independent l x).2 (independent r x).1
    (along 0 (by decide) (by decide) x) (along 1 (by decide) (by decide) x) y

def Offer.difference (o : Offer) :=
  corners.find? fun z => o.first z.1 z.2 != o.second z.1 z.2

-- A semantic decision is meaningful only after the shape, scope,
-- grades and uses have been recovered from this graph.
theorem checked_iff {text o} :
    read text = some o ∧ o.difference = none ↔
    Explicit.decode text = some (goal,o.raw) ∧ verify [] typeOfOffer o.evidence = true ∧
      ∃ h, o.Realizes h ∧ ∀ g, o.Realizes g → g = h := by
  have exactness (ok : read text = some o) : o.difference = none ↔ o.Agrees := by
    rw [four_corners ok]
    simp [Offer.difference,List.find?_eq_none]
  rw [← Offer.agrees_iff,← and_assoc,← read_iff]
  exact and_congr_right exactness

theorem disagreement {o : Offer} {x y} (hit : o.difference = some (x,y)) :
    o.first x y ≠ o.second x y ∧ ¬∃ h, o.Realizes h := by
  unfold Offer.difference at hit
  have found := List.find?_some hit
  have different : o.first x y ≠ o.second x y := bne_iff_ne.mp found
  refine ⟨different,?_⟩
  rintro ⟨h,pos,neg⟩
  apply different
  rw [←pos,←neg]
  exact (tensor_cut (A := reader) (B := reader) x y h).symm

#print axioms observations
#print axioms four_corners
#print axioms Offer.agrees_iff
#print axioms read_iff
#print axioms checked_iff
#print axioms disagreement
end No.Chu.Reader
