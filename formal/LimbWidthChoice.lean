import RetainedRecord
import LimbPrefix

/- A single width for the entire ring plan. Honest byte capacities
   bound checked assignments. Also count literals directly, including
   in plans that have no satisfying assignment. -/
namespace No.LimbWidthChoice
set_option autoImplicit false
open Record

private def need (bytes : Nat → Nat) (slot : Option Nat × Nat) :=
  max (8 * bytes slot.2) (FirstFailure.bitlen (slot.1.getD 0))

def required (p : Plan) : Nat :=
  let bytes := HonestWidths.bytes p
  p.slots.zipIdx.foldl (fun w slot => max w (need bytes slot)) 0

def width (p : Plan) : Nat := max 16 (((required p + 15) / 16) * 16)
def narrow (p : Plan) : Plan := {p with width := width p}

def Covers (p : Plan) (w : Nat) : Prop :=
  (∀ i < p.slots.length, 8 * HonestWidths.bytes p i ≤ w) ∧
  (∀ k, some k ∈ p.slots → k < 2^w)

variable {p : Plan} {w : Nat} {ins xs : List Nat}

private theorem fold_le {α} (f : α → Nat) (ys : List α) (start : Nat) :
    ys.foldl (fun b y => max b (f y)) start ≤ w ↔ start ≤ w ∧ ∀ y ∈ ys, f y ≤ w := by
  induction ys generalizing start with
  | nil => simp
  | cons y ys ih => simp [List.foldl_cons,ih,Nat.max_le,and_assoc]

private theorem literal_iff {k : Nat} : FirstFailure.bitlen k ≤ w ↔ k < 2^w := by
  by_cases zero : k = 0
  · subst k; simp [FirstFailure.bitlen,Nat.two_pow_pos]
  simp [FirstFailure.bitlen,zero,Nat.succ_le_iff,Nat.log2_lt zero]

theorem required_le : required p ≤ w ↔ Covers p w := by
  rw [required,fold_le (need (HonestWidths.bytes p))]
  constructor
  · rintro ⟨_,le⟩
    constructor
    · intro i hi
      exact (Nat.max_le.mp (le (p.slots[i],i)
        (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)))).1
    intro k mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    exact literal_iff.mp (Nat.max_le.mp (le (some k,i)
      (List.mk_mem_zipIdx_iff_getElem?.mpr hit))).2
  rintro ⟨cap,lit⟩
  refine ⟨Nat.zero_le _,?_⟩
  rintro ⟨v,i⟩ mem
  have hit := List.mk_mem_zipIdx_iff_getElem?.mp mem
  refine Nat.max_le.mpr ⟨cap i (List.getElem?_eq_some_iff.mp hit).choose,literal_iff.mpr ?_⟩
  cases v with
  | none => exact Nat.two_pow_pos _
  | some k => exact lit k (List.mem_of_getElem? hit)

theorem aligned (p : Plan) : 16 ≤ width p ∧ width p % 16 = 0 := by
  unfold width; omega

theorem covers (p : Plan) : Covers p (width p) :=
  required_le.mp (by unfold width; omega)

-- The least legal aligned width that covers these capacities.
theorem least (lo : 16 ≤ w) (step : w % 16 = 0) (fits : Covers p w) : width p ≤ w := by
  have := required_le.mpr fits
  unfold width; omega

theorem width_le (lo : 16 ≤ p.width) (step : p.width % 16 = 0)
    (lit : ∀ k, some k ∈ p.slots → k < 2^p.width) : width p ≤ p.width := by
  refine least lo step ⟨fun i _ => ?_,lit⟩
  have := HonestWidths.capped p i
  omega

theorem slots (p : Plan) : (narrow p).slots = p.slots := rfl
theorem gates (p : Plan) : (narrow p).gates = p.gates := rfl

theorem literals (p : Plan) : ∀ k, some k ∈ (narrow p).slots → k < 2^(narrow p).width :=
  (covers p).2

theorem valid (ok : RetainedRecord.Valid p) : RetainedRecord.Valid (narrow p) := by
  obtain ⟨lo,hi,step,lit,scope⟩ := ok
  refine ⟨(aligned p).1,Nat.le_trans (width_le lo step (fun k h => lit (some k) h)) hi,
    (aligned p).2,?_,scope⟩
  rintro (_|k) mem
  · exact Nat.two_pow_pos _
  exact literals p k mem

-- Only checked cells get this sharper range. The new prepare call
-- still tests every supplied word at its own enforced width.
theorem forward (bind : Binds p.slots ins xs) (fit : InRange p xs)
    (pass : Accept p.gates (values xs)) : InRange (narrow p) xs := by
  have ready := prepare_iff.mpr ⟨bind,fit⟩
  have checked : check p ins = true := Record.check_iff.mpr ⟨xs,bind,fit,pass⟩
  refine ⟨?_,fit.2⟩
  intro x hx
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp hx
  have hi : i < p.slots.length := bind.width ▸ (List.getElem?_eq_some_iff.mp atI).choose
  have le := FirstFailure.widen (HonestWidths.honest ready checked i) ((covers p).1 i hi)
  simpa only [narrow,values,List.getElem?_toArray,atI,Option.getD_some] using le

theorem restore (small : width p ≤ p.width) (fit : InRange (narrow p) xs) : InRange p xs :=
  ⟨fun x mem => FirstFailure.widen (fit.1 x mem) small,fit.2⟩

theorem check_iff (small : width p ≤ p.width) :
    check p ins = true ↔ check (narrow p) ins = true := by
  rw [Record.check_iff,Record.check_iff]
  constructor
  · rintro ⟨xs,bind,fit,pass⟩
    exact ⟨xs,bind,forward bind fit pass,pass⟩
  rintro ⟨xs,bind,fit,pass⟩
  exact ⟨xs,bind,restore small fit,pass⟩

theorem prepared_iff (small : width p ≤ p.width) :
    (prepare p ins = some xs ∧ check p ins = true) ↔
    (prepare (narrow p) ins = some xs ∧ check (narrow p) ins = true) := by
  rw [prepare_iff,prepare_iff,← check_iff small]
  constructor
  · rintro ⟨⟨bind,fit⟩,ok⟩
    obtain ⟨ys,other,_,pass⟩ := Record.check_iff.mp ok
    cases bind.unique other
    exact ⟨⟨bind,forward bind fit pass⟩,ok⟩
  rintro ⟨⟨bind,fit⟩,ok⟩
  exact ⟨⟨bind,restore small fit⟩,ok⟩

theorem checkedValues_eq (small : width p ≤ p.width) (ins : List Nat) :
    checkedValues (narrow p) ins = checkedValues p ins := by
  apply Option.ext
  intro cells
  rw [checkedValues_iff,checkedValues_iff]
  exact exists_congr fun xs => by rw [← and_assoc,← and_assoc,prepared_iff small]

theorem kept_width {q : Plan} (keep : LimbPrefix.Keeps p q)
    (lo : 16 ≤ p.width) (step : p.width % 16 = 0)
    (lit : ∀ k, some k ∈ p.slots → k < 2^p.width) : width q ≤ q.width :=
  width_le (by rw [keep.w]; exact lo) (by rw [keep.w]; exact step) (keep.literals lit)

theorem kept_check {q : Plan} (keep : LimbPrefix.Keeps p q)
    (lo : 16 ≤ p.width) (step : p.width % 16 = 0)
    (scope : ∀ g ∈ p.gates, ∀ j ∈ g.reads, j < p.slots.length)
    (lit : ∀ k, some k ∈ p.slots → k < 2^p.width) :
    check p ins = true ↔ check (narrow q) ins = true :=
  (keep.check_iff scope lit).trans (check_iff (kept_width keep lo step lit))

#print axioms aligned
#print axioms covers
#print axioms least
#print axioms width_le
#print axioms valid
#print axioms forward
#print axioms restore
#print axioms prepared_iff
#print axioms checkedValues_eq
#print axioms kept_check
end No.LimbWidthChoice
