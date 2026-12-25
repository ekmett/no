import Footprint

/- Two natural numbers track a footprint of arbitrary width. A repeated
   linear use can carry into a different bit of the weight. Carries strictly
   reduce binary population while the occurrence count is unchanged. -/
namespace No.UseCount
open Usage Footprint

structure Pair where
  weight : Nat
  count : Nat
  deriving DecidableEq

-- The local equations use only addition, equality and public constants.
-- A read index counts linear binders, as in Quantitative.lookup.
inductive Cert : Flow → Pair → Prop
  | skip : Cert .skip ⟨0,0⟩
  | erased : Cert (.erased b) ⟨0,0⟩
  | read (i : Nat) : Cert (.read i) ⟨2^i,1⟩
  | seq {a b x y} : Cert a x → Cert b y →
      Cert (.seq a b) ⟨x.weight + y.weight, x.count + y.count⟩
  | alt {a b x} : Cert a x → Cert b x → Cert (.alt a b) x
  | many {f} : Cert f ⟨0,0⟩ → Cert (.many f) ⟨0,0⟩
  | bind {f x} : Cert f ⟨x.weight + x.weight + 1, x.count + 1⟩ → Cert (.bind f) x

def bits (w : Nat) : Counts
  | 0 => w % 2
  | i+1 => bits (w/2) i

def population (w : Nat) : Nat :=
  if w = 0 then 0 else w % 2 + population (w/2)
termination_by w

@[simp] theorem bits_zero : bits 0 = zero := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => simpa only [bits, Nat.zero_div] using ih

@[simp] theorem pop_zero : population 0 = 0 := by rw [population, if_pos rfl]

theorem pop_step (w : Nat) : population w = w % 2 + population (w/2) := by
  by_cases h : w = 0
  · subst w; simp
  · rw [population, if_neg h]

theorem pop_pow (i : Nat) : population (2^i) = 1 := by
  induction i with
  | zero => rw [pop_step]; simp
  | succ i ih =>
    rw [Nat.pow_succ', pop_step]
    simp [ih]

theorem bits_pow (i : Nat) : bits (2^i) = Footprint.singleton i := by
  funext j
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [bits, Footprint.singleton, Footprint.zero]
  | succ i ih =>
    rw [Nat.pow_succ']
    cases j with
    | zero => simp [bits, Footprint.singleton]
    | succ j => simp [bits, ih, Footprint.singleton]

theorem pop_succ (w : Nat) : population (w+1) ≤ population w + 1 := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    rw [pop_step (w+1), pop_step w]
    by_cases h : w % 2 = 0
    · rw [show (w+1)/2 = w/2 by omega]; omega
    · rw [show (w+1)/2 = w/2+1 by omega]
      have := ih (w/2) (by omega)
      omega

-- The low-column carry creates a strict deficit: there are two
-- occurrences, and the increment of the higher columns costs at most one.
theorem addition (a b : Nat) :
    population (a+b) ≤ population a + population b ∧
    (population (a+b) = population a + population b ↔ disjoint (bits a) (bits b)) ∧
    (disjoint (bits a) (bits b) → bits (a+b) = merge (bits a) (bits b)) := by
  generalize hm : a+b = m
  induction m using Nat.strongRecOn generalizing a b with
  | ind m ih =>
    subst m
    by_cases empty : a+b = 0
    · obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp [disjoint, Footprint.zero]; rfl
    obtain ⟨le, eq, plus⟩ := ih (a/2+b/2) (by omega) (a/2) (b/2) rfl
    rw [pop_step (a+b), pop_step a, pop_step b]
    by_cases carry : a%2 + b%2 = 2
    · rw [show (a+b)/2 = (a/2+b/2)+1 by omega]
      have inc := pop_succ (a/2+b/2)
      have overlap : ¬ disjoint (bits a) (bits b) := by
        intro h
        have low := h 0
        simp only [bits] at low
        omega
      exact ⟨by omega, ⟨fun _ => by omega,fun h => (overlap h).elim⟩,
        fun h => (overlap h).elim⟩
    · rw [show (a+b)/2 = a/2+b/2 by omega, show (a+b)%2 = a%2+b%2 by omega]
      have tail (h : disjoint (bits a) (bits b)) : disjoint (bits (a/2)) (bits (b/2)) :=
        fun i => h (i+1)
      refine ⟨by omega, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
      · have sep := eq.mp (by omega)
        intro i
        cases i with
        | zero => simp only [bits]; omega
        | succ i => exact sep i
      · have := eq.mpr (tail h); omega
      · funext i
        cases i with
        | zero => simp only [bits, merge]; omega
        | succ i =>
          simp only [bits, merge]
          rw [show (a+b)/2 = a/2+b/2 by omega, plus (tail h)]
          rfl

theorem pop_bind (m : Nat) : population (m+m+1) = population m + 1 := by
  rw [pop_step (m+m+1), show (m+m+1)/2 = m by omega]; omega

theorem Cert.lower_bound {f x} (h : Cert f x) : population x.weight ≤ x.count := by
  induction h with
  | skip | many | erased => simp
  | read => simp [pop_pow]
  | @seq a b x y _ _ l r =>
    exact Nat.le_trans (addition x.weight y.weight).1 (Nat.add_le_add l r)
  | alt _ _ l _ => exact l
  | bind _ body => simpa only [pop_bind, Nat.add_le_add_iff_right] using body

-- A count tight at the root must be tight at every child. At a sequence,
-- tightness forces both child bounds and disjointness of their footprints.
theorem Cert.tight {f x} (h : Cert f x) (bound : population x.weight = x.count) :
    Uses f (bits x.weight) := by
  induction h with
  | skip => rw [bits_zero]; exact .skip
  | erased => rw [bits_zero]; exact .erased
  | read i => rw [bits_pow]; exact .read
  | @seq a b x y hx hy l r =>
    obtain ⟨le,eq,plus⟩ := addition x.weight y.weight
    have lb := hx.lower_bound
    have rb := hy.lower_bound
    change population (x.weight+y.weight) = x.count+y.count at bound
    have disj := eq.mp (by omega)
    rw [plus disj]
    exact .seq (l (by omega)) (r (by omega)) disj
  | alt _ _ l r => exact .alt (l bound) (r bound)
  | many _ body =>
    rw [bits_zero]
    have none := body pop_zero
    rw [bits_zero] at none
    exact .many none
  | @bind f x _ body =>
    have used := body (show population (x.weight+x.weight+1) = x.count+1 by rw [pop_bind, bound])
    have head : bits (x.weight+x.weight+1) 0 = 1 := by rw [bits]; omega
    have tail : lower (bits (x.weight+x.weight+1)) = bits x.weight := by
      funext i; rw [lower, bits, show (x.weight+x.weight+1)/2 = x.weight by omega]
    rw [← tail]
    exact .bind used head

theorem sound {f} (h : Cert f ⟨0,0⟩) : Uses f zero := by
  have valid := h.tight pop_zero
  rwa [bits_zero] at valid

-- To share a pair of numbers across two additive alternatives, extensional
-- equality of footprints must imply equality of the weights they encode.
theorem bits_injective {a b : Nat} (he : bits a = bits b) : a = b := by
  generalize hm : a+b = m
  induction m using Nat.strongRecOn generalizing a b with
  | ind m ih =>
    subst m
    by_cases e : a+b = 0
    · omega
    have high : bits (a/2) = bits (b/2) := funext fun i => congrFun he (i+1)
    have := ih (a/2+b/2) (by omega) high rfl
    have low := congrFun he 0
    simp only [bits] at low
    omega

-- Erased arguments are checked for scope and type separately. Their
-- flows have empty footprints even for references blocked in live code.
def Supported : Flow → Prop
  | .skip | .read _ | .erased _ => True
  | .seq x y | .alt x y => Supported x ∧ Supported y
  | .bind x | .many x => Supported x
  | .blocked => False

theorem complete {f x} (h : Uses f x) (shape : Supported f) :
    ∃ w, bits w = x ∧ Cert f ⟨w, population w⟩ := by
  induction h with
  | skip => exact ⟨0,bits_zero,by rw [pop_zero]; exact .skip⟩
  | @read i => exact ⟨2^i, bits_pow i, by rw [pop_pow]; exact .read i⟩
  | seq _ _ sep l r =>
    obtain ⟨x,rfl,hx⟩ := l shape.1
    obtain ⟨y,rfl,hy⟩ := r shape.2
    obtain ⟨_,tight,plus⟩ := addition x y
    refine ⟨x+y,plus sep,?_⟩
    rw [tight.mpr sep]; exact .seq hx hy
  | alt _ _ l r =>
    obtain ⟨x,rfl,hx⟩ := l shape.1
    obtain ⟨y,eq,hy⟩ := r shape.2
    obtain rfl := bits_injective eq
    exact ⟨_,rfl,.alt hx hy⟩
  | many _ body =>
    obtain ⟨x,eq,hx⟩ := body shape
    obtain rfl := bits_injective (eq.trans bits_zero.symm)
    rw [pop_zero] at hx
    exact ⟨0,bits_zero,by rw [pop_zero]; exact .many hx⟩
  | erased => exact ⟨0,bits_zero,by rw [pop_zero]; exact .erased⟩
  | bind _ head body =>
    obtain ⟨x,rfl,hx⟩ := body shape
    have odd : x%2 = 1 := head
    refine ⟨x/2,funext fun _ => rfl, .bind ?_⟩
    change Cert _ ⟨x/2+x/2+1, population (x/2)+1⟩
    rw [show x/2+x/2+1=x by omega, show population (x/2)+1 = population x by
      rw [pop_step x, odd]; omega]
    exact hx

theorem exact_iff {f} (shape : Supported f) : Cert f ⟨0,0⟩ ↔ Uses f zero := by
  refine ⟨sound,fun h => ?_⟩
  obtain ⟨w,eq,hw⟩ := complete h shape
  obtain rfl := bits_injective (eq.trans bits_zero.symm)
  rwa [pop_zero] at hw

theorem run_iff {f} (shape : Supported f) :
    Cert f ⟨0,0⟩ ↔ run f [] = some [] := by
  have empty : full 0 = zero := by
    funext i
    simp [full, units, zero]
  rw [exact_iff shape, ← empty]
  exact (exhausts 0 f).symm

-- Three copies of the inner binder produce weight 3, just like a valid
-- use of each of the two binders. Only the former leaves a nonzero count.
private def nested (arg : Flow) := Flow.bind (.bind (.seq (.read 0) arg))

example : Cert (nested (.read 1)) ⟨0,0⟩ :=
  .bind (x := ⟨0,0⟩) (.bind (x := ⟨1,1⟩) (.seq (.read 0) (.read 1)))

private def reused := nested (.seq (.read 0) (.read 0))

example : Cert reused ⟨0,1⟩ :=
  .bind (x := ⟨0,1⟩) (.bind (x := ⟨1,2⟩) (.seq (.read 0) (.seq (.read 0) (.read 0))))

example : ¬ Cert reused ⟨0,0⟩ := by
  rw [run_iff (show Supported reused by simp [Supported, reused, nested])]
  decide

#guard population (2^255 + 2^255) = 1
#guard population (2^255 + 2^254) = 2

#print axioms run_iff
#print axioms complete
#print axioms exact_iff
#print axioms addition
#print axioms Cert.lower_bound
#print axioms Cert.tight
#print axioms sound
end No.UseCount
