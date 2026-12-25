import Std

/- Signed arithmetic progressions at the two original source slots.
   Each integer parameter denotes one candidate pair. -/
namespace No

structure Progression where
  step : Int
  offset : Int

namespace Progression

def eval (p : Progression) (t : Int) := p.step*t + p.offset

-- A witnessed run intersection can supply a more useful origin for
-- the subsequent test. Shift both slots by the same parameter.
def rebase (p : Progression) (k : Int) : Progression := ⟨p.step,p.eval k⟩

theorem eval_rebase (p : Progression) (k t : Int) :
    (p.rebase k).eval t = p.eval (k+t) := by
  simp only [rebase,eval,Int.mul_add]
  omega

theorem rebase_iff (l r : Progression) (k x y : Int) :
    (∃ t, (l.rebase k).eval t = x ∧ (r.rebase k).eval t = y) ↔
      ∃ t, l.eval t = x ∧ r.eval t = y := by
  simp only [eval_rebase]
  constructor
  · rintro ⟨t,h⟩; exact ⟨_,h⟩
  · rintro ⟨t,h⟩
    exact ⟨t-k,by rwa [show k+(t-k) = t by omega]⟩

structure Bezout where
  g : Int
  u : Int
  v : Int

def admissible (limit : Nat) (a b c d : Int) :=
  decide (a ≠ 0 ∧ c ≠ 0 ∧ a.natAbs ≤ limit ∧ b.natAbs ≤ limit ∧
    c.natAbs ≤ limit ∧ d.natAbs ≤ limit ∧ (d-b).natAbs ≤ limit)

def Bezout.fits (limit : Nat) (w : Bezout) :=
  decide (w.g.natAbs ≤ limit ∧ w.u.natAbs ≤ limit ∧ w.v.natAbs ≤ limit)

def fits (limit : Nat) (p : Progression) :=
  decide (p.step.natAbs ≤ limit ∧ p.offset.natAbs ≤ limit)

def Bezout.valid (w : Bezout) (a c : Int) :=
  0 < w.g ∧ w.u*a + w.v*c = w.g ∧ w.g ∣ a ∧ w.g ∣ c

instance (w : Bezout) (a c : Int) : Decidable (w.valid a c) := by
  unfold Bezout.valid
  infer_instance

-- Outer failure leaves the original comparison unresolved. Only the
-- nonzero remainder of the checked affine difference refutes equality.
def solve (limit : Nat) (a b c d : Int) (w : Bezout) :
    Option (Option (Progression × Progression)) := do
  guard (admissible limit a b c d && w.fits limit)
  guard (w.valid a c)
  if ¬w.g ∣ (d-b) then return none
  -- Reduce the first origin before storing either. A large common
  -- translation can make the initial particular solution much wider.
  let x₀ := (w.u*((d-b)/w.g)) % (c/w.g)
  let n := a*x₀ - (d-b)
  guard (c ∣ n)
  let l : Progression := ⟨c/w.g,x₀⟩
  let r : Progression := ⟨a/w.g,n/c⟩
  guard (l.fits limit && r.fits limit)
  return some (l,r)

private def positive (p : Bezout) : Bezout :=
  if p.g < 0 then ⟨-p.g,-p.u,-p.v⟩ else p

private def reduce (p q : Bezout) : Bezout :=
  let quotient := p.g / q.g
  ⟨p.g % q.g,p.u - quotient*q.u,p.v - quotient*q.v⟩

-- Each signed remainder consumes one step. Only retained coefficients
-- have to fit the same limit as the initial equation.
private def run (limit : Nat) (p q : Bezout) (work : Nat) : Option Bezout × Nat :=
  if q.g = 1 then (some q,work)
  else if q.g = 0 ∨ p.g = 1 then (some (positive p),work)
  else match work with
    | 0 => (none,0)
    | n+1 =>
      let r := reduce p q
      if r.fits limit then run limit q r n else (none,n)

def canonical (limit work : Nat) (a c : Int) : Option Bezout × Nat :=
  run limit ⟨a,1,0⟩ ⟨c,0,1⟩ work

private theorem run_le (limit work : Nat) (p q : Bezout) : (run limit p q work).2 ≤ work := by
  induction work generalizing p q with
  | zero => rw [run]; split <;> first | exact Nat.le_refl _ | split <;> exact Nat.le_refl _
  | succ n ih =>
    rw [run]
    split <;> try exact Nat.le_refl _
    split <;> try exact Nat.le_refl _
    dsimp only
    split
    · exact Nat.le_succ_of_le (ih _ _)
    · exact Nat.le_succ n

theorem canonical_le (limit work : Nat) (a c : Int) : (canonical limit work a c).2 ≤ work :=
  run_le limit work _ _

variable {limit work : Nat} {a b c d x y : Int} {l r : Progression} {w : Bezout}

theorem solve_none (hit : solve limit a b c d w = some none) (x y : Int) :
    a*x + b ≠ c*y + d := by
  obtain ⟨_,_,after⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,signed,rest⟩ := Option.bind_eq_some_iff.mp after
  have ok : w.valid a c := by simpa [guard] using signed
  split at rest
  · next gap =>
    intro same
    have scale : d-b = a*x-c*y := by omega
    apply gap
    rw [scale]
    exact Int.dvd_sub (Int.dvd_trans ok.2.2.1 (Int.dvd_mul_right ..))
      (Int.dvd_trans ok.2.2.2 (Int.dvd_mul_right ..))
  · simp [Option.bind_eq_some_iff] at rest

private theorem step_ne {g p : Int} (dvd : g ∣ p) (nonzero : p ≠ 0) : p / g ≠ 0 := by
  intro zero
  exact nonzero (by rw [← Int.mul_ediv_cancel_of_dvd dvd,zero,Int.mul_zero])

private theorem direction (ok : w.valid a c) :
    a*(c/w.g) = c*(a/w.g) := by
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt ok.1)
  rw [Int.mul_left_comm w.g a,Int.mul_ediv_cancel_of_dvd ok.2.2.2,
    Int.mul_left_comm w.g c,Int.mul_ediv_cancel_of_dvd ok.2.2.1,Int.mul_comm]

-- A checked origin can be shifted without losing any integral pair.
-- Recover the parameter in the original signed coordinates.
theorem origin_iff (ok : w.valid a c) {x₀ y₀ : Int} (base : a*x₀+b = c*y₀+d)
    (x y : Int) : a*x+b = c*y+d ↔
      ∃ t, c/w.g*t + x₀ = x ∧ a/w.g*t + y₀ = y := by
  constructor
  · intro same
    have scale : a*(x-x₀) = c*(y-y₀) := by grind
    let t := w.u*(y-y₀) + w.v*(x-x₀)
    obtain ⟨positive,relation,left,right⟩ := ok
    have fst : c/w.g*t = x-x₀ := by
      apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt positive)
      rw [← Int.mul_assoc,Int.mul_ediv_cancel_of_dvd right,←relation]
      calc
        _ = w.u*(c*(y-y₀)) + w.v*c*(x-x₀) := by unfold t;grind
        _ = _ := by rw [← scale];grind
    have snd : a/w.g*t = y-y₀ := by
      apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt positive)
      rw [← Int.mul_assoc,Int.mul_ediv_cancel_of_dvd left,←relation]
      calc
        _ = w.u*a*(y-y₀) + w.v*(a*(x-x₀)) := by unfold t;grind
        _ = _ := by rw [scale];grind
    exact ⟨t,by omega,by omega⟩
  · rintro ⟨t,rfl,rfl⟩
    rw [Int.mul_add,Int.mul_add c,←Int.mul_assoc a,←Int.mul_assoc c,direction ok]
    omega

-- The second origin still has an exact signed quotient after reducing
-- the first modulo the stride. This operation spends no search steps.
theorem normalized (ok : w.valid a c) (gap : w.g ∣ d-b) :
    c ∣ a*((w.u*((d-b)/w.g)) % (c/w.g)) - (d-b) := by
  let q := (d-b)/w.g
  let n := w.u*q
  have initial : a*n - (d-b) = c*(-(w.v*q)) := by
    have eq : (w.u*a + w.v*c)*q = d-b := by
      rw [ok.2.1];exact Int.mul_ediv_cancel_of_dvd gap
    unfold n
    rw [←eq]
    grind
  have reduced : a*(n % (c/w.g)) - (d-b) =
      (a*n - (d-b)) - a*(c/w.g)*(n/(c/w.g)) := by
    rw [Int.emod_def]
    grind
  change c ∣ a*(n % (c/w.g)) - (d-b)
  rw [reduced,initial,direction ok,Int.mul_assoc c (a/w.g)]
  exact Int.dvd_sub (Int.dvd_mul_right ..) (Int.dvd_mul_right ..)

theorem solve_ok (hit : solve limit a b c d w = some (some (l,r))) :
    l.step ≠ 0 ∧ r.step ≠ 0 ∧ ∀ x y, a*x+b = c*y+d ↔ ∃ t, l.eval t = x ∧ r.eval t = y := by
  obtain ⟨_,start,after⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,signed,rest⟩ := Option.bind_eq_some_iff.mp after
  have ok : w.valid a c := by simpa [guard] using signed
  simp [guard,admissible] at start
  split at rest
  · cases rest
  next possible =>
    have gap : w.g ∣ d-b := Classical.byContradiction possible
    simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_some] at rest
    obtain ⟨_,origin,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj done))
    refine ⟨step_ne ok.2.2.2 start.2.1,step_ne ok.2.2.1 start.1,?_⟩
    let x₀ := (w.u*((d-b)/w.g)) % (c/w.g)
    have exactDiv : c ∣ a*x₀-(d-b) := normalized ok gap
    have base : a*x₀+b = c*((a*x₀-(d-b))/c)+d := by
      rw [Int.mul_ediv_cancel_of_dvd exactDiv]
      omega
    exact origin_iff ok base

-- A refusal can interrupt any prefix. A returned certificate stops
-- at a zero divisor or at the first positive unit, including at entry.
inductive Paid : Int → Int → Bool → Nat → Prop where
  | halt {p q} : Paid p q false 0
  | done {p q} : q = 0 ∨ p = 1 ∨ q = 1 → Paid p q true 0
  | step {p q ok n} : q ≠ 0 → p ≠ 1 → q ≠ 1 → Paid q (p%q) ok n → Paid p q ok (n+1)

theorem canonical_paid (limit work : Nat) (a c : Int) :
    Paid a c (canonical limit work a c).1.isSome
      (work - (canonical limit work a c).2) := by
  suffices ∀ p q : Bezout, Paid p.g q.g (run limit p q work).1.isSome
      (work - (run limit p q work).2) from this ⟨a,1,0⟩ ⟨c,0,1⟩
  induction work with
  | zero =>
    intro p q
    rw [run]
    split
    · next unit => exact .done (by omega)
    split
    · next stop => exact .done (by omega)
    · exact .halt
  | succ n ih =>
    intro p q
    rw [run]
    split
    · next unit => simpa using (Paid.done (p:=p.g) (q:=q.g) (by omega))
    split
    · next stop => simpa using (Paid.done (p:=p.g) (q:=q.g) (by omega))
    dsimp only
    split
    · have less := run_le limit n q (reduce p q)
      rw [Nat.succ_sub less]
      exact .step (by omega) (by omega) (by omega) (ih q (reduce p q))
    · simp only [Nat.add_sub_cancel_left]
      exact .step (by omega) (by omega) (by omega) .halt

-- The two current rows remain integer combinations of a and c.
-- A common divisor of the rows also divides the original coefficients.
private structure Rows (a c : Int) (limit : Nat) (p q : Bezout) : Prop where
  left : p.u*a + p.v*c = p.g
  right : q.u*a + q.v*c = q.g
  common : ∀ n, n ∣ p.g → n ∣ q.g → n ∣ a ∧ n ∣ c
  nonzero : p.g ≠ 0
  first : p.fits limit
  second : q.fits limit

private theorem Rows.next {p q} (old : Rows a c limit p q) (nz : q.g ≠ 0)
    (fits : (reduce p q).fits limit) : Rows a c limit q (reduce p q) := by
  refine ⟨old.right,?_,?_,nz,old.second,fits⟩
  · simp only [reduce]
    calc
      _ = p.u*a + p.v*c - p.g/q.g*(q.u*a + q.v*c) := by grind
      _ = p.g % q.g := by rw [old.left,old.right,Int.emod_def,Int.mul_comm]
  · intro n left right
    apply old.common n _ left
    have h := Int.dvd_add right (Int.dvd_trans left (Int.dvd_mul_left (p.g/q.g) q.g))
    simpa only [reduce,Int.emod_add_ediv_mul] using h

private theorem generated {work : Nat} {p q : Bezout} (state : Rows a c limit p q)
    (made : (run limit p q work).1 = some w) : w.valid a c ∧ w.fits limit := by
  rw [run.eq_def] at made
  split at made
  · next one =>
    cases made
    exact ⟨⟨by omega,state.right,by simp [one],by simp [one]⟩,state.second⟩
  split at made
  · next stop =>
    cases made
    have div : p.g ∣ a ∧ p.g ∣ c := by
      rcases stop with zero|one
      · exact state.common _ (Int.dvd_refl _) (by simp [zero])
      · simp [one]
    have nz := state.nonzero
    unfold positive
    split
    · next neg =>
      refine ⟨⟨by dsimp;omega,?_,by simpa using div.1,by simpa using div.2⟩,?_⟩
      · simp [Int.neg_mul,←Int.neg_add,state.left]
      · simpa [Bezout.fits] using state.first
    · exact ⟨⟨by omega,state.left,div⟩,state.first⟩
  next go =>
    cases work with
    | zero => contradiction
    | succ n =>
      dsimp only at made
      split at made <;> try contradiction
      next fit => exact generated (work:=n) (state.next (by omega) fit) made
termination_by work

theorem canonical_ok (valid : admissible limit a b c d)
    (made : (canonical limit work a c).1 = some w) : w.valid a c ∧ w.fits limit := by
  simp [admissible] at valid
  have pos : 0 < a.natAbs := Int.natAbs_pos.mpr valid.1
  apply generated (p:=⟨a,1,0⟩) (q:=⟨c,0,1⟩) _ made
  exact ⟨by simp,by simp,fun _ l r => ⟨l,r⟩,valid.1,
    by simp [Bezout.fits];omega, by simp [Bezout.fits];omega⟩

#print axioms rebase_iff
#print axioms origin_iff
#print axioms normalized
#print axioms solve_ok
#print axioms solve_none
#print axioms canonical_le
#print axioms canonical_paid
#print axioms canonical_ok
end Progression
end No
