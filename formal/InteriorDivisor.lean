import ProducerSections
import QuadraticMinimum

/- A derived divisor may be used only on the physical pivot whose
   retained definitions explain it. Its least legal magnitude bounds
   the quotient before any alternative producer is allowed to fire. -/
namespace No.DirectedBounds.Divisor
open AffineView (Assignment)
open QuadraticOrigin (Form)
open RankedRuns (Normal values)
open Exterior (Cells interior projected)
open QuadraticMinimum (positions minimum minimum_ok)

abbrev Fields := Nat → Option (Option Nat × Form)
abbrev Cache := Std.HashMap Nat Nat

def cells (fields : Fields) : Cells := fun i =>
  (fields i).map fun (owner,f) => ⟨owner,f.raw⟩

def candidate (s : Source) (fields : Fields) (i : Nat) : Option Form := do
  guard (i ≠ s.seed ∧ s.literals[i]?.isNone)
  let (owner,f) ← fields i
  guard (owner = some s.seed)
  return f

-- The caller has already paid for discovering the profile cuts.
-- Charge one additional visit per distinct endpoint. A hit reuses
-- either a positive bound or a witnessed zero without new visits.
def inspect (s : Source) (fields : Fields) (cache : Cache)
    (i work : Nat) : Option (Cache × Nat) := do
  if cache.contains i then return (cache,work)
  let f ← candidate s fields i
  let count := (positions f s.runs).length
  guard (count ≤ work)
  let d ← minimum f s.runs
  return (cache.insert i d,work-count)

def Sound (s : Source) (fields : Fields) (cache : Cache) :=
  ∀ i m, cache[i]? = some m → interior s (cells fields) i = true ∧
    ∀ x ∈ values s.runs, m ≤ (projected s (cells fields) x i).natAbs

variable {s : Source} {fields : Fields} {cache next : Cache}
  {n m i : Nat} {f : Form}

theorem empty (s fields) : Sound s fields ∅ := by simp [Sound]

private theorem candidate_ok (normal : Normal s.runs)
    (hit : candidate s fields i = some f) (yes : minimum f s.runs = some m) :
    interior s (cells fields) i = true ∧
    ∀ x ∈ values s.runs, m ≤ (projected s (cells fields) x i).natAbs := by
  simp [candidate,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨_,unbound⟩,read⟩ := hit
  simp [guard,cells,interior,Exterior.formula,projected,unbound,read,QuadraticOrigin.raw_eval]
  exact fun _ h => minimum_ok normal yes h

theorem inspect_ok (normal : Normal s.runs) (sound : Sound s fields cache)
    (step : inspect s fields cache i n = some (next,m)) :
    Sound s fields next ∧
    ((i ∈ cache ∧ next = cache ∧ n = m) ∨
      (i ∉ cache ∧ ∃ f d, candidate s fields i = some f ∧ minimum f s.runs = some d ∧
        next = cache.insert i d ∧ n = (positions f s.runs).length + m)) := by
  unfold inspect at step
  split at step
  · next hit =>
    cases step
    exact ⟨sound,.inl ⟨by simpa using hit,rfl,rfl⟩⟩
  next miss =>
    simp [guard,Option.bind_eq_some_iff] at step
    obtain ⟨p,hit,le,d,low,rfl,rfl⟩ := step
    refine ⟨?_,.inr ⟨by simpa using miss,p,d,hit,low,rfl,by omega⟩⟩
    intro j value known
    rw [Std.HashMap.getElem?_insert] at known
    split at known
    · next eq =>
      cases beq_iff_eq.mp eq
      cases Option.some.inj known
      exact candidate_ok normal hit low
    · exact sound _ _ known

def lower (cache : Cache) (i : Nat) := cache[i]?.getD 0

def enabled (s : Source) (cache : Cache) (i : Nat) :=
  s.nonzero i || lower cache i != 0

-- This certificate also checks every original equation inside the
-- component. The ordinary writer count alone cannot authorize a
-- reverse product through a derived value.
theorem protectedWrites {eqs t r limit} {v : Assignment}
    (legal : s.Legal v) (sound : Sound s fields cache)
    (retained : Exterior.retained s (cells fields) eqs = true)
    (cert : Exterior.Approval eqs s limit (interior s (cells fields)) (enabled s cache)
      t r (lower cache)) :
    Sections.Protected eqs v (fun i => known t i = true) limit := by
  have base := Exterior.retained_ok retained legal
  let w := projected s (cells fields) (v s.seed)
  have live : ∀ i, enabled s cache i = true →
      interior s (cells fields) i = true ∧ w i ≠ 0 ∧ lower cache i ≤ (w i).natAbs := by
    intro j hit
    by_cases zero : lower cache j = 0
    · have src : s.nonzero j = true := by simpa [enabled,zero] using hit
      exact ⟨cert.inputs j (Exterior.known_nonzero cert.start j src),
        base.legal.awake j src,zero ▸ Nat.zero_le _⟩
    cases read : cache[j]? with
    | none => simp [lower,read] at zero
    | some d =>
      have same : lower cache j = d := by simp [lower,read]
      obtain ⟨inside,all⟩ := sound _ _ read
      have le : d ≤ (w j).natAbs := all _ legal.member
      exact ⟨inside,by omega,by omega⟩
  intro xs steps used j hit
  exact ((Exterior.safeWith cert live legal base steps used).1 j hit).2.2

-- The actual ranks are -4 and 4. The hull of 2*x crosses zero,
-- but its least legal magnitude is 8. Thus (2*x)*z=(x*x)^2 gives
-- |z| ≤ 32. A nonzero flag alone leaves the final RHS too wide.
#guard Id.run do
  let s : Source := ⟨0,[⟨-4,-4⟩,⟨4,4⟩],∅⟩
  let fs : Fields := fun i => match i with
    | 0 => some (some 0,⟨⟨1,0,0⟩,0,0⟩)
    | 1 => some (some 0,⟨⟨2,0,0⟩,0,0⟩)
    | 2 => some (some 0,⟨⟨0,1,0⟩,0,0⟩)
    | _ => none
  let es : Array Separator.Producer :=
    #[⟨.add,0,0,1⟩,⟨.mul,0,0,2⟩,⟨.mul,2,2,3⟩,⟨.mul,1,4,3⟩]
  let some (c,work) := inspect s fs ∅ 1 3 | return false
  let some (_,left) := inspect s fs c 1 work | return false
  let run := fun cut => Exterior.checkWith es s 256 (interior s (cells fs))
    (enabled s c) [0,1,2,3] 14 cut
  let some (_,result) := run (lower c) | return false
  let some z := result.bounds[4]? | return false
  return work == 1 && left == work && lower c 1 == 8 && Exterior.retained s (cells fs) es &&
    (run (fun _ => 0)).isNone && z.low == some (-32) && z.high == some 32

-- Restoring a removed zero disables the same shifted multiplier.
#guard Id.run do
  let h : Int := 2^270 + 3
  let f : Form := ⟨⟨0,1,-1⟩,h,0⟩
  let sparse : Source := ⟨0,[⟨h-4,h-2⟩,⟨h,h⟩,⟨h+2,h+4⟩],∅⟩
  let full := {sparse with runs := [⟨h-4,h+4⟩]}
  let some (a,_) := inspect sparse (fun _ => some (some 0,f)) ∅ 1 10 | return false
  let some (b,_) := inspect full (fun _ => some (some 0,f)) ∅ 1 10 | return false
  return lower a 1 == 1 && !enabled full b 1 &&
    (inspect sparse (fun _ => some (some 2,f)) ∅ 1 10).isNone

#print axioms inspect_ok
#print axioms protectedWrites
end No.DirectedBounds.Divisor
