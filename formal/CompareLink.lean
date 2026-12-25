import Compare
import ArithmeticLink

/- Transfer the sampled trace result to the original arithmetic record.
   All values, including the scratch suffix, are fixed before sampling. -/
namespace No.Compare
open Record

theorem no_side {p : Plan} (v : Values) : ∀ g ∈ (compile p).gates, Air.side v g := by
  intro g hg
  have ok := ring p.slots.length (p.slots.length+2) p.gates g hg
  cases g <;> simp_all [Ring,Air.side]

def expand (p : Plan) (inputs : List Nat) : Option (List Nat) := do
  let xs ← prepare p inputs
  let full := inputs ++ witness (values xs) p.gates
  if 0 < p.width ∧ check (compile p) full = true then some full else none

theorem expand_iff {p inputs full} :
    expand p inputs = some full ↔
    ∃ xs, prepare p inputs = some xs ∧ 0 < p.width ∧ check p inputs = true ∧
      full = inputs ++ witness (values xs) p.gates := by
  cases h : prepare p inputs with
  | none => simp [expand,h]
  | some xs =>
    by_cases pos : 0 < p.width
    · simp [expand,h,pos,compile_iff h pos]; intro _; exact eq_comm
    · simp [expand,h,pos]

theorem frequent {p inputs xs scratch ys qs}
    (ready : prepare p inputs = some xs) (positive : 0 < p.width)
    (compiled : prepare (compile p) (inputs ++ scratch) = some ys)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (compile p).gates (values ys) q)
    (many : (Bridge.bits p.width (compile p).gates - 1) / 253 < qs.length) :
    check p inputs = true ∧ scratch = witness (values xs) p.gates := by
  apply (compile_iff ready positive scratch).mp
  cases verdict : check (compile p) (inputs ++ scratch) with
  | true => rfl
  | false =>
    exact False.elim (Nat.not_le.mpr many (SampledTrace.rejected compiled verdict sep large passes))

theorem frequent_evidence {p inputs xs scratch ys qs query formula}
    (source : Source.certified query p formula = true)
    (ready : prepare p inputs = some xs) (positive : 0 < p.width)
    (compiled : prepare (compile p) (inputs ++ scratch) = some ys)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt (compile p).gates (values ys) q)
    (many : (Bridge.bits p.width (compile p).gates - 1) / 253 < qs.length) :
    ArithmeticLink.link query p formula inputs (ArithmeticLink.formula (values xs) formula) .decide
      = true := by
  have checked := (frequent ready positive compiled sep large passes many).1
  exact ArithmeticLink.link_iff.mpr ⟨xs,ready,source,checked,rfl,rfl⟩

-- Recover original private inputs by the public slot layout. Check
-- the *supplied* compiled plan against the verifier's actual expansion.
def linked (q : Source.Query) (p : Plan) (f : Scalar.Formula) (expanded : Plan)
    (full : List Nat) (a t : Explicit.Raw) :=
  let orig := full.take (p.slots.count none)
  match prepare p orig with
  | none => false
  | some xs =>
    decide (0 < p.width ∧ expanded = compile p) && Source.certified q p f &&
      check expanded full && decide (a = ArithmeticLink.formula (values xs) f ∧ t = Explicit.Raw.decide)

theorem recover {q p f expanded full a t}
    (pass : linked q p f expanded full a t = true) :
    let orig := full.take (p.slots.count none)
    expanded = compile p ∧ expand p orig = some full ∧
      ArithmeticLink.link q p f orig a t = true := by
  let n := p.slots.count none
  unfold linked at pass
  dsimp only at pass ⊢
  cases ready : prepare p (full.take n) with
  | none => simp [n] at ready; simp [ready] at pass
  | some xs =>
    simp only [n] at ready
    rw [ready] at pass
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨⟨⟨positive,rfl⟩,valid⟩,checked⟩,rfl,rfl⟩ := pass
    have both := (compile_iff ready positive (full.drop n)).mp (by simpa [n] using checked)
    have eq : full = full.take n ++ witness (values xs) p.gates := by
      rw [← both.2,List.take_append_drop]
    exact ⟨rfl,expand_iff.mpr ⟨xs,ready,positive,both.1,eq⟩,
      ArithmeticLink.link_iff.mpr ⟨xs,ready,valid,both.1,rfl,rfl⟩⟩

#print axioms recover
#print axioms no_side
#print axioms expand_iff
#print axioms frequent
#print axioms frequent_evidence
end No.Compare
