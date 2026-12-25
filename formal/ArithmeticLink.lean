import Source
import CoreText

/- A graph link compares the syntax of the instantiated formula,
   including the order of operations. Only after this comparison may
   the core reader compute the natural indices of LT and NE. -/
namespace No.ArithmeticLink
open No.Explicit No.Scalar

def expr (w : Values) : Expr → Raw
  | .arg i => .num (w i)
  | .literal _ n => .num n
  | .add _ x y => .app (.app .add (expr w x)) (expr w y)
  | .mul _ x y => .app (.app .mul (expr w x)) (expr w y)

def formula (w : Values) : Formula → Raw
  | .atom .lt x y => .app (.app .lt (expr w x)) (expr w y)
  | .atom .ne x y => .app (.app .ne (expr w x)) (expr w y)
  | .atom .notLT x y => .neg (.app (.app .lt (expr w x)) (expr w y))
  | .atom .notNE x y => .neg (.app (.app .ne (expr w x)) (expr w y))
  | .both p q => .both (formula w p) (formula w q)

theorem eval_expr (w e) : numeral (expr w e) = some (eval w e) := by
  induction e <;> simp_all [expr,numeral,eval]

theorem read_formula (w p) : readTy [] (formula w p) = some (claim w p) := by
  induction p with
  | both _ _ i j => simp [formula,readTy,i,j,claim]
  | atom r x y => cases r <;> simp [formula,readTy,eval_expr,claim,object]

theorem explicit_iff (w p) :
    (verify (formula w p) .decide).isSome = true ↔
      Quantitative.closed (claim w p) .decide = true := by
  cases h : Levels.accepts (claim w p) .decide <;>
    simp [verify,read_formula,infer,corresponds,clean,h,← Levels.accepts_eq,guard]

def link (q : Source.Query) (plan : Record.Plan) (p : Formula) (inputs : List Nat)
    (a t : Raw) : Bool :=
  match Record.prepare plan inputs with
  | none => false
  | some xs =>
    Source.certified q plan p && Record.check plan inputs &&
      decide (a = formula (Record.values xs) p ∧ t = .decide) && (verify a t).isSome

theorem link_iff {q plan p inputs a t} :
    link q plan p inputs a t = true ↔
    ∃ xs, Record.prepare plan inputs = some xs ∧ Source.certified q plan p = true ∧
      Record.check plan inputs = true ∧ a = formula (Record.values xs) p ∧ t = .decide := by
  unfold link
  cases h : Record.prepare plan inputs with
  | none => simp
  | some xs =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq,exists_eq_left']
    constructor
    · rintro ⟨⟨⟨cert,accepted⟩,eq⟩,_⟩
      exact ⟨cert,accepted,eq⟩
    · rintro ⟨cert,accepted,rfl,rfl⟩
      have valid := (Bool.and_eq_true_iff.mp cert).2
      have checked := ((Certification.checked_iff h valid).mp accepted).2
      exact ⟨⟨⟨cert,accepted⟩,rfl,rfl⟩,(explicit_iff _ _).mpr checked⟩

theorem evidence {q plan p inputs a t} (ok : link q plan p inputs a t = true) :
    ∃ xs c, Record.prepare plan inputs = some xs ∧ verify a t = some c ∧
      c.ty = claim (Record.values xs) p ∧ Core.Has [] (Core.erase c.term) c.ty ∧
      ∀ v R, Source.statement q (Record.values xs) v R := by
  obtain ⟨xs,ready,valid,accepted,rfl,rfl⟩ := link_iff.mp ok
  have checked := ((Certification.checked_iff ready (Bool.and_eq_true_iff.mp valid).2).mp accepted).2
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp ((explicit_iff _ _).mpr checked)
  obtain ⟨read,_,typed,_⟩ := Explicit.sound h
  rw [read_formula] at read
  refine ⟨xs,c,ready,h,(Option.some.inj read).symm,typed,?_⟩
  intro v R
  exact (Source.matches_source valid _ v R).mpr ((Quantitative.derives checked).sound v
    (by simp [Core.Valid]))

-- The sampled-trace result supplies the actual closed decision
-- certificate. The characteristic and transcript hypotheses remain.
theorem frequent {q plan p inputs xs qs}
    (ok : Source.certified q plan p = true)
    (ready : Record.prepare plan inputs = some xs)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt plan.gates (Record.values xs) q)
    (many : (Bridge.bits plan.width plan.gates - 1) / 253 < qs.length) :
    (verify (formula (Record.values xs) p) .decide).isSome = true :=
  (explicit_iff _ _).mpr
    (Certification.frequent ready (Bool.and_eq_true_iff.mp ok).2 sep large passes many)

theorem frequent_link {q plan p inputs xs qs}
    (ok : Source.certified q plan p = true)
    (ready : Record.prepare plan inputs = some xs)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt plan.gates (Record.values xs) q)
    (many : (Bridge.bits plan.width plan.gates - 1) / 253 < qs.length) :
    link q plan p inputs (formula (Record.values xs) p) .decide = true := by
  have exactRecord : Record.check plan inputs = true := by
    cases verdict : Record.check plan inputs with
    | true => rfl
    | false => exact False.elim (Nat.not_le.mpr many (SampledTrace.rejected ready verdict sep large passes))
  exact link_iff.mpr ⟨xs,ready,ok,exactRecord,rfl,rfl⟩

#print axioms frequent_link
#print axioms read_formula
#print axioms explicit_iff
#print axioms link_iff
#print axioms evidence
#print axioms frequent
end No.ArithmeticLink
