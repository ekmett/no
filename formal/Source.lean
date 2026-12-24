import Certification
import IndexedUsage

/- Recover the unannotated source proposition from an allocated scalar
   graph. The verifier compares it with the claim instantiated at the
   public query arguments, independently of gate ordering and sharing. -/
namespace No.Source
open No.Scalar No.Index

def forget : Expr → Ix
  | .arg i => .var i
  | .literal _ n => .lit n
  | .add _ x y => .add (forget x) (forget y)
  | .mul _ x y => .mul (forget x) (forget y)

def proposition : Formula → Index.Ty
  | .both a b => .both (proposition a) (proposition b)
  | .atom .lt x y => .lt (forget x) (forget y)
  | .atom .ne x y => .ne (forget x) (forget y)
  | .atom .notLT x y => .neg (.lt (forget x) (forget y))
  | .atom .notNE x y => .neg (.ne (forget x) (forget y))

theorem evaluate (w : Values) (x : Expr) :
    Index.eval w (forget x) = Scalar.eval w x := by
  induction x <;> simp_all [forget,Index.eval,Scalar.eval]

theorem reflects (w : Values) (p : Formula) (v R) :
    Index.holds v R w (proposition p) ↔ Core.holds v (claim w p) := by
  induction p with
  | both a b l r => simp [proposition,Index.holds,claim,Core.holds,l,r]
  | atom r x y =>
    cases r <;> simp [proposition, Index.holds, claim, Core.holds, object, evaluate]

structure Query where
  body : Index.Ty
  args : List Ix

def arguments (q : Query) : Nat → Ix := fun i => q.args[i]?.getD (.lit 0)

def target (q : Query) := Index.map (arguments q) q.body

def certified (q : Query) (plan : Record.Plan) (p : Formula) : Bool :=
  q.body.fits q.args.length && decide (target q = proposition p) && validate plan p

def statement (q : Query) (w : Values) (v : Nat → Prop) (R : Relations) :=
  Index.holds v R (Index.eval w ∘ arguments q) q.body

theorem matches_source {q plan p} (ok : certified q plan p = true) (w v R) :
    statement q w v R ↔ Core.holds v (claim w p) := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [statement, ← substitute, ← target, ok.1.2, reflects]

theorem exact {q plan p inputs xs} (ok : certified q plan p = true)
    (prepared : Record.prepare plan inputs = some xs) (v R) :
    Record.check plan inputs = true ↔
      intermediates (Record.values xs) p ∧ statement q (Record.values xs) v R := by
  have valid := (Bool.and_eq_true_iff.mp ok).2
  rw [validated_iff prepared valid,matches_source ok]
  apply and_congr_right
  intro coherent
  constructor
  · rintro ⟨t,h⟩
    exact h.sound v (by simp [Core.Valid])
  · intro yes
    have truth : Core.holds (fun _ => False) (claim (Record.values xs) p) := by
      generalize Record.values xs = w at *
      clear ok valid coherent
      induction p with
      | atom r a b => cases r <;> exact yes
      | both a b l r => exact ⟨l yes.1, r yes.2⟩
    exact ⟨_,.decide (evidence truth)⟩

theorem frequent {q plan p inputs xs qs} (ok : certified q plan p = true)
    (ready : Record.prepare plan inputs = some xs)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ c ∈ qs, SampledTrace.FrequentAt plan.gates (Record.values xs) c)
    (many : (Bridge.bits plan.width plan.gates - 1) / 253 < qs.length)
    (v R) : statement q (Record.values xs) v R := by
  have checked := Certification.frequent ready (Bool.and_eq_true_iff.mp ok).2 sep large passes many
  exact (matches_source ok _ _ _).mpr ((Quantitative.derives checked).sound v (by simp [Core.Valid]))

def answer (q : Query) (xs : List Nat) :=
  q.args.map (Index.eval (Record.values xs))

theorem quoted (q : Query) (xs : List Nat) :
    Record.values (answer q xs) = Index.eval (Record.values xs) ∘ arguments q := by
  funext i
  simp only [answer,Record.values,Function.comp_def,arguments,List.getElem?_toArray,
    List.getElem?_map]
  cases q.args[i]? <;> rfl

-- Reconstructing annotations is untrusted. The result carries a proof
-- for the actual vector printed in the certificate.
def certify (q : Query) (plan : Record.Plan) (p : Formula) (inputs : List Nat) :
    Option { values : List Nat // ∀ v R, Index.holds v R (Record.values values) q.body } :=
  if checked : certified q plan p = true then
    match ready : Record.prepare plan inputs with
    | none => none
    | some xs =>
      if ok : Record.check plan inputs = true then
        some ⟨answer q xs, by
          intro v R
          rw [quoted]
          exact ((exact checked ready v R).mp ok).2⟩
      else none
  else none

theorem certificate_exists (q plan p inputs) :
    (certify q plan p inputs).isSome = true ↔
      certified q plan p = true ∧ Record.check plan inputs = true := by
  unfold certify
  split
  · rename_i good
    split
    · rename_i missing
      simp [Record.check,missing]
    · rename_i xs hit
      split <;> simp_all
  · rename_i bad
    simp [bad]

#print axioms certificate_exists
#print axioms quoted
#print axioms certify
#print axioms matches_source
#print axioms exact
#print axioms frequent
end No.Source
