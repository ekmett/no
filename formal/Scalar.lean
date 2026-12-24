import SampledTrace
import Core

/- Arithmetic part of a resolved LF family. Every intermediate carries
   its allocated wire number. Distinct nodes may share an address.
   The semantics of an expression reads only its input wires. -/
namespace No.Scalar
open Record Core

inductive Expr where
  | arg (i : Nat)
  | literal (i n : Nat)
  | add (i : Nat) (a b : Expr)
  | mul (i : Nat) (a b : Expr)

def wire : Expr → Nat
  | .arg i | .literal i _ | .add i .. | .mul i .. => i

def eval (w : Values) : Expr → Nat
  | .arg i => w i
  | .literal _ n => n
  | .add _ a b => eval w a + eval w b
  | .mul _ a b => eval w a * eval w b

def allocated (slots : Slots) : Expr → Prop
  | .arg i => i < slots.length
  | .literal i n => slots[i]? = some (some n)
  | .add i a b | .mul i a b =>
    i < slots.length ∧ allocated slots a ∧ allocated slots b

def coherent (w : Values) : Expr → Prop
  | .arg _ => True
  | .literal i n => w i = n
  | .add i a b => coherent w a ∧ coherent w b ∧ w i = eval w a + eval w b
  | .mul i a b => coherent w a ∧ coherent w b ∧ w i = eval w a * eval w b

def definitions : Expr → List Gate
  | .arg _ | .literal .. => []
  | .add i a b => definitions a ++ definitions b ++ [.add (wire a) (wire b) i]
  | .mul i a b => definitions a ++ definitions b ++ [.mul (wire a) (wire b) i]

theorem value_of {w : Values} {a : Expr} (ok : coherent w a) :
    w (wire a) = eval w a := by
  cases a with
  | arg => rfl
  | literal => exact ok
  | add | mul => exact ok.2.2

theorem constant {slots inputs xs i n} (binding : Binds slots inputs xs)
    (fixed : slots[i]? = some (some n)) : values xs i = n := by
  have hit : xs[i]? = some n := by
    induction binding generalizing i with
    | nil => simp at fixed
    | constant _ ih =>
      cases i with
      | zero => simpa using fixed
      | succ i => exact ih fixed
    | variableSlot _ ih =>
      cases i with
      | zero => simp at fixed
      | succ i => exact ih fixed
  simp [values,hit]

theorem definitions_iff {slots inputs xs} (binding : Binds slots inputs xs)
    {a : Expr} (scope : allocated slots a) :
    Accept (definitions a) (values xs) ↔ coherent (values xs) a := by
  induction a with
  | arg => simp [Accept,definitions,coherent]
  | literal =>
    simp only [definitions,coherent]
    exact ⟨fun _ => constant binding scope, by simp [Accept]⟩
  | add i a b ha hb | mul i a b ha hb =>
    rw [definitions,independent,independent,ha scope.2.1,hb scope.2.2]
    simp only [Accept,List.mem_singleton,forall_eq,Gate.holds,coherent]
    constructor
    · rintro ⟨⟨ca,cb⟩,eq⟩
      rw [value_of ca,value_of cb] at eq
      exact ⟨ca,cb,eq.symm⟩
    · rintro ⟨ca,cb,eq⟩
      exact ⟨⟨ca,cb⟩,by rw [value_of ca,value_of cb,eq]⟩

inductive Rel where
  | lt | ne | notLT | notNE

def test : Rel → Nat → Nat → Gate
  | .lt, a,b => .lt a b
  | .ne, a,b => .ne a b
  | .notLT, a,b => .le b a
  | .notNE, a,b => .eq a b

def object : Rel → Nat → Nat → Ty
  | .lt, a,b => .lt a b
  | .ne, a,b => .ne a b
  | .notLT, a,b => .neg (.lt a b)
  | .notNE, a,b => .neg (.ne a b)

inductive Formula where
  | atom (rel : Rel) (a b : Expr)
  | both (p q : Formula)

def claim (w : Values) : Formula → Ty
  | .atom r a b => object r (eval w a) (eval w b)
  | .both p q => .both (claim w p) (claim w q)

def gates : Formula → List Gate
  | .atom r a b => definitions a ++ definitions b ++ [test r (wire a) (wire b)]
  | .both p q => gates p ++ gates q

def scope (ws : Slots) : Formula → Prop
  | .atom _ a b => allocated ws a ∧ allocated ws b
  | .both p q => scope ws p ∧ scope ws q

def intermediates (w : Values) : Formula → Prop
  | .atom _ a b => coherent w a ∧ coherent w b
  | .both p q => intermediates w p ∧ intermediates w q

theorem evidence {w : Values} {p : Formula} (truth : holds (fun _ => False) (claim w p)) :
    Decides (claim w p) := by
  induction p with
  | atom r a b =>
    cases r with
    | lt => exact .ltYes truth
    | ne => exact .neYes truth
    | notLT => exact .ltNo (Nat.le_of_not_gt truth)
    | notNE => exact .neNo (Classical.byContradiction truth)
  | both _ _ l r => exact .pair (l truth.1) (r truth.2)

theorem meaning {ws inputs xs} (binding : Binds ws inputs xs) {p : Formula}
    (alloc : scope ws p) :
    Accept (gates p) (values xs) ↔
      intermediates (values xs) p ∧ holds (fun _ => False) (claim (values xs) p) := by
  induction p with
  | atom r a b =>
    rw [gates,independent,independent,definitions_iff binding alloc.1,
        definitions_iff binding alloc.2]
    simp only [Accept,List.mem_singleton,forall_eq,intermediates,claim]
    apply and_congr_right
    rintro ⟨ha,hb⟩
    rw [← value_of ha,← value_of hb]
    cases r <;> simp [test,Gate.holds,object,holds]
  | both p q hp hq =>
    rw [gates,independent,hp alloc.1,hq alloc.2,intermediates,claim,holds]
    grind

-- Set equality of obligations permits common-subexpression sharing,
-- scheduling and interval fusion. It excludes missing constraint checks.
def Covers (plan : Plan) (p : Formula) := ∀ g, g ∈ plan.gates ↔ g ∈ gates p

theorem checked_iff {plan : Plan} {p : Formula} {inputs xs}
    (ready : prepare plan inputs = some xs)
    (alloc : scope plan.slots p) (cover : Covers plan p) :
    check plan inputs = true ↔ intermediates (values xs) p ∧
      ∃ t, Has [] t (claim (values xs) p) := by
  have equivalent : Accept plan.gates (values xs) ↔ Accept (gates p) (values xs) := by
    unfold Covers at cover
    simp only [Accept,cover]
  have binding := (prepare_iff.mp ready).1
  unfold check
  rw [ready]
  simp only [List.all_eq_true,test_iff]
  change Accept plan.gates (values xs) ↔ _
  rw [equivalent,meaning binding alloc]
  exact and_congr Iff.rfl ⟨fun h => ⟨_, .decide (evidence h)⟩,
    fun ⟨_,typed⟩ => typed.sound _ (by simp [Core.Valid])⟩

theorem frequent_decide {plan : Plan} {p : Formula} {inputs xs qs}
    (ready : prepare plan inputs = some xs)
    (alloc : scope plan.slots p) (cover : Covers plan p)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt plan.gates (values xs) q)
    (many : (Bridge.bits plan.width plan.gates - 1) / 253 < qs.length) :
    Has [] .decide (claim (values xs) p) := by
  have yes : check plan inputs = true := by
    cases eq : check plan inputs with
    | true => rfl
    | false => exact False.elim (Nat.not_le.mpr many (SampledTrace.rejected ready eq sep large passes))
  have coherentClaim := ((checked_iff ready alloc cover).mp yes).2
  obtain ⟨_, typed⟩ := coherentClaim
  exact .decide (evidence (typed.sound _ (by simp [Core.Valid])))

def address (ws : Slots) : Expr → Bool
  | .arg i => decide (i < ws.length)
  | .literal i n => decide (ws[i]? = some (some n))
  | .add i a b | .mul i a b =>
      decide (i < ws.length) && address ws a && address ws b

def wellFormed (ws : Slots) : Formula → Bool
  | .atom _ a b => address ws a && address ws b
  | .both p q => wellFormed ws p && wellFormed ws q

theorem address_iff (ws : Slots) (a : Expr) : address ws a = true ↔ allocated ws a := by
  induction a <;> simp_all [address,allocated,and_assoc]

theorem wellFormed_iff (ws : Slots) (p : Formula) : wellFormed ws p = true ↔ scope ws p := by
  induction p <;> simp_all [wellFormed,scope,address_iff]

private def subset (a b : List Gate) : Bool :=
  a.all fun g => b.any fun f => decide (f = g)

private theorem subset_iff (a b : List Gate) :
    subset a b = true ↔ ∀ g ∈ a, g ∈ b := by
  simp [subset]

def validate (plan : Plan) (p : Formula) :=
  let expected := gates p
  wellFormed plan.slots p && subset plan.gates expected && subset expected plan.gates

theorem validate_iff (plan : Plan) (p : Formula) :
    validate plan p = true ↔ scope plan.slots p ∧ Covers plan p := by
  simp only [validate,Bool.and_eq_true,wellFormed_iff,subset_iff,Covers]
  grind

theorem validated_iff {plan : Plan} {p : Formula} {inputs xs}
    (ready : prepare plan inputs = some xs) (checked : validate plan p = true) :
    check plan inputs = true ↔ intermediates (values xs) p ∧
      ∃ t, Has [] t (claim (values xs) p) := by
  obtain ⟨alloc,cover⟩ := (validate_iff plan p).mp checked
  exact checked_iff ready alloc cover

#print axioms validate_iff
#print axioms validated_iff
#print axioms definitions_iff
#print axioms checked_iff
#print axioms frequent_decide
end No.Scalar
