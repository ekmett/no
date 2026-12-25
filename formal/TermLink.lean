import Counters
import Explicit

/- Link both application-machine trace layouts to the closed LF
   derivation obtained by restoring the ordered telescope. The public
   context is stored innermost first. -/
namespace No.TermLink
open No.Core No.Quantitative No.Usage No.Postfix
open No.Kernel (Grade)

def target : Ctx → List Grade → Ty → Ty
  | a::as',q::qs,b => target as' qs (.arr a b q)
  | _,_,b => b

def binders : List Grade → Evidence → Evidence
  | [], e => e
  | _::qs, e => binders qs (.lam e)

def Exhausted (Γ : Ctx) (gs : List Grade) (ty : Ty) (e : Evidence) :=
  verify Γ gs ty e (List.replicate (gs.countP linear) true) =
    some (List.replicate (gs.countP linear) false)

theorem discharge {Γ gs a b e q} (valid : Exhausted (a::Γ) (q::gs) b e) :
    Exhausted Γ gs (.arr a b q) (.lam e) := by
  unfold Exhausted verify at valid ⊢
  split at valid
  · rename_i premises
    have ht : check Γ (.arr a b q) (.lam e) = true := premises.2.2
    have sizes : gs.length = Γ.length := by simpa using premises.1
    rw [if_pos ⟨sizes,List.length_replicate,ht⟩]
    cases q with
    | zero | many => simpa [flow,scope,linear] using valid
    | one =>
      simp only [flow,scope,run]
      simp [linear,List.replicate_succ] at valid
      rw [valid]
      rfl
  · contradiction

theorem close {Γ gs b e} (valid : Exhausted Γ gs b e) :
    Levels.accepts (target Γ gs b) (binders gs e) = true := by
  rw [Levels.accepts_eq]
  induction gs generalizing Γ b e with
  | nil =>
    cases Γ with
    | nil => exact decide_eq_true valid
    | cons => simp [Exhausted,verify] at valid
  | cons q gs ih =>
    cases Γ with
    | nil => simp [Exhausted,verify] at valid
    | cons => exact ih (discharge valid)

def proposition (sig : Signature) := target sig.context sig.grades sig.goal

def Witness (sig : Signature) (code : List Op) :=
  ∃ c, build sig code = some c ∧
    Levels.accepts (proposition sig) (binders sig.grades c.e) = true

theorem restore {sig code} (ok : accept sig code = true) : Witness sig code := by
  obtain ⟨c,built,typed⟩ := certificate ok
  exact ⟨c,built,close typed⟩

theorem inhabited {sig code} (h : Witness sig code) :
    ∃ t, Has [] t (proposition sig) := by
  obtain ⟨_,_,ok⟩ := h
  exact ⟨_,Levels.derives ok⟩

variable {F : Type} [Lean.Grind.Field F]
open No.Stack No.Footprint

theorem from_compact {sig : Signature} {ops n} {flag : F}
    (trace : Compact.CounterTrace sig [] (fun _ => 0) ops [(sig.goal,flag)]
      (fun i => Selector.cast (full (slots sig) i)) n)
    (grades : sig.grades.length = sig.context.length) (size : n ≤ 65535)
    (inject : ∀ i ≤ 65535, ∀ j ≤ 1, (Selector.cast i : F) = Selector.cast j → i=j) :
    Witness sig ops := restore (Compact.checked trace grades size inject)

theorem from_masks {sig : Signature} {id : Ty → F} {code : List Op} {summary : F} {n : Nat}
    (book : StackAir.Codebook sig id) (goal : sig.goal ∈ sig.types)
    (header : sig.grades.length = sig.context.length) (size : n ≤ 65535)
    (trace : StackAir.Rows sig id [] code
      [⟨id sig.goal,summary,fun i => Selector.cast (full (slots sig) i)⟩] n) :
    Witness sig code := restore (StackAir.accepted book goal header size trace)

-- Start directly from the two physical 12-slot models. The decoded
-- instruction stream is existential in both statements.
theorem physical_compact {sig : Signature} {book : StackSignals.Codes sig F} {a z n}
    (noPairs : ∀ x y, Ty.both x y ∉ sig.types)
    (trace : Counters.Physical book a (fun _ => 0) z
      (fun i => Selector.cast (full (slots sig) i)) n)
    (header : sig.grades.length = sig.context.length) (goal : sig.goal ∈ sig.types)
    (size : n ≤ 65535)
    (inject : ∀ i ≤ 65535, ∀ j ≤ 1, (Selector.cast i : F) = Selector.cast j → i=j)
    (init : ∀ i, i < 12 → a i = StackSignals.empty)
    (targetTag : (z 0).tag = book.id sig.goal) (bottom : (z 1).tag = 0) :
    ∃ code, Witness sig code := by
  obtain ⟨code,h⟩ := Counters.accepted noPairs trace header goal size inject init targetTag bottom
  exact ⟨code,restore h⟩

theorem physical_masks {sig : Signature} {book : StackSignals.Codes sig F} {a z n}
    (trace : StackSignals.Physical book a z n)
    (header : sig.grades.length = sig.context.length) (goal : sig.goal ∈ sig.types)
    (size : n ≤ 65535)
    (init : ∀ i, i < 12 → a i = StackSignals.empty)
    (targetTag : (z 0).tag = book.id sig.goal) (bottom : (z 1).tag = 0)
    (used : ∀ j, (z 0).bit j = Selector.cast (full (slots sig) j)) :
    ∃ code, Witness sig code := by
  obtain ⟨code,h⟩ := StackSignals.evidence trace header goal size init targetTag bottom used
  exact ⟨code,restore h⟩

-- Agreement with a particular graph needs the actual instruction
-- sequence. An existential trace witness alone does not identify it.
def linked (sig : Signature) (code : List Op) (a t : Explicit.Raw) : Bool :=
  match build sig code, Explicit.verify a t with
  | some c,some graph =>
    accept sig code && decide (graph.ty = proposition sig) &&
    Explicit.corresponds [] t (binders sig.grades c.e)
  | _,_ => false

theorem exact_graph {sig code a t} (pass : linked sig code a t = true) :
    ∃ c, build sig code = some c ∧ Explicit.readTy [] a = some (proposition sig) ∧
      Explicit.corresponds [] t (binders sig.grades c.e) = true ∧
      Levels.accepts (proposition sig) (binders sig.grades c.e) = true := by
  unfold linked at pass
  split at pass
  · rename_i c graph built checked
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨x,ok,h⟩ := restore pass.1.1
    rw [built] at ok
    cases ok
    exact ⟨c,built,(Explicit.sound checked).1.trans (congrArg some pass.1.2),pass.2,h⟩
  · contradiction

#print axioms close
#print axioms restore
#print axioms from_compact
#print axioms from_masks
#print axioms physical_compact
#print axioms physical_masks
#print axioms exact_graph
end No.TermLink
