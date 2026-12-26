import LFRelativeForbidden

/- Extract one Horn clause per relevant type. An opaque result requires
   its family to be left unmarked once all its prerequisite families are
   available. An absent output is a constraint with no possible head. -/
namespace No.LFRelative.Horn
open Explicit (Raw)
open Absence (family safeType forbidden unavailable)
set_option autoImplicit false

structure Clause where
  needs : List Nat
  out : Option Nat
  deriving Repr, DecidableEq

def Respects (m : Nat → Bool) (c : Clause) :=
  (∃ i ∈ c.needs, m i = true) ∨ ∃ j, c.out = some j ∧ m j = false

def terminal (m : Nat → Bool) : Raw → Bool
  | .pi _ _ b => terminal m b
  | t => forbidden m t

-- Goal inputs will be available to the body after introduction.
def obligations (s : Source) :=
  s.decls.map Entry.ty ++ (Eliminators.telescope s.goal).1.map Prod.snd

def extract : Raw → Option Clause
  | .pi _ a b => do
    if a = voidTy ∨ a = voidBody then none
    else
      let c ← extract b
      match family a with
      | some i => return {c with needs := i::c.needs}
      | none => return c
  | .nat | .universe | .atom 0 => none
  | t => some ⟨[],family t⟩

def rules (s : Source) := (obligations s).filterMap extract

-- Recheck the proposal on the original signature and full goal.
def validate (s : Source) (m : Nat → Bool) :=
  s.decls.all (fun d => safeType m d.ty) && forbidden m s.goal

theorem terminal_mono {m m' : Nat → Bool} {a : Raw} (le : ∀ i, m i → m' i)
    (ok : terminal m a) : terminal m' a := by
  induction a with
  | pi _ _ b _ ih => exact ih ok
  | var => rfl
  | atom j =>
    rcases j with _|(_|(_|j)) <;> first | rfl | contradiction | exact le j ok
  | app f x _ _ =>
    change (family f).any m = true at ok
    change (family f).any m' = true
    cases eq : family f <;> simp [eq] at ok ⊢
    exact le _ ok
  | _ => contradiction

private theorem extract_iff (t : Raw) (m : Nat → Bool) :
    safeType m t = true ↔ ∀ c, extract t = some c → Respects m c := by
  induction t with
  | pi q a b _ ih =>
    rw [safeType,Bool.or_eq_true,ih,extract]
    unfold unavailable
    split
    · rename_i h
      rw [decide_eq_true h]
      simp
    · rename_i h
      rw [decide_eq_false h]
      cases extract b <;> cases family a <;> simp [Respects,or_assoc]
  | atom j =>
    rcases j with _|(_|(_|j)) <;> simp [safeType,extract,family,Respects]
  | _ => simp [safeType,extract,family,Respects,Option.any_eq_true]

private theorem goal_iff (a : Raw) (m : Nat → Bool) :
    forbidden m a = true ↔
      (∀ b ∈ (Eliminators.telescope a).1.map Prod.snd, safeType m b) ∧ terminal m a := by
  induction a with
  | pi q a b _ ih =>
    rw [forbidden,Eliminators.telescope,terminal,Bool.and_eq_true,ih]
    simp [and_assoc]
  | _ => simp [Eliminators.telescope,terminal]

theorem validate_iff {s : Source} {m : Nat → Bool} :
    validate s m = true ↔ (∀ c ∈ rules s, Respects m c) ∧ terminal m s.goal := by
  rw [validate,Bool.and_eq_true,List.all_eq_true,goal_iff,← and_assoc]
  apply and_congr_left'
  have eq : (∀ c ∈ rules s, Respects m c) ↔ ∀ a ∈ obligations s, safeType m a := by
    simp only [rules,extract_iff]
    constructor
    · exact fun h a mem c hit => h c (List.mem_filterMap.mpr ⟨a,mem,hit⟩)
    · intro h c mem
      obtain ⟨a,found,hit⟩ := List.mem_filterMap.mp mem
      exact h a found c hit
  simp only [eq,obligations,List.forall_mem_append,List.forall_mem_map]

#print axioms terminal_mono
#print axioms validate_iff
end No.LFRelative.Horn
