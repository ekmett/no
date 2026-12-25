import MixedEmit
import FoldRun

/- Charging can exhaust a limit on a large term. It cannot discover
   an unresolved variable or missing constructor in a typed object. -/
namespace No.Coverage.Schedule.Data
open Fold (Attempt charge spend pay)

private theorem continue_ok {x : Attempt α} {f : α → Attempt β}
    (ok : x ≠ .error .invalid) (rest : ∀ a, f a ≠ .error .invalid) :
    (x >>= f) ≠ .error .invalid := by
  cases x with
  | ok a => exact rest a
  | error failure => cases failure <;> simp [Bind.bind,Except.bind] at *

def Named (sig : Signature) (ns : List String) :=
  ∀ k t, sig.lookup k = some t → ∃ name, ns[k/2]? = some name

variable {sig : Signature} {ns : List String}

private def Chargeable (ns : List String) (x : P) :=
  ∀ h n, charge ns x h n ≠ .error .invalid

private theorem all_fields {xs : Row} {ps : List Parameter}
    (len : xs.length = ps.length)
    (each : ∀ (i : Nat) (p : Parameter), ps[i]? = some p →
      ∃ x, xs[i]? = some x ∧ Chargeable ns x) : ∀ x ∈ xs, Chargeable ns x := by
  intro x member
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
  have lt : i < ps.length := len ▸ (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨_,found,ok⟩ := each i _ (List.getElem?_eq_getElem lt)
  cases Option.some.inj (found.symm.trans hit)
  exact ok

-- A partial application need not itself be a complete typed object.
-- The declared head and its already checked fields suffice to charge it.
private theorem partial_charge {f} {xs : Row} (head : Chargeable ns f)
    (args : ∀ x ∈ xs, Chargeable ns x) : Chargeable ns (xs.foldl P.app f) := by
  induction xs generalizing f with
  | nil => exact head
  | cons x xs ih =>
    obtain ⟨arg,rest⟩ := List.forall_mem_cons.mp args
    refine ih ?_ rest
    rintro (_|h) n
    · simp [charge]
    rw [charge]
    exact continue_ok Fold.spend_valid fun _ => continue_ok (head h _) (arg h)

theorem Named.charge_allowed (labels : Named sig ns) {x ty} (t : Typed sig x ty) (h n : Nat) :
    charge ns x h n ≠ .error .invalid := by
  suffices ok : Chargeable ns x from ok h n
  apply Typed.induct (R:=fun v _ => Chargeable ns v) t
  intro k xs decl known len fields
  apply partial_charge
  · obtain ⟨name,hit⟩ := labels _ _ known
    rintro (_|height) count
    · simp [charge]
    rw [charge,hit]
    exact Fold.spend_valid
  · refine all_fields len ?_
    intro i p slot
    obtain ⟨x,found,_,ok⟩ := fields i p slot
    exact ⟨x,found,ok⟩

theorem Named.pay_allowed (labels : Named sig ns) {ps xs} (input : arguments sig ps xs) (n : Nat) :
    pay ns xs n ≠ .error .invalid := by
  obtain ⟨len,fields⟩ := arguments_iff.mp input
  have safe : ∀ x ∈ xs, Chargeable ns x := by
    refine all_fields len ?_
    intro i p slot
    obtain ⟨x,found,typed⟩ := fields i p slot
    exact ⟨x,found,labels.charge_allowed typed⟩
  clear input len fields
  induction xs generalizing n with
  | nil => simp [pay]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp safe
    rw [pay]
    exact continue_ok (first 256 _) fun _ => ih _ rest

theorem Checked.named (d : Checked) : Named d.sig d.names :=
  fun k t hit => (d.labels k t hit).2

theorem Typed.charge_allowed {d : Checked} {x ty} (t : Typed d.sig x ty) (h n : Nat) :
    charge d.names x h n ≠ .error .invalid := d.named.charge_allowed t h n

theorem pay_allowed {d : Checked} {ps xs} (input : arguments d.sig ps xs) (n : Nat) :
    pay d.names xs n ≠ .error .invalid := d.named.pay_allowed input n

#print axioms Typed.charge_allowed
#print axioms pay_allowed
end No.Coverage.Schedule.Data
