import OpenLawChecks
import CallerSpine

/- Keep the open carrier and operands under the exact source telescope.
   The equality and its witness consume no resources of a surrounding
   caller, even when erased arguments refer to local variables. -/
namespace No.OpenLaw
set_option autoImplicit false
open EventText (closeLams)
open EventText.Subject
open Replay (Has)
open Eliminators (Signature Telescope products instantiate instantiate_lift apps)
open Foundation (Keys equal witness)
open Usage (run)

variable {σ : Signature} {k : Keys} {l : Equation}

theorem Proven.goalUnder (h : Proven σ k l)
    (decl : σ.globals k.eq = some (Foundation.decl k .eq).1.1) :
    ∃ u, Has (l.locals σ) (equal k l.carrier l.lhs l.rhs) .universe u ∧
      ∀ rest, run u rest = some rest := by
  obtain ⟨_,carrier⟩ := h.carrier
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  have eq := Replay.of_global (σ:=l.locals σ) k.eq decl
  have first := Has.app eq (.spine carrier)
  simp [instantiate,Eliminators.read] at first
  have second := Has.app first left
  simp [instantiate,instantiate_lift] at second
  exact ⟨_,Has.app second right,fun _ => rfl⟩

-- Substituting the witness cancels the lift of the open carrier.
-- Both copies of that witness and the requested equality use the
-- same reduct. This argument needs no confluence assumption.
private theorem reflUnder (h : Proven σ k l) :
    ∃ u, Has (l.locals σ) (witness k l.carrier l.witness)
      (equal k l.carrier l.lhs l.rhs) u ∧ ∀ rest, run u rest = some rest := by
  obtain ⟨_,carrier⟩ := h.carrier
  obtain ⟨_,typed⟩ := h.proof
  have refl := Replay.of_global (σ:=l.locals σ) k.refl h.reflType
  have first := Has.app refl (.spine carrier)
  simp [equal,apps,instantiate,Eliminators.read] at first
  have second := Has.app first typed
  simp [instantiate,instantiate_lift,Eliminators.read] at second
  obtain ⟨z,left,right,toZ⟩ := h.common
  exact ⟨_,Has.convert second ⟨equal k l.carrier z z,
    .app (.app .refl toZ) toZ,.app (.app .refl left) right⟩,fun _ => rfl⟩

private theorem uncharged {bs : Telescope} (zero : ∀ b ∈ bs, b.1 = .zero) (u : Usage.Flow) :
    Replay.wrap bs u = u := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at zero
    change Quantitative.scope b.1 (Replay.wrap bs u) = u
    rw [zero.1,ih zero.2]
    rfl

theorem Proven.respects (h : Proven σ k l) :
    ∃ u, Has σ (closeLams l.bs.length (witness k l.carrier l.witness))
      (products l.bs (equal k l.carrier l.lhs l.rhs)) u ∧ ∀ rest, run u rest = some rest := by
  obtain ⟨u,typed,paid⟩ := reflUnder h
  have valid : ∀ rest, run (Replay.wrap l.expanded u) rest = some rest := by
    rw [uncharged h.erased]; exact paid
  have closed := (Replay.carry (σ:=σ) (bs:=l.expanded) typed valid rfl).full
  rw [h.length] at closed
  exact ⟨_,.convert closed ⟨_,.refl,h.domains _⟩,valid⟩

theorem Proven.typed (h : Proven σ k l) :
    ∃ u, Has σ (closeLams l.bs.length (witness k l.carrier l.witness))
      (products l.bs (equal k l.carrier l.lhs l.rhs)) u ∧ run u [] = some [] := by
  obtain ⟨u,typed,paid⟩ := h.respects
  exact ⟨u,typed,paid []⟩

#print axioms Proven.goalUnder
#print axioms Proven.respects
#print axioms Proven.typed
end No.OpenLaw
