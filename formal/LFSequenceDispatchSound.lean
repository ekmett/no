import LFSequenceDispatch
import LFSequencePlanSound

namespace No.LFSequencePlan.Dispatch
set_option autoImplicit false
variable {source path : String}

theorem prior_eq :
    (inspect source path).2 () = LFSequencePlan.chooseFile source path := by
  unfold inspect LFSequencePlan.chooseFile
  rfl

theorem prior (miss : (inspect source path).1 = none) :
    select source path =
      (LFSequencePlan.select source path).map (Option.map (fun p => Selected.finite p miss)) := by
  unfold select chooseFile
  dsimp only
  split
  · rename_i _ hit; rw [miss] at hit; contradiction
  rw [prior_eq]
  unfold LFSequencePlan.select
  cases LFSequencePlan.chooseFile source path with
  | prior => rfl
  | sequence pub => cases pub with
    | none => rfl
    | some t => cases t <;> rfl

theorem offered {p : Comparison source path} (hit : (inspect source path).1 = some p) :
    select source path = some (some (.payload p hit)) := by
  unfold select chooseFile
  dsimp only
  split
  · rename_i p' h
    cases Option.some.inj (hit.symm.trans h); rfl
  · rename_i bad; rw [hit] at bad; contradiction

theorem select_none : select source path = none ↔ LFSequencePlan.select source path = none := by
  cases hit : (inspect source path).1 with
  | none => simp [prior hit]
  | some p =>
    rw [offered hit,LFSequencePlan.select_none]
    exact ⟨fun h => by contradiction,fun h => False.elim (h.1 ⟨_,_,p.loaded,p.parsed⟩)⟩

theorem Selected.chosen (t : Selected source path) : target source path = some t := by
  unfold target
  cases t with
  | payload p active => rw [offered active]; rfl
  | finite p miss =>
    rw [prior miss,Option.join_eq_some_iff,Option.map_eq_some_iff]
    exact ⟨_,Option.join_eq_some_iff.mp p.chosen,rfl⟩

#print axioms select_none
#print axioms Selected.chosen
end No.LFSequencePlan.Dispatch
