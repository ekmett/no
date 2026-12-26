import ModuleApplications
import PathShortening
import PlanLayout

/- The refined module compiler fixes the transition table, the two
   requested constructor positions and the public snapshot. The only
   remaining choice here is a private filling of its actual tape. -/
namespace No.ModuleClassPath
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram)

variable {snap : Snapshot} {t : Target snap} {r : RefinedProgram snap t.src}

-- Keep the two final tag literals in the filled assignment. The recovered
-- LF term uses the form bit and action sequence from those very cells.
theorem snapshot_forms (front : t.front = .refined r) :
    ∃ b, PathTape.buildForm r.request.data.ctors.length r.request.input r.request.output
        r.inventory.edges 0 = some b ∧
      (∀ v, r.typed.q.evidence v = typed r.inventory (b.choices v) (b.short v)) ∧
      ∀ short : Bool,
        (∃ full cells, Record.prepare t.tape full = some cells ∧
          Record.check t.tape full = true ∧ b.short (Record.values cells) = short) ↔
        ∃ xs, PathTape.Path r.inventory.edges r.request.input xs r.request.output ∧
          xs ≠ [] ∧ (short = true → xs.length = 1) := by
  obtain ⟨b,built,slots,gates,term⟩ := compile_ok r.built
  obtain ⟨_,carrier,start,finish⟩ := r.endpoints
  rw [carrier,start,finish] at built
  refine ⟨b,built,term,fun short => ?_⟩
  let data := Compare.publicData (ModuleFrame.frame snap) ++ [ModuleApplications.size snap,1]
  have shape : t.tape = PathTape.framed 256 [] b.toBlock data := by
    rw [t.tagged,front]
    change ModuleTag.tag (r.typed.q.plan (ModuleFrame.frame snap)) _ = _
    rw [PlanTree.Program.plan,slots,gates]
    simp [ModuleTag.tag,PublicExtend.plan,PublicExtend.Op.slot,PathTape.framed,
      data,Compare.publicWords,List.append_assoc]
    rfl
  have fit : ∀ x ∈ [] ++ data, x < 2^256 := by
    have decoded := t.decoded
    rw [shape] at decoded
    intro x mem
    apply TextRecord.decoded_literal decoded
    exact List.mem_append_right _ (List.mem_map_of_mem mem)
  rw [shape]
  exact PathTape.reachableForm_iff (pre:=[]) built (by decide) fit short

-- The expanded form is available for every positive path.
theorem snapshot_iff (front : t.front = .refined r) :
    (∃ full, Record.check t.tape full = true) ↔
      ∃ xs, PathTape.Path r.inventory.edges r.request.input xs r.request.output ∧ xs ≠ [] := by
  obtain ⟨b,_,_,forms⟩ := snapshot_forms front
  constructor
  · rintro ⟨full,checked⟩
    obtain ⟨cells,binding,range,_⟩ := Record.check_iff.mp checked
    have ready := Record.prepare_iff.mpr ⟨binding,range⟩
    obtain ⟨_,path,ne,_⟩ := (forms _).mp ⟨_,_,ready,checked,rfl⟩
    exact ⟨_,path,ne⟩
  · rintro ⟨xs,path,ne⟩
    obtain ⟨_,_,_,checked,_⟩ := (forms false).mpr ⟨xs,path,ne,by simp⟩
    exact ⟨_,checked⟩

#print axioms snapshot_forms
#print axioms snapshot_iff
end No.ModuleClassPath
