import LFRelativePlan
import Std.Data.HashSet.Lemmas

/- Necessary conditions for selecting one arm per port. The union
   must cover every linear slot. Reads common to all alternatives at
   a port cannot also be forced at another port. -/
namespace No.LFRelative
open Std (HashSet)
set_option autoImplicit false

private def possible (ps : List (List Operand)) :=
  ps.flatMap fun row => row.flatMap Operand.reads

-- Each running intersection is no larger than the last arm. Thus the
-- scan visits only the listed reads, even at a wide port.
private def intersect (prior : List Nat) (x : Operand) :=
  let seen := HashSet.ofList prior
  (HashSet.ofList x.reads).toList.filter seen.contains

private def forced : List Operand → List Nat
  | [] => []
  | x::xs => xs.foldl intersect x.reads

def supported (n : Nat) (ps : List (List Operand)) : Bool :=
  let all := possible ps
  let need := ps.flatMap forced
  let seen := HashSet.ofList all
  decide (n ≤ all.length) && (List.range n).all seen.contains &&
    (HashSet.ofList need).size == need.length

variable {n : Nat} {ps : List (List Operand)} {js : List Nat} {xs : List Operand}

theorem supported_covers (ok : supported n ps) :
    ∀ i < n, ∃ row ∈ ps, ∃ x ∈ row, i ∈ x.reads := by
  intro i hi
  obtain ⟨⟨_,seen⟩,_⟩ := (show (_ ∧ _) ∧ _ from by
    simpa only [supported,Bool.and_eq_true] using ok)
  have hit := List.all_eq_true.mp seen i (List.mem_range.mpr hi)
  simpa only [HashSet.contains_iff_mem,HashSet.mem_ofList,List.contains_iff_mem,
    possible,List.mem_flatMap] using hit

private theorem common (prior : List Nat) (row : List Operand) :
    row.foldl intersect prior ⊆ prior ∧
    (∀ x ∈ row, row.foldl intersect prior ⊆ x.reads) ∧
    (prior.Nodup ∨ row ≠ [] → (row.foldl intersect prior).Nodup) := by
  induction row generalizing prior with
  | nil => simp
  | cons x row ih =>
    obtain ⟨small,tail,ok⟩ := ih (intersect prior x)
    have step (i : Nat) (hit : i ∈ row.foldl intersect (intersect prior x)) :
        i ∈ x.reads ∧ i ∈ prior := by
      simpa only [intersect,List.mem_filter,HashSet.contains_iff_mem,HashSet.mem_toList,
        HashSet.mem_ofList,List.contains_iff_mem] using small hit
    rw [List.foldl_cons,List.forall_mem_cons]
    refine ⟨fun i h => (step i h).2,⟨fun i h => (step i h).1,tail⟩,fun _ => ok (.inl ?_)⟩
    apply List.Pairwise.filter
    exact HashSet.distinct_toList.imp (fun bad h => by subst_vars; simp at bad)

private theorem forced_subset {row : List Operand} {x : Operand} (mem : x ∈ row) :
    forced row ⊆ x.reads := by
  cases row with
  | nil => contradiction
  | cons y ys =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact (common x.reads ys).1
    · exact (common y.reads ys).2.1 x later

private theorem forced_nodup {row : List Operand} {x : Operand} (mem : x ∈ row)
    (ok : x.reads.Nodup) : (forced row).Nodup := by
  cases row with
  | nil => contradiction
  | cons y ys =>
    apply (common y.reads ys).2.2
    rcases List.mem_cons.mp mem with rfl|later
    · exact .inl ok
    · exact .inr (List.ne_nil_of_mem later)

private theorem arm {x : Operand} {row : List Operand} (mem : x ∈ row) :
    x.reads.Sublist (row.flatMap Operand.reads) := by
  induction row with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · exact List.sublist_append_left ..
    · exact (ih later).trans (List.sublist_append_right ..)

private theorem chosen (picked : Select.selected ps js = some xs)
    (ok : (xs.map Operand.reads).flatten.Nodup) :
    (xs.map Operand.reads).flatten.Sublist (possible ps) ∧
      ps.flatMap forced ⊆ (xs.map Operand.reads).flatten ∧ (ps.flatMap forced).Nodup := by
  induction ps generalizing js xs with
  | nil => cases js <;> cases picked; exact ⟨.slnil,List.Subset.refl _,.nil⟩
  | cons row ps ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [Select.selected,Option.bind_eq_some_iff] at picked
      obtain ⟨x,hit,tail,rest,rfl⟩ := picked
      have mem := List.mem_of_getElem? hit
      simp only [List.map_cons,List.flatten_cons,List.nodup_append] at ok
      obtain ⟨sub,cover,valid⟩ := ih rest ok.2.1
      have here := forced_subset mem
      simp only [List.map_cons,List.flatten_cons,possible,List.flatMap_cons,List.nodup_append]
      refine ⟨(arm mem).append sub,?_,forced_nodup mem ok.1,valid,?_⟩
      · intro i hi
        exact List.mem_append.mpr ((List.mem_append.mp hi).imp (fun h => here h)
          (fun h => cover h))
      · exact fun i h j k => ok.2.2 i (here h) j (cover k)

theorem supported_of_pick (picked : Select.selected ps js = some xs)
    (used : (xs.map Operand.reads).flatten.Perm (List.range n)) : supported n ps := by
  obtain ⟨sub,_,ok⟩ := chosen picked (used.symm.nodup List.nodup_range)
  have len := sub.length_le
  rw [used.length_eq,List.length_range] at len
  simp only [supported,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true]
  refine ⟨⟨len,?_⟩,HashSet.size_ofList (ok.imp ?_)⟩
  · intro i hit
    rw [HashSet.contains_iff_mem,HashSet.mem_ofList,List.contains_iff_mem]
    exact sub.subset (used.mem_iff.mpr hit)
  · exact fun ne => by simpa using ne

theorem selected_reads (ps : List (List Operand)) (js : List Nat) :
    Select.selected (ps.map (·.map Operand.reads)) js =
      (Select.selected ps js).map (·.map Operand.reads) := by
  induction ps generalizing js with
  | nil => cases js <;> rfl
  | cons row rows ih =>
    cases js with
    | nil => rfl
    | cons j js =>
      simp only [List.map_cons,Select.selected,List.getElem?_map,ih]
      cases row[j]? <;> cases Select.selected rows js <;> rfl

theorem supported_of_valid {bs : List Branch} {p : Select.Pick} {b : Branch}
    (ok : Select.Valid n (layout bs) p) (index : bs[p.branch]? = some b) :
    supported n b.ports := by
  obtain ⟨_,_,mapped,picked,used⟩ := ok
  rw [layout,List.getElem?_map,index,Option.map_some] at mapped
  cases mapped
  rw [selected_reads] at picked
  obtain ⟨xs,pick,rfl⟩ := Option.map_eq_some_iff.mp picked
  exact supported_of_pick pick used

#print axioms supported_covers
#print axioms supported_of_pick
#print axioms selected_reads
#print axioms supported_of_valid
end No.LFRelative
