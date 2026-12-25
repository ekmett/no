import PlanStability
import PlanOccurrence

/- A pair of injective argument tuples specifies a simultaneous
   partial renaming. Stationary coordinates need no lookup entry.
   Outside the source tuple, ambient names remain unchanged. -/
namespace No.Pattern.Action
open Index

abbrev Edges := List (Nat × Nat)

def edges (a b : List Nat) : Edges := (a.zip b).filter fun t => t.1 != t.2

def project (es : Edges) (zs : List Nat) : Edges :=
  es.filterMap fun (i,j) => do return (← zs[i]?,← zs[j]?)

def move (es : Edges) (i : Nat) := (es.lookup i).getD i

abbrev Valid (a b zs : List Nat) :=
  a.Nodup ∧ b.Nodup ∧ a.length = b.length ∧
    (∀ i ∈ a, i < zs.length) ∧ (∀ i ∈ b, i < zs.length) ∧ zs.Nodup

variable {a b zs : List Nat} {p q : Ty}

theorem Valid.symm (ok : Valid a b zs) : Valid b a zs :=
  ⟨ok.2.1,ok.1,ok.2.2.1.symm,ok.2.2.2.2.1,ok.2.2.2.1,ok.2.2.2.2.2⟩

private theorem first (size : a.length = b.length) :
    ((edges a b).map Prod.fst).Sublist a := by
  have sub : (edges a b).Sublist (a.zip b) := List.filter_sublist
  simpa only [List.map_fst_zip (Nat.le_of_eq size)] using sub.map Prod.fst

theorem bijective (ok : Valid a b zs) :
    ((edges a b).map Prod.fst).Nodup ∧ ((edges a b).map Prod.snd).Nodup := by
  have sub : (edges a b).Sublist (a.zip b) := List.filter_sublist
  have last := sub.map Prod.snd
  rw [List.map_snd_zip (Nat.le_of_eq ok.2.2.1.symm)] at last
  exact ⟨ok.1.sublist (first ok.2.2.1),ok.2.1.sublist last⟩

-- Projecting along an injective assignment commutes with discarding
-- the fixed positions. Neither a moving nor a fixed edge can vanish
-- because of an out-of-bounds slot.
theorem project_edges (ok : Valid a b zs) :
    project (edges a b) zs = edges (Tower.arguments a zs) (Tower.arguments b zs) := by
  induction a generalizing b with
  | nil => rfl
  | cons i a ih =>
    obtain ⟨l,r,len,va,vb,nd⟩ := ok
    cases b with
    | nil => contradiction
    | cons j b =>
      obtain ⟨hi,rest⟩ := List.forall_mem_cons.mp va
      obtain ⟨hj,more⟩ := List.forall_mem_cons.mp vb
      have next := ih (b:=b) ⟨l.tail,r.tail,Nat.succ.inj len,rest,more,nd⟩
      by_cases same : i = j
      · subst j
        simpa [project,edges,Tower.arguments,List.getElem?_eq_getElem hi] using next
      have move : zs[i] ≠ zs[j] := by
        intro equal
        exact same (List.getElem?_inj hi nd ((List.getElem?_eq_getElem hi).trans
          ((congrArg some equal).trans (List.getElem?_eq_getElem hj).symm)))
      simp [project,edges,Tower.arguments,List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj,same,move] at next ⊢
      exact next

private theorem absent {es : Edges} {i : Nat} (miss : i ∉ es.map Prod.fst) :
    move es i = i := by
  have none : es.lookup i = none := by
    refine List.lookup_eq_none_iff.mpr ?_
    intro t mem
    exact bne_iff_ne.mpr (fun eq => miss (List.mem_map.mpr ⟨_,mem,eq.symm⟩))
  simp [move,none]

private theorem move_at {es : Edges} {i j : Nat}
    (nd : (es.map Prod.fst).Nodup) (hit : (i,j) ∈ es) :
    move (es.filter fun t => t.1 != t.2) i = j := by
  induction es with
  | nil => contradiction
  | cons t es ih =>
    obtain ⟨u,v⟩ := t
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp (List.map_cons ▸ nd)
    rcases List.mem_cons.mp hit with eq | mem
    · cases eq
      by_cases fixed : i = j
      · subst j
        simp only [List.filter_cons,bne_self_eq_false,if_false,Bool.false_eq_true]
        exact absent (fun already => fresh ((List.filter_sublist.map Prod.fst).subset already))
      · simp [move,fixed]
    · have different : i ≠ u := by
        rintro rfl
        exact fresh (List.mem_map.mpr ⟨_,mem,rfl⟩)
      by_cases same : u = v <;> simpa [move,List.lookup_cons,beq_eq_false_iff_ne.mpr different,same] using ih tail mem

private theorem mapped (nd : a.Nodup) (size : a.length = b.length) :
    a.map (move (edges a b)) = b := by
  have left := List.map_fst_zip (Nat.le_of_eq size)
  calc
    _ = ((a.zip b).map Prod.fst).map (move (edges a b)) := by rw [left]
    _ = (a.zip b).map Prod.snd := by
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨i,j⟩ hit
      exact move_at (left.symm ▸ nd) hit
    _ = b := List.map_snd_zip (Nat.le_of_eq size.symm)

theorem map_arguments (ok : Valid a b zs) :
    (Tower.arguments a zs).map (move (project (edges a b) zs)) = Tower.arguments b zs := by
  rw [project_edges ok]
  exact mapped (Tower.arguments_nodup ok.1 ok.2.2.2.2.2) (by
    rw [Tower.arguments_length ok.2.2.2.1,Tower.arguments_length ok.2.2.2.2.1,ok.2.2.1])

theorem outside (ok : Valid a b zs) (i : Nat) (miss : i ∉ Tower.arguments a zs) :
    move (project (edges a b) zs) i = i := by
  rw [project_edges ok]
  have size : (Tower.arguments a zs).length = (Tower.arguments b zs).length := by
    rw [Tower.arguments_length ok.2.2.2.1,Tower.arguments_length ok.2.2.2.2.1,ok.2.2.1]
  exact absent (fun h => miss ((first size).subset h))

theorem substituted (ok : Valid a b zs) (p : Ty) :
    instMany (abstractMotive (Tower.arguments a zs) p) ((Tower.arguments b zs).map Ix.var) =
      ren (move (project (edges a b) zs)) id p := by
  rw [← map_arguments ok]
  exact inst_abstract_renamed _ _ (outside ok)

private theorem retrace (ok : Valid a b zs) (i : Nat) (hit : i ∈ Tower.arguments a zs) :
    move (project (edges b a) zs) (move (project (edges a b) zs) i) = i := by
  let f := move (project (edges a b) zs)
  let g := move (project (edges b a) zs)
  have same : (Tower.arguments a zs).map (g ∘ f) = (Tower.arguments a zs).map id := by
    rw [← List.map_map,map_arguments ok,map_arguments ok.symm,List.map_id]
  exact List.map_inj_left.mp same i hit

-- An ambient name can be the target of a move without being a
-- source. The two maps are inverses on their own domains, and the
-- actual types must agree on the rest.
theorem agree (ok : Valid a b zs)
    (fw : ren (move (project (edges a b) zs)) id p = q)
    (bw : ren (move (project (edges b a) zs)) id q = p) :
    abstractMotive (Tower.arguments a zs) p = abstractMotive (Tower.arguments b zs) q := by
  subst q
  rw [← map_arguments ok]
  symm
  apply abstractMotive_reindex (outside ok) (retrace ok) _ bw
  intro i
  by_cases src : i ∈ Tower.arguments a zs
  · rw [retrace ok i src]
  rw [outside ok i src]
  by_cases tgt : i ∈ Tower.arguments b zs
  · exact retrace ok.symm i tgt
  rw [outside ok.symm i tgt,outside ok i src]

#print axioms project_edges
#print axioms bijective
#print axioms substituted
#print axioms agree
end No.Pattern.Action
