import SweepRelabel
import SparseSweep

/- Reuse a sparse step across a relabeling of the same two checked
   assignments. The packed input order may differ. The old-value
   stores use physical slots and corrections use gate indices. -/
namespace No.Relabel
open Record Boundary ResidualSweep
open SlotSweep (Colors)
open AffineTape (Def)

private theorem literal {p q r s} (ok : valid p q r s = true) (back : valid q p s r = true)
    (i : Nat) : p.slots.toArray[index r i]? = p.slots.toArray[i]? := by
  rw [List.getElem?_toArray,List.getElem?_toArray]
  obtain ⟨⟨_,slots,_,_,_,size,_⟩,_⟩ := valid_iff.mp ok
  by_cases active : i ∈ hidden p
  · have here := private_slot .opening p _ active
    have there := private_slot .opening q _ (stays ok active).2
    rw [slots,there,← slots,here]
  by_cases hit : i < p.slots.length
  · rw [((valid_iff.mp back).2 i (slots ▸ hit)).2.2 active |>.2]
  · simp [index,show r.size ≤ i by omega]

-- Only the affine destination and product occurrence affect this
-- history. The pin, byte representation and unused row columns are
-- deliberately absent from the alignment condition.
private inductive Aligned (f : Nat → Nat) : List Event → List Event → Prop
  | nil : Aligned f [] []
  | cons {a b as bs}
      (affine : b.action.defn = a.action.defn.map (op f))
      (cut : b.product = a.product.map (op f))
      (tail : Aligned f as bs) : Aligned f (a::as) (b::bs)

private theorem aligned {n f} {slots : Array (Option Nat)}
    (ren : FreeList.Renaming n f) (fixed : ∀ i, slots[f i]? = slots[i]?)
    (gs : List Gate) (j : Extraction.Slot) {seen next : Std.HashSet Nat}
    (prior : ∀ i, f i ∈ next ↔ i ∈ seen) (old new : List Nat) :
    Aligned f (timeline slots j gs seen old)
      (timeline slots j (gs.map (gate f)) next new) := by
  induction gs generalizing seen next old new with
  | nil => exact .nil
  | cons g gs ih =>
    have later : ∀ i, f i ∈ next.insertMany (gate f g).reads ↔ i ∈ seen.insertMany g.reads := by
      intro i
      simp only [reads,Std.HashSet.mem_insertMany_list,List.contains_iff,prior,ren.mem]
    have layout : (Wiring.layout (gate f g)).isSome = (Wiring.layout g).isSome := by
      cases g <;> rfl
    rw [List.map_cons,timeline,timeline]
    cases l : Wiring.layout g <;> cases k : Wiring.layout (gate f g) <;> simp [l,k] at layout
    · exact ih later old new
    · have mapped := select_eq (fun i j => (ren.eq i j).mp) fixed prior
      apply Aligned.cons _ _ (ih later _ _)
      · exact mapped .affine g
      · simp only [event,mapped]
        cases select .affine slots seen g <;> rfl

private theorem indices (f : Nat → Nat) (gs : List Gate) (k : Nat) :
    CurrentSweep.indices (gs.map (gate f)) k = CurrentSweep.indices gs k := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,CurrentSweep.indices,CurrentSweep.indices,List.zipIdx_cons,List.zipIdx_cons,
      List.filterMap_cons,List.filterMap_cons]
    have later := ih (k+1)
    unfold CurrentSweep.indices at later
    rw [later]
    cases g <;> rfl

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]

private theorem counts {f as bs x y u v} (sync : Aligned f as bs)
    (old : ∀ i, u (f i) = x i) (new : ∀ i, v (f i) = y i) (n : Nat) :
    (as.drop n).countP (SparseSweep.changed x y) =
      (bs.drop n).countP (SparseSweep.changed u v) := by
  induction sync generalizing n with
  | nil => simp
  | @cons a b as bs _ cut _ ih =>
    cases n with
    | succ n => exact ih n
    | zero =>
      have same : SparseSweep.changed x y a = SparseSweep.changed u v b := by
        unfold SparseSweep.changed
        rw [cut]
        cases a.product <;> simp [op,old,new]
      simpa [List.countP_cons,same] using ih 0

omit [Lean.Grind.Field F] [DecidableEq F] in
private theorem stores {f as bs c d} {x u : Values} (sync : Aligned f as bs)
    (slots : ∀ i, Colors.slot d (f i) = Colors.slot c i)
    (old : ∀ i, u (f i) = x i) (cast : Nat → F) (ids : List Nat) (n : Nat) :
    ((ids.zip as).take n).filterMap (CurrentSweep.write c (fun t => cast (x t.z))) =
      ((ids.zip bs).take n).filterMap (CurrentSweep.write d (fun t => cast (u t.z))) := by
  induction sync generalizing ids n with
  | nil => simp
  | @cons a b as bs affine _ _ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases ids with
      | nil => rfl
      | cons k ids =>
        have same : CurrentSweep.write c (fun t => cast (x t.z)) (k,a) =
            CurrentSweep.write d (fun t => cast (u t.z)) (k,b) := by
          simp [CurrentSweep.write,affine,op,slots,old,Function.comp_def]
        simp only [List.zip_cons_cons,List.take_succ_cons,List.filterMap_cons,same,ih]

private theorem corrections {f as bs x y u v} (sync : Aligned f as bs)
    (old : ∀ i, u (f i) = x i) (new : ∀ i, v (f i) = y i) (cast : Nat → F)
    (ids : List Nat) :
    (ids.zip as).filterMap (SparseSweep.note (cast ∘ x) (cast ∘ y)) =
      (ids.zip bs).filterMap (SparseSweep.note (cast ∘ u) (cast ∘ v)) := by
  induction sync generalizing ids with
  | nil => simp
  | @cons a b as bs _ cut _ ih =>
    cases ids with
    | nil => rfl
    | cons k ids =>
      have same : SparseSweep.note (cast ∘ x) (cast ∘ y) (k,a) =
          SparseSweep.note (cast ∘ u) (cast ∘ v) (k,b) := by
        simp only [SparseSweep.note,cut]
        cases a.product <;> simp [op,FusedSweep.record,old,new]
      simp only [List.zip_cons_cons,List.filterMap_cons,same,ih]

private theorem histories {f as bs c d x y u v ids} {left right : SparseSweep.Trace F}
    (sync : Aligned f as bs)
    (slots : ∀ i, Colors.slot d (f i) = Colors.slot c i)
    (old : ∀ i, u (f i) = x i) (new : ∀ i, v (f i) = y i) (cast : Nat → F)
    (source : SparseSweep.Correct c cast x y ids as left)
    (target : SparseSweep.Correct d cast u v ids bs right) : left = right := by
  have length (n) : left.spent ≤ n ↔ right.spent ≤ n := by
    rw [source.1,target.1,counts sync old new]
  have spent := Nat.le_antisymm ((length _).mpr (Nat.le_refl _)) ((length _).mp (Nat.le_refl _))
  have writes : left.writes = right.writes := by
    rw [source.2.1,target.2.1,spent,stores sync slots old]
  have notes : left.notes = right.notes := by
    rw [source.2.2,target.2.2,corrections sync old new]
  cases left; cases right; congr

private theorem mapped {p q r s data xs ys} (ok : valid p q r s = true)
    (a : accepted p data xs) (b : accepted q data ys) :
    ∀ i, values ys (index r i) = values xs i := by
  obtain ⟨ws,got,same,_⟩ := transport ok a
  obtain rfl := accepted_unique got b
  exact same

-- Replay the same edit in a common field. Both computations stop at
-- the same frontier, write the same physical slots and produce the same
-- correction stack. The target can consume the source stack directly.
theorem sparse {p q r s prev now xs ys us vs prime}
    (ok : valid p q r s = true) (back : valid q p s r = true)
    (old : accepted p prev xs) (new : accepted p now ys)
    (old' : accepted q prev us) (new' : accepted q now vs)
    (e : Air.Encoding F prime) :
    let c := FieldAllocation.allocate p
    let d := FieldAllocation.allocate q
    ∃ a, SparseSweep.replay p c e.cast (tapeInputs p prev xs) (tapeInputs p now ys) .x =
        some a ∧
      SparseSweep.replay q d e.cast (tapeInputs q prev us) (tapeInputs q now vs) .x =
        some a ∧
      ∀ mode j ws ts, FusedSweep.pair mode (timeline q.slots.toArray j q.gates ∅ []) ws = some ts →
        let done := SparseSweep.reverse d mode q.slots.length (e.cast ∘ values vs)
          ((CurrentSweep.indices q.gates).zip ts) a.notes.reverse
        done.2 = [] ∧ reverseRun mode e p c xs ys j ws = some done.1 := by
  have ep := ExactAllocation.checked_scope (scope old)
  have eq := ExactAllocation.checked_scope (scope old')
  have fp := FieldAllocation.checked_scope (scope old)
  have fq := FieldAllocation.checked_scope (scope old')
  obtain ⟨a,prior,source,_⟩ := SparseSweep.checked e fp ep
    ((ExactSweep.replay_iff ep).mpr old) ((ExactSweep.replay_iff ep).mpr new)
  obtain ⟨b,later,observer,consume⟩ := SparseSweep.checked e fq eq
    ((ExactSweep.replay_iff eq).mpr old') ((ExactSweep.replay_iff eq).mpr new')
  have sync : Aligned (index r) (timeline p.slots.toArray .x p.gates ∅ [])
      (timeline q.slots.toArray .x q.gates ∅ []) := by
    obtain ⟨⟨_,slots,gates,_⟩,_⟩ := valid_iff.mp ok
    rw [← slots,gates]
    exact aligned (FieldAllocation.wire_map ok) (literal ok back) _ _ (by simp) _ _
  have same : a = b := by
    have ids : CurrentSweep.indices q.gates = CurrentSweep.indices p.gates := by
      rw [(valid_iff.mp ok).1.2.2.1]
      exact indices _ _ _
    rw [ids] at observer
    exact histories sync (fun i => ((FieldAllocation.transport ok).2 i).1)
      (mapped ok old old') (mapped ok new new') e.cast source observer
  subst b
  refine ⟨a,prior,later,?_⟩
  intro mode j ws ts paired
  obtain ⟨empty,clear,bias⟩ := consume mode j ws ts paired
  refine ⟨empty,?_⟩
  rw [reverse_allocated ok old new old' new',reverse_result fq old' new',
    if_pos ((pair_iff mode q j ws).mp (Option.isSome_iff_exists.mpr ⟨ts,paired⟩)),
    ← clear,← bias]

#print axioms sparse
end No.Relabel
