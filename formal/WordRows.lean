import FlatRows
import StoredColumns
import WordViews

/- Interpret freshly pinned cells at their original IDs, not the
   position of a swapped column. Only live natural entries of this
   table and the pins it actually reads need a common numeric name. -/
namespace No.WordPool.Rows
open Centered SharedCalc.Pooled Separator FlatRows

def decode (s : Store) (w : Word) :=
  ((read s.values w false).map fun x => x.value.toNat).getD 0

def Held (s : Store) (w : Word) := Live s w (decode s w)

def Supplied (s : Store) (words : List Word) := ∀ w ∈ words, Held s w

def named (s : Store) (pin : Nat → Option Word) (i : Nat) := (pin i).map (decode s)

variable {h : Hash} {s : Store} {row : List Word} {raw : List (List Word)}
  {es : Edits Word} {ids : List Nat} {pin : Nat → Option Word}

theorem Held.of_live {x : Nat} {w : Word} (known : Live s w x) :
    Held s w ∧ decode s w = x := by
  obtain ⟨cell,entry,eq⟩ := known.2
  have val : cell.value = x := congrArg Prod.fst eq
  have decoded : decode s w = x := by simp [decode,entry,val]
  exact ⟨by rwa [Held,decoded],decoded⟩

private theorem equal (live : History h s) {a b} (left : Held s a) (right : Held s b) :
    a = b ↔ decode s a = decode s b := by
  have same := SharedCalc.Pooled.same live left right
  dsimp only at same
  rw [same];omega

private theorem Supplied.remove (all : Supplied s row) (i : Nat) :
    Supplied s (Column.remove row i) := by
  intro x hit
  rw [Column.remove] at hit
  split at hit <;> try contradiction
  next last got =>
    apply all
    rcases List.mem_or_eq_of_mem_set hit with entry|rfl
    · exact List.dropLast_subset _ entry
    · obtain ⟨first,rfl⟩ := List.getLast?_eq_some_iff.mp got
      simp

def readings (s : Store) (es : Edits Word) :=
  es.map fun p => (p.1,decode s p.2)

private theorem edit_readings (s : Store) (pin : Nat → Option Word) (ids : List Nat) :
    readings s (edits ids pin) = edits ids (named s pin) := by
  rw [readings,edits,edits,List.map_filterMap]
  congr 1
  funext i
  cases read : ids[i]? with
  | none => rfl
  | some k => cases target : pin k <;> simp [named,target]

private theorem limited (known : ∀ i ∈ ids, ∀ w ∈ pin i, Held s w) :
    ∀ p ∈ edits ids pin, Held s p.2 := by
  rintro ⟨i,w⟩ hit
  obtain ⟨k,read,supplied⟩ := edits_iff.mp hit
  exact known k (List.mem_of_getElem? read) w supplied

theorem restricted (live : History h s) (good : Supplied s row) (pins : ∀ p ∈ es, Held s p.2) :
    (Column.restrictRow row es).map (List.map (decode s)) =
      Column.restrictRow (row.map (decode s)) (readings s es) ∧
      ∀ ys ∈ Column.restrictRow row es, Supplied s ys := by
  induction es generalizing row with
  | nil => exact ⟨rfl,by intro ys eq;cases eq;exact good⟩
  | cons p es ih =>
    obtain ⟨i,w⟩ := p
    have test : (row.map (decode s))[i]? = some (decode s w) ↔ row[i]? = some w := by
      cases slot : row[i]? with
      | none => simp [slot]
      | some x =>
        have same := equal live (good x (List.mem_of_getElem? slot)) (pins _ List.mem_cons_self)
        simpa [slot] using same.symm
    have next := ih (good.remove i) (fun p h => pins _ (List.mem_cons_of_mem _ h))
    by_cases tested : row[i]? = some w
    · simpa [readings,Column.restrictRow,test,tested,Column.remove_map] using next
    · simp only [readings,List.map_cons,Column.restrictRow,test,tested,if_false]
      simp

private theorem decoded (live : History h s) (good : ∀ r ∈ raw, Supplied s r)
    (pins : ∀ p ∈ es, Held s p.2) :
    (reduced raw es).map (List.map (decode s)) =
      reduced (raw.map (List.map (decode s))) (readings s es) := by
  induction raw with
  | nil => rfl
  | cons r rows ih =>
    have eq := (restricted live (good _ List.mem_cons_self) pins).1
    have rest := ih (fun a hit => good a (List.mem_cons_of_mem _ hit))
    simp only [reduced,List.map_cons,List.filterMap_cons,← eq] at rest ⊢
    cases Column.restrictRow r es <;> simp [rest]

private theorem preserved (live : History h s) (good : ∀ r ∈ raw, Supplied s r)
    (pins : ∀ p ∈ es, Held s p.2) :
    Supplied s (reduced raw es).flatten := by
  intro w hit
  obtain ⟨ys,row,mem⟩ := List.mem_flatten.mp hit
  obtain ⟨r,old,read⟩ := List.mem_filterMap.mp row
  exact (restricted live (good _ old) pins).2 ys read _ mem

-- Logical rows retain their original assignment, including hidden
-- positions. Filter order is stable even when the column order changes.
def agrees (extra : Pins) (v : Values) := extra.all fun p => v p.1 == p.2

theorem agrees_iff (extra : Pins) (v : Values) : agrees extra v ↔ Pinned extra v := by
  simp [agrees,Pinned]

def survivors (extra : Pins) (vs : List Values) := vs.filter (agrees extra)

variable {vs : List Values} {keep : List Nat} {extra changes : Pins}

private theorem semantic (plan : Column.layout ids changes = some (keep,extra)) (vs : List Values) :
    reduced (vs.map fun v => ids.map v) changes = (survivors extra vs).map fun v => keep.map v := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [reduced,List.map_cons,List.filterMap_cons,survivors,List.filter_cons] at ih ⊢
    by_cases pass : agrees extra v
    · have hit := (Column.restrict_iff plan v (keep.map v)).mpr
        ⟨(agrees_iff ..).mp pass,rfl⟩
      simp [pass,hit,ih]
    · have miss : Column.restrictRow (ids.map v) changes = none := by
        cases call : Column.restrictRow (ids.map v) changes with
        | none => rfl
        | some out => exact absurd ((agrees_iff ..).mpr
            ((Column.restrict_iff plan v out).mp call).1) pass
      simp [pass,miss,ih]

def Payload (s : Store) (raw : List (List Word)) (ids : List Nat) (vs : List Values) :=
  (∀ r ∈ raw, Supplied s r) ∧ raw.map (List.map (decode s)) = vs.map fun v => ids.map v

private theorem Payload.sized (data : Payload s raw ids vs) :
    ∀ r ∈ raw, r.length = ids.length := by
  intro r hit
  have member := List.mem_map_of_mem (f:=List.map (decode s)) hit
  rw [data.2] at member
  obtain ⟨v,_,eq⟩ := List.mem_map.mp member
  simpa using (congrArg List.length eq).symm

theorem retained (live : History h s) (data : Payload s raw ids vs)
    (known : ∀ i ∈ ids, ∀ w ∈ pin i, Held s w)
    (plan : Column.layout ids (edits ids (named s pin)) = some (keep,extra)) :
    Payload s (reduced raw (edits ids pin)) keep (survivors extra vs) := by
  constructor
  · intro r mem w seen
    exact preserved live data.1 (limited known) w (List.mem_flatten.mpr ⟨r,mem,seen⟩)
  · rw [decoded live data.1 (limited known),edit_readings,data.2,semantic plan]

-- The exact acceptance threshold concerns the live prefix only. The
-- stale suffix is never decoded, even when there are no survivors.
theorem compact (live : History h s) (data : Payload s raw ids vs)
    (known : ∀ i ∈ ids, ∀ w ∈ pin i, Held s w) (tail : List Word) (budget : Nat) :
    let changes := edits ids pin
    let required := work ids.length raw changes
    let run := fix ids.length raw.length (raw.flatten ++ tail) changes budget
    ∃ keep extra, Column.layout ids (edits ids (named s pin)) = some (keep,extra) ∧
      (∀ i x, (i,x) ∈ extra ↔ i ∈ ids ∧ named s pin i = some x) ∧
      (run.isSome ↔ required ≤ budget) ∧
      ∀ out ∈ run, out.left = budget-required ∧ Supplied s out.data ∧
        out.count = (survivors extra vs).length ∧
        out.data.map (decode s) = (Stored.pack keep (survivors extra vs)).data := by
  obtain ⟨keep,extra,plan,original⟩ := layout ids (named s pin)
  refine ⟨keep,extra,plan,original,complete_iff data.sized (valid ids pin) tail budget,?_⟩
  intro out call
  obtain ⟨cells,decoded⟩ := retained live data known plan
  rw [Option.mem_def,fix_ok data.sized (valid ids pin),publish] at call
  split at call <;> try contradiction
  cases call
  refine ⟨rfl,?_,?_,?_⟩
  · intro w hit
    obtain ⟨r,mem,used⟩ := List.mem_flatten.mp hit
    exact cells r mem w used
  · simpa using congrArg List.length decoded
  · simpa [Stored.pack,List.flatMap_def] using congrArg List.flatten decoded

-- Use the same pin witness as the abstract column layout. Neither
-- an equal stored value nor a different original alias changes a row ID.
theorem exact {p : Record.Plan} {n : Nat} {d : Cut p n} {j : Fin n} {before after : Pins}
    (prior : Exact (Row d j before) vs.get)
    (more : ∀ q, q ∈ after ↔ q ∈ before ∨ q ∈ extra)
    (plan : Column.layout ids changes = some (keep,extra)) :
    Exact (Row d j after) (survivors extra vs).get := by
  have known := prior.fix more plan
  have passes (v : Values) :
      (Column.restrictRow (ids.map v) changes).isSome ↔ agrees extra v := by
    simp only [Option.isSome_iff_exists,Column.restrict_iff plan,agrees_iff]
    exact ⟨fun ⟨_,pins,_⟩ => pins,fun pins => ⟨_,pins,rfl⟩⟩
  constructor
  · intro k
    have member := List.mem_filter.mp ((survivors extra vs).get_mem k)
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp member.1
    have pass := (passes (vs.get i)).mpr (by rw [eq];exact member.2)
    rw [← eq]
    exact known.sound ⟨i,pass⟩
  · intro v checked
    obtain ⟨⟨i,test⟩,rfl⟩ := known.complete v checked
    exact List.mem_iff_get.mp (List.mem_filter.mpr ⟨vs.get_mem i,(passes _).mp test⟩)
  · have nd : vs.Nodup := by
      rw [List.Nodup,List.pairwise_iff_getElem]
      intro i j hi hj lt eq
      have same := prior.unique (show vs.get ⟨i,hi⟩ = vs.get ⟨j,hj⟩ from eq)
      exact (Nat.ne_of_lt lt) (congrArg Fin.val same)
    have distinct : (survivors extra vs).Nodup := List.Pairwise.filter _ nd
    intro i j eq
    apply Fin.ext
    apply List.getElem?_inj i.isLt distinct
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
    exact congrArg some eq

-- A complete component table remains reconstructible on the columns
-- left by the physical scan. Revisions in unrelated components have
-- no effect on these pins.
theorem columns {p : Record.Plan} {n : Nat} {d : Cut p n} {j : Fin n}
    {before after : Pins} {key : Nat} {allIds}
    (prior : Exact (Row d j (inputs d j key before)) vs.get)
    (more : ∀ q, q ∈ after ↔ q ∈ before ∨ q ∈ extra)
    (localPins : ∀ q ∈ extra, d.owner q.1 = j)
    (plan : Column.layout ids changes = some (keep,extra))
    (schema : Reconstructible p allIds)
    (stored : ∀ i ∈ allIds, d.owner i = j → i ≠ d.wire → i ∉ before.map Prod.fst → i ∈ ids) :
    Exact (fun data => ∃ v, Row d j (inputs d j key after) v ∧ keep.map v = data)
      (Stored.pack keep (survivors extra vs)).read := by
  have added (q) :
      q ∈ inputs d j key after ↔ q ∈ inputs d j key before ∨ q ∈ extra := by
    simp only [inputs,List.mem_cons,List.mem_filter,beq_iff_eq,more]
    grind
  have read : (Stored.pack keep (survivors extra vs)).read =
      fun i => keep.map ((survivors extra vs).get i) := funext (Stored.read_pack keep (survivors extra vs))
  rw [read]
  apply (Rows.exact prior added plan).store_part schema
  intro i used own apart fresh
  apply Column.layout_keeps plan
  · apply stored i used own apart
    intro pinned
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp pinned
    exact fresh (List.mem_map_of_mem ((more q).mpr (.inl mem)))
  · intro pinned
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp pinned
    exact fresh (List.mem_map_of_mem ((more q).mpr (.inr mem)))

-- At zero width the empty tuple has one cursor exactly when it is
-- present. Counting occupied cells would confuse that case with failure.
theorem empty_columns {P : List Nat → Prop} (table : Exact P (Stored.pack [] vs).read) :
    vs.length ≤ 1 ∧ (vs.length = 1 ↔ P []) := by
  have only : vs.length ≤ 1 := by
    apply Classical.byContradiction
    intro many
    let a : Fin vs.length := ⟨0,by omega⟩
    let b : Fin vs.length := ⟨1,by omega⟩
    have same : a = b := table.unique (show (Stored.pack [] vs).read a =
      (Stored.pack [] vs).read b by simp [Stored.Table.read,Stored.pack])
    exact Nat.zero_ne_one (congrArg Fin.val same)
  refine ⟨only,?_⟩
  constructor
  · intro count
    simpa [Stored.Table.read,Stored.pack] using table.sound ⟨0,show 0 < vs.length by omega⟩
  · intro witness
    obtain ⟨i,_⟩ := table.complete _ witness
    have fits : i.val < vs.length := i.isLt
    omega

#print axioms Held.of_live
#print axioms restricted
#print axioms retained
#print axioms compact
#print axioms exact
#print axioms columns
#print axioms empty_columns
end No.WordPool.Rows
