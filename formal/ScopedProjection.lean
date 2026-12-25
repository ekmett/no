import FixedPorts
import ProjectionReuse

/- Pin identities remain those of the original plan. Only grouping
   treats an always-supplied slot as a literal. A reason may span
   several revisions but must still apply at the new bindings. -/
namespace No.Separator.FixedPorts
open Record Incidence Slice WordPool

variable {p : Plan} {shared : List Nat} {pins next : Pins} {c i : Nat} {fs : Graph}
  {s t : Store} {prior now : Bindings} {w : Witness}

-- A saved factor list addresses the same occurrence positions, not
-- merely some other factor of equal shape on the new assignment.
theorem same_indices (old : ready p shared pins) (fresh : ready p shared next)
    {a : Block (condition p shared pins) c fs} {b : Block (condition p shared next) c fs}
    (label : a.val = b.val) :
    indices (condition p shared pins) c fs a = indices (condition p shared next) c fs b := by
  apply List.filter_congr
  intro k _
  apply Bool.eq_iff_iff.mpr
  cases hit : fs[k]? with
  | none => rfl
  | some f =>
    simp only [Option.any_some,beq_iff_eq,← Fin.val_inj,same_bucket old fresh,label]

-- The old exclusive-owner conclusion holds on every private input.
-- A shared input can occur in several distinct proof slices.
theorem owner_or_shared (ok : ready p shared pins)
    {b : Block (condition p shared pins) c fs}
    (scope : insideScope p fs (indices (condition p shared pins) c fs b) c w)
    (hit : i ∈ w.required.map Prod.fst) :
    i ∈ shared ∨ owner (condition p shared pins) c fs i = b := by
  obtain ⟨q,required,rfl⟩ := List.mem_map.mp hit
  by_cases sharedId : q.1 ∈ shared
  · exact .inl sharedId
  obtain ⟨apart,read,choice⟩ := (scoped_iff.mp scope).1 _ required
  have localId : Local (condition p shared pins) c q.1 :=
    ⟨(private_iff ok _).mpr ⟨(Producer.choice_iff.mp choice).1,sharedId⟩,apart⟩
  obtain ⟨k,index,port⟩ := List.mem_flatMap.mp read
  obtain ⟨f,found,name⟩ := index_iff.mp index
  have used : q.1 ∈ f.ports := by simpa [ports,found] using port
  exact .inr ((own_factor (List.mem_of_getElem? found) (mem_active.mpr ⟨used,localId⟩)).trans name)

-- Count the union after the scoped replays. The original input
-- length bounds this set even if a read appears in many components.
theorem accounted (pool : Store) (ok : ready p shared (bindings p pool now))
    {rs : List (Saved (condition p shared (bindings p pool now)) c fs)}
    (current : ∀ r ∈ rs, Slice.replay p fs
      (indices (condition p shared (bindings p pool now)) c fs r.1) c r.2 now) :
    let ids := (bindings p pool now).map Prod.fst
    let touched := pinUnion (rs.map Prod.snd)
    (∀ a ∈ rs, ∀ b ∈ rs, a.1 ≠ b.1 →
      ∀ k ∈ a.2.required.map Prod.fst, k ∈ b.2.required.map Prod.fst → k ∈ shared) ∧
    touched.size ≤ ids.length ∧
    ids.length - touched.size = (ids.filter fun k => !touched.contains k).length := by
  intro ids touched
  have appliesNow : ∀ q ∈ rs.map Prod.snd, applies q now := by
    intro q hit
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
    exact (Bool.and_eq_true_iff.mp (current _ mem)).1
  have scopedNow := fun r mem => (Bool.and_eq_true_iff.mp (current r mem)).2
  have bound : ∀ proof ∈ rs.map Prod.snd, ∀ q ∈ proof.required, q.1 < p.slots.length := by
    intro proof hit q used
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
    have role := ((scoped_iff.mp (scopedNow r mem)).1 q used).2.2
    exact (List.getElem?_eq_some_iff.mp (Producer.choice_iff.mp role).1).choose
  simp only [ids,touched,List.length_map]
  refine ⟨?_,union_accounted appliesNow bound pool,irrelevant appliesNow bound pool⟩
  intro a ha b hb diff k x y
  rcases owner_or_shared ok (scopedNow a ha) x with hit|left
  · exact hit
  rcases owner_or_shared ok (scopedNow b hb) y with hit|right
  · exact hit
  exact False.elim (diff (left.symm.trans right))

-- The precondition is an independently replayed claim over original
-- gates and original live word IDs. The component route supplies no
-- extra numerical evidence. In particular a changed required pin
-- cannot pass the retain check merely because the block is unchanged.
theorem reuse {useful : Bool} {back : Links} {claim : Nat → Prop}
    (old : ready p shared pins) (fresh : ready p shared (bindings p t now))
    {a : Block (condition p shared pins) c fs}
    {b : Block (condition p shared (bindings p t now)) c fs}
    (tag : a.val = b.val)
    (checked : valid (condition p shared (bindings p t now)) c fs back)
    (scope : insideScope p fs (indices (condition p shared pins) c fs a) c w)
    (cycle : Internal (indices (condition p shared pins) c fs a) w.cycle)
    (held : LivePins s w) (same : Preserves s.values t.values)
    (replayed : Conditional p (gates fs w) (assumptions s w) c claim)
    (retained : retain fs (indices (condition p shared pins) c fs a) w useful prior now) :
    Conditional (condition p shared (bindings p t now)) ((cut checked).part b)
      (bindings p t now) c claim := by
  have live := pins_subset scope held same (retain_iff.mp retained).2.1
  have hit := FixedPorts.replay fresh replayed live
  rw [same_indices old fresh tag] at scope cycle
  exact hit.reuse (gates_subset checked scope cycle) (List.Subset.refl _)

-- Both claims read port 3. It remains an original choice for replay,
-- even though the grouping ignores its edges. A stale word and a
-- citation from the other component must both fail.
#guard
  let fs : Graph := [.equal 1 0,.less 1 3,.equal 2 0,.less 2 3]
  let p : Plan := ⟨4,[none,none,none,none],fs.flatMap Factor.emit⟩
  let q := condition p [3] [(3,2)]
  let group := fun i => indices q 0 fs (owner q 0 fs i)
  let pins := fun (k : UInt64) (i : Nat) => if i = 3 then some (single k) else none
  let left : Witness := ⟨[1],[(3,single 2)],none⟩
  let right : Witness := ⟨[3],[(3,single 2)],none⟩
  Slice.replay p fs (group 1) 0 left (pins 2) &&
    Slice.replay p fs (group 2) 0 right (pins 2) &&
    !Slice.replay q fs (group 1) 0 left (pins 2) &&
    !Slice.replay p fs (group 2) 0 left (pins 2) &&
    !retain fs (group 1) left true (pins 2) (pins 3) &&
    (pinUnion [left,right]).size == 1

#print axioms same_indices
#print axioms owner_or_shared
#print axioms accounted
#print axioms reuse
end No.Separator.FixedPorts
