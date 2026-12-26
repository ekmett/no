import MerklePrefix

/- Before exposing a message, reserve a list of referenced digests.
   On every safe history an eventual preimage for a reserved value
   was already present when it was referenced. -/
namespace No.GoldPublication
open MerklePrefix Encoding

variable {hist earlier later : History} {pins : List Pin} {d : Pin} {msg : Bytes}

theorem before (safe : Safe hist)
    (cut : hist = later ++ pins.map Event.declare ++ earlier)
    (marked : d ∈ pins) (logged : Event.digest msg d ∈ hist) :
    Event.digest msg d ∈ earlier := by
  rw [List.append_assoc] at cut
  have seen : Event.declare d ∈ pins.map Event.declare ++ earlier :=
    List.mem_append_left _ (List.mem_map_of_mem marked)
  have hit := safe.prior cut ⟨.declare d,seen,List.mem_cons_self⟩ logged
  rcases List.mem_append.mp hit with new|old
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp new
    contradiction
  · exact old

def find (h : History) (d : Pin) : Option Bytes :=
  h.findSome? fun event => match event with
    | .digest m y => if y = d then some m else none
    | .declare _ => none

theorem lookup (safe : Safe hist) (sub : earlier ⊆ hist)
    (logged : Event.digest msg d ∈ earlier) : find earlier d = some msg := by
  have actual := sub logged
  induction earlier with
  | nil => contradiction
  | cons event tail ih =>
    have rest : tail ⊆ hist := fun _ h => sub (List.mem_cons_of_mem _ h)
    rw [find,List.findSome?_cons]
    cases event with
    | declare =>
      exact ih rest ((List.mem_cons.mp logged).resolve_left (by simp))
    | digest m y =>
      by_cases eq : y = d
      · subst y
        have same := safe.unique (sub List.mem_cons_self) actual
        simp [same]
      · simp only [if_neg eq]
        exact ih rest ((List.mem_cons.mp logged).resolve_left (by simp [Ne.symm eq]))

theorem resolved (safe : Safe hist)
    (cut : hist = later ++ pins.map Event.declare ++ earlier)
    (marked : d ∈ pins) (logged : Event.digest msg d ∈ hist) :
    find earlier d = some msg :=
  lookup safe (by rw [cut]; exact fun _ hit => List.mem_append_right _ hit)
    (before safe cut marked logged)

-- A generic monitor can reserve every contiguous 32-byte window.
-- A parser can instead supply just the digest positions it needs.
def windows (bs : Bytes) : List Pin :=
  (List.range (bs.length-31)).map fun i =>
    if h : ((bs.drop i).take 32).length = 32 then ⟨_,h⟩ else ⟨List.replicate 32 0,by simp⟩

theorem count (bs : Bytes) : (windows bs).length = bs.length - 31 := by simp [windows]

theorem contains (stem suffix : Bytes) (d : Pin) : d ∈ windows (stem ++ d.val ++ suffix) := by
  apply List.mem_map.mpr
  refine ⟨stem.length,List.mem_range.mpr (by simp only [List.length_append,d.property]; omega),?_⟩
  have eq : (((stem ++ d.val ++ suffix).drop stem.length).take 32) = d.val := by
    rw [List.append_assoc,List.drop_left]
    simpa only [d.property] using (List.take_left (l₁:=d.val) (l₂:=suffix))
  split
  · exact Subtype.ext eq
  · rename_i missing
    exact False.elim (missing (by rw [eq,d.property]))

#print axioms before
#print axioms lookup
#print axioms resolved
#print axioms contains
end No.GoldPublication
