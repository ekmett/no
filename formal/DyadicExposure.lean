import WeightedDraw
import BitTape

/- Range.bound supplies two independently trimmed binary endpoints.
   Some bits denote the binary fraction 0.bits and none denotes one.
   A later callback may require finer precision than every earlier one. -/
namespace No.DyadicExposure
open Exposure SignedText
open AnswerShuffle (Key)

abbrev Endpoint := Option (List Bool)

def places (e : Endpoint) := (e.getD []).length

def units (precision : Nat) (e : Endpoint) :=
  (e.map BitTape.number).getD 1 * 2^(precision - places e)

structure Observation (α : Type) where
  low : Endpoint
  high : Endpoint
  answer : Option α

variable {α : Type} {depth : Nat} {xs : List (Observation α)}

def digits (e : Observation α) := max (places e.low) (places e.high)

def precision (xs : List (Observation α)) :=
  xs.foldr (fun e n => max (digits e) n) 0

def aligned (n : Nat) (e : Observation α) : Path α :=
  ⟨units n e.low, units n e.high, e.answer⟩

def normalize (xs : List (Observation α)) := xs.map (aligned (precision xs))

-- Callers never supply a grid depth. The longest endpoint is sufficient
-- for all earlier endpoints, including the two extremes.
def release (d : Application) (row : α → Key) (xs : List (Observation α)) :=
  WeightedTable.release d row (precision xs) (normalize xs)

theorem least (xs : List (Observation α)) (d) :
    precision xs ≤ d ↔ ∀ e ∈ xs, digits e ≤ d := by
  induction xs with
  | nil => simp [precision]
  | cons e xs ih =>
    change max (digits e) (precision xs) ≤ d ↔ _
    rw [Nat.max_le,ih,List.forall_mem_cons]

theorem at_more {e} (ready : places e ≤ depth) (k) :
    units (depth+k) e = units depth e * 2^k := by
  rw [units,units,show depth+k-places e = depth-places e+k by omega,Nat.pow_add,Nat.mul_assoc]

-- The common scale can be shorter than the originating range state
-- when both printed endpoints end in zero bits.
theorem width_at {e : Observation α} (ok : digits e ≤ depth) (n) :
    (aligned (depth+n) e).width = (aligned depth e).width * 2^n := by
  obtain ⟨l,r⟩ := Nat.max_le.mp ok
  simp only [Exposure.Path.width,aligned,at_more l n,at_more r n,Nat.sub_mul]

theorem same_width {e : Observation α} {a b}
    (left : digits e ≤ a) (right : digits e ≤ b) :
    (aligned a e).width * 2^b = (aligned b e).width * 2^a := by
  rw [←width_at left b,←width_at right a,Nat.add_comm]

theorem resized (ready : precision xs ≤ depth) :
    xs.map (aligned depth) = (normalize xs).map (Path.scale (depth - precision xs)) := by
  rw [normalize,List.map_map]
  apply List.map_congr_left
  intro e mem
  have bounds := (least xs _).mp (Nat.le_refl _) e mem
  obtain ⟨l,r⟩ := Nat.max_le.mp bounds
  have moved (endpoint : Endpoint) (ok : places endpoint ≤ precision xs) :
      units depth endpoint = units (precision xs) endpoint * 2^(depth-precision xs) := by
    simpa only [Nat.add_sub_of_le ready] using at_more ok (depth-precision xs)
  simp only [aligned,Function.comp_apply,Path.scale,moved _ l,moved _ r]

theorem aligned_prefix (xs ys : List (Observation α)) :
    let d := precision (xs ++ ys)
    normalize (xs ++ ys) =
      (normalize xs).map (Path.scale (d - precision xs)) ++ ys.map (aligned d) := by
  intro d
  have bound : precision xs ≤ d := (least xs d).mpr fun e h =>
    (least (xs ++ ys) d).mp (Nat.le_refl _) e (List.mem_append_left _ h)
  rw [normalize,List.map_append,resized bound]

theorem raised_rows (row : α → Key) (xs : List (Path α)) (k) :
    WeightedTable.rows row (xs.map (Path.scale k)) = WeightedTable.rows row xs := by
  simp only [WeightedTable.rows,WeightedTable.wins,List.filter_map,List.map_map]
  rfl

theorem raised_bucket (d : Application) (row : α → Key) (xs : List (Path α)) (k key) :
    WeightedTable.bucket d row (xs.map (Path.scale k)) key =
      (WeightedTable.bucket d row xs key).map (Path.scale k) := by
  simp only [WeightedTable.bucket,WeightedTable.wins,List.filter_map]
  rfl

theorem raised_route {d row order c} {xs : List (Path α)} {p} (k) :
    WeightedTable.Routed d row (xs.map (Path.scale k)) order c (p.scale k) ↔
      WeightedTable.Routed d row xs order c p := by
  have injective : ∀ q : Path α, q.scale k = p.scale k ↔ q = p := by
    intro q
    have same {a b : Nat} : a * 2^k = b * 2^k ↔ a = b :=
      ⟨Nat.mul_right_cancel (Nat.pow_pos (by decide)),fun h => h ▸ rfl⟩
    cases q; cases p
    simp [Path.scale,same]
  simp only [WeightedTable.Routed,WeightedTable.publicDeck,raised_rows,raised_bucket,
    List.length_map,List.getElem?_map,Option.map_eq_some_iff,injective]
  simp only [exists_eq_right]
  rfl

theorem precision_independent (d : Application) (row : α → Key)
    (ready : precision xs ≤ depth) :
    WeightedTable.release d row depth (xs.map (aligned depth)) = release d row xs := by
  rw [resized ready]
  generalize eq : depth - precision xs = k
  have raised : closed depth ((normalize xs).map (Path.scale k)) =
      closed (precision xs) (normalize xs) := by
    simpa only [←eq,Nat.add_sub_of_le ready] using scale_closed (precision xs) k (normalize xs)
  simp only [release,WeightedTable.release,WeightedTable.complete,WeightedTable.table,
    WeightedTable.matchesCensus,raised,raised_rows]

-- Omitting a nonempty tail cannot release a table, even if the omitted
-- callbacks would all repeat known proofs or report terminal failures.
theorem incomplete {d : Application} {row : α → Key} {ys : List (Observation α)} {e}
    (ok : closed (precision (xs ++ e::ys)) (normalize (xs ++ e::ys))) :
    release d row xs = none := by
  let depth := precision (xs ++ e::ys)
  have bound : precision xs ≤ depth := (least xs depth).mpr fun p h =>
    (least (xs ++ e::ys) depth).mp (Nat.le_refl _) p (List.mem_append_left _ h)
  rw [←precision_independent d row bound]
  let observed := xs.map (aligned depth)
  let event := aligned depth e
  let tail := ys.map (aligned depth)
  have full : closed depth (observed ++ event::tail) := by
    simpa only [normalize,List.map_append,List.map_cons] using ok
  suffices closed depth observed ≠ true by
    change WeightedTable.release d row depth observed = none
    simp [WeightedTable.release,WeightedTable.complete,Bool.eq_false_iff.mpr this]
  intro complete
  have pos := (bounds full (e:=event) (by simp)).1
  have len := totals full
  have prior := totals complete
  simp only [mass,if_true,List.map_append,List.map_cons,List.sum_append_nat,List.sum_cons] at len prior
  unfold Path.width at *
  omega

-- A partial delivery can already contain every public key. The failed
-- tail is still necessary, and can introduce a new endpoint precision.
#guard Id.run do
  let some d := Application.parse "p : nat -> type = x => lt x 2. %query p _."
    | return false
  let first : List (Observation Key) := [⟨some [],some [true],some [0]⟩,
    ⟨some [true],some [true,true],some [1]⟩]
  let rest : List (Observation Key) := [⟨some [true,true,true],none,none⟩,
    ⟨some [true,true],some [true,true,true],none⟩]
  let all := first ++ rest
  let some table := release d id all | return false
  return (release d id first).isNone && precision first == 2 && precision all == 3 &&
    table.keys == #[[0],[1]] && mass Option.isNone (normalize all) == 2

#print axioms same_width
#print axioms least
#print axioms aligned_prefix
#print axioms raised_route
#print axioms precision_independent
#print axioms incomplete
end No.DyadicExposure
