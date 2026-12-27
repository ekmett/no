import ChoiceObserve
import ChoiceSwitchSound
import ChoiceExact

namespace No.ChoiceRelation.Observe
set_option autoImplicit false
open Partial (Link Reduction)
open ChoiceTape (Within)

variable {p q : Reduction} {ds : List Demand} {count : Nat} {js full : List Nat}

private theorem built (hit : lower p count ds = some q) :
    preflight p.sizes p.tests ∧ count ≤ p.sizes.length ∧
    (∀ d ∈ ds, d.site < count ∧ d.row < count) ∧
    (∃ r, Partial.lower p.sizes (links p ds) = some r ∧ q = combine p r) ∧
    preflight q.sizes q.tests := by
  simp [lower,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨pre,⟨le,_⟩,all,_,r,placed,ready,rfl⟩ := hit
  exact ⟨pre,le,all,⟨r,placed,rfl⟩,ready⟩

theorem lower_count (hit : lower p count ds = some q) : count ≤ p.sizes.length :=
  (built hit).2.1

theorem lower_preflight (hit : lower p count ds = some q) :
    preflight q.sizes q.tests := (built hit).2.2.2.2

private theorem active {ns : List Nat} {d : Demand} (ok : Within ns js)
    (fit : (d.link ns.toArray).Fits ns) (inside : d.site < count ∧ d.row < count) :
    (d.link ns.toArray).Agrees js ↔
      ((js.take count)[d.site]? = some d.ordinal →
        ∃ k, (js.take count)[d.row]? = some k ∧ d.labels[k]? = some d.key) := by
  obtain ⟨j,hit,lt⟩ := Switch.chosen ok fit.1
  simp only [Demand.link,List.length_map,List.length_range,List.getElem?_toArray] at lt hit
  rw [List.getElem?_take,if_pos inside.1]
  by_cases selected : j = d.ordinal
  · subst j
    simp [Link.Agrees,Demand.link,Endpoint.lookup,hit,List.getElem?_range lt,
      inside.2,Option.bind_eq_some_iff]
  · simp [Link.Agrees,Demand.link,hit,List.getElem?_range lt,selected]

-- All earlier tests inspect the original prefix, even if the new
-- links add auxiliary rows after an already lowered reduction.
private theorem original (pre : preflight p.sizes p.tests) :
    (∀ t ∈ p.tests, t.Agrees full) ↔ ∀ t ∈ p.tests, t.Agrees (full.take p.sizes.length) := by
  have same {e : Endpoint} (fit : e.Fits p.sizes) :
      e.lookup (full.take p.sizes.length) = e.lookup full := by
    simp only [Endpoint.lookup,List.getElem?_take,if_pos (List.getElem?_eq_some_iff.mp fit).choose]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro mem
  obtain ⟨l,r⟩ := (preflight_iff.mp pre).1.2 t mem
  rw [Observation.Agrees,Observation.Agrees,same l,same r]

theorem lower_lift (hit : lower p count ds = some q) (js : List Nat) :
    q.lift js = extend p ds (p.lift js) := by
  obtain ⟨_,_,_,⟨r,placed,rfl⟩,_⟩ := built hit
  rw [(Partial.lowered placed).2]
  rfl

theorem lower_prefix (hit : lower p count ds = some q) (same : (p.lift js).take count = js)
    (len : js.length = count) : (q.lift js).take count = js := by
  have le : count ≤ (p.lift js).length := by
    have eq := congrArg List.length same
    rw [List.length_take] at eq
    omega
  rw [lower_lift hit,extend,List.take_append_of_le_length le,same]

theorem lower_exact (hit : lower p count ds = some q) :
    Valid q.sizes q.tests full ↔
      let old := full.take p.sizes.length
      Valid p.sizes p.tests old ∧ Holds ds (full.take count) ∧ extend p ds old = full := by
  obtain ⟨pre,le,all,⟨r,placed,rfl⟩,_⟩ := built hit
  have prior : Valid (combine p r).sizes (combine p r).tests full ↔
      Valid r.sizes r.tests full ∧ ∀ t ∈ p.tests, t.Agrees full := by
    simp only [Valid,combine,List.forall_mem_append]
    exact ⟨fun ⟨x,y,z⟩ => ⟨⟨x,z⟩,y⟩, fun ⟨⟨x,z⟩,y⟩ => ⟨x,y,z⟩⟩
  have ⟨fit,eq⟩ := Partial.lowered placed
  have law {old : List Nat} (ok : Within p.sizes old) :
      (∀ l ∈ links p ds, l.Agrees old) ↔ Holds ds (old.take count) := by
    simp only [links,List.forall_mem_map,Holds]
    apply forall_congr'
    intro d
    apply forall_congr'
    intro mem
    exact active ok (fit _ (List.mem_map_of_mem mem)) (all d mem)
  rw [prior,Partial.lower_exact placed,original pre]
  constructor
  · rintro ⟨⟨⟨bounds,tests⟩,digits⟩,earlier⟩
    have holds := (law bounds).mp tests
    rw [List.take_take,Nat.min_eq_left le] at holds
    rw [eq] at digits
    exact ⟨⟨bounds,earlier⟩,holds,digits⟩
  · rintro ⟨⟨bounds,earlier⟩,holds,digits⟩
    rw [eq]
    refine ⟨⟨⟨bounds,(law bounds).mpr ?_⟩,digits⟩,earlier⟩
    rwa [List.take_take,Nat.min_eq_left le]

theorem lower_complete (hit : lower p count ds = some q)
    (ok : Valid p.sizes p.tests (p.lift js)) (same : (p.lift js).take count = js)
    (met : Holds ds js) :
    Valid q.sizes q.tests (q.lift js) ∧ (q.lift js).take count = js := by
  have old : (q.lift js).take p.sizes.length = p.lift js := by
    rw [lower_lift hit,extend,List.take_left' ok.1.length_eq]
  have kept : (q.lift js).take count = js := by
    calc
      _ = ((q.lift js).take p.sizes.length).take count := by
        rw [List.take_take,Nat.min_eq_left (lower_count hit)]
      _ = js := by rw [old,same]
  refine ⟨(lower_exact hit).mpr ?_,kept⟩
  simp only [old,kept]
  exact ⟨ok,met,(lower_lift hit js).symm⟩

-- Check the projected ordinal of every row, including both layers
-- of auxiliaries. A failed branch cannot change a supplied choice.
private def record (q : Reduction) (js : List Nat) : Option (List Nat) := do
  let t ← build q.sizes q.tests
  let full := q.lift js
  let ws ← t.encode full
  let cells ← Record.prepare t.plan ws
  guard (Record.check t.plan ws && t.decode (Record.values cells) == full)
  return ws

-- The first two functions have the same result at this input.
-- The earlier partial link still constrains the last proof, while
-- the middle proof ignores both observations.
#guard Id.run do
  let some p := Partial.lower [3,3] [⟨1,[none,none,some 4],⟨0,[3,4,5]⟩⟩] | return false
  let d : Demand := ⟨1,0,0,9,[9,9,0]⟩
  let some q := lower p 2 [d] | return false
  let some a := record q [0,0] | return false
  let some b := record q [1,0] | return false
  return a != b && (record q [2,0]).isNone && (record q [2,1]).isSome &&
    (record q [0,2]).isNone && (record q [1,2]).isSome &&
    (lower p 2 [{d with row := 2}]).isNone && (lower p 2 [{d with site := 2}]).isNone &&
    (lower p 2 [{d with ordinal := 3}]).isNone && (lower p 2 [{d with labels := [9]}]).isNone

-- A forced proof uses direct links. Two observations must hold at
-- the same ordinal even if each one has several matching entries.
#guard Id.run do
  let p : Reduction := ⟨[3,1],[],id⟩
  let some q := lower p 2 [⟨1,0,0,4,[4,4,0]⟩,⟨1,0,0,1,[0,1,1]⟩] | return false
  return q.sizes == p.sizes && (record q [1,0]).isSome &&
    (record q [0,0]).isNone && (record q [2,0]).isNone

-- Repeated uses count separately, even when the labels are shared.
#guard Id.run do
  let d : Demand := ⟨1,0,0,1,List.replicate 64 1⟩
  let p : Reduction := ⟨[64,2],[],id⟩
  return (lower p 2 (List.replicate 32 d)).isNone &&
    (lower ⟨[64,1],[],id⟩ 2 (List.replicate 800 d)).isNone

#print axioms lower_count
#print axioms lower_preflight
#print axioms lower_lift
#print axioms lower_prefix
#print axioms lower_exact
#print axioms lower_complete
end No.ChoiceRelation.Observe
