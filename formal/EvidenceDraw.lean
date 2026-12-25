import FirstEvidence
import AnswerKey
import BitTape

/- Single-answer proof mode draws a sorted key and uses its saved
   arrival ordinal to swap out the first proof. The two ordinals can
   differ even when every key has exactly one successful proof. -/
namespace No.WeightedTable
open SignedText AnswerSupport Exposure
open AnswerShuffle (Key)
open BitTape (Tape below)

variable {α : Type} {d : Application} {row : α → Key} {xs ys : List (Path α)}
    {depth next : Nat} {s : Evidence α} {a : α} {k : Key} {t u : Tape}

def Evidence.fetch (s : Evidence α) (k : Key) : Option α := do
  let slot ← s.classes[k]?
  let (proof,_) ← SwapRemove.remove s.saved slot
  return proof

theorem Evidence.fetch_eq (s : Evidence α) (k : Key) : s.fetch k = s.get k := by
  rw [fetch,get]
  cases s.classes[k]? with
  | none => rfl
  | some slot =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [SwapRemove.remove]
    split
    · next hit => rw [Array.getElem?_eq_getElem hit];rfl
    · next miss => rw [Array.getElem?_eq_none (by omega : s.saved.size ≤ slot)];rfl

def Evidence.draw (s : Evidence α) (t : Tape) : Option (Key × α × Tape) := do
  let (rank,u) ← below s.classes.size t
  let k ← s.classes.keys[rank]?
  return (k,← s.fetch k,u)

-- The same first request used by permutation. Empty keys and a
-- short caller tape produce no evidence.
theorem Evidence.draw_iff :
    s.draw t = some (k,a,u) ↔
      (∃ rank, below s.classes.size t = some (rank,u) ∧ s.classes.keys[rank]? = some k) ∧
      s.get k = some a := by
  constructor
  · intro done
    obtain ⟨⟨rank,v⟩,draw,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨key,selected,loc⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨payload,stored,eq⟩ := Option.bind_eq_some_iff.mp loc
    cases eq
    exact ⟨⟨rank,draw,selected⟩,by rwa [←fetch_eq]⟩
  · rintro ⟨⟨rank,draw,sel⟩,found⟩
    simp [Evidence.draw,draw,sel,fetch_eq,found]

theorem first_draw {text all} (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) :
    (evidence d row xs).draw t = some (k,a,u) ↔
      (∃ rank, below (publicDeck d row xs).keys.length t = some (rank,u) ∧
        (publicDeck d row xs).key? rank = some k) ∧
      ∃ p, (bucket d row xs k).head? = some p ∧ p.answer = some a := by
  rw [Evidence.draw_iff,←Std.TreeMap.length_keys,ranks parsed ok,first]
  simp only [Projection.key_eq,Option.bind_eq_some_iff]

-- First physical proof slot, first successful private offset,
-- public key, hidden coordinates and original interval all agree.
theorem publication {text all} (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) (hit : (evidence d row xs).draw t = some (k,a,u)) :
    ∃ slot rank p, (evidence d row xs).classes[k]? = some slot ∧
      (evidence d row xs).saved[slot]? = some a ∧
      below (publicDeck d row xs).keys.length t = some (rank,u) ∧
      Routed d row xs (fun _ i => i) ⟨rank,0,0⟩ p ∧ p.answer = some a ∧
      d.Realizes (row a).toArray ∧ k ++ (d.hidden (row a).toArray).toList = row a ∧
      (publicDeck d row xs).witness k = some (row a) ∧
      ∀ i, owns i p → xs.filter (owns i) = [p] := by
  obtain ⟨⟨rank,draw,site⟩,p,head,ans⟩ := (first_draw parsed ok).mp hit
  obtain ⟨slot,loc,stored⟩ := Option.bind_eq_some_iff.mp (Evidence.draw_iff.mp hit).2
  have displayed : shown d row p = k := by
    obtain ⟨_,b,hitB,key⟩ := bucket_iff.mp (List.mem_of_head? head)
    cases Option.some.inj (ans.symm.trans hitB)
    simpa [shown,value,ans] using key
  have route : Routed d row xs (fun _ i => i) ⟨rank,0,0⟩ p := by
    rw [Routed,displayed]
    obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp head
    exact ⟨site,rfl,by simp [eq],by simp [eq]⟩
  obtain ⟨b,found,realized,coords,_,receipt⟩ := restored parsed ok route
  have eq := Option.some.inj (ans.symm.trans found)
  subst b
  rw [displayed] at coords
  exact ⟨slot,rank,p,loc,stored,draw,route,ans,realized,coords,
    by simp [retained,head,value,ans],receipt⟩

-- Moving a component can change the saved proof and its arrival
-- slot. Equal complete support preserves the first public key and
-- every bit of the remaining tape.
theorem rescheduled {text all} (parsed : Application.parse text all = some d)
    (left : complete d row depth xs) (right : complete d row next ys)
    (hit : (evidence d row xs).draw t = some (k,a,u)) :
    ∃ b, (evidence d row ys).draw t = some (k,b,u) ∧
      (bucket d row ys k).head?.bind Path.answer = some b := by
  obtain ⟨⟨rank,draw,sel⟩,_⟩ := (first_draw parsed left).mp hit
  have same : (publicDeck d row ys).keys = (publicDeck d row xs).keys :=
    same_keys (exact parsed right) (exact parsed left) _
  rw [Projection.key_eq] at sel
  rw [←same] at draw sel
  have found := (present parsed right k).mp (List.mem_of_getElem? sel)
  obtain ⟨p,head⟩ : ∃ p, (bucket d row ys k).head? = some p := by
    cases eq : bucket d row ys k with
    | nil => simp [eq] at found
    | cons p ps => exact ⟨p,rfl⟩
  obtain ⟨_,b,ans,_⟩ := bucket_iff.mp (List.mem_of_head? head)
  refine ⟨b,(first_draw parsed right).mpr ?_,by rw [head,Option.bind_some,ans]⟩
  exact ⟨⟨rank,draw,by rwa [Projection.key_eq]⟩,p,head,ans⟩

-- The map models numeric keys. With typed readbacks of one fixed
-- signature, raw packed equality is exactly shared class ownership.
-- Inline and pooled numerals can therefore reach the same proof slot.
theorem packed {sorts ca cb p q} (xa : AnswerKey.Typed sorts ca)
    (xb : AnswerKey.Typed sorts cb) (arrived : p ∈ wins xs)
    (left : ca.map AnswerKey.Cell.value = shown d row p)
    (right : cb.map AnswerKey.Cell.value = shown d row q) :
    let entries := (evidence d row xs).classes
    let cmp := AnswerKey.cmp (AnswerKey.encode ca) (AnswerKey.encode cb)
    (cmp = .eq ↔ entries[shown d row p]? = entries[shown d row q]?) ∧
      (cmp = .lt ↔ shown d row p < shown d row q) := by
  intro entries cmp
  have same := xa.2.trans xb.2.symm
  refine ⟨?_,by rw [←left,←right]; exact AnswerKey.numeric xa.1 xb.1 same⟩
  have present : shown d row p ∈ entries :=
    (occupied d row xs _).mpr ⟨p,List.mem_filter.mpr ⟨arrived,beq_iff_eq.mpr rfl⟩⟩
  have equal : cmp = .eq ↔ shown d row p = shown d row q := by
    rw [←left,←right]
    exact (AnswerKey.tie ..).trans ((AnswerKey.injective xa.1 xb.1).trans (and_iff_right same))
  rw [equal]
  refine ⟨fun h => by rw [h],?_⟩
  intro eq
  obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp present)
  obtain ⟨a,first,keyA⟩ := (valid d row xs).forward _ _ hit
  obtain ⟨b,other,keyB⟩ := (valid d row xs).forward _ _ (eq.symm.trans hit)
  cases Option.some.inj (first.symm.trans other)
  exact keyA.symm.trans keyB

-- Key 1 is inserted first. Rank 0 must recover slot 1. Reversing
-- the arrivals changes the first proof for key 1 even though the
-- first and last proof refer to the very same original coordinates.
#guard Id.run do
  let some d := Application.parse "p : nat -> type = z => lt z 2. %query p (X+Y)."
    | return false
  let row := fun a : Nat × Key => a.2
  let a : Nat × Key := (1,[1,1,0])
  let b : Nat × Key := (2,[0,0,0])
  let c : Nat × Key := (3,[1,1,0])
  let xs : List (Path (Nat × Key)) := [⟨0,1,some a⟩,⟨1,2,some b⟩,⟨2,4,some a⟩,
    ⟨4,7,some (4,[1,0,1])⟩,⟨7,8,some c⟩]
  let tape := fun first : Bool => (⟨#[first,true],0,0,0,[]⟩ : Tape)
  let read := fun events bit => ((evidence d row events).draw (tape bit)).map
    (fun (k,p,t) => (k,p,BitTape.stream t))
  return (release d row 3 xs).isSome && (evidence d row xs).saved == #[a,b] &&
    read xs false == some ([0],b,[true]) &&
    read xs true == some ([1],a,[true]) && read xs.reverse true == some ([1],c,[true]) &&
    count (classOf d row [1]) xs == 4 && mass (classOf d row [1]) xs == 7

#print axioms packed
#print axioms Evidence.fetch_eq
#print axioms Evidence.draw_iff
#print axioms first_draw
#print axioms publication
#print axioms rescheduled
end No.WeightedTable
