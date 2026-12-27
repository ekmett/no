import LFSequencePayloadCondition
import LFSequenceSchema
import RawDistinct

/- Each binding has a literal arm followed by the exact earlier
   aliases in declaration order. A query chooses a proof; an assertion
   tests only its written proof, at its original lexical stop. -/

namespace No.LFSequencePlan.Payload
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry)
open LFRelative.Sequence (Schedule Query Check)
open ChoiceRelation.Payload (Test Spec)

def aliases (count start : Nat) :=
  (List.range count).map fun i => List.range' (start+3) i

def arms (i : Nat) : List (List Test) :=
  [] :: (List.range i).map (fun j => [Test.eq (.cell i) (.cell j)])

def tailCheck (ds : Array Entry) : List Entry → Nat → Nat → Option Nat
  | [],_,fuel => some fuel
  | d::rest,stop,fuel => do
    let (_,left) ← Schema.classify ds stop d.ty fuel
    tailCheck ds rest (stop+1) left

def names (ds : Array Entry) (op : Raw) :=
  Raw.decide :: (List.range ds.size).filterMap fun i =>
    match ds[i]?.map Entry.ty with
    | some (.app (.app h _) _) => if h == op then some (.atom (i+3)) else none
    | _ => none

def unequal (q : Query) := q.goal matches .app (.app .ne _) _

def candidates (lt ne : List Raw) (q : Query) :=
  if unequal q then ne else lt

def entry (ds : Array Entry) (start count : Nat) (lt ne : List Raw) (q : Query) :
    Option (List (Raw × List Test)) := do
  guard (q.arity = 0 ∧ Schema.formed ds ds.size q.goal)
  let row := (candidates lt ne q).filterMap fun term =>
    (condition ds start count ds.size q.goal term).map (term,·)
  guard (row ≠ [] ∧ RawDistinct.fresh (row.map Prod.fst) {})
  return row

structure Layout (s : Schedule) where
  start : Nat
  bindings : List (List Nat)
  queries : List (List Raw)
  queryTests : List (List (List Test))
  assertions : List (List Test)
  noDefinitions : s.definitions.isEmpty
  offered : ∃ rows, s.queries.mapM (entry s.decls.toArray start s.targets.length
    (names s.decls.toArray .lt) (names s.decls.toArray .ne)) = some rows ∧
    queries = rows.map (List.map Prod.fst) ∧ queryTests = rows.map (List.map Prod.snd)
  order : s.targets = List.range' start s.targets.length
  bound : start + s.targets.length ≤ s.decls.length
  bindings_eq : bindings = (List.range s.targets.length).map (fun i => List.range' (start+3) i)
  queries_size : queries.length = s.queries.length
  tests_size : queryTests.length = s.queries.length
  assertions_size : assertions.length = s.checks.length
  queries_nodup : ∀ row ∈ queries, row.Nodup
  bindingNat : ∀ i < s.targets.length, ∃ d, s.decls[start+i]? = some d ∧ d.ty = .nat
  formed : (LFRelative.formation s.decls.toArray s.decls 0 LFRelative.allowance).isSome
  stable : ∃ left right, tailCheck s.decls.toArray (s.decls.drop (start + s.targets.length))
    (start + s.targets.length) left = some right
  queries_ok : ∀ (i : Nat) (q : Query), s.queries[i]? = some q → q.arity = 0 ∧
    Schema.formed s.decls.toArray s.decls.length q.goal ∧
    ∃ (row : List Raw) (tests : List (List Test)), queries[i]? = some row ∧ queryTests[i]? = some tests ∧
      ∀ (j : Nat) ts, tests[j]? = some ts → ∃ t, row[j]? = some t ∧
        condition s.decls.toArray start s.targets.length s.decls.length q.goal t = some ts
  assertions_ok : ∀ (i : Nat) (c : Check), s.checks[i]? = some c →
    start < c.stop ∧ c.stop ≤ s.decls.length ∧
    Schema.formed s.decls.toArray c.stop c.goal ∧
    ∃ ts, assertions[i]? = some ts ∧
      condition s.decls.toArray start s.targets.length c.stop c.goal c.term = some ts

variable {s : Schedule}

theorem Layout.bindings_size (p : Layout s) : p.bindings.length = s.targets.length := by
  simp [p.bindings_eq]

def Layout.spec (p : Layout s) : Spec :=
  ⟨s.targets.length,(List.range s.targets.length).map arms ++ p.queryTests ++
    p.assertions.map (fun t => [t])⟩

-- A non-target cannot be another source of natural expressions or
-- comparison proofs hidden behind applications. The only comparison
-- declarations admitted here supply their exact named evidence.
private def unrelated : Raw → Bool
  | .pi _ _ body => unrelated body
  | .app f _ => unrelated f
  | .universe | .atom (_+3) => true
  | _ => false

private def admissible (ds : Array Entry) (start count : Nat) (slot : Entry × Nat) : Bool :=
  let (d,i) := slot
  if start ≤ i ∧ i < start+count then d.ty == .nat
  else unrelated d.ty || (comparison ds start count i d.ty).isSome

private def assertion (ds : Array Entry) (start count : Nat) (c : Check) : Option (List Test) := do
  guard (start < c.stop ∧ c.stop ≤ ds.size ∧ Schema.formed ds c.stop c.goal)
  condition ds start count c.stop c.goal c.term

-- Count occurrences in the written obligations, never the claimed
-- answer or the type of a possible witness.
private def cells (start : Nat) (xs : Std.HashSet Nat) : Raw → Std.HashSet Nat
  | .app (.app _ x) y =>
    [x,y].foldl (fun found t => match t with
      | .atom k => if k < start+3 then found else found.insert (k-(start+3))
      | _ => found) xs
  | _ => xs

private def mentioned (s : Schedule) (start : Nat) :=
  let used := s.queries.foldl (fun xs q => cells start xs q.goal) {}
  let used := s.checks.foldl (fun xs c => cells start xs c.goal) used
  (List.range s.targets.length).all used.contains

private theorem countMap {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (done : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases done; rfl
  | cons a xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at done
    obtain ⟨_,_,_,ok,rfl⟩ := done
    simp [ih ok]

private theorem admitted {start count : Nat}
    (ok : s.decls.zipIdx.all (admissible s.decls.toArray start count))
    (len : start + count ≤ s.decls.length) :
    ∀ i < count, ∃ d, s.decls[start+i]? = some d ∧ d.ty = .nat := by
  intro i hi
  have pos := List.getElem?_eq_getElem (l:=s.decls) (i:=start+i) (by omega)
  have slot : s.decls.zipIdx[start+i]? = some (s.decls[start+i],start+i) := by
    simp [List.getElem?_zipIdx,pos]
  have h := List.all_eq_true.mp ok _ (List.mem_of_getElem? slot)
  exact ⟨_,pos,by simpa [admissible,hi] using h⟩

private theorem entry_ok {ds : Array Entry} {start count : Nat} {lt ne : List Raw}
    {q : Query} {row : List (Raw × List Test)} (hit : entry ds start count lt ne q = some row) :
    q.arity = 0 ∧ Schema.formed ds ds.size q.goal ∧ (row.map Prod.fst).Nodup ∧
    ∀ p ∈ row, condition ds start count ds.size q.goal p.1 = some p.2 := by
  simp [entry,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨g,⟨_,_,_,d⟩,rfl⟩ := hit
  refine ⟨g.1,g.2,(RawDistinct.nodup d).1,?_⟩
  intro p mem
  obtain ⟨t,_,ok⟩ := List.mem_filterMap.mp mem
  obtain ⟨ts,tested,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact tested

-- Reserve the cost of checking each written operand and comparing
-- every offered name. Alias rows need 1 + ... + count arms; no term
-- or menu is generated for a product of separate choices.
def layout (s : Schedule) : Option (Layout s) := do
  let start::_ := s.targets | failure
  let count := s.targets.length
  let ds := s.decls.toArray
  let n := s.queries.length
  let k := s.checks.length
  let width := count * (count+1) / 2
  guard (s.multiple ∧ width+n+k ≤ 4095)
  let ⟨_,empty⟩ ← (guard (s.definitions.isEmpty = true) : Option Unit).attach
  if order : s.targets = List.range' start s.targets.length ∧
      start+s.targets.length ≤ s.decls.length then
    let ⟨left,formed⟩ ← (LFRelative.formation ds s.decls 0 LFRelative.allowance).attach
    let ⟨budget,stable⟩ ←
      (tailCheck ds (s.decls.drop (start+count)) (start+count) left).attach
    guard (8*ds.size + 8*width + 16*(n+k) ≤ budget)
    if pass : s.decls.zipIdx.all (admissible ds start count) then
      guard (mentioned s start)
      let lt := names ds .lt
      let ne := names ds .ne
      let unequalCount := s.queries.countP unequal
      let attempts := (n-unequalCount)*lt.length + unequalCount*ne.length
      guard (width + attempts + k ≤ 4095 ∧ 8*ds.size + 8*width + 16*(attempts+k) ≤ budget)
      let ⟨rows,sites⟩ ← (s.queries.mapM (entry ds start count lt ne)).attach
      let ⟨fixed,checks⟩ ← (s.checks.mapM (assertion ds start count)).attach
      let tests := rows.map fun row => row.map Prod.snd
      guard (width-count+(tests.flatten.map List.length).sum+(fixed.map List.length).sum ≤ 4095)
      return ⟨start,aliases count start,rows.map (List.map Prod.fst),tests,fixed,
        by simpa [guard] using empty,⟨_,sites,rfl,rfl⟩,order.1,order.2,rfl,by simp [countMap sites],by simp [tests,countMap sites],
        countMap checks,by
          intro row mem
          obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
          obtain ⟨r,slot,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ h)
          have hi := (List.getElem?_eq_some_iff.mp slot).choose
          rw [countMap sites] at hi
          obtain ⟨_,ok,same⟩ := EventText.mapped_slot sites (List.getElem?_eq_getElem hi)
          cases Option.some.inj (same.symm.trans slot)
          exact (entry_ok ok).2.2.1,
        admitted pass order.2,Option.isSome_iff_exists.mpr ⟨_,formed⟩,⟨_,_,stable⟩,by
          intro i q h
          obtain ⟨row,ok,atRow⟩ := EventText.mapped_slot sites h
          obtain ⟨zero,shape,_,selected⟩ := entry_ok ok
          refine ⟨zero,by simpa [ds] using shape,_,_,by rw [List.getElem?_map,atRow];rfl,
            by unfold tests; rw [List.getElem?_map,atRow];rfl,?_⟩
          intro j ts atTest
          rw [List.getElem?_map] at atTest
          obtain ⟨p,pos,rfl⟩ := Option.map_eq_some_iff.mp atTest
          refine ⟨p.1,by rw [List.getElem?_map,pos];rfl,?_⟩
          simpa [ds] using selected p (List.mem_of_getElem? pos),by
          intro i c h
          obtain ⟨ts,ok,slot⟩ := EventText.mapped_slot checks h
          simp [assertion,ds,guard,Option.bind_eq_some_iff] at ok
          exact ⟨ok.1.1,ok.1.2.1,ok.1.2.2,ts,slot,ok.2⟩⟩
    failure
  failure

#print axioms layout
end No.LFSequencePlan.Payload
