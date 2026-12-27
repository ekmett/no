import LFSequencePayload
import LFSequenceSchemaSound

/- Formation of every visible declaration, under the same lexical
   prefix that checks the chosen bindings and terminal proofs. -/
namespace No.LFSequencePlan.Payload
set_option autoImplicit false
open LFRelative (Entry InScope arrayPrefix)
open LFRelative.Sequence (Schedule History scope)

variable {s : Schedule}

theorem Layout.assumed (p : Layout s) (j : Nat) (d : Entry) (_prior : j < p.start)
    (slot : s.decls[j]? = some d) :
    InScope j d.ty ∧ ∃ k, (arrayPrefix s.decls.toArray j).formed d.ty = some k := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp p.formed
  simpa using LFRelative.all_formed ok slot

private theorem stableAt {ds : Array Entry} {entries : List Entry} {start fuel left : Nat}
    (ok : tailCheck ds entries start fuel = some left) {i : Nat} {d : Entry}
    (slot : entries[i]? = some d) (past : History) (sz : past.size = start+i) :
    InScope (start+i) d.ty ∧ ∃ k, (scope ds past).formed d.ty = some k := by
  induction entries generalizing start fuel i with
  | nil => contradiction
  | cons a as ih =>
    rw [tailCheck] at ok
    obtain ⟨⟨k,n⟩,formed,more⟩ := Option.bind_eq_some_iff.mp ok
    cases i with
    | zero =>
      cases slot
      exact ⟨Schema.classify_scope formed, k, Schema.classify_ok formed past sz⟩
    | succ i =>
      have eq : start+1+i = start+(i+1) := by omega
      rw [← eq] at sz ⊢
      exact ih more slot sz

theorem Layout.trailing (p : Layout s) (j : Nat) (d : Entry)
    (after : p.start + s.targets.length ≤ j) (slot : s.decls[j]? = some d)
    (past : History) (sz : past.size = j) :
    InScope j d.ty ∧ ∃ k, (scope s.decls.toArray past).formed d.ty = some k := by
  obtain ⟨_,_,ok⟩ := p.stable
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le after
  exact stableAt ok (by rw [List.getElem?_drop]; exact slot) past sz

#print axioms Layout.assumed
#print axioms Layout.trailing

open Explicit (Raw)
open LFRelative.Sequence (Query)
open ChoiceRelation.Payload (Test)

private def op : Test → Raw
  | .lt .. => .lt
  | .ne .. => .ne
  | .eq .. => .universe

private theorem head_of {ds : Array Entry} {start count stop : Nat} {goal : Raw} {t : Test}
    (ok : comparison ds start count stop goal = some t) :
    (op t = .lt ∨ op t = .ne) ∧ ∃ x y, goal = .app (.app (op t) x) y := by
  unfold comparison at ok
  split at ok <;> try contradiction
  · obtain ⟨_,_,m⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,v⟩ := Option.bind_eq_some_iff.mp m
    cases v; exact ⟨.inl rfl,_,_,rfl⟩
  · obtain ⟨_,_,m⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,v⟩ := Option.bind_eq_some_iff.mp m
    cases v; exact ⟨.inr rfl,_,_,rfl⟩

private theorem authorized {ds : Array Entry} {start count : Nat} {q : Query}
    {term : Raw} {ts : List Test}
    (hit : condition ds start count ds.size q.goal term = some ts) :
    term ∈ candidates (names ds .lt) (names ds .ne) q := by
  unfold condition at hit
  obtain ⟨wanted,goal,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  · unfold candidates
    split <;> exact List.mem_cons_self
  rename_i i _
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨d,idx,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨stated,ty,agree⟩ := Option.bind_eq_some_iff.mp more
  have same : op stated = op wanted := by
    cases stated <;> cases wanted <;> first | exact rfl | contradiction
  obtain ⟨kind,x,y,source⟩ := head_of goal
  obtain ⟨_,a,b,prior⟩ := head_of ty
  rw [same] at prior
  have which : candidates (names ds .lt) (names ds .ne) q = names ds (op wanted) := by
    rcases kind with h|h <;> simp [candidates,unequal,source,h]
  rw [which,names]
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i,List.mem_range.mpr ?_,?_⟩)
  · exact (Array.getElem?_eq_some_iff.mp idx).choose
  simp [idx,prior]

-- Exact syntax membership, independent of whether the resulting
-- tests hold on any assignment. No assumption of arithmetic truth
-- is made for a named proof, even if its declared comparison is false.
theorem Layout.query_iff (p : Layout s) {i : Nat} {q : Query} (slot : s.queries[i]? = some q)
    {term : Raw} {ts : List Test} :
    condition s.decls.toArray p.start s.targets.length s.decls.length q.goal term = some ts ↔
      ∃ j : Nat, (p.queries[i]?).bind (·[j]?) = some term ∧
        (p.queryTests[i]?).bind (·[j]?) = some ts := by
  constructor
  · intro test
    rw [← List.size_toArray (as:=s.decls)] at test
    obtain ⟨_,generated,terms,tests⟩ := p.offered
    obtain ⟨row,success,stored⟩ := EventText.mapped_slot generated slot
    rw [terms,tests,List.getElem?_map,stored,List.getElem?_map,stored]
    have member : (term,ts) ∈ row := by
      unfold entry at success
      obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp success
      obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp hit
      cases ret
      exact List.mem_filterMap.mpr ⟨term,authorized (q:=q) test,by rw [test];rfl⟩
    obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp member
    exact ⟨j,by simp [h]⟩
  · rintro ⟨j,selected,tests⟩
    obtain ⟨_,_,_,_,terms,here,ok⟩ := p.queries_ok _ _ slot
    rw [terms] at selected
    rw [here] at tests
    obtain ⟨_,same,valid⟩ := ok j ts tests
    cases Option.some.inj (same.symm.trans selected)
    exact valid

#print axioms Layout.query_iff
end No.LFSequencePlan.Payload

namespace No.LFSequencePlan.Payload
open LFRelative.Sequence (parse)
open ChoiceRelation.Payload (Test)

-- Two identical assumptions have separate ordinals. The alias slot
-- and the fixed check at the earlier stop remain independent of them.
#guard Id.run do
  let src := "a : lt 2 1\nb : lt 2 1\n%synth x : nat\n%check a : lt x 1\n" ++
    "%synth y : nat\nother : ne x y\n%query lt y 1"
  let some s := parse src | return false
  let some p := layout s | return false
  let equal := Test.eq (.lit 2) (.cell 1)
  return p.bindings == [[],[5]] && p.queries == [[.decide,.atom 3,.atom 4]] &&
    p.spec.menus == [[[]],[[],[.eq (.cell 1) (.cell 0)]],
      [[.lt (.cell 1) (.lit 1)],[equal],[equal]],[[.eq (.lit 2) (.cell 0)]]]

-- No implicit choice of an opaque natural, hidden producer, missing
-- public comparison, or unformed declaration at either boundary.
#guard Id.run do
  let ask := "%synth n : nat\n%query lt n 2"
  return ["a : nat\n" ++ ask, "f : nat -> nat\n" ++ ask, "a : nat = 1\n" ++ ask,
    "t : type\nv : t\nwrong : v\n" ++ ask, ask ++ "\nwrong : n",
    "f : nat -> lt 0 1\n" ++ ask, "%synth k : nat\n" ++ ask,
    "p : nat -> type\n" ++ ask ++ "\n%query p X"].all (fun src =>
      ((parse src).map (fun s => (layout s).isNone)).getD false)
end No.LFSequencePlan.Payload
