import WeightedTable

/- A private offset names a terminal occurrence. Distinct occurrences
   may prove the same assignment, and distinct assignments may have the
   same displayed key. Only the public deck removes keys. -/
namespace No.WeightedTable
open SignedText AnswerSupport Exposure
open AnswerShuffle (Key LocalOrder sample transcripts)
open DrawCursor (Cursor)

variable {α : Type} {d : Application} {row : α → Key} {depth : Nat}
    {xs ys : List (Path α)} {order : DrawCursor.Grouped.Order}
    {key : Key} {c : Cursor} {p : Path α}

abbrev table (d : Application) (row : α → Key) (xs : List (Path α)) :=
  tabulate d (rows row xs)

-- Incomplete coverage cannot supply even a first public rank.
def release (d : Application) (row : α → Key) (depth : Nat)
    (xs : List (Path α)) : Option RowTable :=
  if complete d row depth xs then some (table d row xs) else none

theorem released {t} :
    release d row depth xs = some t ↔ complete d row depth xs ∧ table d row xs = t := by
  unfold release
  split <;> simp_all

abbrev publicDeck (d : Application) (row : α → Key) (xs : List (Path α)) :=
  index d (rows row xs) (fun _ => true)

def Schedule (d : Application) (row : α → Key) (xs : List (Path α))
    (order : DrawCursor.Grouped.Order) :=
  LocalOrder ((table d row xs).privateRows (fun _ => true)) order

def Routed (d : Application) (row : α → Key) (xs : List (Path α))
    (order : DrawCursor.Grouped.Order) (c : Cursor) (p : Path α) :=
  let k := shown d row p
  let paths := bucket d row xs k
  (publicDeck d row xs).key? c.rank = some k ∧ c.branch = 0 ∧
    c.row < paths.length ∧ paths[order k c.row]? = some p

theorem scheduled (perm : Schedule d row xs order) (k) :
    let n := (bucket d row xs k).length
    ((List.range n).map (order k)).Perm (List.range n) := by
  simpa only [table,AnswerShuffle.group_size,group,List.length_map] using perm k

private theorem unique {β : Type} {items : List β} (nd : items.Nodup) {i j : Nat} {x : β}
    (a : items[i]? = some x) (b : items[j]? = some x) : i = j :=
  List.getElem?_inj (List.getElem?_eq_some_iff.mp a).choose nd (a.trans b.symm)

private theorem unique_rank {i j} (a : (publicDeck d row xs).key? i = some key)
    (b : (publicDeck d row xs).key? j = some key) : i = j := by
  rw [Projection.key_eq] at a b
  exact unique (index_order ..).1 a b

theorem occurrence {text all}
    (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) (perm : Schedule d row xs order) (mem : p ∈ wins xs) :
    ∃ atSlot, Routed d row xs order atSlot p ∧ ∀ j, Routed d row xs order j p → j = atSlot := by
  let k := shown d row p
  let ps := bucket d row xs k
  have member : k ∈ (publicDeck d row xs).keys := by
    rw [← index_all d (rows row xs)]
    exact ((index_exact (exact parsed ok) _).exact k).mpr
      ⟨value row p,(exact parsed ok _).mp (List.mem_map_of_mem mem),rfl,rfl⟩
  obtain ⟨rank,atRank⟩ := List.mem_iff_getElem?.mp member
  rw [← Projection.key_eq] at atRank
  have pos : p ∈ ps := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr rfl⟩
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp pos
  have orderOk := scheduled perm k
  obtain ⟨slot,inside,toIdx⟩ := List.mem_map.mp
    (orderOk.mem_iff.mpr (List.mem_range.mpr (List.getElem?_eq_some_iff.mp atI).choose))
  refine ⟨⟨rank,0,slot⟩,⟨atRank,rfl,List.mem_range.mp inside,?_⟩,?_⟩
  · change ps[order k slot]? = _
    rwa [toIdx]
  · rintro ⟨r,b,j⟩ ⟨live,branch,bound,hit⟩
    have pathUnique : xs.Nodup := by
      have labels := distinct (complete_iff.mp ok).1
      rw [List.Nodup,List.pairwise_map] at labels
      exact labels.imp (fun neq eq => neq (congrArg Path.lo eq))
    have same := unique ((pathUnique.filter _).filter _) hit atI
    have back : ((List.range ps.length).map (order k))[j]? = some i := by
      rw [List.getElem?_map,List.getElem?_range bound,Option.map_some]; exact congrArg some same
    have old : ((List.range ps.length).map (order k))[slot]? = some i := by
      rw [List.getElem?_map,List.getElem?_range (List.mem_range.mp inside),Option.map_some]
      exact congrArg some toIdx
    exact Cursor.mk.injEq .. |>.mpr ⟨unique_rank live atRank,branch,
      unique (orderOk.symm.nodup List.nodup_range) back old⟩

-- Distinct private occurrences cannot cause a second public removal.
theorem same_rank {other : Cursor} {q}
    (a : Routed d row xs order c p) (b : Routed d row xs order other q) :
    (c.rank = other.rank ↔ shown d row p = shown d row q) ∧
      (c = other → p = q) := by
  have eq : c.rank = other.rank ↔ shown d row p = shown d row q := by
    constructor
    · intro h
      exact Option.some.inj (a.1.symm.trans (by rw [h,b.1]))
    · intro h
      exact unique_rank (a.1.trans (congrArg some h)) b.1
  refine ⟨eq,?_⟩
  rintro rfl
  have same := eq.mp rfl
  have hit := a.2.2.2
  rw [same] at hit
  exact Option.some.inj (hit.symm.trans b.2.2.2)

theorem restored {text all} (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) (route : Routed d row xs order c p) :
    ∃ a, p.answer = some a ∧ d.Realizes (row a).toArray ∧
      shown d row p ++ (d.hidden (row a).toArray).toList = row a ∧
      DrawCursor.Grouped.recover (table d row xs) order c = some (shown d row p,row a) ∧
      ∀ i, owns i p → xs.filter (owns i) = [p] := by
  obtain ⟨read,branch,inside,cell⟩ := route
  obtain ⟨mem,a,status,_⟩ := bucket_iff.mp (List.mem_of_getElem? cell)
  have assignment := (exact parsed ok _).mp (row_iff.mpr ⟨p,mem,a,status,rfl⟩)
  have same : shown d row p ++ (d.hidden (row a).toArray).toList = row a := by
    rw [shown,display_eq,value]
    simp only [status,Option.map_some,Option.getD_some]
    rw [← Array.toList_append,d.rejoin,List.toList_toArray]
  refine ⟨a,status,(Application.realizes_iff parsed).mp assignment,same,
    DrawCursor.Grouped.recovered read ⟨branch,?_⟩ ?_,
    fun _ h => receipt (complete_iff.mp ok).1 mem h⟩
  · simpa only [table,tabulate_group,group,List.size_toArray,List.length_map] using inside
  · rw [tabulate_group,group,List.getElem?_toArray,List.getElem?_map,cell,Option.map_some]
    simp [value,status]

theorem delivered {allow fault state fuel}
    (done : (DrawCursor.next (DrawCursor.Grouped.plan (table d row xs) allow order fault)
      state fuel).status = .found c) :
    ∃ p, Routed d row xs order c p ∧ allow (value row p).toArray = true := by
  obtain ⟨k,read,⟨branch,inside⟩,v,cell,ok⟩ := DrawCursor.Grouped.found_witness done
  rw [tabulate_group,group,List.getElem?_toArray,List.getElem?_map] at cell
  obtain ⟨p,atP,rfl⟩ := Option.map_eq_some_iff.mp cell
  have key := beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_getElem? atP)).2
  refine ⟨p,?_,ok⟩
  simp only [Routed,key]
  exact ⟨read,branch,by simpa only [table,tabulate_group,group,List.size_toArray,
    List.length_map] using inside,atP⟩

theorem accepted_order (ok : complete d row depth xs) (same : ys.Perm xs) :
    complete d row depth ys = true := by
  obtain ⟨covered,base,seen,mem⟩ := complete_iff.mp ok
  exact complete_iff.mpr ⟨permuted covered same,base,seen,fun v =>
    (((same.filter _).map (value row)).mem_iff).trans (mem v)⟩

-- Reordering may change a key's first witness. Its proof multiset,
-- exact mass and the inverse from each path survive the change.
theorem relocated {text all next} (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) (same : ys.Perm xs)
    (perm : Schedule d row ys next) (route : Routed d row xs order c p) :
    ∃ j, j.rank = c.rank ∧ Routed d row ys next j p ∧
      ∀ i, Routed d row ys next i p → i = j := by
  have here := (List.mem_filter.mp (List.mem_of_getElem? route.2.2.2)).1
  have accepted := accepted_order ok same
  have there := (same.filter (fun p => p.answer.isSome)).mem_iff.mpr here
  obtain ⟨j,whereAt,one⟩ := occurrence parsed accepted perm there
  refine ⟨j,unique_rank whereAt.1 ?_,whereAt,one⟩
  rw [Projection.key_eq,same_keys (exact parsed accepted) (exact parsed ok)]
  exact ((publicDeck d row xs).key_eq _).symm ▸ route.1

-- A different weighting can assign new endpoints to every occurrence
-- of a proof. Preserve the multiset of supplied proofs independently
-- of their widths and of which proof reaches a key first.
def proofs (xs : List (Path α)) := xs.filterMap Path.answer

theorem proof_count (pick : α → Bool) (xs : List (Path α)) :
    count (fun answer => answer.any pick) xs = (proofs xs).countP pick := by
  induction xs with
  | nil => rfl
  | cons p ps ih => cases h : p.answer <;> simp [count,proofs,h,List.countP_cons] at ih ⊢ <;> exact ih

theorem retained (d : Application) (row : α → Key) (xs : List (Path α)) (k) :
    (publicDeck d row xs).witness k = ((bucket d row xs k).head?).map (value row) := by
  rw [publicDeck,index_witness,group]
  cases bucket d row xs k <;> rfl

theorem reweighted {text all another next a}
    (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) (also : complete d row another ys)
    (same : (proofs ys).Perm (proofs xs)) (perm : Schedule d row ys next)
    (route : Routed d row xs order c p) (hit : p.answer = some a) :
    (∀ pick, count (fun answer => answer.any pick) ys =
      count (fun answer => answer.any pick) xs) ∧
    ∃ q j, q.answer = some a ∧ j.rank = c.rank ∧ Routed d row ys next j q ∧
      ∀ cursor, Routed d row ys next cursor q → cursor = j := by
  refine ⟨fun pick => by rw [proof_count,proof_count]; exact same.countP_eq _,?_⟩
  have seen := (bucket_iff.mp (List.mem_of_getElem? route.2.2.2)).1
  have arrived : a ∈ proofs ys := same.mem_iff.mpr (List.mem_filterMap.mpr ⟨p,seen,hit⟩)
  obtain ⟨q,mem,recorded⟩ := List.mem_filterMap.mp arrived
  have included : q ∈ wins ys := List.mem_filter.mpr ⟨mem,by simp [recorded]⟩
  obtain ⟨j,there,one⟩ := occurrence parsed also perm included
  refine ⟨q,j,recorded,unique_rank there.1 ?_,there,one⟩
  rw [Projection.key_eq,same_keys (exact parsed also) (exact parsed ok)]
  have eq : shown d row q = shown d row p := by simp [shown,value,recorded,hit]
  rw [eq,←Projection.key_eq]
  exact route.1

theorem subdivided {left right cut} (ok : complete d row depth (left ++ p::right))
    (l : p.lo < cut) (r : cut < p.hi) :
    complete d row depth (left ++ split p cut ++ right) = true := by
  obtain ⟨covered,base,seen,mem⟩ := complete_iff.mp ok
  refine complete_iff.mpr ⟨refined covered l r,base,seen,fun v => Iff.trans ?_ (mem v)⟩
  simp only [row_iff]
  simp [split,List.mem_append,or_and_right,exists_or]

-- The ordinary sorted census and the weighted arrivals supply
-- precisely the same slots, even under an extra private test.
theorem sampled {text all ts} (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) (perm : Schedule d row xs order)
    (valid : ts ∈ transcripts (publicDeck d row xs).size) (allow fault fuel) :
    let t := table d row xs
    let plan := DrawCursor.Grouped.plan t allow order fault
    let p := t.project allow
    let out := DrawCursor.next plan (DrawCursor.start p.size ts) fuel
    ∃ base keys, census d = some base ∧ sample (index d base allow) ts = some keys ∧
      sample p ts = some keys ∧ keys.Nodup ∧ DrawCursor.Live plan out.state ∧
      DrawCursor.Observed plan p (DrawCursor.Grouped.witness t allow order) keys out := by
  intro t plan p out
  obtain ⟨_,base,issued,_⟩ := complete_iff.mp ok
  have aligned := same_draw (source parsed issued) (exact parsed ok) allow ts
  have check := DrawCursor.Grouped.checked t allow order fault perm
  have positive := DrawCursor.Grouped.positive d (rows row xs) allow order fault
  have nd := (index_order d (rows row xs) allow).1
  obtain ⟨keys,path,allKeys,live,observed⟩ := DrawCursor.draw check positive nd valid fuel
  exact ⟨base,keys,issued,aligned.trans path,path,allKeys.symm.nodup (nd.filter _),live,observed⟩

-- The conditional draw count is over remaining public keys. Width
-- and multiplicity of the private occurrences are absent from it.
theorem next_key {text all base seen remaining}
    (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) (issued : census d = some base)
    (order : (seen ++ remaining).Perm (index d base (fun _ => true)).keys)
    (pending : key ∈ remaining) :
    let p := publicDeck d row xs
    0 < AnswerShuffle.ways p seen ∧
    AnswerShuffle.ways p seen = remaining.length * AnswerShuffle.ways p (seen ++ [key]) := by
  intro p
  apply AnswerShuffle.next (index_order ..).1 _ pending
  rwa [index_all,same_keys (exact parsed ok) (source parsed issued)]

-- A complete scan charges the number of successful terminal paths.
-- This includes repeated proofs, irrespective of their path widths.
theorem visits (d : Application) (row : α → Key) (xs : List (Path α)) (allow order fault) :
    (DrawCursor.Grouped.plan (table d row xs) allow order fault).total
        (index d (rows row xs) allow).size = count Option.isSome xs := by
  rw [table,DrawCursor.Grouped.total]
  simp [rows,wins,count,List.countP_eq_length_filter]

-- A checker retry reuses the reserved path. It contributes no
-- second completion to the traversal record.
theorem retry {text all allow fault state keys valid}
    (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) (perm : Schedule d row xs order)
    (failed : DrawCursor.Failed (DrawCursor.Grouped.plan (table d row xs) allow order fault) state c)
    (saved : DrawCursor.Future (DrawCursor.Grouped.plan (table d row xs) allow order fault)
      ((table d row xs).project allow) valid state keys) (extra) :
    let clear := DrawCursor.Grouped.plan (table d row xs) allow order (fun _ _ => false)
    DrawCursor.next clear state (extra+1) =
      ⟨.found c,{state with pending := none,events := (c,.hit)::state.events}⟩ ∧
      ∃ p a, Routed d row xs order c p ∧ p.answer = some a ∧
        d.Realizes (row a).toArray ∧ allow (row a).toArray = true ∧
        shown d row p ++ (d.hidden (row a).toArray).toList = row a ∧
        (∀ i, owns i p → xs.filter (owns i) = [p]) := by
  intro clear
  obtain ⟨_,hit⟩ := DrawCursor.Grouped.retry_cleared (allow:=allow) perm failed saved extra
  have seen : (DrawCursor.next clear state (extra+1)).status = .found c := by
    rw [hit]
  obtain ⟨p,route,pass⟩ := delivered seen
  obtain ⟨a,status,real,parts,_,owned⟩ := restored parsed ok route
  exact ⟨hit,p,a,route,status,real,by simpa [value,status] using pass,parts,owned⟩

-- The same proof can arrive through two distinct leaves. A different
-- proof can name the same assignment. A different assignment can have
-- the same displayed sum. A held error must retry its own occurrence.
#guard Id.run do
  let some d := Application.parse "p : nat -> type = z => lt z 2. %query p (X+Y)."
    | return false
  let row := fun a : Nat × Key => a.2
  let a : Nat × Key := (0,[1,0,1])
  let b : Nat × Key := (1,[1,1,0])
  let other : Nat × Key := (2,[1,0,1])
  let low : Path (Nat × Key) := ⟨0,3,some a⟩
  let peer : Path (Nat × Key) := ⟨3,4,some b⟩
  let same : Path (Nat × Key) := ⟨6,7,some other⟩
  let rest : List (Path (Nat × Key)) := [⟨7,8,none⟩,⟨4,6,some (3,[0,0,0])⟩]
  let base := peer :: (low :: same :: rest)
  let splitPath := peer :: (split low 1 ++ same :: rest)
  let atOne := classOf d row [1]
  let share := fun p : Option (Nat × Key) => p.any (fun h => row h == row a)
  let exact := fun p => p == some a
  let some original := release d row 3 base | return false
  let some changed := release d row 3 splitPath | return false
  let some reversed := release d row 3 splitPath.reverse | return false
  let spent := [{low with hi := 1}]
  let availableProof := (available 3 spent).filter (receives exact (splitPath.filter (·.lo != 0)))
  unless availableProof == [1,2] && changed.keys == reversed.keys &&
    (changed.project (fun _ => true)).witness [1] == some b.2 &&
    (reversed.project (fun _ => true)).witness [1] == some a.2 do return false
  unless original.keys == #[[0],[1]] && changed.keys == original.keys &&
    count exact splitPath == 2 && count share splitPath == 3 &&
    count atOne base == 3 && count atOne splitPath == 4 &&
    mass exact splitPath == 3 && mass share splitPath == 4 &&
    mass atOne splitPath == mass atOne base do return false
  -- The duplicate and hole have balancing widths. Changing the proof
  -- instead keeps full interval coverage but omits a source witness.
  unless (release d row 3 (peer::low::peer::rest)).isNone &&
    (release d row 3 (low::same::rest)).isNone &&
    (release d row 3 ({peer with answer := some a}::low::same::rest)).isNone do return false
  let allow := fun r : Array Int => r[1]? == some 0
  let order := fun _ : Key => id
  let plan := DrawCursor.Grouped.plan changed allow order
  let start := DrawCursor.start changed.keys.size [1,0]
  let fail := DrawCursor.next (plan (fun _ _ => true)) start 2
  let .error c := fail.status | return false
  let clear := DrawCursor.next (plan (fun _ _ => false)) fail.state 1
  let .found hit := clear.status | return false
  let some p := (bucket d row splitPath [1])[c.row]? | return false
  return c == hit && c.row == 1 && p.lo == 0 && p.hi == 1 && p.answer == some a &&
    clear.state.slots == [0] && clear.state.events.length == 3

#print axioms released
#print axioms occurrence
#print axioms same_rank
#print axioms restored
#print axioms delivered
#print axioms relocated
#print axioms proof_count
#print axioms accepted_order
#print axioms retained
#print axioms reweighted
#print axioms subdivided
#print axioms sampled
#print axioms next_key
#print axioms visits
#print axioms retry
end No.WeightedTable
