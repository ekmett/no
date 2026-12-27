import LFSequenceIndex

/- The reverse index stores original addresses in increasing order.
   A typed lookup may include candidates requiring later checks, but
   cannot skip a visible operand accepted by the one-step rules. -/
namespace No.LFSequencePlan.Applications
set_option autoImplicit false
open LFRelative (Entry)
open Explicit (Raw)
open Std (HashMap)

variable {ds : Array Entry} {start count stop i j fuel rest : Nat}
  {m : Index} {dom ty : Raw} {d : Entry}

namespace Buckets
variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {key : Raw → Option α} {table : HashMap α (List Nat)}

private def Exact (ds : Array Entry) (lo : Nat) (key : Raw → Option α)
    (table : HashMap α (List Nat)) :=
  ∀ k, let ids := table.getD k []
    ids.Pairwise (· < ·) ∧
      ∀ v, v ∈ ids ↔ ∃ i d, lo ≤ i ∧ ds[i]? = some d ∧ key d.ty = some k ∧ v = i+3

private theorem empty (ds : Array Entry) (key : Raw → Option α) :
    Exact ds ds.size key {} := by
  intro k
  simp [HashMap.getD_eq_getD_getElem?]
  intro v i bound y read
  have := (Array.getElem?_eq_some_iff.mp read).choose
  omega

private def add (table : HashMap α (List Nat)) (id : Nat) : Option α → HashMap α (List Nat)
  | none => table
  | some k => table.alter k (fun ids => some (id::ids.getD []))

private theorem step (covered : Exact ds (i+1) key table) (read : ds[i]? = some d) :
    Exact ds i key (add table (i+3) (key d.ty)) := by
  intro k
  classical
  obtain ⟨sorted,old⟩ := covered k
  have each : (add table (i+3) (key d.ty)).getD k [] =
      if key d.ty = some k then (i+3)::table.getD k [] else table.getD k [] := by
    cases h : key d.ty with
    | none => simp [add]
    | some x =>
      by_cases same : x = k
      · subst x; simp [add,HashMap.getD_eq_getD_getElem?]
      simp [add,HashMap.getD_eq_getD_getElem?,HashMap.getElem?_alter,same]
  dsimp only
  rw [each]
  constructor
  · split
    · refine List.pairwise_cons.mpr ⟨?_,sorted⟩
      intro v hv
      obtain ⟨l,_,gt,_,_,rfl⟩ := (old v).mp hv
      omega
    exact sorted
  intro v
  have above := old v
  split <;> grind

private def fixed (start count : Nat) (t : Raw) : Option Raw :=
  if keyable t && !variableIn start count t then some t else none
private def varying (start count : Nat) (t : Raw) : Option Nat :=
  if keyable t && variableIn start count t then some (family t) else none
private def anyType (t : Raw) : Option Nat :=
  if keyable t then some (family t) else none

private structure Indexed (ds : Array Entry) (start count lo : Nat) (m : Index) : Prop where
  closed : Exact ds lo (fixed start count) m.fixed
  openKeys : Exact ds lo (varying start count) m.varying
  all : Exact ds lo anyType m.all

private theorem insert (h : Indexed ds start count (i+1) m)
    (read : ds[i]? = some d) (flag : Bool) :
    Indexed ds start count i
      ⟨flag,add m.fixed (i+3) (fixed start count d.ty),
       add m.varying (i+3) (varying start count d.ty),
       add m.all (i+3) (anyType d.ty)⟩ :=
  ⟨step h.closed read,step h.openKeys read,step h.all read⟩

private theorem forRows {f : Nat → Index → Work (ForInStep Index)}
    (one : ∀ j m fuel out left, j < ds.size → Indexed ds start count (ds.size-j) m →
      (f j m).run fuel = some (out,left) →
      ∃ next, out = .yield next ∧ Indexed ds start count (ds.size-1-j) next)
    {first n : Nat} {out : Index} (countdown : first+n = ds.size)
    (prior : Indexed ds start count n m)
    (hit : (forIn (List.range' first n) m f).run fuel = some (out,rest)) :
    Indexed ds start count 0 out := by
  induction n generalizing first m fuel with
  | zero => cases hit; exact prior
  | succ n ih =>
    rw [List.range'_succ,List.forIn_cons,StateT.run_bind] at hit
    obtain ⟨⟨r,left⟩,advanced,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨next,rfl,after⟩ := one first m fuel r left (by omega)
      (by rwa [show ds.size-first=n+1 by omega]) advanced
    rw [show ds.size-1-first=n by omega] at after
    exact ih (first:=first+1) (by omega) after more

private theorem built (hit : (index ds start count).run fuel = some (m,rest)) :
    Indexed ds start count 0 m := by
  unfold index at hit
  dsimp only at hit
  rw [Std.Range.forIn_eq_forIn_range',StateT.run_bind] at hit
  obtain ⟨⟨r,left⟩,loop,done⟩ := Option.bind_eq_some_iff.mp hit
  cases done
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at loop
  refine forRows (ds:=ds) ?_ (Nat.zero_add _) ⟨empty _ _,empty _ _,empty _ _⟩ loop
  intro j prev before next credit inside covered run
  have read := Array.getElem?_eq_getElem (xs:=ds) (i:=ds.size-1-j) (by omega)
  rw [show ds.size-j=ds.size-1-j+1 by omega] at covered
  have added := insert covered read
  rw [read] at run
  simp only [pure_bind,StateT.run_bind] at run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  clear hit loop
  split at run <;> split at run
  all_goals try split at run
  all_goals
    cases run
    refine ⟨_,rfl,?_⟩
    first
    | simpa [fixed,varying,anyType,add, *] using added true
    | simpa [fixed,varying,anyType,add, *] using added prev.natural

-- Matching a differing operand always requests a live row. If
-- neither side can contain such a row, the types must be identical.
private structure Matched (start count stop : Nat) (a b : Raw) (xs : Requests) : Prop where
  usable : keyable b
  same : family a = family b
  rigid : (stop ≤ start+count ∨ ∀ r ∈ xs, r.1 < count) →
    variableIn start count a = false → variableIn start count b = false → a = b

private theorem matched {xs : Requests} (hit : matchType start stop dom ty = some xs) :
    Matched start count stop dom ty xs := by
  unfold matchType at hit
  induction dom,ty using matchSpines.induct generalizing xs with
  | case1 | case7 => exact ⟨rfl,rfl,fun _ _ _ => rfl⟩
  | case2 i j ne => simp [matchSpines,ne] at hit
  | case3 f i g j ih =>
    rw [matchSpines] at hit
    obtain ⟨ys,prev,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨use,same,rigid⟩ := ih prev
    refine ⟨by simpa [keyable] using use,by simpa [family] using same,?_⟩
    intro bound left right
    simp [variableIn] at left right
    split at rest
    · subst j; cases rest
      rw [rigid bound left.1 right.1]
    obtain ⟨_,range,rest⟩ := Option.bind_eq_some_iff.mp rest
    simp [guard] at range
    split at rest
    · cases rest
      rcases bound with le|bound
      · omega
      have first := bound _ List.mem_cons_self
      dsimp only at first
      omega
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨_,rfl⟩ := rest
    rcases bound with le|bound
    · omega
    have first := bound _ List.mem_cons_self
    dsimp only at first
    omega
  | case4 => rw [matchSpines] at hit; contradiction
  | case5 f i g j ih =>
    rw [matchSpines] at hit
    obtain ⟨_,eq,prev⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rfl,_⟩ : i = j ∧ i < 2^256 := by simpa [guard] using eq
    obtain ⟨use,same,rigid⟩ := ih prev
    refine ⟨by simpa [keyable] using use,by simpa [family] using same,?_⟩
    intro bound left right
    simp [variableIn] at left right
    rw [rigid bound left right]
  | case6 q a b r x y l k =>
    simp [matchSpines,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨rfl,as,first,bs,second,rfl⟩ := hit
    obtain ⟨la,_,ea⟩ := l first
    obtain ⟨lb,_,eb⟩ := k second
    refine ⟨by simp [keyable,la,lb],rfl,?_⟩
    intro bound left right
    rw [List.forall_mem_append,or_and_left] at bound
    simp [variableIn] at left right
    rw [ea bound.1 left.1 right.1,eb bound.2 left.2 right.2]
  | case8 t x n m a u p c => rw [matchSpines.eq_7 _ _ _ _ _ n m a u p c] at hit; contradiction

private theorem from_prior (read : Schema.prior ds stop j = some ty) :
    ∃ i d, j = i+3 ∧ i < stop ∧ ds[i]? = some d ∧ d.ty = ty := by
  obtain _|_|_|i := j <;> try contradiction
  simp [Schema.prior,LFRelative.arrayPrefix,Option.map_eq_some_iff] at read
  grind

private theorem member {xs : Requests}
    (indexed : (index ds start count).run fuel = some (m,rest))
    (read : Schema.prior ds stop j = some ty)
    (match_ : matchType start stop dom ty = some xs)
    (bounded : stop ≤ start+count ∨ ∀ r ∈ xs, r.1 < count) :
    3 ≤ j ∧ j < stop+3 ∧ j ∈ (options m start count dom).flatten := by
  obtain ⟨a,d,rfl,lt,reg,rfl⟩ := from_prior read
  obtain ⟨usable,same,rigid⟩ := matched (count:=count) match_
  have data := built indexed
  refine ⟨by omega,by omega,?_⟩
  unfold options
  dsimp only
  split
  · simp only [List.flatten_singleton]
    exact ((data.all _).2 _).mpr ⟨a,d,by omega,reg,by simp [anyType,usable,same],rfl⟩
  rename_i quiet
  rw [List.flatten_cons,List.flatten_singleton,List.mem_append]
  by_cases active : variableIn start count d.ty
  · exact .inr (((data.openKeys _).2 _).mpr
      ⟨a,d,by omega,reg,by simp [varying,usable,same,active],rfl⟩)
  have eq := rigid bounded (Bool.not_eq_true _ |>.mp quiet) (Bool.not_eq_true _ |>.mp active)
  exact .inl (((data.closed _).2 _).mpr
    ⟨a,d,by omega,reg,by simp [fixed,usable,active,eq],rfl⟩)

private theorem take {ids : List Nat} (sorted : ids.Pairwise (· < ·)) :
    j ∈ ids.takeWhile (· < stop+3) ↔ j < stop+3 ∧ j ∈ ids := by
  induction ids with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨earlier,order⟩ := List.pairwise_cons.mp sorted
    by_cases before : x < stop+3
    · rw [List.takeWhile_cons_of_pos (by simpa using before),List.mem_cons,ih order,List.mem_cons]
      grind
    rw [List.takeWhile_cons_of_neg (by simpa using before)]
    simp only [List.not_mem_nil,List.mem_cons]
    grind

private theorem ascending {xs ys : List Nat}
    (l : xs.Pairwise (· < ·)) (r : ys.Pairwise (· < ·))
    (disjoint : ∀ v ∈ xs, v ∉ ys) :
    (xs.merge ys).Pairwise (· < ·) := by
  have nd : (xs ++ ys).Nodup := List.nodup_append.mpr
    ⟨l.imp Nat.ne_of_lt,r.imp Nat.ne_of_lt,fun a ha b hb eq => disjoint _ ha (eq ▸ hb)⟩
  have strict := (List.merge_perm_append (fun a b : Nat => decide (a ≤ b))).nodup_iff.mpr nd
  have weak := List.sorted_merge (le:=fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) xs ys
    (l.imp fun h => decide_eq_true (Nat.le_of_lt h))
    (r.imp fun h => decide_eq_true (Nat.le_of_lt h))
  exact (weak.and strict).imp (fun h => Nat.lt_of_le_of_ne (of_decide_eq_true h.1) h.2)

-- Both lists are sorted in source order. Their disjoint keys ensure
-- that merging them cannot introduce a repeated declaration.
theorem arguments_sorted (indexed : (index ds start count).run fuel = some (m,rest))
    (stop : Nat) (dom : Raw) : (arguments m start count stop dom).Pairwise (· < ·) := by
  have data := built indexed
  simp only [arguments,options]
  split
  · simp only [List.foldr_cons,List.foldr_nil,List.merge_right]
    exact (data.all _).1.sublist (List.takeWhile_sublist _)
  simp only [List.foldr_cons,List.foldr_nil,List.merge_right]
  have l := (data.closed dom).1
  have r := (data.openKeys (family dom)).1
  refine ascending (l.sublist (List.takeWhile_sublist _)) (r.sublist (List.takeWhile_sublist _)) ?_
  intro v hv hw
  obtain ⟨j,x,_,read,fixedAt,eq⟩ := ((data.closed dom).2 _).mp ((take l).mp hv).2
  obtain ⟨k,y,_,seen,variableAt,same⟩ :=
    ((data.openKeys (family dom)).2 _).mp ((take r).mp hw).2
  have : j = k := by omega
  subst k
  cases Option.some.inj (read.symm.trans seen)
  simp [fixed] at fixedAt
  simp [varying,fixedAt.1.2] at variableAt

theorem arguments_mem (indexed : (index ds start count).run fuel = some (m,rest)) :
    j ∈ arguments m start count stop dom ↔
      j < stop+3 ∧ j ∈ (options m start count dom).flatten := by
  have data := built indexed
  simp only [arguments,options]
  split
  · simp only [List.foldr_cons,List.foldr_nil,List.merge_right,List.flatten_singleton]
    exact take (data.all _).1
  simp only [List.foldr_cons,List.foldr_nil,List.merge_right,List.mem_merge]
  rw [take (data.closed _).1,take (data.openKeys _).1,List.flatten_cons,
    List.flatten_singleton,List.mem_append,and_or_left]
end Buckets

open Buckets
variable {g : Site} {c : Candidate} {q : Kernel.Grade} {a b : Raw}

theorem candidate_options
    (hg : g.candidate ds start count (.app (.atom i) (.atom j)) none = some c)
    (hbind : g.binding → g.stop ≤ start+count)
    (head : Schema.prior ds g.stop i = some (.pi q a b))
    (indexed : (index ds start count).run fuel = some (m,rest)) :
    3 ≤ j ∧ j < g.stop+3 ∧ j ∈ (options m start count a).flatten := by
  simp [Site.candidate,offer,assemble,inferred,result,guard,Option.bind_eq_some_iff,head] at hg
  obtain ⟨⟨_,xs,_,_,⟨_,_,read,_,match_,rfl,rfl,rfl,rfl⟩,_,ys,_,_,rfl⟩,admit⟩ := hg
  refine member indexed read match_ ?_
  by_cases binding : g.binding
  · exact .inl (hbind binding)
  simp only [admissible,binding,Bool.false_or,Bool.and_eq_true] at admit
  exact .inr fun r hr => (of_decide_eq_true
    (List.all_eq_true.mp admit.1.1 r (List.mem_append_left ys hr))).1

theorem candidate_arguments
    (hg : g.candidate ds start count (.app (.atom i) (.atom j)) none = some c)
    (hbind : g.binding → g.stop ≤ start+count)
    (head : Schema.prior ds g.stop i = some (.pi q a b))
    (indexed : (index ds start count).run fuel = some (m,rest)) :
    3 ≤ j ∧ j < g.stop+3 ∧ j ∈ arguments m start count g.stop a := by
  obtain ⟨lo,hi,member⟩ := candidate_options hg hbind head indexed
  exact ⟨lo,hi,(arguments_mem indexed).mpr ⟨hi,member⟩⟩


private theorem sorted_ext {xs ys : List Nat}
    (left : xs.Pairwise (· < ·)) (right : ys.Pairwise (· < ·))
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := (same y).mpr List.mem_cons_self; contradiction
  | cons x xs ih =>
    cases ys with
    | nil => have := (same x).mp List.mem_cons_self; contradiction
    | cons y ys =>
      obtain ⟨first,later⟩ := List.pairwise_cons.mp left
      obtain ⟨other,tail⟩ := List.pairwise_cons.mp right
      have eq : x = y := by
        have ymem := (same y).mpr List.mem_cons_self
        have xmem := (same x).mp List.mem_cons_self
        grind
      subst y
      exact congrArg (List.cons x) (ih later tail (by intro z; specialize same z; grind))

-- At an actual schedule entry each accepted application keeps its
-- original address and relative order under either expansion policy.
-- The theorem compares this one head's local proposals, before caps
-- and before deciding whether to retain a whole optional table.
theorem accepted_arguments {qs : Array LFRelative.Sequence.Query} {ordinal : Nat}
    (site : siteAt ds qs start count ordinal = some g)
    (head : Schema.prior ds g.stop i = some (.pi q a b))
    (indexed : (index ds start count).run fuel = some (m,rest))
    (expanded : Bool) :
    let accepted := fun j => (expanded || Schema.prior ds g.stop j == some a) &&
      (g.candidate ds start count (.app (.atom i) (.atom j)) none).isSome
    (arguments m start count g.stop a).filter accepted =
      (List.range' 3 g.stop).filter accepted := by
  intro accepted
  have bound : g.binding → g.stop ≤ start+count := by
    unfold siteAt at site
    split at site
    · obtain ⟨_,_,answer⟩ := Option.bind_eq_some_iff.mp site
      cases answer
      simp
      omega
    obtain ⟨_,_,answer⟩ := Option.bind_eq_some_iff.mp site
    cases answer
    simp
  refine sorted_ext ((arguments_sorted indexed g.stop a).filter accepted)
    ((List.pairwise_lt_range' _).filter accepted) ?_
  intro j
  rw [List.mem_filter,List.mem_filter]
  by_cases keep : accepted j
  · obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp keep).2
    obtain ⟨lo,hi,member⟩ := candidate_arguments hit bound head indexed
    have old : j ∈ List.range' 3 g.stop :=
      List.mem_range'.mpr ⟨j-3,by omega,by simp; omega⟩
    simp [member,old]
  simp [keep]

#print axioms Buckets.arguments_sorted
#print axioms Buckets.arguments_mem
#print axioms candidate_options
#print axioms candidate_arguments
#print axioms accepted_arguments
end No.LFSequencePlan.Applications
