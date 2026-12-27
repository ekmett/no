import ChoiceViewChecks
import ChoiceResolvedArcs

namespace No.ChoiceRelation.Resolved.Local
set_option autoImplicit false
open ChoiceTape (Within)
open Partial (Link)

variable {ns js ks tail : List Nat} {views : Array (Option Endpoint)}
    {cs : List GuardCheck} {ls : List Link} {ps : List PairCheck} {rs : List Ordered.Rule}

private theorem mapped {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    {P : α → Prop} {Q : β → Prop} (made : xs.mapM f = some ys)
    (ok : ∀ x ∈ xs, ∀ y, f x = some y → (Q y ↔ P x)) :
    (∀ y ∈ ys, Q y) ↔ ∀ x ∈ xs, P x := by
  induction xs generalizing ys with
  | nil => cases made; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at made
    obtain ⟨y,hit,rest⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨zs,more,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨head,each⟩ := List.forall_mem_cons.mp ok
    rw [List.forall_mem_cons,List.forall_mem_cons,head y hit,ih more each]

private theorem allowed (e : Endpoint) (g : Guard) (full : List Nat) :
    Endpoint.lookup ⟨e.row,e.labels.map (fun k => (g.allows k).toNat)⟩ full = some 1 ↔
      ∃ k, e.lookup full = some k ∧ g.allows k := by
  cases h : full[e.row]? with
  | none => simp [Endpoint.lookup,h]
  | some j =>
    cases k : e.labels[j]? <;> simp [Endpoint.lookup,h,k]

theorem guardLinks_iff (made : guardLinks ns views cs = some ls) (small : Within ns js)
    (seen : ∀ (i : Nat) (e : Endpoint), views[i]? = some (some e) → e.lookup (js ++ tail) = ks[i]?) :
    (∀ l ∈ ls, l.Agrees (js ++ tail)) ↔ Holds cs js ks := by
  obtain ⟨_,_,generated⟩ := Option.bind_eq_some_iff.mp made
  rw [Holds]
  refine mapped generated ?_
  intro c _ l got
  simp [guard,Option.bind_eq_some_iff] at got
  obtain ⟨bound,e,found,rfl⟩ := got
  have size := List.getElem?_eq_getElem bound
  obtain ⟨j,pick,lt⟩ := Switch.chosen small size
  rw [←seen _ e (Option.join_eq_some_iff.mp found)]
  have read := List.getElem?_range lt
  by_cases active : j = c.ordinal
  · subst j
    simp [GuardCheck.demand,Link.Agrees,Switch.older pick tail,pick,size,read,allowed]
  · simp [GuardCheck.demand,Link.Agrees,Switch.older pick tail,pick,size,read,active]

-- Testing two numeric keys removes the same offset on both sides.
-- Missing views, stopped terms and opaque labels cannot pass a test.
private theorem compare_keys (t : PairTest) (x y : Option Nat) :
    (∃ a b, x = some a ∧ y = some b ∧ Ordered.numeric a ∧ Ordered.numeric b ∧
      (if decide (t = .lt) then a < b else a ≠ b)) ↔
    (∃ m n, x = some (m+1) ∧ y = some (n+1) ∧ m < 2^256 ∧ n < 2^256 ∧ t.accept m n) := by
  rcases x with _|(_|m) <;> rcases y with _|(_|n) <;> cases t <;>
    simp [Ordered.numeric,PairTest.accept] <;> omega

theorem pairRules_iff (made : pairRules views ps = some rs) (small : Within ns js)
    (fit : ∀ c ∈ ps, c.site < ns.length)
    (seen : ∀ (i : Nat) (e : Endpoint), views[i]? = some (some e) →
      e.lookup (js ++ tail) = ks[i]?) :
    (∀ r ∈ rs, r.Holds (js ++ tail)) ↔ PairHolds ps js ks := by
  rw [PairHolds]
  unfold pairRules at made
  refine mapped made ?_
  intro c mem r got
  simp [Option.bind_eq_some_iff,Option.join_eq_some_iff] at got
  obtain ⟨x,left,y,right,rfl⟩ := got
  have bound : c.site < js.length := by rw [small.length_eq]; exact fit c mem
  simp only [Ordered.Rule.Holds,List.getElem?_append_left bound,
    seen _ x left,seen _ y right,compare_keys]

variable {base i x : Nat} {rows : List Data} {r : Data}

private theorem grouped_at :
    (r,i,x) ∈ nameAxes rows ↔ rows[i]? = some r ∧ x ∈ axes r := by
  simp [nameAxes,List.mk_mem_zipIdx_iff_getElem?]
  exact ⟨by rintro ⟨_,_,h,_,m,rfl,rfl,rfl⟩; exact ⟨h,m⟩,
    fun h => ⟨_,_,h.1,_,h.2,rfl,rfl,rfl⟩⟩

-- One observation per source and target row. Its left label is
-- absent exactly when that choice does not request this target.
private def Checks (js ks : List Nat) (a : Data × Nat × Nat) :=
  let (r,i,x) := a
  ∃ j xs, js[i]? = some j ∧ r.needs[j]? = some xs ∧
    ∀ k, xs.lookup x = some k → ks[x]? = some k

theorem nameLinks_iff (made : nameLinks base rows views = some ls)
    (valid : sane base rows) (small : Within (widths rows) js)
    (vals : Values base rows js ks)
    (seen : ∀ (i : Nat) (e : Endpoint), views[i]? = some (some e) →
      e.lookup (js ++ tail) = ks[i]?) :
    (∀ l ∈ ls, l.Agrees (js ++ tail)) ↔ Resolved.Valid base rows js := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,fixed,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,generated⟩ := Option.bind_eq_some_iff.mp rest
  have certified : fixedNames base rows := by simpa [guard] using fixed
  have prior := (sane_ok valid).prior
  have fixedAt {r : Data} {i x v : Nat} {xs : Requests} (row : rows[i]? = some r)
      (needs : xs ∈ r.needs) (ask : (x,v) ∈ xs) : v < base ∧ xs.lookup x = some v := by
    have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp certified r
      (List.mem_of_getElem? row)) xs needs) (x,v) ask
    simpa [fixedRequest] using ok
  have encoded : (∀ l ∈ ls, l.Agrees (js ++ tail)) ↔
      ∀ a ∈ nameAxes rows, Checks js ks a := by
    refine mapped generated ?_
    rintro ⟨r,i,x⟩ mem l built
    simp [Option.bind_eq_some_iff,Option.join_eq_some_iff] at built
    obtain ⟨e,found,rfl⟩ := built
    have bound : i < js.length := by
      rw [small.length_eq,widths,List.length_map]
      exact (List.getElem?_eq_some_iff.mp (grouped_at.mp mem).1).choose
    simp [Link.Agrees,Checks,List.getElem?_append_left bound,seen x e found]
    constructor
    · rintro ⟨j,h,_,⟨xs,read,rfl⟩,agree⟩
      exact ⟨j,h,xs,read,agree⟩
    · rintro ⟨j,h,xs,read,agree⟩
      exact ⟨j,h,_,⟨xs,read,rfl⟩,agree⟩
  rw [encoded]
  constructor
  · intro agrees
    refine ⟨_,small,vals.1,vals.2,?_⟩
    rintro i r j xs row digit read ⟨x,v⟩ ask
    have needs := List.mem_of_getElem? read
    obtain ⟨lower,effective⟩ := fixedAt row needs ask
    have found : x ∈ axes r := Permutation.mem_eraseDups.mpr <|
      List.mem_flatMap.mpr ⟨_,needs,List.mem_map.mpr ⟨_,ask,rfl⟩⟩
    obtain ⟨j',ys,pos,label,next⟩ := agrees (r,i,x) (grouped_at.mpr ⟨row,found⟩)
    cases Option.some.inj (digit.symm.trans pos)
    cases Option.some.inj (read.symm.trans label)
    simpa [key,lower] using next v effective
  · rintro ⟨keys,real⟩ ⟨r,i,x⟩ mem
    have row := (grouped_at.mp mem).1
    have len := (sane_ok valid).needs i r row
    obtain ⟨j,digit,lt⟩ := Switch.chosen small (i:=i) (n:=r.needs.length)
      (by simp [widths,row,len.1])
    have read := List.getElem?_eq_getElem lt
    refine ⟨j,_,digit,read,?_⟩
    intro v effective
    obtain ⟨a,b,h,_⟩ := List.lookup_eq_some_iff.mp effective
    have ask : (x,v) ∈ r.needs[j] := by rw [h]; simp
    obtain ⟨lower,_⟩ := fixedAt row (List.mem_of_getElem? read) ask
    have same : keys = ks := (unique prior small ⟨real.length,real.values⟩).symm.trans
      (unique prior small vals)
    simpa [key,lower,same] using real.requests i r j _ row digit read _ ask

variable {es : List Equation}

private theorem fixed_sane (valid : sane base rows) :
    sane base (fixedRows base rows) := by
  simp [sane,List.all_eq_true,List.mk_mem_zipIdx_iff_getElem?,fixedRows] at valid ⊢
  refine ⟨valid.1,?_⟩
  rintro _ i r row rfl
  obtain ⟨shape,needs⟩ := valid.2 r i row
  refine ⟨by simpa using shape,?_⟩
  intro xs mem x v ask
  obtain ⟨ys,seen,rfl⟩ := List.mem_map.mp mem
  exact needs ys seen x v (List.mem_filter.mp ask).1

private theorem fixed_widths (base : Nat) (rows : List Data) :
    widths (fixedRows base rows) = widths rows := by
  simp [widths,fixedRows,Function.comp_def]

private theorem fixed_values (vals : Values base rows js ks) :
    Values base (fixedRows base rows) js ks := by
  simp [Values,fixedRows] at vals ⊢
  refine ⟨vals.1,?_⟩
  rintro i _ j v r row rfl
  exact vals.2 i r j v row

private def Demands (base : Nat) (rows : List Data) (js ks : List Nat) (P : Nat → Prop) :=
  ∀ (i : Nat) (r : Data) (j : Nat) (xs : Requests), rows[i]? = some r → js[i]? = some j →
    r.needs[j]? = some xs → ∀ x v, (x,v) ∈ xs → P v →
      ks[x]? = some (key base ks v)

private theorem delivered (valid : sane base rows) (small : Within (widths rows) js)
    (vals : Values base rows js ks) :
    Resolved.Valid base rows js ↔ Demands base rows js ks (fun _ => True) := by
  constructor
  · rintro ⟨keys,real⟩ i r j xs row digit read x v ask _
    have prior := (sane_ok valid).prior
    have same := (unique prior small ⟨real.length,real.values⟩).symm.trans
      (unique prior small vals)
    subst keys
    exact real.requests i r j xs row digit read (x,v) ask
  intro met
  refine ⟨_,small,vals.1,vals.2,?_⟩
  rintro i r j xs row digit read ⟨x,v⟩ ask
  exact met i r j xs row digit read x v ask trivial

private theorem fixed_iff (valid : sane base rows) (small : Within (widths rows) js)
    (vals : Values base rows js ks) :
    Resolved.Valid base (fixedRows base rows) js ↔
      Demands base rows js ks (· < base) := by
  rw [delivered (fixed_sane valid) (by rwa [fixed_widths]) (fixed_values vals)]
  simp [Demands,fixedRows]
  constructor
  · intro met i r j xs row digit read x v ask lower
    exact met i _ j (xs.filter fun a => decide (a.2 < base)) r row rfl digit
      (by simp [read]) x v (by simp [ask,lower])
  · rintro met i _ j xs r row rfl digit read x v ask
    obtain ⟨ys,found,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using read)
    obtain ⟨mem,lower⟩ := List.mem_filter.mp ask
    exact met i r j ys row digit found x v mem (of_decide_eq_true lower)

private theorem dynamic_iff
    (generated : (dynamicAxes base rows).mapM (equation views) = some es)
    (valid : sane base rows) (small : Within (widths rows) js)
    (vals : Values base rows js ks)
    (seen : ∀ (i : Nat) (e : Endpoint), views[i]? = some (some e) →
      e.lookup (js ++ tail) = ks[i]?) :
    (∀ e ∈ es, e.Holds (js ++ tail)) ↔ Demands base rows js ks (base ≤ ·) := by
  let eqn : Nat × Nat × Nat × Nat → Prop := fun (i,j,x,y) => js[i]? = some j → ks[x]? = ks[y]?
  have encoded : (∀ e ∈ es, e.Holds (js ++ tail)) ↔
      ∀ a ∈ dynamicAxes base rows, eqn a := by
    refine mapped generated ?_
    rintro ⟨i,j,x,y⟩ mem e got
    simp [equation,Option.bind_eq_some_iff,Option.join_eq_some_iff] at got
    obtain ⟨l,a,r,b,rfl⟩ := got
    obtain ⟨⟨d,h⟩,row,more⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,tail'⟩ := List.mem_flatMap.mp more
    obtain ⟨_,_,same⟩ := List.mem_map.mp tail'
    have old := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp row)).choose
    have bound : i < js.length := by
      rw [small.length_eq,widths,List.length_map]
      cases same
      exact old
    simp only [eqn,Equation.Holds,List.getElem?_append_left bound,seen _ l a,seen _ r b]
  rw [encoded]
  simp only [dynamicAxes,List.forall_mem_flatMap,List.forall_mem_map]
  simp [List.mk_mem_zipIdx_iff_getElem?,Permutation.mem_eraseDups,eqn]
  -- The earlier row exists even for an omitted identity equation.
  -- The default in key cannot turn a missing view into an equality.
  have lookup {r : Data} {i j x v : Nat} {xs : Requests} (row : rows[i]? = some r)
      (read : r.needs[j]? = some xs) (ask : (x,v) ∈ xs) (lower : base ≤ v) :
      ks[v-base]? = some (key base ks v) := by
    have bound : v < base+i :=
      ((sane_ok valid).needs i r row).2 xs (List.mem_of_getElem? read) (x,v) ask |>.2.2
    have len := (List.getElem?_eq_some_iff.mp row).choose
    have inside : v-base < ks.length := by rw [vals.1]; omega
    simp [key,Nat.not_lt.mpr lower,List.getElem?_eq_getElem inside]
  constructor
  · intro met i r j xs row digit read x v ask lower
    rw [←lookup row read ask lower]
    by_cases same : x = v-base
    · rw [same]
    · exact met r i row xs j read x v ask lower same digit
  · intro met r i row xs j read x v ask lower _ digit
    rw [lookup row read ask lower]
    exact met i r j xs row digit read x v ask lower

theorem splitLinks_iff (made : splitLinks base rows views = some (ls,es))
    (valid : sane base rows) (small : Within (widths rows) js)
    (vals : Values base rows js ks)
    (seen : ∀ (i : Nat) (e : Endpoint), views[i]? = some (some e) →
      e.lookup (js ++ tail) = ks[i]?) :
    ((∀ l ∈ ls, l.Agrees (js ++ tail)) ∧ (∀ e ∈ es, e.Holds (js ++ tail))) ↔
      Resolved.Valid base rows js := by
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,direct,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,dynamic,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  rw [nameLinks_iff direct (fixed_sane valid) (by rwa [fixed_widths]) (fixed_values vals) seen,
    fixed_iff valid small vals,dynamic_iff dynamic valid small vals seen,delivered valid small vals]
  constructor
  · rintro ⟨fixed,refs⟩ i r j xs row digit read x v ask _
    rcases Nat.lt_or_ge v base with h|h
    · exact fixed i r j xs row digit read x v ask h
    · exact refs i r j xs row digit read x v ask h
  · intro met
    constructor <;> intro i r j xs row digit read x v ask _ <;>
      exact met i r j xs row digit read x v ask trivial

#print axioms guardLinks_iff
#print axioms pairRules_iff
#print axioms nameLinks_iff
#print axioms splitLinks_iff
end No.ChoiceRelation.Resolved.Local
