import ChoiceCompare

namespace No.ChoiceRelation.Ordered
set_option autoImplicit false
open ChoiceTape (Within)
open Partial (Reduction)

variable {ns js pad xs tail full : List Nat} {r : Rule} {a b : Endpoint}
    {start high i k x y z j : Nat} {lt : Bool} {table : Ranks}

private theorem chosen (ok : Within ns js) (atRow : ns[i]? = some k) :
    ∃ j, js[i]? = some j ∧ j < k := by
  induction ok generalizing i with
  | nil => contradiction
  | cons h _ ih =>
    cases i with
    | zero => cases atRow; exact ⟨_,rfl,h⟩
    | succ => exact ih atRow

private theorem selected (ok : Within ns js) (fit : a.Fits ns) :
    ∃ x ∈ a.labels, a.lookup js = some x := by
  obtain ⟨j,slot,h⟩ := chosen ok fit
  exact ⟨_,List.getElem_mem h,by simp [Endpoint.lookup,slot,h]⟩

private theorem agrees (ha : a.lookup full = some x) (hb : b.lookup full = some y) :
    Observation.Agrees ⟨a,b⟩ full ↔ x = y := by
  simp [Observation.Agrees,ha,hb,eq_comm]

private theorem project_eq (h : a.lookup full = some x) (f : Nat → Nat) :
    (project a f).lookup full = some (f x) := by
  obtain ⟨j,row,hit⟩ := Option.bind_eq_some_iff.mp h
  simp [project,Endpoint.lookup,row,hit]

private theorem read_eq (h : full[i]? = some j) (bound : j < k) (f : Nat → Nat) :
    (read i k f).lookup full = some (f j) := by
  simp [read,Endpoint.lookup,h,List.getElem?_range bound]

private theorem tag_bound (lt : Bool) (x y i : Nat) : tag lt x y i < states i := by
  cases i with
  | zero =>
    have := bit_lt 0 x
    have := bit_lt 0 y
    simp [states,tag,pack,outcome]
    omega
  | succ i =>
    exact (pack_bit (bit_lt ..) (bit_lt ..) (outcome_lt ..)).1

private theorem tag_carry (lt : Bool) (x y i : Nat) :
    carry lt (tag lt x y i) = outcome lt x y (i+1) := rfl

private theorem transition (hx : a.lookup full = some x) (hy : b.lookup full = some y)
    (hz : full[start+i]? = some z) (small : z < states i)
    (earlier : ∀ n, i = n+1 → full[start+n]? = some (tag lt x y n)) :
    (∀ t ∈ linksAt a b lt start i, t.Agrees full) ↔ z = tag lt x y i := by
  have unpacked := unpack (show z < 8 by unfold states at small; split at small <;> omega)
  obtain ⟨_,one,two,three⟩ := pack_bit (bit_lt i x) (bit_lt i y) (outcome_lt lt x y i)
  have xy := agrees (project_eq hx (bit i)) (read_eq hz small (bit 0))
  have yy := agrees (project_eq hy (bit i)) (read_eq hz small (bit 1))
  unfold linksAt
  dsimp only
  rw [List.forall_mem_cons,List.forall_mem_cons,xy,yy]
  cases i with
  | zero =>
    simp only [List.not_mem_nil,false_implies,implies_true,and_true]
    have high := bit2_zero (show z < 4 from small)
    unfold tag
    constructor
    · rintro ⟨l,r⟩
      rw [high] at unpacked
      rw [l,r,outcome,unpacked]
    · rintro rfl
      exact ⟨one.symm,two.symm⟩
  | succ i =>
    have last := agrees (read_eq (earlier i rfl) (tag_bound ..) (carry lt))
      (read_eq hz small (bit 2))
    rw [List.forall_mem_singleton,last,tag_carry]
    unfold tag
    constructor
    · rintro ⟨l,r,h⟩
      rw [l,r,h,unpacked]
    · rintro rfl
      exact ⟨one.symm,two.symm,three.symm⟩

private theorem terminal_eq {active : Bool} {c : Nat} (small : z < 9) (bounded : c < 2) :
    (active.toNat = (decide (z = 8)).toNat ∧ (numeric x).toNat = flag 0 z ∧
      (numeric y).toNat = flag 1 z ∧ c = flag 2 z) ↔
    (active → numeric x ∧ numeric y ∧ c = 1) ∧ z = finalCode active x y c := by
  obtain ⟨lt,a,b,d⟩ := pack_bit (x:=(numeric x).toNat) (y:=(numeric y).toNat)
    (by cases numeric x <;> decide) (by cases numeric y <;> decide) bounded
  cases active with
  | true =>
    by_cases full : z = 8 <;> simp [full,finalCode,flag]
  | false =>
    by_cases full : z = 8
    · simp [full,finalCode,Nat.ne_of_gt lt]
    have bound : z < 8 := by omega
    simp [full,flag,finalCode]
    constructor
    · rintro ⟨l,r,h⟩
      rw [l,r,h,unpack bound]
    · rintro rfl
      exact ⟨a.symm,b.symm,d.symm⟩

private theorem terminal_iff
    (site : full[r.site]? = some j) (bound : j < k)
    (hx : r.x.lookup full = some x) (hy : r.y.lookup full = some y)
    (hz : full[start+(high+1)]? = some z) (small : z < 9)
    (prev : full[start+high]? = some (tag r.lt (table.code x) (table.code y) high)) :
    (∀ t ∈ terminal r k start high, t.Agrees full) ↔
    let c := outcome r.lt (table.code x) (table.code y) (high+1)
    (j = r.ordinal → numeric x ∧ numeric y ∧ c = 1) ∧
      z = finalCode (decide (j = r.ordinal)) x y c := by
  have act := agrees (read_eq site bound (fun i => (decide (i = r.ordinal)).toNat))
    (read_eq hz small (fun z => (decide (z = 8)).toNat))
  have l := agrees (project_eq hx (fun k => (numeric k).toNat)) (read_eq hz small (flag 0))
  have h := agrees (project_eq hy (fun k => (numeric k).toNat)) (read_eq hz small (flag 1))
  have b := agrees (read_eq prev (tag_bound ..) (carry r.lt)) (read_eq hz small (flag 2))
  simp only [terminal,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,act,l,h,b,tag_carry]
  rw [terminal_eq small (outcome_lt ..),decide_eq_true_eq]

private theorem step_index {α : Type} (f : Nat → α) {n i : Nat} (h : i < n) :
    ((List.range n).map f)[i]? = some (f i) := by
  simp [List.getElem?_range h]

private theorem constrained (lt : Bool) (x y : Nat) (indices : List Nat) :
    Within (indices.map states) (indices.map (tag lt x y)) := by
  induction indices with
  | nil => exact .nil
  | cons i _ ih => exact .cons (tag_bound ..) ih

private theorem steps_iff {w : Nat}
    (hx : a.lookup full = some x) (hy : b.lookup full = some y)
    (len : xs.length = w) (read : ∀ i, i < w → full[start+i]? = xs[i]?) :
    (Within ((List.range w).map states) xs ∧
      ∀ t ∈ (List.range w).flatMap (linksAt a b lt start), t.Agrees full) ↔
      xs = (List.range w).map (tag lt x y) := by
  constructor
  · rintro ⟨small,agree⟩
    have digits (i) (hi : i < w) : xs[i]? = some (tag lt x y i) := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        obtain ⟨v,slot,bound⟩ := chosen small (step_index states hi)
        have prev (m) (eq : i = m+1) : full[start+m]? = some (tag lt x y m) := by
          rw [read m (by omega)]
          exact ih m (by omega) (by omega)
        have same := (transition hx hy ((read i hi).trans slot) bound prev).mp
          (fun t ht => agree t (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,ht⟩))
        rwa [same] at slot
    apply List.ext_getElem?
    intro i
    by_cases hi : i < w
    · rw [digits i hi,step_index _ hi]
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]
  · rintro rfl
    refine ⟨constrained ..,?_⟩
    intro t ht
    obtain ⟨i,mem,sub⟩ := List.mem_flatMap.mp ht
    have hi := List.mem_range.mp mem
    have digit (n) (hn : n < w) := (read n hn).trans (step_index (tag lt x y) hn)
    exact (transition hx hy (digit i hi) (tag_bound ..) (lt:=lt)
      (fun n eq => digit n (by omega))).mpr rfl t sub

private theorem run_meaning (labels : List Nat)
    (hx : x ∈ labels) (hy : y ∈ labels) (w : high+1 = (ranks labels).width) :
    let t := ranks labels
    (numeric x ∧ numeric y ∧ outcome lt (t.code x) (t.code y) (high+1) = 1) ↔
      (numeric x ∧ numeric y ∧ (if lt then x < y else x ≠ y)) := by
  dsimp only
  rw [w,outcome_ok lt (rank_bound hx) (rank_bound hy)]
  by_cases a : numeric x
  · by_cases b : numeric y
    · cases lt <;> simp [a,b, rank_lt hx hy a b, rank_ne hx hy a b]
    simp [b]
  simp [a]

private theorem last_iff (len : xs.length = ns.length) :
    Within (ns ++ [9]) (xs ++ [z]) ↔ Within ns xs ∧ z < 9 := by
  constructor
  · rw [Within.append_iff]
    rintro ⟨ls,rs,same,l,r⟩
    obtain ⟨rfl,rfl⟩ := List.append_inj same (len.trans l.length_eq.symm)
    cases r
    exact ⟨l,by assumption⟩
  · rintro ⟨l,h⟩
    exact l.append (.cons h .nil)

private theorem final_bound (lt : Bool) (l h x y high : Nat) (active : Bool) :
    finalCode active x y (outcome lt l h high) < 9 := by
  cases active with
  | true => exact Nat.lt_succ_self 8
  | false =>
    exact Nat.lt_succ_of_lt (pack_bit
      (x:=(numeric x).toNat) (y:=(numeric y).toNat)
      (by cases numeric x <;> decide) (by cases numeric y <;> decide) (outcome_lt ..)).1

private theorem series_iff
    (len : xs.length = high+1)
    (site : full[r.site]? = some j) (bound : j < k)
    (hx : r.x.lookup full = some x) (hy : r.y.lookup full = some y)
    (read : ∀ i, i < high+1 → full[start+i]? = xs[i]?)
    (last : full[start+(high+1)]? = some z)
    (hm : x ∈ r.x.labels ++ r.y.labels) (hn : y ∈ r.x.labels ++ r.y.labels)
    (ht : table = ranks (r.x.labels ++ r.y.labels)) (w : high+1 = table.width) :
    (Within ((List.range (high+1)).map states ++ [9]) (xs ++ [z]) ∧
      ∀ t ∈ (List.range (high+1)).flatMap
        (linksAt (project r.x table.code) (project r.y table.code) r.lt start) ++
          terminal r k start high, t.Agrees full) ↔
    (j = r.ordinal → numeric x ∧ numeric y ∧ (if r.lt then x < y else x ≠ y)) ∧
      xs ++ [z] = codes r table high x y (decide (j = r.ordinal)) := by
  subst table
  let t := ranks (r.x.labels ++ r.y.labels)
  have steps := steps_iff (lt:=r.lt) (project_eq hx t.code) (project_eq hy t.code) len read
  have done (exactBits : xs = (List.range (high+1)).map (tag r.lt (t.code x) (t.code y)))
      (small : z < 9) := terminal_iff (table:=t) site bound hx hy last small
        ((read high (Nat.lt_succ_self _)).trans (by rw [exactBits]; exact step_index _ (Nat.lt_succ_self _)))
  rw [last_iff (by simpa using len),List.forall_mem_append]
  constructor
  · rintro ⟨⟨bounded,small⟩,links,final⟩
    have exactBits := steps.mp ⟨bounded,links⟩
    obtain ⟨test,same⟩ := (done exactBits small).mp final
    refine ⟨fun on => (run_meaning _ hm hn w).mp (test on),?_⟩
    rw [exactBits,same]
    rfl
  · rintro ⟨test,same⟩
    unfold codes at same
    obtain ⟨exactBits,final⟩ := List.append_inj same (by simpa using len)
    have eq := (List.cons.inj final).1
    have small : z < 9 := by rw [eq]; exact final_bound ..
    have h := steps.mpr exactBits
    exact ⟨⟨h.1,small⟩,h.2,(done exactBits small).mpr
      ⟨fun on => (run_meaning _ hm hn w).mpr (test on),eq⟩⟩

private theorem before {rest : List Nat} (h : js[i]? = some j) :
    (js ++ pad ++ xs ++ rest)[i]? = some j := by
  rw [List.append_assoc,List.append_assoc,List.getElem?_append_left
    (List.getElem?_eq_some_iff.mp h).choose,h]

private theorem prior (h : a.lookup js = some x) :
    a.lookup (js ++ pad ++ xs ++ tail) = some x := by
  obtain ⟨j,slot,hit⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨j,before slot,hit⟩

private theorem indexed (h : a.lookup js = some x) :
    a.index js.toArray = some x := by
  simpa [Endpoint.index,Endpoint.lookup] using h

theorem segment_exact (fit : r.fits ns.toArray k) (start : Nat) :
    (segment r (ranks (r.x.labels ++ r.y.labels)) k start).Exact ns start r.Holds := by
  constructor
  · intro a; simp [segment,codes]
  intro js pad xs tail bound shift size
  let t := ranks (r.x.labels ++ r.y.labels)
  let high := t.width-1
  have w : high+1 = t.width := Nat.sub_add_cancel (rank_width _).1
  obtain ⟨site,_,l,h⟩ := fit
  rw [List.getElem?_toArray] at site l h
  obtain ⟨j,hj,lt⟩ := chosen bound site
  obtain ⟨x,mx,readX⟩ := selected bound (a:=r.x) l
  obtain ⟨y,my,readY⟩ := selected bound (a:=r.y) h
  have len : xs.length = high+1+1 := by simpa [segment] using size
  rcases List.eq_nil_or_concat xs with eq | ⟨vs,z,eq⟩
  · simp [eq] at len
  rw [List.concat_eq_append] at eq
  subst xs
  have vlen : vs.length = high+1 := by simpa using len
  let full := js ++ pad ++ (vs ++ [z]) ++ tail
  have read (i) (hi : i < high+1) : full[start+i]? = vs[i]? := by
    dsimp [full]
    rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
    rw [List.length_append,shift,Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)]
  have last : full[start+(high+1)]? = some z := by
    dsimp [full]
    rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
    rw [List.length_append,shift,Nat.add_sub_cancel_left,
      List.getElem?_append_right (by omega),vlen,Nat.sub_self]
    rfl
  have result := series_iff (table:=t) (k:=k) (r:=r) (full:=full)
    vlen (before hj) lt (prior readX) (prior readY) read last
    (List.mem_append_left _ mx) (List.mem_append_right _ my) rfl w
  simp only [segment,Rule.Holds,hj,readX,readY,indexed readX,indexed readY,List.getElem?_toArray,
    Option.getD_some,Option.some.injEq]
  simpa [full,high,t] using result

variable {p q : Reduction} {rs : List Rule} {ss : List Segment}

private theorem prepared {space checks refs : Nat}
    (hit : prepare ns.toArray rs start space checks refs = some ss) :
    Batch ns start ss (rs.map Rule.Holds) := by
  induction rs generalizing start space checks refs ss with
  | nil => cases hit; exact .nil
  | cons r rs ih =>
    rw [prepare] at hit
    obtain ⟨_,fit,rest⟩ := Option.bind_eq_some_iff.mp hit
    unfold guard at fit
    split at fit <;> try contradiction
    rename_i ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨more,ready,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    refine .cons (segment_exact ok _) ?_
    have w := Nat.sub_add_cancel (rank_width (r.x.labels ++ r.y.labels)).1
    simpa only [segment,List.length_append,List.length_map,List.length_range,
      List.length_cons,List.length_nil,w] using ih ready

private theorem built (hit : lower p rs = some q) :
    preflight p.sizes p.tests ∧ preflight q.sizes q.tests ∧
    ∃ ss, q = join p ss ∧ Batch p.sizes p.sizes.length ss (rs.map Rule.Holds) ∧
      ∀ js, extend p rs js = finish ss js := by
  unfold lower at hit
  obtain ⟨_,pre,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨segments,ready,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,post,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact ⟨by simpa [guard] using pre, by simpa [guard] using post,segments,rfl,
    prepared ready,fun _ => by simp only [extend,ready,Option.getD_some]⟩

theorem lower_lift (hit : lower p rs = some q) (raw : List Nat) :
    q.lift raw = extend p rs (p.lift raw) := by
  obtain ⟨_,_,_,rfl,_,same⟩ := built hit
  exact (same _).symm

theorem lower_exact (hit : lower p rs = some q) :
    Valid q.sizes q.tests full ↔
      let js := full.take p.sizes.length
      Valid p.sizes p.tests js ∧ (∀ r ∈ rs, r.Holds js) ∧ extend p rs js = full := by
  obtain ⟨pre,_,ss,rfl,ok,same⟩ := built hit
  simp only [join_exact pre ok,List.forall_mem_map,same]

theorem lower_complete {raw : List Nat} (hit : lower p rs = some q)
    (valid : Valid p.sizes p.tests (p.lift raw))
    (ok : ∀ r ∈ rs, r.Holds (p.lift raw)) :
    Valid q.sizes q.tests (q.lift raw) ∧ (q.lift raw).take p.sizes.length = p.lift raw := by
  obtain ⟨pre,_,ss,rfl,batch,_⟩ := built hit
  exact join_complete pre batch valid (by simpa only [List.forall_mem_map] using ok)

#print axioms segment_exact
#print axioms lower_lift
#print axioms lower_exact
#print axioms lower_complete
end No.ChoiceRelation.Ordered
