import ChoicePartial

/- The auxiliary rows have a unique value at each legal original
   tuple. Conversely every accepted extension recovers that tuple
   in its original order, including repeated endpoint labels. -/
namespace No.ChoiceRelation.Partial
set_option autoImplicit false
open ChoiceTape (Within)

variable {ns js full : List Nat} {links : List Link} {l : Link} {r : Reduction}

private theorem chosen (ok : Within ns js) {i n : Nat}
    (hit : ns[i]? = some n) : ∃ j, js[i]? = some j ∧ j < n := by
  induction ok generalizing i with
  | nil => contradiction
  | cons lt _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,lt⟩
    | succ i => exact ih hit

private theorem reads (ok : Within ns js) (fit : l.Fits ns) :
    ∃ i j a k, js[l.row]? = some i ∧ l.labels[i]? = some a ∧
      js[l.right.row]? = some j ∧ l.right.labels[j]? = some k := by
  obtain ⟨i,hi,lt⟩ := chosen ok fit.1
  obtain ⟨j,hj,le⟩ := chosen ok fit.2
  exact ⟨i,j,_,_,hi,List.getElem?_eq_getElem lt,hj,List.getElem?_eq_getElem le⟩

private theorem older {i j : Nat} (hit : js[i]? = some j) (more : List Nat) :
    (js ++ more)[i]? = some j := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]

private theorem direct_iff (ok : Within ns js) (fit : l.Fits ns)
    (total : ¬l.partial) (more : List Nat) :
    l.direct.Agrees (js ++ more) ↔ l.Agrees js := by
  obtain ⟨i,j,a,k,hi,ha,hj,hk⟩ := reads ok fit
  cases a with
  | none =>
    exact False.elim (total (by simpa [Link.partial] using List.mem_of_getElem? ha))
  | some value =>
    simp [Link.direct,Link.source,Observation.Agrees,Endpoint.lookup,older hi more,
      older hj more,Link.Agrees,hi,ha,hj,hk,mark]

private theorem pick_bound (ok : Within ns js) (fit : l.Fits ns) :
    l.pick js.toArray < 2*l.right.labels.length := by
  obtain ⟨j,hj,le⟩ := chosen ok fit.2
  simp only [Link.pick,List.getElem?_toArray,hj,Option.getD_some]
  split <;> omega

private theorem pair_iff (ok : Within ns js) (fit : l.Fits ns) {more : List Nat} {u z : Nat}
    (here : (js ++ more)[u]? = some z) (small : z < 2*l.right.labels.length) :
    (l.keys u).Agrees (js ++ more) ∧ (l.positions u).Agrees (js ++ more) ↔
      l.Agrees js ∧ z = l.pick js.toArray := by
  obtain ⟨i,j,a,k,hi,ha,hj,hk⟩ := reads ok fit
  have hj' := (List.getElem?_eq_some_iff.mp hk).choose
  simp only [Link.keys,Link.source,Link.positions,Observation.Agrees,Endpoint.lookup,
    Link.Agrees,Link.pick,List.getElem?_toArray,hi,hj,older hi more,older hj more,here,
    Option.bind_eq_bind,Option.bind_some,Option.getD_some,List.getElem?_map,ha,hk,List.getElem?_range hj']
  by_cases low : z < l.right.labels.length
  · rw [List.getElem?_append_left (by simpa using low : z < (List.replicate l.right.labels.length (0 : Nat)).length),
      List.getElem?_append_left (by simpa using low : z < (List.range l.right.labels.length).length)]
    cases a <;> simp [ha,low,mark] <;> omega
  · have inside : z - l.right.labels.length < l.right.labels.length := by omega
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt low :
        (List.replicate l.right.labels.length (0 : Nat)).length ≤ z),
      List.getElem?_append_right (by simpa using Nat.le_of_not_gt low : (List.range l.right.labels.length).length ≤ z)]
    simp only [List.length_replicate,List.length_range,List.getElem?_range inside,List.getElem?_map]
    cases a <;> simp [ha,mark]
    · omega
    by_cases same : z - l.right.labels.length = j
    · have eq : z = l.right.labels.length + j := by omega
      rw [same,hk]
      simp [eq]
    simp [same,show z ≠ l.right.labels.length+j by omega]

-- Single masked row. Its source may be a previously checked
-- auxiliary digit in a composition of partial links.
theorem masked_iff (ok : Within ns js) (fit : l.Fits ns) {more : List Nat} {u z : Nat}
    (here : (js ++ more)[u]? = some z) :
    z < 2*l.right.labels.length ∧ (l.keys u).Agrees (js ++ more) ∧
      (l.positions u).Agrees (js ++ more) ↔ l.Agrees js ∧ z = l.pick js.toArray := by
  refine ⟨fun h => (pair_iff ok fit here h.1).mp h.2,fun h => ?_⟩
  have small := h.2.symm ▸ pick_bound ok fit
  exact ⟨small,(pair_iff ok fit here small).mpr h⟩

private theorem expand_iff (ok : Within ns js)
    (fit : ∀ l ∈ links, l.Fits ns) (prior tail : List Nat) :
    Within (extras links) tail ∧
      (∀ t ∈ tests (js.length + prior.length) links, t.Agrees (js ++ (prior ++ tail))) ↔
    (∀ l ∈ links, l.Agrees js) ∧ tail = aux links js := by
  induction links generalizing prior tail with
  | nil =>
    simp [extras,tests,aux]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  | cons l links ih =>
    obtain ⟨f,fs⟩ := List.forall_mem_cons.mp fit
    rw [tests,List.forall_mem_cons]
    split
    · rename_i partialRow
      have sizes : extras (l::links) = 2*l.right.labels.length :: extras links := by
        simp [extras,partialRow]
      have picks : aux (l::links) js = l.pick js.toArray :: aux links js := by
        simp [aux,partialRow]
      rw [sizes,picks,List.forall_mem_cons,List.forall_mem_cons]
      cases tail with
      | nil =>
        constructor
        · rintro ⟨h,_⟩; cases h
        · rintro ⟨_,h⟩; cases h
      | cons z rest =>
        have slot : (js ++ (prior ++ z::rest))[js.length + prior.length]? = some z := by
          rw [← List.append_assoc,← List.length_append,List.getElem?_append_right (Nat.le_refl _)]
          simp
        have next := ih fs (prior ++ [z]) rest
        rw [List.length_append,List.length_singleton,← Nat.add_assoc,List.append_assoc,
          List.singleton_append] at next
        constructor
        · rintro ⟨within,a,b,others⟩
          cases within with
          | cons small after =>
            obtain ⟨good,eq⟩ := (pair_iff ok f slot small).mp ⟨a,b⟩
            obtain ⟨later,same⟩ := next.mp ⟨after,others⟩
            exact ⟨⟨good,later⟩,by rw [eq,same]⟩
        · rintro ⟨⟨good,later⟩,eq⟩
          obtain ⟨pick,more⟩ := List.cons.inj eq
          have small := pick.symm ▸ pick_bound ok f
          obtain ⟨a,b⟩ := (pair_iff ok f slot small).mpr ⟨good,pick⟩
          obtain ⟨after,others⟩ := next.mpr ⟨later,more⟩
          exact ⟨.cons small after,a,b,others⟩
    · rename_i total
      have sizes : extras (l::links) = extras links := by simp [extras,total]
      have picks : aux (l::links) js = aux links js := by simp [aux,total]
      rw [sizes,picks,List.forall_mem_cons,direct_iff ok f total]
      rw [and_left_comm,ih fs prior tail,and_assoc]

theorem lowered (hit : lower ns links = some r) :
    (∀ l ∈ links, l.Fits ns) ∧ r = reduce ns links := by
  simp [lower,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,fit,_,rfl⟩ := hit
  exact ⟨fit,rfl⟩

private theorem reduction (fit : ∀ l ∈ links, l.Fits ns) (ok : Within ns js)
    (tail : List Nat) :
    ChoiceRelation.Valid (reduce ns links).sizes (reduce ns links).tests (js ++ tail) ↔
      Valid ns links js ∧ tail = aux links js := by
  have split : Within (ns ++ extras links) (js ++ tail) ↔ Within (extras links) tail := by
    refine ⟨fun h => ?_,ok.append⟩
    obtain ⟨x,y,eq,hx,hy⟩ := Within.append_iff.mp h
    have same := congrArg (List.drop ns.length) eq
    rw [← ok.length_eq,List.drop_left,ok.length_eq,← hx.length_eq,List.drop_left] at same
    rwa [same]
  simp only [ChoiceRelation.Valid,reduce,split,Valid,ok,true_and]
  simpa [ok.length_eq] using expand_iff ok fit [] tail

theorem lower_exact (hit : lower ns links = some r) :
    ChoiceRelation.Valid r.sizes r.tests full ↔
      Valid ns links (full.take ns.length) ∧ r.lift (full.take ns.length) = full := by
  obtain ⟨fit,rfl⟩ := lowered hit
  constructor
  · intro good
    obtain ⟨js,tail,rfl,ok,_⟩ := Within.append_iff.mp good.1
    have keep : (js ++ tail).take ns.length = js := by rw [← ok.length_eq,List.take_left]
    obtain ⟨valid,rfl⟩ := (reduction fit ok tail).mp good
    rw [keep]
    exact ⟨valid,rfl⟩
  · rintro ⟨valid,same⟩
    rw [← same]
    exact (reduction fit valid.1 _).mpr ⟨valid,rfl⟩

theorem lower_complete (hit : lower ns links = some r) (ok : Valid ns links js) :
    ChoiceRelation.Valid r.sizes r.tests (r.lift js) ∧ (r.lift js).take ns.length = js := by
  obtain ⟨fit,rfl⟩ := lowered hit
  refine ⟨(reduction fit ok.1 _).mpr ⟨ok,rfl⟩,?_⟩
  simp only [reduce]
  rw [← ok.1.length_eq,List.take_left]

-- The preflight accounts for every row occurrence, including a
-- repeated observation and both uses of each new auxiliary row.
private def cells (ts : List Observation) :=
  (ts.map fun t => t.left.labels.length + t.right.labels.length).sum

private theorem price (fit : ∀ l ∈ links, l.Fits ns) (i : Nat) :
    (tests i links).length = links.length + (extras links).length ∧
    cells (tests i links) = references ns links + 2*(extras links).sum := by
  let add := fun n (l : Link) =>
    n + ns.toArray[l.row]?.getD 0 + ns.toArray[l.right.row]?.getD 0
  have aux (k : Nat) :
      (tests i links).length = links.length + (extras links).length ∧
      k + cells (tests i links) = links.foldl add k + 2*(extras links).sum := by
    induction links generalizing k i with
    | nil => simp [extras,tests,cells]
    | cons l ls ih =>
      obtain ⟨⟨a,b⟩,tail⟩ := List.forall_mem_cons.mp fit
      have fee : add k l = k + l.labels.length + l.right.labels.length := by
        simp [add,a,show ns[l.right.row]? = some _ from b]
      rw [tests,List.foldl_cons]
      split
      · rename_i mixed
        have done := ih tail (i+1) (add k l)
        simp [extras,cells,Link.positions,Link.keys,Link.source,fee,mixed] at done ⊢
        omega
      · rename_i direct
        have done := ih tail i (add k l)
        simp [extras,cells,Link.direct,Link.source,fee,direct] at done ⊢
        omega
  simpa [references,add] using aux 0

theorem lower_budget (hit : lower ns links = some r) :
    r.sizes.sum ≤ 4095 ∧ r.tests.length ≤ 16384 ∧
    (r.tests.map fun t => t.left.labels.length + t.right.labels.length).sum ≤ 3 * 16384 := by
  obtain ⟨fit,rfl⟩ := lowered hit
  obtain ⟨len,exactCost⟩ := price fit ns.length
  simp [lower,guard,Option.bind_eq_some_iff] at hit
  change (ns ++ extras links).sum ≤ 4095 ∧ (tests ns.length links).length ≤ 16384 ∧
    cells (tests ns.length links) ≤ 3 * 16384
  rw [List.sum_append_nat,len,exactCost]
  exact hit.2.2.2.2

#print axioms masked_iff
#print axioms lower_budget

#print axioms lower_exact
#print axioms lower_complete
end No.ChoiceRelation.Partial
