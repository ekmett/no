import ChoiceSwitch
import ChoicePartialSound

namespace No.ChoiceRelation.Switch
set_option autoImplicit false
open Partial (Link Reduction)
open ChoiceTape (Within)

variable {ns js full : List Nat} {ls : List Link} {rules : List Rule} {r : Rule} {q : Reduction}

theorem chosen (ok : Within ns js) {i n : Nat}
    (hit : ns[i]? = some n) : ∃ j, js[i]? = some j ∧ j < n := by
  induction ok generalizing i with
  | nil => contradiction
  | cons lt _ ih =>
    cases i
    · cases hit; exact ⟨_,rfl,lt⟩
    exact ih hit

theorem older {i j : Nat} (hit : js[i]? = some j) (more : List Nat) :
    (js ++ more)[i]? = some j := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]

private theorem links (ok : Within ns js) {l : Link} (fit : l.Fits ns) (more : List Nat) :
    l.Agrees (js ++ more) ↔ l.Agrees js := by
  obtain ⟨_,i,_⟩ := chosen ok fit.1
  obtain ⟨_,j,_⟩ := chosen ok fit.2
  simp [Link.Agrees,Endpoint.lookup,older i more,older j more,i,j]

private theorem local_iff (ok : Within ns js) (fit : r.Fits ns) {more : List Nat} {u z : Nat}
    (here : (js ++ more)[u]? = some z) :
    z < r.n+1 ∧ (r.enable u).Agrees (js ++ more) ∧
      (gate r.n u r.x).Agrees (js ++ more) ∧ (gate r.n u r.y).Agrees (js ++ more) ↔
    r.Agrees js ∧ z = r.pick js.toArray := by
  obtain ⟨i,atI,lt⟩ := chosen ok fit.1
  obtain ⟨x,atX,lx⟩ := chosen ok fit.2.1
  obtain ⟨y,atY,ly⟩ := chosen ok fit.2.2
  have flag := List.getElem?_eq_getElem lt
  by_cases small : z < r.n + 1
  · cases z with
    | zero =>
      cases a : r.active[i] <;>
        simp [Rule.enable,Link.Agrees,Rule.Agrees,gate,Rule.pick,Endpoint.lookup,here,
          older atI more,atI,atX,flag,a]
    | succ j =>
      cases a : r.active[i] <;>
        simp [Rule.enable,Link.Agrees,Rule.Agrees,gate,Rule.pick,Endpoint.lookup,here,small,
          older atX more,older atY more,older atI more,atI,atX,atY,flag,a,List.getElem?_range lx,List.getElem?_range ly]
      omega
  · have le : r.pick js.toArray < r.n+1 := by
      simp only [Rule.pick,List.getElem?_toArray,atX,Option.getD_some]
      split <;> omega
    simp [small,show z ≠ r.pick js.toArray by omega]

private theorem tail_iff (ok : Within ns js) (fit : ∀ r ∈ rules, r.Fits ns) (prior tail : List Nat) :
    Within (extras rules) tail ∧
      (∀ t ∈ tests (js.length+prior.length) rules, t.Agrees (js ++ (prior ++ tail))) ↔
    (∀ r ∈ rules, r.Agrees js) ∧ tail = rules.map (fun r => r.pick js.toArray) := by
  induction rules generalizing prior tail with
  | nil =>
    simp [extras,tests]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  | cons r rules ih =>
    obtain ⟨f,rest⟩ := List.forall_mem_cons.mp fit
    have step (k) : tests k (r::rules) =
        r.enable k :: gate r.n k r.x :: gate r.n k r.y :: tests (k+1) rules := by
      simp [tests,List.zipIdx_cons]
    rw [step]
    simp only [List.forall_mem_cons,List.map_cons]
    cases tail with
    | nil =>
      constructor
      · rintro ⟨h,_⟩; cases h
      · rintro ⟨_,h⟩; cases h
    | cons z tail =>
      have here : (js ++ (prior ++ z::tail))[js.length + prior.length]? = some z := by
        rw [← List.append_assoc,← List.length_append,List.getElem?_append_right (Nat.le_refl _)]
        simp
      have next := ih rest (prior ++ [z]) tail
      rw [List.length_append,List.length_singleton,← Nat.add_assoc,List.append_assoc,
        List.singleton_append] at next
      constructor
      · rintro ⟨within,a,b,c,others⟩
        cases within with
        | cons small after =>
          obtain ⟨good,eq⟩ := (local_iff ok f here).mp ⟨small,a,b,c⟩
          obtain ⟨later,same⟩ := next.mp ⟨after,others⟩
          exact ⟨⟨good,later⟩,by rw [eq,same]⟩
      · rintro ⟨⟨good,later⟩,eq⟩
        obtain ⟨pick,more⟩ := List.cons.inj eq
        obtain ⟨small,a,b,c⟩ := (local_iff ok f here).mpr ⟨good,pick⟩
        obtain ⟨after,others⟩ := next.mpr ⟨later,more⟩
        exact ⟨.cons small after,a,b,c,others⟩

private theorem prepared (hit : lower ns ls rules = some q) :
    (∀ l ∈ ls, l.Fits ns) ∧ (∀ r ∈ rules, r.Fits ns) ∧
    ∃ p, Partial.lower (ns ++ extras rules) (ls ++ tests ns.length rules) = some p ∧
      q = ⟨p.sizes,p.tests,fun js => p.lift (append rules js)⟩ := by
  simp [lower,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,links,rules,_,_,p,built,rfl⟩ := hit
  exact ⟨links,rules,p,built,rfl⟩

private theorem stage (fit : ∀ l ∈ ls, l.Fits ns) (good : ∀ r ∈ rules, r.Fits ns) :
    Partial.Valid (ns ++ extras rules) (ls ++ tests ns.length rules) full ↔
    Valid ns ls rules (full.take ns.length) ∧ append rules (full.take ns.length) = full := by
  have atRow {js : List Nat} (ok : Within ns js) (tail : List Nat) :
      Partial.Valid (ns ++ extras rules) (ls ++ tests ns.length rules) (js ++ tail) ↔
        Valid ns ls rules js ∧ tail = rules.map (fun r => r.pick js.toArray) := by
    have split : Within (ns ++ extras rules) (js ++ tail) ↔ Within (extras rules) tail := by
      refine ⟨fun h => ?_,ok.append⟩
      obtain ⟨x,y,eq,hx,hy⟩ := Within.append_iff.mp h
      have same := congrArg (List.drop ns.length) eq
      rw [← ok.length_eq,List.drop_left,ok.length_eq,← hx.length_eq,List.drop_left] at same
      rwa [same]
    have rest := tail_iff ok good [] tail
    simp only [List.length_nil,Nat.add_zero,List.nil_append,ok.length_eq] at rest
    have agree : (∀ l ∈ ls, l.Agrees (js ++ tail)) ↔ ∀ l ∈ ls, l.Agrees js :=
      forall_congr' fun l => forall_congr' fun h => links ok (fit l h) tail
    simp only [Partial.Valid,Valid,split,List.forall_mem_append,agree,ok,true_and]
    rw [and_left_comm,rest,and_assoc]
  constructor
  · intro ok
    obtain ⟨js,tail,rfl,h,_⟩ := Within.append_iff.mp ok.1
    obtain ⟨valid,rfl⟩ := (atRow h tail).mp ok
    rw [← h.length_eq,List.take_left]
    exact ⟨valid,rfl⟩
  · rintro ⟨valid,same⟩
    rw [← same]
    exact (atRow valid.1.1 _).mpr ⟨valid,rfl⟩

theorem lower_prefix (hit : lower ns ls rules = some q) :
    (q.lift js).take js.length = js := by
  obtain ⟨_,_,p,h,rfl⟩ := prepared hit
  obtain ⟨_,rfl⟩ := Partial.lowered h
  simp [Partial.reduce,append]

theorem lower_complete (hit : lower ns ls rules = some q) (ok : Valid ns ls rules js) :
    ChoiceRelation.Valid q.sizes q.tests (q.lift js) ∧ (q.lift js).take ns.length = js := by
  obtain ⟨fit,good,p,h,rfl⟩ := prepared hit
  have orig : (append rules js).take ns.length = js := by
    rw [←ok.1.1.length_eq]; simp [append]
  have step := (stage (full:=append rules js) fit good).mpr (by rw [orig]; exact ⟨ok,rfl⟩)
  refine ⟨(Partial.lower_complete h step).1,?_⟩
  rw [←ok.1.1.length_eq]; exact lower_prefix hit

theorem lower_exact (hit : lower ns ls rules = some q) :
    ChoiceRelation.Valid q.sizes q.tests full ↔
      Valid ns ls rules (full.take ns.length) ∧ q.lift (full.take ns.length) = full := by
  constructor
  · obtain ⟨fit,good,p,h,rfl⟩ := prepared hit
    intro ok
    obtain ⟨valid,eq⟩ := (Partial.lower_exact h).mp ok
    obtain ⟨old,same⟩ := (stage fit good).mp valid
    have len : ns.length ≤ (ns ++ extras rules).length := by simp
    rw [List.take_take,Nat.min_eq_left len] at old same
    exact ⟨old,by simp only [same,eq]⟩
  rintro ⟨ok,same⟩
  rw [←same]
  exact (lower_complete hit ok).1

theorem lower_budget (hit : lower ns ls rules = some q) :
    q.sizes.sum ≤ 4095 ∧ q.tests.length ≤ 16384 ∧
    (q.tests.map fun t => t.left.labels.length + t.right.labels.length).sum ≤ 3 * 16384 := by
  obtain ⟨_,_,_,placed,rfl⟩ := prepared hit
  have budget := Partial.lower_budget placed
  exact budget

#print axioms lower_budget

#print axioms lower_complete
#print axioms lower_exact
end No.ChoiceRelation.Switch
