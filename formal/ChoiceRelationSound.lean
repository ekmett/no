import ChoiceRelation
import ChoiceRowsSound

/- A non-injective endpoint is a partition of the original positions.
   Exactly one bin has total one, and its label is the selected key. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open UnitFlow (indices member bit_sum)
open ChoiceTape (Within)
open Compare (Stores)

variable {ns js : List Nat} {v : Values} {tests : List Observation}

theorem preflight_iff :
    preflight ns tests ↔ WellFormed ns tests ∧ ns.length ≤ 4095 ∧ tests.length ≤ 16384 ∧
      ns.sum ≤ 4095 ∧ budget ns tests ≤ 3 * 16384 := by
  simp only [preflight,WellFormed,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,List.getElem?_toArray,beq_iff_eq,Endpoint.Fits]
  exact ⟨fun ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ => ⟨⟨d,f⟩,a,b,c,e⟩,
    fun ⟨⟨d,f⟩,a,b,c,e⟩ => ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩⟩

theorem Observation.keys_iff (t : Observation) (k : Nat) :
    k ∈ t.keys ↔ k ∈ t.left.labels ∨ k ∈ t.right.labels := by
  rw [keys,List.mem_mergeSort,Grouped.mem]; simp

private theorem bucket (e : Endpoint) (k : Nat) {start : Nat}
    (address : (starts 1 ns)[e.row]? = some start) :
    e.buckets (starts 1 ns).toArray k = (indices e.labels k).map (start+·) := by
  simp [Endpoint.buckets,Grouped.lookup,indices,address,Function.comp_def]

private theorem before {e : Endpoint} (h : e.Fits ns) (k : Nat) :
    ∀ x ∈ e.buckets (starts 1 ns).toArray k, x < 1+ns.sum := by
  obtain ⟨start,hit,room⟩ := location h 1
  rw [bucket e k hit]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have lt := (List.getElem?_eq_some_iff.mp (member.mp hi)).choose
  omega

theorem prior (ok : WellFormed ns tests) :
    ∀ c ∈ clauses ns tests, Before (1+ns.sum) c := by
  intro c hc
  obtain ⟨t,ht,here⟩ := List.mem_flatMap.mp hc
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp here
  exact ⟨before (ok.2 t ht).1 k,before (ok.2 t ht).2 k⟩

private theorem selected {e : Endpoint} (h : e.Fits ns) (picks : Within ns js)
    (held : Stores v 1 (bits ns js)) :
    ∃ k ∈ e.labels, e.lookup js = some k ∧
      ∀ key, ((e.buckets (starts 1 ns).toArray key).map v).sum = if key = k then 1 else 0 := by
  obtain ⟨start,j,pos,read,inside,hot⟩ := active picks held h
  have chosen := List.getElem?_eq_getElem inside
  refine ⟨_,List.mem_of_getElem? chosen,by simp [Endpoint.lookup,read,chosen],?_⟩
  intro key
  have same : ((indices e.labels key).map (start+·)).map v =
      (indices e.labels key).map (UnitFlow.bit j) := by
    rw [List.map_map]
    apply List.map_congr_left
    exact fun _ hx => hot _ (List.getElem?_eq_some_iff.mp (member.mp hx)).choose
  rw [bucket _ _ pos,same,bit_sum _ (UnitFlow.distinct ..)]
  simp [member,chosen,eq_comm]

theorem observed (ok : WellFormed ns tests) (picks : Within ns js)
    (held : Stores v 1 (bits ns js)) :
    ((∀ c ∈ clauses ns tests, Same v c) ↔ Valid ns tests js) ∧
      ∀ c ∈ clauses ns tests, Small v c := by
  have one (t : Observation) (ht : t ∈ tests) :
      ((∀ c ∈ t.clauses (starts 1 ns).toArray, Same v c) ↔ t.Agrees js) ∧
      ∀ c ∈ t.clauses (starts 1 ns).toArray, Small v c := by
    obtain ⟨a,inA,left,l⟩ := selected (ok.2 t ht).1 picks held
    obtain ⟨b,_,right,r⟩ := selected (ok.2 t ht).2 picks held
    simp only [Observation.clauses,List.forall_mem_map,Same,Small,l,r,Observation.Agrees,left,right]
    constructor
    · constructor
      · intro agree
        have eq := agree a ((t.keys_iff a).mpr (.inl inA))
        by_cases h : a = b
        · exact ⟨b,congrArg some h,rfl⟩
        simp [h] at eq
      · rintro ⟨k,ha,hb⟩
        cases ha; cases hb; exact fun _ _ => rfl
    intro k _
    split <;> split <;> simp
  simp only [clauses,List.forall_mem_flatMap,Valid,picks,true_and]
  exact ⟨forall_congr' fun t => forall_congr' fun ht => (one t ht).1,fun t ht => (one t ht).2⟩

#print axioms preflight_iff
#print axioms prior
#print axioms observed
end No.ChoiceRelation
