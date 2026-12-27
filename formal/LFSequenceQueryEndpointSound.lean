import LFSequenceQueryEndpoint
import LFSequenceEndpointsSound

namespace No.LFSequencePlan.Endpoints
set_option autoImplicit false
open LFRelative (Entry)
open LFRelative.Sequence (Query)
open ChoiceRelation.Resolved (Comparison)
open Numerals (propagate schedule LowerAt Chain)
variable {ds : Array Entry} {start count slot n : Nat} {qs : List Query} {facts : Index}

-- The floor comes from public comparisons and one registered proof
-- branch. The branch need not be active in the answer ultimately read.
def QueryOrigin (ds : Array Entry) (start count : Nat) (qs : List Query)
    (slot lo : Nat) (g : Condition) (test : Option Comparison) :=
  (∃ steps, (slot,test) ∈ requests start (propagate ds start count qs)
    (Std.HashSet.ofList (qs.filterMap hole)) steps g) ∧
  ∃ i d l, Chain ds start count qs (schedule ds start count qs.toArray).1 i slot d ∧
    LowerAt qs i l ∧ lo = base (l+d) test

def Excluded (qs : List Query) (slot : Nat) (test : Option Comparison) (k : Nat) :=
  (∃ q ∈ qs, hole q = some (slot,k)) ∨ test = some (.unequal k)

theorem query_offered {tests : List Condition}
    (hit : (slot,n) ∈ queryOffers ds start count qs tests facts) :
    ∃ g ∈ tests, ∃ lo test, QueryOrigin ds start count qs slot lo g test ∧
      lo ≤ n ∧ n < 2^256 ∧ ¬facts[n]?.any (· < slot) ∧
      ∀ k, lo ≤ k → k < n → (∃ j, facts[k]? = some j ∧ j < slot) ∨ Excluded qs slot test k := by
  unfold queryOffers at hit
  obtain ⟨⟨i,test⟩,mem,ok⟩ := List.mem_filterMap.mp hit
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,gapHit,⟨small,_⟩,rfl,rfl⟩ := ok
  obtain ⟨g,inTests,requested⟩ := List.mem_flatMap.mp mem
  obtain ⟨le,miss,filled⟩ := skipped gapHit
  obtain ⟨x,d,l,path,low,floor⟩ := Numerals.lower_origin ds start count qs i
  refine ⟨g,inTests,_,test,⟨⟨_,requested⟩,x,d,l,path,low,congrArg (base · test) floor⟩,
    le,small,fun seen => miss (by simp [seen]),?_⟩
  intro k lt hi
  simpa [Option.any_eq_true,excluded,Excluded] using filled k lt hi

#print axioms query_offered
end No.LFSequencePlan.Endpoints
