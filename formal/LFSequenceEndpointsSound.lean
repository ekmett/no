import LFSequenceEndpoints
import LFSequencePropagationSound

namespace No.LFSequencePlan.Endpoints
set_option autoImplicit false
open LFRelative (Entry)
open LFRelative.Sequence (Check Query)
open Explicit (Raw)
open Numerals (NaturalSlot propagate schedule LowerAt Chain)
variable {ds : Array Entry} {start count slot n : Nat} {cs : List Check} {facts : Index}

-- Keep both exact operand positions and the proof written in the source.
def Edge (ds : Array Entry) (start count : Nat) (c : Check) (a b : Nat) :=
  c.term = .decide ∧ c.goal = .app (.app .lt (.atom (a+3))) (.atom (b+3)) ∧
  c.stop ≤ ds.size ∧ a < c.stop ∧ b < c.stop ∧
  NaturalSlot ds start count a ∧ NaturalSlot ds start count b

private theorem active {q : Query} {c : Check}
    (got : compareAt ds start count c = some q) (mem : slot ∈ ends q) :
    ∃ a b, Edge ds start count c a b ∧ a ≠ b ∧ (slot = a ∨ slot = b) := by
  unfold ends at mem
  split at mem <;> try contradiction
  rename_i a b head
  split at mem <;> try contradiction
  rename_i diff
  have same : c.goal = q.goal := by
    simp [compareAt,guard,Option.bind_eq_some_iff] at got
    split at got
    case h_2 => cases got.2
    simp [Option.bind_eq_some_iff] at got
    obtain ⟨_,_,rfl⟩ := got.2
    rfl
  have eq := same.trans head
  simp [compareAt,eq,guard,operand,Numerals.endpoint,Option.any_eq_true,
    Option.bind_eq_some_iff] at got
  refine ⟨a,b,?_,diff,by simpa using mem⟩
  simp only [Edge,NaturalSlot]
  grind

theorem skipped {taken : Nat → Bool} {lo steps : Nat} (hit : first taken lo steps = some n) :
    lo ≤ n ∧ ¬taken n ∧ ∀ k, lo ≤ k → k < n → taken k := by
  induction steps generalizing lo with
  | zero => contradiction
  | succ steps ih =>
    rw [first] at hit
    split at hit
    · rename_i known
      obtain ⟨le,miss,prior⟩ := ih hit
      refine ⟨by omega,miss,?_⟩
      intro k low high
      by_cases eq : k = lo
      · subst k; exact known
      exact prior k (by omega) high
    · cases hit
      exact ⟨Nat.le_refl _,by assumption,by intros; omega⟩

-- Every propagated step is drawn from actual mandatory decisions.
-- The floor is either zero or a strict literal bound advanced by the
-- number of strict edges on its path.
def Origin (ds : Array Entry) (start count : Nat) (cs : List Check)
    (slot lo : Nat) :=
  let qs := cs.filterMap (compareAt ds start count)
  (∃ c ∈ cs, ∃ a b, Edge ds start count c a b ∧ a ≠ b ∧ (slot = a ∨ slot = b)) ∧
  ∃ i d l, Chain ds start count qs (schedule ds start count qs.toArray).1 i slot d ∧
    LowerAt qs i l ∧ lo = l+d

theorem offered (hit : (slot,n) ∈ offers ds start count cs facts) :
    ∃ lo, Origin ds start count cs slot lo ∧ lo ≤ n ∧ n < 2^256 ∧
      ¬facts[n]?.any (· < slot) ∧
      ∀ k, lo ≤ k → k < n → ∃ j, facts[k]? = some j ∧ j < slot := by
  unfold offers at hit
  obtain ⟨i,_,mem⟩ := List.mem_filterMap.mp hit
  simp [guard,Option.bind_eq_some_iff] at mem
  obtain ⟨involved,_,gapHit,⟨small,_⟩,rfl,rfl⟩ := mem
  unfold gap at gapHit
  obtain ⟨le,miss,filled⟩ := skipped gapHit
  simp only [Option.any_eq_true,decide_eq_true_eq] at filled
  refine ⟨_,⟨?_,Numerals.lower_origin ..⟩,le,small,miss,filled⟩
  obtain ⟨q,c,has,got,endpoint⟩ := involved
  exact ⟨c,has,active got endpoint⟩

-- Both positions must be visible natural bindings. A later declaration,
-- a fixed assumption, or a reference beyond the checked prefix cannot
-- stand in for the decision. Its endpoints are independent of evidence.
#guard Id.run do
  let rows : Array Entry := #[⟨"n",.nat,[]⟩,⟨"m",.nat,[]⟩,⟨"k",.nat,[]⟩]
  let edge := fun a b => (⟨3,.decide,.app (.app .lt (.atom (3+a))) (.atom (3+b))⟩ : Check)
  let e := edge 0 1
  let known : Index := (∅ : Index) |>.insert 1 2
  return offers rows 0 3 [e,edge 1 2] {} == [(0,0),(1,1),(2,2)] &&
    offers rows 0 2 [e] known == [(0,0),(1,1)] &&
    (offers rows 0 1 [e] {}).isEmpty &&
    (offers rows 0 2 [{e with stop := 1}] {}).isEmpty &&
    (offers rows 0 2 [{e with term := .atom 5}] {}).isEmpty

#print axioms offered
end No.LFSequencePlan.Endpoints
