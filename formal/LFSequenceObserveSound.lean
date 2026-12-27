import LFSequenceObserve
import LFSequenceScalarSound

namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Prefix Forward)
open LFRelative.Conversion (indexHead)

variable {start count input n id : Nat} {goal actual t : Raw} {xs ys : List Sample} {env : Prefix}

private def Sized (count : Nat) (xs : List Sample) :=
  ∀ z ∈ xs, z.row < count ∧ z.input < 2^256 ∧ z.expected < 2^256

private def Met (env : Prefix) (start : Nat) (xs : List Sample) :=
  ∀ z ∈ xs, Forward env (.app (.atom (start+3+z.row)) (.num z.input)) (.num z.expected)

-- The caller already paid for both spines. Each differing position
-- uses its own observation, including repeated uses of the same row.
private theorem observed (hit : observeFrom start count goal actual ys = some xs)
    (prior : Sized count ys) :
    Sized count xs ∧ (Met env start xs → Forward env goal actual ∧ Met env start ys) := by
  induction goal,actual,ys using observeFrom.induct start with
  | case1 i j ys same =>
    rw [observeFrom,if_pos same] at hit
    cases hit
    rw [same.1]
    exact ⟨prior,fun ok => ⟨.refl,ok⟩⟩
  | case2 i j ys diff => simp [observeFrom,diff] at hit
  | case3 f i g j ys ih | case4 f i g j ys ih =>
    simp [observeFrom,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨⟨rfl,_⟩,next⟩ := hit
    obtain ⟨size,read⟩ := ih next prior
    exact ⟨size,fun ok => ⟨.app (read ok).1 .refl,(read ok).2⟩⟩
  | case5 f i m g n ys ih =>
    simp [observeFrom,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨⟨lo,hi,a,b⟩,next⟩ := hit
    obtain ⟨size,read⟩ := ih next (List.forall_mem_cons.mpr ⟨⟨by dsimp; omega,a,b⟩,prior⟩)
    refine ⟨size,?_⟩
    intro ok
    obtain ⟨head,tail⟩ := read ok
    obtain ⟨arg,more⟩ := List.forall_mem_cons.mp tail
    dsimp only at arg
    rw [Nat.add_sub_of_le lo] at arg
    exact ⟨.app head arg,more⟩
  | case6 t x ys a b c d =>
    rw [observeFrom.eq_5 _ _ _ _ _ a b c d] at hit
    contradiction

theorem observe_bounds (hit : observe start count goal actual = some xs) :
    ∀ z ∈ xs, z.row < count ∧ z.input < 2^256 ∧ z.expected < 2^256 :=
  (observed (env:=emptyScalar.env) (ys:=[]) hit (by simp [Sized])).1

theorem observe_ok (hit : observe start count goal actual = some xs)
    (met : ∀ z ∈ xs,
      Forward env (.app (.atom (start+3+z.row)) (.num z.input)) (.num z.expected)) :
    EventText.Join env goal actual :=
  ⟨actual,((observed (ys:=[]) hit (by simp [Sized])).2 met).1,.refl⟩

-- Evaluation in the empty prefix cannot use any global, eliminator
-- or quotient rule. The same reduction therefore works after installing
-- the actual earlier definitions.
private theorem closedPath {u : Raw} (path : Forward emptyScalar.env t u) :
    Forward env t u := by
  induction path with
  | delta | data | quotient => contradiction
  | refl => exact .refl
  | beta => exact .beta
  | left => exact .left
  | right => exact .right
  | inl => exact .inl
  | inr => exact .inr
  | openCounter => exact .openCounter
  | involution => exact .involution
  | add => exact .add
  | mul => exact .mul
  | lam _ a => exact .lam a
  | neg _ a => exact .neg a
  | proj _ a => exact .proj a
  | inj _ a => exact .inj a
  | trans _ _ a b => exact .trans a b
  | pi _ _ a b => exact .pi a b
  | app _ _ a b => exact .app a b
  | ann _ _ a b => exact .ann a b
  | pair _ _ a b => exact .pair a b
  | both _ _ a b => exact .both a b
  | cut _ _ a b => exact .cut a b
  | counter _ _ a b => exact .counter a b
  | unpack _ _ a b => exact .unpack a b
  | cases _ _ _ a b c => exact .cases a b c

theorem observedKey_checked (h : observedKey t input = n+1) :
    input < 2^256 ∧ n < 2^256 ∧
    ∃ left, (indexHead emptyScalar rfl (.app t (.num input)) observationGrant).map
      Subtype.val = some (.num n,left) := by
  simp only [observedKey,Id.run,pure] at h
  split at h <;> try contradiction
  rename_i valid
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i fuel paid hit bounded
  cases h
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1,bounded,fuel,
    Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩⟩

theorem observedKey_ok (h : observedKey t input = n+1) (binding : env.body id = some t) :
    Forward env (.app (.atom id) (.num input)) (.num n) := by
  obtain ⟨_,_,_,hit⟩ := observedKey_checked h
  exact .trans (.app (.delta binding) .refl) (closedPath (LFRelative.Conversion.indexHead_ok hit).1)

-- State the requested value on the actual one-argument LF reduct.
-- This relation is used only in proofs, never to compute a label.
def Scalar.Applied (t : Raw) (input n : Nat) : Prop :=
  match t with
  | .lam body =>
    match Eliminators.instantiate [.num input] 0 body with
    | .num k => n = k
    | .app (.app .add (.num a)) (.num b) => n = a+b
    | .app (.app .mul (.num a)) (.num b) => n = a*b
    | _ => False
  | _ => False

-- The actual metered evaluator reaches every supported bounded
-- result. For a binary operation the last scan spends the last unit.
theorem observationGrant_complete (ok : Scalar.accepts goal t) (applied : Scalar.Applied t input n)
    (arg : input < 2^256) (small : n < 2^256) :
    ∃ left, (indexHead emptyScalar rfl (.app t (.num input)) observationGrant).map
      Subtype.val = some (.num n,left) := by
  have shape := Scalar.shape_of_accepts ok
  unfold indexHead
  unfold Scalar.accepts at shape
  split at shape <;> try contradiction
  · simp [Scalar.Applied,Eliminators.instantiate,Eliminators.read] at applied
    subst n
    refine ⟨47,?_⟩
    apply indexHead.beta (k:=59) (out:=.num input) (m:=49)
    · rfl
    · rfl
    intro le path
    apply indexHead.number
    rfl
  · rename_i k _
    simp [Scalar.Applied,Eliminators.instantiate] at applied
    subst n
    refine ⟨47,?_⟩
    apply indexHead.beta (k:=59) (out:=.num k) (m:=49)
    · rfl
    · rfl
    intro le path
    apply indexHead.number
    rfl
  all_goals
    -- Repeating the variable still uses a five-node body. Both
    -- occurrences receive the one supplied numeral at substitution.
    obtain ⟨_,fields⟩ := of_decide_eq_true shape
    first
    | (obtain ⟨kind,bounded⟩ := fields; rcases kind with rfl|rfl)
    | (rcases fields with rfl|rfl)
    all_goals
      simp [Scalar.Applied,Eliminators.instantiate,Eliminators.read] at applied
      subst n
      refine ⟨0,?_⟩
      apply indexHead.beta (k:=51) (m:=13) (out:=Eliminators.instantiate [.num input] 0 _)
      · rfl
      · rfl
      intro le path
      apply indexHead.op (k:=2)
      · rfl
      · first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
      · exact ⟨by assumption,by assumption,small⟩
      · rfl

theorem observedKey_complete (ok : Scalar.accepts goal t) (applied : Scalar.Applied t input n)
    (arg : input < 2^256) (small : n < 2^256) : observedKey t input = n+1 := by
  obtain ⟨left,hit⟩ := observationGrant_complete ok applied arg small
  obtain ⟨⟨_,proof⟩,seen,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  simp [observedKey,arg,Scalar.shape_of_accepts ok,seen,small]

-- Multiple requests keep source order, even when the same function
-- is applied to different inputs. Only the earlier window is visible.
#guard Id.run do
  let use := fun i n => Raw.app (.atom i) (.num n)
  let pair := fun x y => Raw.app (.app (.atom 3) x) y
  let actual := pair (.num 5) (.num 0)
  return observe 4 2 (pair (use 8 1) (use 8 2)) actual == some [⟨1,1,5⟩,⟨1,2,0⟩] &&
    (observe 4 2 (pair (use 6 1) (use 8 2)) actual).isNone &&
    (observe 4 2 (pair (use 7 1) (use 9 2)) actual).isNone &&
    (observe 4 2 (pair (use 7 (2^256)) (.num 0)) actual).isNone

#guard Id.run do
  let timesZero := Raw.lam (.app (.app .mul (.var 0)) (.num 0))
  let plusOne := Raw.lam (.app (.app .add (.num 1)) (.var 0))
  return observedKey timesZero 1 == 1 && observedKey (.lam (.num 0)) 1 == 1 &&
    observedKey plusOne (2^256-2) == 2^256 && observedKey plusOne (2^256-1) == 0 &&
    observedKey timesZero (2^256) == 0 && observedKey (.lam (.var 1)) 0 == 0

#guard Id.run do
  let twice := Raw.lam (.app (.app .add (.var 0)) (.var 0))
  let square := Raw.lam (.app (.app .mul (.var 0)) (.var 0))
  return observedKey twice 3 == 7 && observedKey square 3 == 10 &&
    observedKey square (2^128) == 0 && !Scalar.accepts (.pi .one .nat .nat) twice

#print axioms observe_bounds
#print axioms observe_ok
#print axioms observedKey_checked
#print axioms observedKey_ok
#print axioms observationGrant_complete
#print axioms observedKey_complete
end No.LFSequencePlan
