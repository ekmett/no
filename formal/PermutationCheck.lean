import PermutationRows

/- Validate a proposed list of forward orders before encoding it.
   Every position refers to the original supply, including across
   repeated labels and nontrivial renamings. -/
namespace No.PermutationRelation
set_option autoImplicit false
open Permutation

variable {α : Type} [DecidableEq α] {r : Row α} {rs : List (Row α)}
  {j : List Nat} {js : List (List Nat)} {ts : List Observation}

def Row.allows (r : Row α) (j : List Nat) : Bool :=
  j.length == r.supply.length &&
  (r.pin.all (· == j)) &&
  let supply := r.supply.toArray
  decide (j.map (fun k => supply[k]?) = r.demand.map some) &&
  decide (j.Perm (List.range j.length))

theorem Row.allows_iff : r.allows j ↔ r.Allows j := by
  simp only [allows,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.getElem?_toArray,
    Allows,Assigned,matches_iff]
  have pins : r.pin.all (· == j) ↔ ∀ k, r.pin = some k → j = k := by
    cases r.pin <;> simp; exact eq_comm
  rw [pins]
  refine ⟨fun h => ⟨⟨h.2.1,by rw [← h.1.1]; exact h.2.2⟩,h.1.2⟩,?_⟩
  rintro ⟨⟨reads,perm⟩,pin⟩
  have len : j.length = r.supply.length := by simpa using perm.length_eq
  exact ⟨⟨len,pin⟩,reads,by rwa [len]⟩

def allowed : List (Row α) → List (List Nat) → Bool
  | [],[] => true
  | row::rows,x::xs => row.allows x && allowed rows xs
  | _,_ => false

theorem allowed_iff : allowed rs js ↔ Allowed rs js := by
  induction rs generalizing js with
  | nil =>
    cases js with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons => constructor <;> intro h <;> cases h
  | cons r rs ih =>
    cases js with
    | nil => constructor <;> intro h <;> cases h
    | cons =>
      rw [allowed,Bool.and_eq_true,Row.allows_iff,ih]
      exact ⟨fun h => .cons h.1 h.2,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩

private def renamed (labels order : List Nat) :=
  let slots := labels.toArray
  order.map fun k => slots[k]?

def agrees (orders : Array (List Nat)) (t : Observation) : Bool :=
  match orders[t.left.row]?, orders[t.right.row]? with
  | some x, some y => renamed t.left.labels x == renamed t.right.labels y
  | _,_ => false

theorem agrees_iff (t : Observation) : agrees js.toArray t ↔ t.Agrees js := by
  unfold agrees Observation.Agrees
  simp only [List.getElem?_toArray]
  cases js[t.left.row]? <;> cases js[t.right.row]? <;>
    simp [renamed,addresses]

def check (rs : List (Row α)) (ts : List Observation) (js : List (List Nat)) : Bool :=
  allowed rs js && ts.all (agrees js.toArray)

theorem check_iff : check rs ts js ↔ Valid rs ts js := by
  simp only [check,Valid,Bool.and_eq_true,List.all_eq_true,allowed_iff,agrees_iff]

#print axioms check_iff
end No.PermutationRelation
