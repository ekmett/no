import PermutationCheck
import PermutationTape

/- Input choices use the caller's forward order. The physical block
   runs in reverse, indexing each supply variable by the demand rank
   at which it is used. A pinned row needs only public literals. -/
namespace No.PermutationRelation
set_option autoImplicit false
open Permutation
open Record (Slots Binds)
open PermutationTape (Inside payload)

structure Slice extends PermutationTape.Block where
  wire : Nat → Nat

private def free (i : Nat) (b : PermutationTape.Block) : Slice :=
  ⟨⟨b.slots,b.gates,fun v => inverse (b.order v),fun xs => b.inputs (inverse xs)⟩,
    PermutationTape.address i⟩

private def weights (xs : List Nat) := (inverse xs).map (fun j => 2^j)

private def pinned (i : Nat) (xs : List Nat) : Slice :=
  ⟨⟨(weights xs).map some,[],fun _ => xs,fun _ => some []⟩,fun j => i+j⟩

variable {α : Type} [DecidableEq α] {r : Row α} {i : Nat} {b : Slice}
  {xs : List Nat} {v : Values}

def slice (i : Nat) (r : Row α) : Option Slice := do
  match r.pin with
  | none => return free i (← PermutationTape.build r.demand r.supply i)
  | some xs =>
    guard (r.supply.length ≤ 256 ∧ i + r.supply.length ≤ 4096)
    guard (r.allows xs)
    return pinned i xs

def Fixed (v : Values) (i : Nat) (slots : Slots) :=
  ∀ j k, slots[j]? = some (some k) → v (i+j) = k

def Powers (v : Values) (n : Nat) (wire : Nat → Nat) (xs : List Nat) :=
  ∀ j < n, v (wire j) = 2^((inverse xs)[j]?.getD 0)

private theorem branches (hit : slice i r = some b) :
    (r.pin = none ∧ ∃ p, PermutationTape.build r.demand r.supply i = some p ∧ b = free i p) ∨
    (∃ xs, r.pin = some xs ∧ r.supply.length ≤ 256 ∧ i + r.supply.length ≤ 4096 ∧
      r.Allows xs ∧ b = pinned i xs) := by
  cases e : r.pin with
  | none =>
    simp [slice,e,Option.bind_eq_some_iff] at hit
    exact .inl ⟨rfl,by simpa [eq_comm (a:=b)] using hit⟩
  | some xs =>
    simp [slice,e,guard,Option.bind_eq_some_iff,Row.allows_iff] at hit
    exact .inr ⟨xs,rfl,hit.1.1,hit.1.2,hit.2.1,hit.2.2.symm⟩

omit [DecidableEq α] in
private theorem pin_length (a : r.Allows xs) : xs.length = r.supply.length := by
  simpa using a.1.2.length_eq

theorem slice_sound (hit : slice i r = some b)
    (fixed : Fixed v i b.slots) (pass : Accept b.gates v) :
    r.Allows (b.order v) ∧ b.inputs (b.order v) = some (payload v i b.slots) ∧
      Powers v r.supply.length b.wire (b.order v) := by
  rcases branches hit with ⟨empty,p,built,rfl⟩ | ⟨xs,_,_,_,a,rfl⟩
  · have assigned := PermutationTape.sound built fixed pass
    refine ⟨⟨assigned.invert,by simp [empty]⟩,?_,?_⟩
    · simpa only [free,inverse_inverse assigned.2] using
        PermutationTape.canonical built fixed pass
    · intro j inside
      simp only [free,inverse_inverse assigned.2]
      exact PermutationTape.address_power built fixed pass inside
  refine ⟨a,?_,?_⟩
  · simp only [pinned,PermutationTape.public_payload]
  · intro j inside
    apply fixed
    have le : j < (inverse xs).length := by simpa [pin_length a]
    simp [pinned,weights,List.getElem?_eq_getElem le]

theorem slice_complete (hit : slice i r = some b) (a : r.Allows xs) :
    ∃ ws cells, b.inputs xs = some ws ∧ Binds b.slots ws cells ∧
      (∀ n ∈ cells, n < 2^256) ∧
      ∀ v, Compare.Stores v i cells → Accept b.gates v ∧ b.order v = xs := by
  rcases branches hit with ⟨_,p,built,rfl⟩ | ⟨ys,pin,small,_,_,rfl⟩
  · obtain ⟨ws,cells,enc,bind,small,ok⟩ := PermutationTape.complete built a.1.invert
    refine ⟨ws,cells,enc,bind,small,fun v held => ⟨(ok v held).1,?_⟩⟩
    simp only [free,(ok v held).2,inverse_inverse a.1.2]
  · cases a.2 ys pin
    refine ⟨[],weights xs,rfl,PermutationTape.public_bind _,?_,fun v _ => ⟨by simp [pinned,Accept],rfl⟩⟩
    intro x mem
    obtain ⟨j,member,rfl⟩ := List.mem_map.mp mem
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le
      (List.mem_range.mp ((inverse_perm a.1.2).subset member)) small)

theorem slice_limits (hit : slice i r = some b) :
    i + b.slots.length ≤ 4096 ∧ Inside i (i+b.slots.length) b.gates ∧
    ∀ j < r.supply.length, i ≤ b.wire j ∧ b.wire j < i+b.slots.length := by
  rcases branches hit with ⟨_,p,built,rfl⟩ | ⟨xs,_,_,limit,a,rfl⟩
  · exact ⟨(PermutationTape.limits built).1,PermutationTape.local_addresses (b:=p) built,
      fun _ short => PermutationTape.address_inside built short⟩
  simp [pinned,Inside,weights,pin_length a,limit]


def Row.WellFormed (r : Row α) :=
  r.supply.length ≤ 256 ∧
  match r.pin with
  | none => r.demand.Perm r.supply
  | some xs => r.Allows xs

def Row.cost (r : Row α) :=
  match r.pin with
  | none => PermutationTape.required r.demand r.supply
  | some _ => r.supply.length

theorem slice_iff :
    (slice i r).isSome ↔ r.WellFormed ∧ i + r.cost ≤ 4096 := by
  constructor
  · intro ok
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp ok
    rcases branches h with ⟨none,p,built,_⟩ | ⟨xs,pin,small,fits,a,_⟩
    · obtain ⟨perm,small,fits⟩ := PermutationTape.build_iff.mp
        (Option.isSome_iff_exists.mpr ⟨_,built⟩)
      simp only [Row.WellFormed,Row.cost,none]
      exact ⟨⟨small,perm⟩,fits⟩
    · simp only [Row.WellFormed,Row.cost,pin]
      exact ⟨⟨small,a⟩,fits⟩
  · rintro ⟨⟨small,valid⟩,fits⟩
    unfold Row.cost at fits
    cases e : r.pin with
    | none =>
      rw [e] at fits valid
      obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (PermutationTape.build_iff.mpr
        ⟨show r.demand.Perm r.supply from valid,small,show i + _ ≤ 4096 from fits⟩)
      simp [slice,e,h]
    | some xs =>
      rw [e] at fits valid
      have a : r.allows xs := Row.allows_iff.mpr valid
      have room : i + r.supply.length ≤ 4096 := fits
      simp [slice,e,guard,small,a,room]

theorem slice_cost (hit : slice i r = some b) :
    b.slots.length = r.cost ∧ b.slots.length ≤ 1 + 3*r.supply.length ∧
    b.gates.length ≤ 2*r.supply.length := by
  rcases branches hit with ⟨none,p,built,rfl⟩ | ⟨xs,pin,_,_,a,rfl⟩
  · simp only [free,Row.cost,none]
    exact ⟨PermutationTape.slots_eq built,PermutationTape.cost built⟩
  simp [pinned,weights,Row.cost,pin,pin_length a]
  omega

#print axioms slice_iff
#print axioms slice_cost
#print axioms slice_sound
#print axioms slice_complete
#print axioms slice_limits
end No.PermutationRelation
