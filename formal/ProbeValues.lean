import DirectedBounds
import ProbePlane

/- Original arithmetic is evaluated under a hypothesis about the
   remaining pivot and input. A fully known polynomial can propagate
   even while neither of its parameters has a numeric value. -/
namespace No.ZeroProbe
open Separator (Producer)
open AffineView (Assignment)
open DirectedBounds (holds signed)
open Plane (constant scalar plus minus combine eval_combine)

abbrev Heap := Std.HashMap Nat Int

def Agrees (v : Assignment) (h : Heap) :=
  ∀ (i : Nat) (x : Int), h[i]? = some x → v i = x

-- Share the immutable literals across probes. The temporary values
-- belong to this hypothesis alone.
structure Store where
  pins : Heap
  localValues : Std.HashMap Nat Plane := ∅

def Store.get (h : Store) (i : Nat) :=
  match h.pins[i]? with
  | some z => some (constant z)
  | none => h.localValues[i]?

def Store.put (h : Store) (i : Nat) (p : Plane) :=
  {h with localValues := h.localValues.insert i p}

abbrev Parameters := Int × Int

def Represents (v : Assignment) (r : Parameters) (h : Store) :=
  ∀ i p, h.get i = some p → p.eval r.1 r.2 = v i

variable {v : Assignment} {r : Parameters} {h : Store} {i : Nat} {f : Plane}

theorem initial {pins} (agree : Agrees v pins) (r) :
    Represents v r {pins := pins} := by
  intro j p hit
  simp only [Store.get] at hit
  split at hit
  · next eq => cases hit; exact (Plane.eval_constant ..).trans (agree _ _ eq).symm
  · simp at hit

theorem Represents.write (ok : Represents v r h) (eq : f.eval r.1 r.2 = v i) :
    Represents v r (h.put i f) := by
  intro j q hit
  cases fixed : h.pins[j]? with
  | some z =>
    apply ok j q
    simpa [Store.put,Store.get,fixed] using hit
  | none =>
    simp only [Store.get,Store.put,fixed,Std.HashMap.getElem?_insert] at hit
    split at hit
    · next same => cases hit; exact (beq_iff_eq.mp same) ▸ eq
    · exact ok j q (by simp [Store.get,fixed,hit])

def Store.read (h : Store) (i : Nat) := (h.get i).bind scalar

theorem Represents.read (ok : Represents v r h) {z} (hit : h.read i = some z) :
    v i = z := by
  obtain ⟨p,get,eq⟩ := Option.bind_eq_some_iff.mp hit
  exact (ok _ _ get).symm.trans (Plane.scalar_ok eq r.1 r.2)

-- Waiting leaves the other occurrences live. Stopping discards
-- this probe. Only a contradiction can refute the hypothesis.
inductive Derived where
  | wait
  | stop
  | conflict
  | value (i : Nat) (p : Plane)

def Derived.sound (v : Assignment) (r : Parameters) : Derived → Prop
  | .wait | .stop => True
  | .conflict => False
  | .value i p => p.eval r.1 r.2 = v i

-- For either sign of the factor the remainder tests existence and
-- the quotient determines the unique missing integer.
theorem product_iff {d : Int} (nonzero : d ≠ 0) (x n : Int) :
    d*x = n ↔ n%d = 0 ∧ n/d = x := by
  constructor
  · rintro rfl
    exact ⟨Int.mul_emod_right ..,Int.mul_ediv_cancel_left _ nonzero⟩
  · rintro ⟨rem,rfl⟩
    exact Int.mul_ediv_cancel_of_emod_eq_zero rem

-- Only a constant plane is a scalar. A zero factor fixes the product
-- without reading it or supplying a value for the missing input.
def product (h : Store) (limit factor target output : Nat) : Derived :=
  match h.read factor with
  | none => .wait
  | some d =>
    if d = 0 then .value output (constant 0) else
    match h.read output with
    | none => .wait
    | some n =>
      if d.natAbs ≤ limit ∧ n.natAbs ≤ limit then
        if n%d = 0 then .value target (constant (n/d)) else .conflict
      else .stop

theorem product_ok {factor target output limit}
    (ok : Represents v r h) (eq : v factor * v target = v output) :
    (product h limit factor target output).sound v r := by
  unfold product
  split
  · trivial
  next d read =>
    rw [ok.read read] at eq
    split
    · next zero =>
      simp [Derived.sound,Plane.eval_constant,←eq,zero]
    next nz =>
      split
      · trivial
      next n seen =>
        rw [ok.read seen] at eq
        obtain ⟨rem,quot⟩ := (product_iff nz ..).mp eq
        split
        · exact (Plane.eval_constant ..).trans quot
        · trivial

def derive (h : Store) (e : Producer) (limit : Nat) : Derived :=
  match h.get e.x,h.get e.y with
  | some a,some b => match combine (signed e.op) a b with
    | none => .stop
    | some p => .value e.z p
  | some a,none =>
    if e.op = .mul then product h limit e.x e.y e.z
    else match h.get e.z with
      | none => .wait
      | some c => .value e.y (if e.op = .add then minus c a else minus a c)
  | none,some b =>
    if e.op = .mul then product h limit e.y e.x e.z
    else match h.get e.z with
      | none => .wait
      | some c => .value e.x (if e.op = .add then minus c b else plus b c)
  | none,none => .wait

theorem derive_ok {e limit} (ok : Represents v r h) (held : holds v e) :
    (derive h e limit).sound v r := by
  unfold holds at held
  unfold derive
  split
  · next a b l u =>
    split
    · trivial
    next p eq =>
      simp only [Derived.sound,eval_combine eq,ok _ _ l,ok _ _ u,held]
  · next a l _ =>
    split
    · next mul => exact product_ok ok (by simpa [mul,signed,SignedText.Op.eval] using held)
    next op =>
      split
      · trivial
      next c out =>
        cases mode : e.op <;>
          simp [Derived.sound,mode,signed,SignedText.Op.eval,Plane.eval_minus,ok _ _ l,
            ok _ _ out] at held op ⊢ <;> omega
  · next b _ u =>
    split
    · next mul =>
      exact product_ok ok (by simpa [mul,signed,SignedText.Op.eval,Int.mul_comm] using held)
    next op =>
      split
      · trivial
      next c out =>
        cases mode : e.op <;>
          simp [Derived.sound,mode,signed,SignedText.Op.eval,Plane.eval_minus,Plane.eval_plus,
            ok _ _ u,ok _ _ out] at held op ⊢ <;> omega
  · trivial

-- T+3 has odd constant term, but 2*x = T+3 admits integer
-- solutions. A symbolic factor with zero constant term can be nonzero.
#guard Id.run do
  let h : Store := {pins := ∅}
  let line (n : Int) : Plane := ⟨SpanRows.constant 0,⟨1,0,n⟩⟩
  let ask (a c : Plane) := product ((h.put 0 a).put 2 c) 8 0 1 2
  let .wait := ask (constant 2) (line 3) | return false
  let .wait := ask (line 0) (constant 3) | return false
  let .wait := product (h.put 0 (constant 2)) 8 0 1 2 | return false
  let .stop := ask (constant 9) (constant 1) | return false
  let .value 2 z := ask (constant 0) (constant 0) | return false
  let .value 1 y := ask (constant (-2)) (constant 0) | return false
  return z.scalar == some 0 && y.scalar == some 0

#print axioms product_iff
#print axioms product_ok
#print axioms derive_ok
#print axioms Represents.read
end No.ZeroProbe
