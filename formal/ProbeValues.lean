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

-- No available move and an unrepresentable result are different
-- outcomes. The latter terminates this probe without a conclusion.
inductive Derived where
  | wait
  | stop
  | value (i : Nat) (p : Plane)

def derive (h : Store) (e : Producer) : Derived :=
  match h.get e.x,h.get e.y with
  | some a,some b => match combine (signed e.op) a b with
    | none => .stop
    | some p => .value e.z p
  | some a,none =>
    if e.op = .mul then if scalar a = some 0 then .value e.z a else .wait
    else match h.get e.z with
      | none => .wait
      | some c => .value e.y (if e.op = .add then minus c a else minus a c)
  | none,some b =>
    if e.op = .mul then if scalar b = some 0 then .value e.z b else .wait
    else match h.get e.z with
      | none => .wait
      | some c => .value e.x (if e.op = .add then minus c b else plus b c)
  | none,none => .wait

theorem derive_ok {e} (ok : Represents v r h) (held : holds v e)
    (hit : derive h e = .value i f) : f.eval r.1 r.2 = v i := by
  unfold holds at held
  unfold derive at hit
  split at hit <;> try contradiction
  · next a b l u =>
    split at hit <;> try contradiction
    next eq =>
      cases hit
      rw [eval_combine eq,ok _ _ l,ok _ _ u,held]
  · next a l _ =>
    rw [←ok _ _ l] at held
    split at hit
    · split at hit <;> try contradiction
      next op zero =>
        cases hit
        rw [←held]
        simp [op,signed,SignedText.Op.eval,Plane.scalar_ok zero]
    next op =>
      split at hit <;> try contradiction
      next out =>
        cases hit
        cases mode : e.op <;>
          simp [mode,signed,SignedText.Op.eval,Plane.eval_minus,ok _ _ l,ok _ _ out] at held op ⊢ <;>
          omega
  · next b _ u =>
    rw [←ok _ _ u] at held
    split at hit
    · split at hit <;> try contradiction
      next op zero =>
        cases hit
        rw [←held]
        simp [op,signed,SignedText.Op.eval,Plane.scalar_ok zero]
    next op =>
      split at hit <;> try contradiction
      next out =>
        cases hit
        cases mode : e.op <;>
          simp [mode,signed,SignedText.Op.eval,Plane.eval_minus,Plane.eval_plus,
            ok _ _ u,ok _ _ out] at held op ⊢ <;> omega

#print axioms derive_ok
#print axioms Represents.read
end No.ZeroProbe
