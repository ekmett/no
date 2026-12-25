import EliminatorUsage

/- A failed run on a proposed redex gives no permission to reuse its
   handler. Propagate successful runs through the surrounding frames,
   then use the verified run at the root to recover full equality. -/
namespace No.Usage
open Quantitative (arg)

theorem append_call {u w p} (h : run u = run (.seq w p)) (x) :
    run (.seq u x) = run (.seq w (.seq p x)) := by
  funext b
  rw [run,h]
  simp [run,Option.bind_assoc]

-- The next ordinary field is charged now, ahead of the accumulated
-- hypotheses. The two computations consume disjoint slots on success.
theorem replay_field {u w p} (h : run (.seq u w) = run p) (x) :
    run (.seq (.seq u x) w) = run (.seq p x) := by
  rw [append_call (w:=u) (p:=x) rfl,append_call h.symm]
  funext b
  rw [run,run,Eliminators.commute x w]

-- The original child is retained at zero. Its recursive call goes to
-- the end of the hypothesis list and pays the declared field grade.
theorem replay_child {u w p} (h : run (.seq u w) = run p) {child recursive}
    (same : run recursive = run child) (q) :
    run (.seq (.seq u (arg .zero child)) (.seq w (arg q recursive))) =
      run (.seq p (arg q child)) := by
  have charged : run (arg q recursive) = run (arg q child) := by
    cases q <;> funext b <;> simp [arg,run,same]
  rw [append_call h.symm]
  funext b
  change run (.seq (.seq u (.erased child)) (.seq w (arg q recursive))) b = _
  simp [run,charged]

def Simulates (x y : Flow) : Prop := ∀ {b r}, run x b = some r → run y b = some r

theorem Simulates.of_eq {x y} (eq : run y = run x) : Simulates x y := by
  intro b r ok
  rwa [eq]

theorem Simulates.refl (x : Flow) : Simulates x x := fun h => h

theorem Simulates.trans {x y z} (a : Simulates x y) (b : Simulates y z) : Simulates x z :=
  fun h => b (a h)

-- An additive pair admits the same residual on both paths. Projection
-- keeps one path, so only successful runs can be transported.
private theorem branches {x y b r} (ok : run (.alt x y) b = some r) :
    run x b = some r ∧ run y b = some r := by
  obtain ⟨s,left,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,right,eq⟩ := Option.bind_eq_some_iff.mp rest
  split at eq <;> simp_all

theorem Simulates.left (x y : Flow) : Simulates (.alt x y) x :=
  fun ok => (branches ok).1

theorem Simulates.right (x y : Flow) : Simulates (.alt x y) y :=
  fun ok => (branches ok).2

-- The function has already been checked. Retain its charge and
-- preserve the argument's run at the grade selected by that function.
theorem Simulates.argument {x y : Flow} (step : Simulates x y) (q : Kernel.Grade) (f : Flow) :
    Simulates (.seq f (arg q x)) (.seq f (arg q y)) := by
  intro b r ok
  obtain ⟨mid,left,right⟩ := Option.bind_eq_some_iff.mp ok
  refine Option.bind_eq_some_iff.mpr ⟨mid,left,?_⟩
  cases q with
  | zero => exact right
  | one => exact step right
  | many =>
    simp [arg,run] at right ⊢
    exact ⟨step right.1,right.2⟩

-- The untouched sibling gets exactly the same input budget.
theorem Simulates.after {x y} (h : Simulates x y) (tail) :
    Simulates (.seq x tail) (.seq y tail) := by
  intro b r ok
  obtain ⟨mid,left,right⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨mid,h left,right⟩

theorem Simulates.scope {x y} (h : Simulates x y) (q) :
    Simulates (Quantitative.scope q x) (Quantitative.scope q y) := by
  cases q with
  | one =>
    intro b r ok
    change run (.bind y) b = some r
    rw [run,h (open_binder ok)]
    rfl
  | _ => exact h

-- A reusable handler has no external reads. It can still use its own
-- bound variables, and those scopes have already been checked.
theorem reusable {h : Flow} (ok : run h [] = some []) : run h = run .skip :=
  ((Footprint.exhausts 0 _).mp ok).run_eq ((Footprint.exhausts 0 _).mp rfl)

-- The original unrestricted application supplies the reuse premise
-- even at a constructor with no recursive children.
theorem Simulates.algebra {x y fields h}
    (source : run x = run (.seq fields (.many h)))
    (finish : run h [] = some [] → run y = run x) : Simulates x y := by
  intro b r accepted
  have live := accepted
  rw [source,run] at live
  obtain ⟨_,_,checked⟩ := Option.bind_eq_some_iff.mp live
  simp [run] at checked
  exact of_eq (finish checked.1) accepted

-- One shared successful run fixes the entire footprint, even for a
-- starting budget that contains already spent linear slots.
theorem Simulates.run_eq {x y b r} (h : Simulates x y) (used : run x b = some r) :
    run y = run x := by
  obtain ⟨xs,left,_⟩ := Footprint.extract used
  obtain ⟨ys,right,_⟩ := Footprint.extract (h used)
  have same : ys = xs := by
    funext i
    have l := balance used left.path i
    have r := balance (h used) right.path i
    omega
  exact (same ▸ right : Footprint.Uses y xs).run_eq left

-- At a leaf, removing an unrestricted call can expose a handler
-- that would spend a caller slot. The verified run in run_eq matters.
example :
    let leaf := (1,Explicit.Raw.atom 0)
    let before := Eliminators.redexFlow .induction leaf (fun _ => .skip) (.read 0)
    let after := Eliminators.reductFlow .induction 0 leaf (fun _ => .skip) (.read 0)
    Simulates before after ∧ run before [true] = none ∧ run after [true] = some [false] :=
  ⟨fun ok => Eliminators.preserve_usage _ ok,rfl,rfl⟩

#print axioms append_call
#print axioms replay_field
#print axioms replay_child
#print axioms Simulates.argument
#print axioms Simulates.left
#print axioms Simulates.right
#print axioms Simulates.after
#print axioms Simulates.scope
#print axioms reusable
#print axioms Simulates.algebra
#print axioms Simulates.run_eq
end No.Usage
