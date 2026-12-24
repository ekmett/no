import Std

/- A projection of the live LF derivation onto linear resource operations.
   De Bruijn slots below count only linear binders. A read refers to one
   linear slot. Occurrences of unrestricted variables project to skip.
   Well-scoping, visibility of erased variables and typing are separate. -/
namespace No.Usage

inductive Flow where
  | skip
  | blocked
  | read (i : Nat)
  | seq (x y : Flow)
  | alt (x y : Flow)
  | bind (body : Flow)
  | erased (body : Flow)
  | many (body : Flow)

abbrev Env := List Bool

def units (r : Env) (i : Nat) : Nat :=
  if r[i]? = some true then 1 else 0

-- A false slot retains the variable's position for subsequent lookups.
def run : Flow → Env → Option Env
  | .skip, r => some r
  | .blocked, _ => none
  | .read i, r => if r[i]? = some true then some (r.set i false) else none
  | .seq x y, r => (run x r).bind (run y)
  | .alt x y, r => do
      let s ← run x r
      let t ← run y r
      if s = t then some s else none
  | .bind b, r => do
      match ← run b (true :: r) with
      | false :: s => return s
      | _ => none
  | .erased _, r => some r
  | .many b, r => if run b [] = some [] then some r else none

-- Independent meaning of one possible execution. Choose either branch
-- and count ordinary occurrences. Each unrestricted use may run the
-- argument afresh. Its internal binders still have to discharge.
abbrev Counts := Nat → Nat
inductive Path : Flow → Counts → Prop where
  | skip : Path .skip (fun _ => 0)
  | blocked : Path .blocked (fun _ => 0)
  | read : Path (.read i) (fun j => if j = i then 1 else 0)
  | seq : Path x a → Path y b → Path (.seq x y) (fun i => a i + b i)
  | left : Path x a → Path (.alt x y) a
  | right : Path y a → Path (.alt x y) a
  | bind : Path b a → Path (.bind b) (fun i => a (i+1))
  | erased : Path (.erased b) (fun _ => 0)
  | stop : Path (.many b) (fun _ => 0)
  | more : Path b a → Path (.many b) c → Path (.many b) (fun i => a i + c i)

theorem path_exists (f : Flow) : ∃ counts, Path f counts := by
  induction f with
  | skip => exact ⟨_, .skip⟩
  | blocked => exact ⟨_,.blocked⟩
  | read _ => exact ⟨_, .read⟩
  | erased => exact ⟨_, .erased⟩
  | many => exact ⟨_, .stop⟩
  | bind _ h =>
    obtain ⟨_, p⟩ := h
    exact ⟨_, .bind p⟩
  | alt _ _ h _ =>
    obtain ⟨_, p⟩ := h
    exact ⟨_, .left p⟩
  | seq _ _ x y =>
    obtain ⟨_, p⟩ := x
    obtain ⟨_, q⟩ := y
    exact ⟨_, .seq p q⟩

private theorem open_binder {b r s} (h : run (.bind b) r = some s) :
    run b (true :: r) = some (false :: s) := by
  obtain ⟨t, hb, eq⟩ := Option.bind_eq_some_iff.mp h
  cases t with
  | nil => contradiction
  | cons flag u =>
    cases flag with
    | true => contradiction
    | false =>
      change some u = some s at eq
      cases eq
      exact hb

theorem balance {f r s counts} (hs : run f r = some s) (p : Path f counts) :
    ∀ i, counts i + units s i = units r i := by
  induction p generalizing r s with
  | blocked => contradiction
  | skip | erased => simp [run] at hs; subst s; simp
  | @read i =>
    simp only [run] at hs
    split at hs
    · rename_i hit
      cases hs
      intro j
      by_cases eq : j = i
      · subst j; simp [units, List.getElem?_set, hit]
      · simp [units, eq, Ne.symm eq]
    · contradiction
  | seq _ _ x y =>
    obtain ⟨t, hx, hy⟩ := Option.bind_eq_some_iff.mp hs
    intro i
    rw [Nat.add_assoc, y hy i, x hx i]
  | left _ ih | right _ ih =>
    obtain ⟨t, hx, rest⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨u, hy, eq⟩ := Option.bind_eq_some_iff.mp rest
    simp at eq
    obtain ⟨rfl, rfl⟩ := eq
    first | exact ih hx | exact ih hy
  | bind _ ih => exact fun i => ih (open_binder hs) (i+1)
  | stop =>
    simp [run] at hs
    rw [hs.2]
    simp
  | more _ _ x xs =>
    have h := hs
    simp [run] at h
    intro i
    have zero := x h.1 i
    simp [units] at zero
    simpa only [zero, Nat.zero_add] using xs hs i

theorem binder_once {b r s counts} (h : run (.bind b) r = some s)
    (p : Path b counts) : counts 0 = 1 := by
  simpa [units] using balance (open_binder h) p 0

theorem agree {f r s a b} (h : run f r = some s) (p : Path f a) (q : Path f b) :
    a = b := by
  funext i
  exact Nat.add_right_cancel ((balance h p i).trans (balance h q i).symm)

open Flow
example : run (bind (alt (read 0) (read 0))) [] = some [] := by decide
example : run (bind (alt (read 0) skip)) [] = none := by decide
example : run (bind (seq (read 0) (read 0))) [] = none := by decide
example : run (bind (seq (read 0) (erased (read 0)))) [] = some [] := by decide
example : run (bind (erased (read 0))) [] = none := by decide
example : run (bind (many (read 0))) [] = none := by decide
example : run (many (bind (read 0))) [] = some [] := by decide

#print axioms path_exists
#print axioms balance
#print axioms binder_once
#print axioms agree
end No.Usage
