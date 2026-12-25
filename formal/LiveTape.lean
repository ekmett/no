import AffineTape

/- Reverse the ordered row stream. Seed a column, cross the definition (if
   any), then move the contributions of retiring inputs into the answer.
   The mask specifies a set of addresses, independent of how the producer
   stores live weights or enumerates releases shared by several columns. -/
namespace No.LiveTape
open Wiring AffineTape
variable {F ι : Type} [Lean.Grind.Field F]

structure Action where
  defn : Option Def
  retire : Nat → Bool

-- The coefficient observer and concrete opening see the same
-- accumulated weights immediately before the input retirement.
def Action.transfer (r : Action) (b : Nat → F) (a : Form F) : Form F :=
  match r.defn with
  | none => a
  | some d => back b d a

def Action.apply (r : Action) (width : Nat) (b : Nat → F) (a : Form F) : Form F :=
  specialize width r.retire b (r.transfer b a)

-- An operation need not have its own evaluation point. In particular a
-- removed affine row contributes no seed but must propagate its users.
def sweep (width : Nat) (b : Nat → F) (s : ι → Source) (actions : ι → Action) (k : ι → F) :
    List ι → Form F
  | [] => ⟨0, fun _ => 0⟩
  | x :: xs => (actions x).apply width b (step (sweep width b s actions k xs) (s x) (k x))

-- Before reversing a row we may have weights for wires needed in its
-- prefix and for wires this row itself will discharge.
def Action.before (r : Action) (prior : Nat → Prop) (i : Nat) :=
  prior i ∨ r.retire i ∨ ∃ d, r.defn = some d ∧ d.z = i

def Releases (s : ι → Source) (actions : ι → Action) : List ι → (Nat → Prop) → Prop
  | [], _ => True
  | x :: xs, prior =>
    let next := (actions x).before prior
    (∀ i, s x = .wire i → next i) ∧
    (∀ d, (actions x).defn = some d → d.x ≠ d.z ∧ d.y ≠ d.z ∧ next d.x ∧ next d.y) ∧
    Releases s actions xs next

theorem released {s : ι → Source} {actions : ι → Action} {xs : List ι} {prior : Nat → Prop}
    (h : Releases s actions xs prior) (width : Nat) (k : ι → F)
    (w : Nat → F) (i : Nat) (hi : ¬prior i) :
    (sweep width w s actions k xs).coeff i = 0 := by
  induction xs generalizing prior with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨input, defn, tail⟩ := h
    simp only [sweep, Action.apply, Action.transfer, specialize]
    by_cases ret : (actions x).retire i
    · rw [if_pos ret]
    rw [if_neg ret]
    by_cases dest : ∃ d, (actions x).defn = some d ∧ d.z = i
    · obtain ⟨d, hd, rfl⟩ := dest
      rw [hd]
      exact cleared _ _ d (defn d hd).1 (defn d hd).2.1
    have absent : ¬(actions x).before prior i := by
      exact fun m => m.elim hi fun m => m.elim ret dest
    have none : s x ≠ .wire i := fun e => absent (input i e)
    have base : (step (sweep width w s actions k xs) (s x) (k x)).coeff i = 0 := by
      have zero := ih tail absent
      cases eq : s x <;> simp [step, bump, zero] <;> grind
    cases hd : (actions x).defn with
    | none => exact base
    | some d =>
      obtain ⟨_, _, dx, dy⟩ := defn d hd
      rw [unchanged _ _ d i (by grind) (by grind) (fun e => dest ⟨d,hd,e⟩)]
      exact base

-- The action may use a definition of the checked region and may retire
-- any boundary address. Release order is irrelevant to this value law.
def Action.Valid (r : Action) (ds : List Def) :=
  (∀ d, r.defn = some d → d ∈ ds) ∧ (∀ i, r.retire i → i ∉ ds.map Def.z)

theorem apply_eval {q width ds fixed} (e : Air.Encoding F q)
    (region : Region ds width fixed) (b : Values) (a : Form F)
    {r : Action} (valid : r.Valid ds) :
    eval width (e.cast ∘ replay ds b) (r.apply width (e.cast ∘ b) a) =
      eval width (e.cast ∘ replay ds b) a := by
  obtain ⟨agree, ok⟩ := (replay_iff region.order b _).mpr rfl
  unfold Action.apply Action.transfer
  rw [specialize_eval width r.retire (e.cast ∘ b) (e.cast ∘ replay ds b)
    (e.cast ∘ replay ds b) _ (fun i hi => congrArg e.cast (agree i (valid.2 i hi))) (by simp)]
  cases hd : r.defn with
  | none => rfl
  | some d =>
    have mem := valid.1 d hd
    apply back_eval e _ _ d _ (region.scope d mem) _ (ok d.gate (List.mem_map_of_mem mem))
    exact fun mul => congrArg e.cast (agree _ (region.retained _ (region.scales _ mem mul)))

private theorem value {a : Form F} (h : ∀ i, a.coeff i = 0) (width : Nat) (w : Nat → F) :
    eval width w a = a.bias := by
  have zero : dot w a.coeff width = 0 := by
    induction width with
    | zero => rfl
    | succ n ih => rw [dot, ih, h]; grind
  rw [eval, zero]
  grind

theorem sweep_eval {q width ds fixed} (e : Air.Encoding F q)
    (region : Region ds width fixed) (b : Values) (k : ι → F) (a : Form F)
    {s : ι → Source} {actions : ι → Action} {xs : List ι}
    (ok : ∀ x ∈ xs, inScope width (s x)) (valid : ∀ x ∈ xs, (actions x).Valid ds) :
    eval width (e.cast ∘ replay ds b) (pull s k xs a) =
      eval width (e.cast ∘ replay ds b) a +
      eval width (e.cast ∘ replay ds b) (sweep width (e.cast ∘ b) s actions k xs) := by
  induction xs generalizing a with
  | nil =>
    rw [sweep, value (a := ⟨0, fun _ => 0⟩) (by intro; rfl)]
    simp [pull] <;> grind
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at ok valid
    rw [show pull s k (x :: xs) a = pull s k xs (step a (s x) (k x)) from rfl,
      ih _ ok.2 valid.2, sweep, apply_eval e region b _ valid.1,
      eval_step _ _ _ ok.1, eval_step _ _ _ ok.1]
    grind

-- Arbitrary weights, repeated addresses and fixed sources. When starting
-- with no live wires, the accumulated scalar alone is the full answer.
theorem transpose {q width ds fixed} (e : Air.Encoding F q)
    (region : Region ds width fixed) (b : Values) (k : ι → F)
    {s : ι → Source} {actions : ι → Action} {xs : List ι}
    (ok : ∀ x ∈ xs, inScope width (s x)) (valid : ∀ x ∈ xs, (actions x).Valid ds)
    (done : Releases s actions xs (fun _ => False)) :
    (sweep width (e.cast ∘ b) s actions k xs).bias =
      eval width (e.cast ∘ replay ds b) (pull s k xs ⟨0, fun _ => 0⟩) := by
  rw [sweep_eval e region b k _ ok valid,
      value (a := ⟨0, fun _ => 0⟩) (by intro; rfl),
      value (fun i => released done width k (e.cast ∘ b) i id)]
  dsimp
  grind

theorem live_opening {q width ds fixed n} (e : Air.Encoding F q)
    (region : Region ds width fixed) (b : Values)
    {s : F → Source} {actions : F → Action} {xs : List F} {z : F} {p : F → F}
    (ok : ∀ x ∈ xs, inScope width (s x)) (valid : ∀ x ∈ xs, (actions x).Valid ds)
    (done : Releases s actions xs (fun _ => False))
    (positive : 0 < n) (nonzero : (Opening.count n : F) ≠ 0)
    (sep : xs.Nodup) (length : xs.length = n) (roots : ∀ x ∈ xs, x^n = 1)
    (away : z^n ≠ 1) (small : Polynomial.Degree (n-1) p)
    (rows : ∀ x ∈ xs, p x = Wiring.read (e.cast ∘ replay ds b) (s x)) :
    (sweep width (e.cast ∘ b) s actions (weight n z) xs).bias = p z := by
  rw [transpose e region b _ ok valid done]
  exact pull_opening ok positive nonzero sep length roots away small rows

#print axioms released
#print axioms sweep_eval
#print axioms transpose
#print axioms live_opening
end No.LiveTape
