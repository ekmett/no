import WireSumcheck
import PaddingMask

/- Honest-verifier observations of a prospective sumcheck with a
   separate random lane. Fix the public weights and all challenges.
   Commitments, opening proofs and the origin of the public total are
   outside this view. The verifier gets one combined terminal value. -/
namespace No.InterleavedView
open WireSumcheck Wiring
variable {F Ω : Type} [Lean.Grind.Field F] {d q : Nat}

-- The lane bit is the least significant address bit. It is folded
-- before any of the d original slot bits.
def lanes (M R : Vector F) (j : Nat) := if j%2 = 0 then M (j/2) else R (j/2)
def publicWeights (W : Vector F) := lanes W (fun _ => 0)

theorem fold (M R : Vector F) (x : F) :
    interpolate (lanes M R) x = fun i => (1-x)*M i + x*R i := by
  funext i
  simp only [interpolate,lanes,show 2*i%2 = 0 by omega,show (2*i+1)%2 = 1 by omega,
    show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega]
  simp <;> grind

theorem total (M R W : Vector F) (d : Nat) :
    dot (lanes M R) (publicWeights W) (2^(d+1)) = dot M W (2^d) := by
  rw [← endpoints,round,round,publicWeights,fold,fold,fold,fold]
  have zero (v : Vector F) (n : Nat) : dot v (fun _ => 0) n = 0 := by
    induction n <;> simp only [dot] <;> grind
  have left (v : Vector F) (i : Nat) (z : F) : (1-0)*v i + 0*z = v i := by grind
  have right (i : Nat) : (1-1)*W i + 1*0 = 0 := by grind
  simp only [left,right,zero]
  grind

private theorem linear (M R W : Vector F) (x : F) (k : Nat) :
    dot (interpolate (lanes M R) x) W k = (1-x)*dot M W k + x*dot R W k := by
  rw [fold]
  induction k with
  | zero => simp only [dot]; grind
  | succ k ih => simp only [dot,ih]; grind

def first (T S : F) (x : F) := (1-x)^2*T + x*(1-x)*S

-- Equality of functions, including at points the verifier never asks.
theorem polynomial (M R W : Vector F) (d : Nat) :
    honest (lanes M R) (publicWeights W) (d+1) [] =
      first (dot M W (2^d)) (dot R W (2^d)) := by
  funext x
  have weight (v : Vector F) (k) :
      dot v (interpolate (publicWeights W) x) k = (1-x)*dot v W k := by
    rw [publicWeights,fold]
    induction k with
    | zero => simp only [dot]; grind
    | succ k ih => simp only [dot,ih]; grind
  rw [honest,round,weight,linear,first]
  grind

-- All messages up to and including the last round. The last challenge
-- selects the terminal evaluation and has no further round polynomial.
def messages (prove : Prover F) (path : List F) :=
  (List.range path.length).map (fun j => prove (path.take j))

omit [Lean.Grind.Field F] in
private theorem messages_cons (prove : Prover F) (r : F) (xs : List F) :
    messages prove (r::xs) = prove [] :: messages (fun ys => prove (r::ys)) xs := by
  simp [messages,List.range_succ_eq_map,Function.comp_def]

abbrev Cells (F : Type) (d : Nat) := Fin (2^d) → F

def cells (M : Cells F d) : Vector F := fun i => if h : i < 2^d then M ⟨i,h⟩ else 0

def shift (M : Cells F d) (r : F) (R : Cells F d) : Cells F d :=
  fun i => (1-r)*M i + r*R i

def undo (M : Cells F d) (r : F) (U : Cells F d) : Cells F d :=
  fun i => (U i - (1-r)*M i)/r

theorem inverse (M : Cells F d) {r : F} (nz : r ≠ 0) :
    (∀ R, undo M r (shift M r R) = R) ∧ (∀ U, shift M r (undo M r U) = U) := by
  constructor <;> intro v <;> funext i <;> unfold shift undo <;> grind

private theorem folded (M R : Cells F d) (r : F) :
    cells (shift M r R) = interpolate (lanes (cells M) (cells R)) r := by
  rw [fold]
  funext i
  unfold cells shift
  split <;> grind

def view (M R : Cells F d) (W : Vector F) (r : F) (xs : List F) :=
  let v := lanes (cells M) (cells R)
  let prove := honest v (publicWeights W) (d+1)
  (dot (cells M) W (2^d), r::xs, messages prove (r::xs), evaluate v (r::xs))

-- Given the disclosed T and fresh uniform U, reconstruct the first
-- polynomial and run the actual honest strategy on the folded table.
def simulate (T : F) (W : Vector F) (r : F) (xs : List F) (U : Cells F d) :=
  let S := (dot (cells U) W (2^d) - (1-r)*T)/r
  let prove := honest (cells U) (interpolate (publicWeights W) r) d
  (T, r::xs, first T S :: messages prove xs, evaluate (cells U) xs)

theorem coupled (M R : Cells F d) (W : Vector F) {r : F} (nz : r ≠ 0) (xs : List F) :
    view M R W r xs = simulate (dot (cells M) W (2^d)) W r xs (shift M r R) := by
  have eq : (dot (cells (shift M r R)) W (2^d) - (1-r)*dot (cells M) W (2^d))/r =
      dot (cells R) W (2^d) := by
    rw [folded,linear]
    grind
  unfold view simulate
  dsimp only
  rw [messages_cons,polynomial,eq,folded]
  rfl

theorem uniform (M : Cells F d) (W : Vector F) {r : F} (nz : r ≠ 0)
    (xs : List F) (length : xs.length = d)
    (all : List (Cells F d)) (once : all.Nodup) (full : ∀ R, R ∈ all) :
    (all.map fun R => view M R W r xs).Perm
      (all.map (simulate (dot (cells M) W (2^d)) W r xs)) := by
  subst d
  obtain ⟨left,right⟩ := inverse M nz
  have perm := PaddingMask.Schedule.permute_coins all once full left right
  simpa only [List.map_map,Function.comp_def,coupled M _ W nz xs] using
    perm.map (simulate (dot (cells M) W (2^xs.length)) W r xs)

-- Verification is a separate, conditional game. The same two lanes
-- must be fixed before the initial round. Every terminal opening checks
-- only their combined evaluation. No nonzero condition restricts Draws.
def requests (W : Requests F) : Requests F := fun a b => publicWeights (W a b)

theorem sound (prior : Vector F → Vector F → Prop)
    (M R : Vector F) (fixed : prior M R) (W : Requests F)
    {correct reply : WireOpening.Reply F} {auth : WireSumcheck.Opening F}
    (dots : ∀ a b, dot M (W a b) (2^d) = combine a b correct)
    (binding : ∀ V S, prior V S → ∀ xs y, xs.length = d+1 → auth xs y →
      y = evaluate (lanes V S) xs)
    (wrong : reply ≠ correct)
    {s : List Ω} {path : Ω → List F} {out : Ω → Bool} {prove : Strategy F}
    (pos : 0 < q) (draws : Draws q (d+1+2) s path)
    (accept : ∀ ω ∈ s, out ω = true → Verify auth (requests W) reply prove (path ω)) :
    q * Distance.count s (fun ω => out ω = true) ≤ (1+2*(d+1)) * s.length := by
  apply reduction _ wrong (binding M R fixed) pos draws accept
  intro a b
  rw [requests,total,dots]

-- At zero the terminal evaluation can disclose the unmasked value.
theorem at_zero (M R : Vector F) (xs : List F) :
    evaluate (lanes M R) (0::xs) = evaluate M xs := by
  change evaluate (interpolate (lanes M R) 0) xs = _
  rw [fold]
  congr 1
  funext i
  grind

-- Charge a zero lane challenge on the original tapes, including the
-- two preceding batching draws. Refusing it needs no resampling.
open SingleRun

omit [Lean.Grind.Field F] in
private theorem reveal_bound {read : Ω → F} {next : List Ω → F → Prop}
    {s : List Ω} (tree : Reveal read next s) (event : Ω → Prop)
    (cost : ∀ h a, next h a → q * Distance.count h event ≤ h.length) :
    q * Distance.count s event ≤ s.length := by
  induction tree with
  | answer _ move => exact cost _ _ move
  | @split s l r perm _ _ left right =>
    have same : Distance.count s event = Distance.count (l ++ r) event := by
      rw [← Distance.filter_count,← Distance.filter_count]
      exact (perm.filter _).length_eq
    rw [same,Proximity.count_append,Nat.mul_add,perm.length_eq,List.length_append]
    exact Nat.add_le_add left right

omit [Lean.Grind.Field F] in
private theorem reveal_answer {read : Ω → F} {next : List Ω → F → Prop}
    {s : List Ω} (tree : Reveal read next s) {P : Ω → F → Prop}
    (holds : ∀ h a, next h a → ∀ ω ∈ h, P ω a) : ∀ ω ∈ s, P ω (read ω) := by
  induction tree with
  | answer same move =>
    intro ω h
    rw [same ω h]
    exact holds _ _ move ω h
  | split perm _ _ l r =>
    intro ω h
    exact (List.mem_append.mp (perm.mem_iff.mp h)).elim (l ω) (r ω)

private theorem first_zero {s : List Ω} {path : Ω → List F}
    (draws : Draws q (d+1) s path) :
    q * Distance.count s (fun ω => (path ω)[0]? = some 0) ≤ s.length := by
  obtain ⟨read,fresh,tree⟩ := draws
  apply Nat.le_trans _ (fresh 0)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  apply reveal_answer tree (P:=fun ω a => (path ω)[0]? = some 0 → a = 0)
  intro h a move ω mem zero
  rw [move.2.1 ω mem,List.getElem?_cons_zero] at zero
  exact Option.some.inj zero

theorem zero_challenge {s : List Ω} {path : Ω → List F}
    (draws : Draws q (d+1+2) s path) :
    q * Distance.count s (fun ω => (path ω)[2]? = some 0) ≤ s.length := by
  obtain ⟨_,_,tree⟩ := draws
  apply reveal_bound tree
  rintro h a ⟨_,_,_,_,next⟩
  apply reveal_bound next
  rintro t b ⟨_,_,tail⟩
  simpa only [List.getElem?_tail] using first_zero tail

#print axioms total
#print axioms polynomial
#print axioms inverse
#print axioms coupled
#print axioms uniform
#print axioms sound
#print axioms at_zero
#print axioms zero_challenge
end No.InterleavedView
