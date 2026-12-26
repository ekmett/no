import EarlyMasked
import PaddingMask

/- Free rows hide a bounded sequence of four-point column readings.
   All coins are independent and uniform in the evaluation field. The
   questioner gets only those readings and fixed public information.
   There are no FRI layers, commitments, hashes or openings in this view. -/
namespace No.EarlyView
open EarlyRows EarlyMasked EarlyGeometry Polynomial
variable {A F : Type} [Lean.Grind.Field F]

-- Interpolate a function on an ordered list. A repeated point needs
-- no division, since the value prescribed there is already correct.
private theorem fit (xs : List F) (y : F → F) :
    ∃ p, Degree (xs.length-1) p ∧ ∀ x ∈ xs, p x = y x := by
  induction xs generalizing y with
  | nil => exact ⟨_,.constant 0,by simp⟩
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨_,.constant (y a),by simp⟩
    | cons b xs =>
      obtain ⟨p,deg,hits⟩ := ih (fun x => (y x - y a)/(x-a))
      have first : Degree 1 (fun x : F => x-a) := by
        rw [show (fun x : F => x-a) = fun x => -a + x*1 by funext; grind]
        exact .step _ (.constant _)
      refine ⟨fun x => y a + (x-a)*p x,
        (const _ (y a)).add ((first.mul deg).weaken (by simp; omega)),?_⟩
      intro x hx
      by_cases same : x = a
      · grind
      dsimp only
      rw [hits x ((List.mem_cons.mp hx).resolve_left same)]
      grind

abbrev Data (F A : Type) := Nat → Column A → F

-- Only free cells consume randomness. Their numbers differ across
-- bit, quotient/carry and accumulator columns.
abbrev Coins (F A : Type) (P r : Nat) :=
  (c : Column A) → {i : Fin (2^depth (width P r)) // count P c ≤ i.val} → F

variable (e : Air.Encoding F Goldilocks.p) (P r : Nat)

def pad (m : Coins F A P r) : Data F A := fun i c =>
  if hi : i < 2^depth (width P r) then
    if live : count P c ≤ i then m c ⟨⟨i,hi⟩,live⟩ else 0
  else 0

def read (z : Data F A) (m : Coins F A P r) (x : F) (c : Column A) :=
  EarlyRows.interpolate (depth (width P r)) (h e (width P r))
    (fill P z (pad P r m)) c x

def sites (x : F) :=
  let y := g e (width P r) * x
  [x,-x,y,-y]

private theorem outside (room : width P r < 2^30) {x : F}
    (hx : x ∈ EarlyGeometry.pairs e (width P r)) :
    ∀ y ∈ sites e P r x, y^(2^depth (width P r)) ≠ 1 := by
  let w := width P r
  have cap := (fits w).mpr room
  have away := (domain e w cap).coset
  have left : x ∈ points e w := List.mem_append_left _ hx
  have right : -x ∈ points e w :=
    List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have move (z : F) (hz : z ∈ points e w) : g e w * z ∈ points e w :=
    (perm e w cap).mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
  intro y hy
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl
  · exact away _ left
  · exact away _ right
  · exact away _ (move _ left)
  · rw [show -(g e (width P r) * x) = g e w * (-x) by unfold w; grind]
    exact away _ (move _ right)

def Allowed (xs : List F) :=
  xs.length ≤ r ∧ ∀ x ∈ xs, x^(2^depth (width P r)) ≠ 1

-- To change from z to zero active data, subtract a degree < n
-- polynomial agreeing with z on its active roots and zero at all
-- queried points. Its free-root values determine the coin translation.
private theorem adjust (room : width P r < 2^30) (z : Data F A) (xs : List F)
    (allowed : Allowed P r xs) (c : Column A) :
    let w := width P r
    ∃ f, Degree (2^depth w-1) f ∧
      (∀ i < count P c, f (g e w ^ i) = z i c) ∧ ∀ x ∈ xs, f x = 0 := by
  classical
  intro w
  let active := (List.range (count P c)).map (fun i => g e w ^ i)
  let v := EarlyGeometry.column e w (fun i => z i c)
  obtain ⟨f,deg,hit⟩ := fit (active ++ xs) (fun x => if x^(2^depth w) = 1 then v x else 0)
  have cap := (fits w).mpr room
  have used : count P c + r ≤ 2^depth w := by
    have hi : max P 231 + r < 2^depth w := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (padded w)
    cases c <;> simp only [count] <;> omega
  refine ⟨f,deg.weaken ?_,?_,?_⟩
  · have len := allowed.1
    simp only [List.length_append,active,List.length_map,List.length_range]
    omega
  · intro i hi
    have lt : i < 2^depth w := by omega
    have mem : g e w ^ i ∈ active :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    have rootOn : (g e w ^ i) ^ (2^depth w) = 1 := by
      apply (roots e w cap).roots
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,Lean.Grind.Semiring.one_mul _⟩
    rw [hit _ (List.mem_append_left _ mem),if_pos rootOn]
    exact original e w cap _ lt
  · intro x hx
    rw [hit _ (List.mem_append_right _ hx),if_neg (allowed.2 x hx)]

private def plus (m δ : Coins F A P r) : Coins F A P r := fun c i => m c i + δ c i
private def minus (m δ : Coins F A P r) : Coins F A P r := fun c i => m c i - δ c i

private theorem shift (room : width P r < 2^30) (z : Data F A) (xs : List F)
    (allowed : Allowed P r xs) :
    ∃ δ : Coins F A P r, ∀ m x, x ∈ xs →
      read e P r z m x = read e P r (fun _ _ => 0) (plus P r m δ) x := by
  let w := width P r
  let f := fun c => (adjust e P r room z xs allowed c).choose
  let δ : Coins F A P r := fun c i => - f c (g e w ^ i.1.val)
  refine ⟨δ,?_⟩
  intro m x hx
  funext c
  obtain ⟨deg,onActive,seen⟩ := (adjust e P r room z xs allowed c).choose_spec
  let a := fill P z (pad P r m)
  let b := fill P (fun _ _ => 0) (pad P r (plus P r m δ))
  let u := EarlyGeometry.column e w (fun i => a i c)
  let v := EarlyGeometry.column e w (fun i => b i c)
  have cap := (fits w).mpr room
  have grid := roots e w cap
  have equal (y : F) (hy : y ∈ Coset.points (2^depth w) (g e w) 1) :
      (u y - v y) - f c y = 0 := by
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp hy
    have lt : i < 2^depth (width P r) := List.mem_range.mp inside
    rw [Lean.Grind.Semiring.one_mul]
    unfold u v
    rw [original e w cap _ lt,original e w cap _ lt]
    by_cases live : i < count P c
    · simp only [a,b,fill,if_pos live]
      have eq : f c (g e w ^ i) = z i c := onActive i live
      grind
    · have hi := Nat.le_of_not_gt live
      simp only [a,b,fill,if_neg live,pad,dif_pos lt,dif_pos hi,plus,δ]
      grind
  have small : Degree (2^depth w-1) (fun y => u y - v y - f c y) :=
    ((degree e w _).sub (degree e w _)).sub deg
  have eq := small.zeros _ grid.distinct
    (by rw [grid.length]; have := Nat.two_pow_pos (depth w); omega) equal x
  change u x - v x - f c x = 0 at eq
  change u x = v x
  have vanishes : f c x = 0 := seen x hx
  grind

abbrev Query := {x : F // x ∈ EarlyGeometry.pairs e (width P r)}
abbrev Ask (A : Type) := List F → List (Column A → F) → Option (Query e P r)

-- Repeat the whole four-point group even if one of its coordinates
-- has occurred before. The list records the exact order of observation.
def branch (ask : Ask e P r A) (oracle : F → Column A → F) : Nat → List F
  | 0 => []
  | n+1 =>
    let xs := branch ask oracle n
    xs ++ match ask xs (xs.map oracle) with
      | none => []
      | some x => sites e P r x.val

variable (ask : Ask e P r A)

theorem legal (room : width P r < 2^30) (oracle : F → Column A → F)
    (n : Nat) (budget : 4*n ≤ r) :
    Allowed P r (branch e P r ask oracle n) := by
  suffices ∀ i, let xs := branch e P r ask oracle i
                xs.length ≤ 4*i ∧ ∀ x ∈ xs, x^(2^depth (width P r)) ≠ 1 by
    exact ⟨Nat.le_trans (this n).1 budget,(this n).2⟩
  intro i
  induction i with
  | zero => simp [branch]
  | succ i ih =>
    rw [branch]
    dsimp only at *
    split
    · simpa only [List.append_nil] using
        And.intro (Nat.le_trans ih.1 (show 4*i ≤ 4*(i+1) by omega)) ih.2
    · rename_i x hx
      constructor
      · rw [List.length_append,show (sites e P r x.val).length = 4 by rfl]
        omega
      intro y hy
      exact (List.mem_append.mp hy).elim (ih.2 y) (outside e P r room x.property y)

private theorem replay (a b : F → Column A → F) (n : Nat)
    (same : (branch e P r ask a n).map a = (branch e P r ask a n).map b) :
    branch e P r ask a n = branch e P r ask b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [branch,List.map_append,List.map_append] at same
    have earlier := List.append_inj_left same (by simp)
    rw [branch,branch,← ih earlier,earlier]

def view (n : Nat) (z : Data F A) (m : Coins F A P r) :=
  let oracle := read e P r z m
  let xs := branch e P r ask oracle n
  (xs,xs.map oracle)

def simulate (n : Nat) (m : Coins F A P r) :=
  view e P r ask n (fun _ _ => 0) m

-- The coupling is chosen from a completed list of observations. The
-- simulator itself does not compute the coupling or need the witness.
theorem bijection (room : width P r < 2^30) (n : Nat) (budget : 4*n ≤ r) (z : Data F A) :
    ∃ forward backward : Coins F A P r → Coins F A P r,
      (∀ m, backward (forward m) = m) ∧
      (∀ m, forward (backward m) = m) ∧
      ∀ m, view e P r ask n z m = simulate e P r ask n (forward m) := by
  classical
  let delta : List F → Coins F A P r := fun xs =>
    if ok : Allowed P r xs then (shift e P r room z xs ok).choose else fun _ _ => 0
  let a := read e P r z
  let b := read e P r (A:=A) (fun _ _ => 0)
  let path := fun f : F → Column A → F => branch e P r ask f n
  let forward := fun m => plus P r m (delta (path (a m)))
  let backward := fun m => minus P r m (delta (path (b m)))
  have same (xs : List F) (ok : Allowed P r xs) (m : Coins F A P r) :
      xs.map (a m) = xs.map (b (plus P r m (delta xs))) := by
    apply List.map_congr_left
    intro x hx
    simp only [delta,dif_pos ok]
    exact (shift e P r room z xs ok).choose_spec m x hx
  have agree (m) : (path (a m)).map (a m) = (path (a m)).map (b (forward m)) :=
    same _ (legal e P r ask room (a m) n budget) m
  have here (m) : path (a m) = path (b (forward m)) :=
    replay e P r ask _ _ _ (agree m)
  refine ⟨forward,backward,?_,?_,?_⟩
  · intro m
    unfold backward
    rw [← here m]
    funext c i
    unfold minus forward plus
    grind
  · intro m
    have back := same _ (legal e P r ask room (b m) n budget) (backward m)
    have undo : plus P r (backward m) (delta (path (b m))) = m := by
      funext c i
      unfold plus backward minus
      grind
    change (path (b m)).map (a (backward m)) =
      (path (b m)).map (b (plus P r (backward m) (delta (path (b m))))) at back
    rw [undo] at back
    have again : path (b m) = path (a (backward m)) := replay e P r ask _ _ _ back.symm
    unfold forward
    rw [← again]
    exact undo
  · intro m
    change (path (a m), (path (a m)).map (a m)) =
      (path (b (forward m)), (path (b (forward m))).map (b (forward m)))
    rw [agree m,here m]

theorem uniform (room : width P r < 2^30) (n : Nat) (budget : 4*n ≤ r)
    (z : Data F A) (coins : List (Coins F A P r)) (once : coins.Nodup)
    (full : ∀ m, m ∈ coins) :
    (coins.map (view e P r ask n z)).Perm (coins.map (simulate e P r ask n)) := by
  obtain ⟨f,_,left,right,same⟩ := bijection e P r ask room n budget z
  have eq : view e P r ask n z = fun m => simulate e P r ask n (f m) := funext same
  rw [eq]
  simpa only [List.map_map,Function.comp_def] using
    (PaddingMask.Schedule.permute_coins coins once full left right).map (simulate e P r ask n)

-- Choose the active witness once, before any reserve coin. Every
-- filling still proves the same replies. The eight bit columns use
-- only their own reserve and the byte string, independently of Q.
open PrimeField (Modulus Residue encoding)

theorem honest512 (limit : P ≤ 2^20) (room : width P r < 2^30)
    (Q : Modulus) (cs : A → List (Residue Q)) (ys : A → Residue Q)
    (size : Q.q < 2^254) (len : ∀ a, (cs a).length = P)
    (b : Encoding.Bytes) (length : b.length = P)
    (ok : ∀ a, WireOpening.linear (encoding Q).cast (cs a) b = ys a)
    (n : Nat) (steps : n ≤ 512) (enough : 2048 ≤ r)
    (coins : List (Coins F A P r)) (once : coins.Nodup) (full : ∀ m, m ∈ coins) :
    let w := width P r
    let k := depth w
    ∃ z : Data F A, (∀ m : Coins F A P r,
      (∀ j, (fun x => read e P r z m x (.bit j)) =
        EarlyMasked.first e k (h e w) b (fun i j => pad P r m i (.bit j)) j) ∧
      EarlyAgreement.Valid (2^k) (g e w)
        (EarlyMasked.residual e (statement P Q cs ys) k (h e w))
        (fun c x => read e P r z m x c)) ∧
    (coins.map (view e P r ask n z)).Perm (coins.map (simulate e P r ask n)) := by
  subst P
  intro w k
  have cap := (fits w).mpr room
  have space : max b.length 231 ≤ 2^k := by
    have hi : max b.length 231 + r < 2^depth w := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (padded w)
    unfold k; omega
  have trace := root e w cap
  have undo := inv e w cap
  have nz := odd e
  obtain ⟨t,early,_,valid⟩ :=
    EarlyRows.complete e b.length Q cs ys trace undo nz space limit size len b rfl ok
  let z := sample (g e w) t
  have wrap : z (2^k) = z 0 := by
    funext c
    unfold z
    rw [sample,sample,FFT.root_cycle trace,Lean.Grind.Semiring.pow_zero]
  refine ⟨z,?_,uniform e b.length r ask room n (by omega) z coins once full⟩
  intro m
  refine ⟨?_,EarlyMasked.lift e (statement b.length Q cs ys) trace undo nz space
    z (pad b.length r m) (EarlyRows.rows e _ trace undo nz valid) wrap⟩
  intro j
  apply congrArg (FFT.polynomial k (h e w))
  funext i
  rw [fill,count]
  split
  next hi =>
    have fit : i < 2^k := by omega
    unfold z
    rw [sample,early,byteColumns,FFT.original trace undo nz _ fit,if_pos hi]
  · rfl

-- The second request depends on the actual first reply. Repeating a
-- query preserves all four points and their positions in the view.
private def firstPoint : Query Goldilocks.encoding 0 8 := by
  refine ⟨EarlyGeometry.shift Goldilocks.encoding,?_⟩
  apply List.mem_map.mpr
  refine ⟨0,List.mem_range.mpr (Nat.mul_pos (by decide) (Nat.two_pow_pos _)),?_⟩
  rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one]

#guard Id.run do
  let e := Goldilocks.encoding
  let ask : Ask e 0 8 Unit := fun _ rows =>
    match rows with
    | [] => some firstPoint
    | entry::_ => if entry (.bit 0) == 0 then some firstPoint else none
  let read := branch e 0 8 ask
  let four := sites e 0 8 firstPoint.val
  return read (fun _ _ => 0) 2 == four ++ four && read (fun _ _ => 1) 2 == four

#print axioms legal
#print axioms bijection
#print axioms uniform
#print axioms honest512
end No.EarlyView
