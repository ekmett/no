import EarlyRows

/- Private reserve rows. A bit cell is active on its own prefix; each
   accumulator is active on the union of the two prefixes. All other
   cells can be filled independently before interpolation. -/
namespace No.EarlyMasked
open BoundedCarry EarlyRows Polynomial

variable {A F : Type} [Lean.Grind.Field F] (e : Air.Encoding F gold) (s : Statement A)

def width (P r : Nat) := max P 231 + r

def count (P : Nat) : Column A → Nat
  | .bit _ => P
  | .late _ => 231
  | .acc .. => max P 231

theorem reserve (P r : Nat) (c : Column A) :
    r ≤ 2^EarlyGeometry.depth (width P r) - count P c := by
  have h := EarlyGeometry.padded (width P r)
  unfold width at *
  cases c <;> simp only [count] <;> omega

def localOnly : Rule A → Bool
  | .bit _ | .late _ => true
  | _ => false

def residual (k : Nat) (h : F) : Rule A → EarlyAgreement.Residual F (Column A)
  | .bit b => fun x u _ =>
    FFT.polynomial k h (active s.bytes) x * (u (.bit b) * (u (.bit b) - 1))
  | .late a => fun x u _ =>
    FFT.polynomial k h (active 231) x * (u (.late a) * (u (.late a) - 1))
  | .init a j => fun x u _ => FFT.polynomial k h (active 1) x * u (.acc a j)
  | .step a j => fun x u v =>
    let live := active (F:=F) (max s.bytes 231)
    FFT.polynomial k h (fun i => live ((i+1) % 2^k)) x * v (.acc a j) -
      (FFT.polynomial k h live x * u (.acc a j) +
       chunk u * FFT.polynomial k h (weight e s a j) x +
       u (.late a) * FFT.polynomial k h (adjust e s.q j) x +
       CarryBits.bias e s.q (s.reply a) j * FFT.polynomial k h (active 1) x)

theorem bound (k : Nat) (h : F) :
    EarlyAgreement.BoundFor (2^k) (residual e s k h) localOnly := by
  have lt : 2^k - 1 ≤ 2 * 2^k - 1 := by omega
  have le : 2^k - 1 + (2^k - 1) ≤ 2 * 2^k - 1 := by omega
  have tri : 2^k - 1 + (2^k - 1 + (2^k - 1)) ≤ 3 * 2^k - 1 := by omega
  have d := FFT.polynomial_degree k h
  intro r
  cases r <;> simp only [localOnly,if_true,Bool.false_eq_true,if_false]
  case bit b =>
    refine ⟨fun _ _ _ _ => rfl,fun u v hu hv => ?_⟩
    have bit := hu (.bit b)
    exact ((d _).mul (bit.mul (bit.sub (const _ 1)))).weaken tri
  case late a =>
    refine ⟨fun _ _ _ _ => rfl,fun u v hu hv => ?_⟩
    have bit := hu (.late a)
    exact ((d _).mul (bit.mul (bit.sub (const _ 1)))).weaken tri
  case init a j =>
    intro u v hu hv
    exact ((d _).mul (hu (.acc a j))).weaken le
  case step a j =>
    intro u v hu hv
    have byte := group_degree (u:=fun b => u (.bit (index b))) (fun _ => hu _) 0 8
    exact (((d _).mul (hv (.acc a j))).weaken le).sub ((((((d _).mul (hu _)).weaken le).add
      ((byte.mul (d _)).weaken le)).add (((hu _).mul (d _)).weaken le)).add
        (((d _).scale _).weaken lt))

def clean (P i : Nat) (u : Column A → F) (c : Column A) :=
  if i < count P c then u c else 0

private theorem projectBit (n i : Nat) (x : F) :
    active n i * (x * (x-1)) =
      (if i < n then x else 0) * ((if i < n then x else 0) - active n i) := by
  unfold active; split <;> grind

private theorem projectAcc (i : Nat) (u : Column A → F) (a : A) (j : Fin 8) :
    active (max s.bytes 231) i * u (.acc a j) = clean s.bytes i u (.acc a j) := by
  unfold active clean; simp only [count]; split <;> grind

private theorem projectByte (i : Nat) (u : Column A → F) (a : A) (j : Fin 8) :
    chunk u * weight e s a j i = chunk (clean s.bytes i u) * weight e s a j i := by
  by_cases hi : i < s.bytes
  · have eq : (fun b => clean s.bytes i u (.bit (index b))) =
        (fun b => u (.bit (index b))) := funext fun _ => if_pos hi
    rw [chunk,chunk,eq]
  · rw [weight,if_neg hi]; grind

private theorem projectLate (i : Nat) (u : Column A → F) (a : A) (j : Fin 8) :
    u (.late a) * adjust e s.q j i =
      clean s.bytes i u (.late a) * adjust e s.q j i := by
  by_cases hi : i < 231
  · rw [clean,count,if_pos hi]
  · rw [adjust,if_neg hi]; grind

private theorem subzero (x y : F) : x-y=0 ↔ x=y := by grind

variable {k : Nat} {g h : F}

theorem row (root : FFT.root k g) (inv : g*h = 1) (odd : (2:F) ≠ 0)
    {i : Nat} (hi : i < 2^k) (u v : Column A → F) :
    (∀ r, residual e s k h r (g^i) u v = 0) ↔
    Row e s i (clean s.bytes i u) (clean s.bytes ((i+1)%2^k) v) := by
  have hit := fun f => FFT.original root inv odd f hi
  have init (a : A) (j : Fin 8) : active 1 i * u (.acc a j) =
      active 1 i * clean s.bytes i u (.acc a j) := by
    rw [clean,count]
    by_cases h : i < 1
    · rw [if_pos (show i < max s.bytes 231 by omega)]
    · rw [active,if_neg h]; grind
  constructor
  · intro ok
    refine ⟨fun b => ?_, fun a => ?_, fun a j => ?_, fun a j => ?_⟩
    · simpa only [residual,hit,projectBit,clean,count] using ok (.bit b)
    · simpa only [residual,hit,projectBit,clean,count] using ok (.late a)
    · simpa only [residual,hit,init] using ok (.init a j)
    · simpa only [residual,hit,subzero,projectAcc s,projectByte e s i u,projectLate e s i u,step]
        using ok (.step a j)
  · rintro ⟨bits,late,first,move⟩ r
    cases r with
    | bit b => simpa only [residual,hit,projectBit,clean,count] using bits b
    | late a => simpa only [residual,hit,projectBit,clean,count] using late a
    | init a j => simpa only [residual,hit,init] using first a j
    | step a j =>
      simpa only [residual,hit,subzero,projectAcc s,projectByte e s i u,projectLate e s i u,step]
        using move a j

def projected (P n : Nat) (z : Nat → Column A → F) (i : Nat) :=
  clean P (i%n) (z i)

theorem rows (root : FFT.root k g) (inv : g*h = 1) (odd : (2:F) ≠ 0)
    {t : Column A → F → F} (valid : EarlyAgreement.Valid (2^k) g (residual e s k h) t) :
    let z := projected s.bytes (2^k) (sample g t)
    ∀ i < 2^k, Row e s i (z i) (z (i+1)) := by
  intro z i hi
  have cycle : (g^i)^(2^k) = 1 := by
    rw [Coset.power_power,Nat.mul_comm,← Coset.power_power,FFT.root_cycle root]
    induction i with
    | zero => exact Lean.Grind.Semiring.pow_zero _
    | succ i ih =>
      rw [Lean.Grind.Semiring.pow_succ,ih (by omega),Lean.Grind.Semiring.mul_one]
  unfold z projected
  rw [Nat.mod_eq_of_lt hi]
  apply (row e s root inv odd hi _ _).mp
  intro j
  simpa only [EarlyAgreement.eval,rotation,sample] using valid _ cycle j

open PrimeField EarlyGeometry EarlyAgreement
variable (P r : Nat) (Q : Modulus) (cs : A → List (Residue Q)) (ys : A → Residue Q)

theorem extract (limit : P ≤ 2^20) (room : width P r < 2^30)
    (size : Q.q < 2^254) (len : ∀ a, (cs a).length = P)
    (first : Fin 8 → F → F) (t : Column A → F → F)
    (same : ∀ i x, x ∈ EarlyRows.points e (width P r) → t (.bit i) x = first i x)
    (heavy : HeavyFor (2^depth (width P r)) (EarlyGeometry.pairs e (width P r))
      (EarlyGeometry.g e (width P r))
      (residual e (statement P Q cs ys) (depth (width P r)) (EarlyGeometry.h e (width P r)))
      t localOnly) :
    ∃ b : Encoding.Bytes, b.length = P ∧ GoldTrace.Reads e b (prior e (width P r) first) ∧
      ∀ a, WireOpening.linear (encoding Q).cast (cs a) b = ys a := by
  let w := width P r
  let s := statement P Q cs ys
  let n := 2^depth w
  let g := EarlyGeometry.g e w
  have fit := (fits w).mpr room
  have space : max P 231 ≤ n := by
    have h := padded w
    unfold n; have : w = max P 231 + r := rfl
    omega
  obtain ⟨a,ok,frozen⟩ := fixed (t:=t) Column.bit first same (arity e w)
    (EarlyGeometry.odd e) (EarlyGeometry.domain e w fit) (EarlyGeometry.perm e w fit)
    (bound e s _ _) heavy
  have hs := rows e s (EarlyGeometry.root e w fit) (EarlyGeometry.inv e w fit)
    (EarlyGeometry.odd e) ok
  let z := projected P n (sample g a)
  have wrap : z n = z 0 := by
    funext c
    have eq : sample g a n = sample g a 0 := by
      funext d
      rw [sample,sample,FFT.root_cycle (EarlyGeometry.root e w fit),Lean.Grind.Semiring.pow_zero]
    unfold z projected
    rw [eq,Nat.mod_self,Nat.zero_mod]
  have pass := closed e s z space hs wrap
  have good : ∃ w, EarlyTrace.Valid e P (read z) Q cs ys w :=
    ⟨fun i => Classical.choose (pass i),early e s z (by change P ≤ n; omega) hs,
      fun i => Classical.choose_spec (pass i)⟩
  obtain ⟨b,bl,hb,right⟩ := (EarlyTrace.batch_iff e P _ cs ys size (by omega) len).mp good
  refine ⟨b,bl,fun i hi => ?_,right⟩
  have eq := hb i hi
  unfold EarlyRows.read at eq
  unfold z projected clean at eq
  rw [count,Nat.mod_eq_of_lt (show i/8 < n by omega),if_pos (show i/8 < P by omega),
    sample,frozen] at eq
  exact eq

-- On an ordinary valid trace these positions already vanish. In
-- particular the cyclic sum is zero once both summands have stopped.
theorem clean_eq {n : Nat} (z : Nat → Column A → F)
    (space : max s.bytes 231 ≤ n)
    (good : ∀ i < n, Row e s i (z i) (z (i+1)))
    (wrap : z n = z 0) {i : Nat} (hi : i < n) : clean s.bytes i (z i) = z i := by
  funext c
  unfold clean
  split
  · rfl
  next h =>
    cases c with
    | bit b =>
      have eq := (good i hi).1 b
      rw [count] at h
      rw [active,if_neg h] at eq
      grind
    | late a =>
      have eq := (good i hi).2.1 a
      rw [count] at h
      rw [active,if_neg h] at eq
      grind
    | acc a j =>
      have here := machine e s z space good a j (Nat.le_of_lt hi)
      have last := machine e s z space good a j (Nat.le_refl n)
      rw [finish e s (Nat.le_of_not_gt h)] at here
      rw [finish e s space,wrap] at last
      have init := (good 0 (by omega)).2.2.1 a j
      rw [active,if_pos (by decide),Lean.Grind.Semiring.one_mul] at init
      exact init.symm.trans (last.trans here.symm)

def fill (P : Nat) (z pad : Nat → Column A → F) (i : Nat) (c : Column A) :=
  if i < count P c then z i c else pad i c

theorem lift (root : FFT.root k g) (inv : g*h = 1) (odd : (2:F) ≠ 0)
    (space : max s.bytes 231 ≤ 2^k)
    (z pad : Nat → Column A → F) (good : ∀ i < 2^k, Row e s i (z i) (z (i+1)))
    (wrap : z (2^k) = z 0) :
    Valid (2^k) g (residual e s k h) (EarlyRows.interpolate k h (fill s.bytes z pad)) := by
  let t := EarlyRows.interpolate k h (fill s.bytes z pad)
  have hit (i : Nat) (hi : i < 2^k) :
      clean s.bytes i (fun c => t c (g^i)) = z i := by
    refine Eq.trans ?_ (clean_eq e s z space good wrap hi)
    funext c
    have eq : t c (g^i) = fill s.bytes z pad i c := FFT.original root inv odd _ hi
    simp only [clean,eq,fill]
    split <;> rfl
  intro x hx
  obtain ⟨i,hi,rfl⟩ := EarlyGeometry.locate_root root odd x hx
  apply (row e s root inv odd hi _ _).mpr
  rw [hit i hi,rotation]
  by_cases live : i+1 < 2^k
  · rw [Nat.mod_eq_of_lt live,hit (i+1) live]
    exact good i hi
  · have eq : i+1 = 2^k := by omega
    have step := good i hi
    rw [eq,wrap] at step
    have zero := hit 0 (Nat.two_pow_pos k)
    rw [Lean.Grind.Semiring.pow_zero] at zero
    rw [eq,Nat.mod_self,FFT.root_cycle root,zero]
    exact step

-- An arbitrary byte-column reserve, fixed independently of all late
-- columns. Its low-degree extension is independent of the answers.
def first (d : Nat) (h : F) (b : Encoding.Bytes) (pad : Nat → Fin 8 → F) (j : Fin 8) :=
  FFT.polynomial d h (fun i => if i < b.length then
    e.cast (PayloadBits.bits b (8*i+j)) else pad i j)

theorem honest (limit : P ≤ 2^20) (room : width P r < 2^30)
    (size : Q.q < 2^254) (len : ∀ a, (cs a).length = P)
    (b : Encoding.Bytes) (length : b.length = P)
    (ok : ∀ a, WireOpening.linear (encoding Q).cast (cs a) b = ys a)
    (pad : Nat → Column A → F) :
    let w := width P r
    let k := depth w
    let g := EarlyGeometry.g e w
    let h := EarlyGeometry.h e w
    ∃ t, (∀ j, t (Column.bit j) = first e k h b (fun i j => pad i (.bit j)) j) ∧
      (∀ c, Degree (2^k-1) (t c)) ∧
      Valid (2^k) g (residual e (statement P Q cs ys) k h) t ∧
      ∀ i < 2^k, ∀ c, count P c ≤ i → t c (g^i) = pad i c := by
  subst P
  intro w k g h
  let s := statement b.length Q cs ys
  have fit := (fits w).mpr room
  have root := EarlyGeometry.root e w fit
  have inv := EarlyGeometry.inv e w fit
  have odd := EarlyGeometry.odd e
  have space : max b.length 231 ≤ 2^k := by
    have hp := padded w
    have : w = max b.length 231 + r := rfl
    unfold k; omega
  obtain ⟨t,early,_,valid⟩ :=
    EarlyRows.complete e b.length Q cs ys root inv odd space limit size len b rfl ok
  let z := sample g t
  have wrap : z (2^k) = z 0 := by
    funext c; unfold z; rw [sample,sample,FFT.root_cycle root,Lean.Grind.Semiring.pow_zero]
  refine ⟨EarlyRows.interpolate k h (fill b.length z pad),?_,
    fun _ => FFT.polynomial_degree ..,
    lift e s root inv odd space z pad (EarlyRows.rows e s root inv odd valid) wrap,?_⟩
  · intro j
    have eq : (fun i => fill b.length z pad i (.bit j)) =
        (fun i => if i < b.length then e.cast (PayloadBits.bits b (8*i+j)) else pad i (.bit j)) := by
      funext i
      rw [fill,count]
      split
      next hi =>
        have fit : i < 2^k := by omega
        unfold z
        rw [sample,early,byteColumns,FFT.original root inv odd _ fit,if_pos hi]
      · rfl
    exact congrArg (FFT.polynomial k h) eq
  · intro i hi c inactive
    rw [EarlyRows.interpolate,FFT.original root inv odd _ hi,fill,if_neg (Nat.not_lt.mpr inactive)]

#print axioms reserve
#print axioms bound
#print axioms extract
#print axioms honest
end No.EarlyMasked
