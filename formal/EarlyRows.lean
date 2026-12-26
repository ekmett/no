import EarlyAgreement
import CarryBits
import EarlyGeometry

/- One row per byte. Eight early bit columns are shared by all answers.
   Each answer adds one late bit and eight cyclic running sums. The
   verifier interpolates all public selectors and weights on the roots. -/
namespace No.EarlyRows
open BoundedCarry DigitAgreement Polynomial CarryBits GoldTrace

structure Statement (A : Type) where
  bytes : Nat
  q : Nat
  coeff : A → Nat → Nat
  reply : A → Nat

inductive Column (A : Type)
  | bit (b : Fin 8)
  | late (a : A)
  | acc (a : A) (j : Fin 8)

inductive Rule (A : Type)
  | bit (b : Fin 8)
  | late (a : A)
  | init (a : A) (j : Fin 8)
  | step (a : A) (j : Fin 8)

variable {A F : Type} [Lean.Grind.Field F]
  (e : Air.Encoding F gold) (s : Statement A)

def active (n i : Nat) : F := if i < n then 1 else 0

def weight (a : A) (j : Fin 8) (i : Nat) :=
  if i < s.bytes then e.cast (digit B (s.coeff a i) j) else 0

def adjust (q : Nat) (j : Fin 8) (i : Nat) :=
  if i < 231 then correction e q j i else 0

def index (i : Nat) : Fin 8 := ⟨i%8,Nat.mod_lt _ (by decide)⟩

def chunk (u : Column A → F) :=
  PayloadBits.group (fun b => u (.bit (index b))) 0 8

-- The step equation also applies to the final step back to row zero.
-- Padding makes both inputs vanish. Adding the bias exactly once makes
-- closure equivalent to the terminal limb equation.
def residual (k : Nat) (h : F) : Rule A → EarlyAgreement.Residual F (Column A)
  | .bit b => fun x u _ =>
    u (.bit b) * (u (.bit b) - FFT.polynomial k h (active s.bytes) x)
  | .late a => fun x u _ =>
    u (.late a) * (u (.late a) - FFT.polynomial k h (active 231) x)
  | .init a j => fun x u _ => FFT.polynomial k h (active 1) x * u (.acc a j)
  | .step a j => fun x u v =>
    v (.acc a j) - (u (.acc a j) +
      chunk u * FFT.polynomial k h (weight e s a j) x +
      u (.late a) * FFT.polynomial k h (adjust e s.q j) x +
      bias e s.q (s.reply a) j * FFT.polynomial k h (active 1) x)

theorem group_degree {n : Nat} {u : Nat → F → F} (hu : ∀ i, Degree n (u i))
    (i len : Nat) : Degree n (fun x => PayloadBits.group (fun j => u j x) i len) := by
  induction len generalizing i with
  | zero => exact const n 0
  | succ len ih => exact (hu i).add ((ih (i+1)).add (ih (i+1)))

theorem bound (k : Nat) (h : F) : EarlyAgreement.Bound (2^k) (residual e s k h) := by
  intro r u v hu hv
  have lt : 2^k - 1 ≤ 2 * 2^k - 1 := by omega
  have le : 2^k - 1 + (2^k - 1) ≤ 2 * 2^k - 1 := by omega
  have d := FFT.polynomial_degree k h
  cases r with
  | bit b => exact ((hu (.bit b)).mul ((hu _).sub (d _))).weaken le
  | late a => exact ((hu (.late a)).mul ((hu _).sub (d _))).weaken le
  | init a j => exact ((d _).mul (hu (.acc a j))).weaken le
  | step a j =>
    have byte := group_degree (u:=fun b => u (.bit (index b))) (fun _ => hu _) 0 8
    exact ((hv (.acc a j)).weaken lt).sub (((((hu _).weaken lt).add
      ((byte.mul (d _)).weaken le)).add (((hu _).mul (d _)).weaken le)).add
        (((d _).scale _).weaken lt))

def step (a : A) (j : Fin 8) (i : Nat) (u : Column A → F) :=
  u (.acc a j) + chunk u * weight e s a j i +
    u (.late a) * adjust e s.q j i + bias e s.q (s.reply a) j * active 1 i

def Row (i : Nat) (u v : Column A → F) :=
  (∀ b, u (.bit b) * (u (.bit b) - active s.bytes i) = 0) ∧
  (∀ a, u (.late a) * (u (.late a) - active 231 i) = 0) ∧
  (∀ a j, active 1 i * u (.acc a j) = 0) ∧
  ∀ a j, v (.acc a j) = step e s a j i u

variable {g h : F} {k : Nat}

private theorem subzero (x y : F) : x-y=0 ↔ x=y := by grind

theorem row (root : FFT.root k g) (inv : g*h = 1) (odd : (2:F) ≠ 0)
    {i : Nat} (hi : i < 2^k) (u v : Column A → F) :
    (∀ r, residual e s k h r (g^i) u v = 0) ↔ Row e s i u v := by
  have hit := fun f => FFT.original root inv odd f hi
  constructor
  · intro ok
    refine ⟨fun b => ?_,fun a => ?_,fun a j => ?_,fun a j => ?_⟩
    · simpa only [residual,hit] using ok (.bit b)
    · simpa only [residual,hit] using ok (.late a)
    · simpa only [residual,hit] using ok (.init a j)
    · simpa only [residual,hit,step,subzero] using ok (.step a j)
  · rintro ⟨hb,hl,hi,hs⟩ r
    cases r with
    | bit b => simpa only [residual,hit] using hb b
    | late a => simpa only [residual,hit] using hl a
    | init a j => simpa only [residual,hit] using hi a j
    | step a j => simpa only [residual,hit,step,subzero] using hs a j

-- Capped prefix sums stop changing on idle rows. The boundary equation
-- at the wrap is exactly the packed quotient/carry check.
def running (v : Nat → F) (u : A → Nat → F) (a : A) (j : Fin 8) (i : Nat) :=
  accumulate e v (s.coeff a) (min i s.bytes) j +
  FFT.sum (min i 231) (fun r => u a r * correction e s.q j r) +
  if i = 0 then 0 else bias e s.q (s.reply a) j

private theorem advance (m i : Nat) (f : Nat → F) (c : Nat → F) :
    FFT.sum (min (i+1) m) (fun r => f r * c r) =
    FFT.sum (min i m) (fun r => f r * c r) + f i * (if i < m then c i else 0) := by
  by_cases hi : i < m
  · rw [Nat.min_eq_left hi,Nat.min_eq_left (by omega),sum_succ,if_pos hi]
  · rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),if_neg hi]
    grind

private theorem grouped (v : Nat → F) (i : Nat) (z : Column A → F)
    (eq : ∀ b : Fin 8, z (.bit b) = v (8*i+b)) :
    chunk z = PayloadBits.group v (8*i) 8 := by
  have aux (k n : Nat) (fit : k+n ≤ 8) :
      PayloadBits.group (fun j => z (.bit (index j))) k n =
      PayloadBits.group v (8*i+k) n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      simp only [PayloadBits.group,ih (k+1) (by omega)]
      simp only [eq,index,
        Nat.mod_eq_of_lt (show k < 8 by omega),Nat.add_assoc]
  exact aux 0 8 (by decide)

theorem next (v : Nat → F) (u : A → Nat → F) (a : A) (j : Fin 8) (i : Nat)
    (z : Column A → F) (hb : i < s.bytes → ∀ b : Fin 8, z (.bit b) = v (8*i+b))
    (hl : i < 231 → z (.late a) = u a i) (hs : z (.acc a j) = running e s v u a j i) :
    step e s a j i z = running e s v u a j (i+1) := by
  unfold step
  have byte : chunk z * weight e s a j i =
      PayloadBits.group v (8*i) 8 * weight e s a j i := by
    by_cases h : i < s.bytes
    · rw [grouped v i z (hb h)]
    · rw [weight,if_neg h]; grind
  have late : z (.late a) * adjust e s.q j i = u a i * adjust e s.q j i := by
    by_cases h : i < 231
    · rw [hl h]
    · rw [adjust,if_neg h]; grind
  rw [hs,byte,late]
  unfold running accumulate
  rw [advance s.bytes i (fun r => PayloadBits.group v (8*r) 8)
    (fun r => e.cast (digit B (s.coeff a r) j)),
    advance 231 i (u a) (fun r => correction e s.q j r)]
  unfold weight adjust active
  by_cases h : i = 0
  · rw [if_pos h, if_neg (show i+1 ≠ 0 by omega), if_pos (show i < 1 by omega)]
    grind
  · rw [if_neg h, if_neg (show i+1 ≠ 0 by omega), if_neg (show ¬ i < 1 by omega)]
    grind

def read (z : Nat → Column A → F) (i : Nat) := z (i/8) (.bit (index i))

omit [Lean.Grind.Field F] in
theorem read_at (z : Nat → Column A → F) (i : Nat) (b : Fin 8) :
    z i (.bit b) = read z (8*i+b.val) := by
  unfold read index
  rw [show (8*i+b.val)/8 = i by omega]
  congr 2
  exact Fin.ext (by dsimp; omega)

private theorem castOne : e.cast 1 = 1 := by
  have nz : e.cast 1 ≠ 0 := by
    rw [← WireOpening.zero_cast e,Ne,e.eq]
    decide
  have m := e.mul 1 1
  simp at m
  grind

theorem early {n : Nat} (z : Nat → Column A → F)
    (space : s.bytes ≤ n) (rows : ∀ i < n, Row e s i (z i) (z (i+1))) :
    Early e s.bytes (read z) := by
  intro l hl
  have low : l/8 < s.bytes := by omega
  have bit := (rows _ (Nat.lt_of_lt_of_le low space)).1 (index l)
  rw [active,if_pos low] at bit
  apply (ByteCheck.vanishes ..).mpr
  rcases Selector.cases_bit bit with h | h
  · exact ⟨0,by decide,by rw [read,h,WireOpening.zero_cast]; grind⟩
  · exact ⟨1,by decide,by rw [read,h,castOne]; grind⟩

theorem machine {n : Nat} (z : Nat → Column A → F)
    (space : max s.bytes 231 ≤ n) (rows : ∀ i < n, Row e s i (z i) (z (i+1)))
    (a : A) (j : Fin 8) {i : Nat} (hi : i ≤ n) :
    z i (.acc a j) = running e s (read z) (fun a i => z i (.late a)) a j i := by
  induction i with
  | zero =>
    have init := (rows 0 (by omega)).2.2.1 a j
    simpa only [running,accumulate,Nat.zero_min,FFT.sum,if_true,active,
      if_pos (show 0 < 1 by decide),Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.add_zero] using init
  | succ i ih =>
    rw [(rows i hi).2.2.2]
    exact next e s _ _ _ _ _ _ (fun _ => read_at z i) (fun _ => rfl) (ih (by omega))

theorem finish {n : Nat} (space : max s.bytes 231 ≤ n)
    (v : Nat → F) (u : A → Nat → F) (a : A) (j : Fin 8) :
    running e s v u a j n =
      accumulate e v (s.coeff a) s.bytes j +
      FFT.sum 231 (fun i => u a i * correction e s.q j i) + bias e s.q (s.reply a) j := by
  rw [running,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),if_neg (by omega)]

theorem closed {n : Nat} (z : Nat → Column A → F)
    (space : max s.bytes 231 ≤ n) (rows : ∀ i < n, Row e s i (z i) (z (i+1)))
    (wrap : z n = z 0) (a : A) :
    ∃ w, EarlyTrace.Check e s.bytes (read z) (s.coeff a) s.q (s.reply a) w := by
  let T := accumulate e (read z) (s.coeff a)
  let u := fun i => z i (.late a)
  have bits : ∀ i < 231, Selector.bit (u i) := by
    intro i hi
    have bit := (rows i (by omega)).2.1 a
    rw [active,if_pos hi] at bit
    exact bit
  have eq : ∀ j < 8, T s.bytes j + FFT.sum 231 (fun i => u i * correction e s.q j i)
      + bias e s.q (s.reply a) j = 0 := by
    intro j hj
    have m := machine e s z space rows a ⟨j,hj⟩ (Nat.le_refl n)
    rw [finish e s space,wrap] at m
    have init := (rows 0 (by omega)).2.2.1 a ⟨j,hj⟩
    rw [active,if_pos (by decide),Lean.Grind.Semiring.one_mul] at init
    exact m.symm.trans init
  obtain ⟨w,hw,check⟩ := packed e s.q (s.reply a) bits eq
  exact ⟨w,by rw [hw]; exact run_accumulate e s.bytes (read z) (s.coeff a),by rw [hw]; exact check⟩

def sample (g : F) (t : Column A → F → F) (i : Nat) (col : Column A) := t col (g^i)

theorem rotation (g : F) (i : Nat) : g * g^i = g^(i+1) := by
  rw [Lean.Grind.Semiring.pow_succ]; grind

theorem rows (root : FFT.root k g) (inv : g*h = 1) (odd : (2:F) ≠ 0)
    {t : Column A → F → F} (valid : EarlyAgreement.Valid (2^k) g (residual e s k h) t)
    (i : Nat) (hi : i < 2^k) :
    Row e s i (sample g t i) (sample g t (i+1)) := by
  have cycle : (g^i)^(2^k) = 1 := by
    rw [Coset.power_power,Nat.mul_comm,← Coset.power_power,FFT.root_cycle root]
    induction i with
    | zero => exact Lean.Grind.Semiring.pow_zero _
    | succ i ih =>
      rw [Lean.Grind.Semiring.pow_succ,ih (by omega),Lean.Grind.Semiring.mul_one]
  apply (row e s root inv odd hi _ _).mp
  intro j
  simpa only [EarlyAgreement.eval,rotation,sample] using valid _ cycle j

open PrimeField DigitRequests

def statement (P : Nat) (Q : Modulus) (cs : A → List (Residue Q)) (ys : A → Residue Q) :
    Statement A := ⟨P, Q.q, fun a => coeff Q (cs a), fun a => val Q (ys a)⟩

variable (P : Nat) (Q : Modulus) (cs : A → List (Residue Q)) (ys : A → Residue Q)

theorem sound (root : FFT.root k g) (inv : g*h = 1) (odd : (2:F) ≠ 0)
    (space : max P 231 ≤ 2^k) {t : Column A → F → F}
    (valid : EarlyAgreement.Valid (2^k) g (residual e (statement P Q cs ys) k h) t) :
    ∃ w, EarlyTrace.Valid e P (read (sample g t)) Q cs ys w := by
  have hs := rows e _ root inv odd valid
  have wrap : sample g t (2^k) = sample g t 0 := by
    funext c; rw [sample,sample,FFT.root_cycle root,Lean.Grind.Semiring.pow_zero]
  have pass := closed e (statement P Q cs ys) _ space hs wrap
  exact ⟨fun a => Classical.choose (pass a),early e _ _ (Nat.le_trans (Nat.le_max_left _ _) space) hs,
    fun a => Classical.choose_spec (pass a)⟩

open EarlyGeometry EarlyAgreement

def points (e : Air.Encoding F gold) (P : Nat) := Combined.domain (EarlyGeometry.pairs e P)

-- This deterministic decoder uses only the eight prior oracles and
-- the public byte length. It cannot depend on a later coefficient.
noncomputable def prior (first : Fin 8 → F → F) (i : Nat) :=
  decode (2^depth P) (points e P) (first (index i)) ((EarlyGeometry.g e P)^(i/8))

theorem extract (limit : P ≤ 2^20) (size : Q.q < 2^254) (len : ∀ a, (cs a).length = P)
    (first : Fin 8 → F → F) (t : Column A → F → F)
    (same : ∀ i x, x ∈ points e P → t (.bit i) x = first i x)
    (heavy : Heavy (2^depth P) (EarlyGeometry.pairs e P) (EarlyGeometry.g e P)
      (residual e (statement P Q cs ys) (depth P) (EarlyGeometry.h e P)) t) :
    ∃ b : Encoding.Bytes, b.length = P ∧ GoldTrace.Reads e b (prior e P first) ∧
      ∀ a, WireOpening.linear (encoding Q).cast (cs a) b = ys a := by
  have fit := (fits P).mpr (show P < 2^30 by omega)
  obtain ⟨a,ok,frozen⟩ := fixed (t:=t) Column.bit first same (arity e P) (EarlyGeometry.odd e)
    (EarlyGeometry.domain e P fit) (EarlyGeometry.perm e P fit) (bound e _ _ _) heavy
  have pass := sound e P Q cs ys (EarlyGeometry.root e P fit) (EarlyGeometry.inv e P fit) (EarlyGeometry.odd e)
    (Nat.le_of_lt (padded P)) ok
  have eq : read (sample (EarlyGeometry.g e P) a) = prior e P first := by
    funext i
    rw [read,sample,frozen]; rfl
  rw [eq] at pass
  exact (EarlyTrace.batch_iff e P _ cs ys size (by omega) len).mp pass

-- A single explicit table before interpolation. The byte columns
-- depend only on the early data, even in the padding.
def table (v : Nat → F) (u : A → Nat → F) (i : Nat) : Column A → F
  | .bit b => if i < s.bytes then v (8*i + b) else 0
  | .late a => if i < 231 then u a i else 0
  | .acc a j => running e s v u a j i

theorem start (v : Nat → F) (u : A → Nat → F) (a : A) (j : Fin 8) :
    running e s v u a j 0 = 0 := by
  simp only [running,accumulate,Nat.zero_min,FFT.sum,if_true,Lean.Grind.Semiring.add_zero]

private theorem selected (x : F) (n i : Nat) (bit : i < n → Selector.bit x) :
    (if i < n then x else 0) * ((if i < n then x else 0) - active n i) = 0 := by
  by_cases h : i < n
  · rw [if_pos h,active,if_pos h]
    exact bit h
  · rw [if_neg h]; grind

theorem honest_row {v : Nat → F} {u : A → Nat → F}
    (bits : Early e s.bytes v) (late : ∀ a i, i < 231 → Selector.bit (u a i)) (i : Nat) :
    Row e s i (table e s v u i) (table e s v u (i+1)) := by
  refine ⟨fun b => selected _ _ _ (fun hi => ?_), fun a => selected _ _ _ (late a i),
    fun a j => ?_, fun a j => ?_⟩
  · have bit := bits (8*i + b.val) (by omega)
    simpa only [ByteCheck.factors,WireOpening.zero_cast,castOne,Lean.Grind.Semiring.mul_one,
      Lean.Grind.Semiring.one_mul,(show ∀ a : F, a - 0 = a from by intro a; grind),Selector.bit] using bit
  · rw [active,table]
    split
    · rw [show i = 0 by omega,start]; grind
    · grind
  · exact (next e s v u a j i _ (fun hi b => if_pos hi) (fun hi => if_pos hi) rfl).symm

-- Interpolate arbitrary rows, including cyclic successor access. Only
-- accumulator values are inspected on the successor.
def interpolate (k : Nat) (h : F) (z : Nat → Column A → F) (c : Column A) :=
  FFT.polynomial k h (fun i => z i c)

theorem interpolate_valid (root : FFT.root k g) (inv : g*h = 1) (odd : (2:F) ≠ 0)
    (z : Nat → Column A → F) (good : ∀ i < 2^k, Row e s i (z i) (z (i+1)))
    (wrap : ∀ a j, z (2^k) (.acc a j) = z 0 (.acc a j)) :
    Valid (2^k) g (residual e s k h) (interpolate k h z) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := EarlyGeometry.locate_root root odd x hx
  have hit (c : Column A) : interpolate k h z c (g^i) = z i c :=
    FFT.original root inv odd _ hi
  have nxt (a : A) (j : Fin 8) :
      interpolate k h z (.acc a j) (g * g^i) = z (i+1) (.acc a j) := by
    rw [rotation]
    by_cases hj : i+1 < 2^k
    · exact FFT.original root inv odd _ hj
    · rw [show i+1 = 2^k by omega,FFT.root_cycle root,wrap]
      have zero := FFT.original root inv odd (fun r => z r (.acc a j)) (Nat.two_pow_pos k)
      rw [Lean.Grind.Semiring.pow_zero] at zero
      exact zero
  apply (row e s root inv odd hi _ _).mpr
  rw [show (fun c => interpolate k h z c (g^i)) = z i from funext hit]
  obtain ⟨hb,hl,init,move⟩ := good i hi
  exact ⟨hb,hl,init,fun a j => (nxt a j).trans (move a j)⟩

def byteColumns (k : Nat) (h : F) (b : Encoding.Bytes) (j : Fin 8) :=
  FFT.polynomial k h (fun i =>
    if i < b.length then e.cast (PayloadBits.bits b (8*i+j)) else 0)

theorem complete (root : FFT.root k g) (inv : g*h = 1) (odd : (2:F) ≠ 0)
    (space : max P 231 ≤ 2^k) (limit : P ≤ 2^20)
    (size : Q.q < 2^254) (len : ∀ a, (cs a).length = P) (b : Encoding.Bytes)
    (length : b.length = P) (ok : ∀ a, WireOpening.linear (encoding Q).cast (cs a) b = ys a) :
    ∃ t, (∀ j, t (Column.bit j) = byteColumns e k h b j) ∧
      (∀ c, Degree (2^k-1) (t c)) ∧
      Valid (2^k) g (residual e (statement P Q cs ys) k h) t := by
  subst P
  let v := fun i => e.cast (PayloadBits.bits b i)
  let s := statement b.length Q cs ys
  have read : GoldTrace.Reads e b v := fun _ _ => rfl
  obtain ⟨w,hb,hw⟩ := (EarlyTrace.batch_iff e b.length v cs ys size (by omega) len).mpr
    ⟨b,rfl,read,ok⟩
  let u := fun a => unpack (w a)
  have packedOK (a : A) := unpacked e s.q (s.reply a) (P:=b.length) (w:=w a) (hw a).2
  let z := table e s v u
  refine ⟨interpolate k h z, fun _ => rfl, fun _ => FFT.polynomial_degree ..,
    interpolate_valid e s root inv odd z
      (fun i _ => honest_row e s hb (u:=u) (fun a => (packedOK a).1) i) ?_⟩
  intro a j
  change running e s v u a j (2^k) = running e s v u a j 0
  rw [finish e s space,start]
  have same := run_unique (run_accumulate e b.length v (s.coeff a)) (hw a).1
    (Nat.le_refl _) j.isLt
  change accumulate e v (s.coeff a) b.length j + _ + _ = 0
  rw [same]
  exact (packedOK a).2 _ j.isLt

-- Specialize to the same derived domain used in extract.
theorem honest (limit : P ≤ 2^20) (size : Q.q < 2^254)
    (len : ∀ a, (cs a).length = P) (b : Encoding.Bytes) (length : b.length = P)
    (ok : ∀ a, WireOpening.linear (encoding Q).cast (cs a) b = ys a) :
    ∃ t, (∀ j, t (Column.bit j) = byteColumns e (depth P) (EarlyGeometry.h e P) b j) ∧
      (∀ c, Degree (2^depth P-1) (t c)) ∧
      Valid (2^depth P) (EarlyGeometry.g e P)
        (residual e (statement P Q cs ys) (depth P) (EarlyGeometry.h e P)) t := by
  have fit := (fits P).mpr (show P < 2^30 by omega)
  exact complete e P Q cs ys (EarlyGeometry.root e P fit) (EarlyGeometry.inv e P fit)
    (EarlyGeometry.odd e) (Nat.le_of_lt (padded P)) limit size len b length ok

#print axioms bound
#print axioms closed
#print axioms extract
#print axioms honest
end No.EarlyRows
