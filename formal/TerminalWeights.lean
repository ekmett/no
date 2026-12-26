import WordWeights
import RoundMask

/- Two disjoint lists of linear weights for one field scalar. The data
   coordinates may be the original bits and coin bytes. The mask uses
   the D free coefficients per variable in RoundMask.Tape order. -/
namespace No.TerminalWeights
open WireSumcheck (Vector vector evaluate)
open Wiring (dot)
open RoundMask (Tape flat)
variable {F : Type} [Lean.Grind.Field F] {D d : Nat}

-- The missing linear coefficient of a centered polynomial is minus
-- twice the constant minus the sum of the higher coefficients.
def block (z : F) : Vector F := fun i =>
  if i = 0 then 1-2*z else z^(i+1)-z

private theorem tail (cs : List F) (z c : F) :
    dot (vector cs) (fun i => c*z^i-z) cs.length =
      c * CombinedPacket.horner cs z - z * CombinedPacket.horner cs 1 := by
  induction cs generalizing c with
  | nil => simp [dot,CombinedPacket.horner] <;> grind
  | cons a cs ih =>
    rw [List.length_cons,WireOpening.dot_first,CombinedPacket.horner,CombinedPacket.horner]
    have next : (fun i : Nat => c*z^(i+1)-z) = fun i => (c*z)*z^i-z := by
      funext i
      rw [Lean.Grind.Semiring.pow_succ]
      grind
    rw [next]
    change (c*z^0-z)*a + dot (vector cs) _ cs.length = _
    rw [ih]
    grind

theorem chunk (cs : List F) (z : F) :
    dot (vector cs) (block z) cs.length = CombinedPacket.polynomial 0 cs z := by
  cases cs with
  | nil => rfl
  | cons a cs =>
    rw [List.length_cons,WireOpening.dot_first,CombinedPacket.polynomial]
    have shift : (fun i => block z (i+1)) = fun i : Nat => z^2*z^i-z := by
      funext i
      simp only [block,Nat.succ_ne_zero,if_false,Lean.Grind.Semiring.pow_succ]
      grind
    rw [shift]
    change (1-2*z)*a + dot (vector cs) _ cs.length = _
    rw [tail]
    grind

def weights (D : Nat) : List F → Vector F
  | [] => fun _ => 0
  | z::zs => fun i => if i < D then block z i else weights D zs (i-D)

private theorem agree {v w a b : Vector F} {n : Nat}
    (same : ∀ i < n, v i = w i ∧ a i = b i) : dot v a n = dot w b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,dot,ih (fun i hi => same i (by omega)),(same n (by omega)).1,(same n (by omega)).2]

def mask (m : Tape F D d) (zs : List F) :=
  dot (vector (flat d m)) (weights D zs) (D*d)

theorem mask_eq (zs : List F) (m : Tape F D zs.length) (c : F) :
    c + mask m zs = RoundMask.value zs c m := by
  induction zs generalizing c with
  | nil => simp [RoundMask.value,mask,dot] <;> grind
  | cons z zs ih =>
    let cs := List.ofFn m.1
    let rest := flat zs.length m.2
    have len : cs.length = D := List.length_ofFn ..
    have step : mask m (z::zs) = RoundMask.eval 0 m.1 z + mask m.2 zs := by
      change dot (vector (cs ++ rest)) (weights D (z::zs)) (D*(zs.length+1)) =
        CombinedPacket.polynomial 0 cs z + dot (vector rest) (weights D zs) (D*zs.length)
      rw [Nat.mul_succ,Nat.add_comm,PayloadBits.split_dot,← chunk,len]
      congr 1
      · apply agree
        intro i lt
        simp [vector,List.getElem?_append_left (show i < cs.length by omega),weights,lt]
      · apply agree
        intro i lt
        simp [vector,List.getElem?_append_right (show cs.length ≤ D+i by omega),weights,len,
          show ¬ D+i < D by omega]
    rw [step,RoundMask.value,← ih]
    grind

-- The two supported data layouts supply separate linear tests for
-- the same logical multilinear evaluation.
structure Layout (F : Type) where
  size : Nat
  request : List F → Vector F

def Represents (layout : Layout F) (d : Nat) (raw v : Vector F) :=
  ∀ zs : List F, zs.length = d → dot raw (layout.request zs) layout.size = evaluate v zs

def direct (d : Nat) : Layout F := ⟨2^d,ByteRound.eqWeights⟩
theorem logical (d : Nat) (v : Vector F) : Represents (direct d) d v v := by
  intro zs len
  subst d
  exact ByteRound.evaluate v zs

def physical (n k : Nat) (cast : Nat → F) : Layout F :=
  ⟨2^PayloadBits.depth n (k*64), WordWeights.request n k cast⟩

theorem packed (n k : Nat) (cast : Nat → F) (raw : Vector F) :
    Represents (physical n k cast) (PayloadBits.depth n k)
      raw (WordWeights.collapse n k (cast 256) raw) := by
  intro zs len
  exact WordWeights.evaluation n k cast raw zs (PayloadBits.fits ..)
    (by rw [len]; exact PayloadBits.fits ..)

structure Request (F : Type) where
  dataSize : Nat
  dataWeights : Vector F
  maskSize : Nat
  maskWeights : Vector F

def request (layout : Layout F) (D : Nat) (zs : List F) (γ : F) : Request F :=
  ⟨layout.size,layout.request zs,D*zs.length,fun i => γ*weights D zs i⟩

def answer (raw masks : Vector F) (req : Request F) :=
  dot raw req.dataWeights req.dataSize + dot masks req.maskWeights req.maskSize

theorem linear {layout : Layout F} {raw v : Vector F} (data : Represents layout d raw v)
    (m : Tape F D d) (zs : List F) (len : zs.length = d) (γ : F) :
    answer raw (vector (flat d m)) (request layout D zs γ) =
      evaluate v zs + γ * mask m zs := by
  have scale (cs w : Vector F) (n : Nat) :
      dot cs (fun i => γ*w i) n = γ * dot cs w n := by
    induction n with
    | zero => simp only [dot]; grind
    | succ n ih => rw [dot,ih,dot]; grind
  simp only [answer,request,mask,data zs len,scale,len]

-- Logical data [2,5], centered quartic [1,1,0,0], z=2.
-- The data and mask evaluations are 8 and -1, respectively.
#guard Id.run do
  let q := request (direct 1) 4 [(2 : Rat)] 3
  return q.dataSize == 2 && q.maskSize == 4 &&
    (List.range 4).map q.maskWeights == [-9,6,18,42] &&
    answer (vector [2,5]) (vector [1,1,0,0]) q == 5

#print axioms chunk
#print axioms mask_eq
#print axioms logical
#print axioms packed
#print axioms linear
end No.TerminalWeights
