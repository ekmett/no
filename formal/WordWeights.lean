import WordTerminal
import BitOpening

/- Public linear weights for the bit prefix and the physical suffix
   bytes. A logical suffix cell contains one reduced 512-bit word.
   No assumption about how to authenticate a linear query is discharged. -/
namespace No.WordWeights
open Encoding RetainedRecord PrimeField Wiring
open WireSumcheck (Vector vector)
variable {F : Type} [Lean.Grind.Field F] {q : Nat}
  {P : Record.Plan} {c : Profile P} {h : Nat}
set_option exponentiation.threshold 512

def depth (P : Record.Plan) (c : Profile P) (h : Nat) :=
  PayloadBits.depth (widths P c).sum (SupportOpening.draws (.retained P c) h)

-- The prefix already consists of bits. Group only the suffix.
def collapse (m k : Nat) (radix : F) (v : Vector F) : Vector F := fun i =>
  if i < 8*m then v i
  else if i < 8*m+k then MaskedSuffix.word radix v (8*m+(i-8*m)*64) 64 else 0

def lift (m k : Nat) (radix : F) (w : Vector F) : Vector F := fun i =>
  if i < 8*m then w i
  else if i < 8*m+k*64 then w (8*m+(i-8*m)/64) * radix^((i-8*m)%64) else 0

def cells (P : Record.Plan) (c : Profile P) (h : Nat) (cast : Nat → F) (b : Bytes) :=
  collapse (widths P c).sum (SupportOpening.draws (.retained P c) h)
    (cast 256) (BitOpening.cells P c h cast b)

def request (m k : Nat) (cast : Nat → F) (z : List F) :=
  lift m k (cast 256) (ByteRound.eqWeights z)

theorem lift_byte (m k : Nat) (radix : F) (w : Vector F)
    {i j : Nat} (coin : i < k) (byte : j < 64) :
    lift m k radix w (8*m+i*64+j) = w (8*m+i) * radix^j := by
  rw [lift,if_neg (by omega),if_pos (by omega),Nat.add_assoc,Nat.add_sub_cancel_left,
    Nat.mul_comm i 64,Nat.mul_add_div (by decide : 0 < 64),
    Nat.div_eq_of_lt byte,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt byte]

theorem bit_weight (m k : Nat) (cast : Nat → F) (z : List F)
    {i : Nat} (bit : i < 8*m) :
    request m k cast z i = ByteRound.eqWeights z i := if_pos bit

theorem byte_weight (m k : Nat) (cast : Nat → F) (z : List F)
    {i j : Nat} (coin : i < k) (byte : j < 64) :
    request m k cast z (8*m+i*64+j) = ByteRound.eqWeights z (8*m+i) * (cast 256)^j :=
  lift_byte m k _ _ coin byte

private theorem block (radix : F) (v : Vector F) (i n : Nat) (w : F) :
    dot (fun j => v (i+j)) (fun j : Nat => w * radix^j) n =
      w * MaskedSuffix.word radix v i n := by
  induction n generalizing i w with
  | zero => simp only [dot,MaskedSuffix.word]; grind
  | succ n ih =>
    rw [WireOpening.dot_first]
    have shift : (fun j => v (i+(j+1))) = (fun j => v (i+1+j)) := by
      funext j
      rw [show i+(j+1) = i+1+j by omega]
    have coeff : (fun j : Nat => w * radix^(j+1)) = (fun j : Nat => w * radix * radix^j) := by
      funext j
      rw [Lean.Grind.Semiring.pow_succ]
      grind
    rw [shift,coeff,ih,MaskedSuffix.word,Nat.add_zero,Lean.Grind.Semiring.pow_zero]
    grind

theorem transpose (m k : Nat) (radix : F) (v w : Vector F) {n d : Nat}
    (raw : 8*m+k*64 ≤ n) (logical : 8*m+k ≤ d) :
    dot v (lift m k radix w) n = dot (collapse m k radix v) w d := by
  have bits (i : Nat) (le : i ≤ 8*m) :
      dot v (lift m k radix w) i = dot (collapse m k radix v) w i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [dot,dot,ih (by omega),lift,collapse,if_pos (show i < 8*m from le),if_pos (show i < 8*m from le)]
  have groups (i : Nat) (le : i ≤ k) :
      dot v (lift m k radix w) (8*m+i*64) = dot (collapse m k radix v) w (8*m+i) := by
    induction i with
    | zero => exact bits _ (Nat.le_refl _)
    | succ i ih =>
      have step : dot (fun j => v (8*m+i*64+j)) (fun j => lift m k radix w (8*m+i*64+j)) 64 =
          w (8*m+i) * MaskedSuffix.word radix v (8*m+i*64) 64 :=
        (PayloadBits.same _ (fun _ hj => lift_byte m k radix w (show i < k from le) hj)).trans
          (block ..)
      rw [Nat.succ_mul i,← Nat.add_assoc,PayloadBits.split_dot,step,ih (by omega),Nat.add_succ,dot,
        collapse,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  rw [PayloadBits.padded _ _ raw,PayloadBits.padded _ _ logical,groups k (Nat.le_refl _)]
  · intro i hi
    rw [collapse,if_neg (by omega),if_neg (by omega)]
    grind
  · intro i hi
    rw [lift,if_neg (by omega),if_neg (by omega)]
    grind

-- This linear query on the physical table implements the logical MLE.
-- The two tables generally have different dimensions.
theorem evaluation (m k : Nat) (cast : Nat → F) (v : Vector F) (z : List F)
    {n : Nat} (raw : 8*m+k*64 ≤ n) (room : 8*m+k ≤ 2^z.length) :
    dot v (request m k cast z) n =
      WireSumcheck.evaluate (collapse m k (cast 256) v) z :=
  (transpose _ _ _ _ _ raw room).trans (ByteRound.evaluate _ z)

theorem binding_iff (m k : Nat) (cast : Nat → F) (v : Vector F)
    (auth : WireSumcheck.Opening F) :
    MaskedCheck.Binding (PayloadBits.depth m k) auth (collapse m k (cast 256) v) ↔
      ∀ z y, z.length = PayloadBits.depth m k → auth z y →
        y = dot v (request m k cast z) (2^PayloadBits.depth m (k*64)) := by
  unfold MaskedCheck.Binding
  apply forall_congr'
  intro z
  apply forall_congr'
  intro y
  apply forall_congr'
  intro len
  rw [evaluation _ _ _ _ _ (PayloadBits.fits ..) (by rw [len]; exact PayloadBits.fits ..)]

private theorem window {v t : Vector F} (radix : F) (i j n : Nat)
    (eq : ∀ a < n, v (i+a) = t (j+a)) :
    MaskedSuffix.word radix v i n = MaskedSuffix.word radix t j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have head : v i = t j := eq 0 (by omega)
    rw [MaskedSuffix.word,MaskedSuffix.word,head,ih]
    intro a lt
    rw [show i+1+a = i+(a+1) by omega,show j+1+a = j+(a+1) by omega]
    exact eq _ (Nat.succ_lt_succ lt)

theorem encode (e : Air.Encoding F q) (payload : Bytes) (cs : List PublicMatrix.Coin) :
    let raw := SupportDot.bytes e.cast (cs.flatMap fun t => little 64 t.val)
    let physical := PayloadBits.encode e.cast payload (cs.length*64) raw
    collapse payload.length cs.length (e.cast 256) physical =
      PayloadBits.encode e.cast payload cs.length (vector (cs.map fun t => e.cast t.val)) := by
  intro raw physical
  funext i
  by_cases bit : i < 8*payload.length
  · simp only [collapse,physical,PayloadBits.encode,PayloadBits.withSuffix,if_pos bit]
  rw [collapse,if_neg bit,PayloadBits.encode,PayloadBits.withSuffix,if_neg bit]
  split
  · rename_i bound
    let j := i-8*payload.length
    have lt : j < cs.length := by unfold j; omega
    have same := MaskedSuffix.packed_word e [] cs j lt
    rw [List.nil_append,List.length_nil,Nat.zero_add] at same
    rw [vector,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some]
    refine Eq.trans (window (v:=physical) (t:=raw) _ _ (j*64) _ ?_) same
    intro a ha
    simp only [physical,PayloadBits.encode,PayloadBits.withSuffix]
    rw [if_neg (by omega),if_pos (by omega),Nat.add_assoc,Nat.add_sub_cancel_left]
  · rfl

variable {header b : Bytes} {x : PublicMatrix.Witness (.retained P c) h}

-- Decode the physical input once. Its packed fields are exactly the
-- reduced coins of the logical table, in the same public order.
theorem packed (e : Air.Encoding F q) (hit : SupportBody.read P c h header b = some x) :
    cells P c h e.cast b = PayloadBits.encode e.cast (b.take (widths P c).sum)
      (SupportOpening.draws (.retained P c) h)
      (vector ((SupportFrame.packed x).map (fun t => e.cast t.val))) := by
  obtain ⟨_,_,_,rfl⟩ := SupportBody.read_iff.mp hit
  let payload := encodeFor P c.allow c.bytes (Record.values x.record.words)
  let cs := SupportFrame.packed x
  let raw := cs.flatMap (fun t => little 64 t.val)
  have pre : (payload ++ raw).take (widths P c).sum = payload := by
    rw [← encode_size c (Record.values x.record.words)]
    exact List.take_left
  have tail : (payload ++ raw).drop (widths P c).sum = raw := by
    rw [← encode_size c (Record.values x.record.words)]
    exact List.drop_left
  have eq := encode e payload cs
  have n : payload.length = (widths P c).sum := encode_size c _
  have k : cs.length = SupportOpening.draws (.retained P c) h := SupportFrame.packed_length _
  simp only [n,k] at eq
  change cells P c h e.cast (payload ++ raw) =
    PayloadBits.encode e.cast ((payload ++ raw).take (widths P c).sum) _ _
  simp only [cells,BitOpening.cells,BitOpening.suffix,pre,tail]
  exact eq

theorem terminal (Q : Modulus) (hit : SupportBody.read P c h header b = some x)
    {z : List (Residue Q)} (len : z.length = depth P c h) :
    let m := (widths P c).sum
    let k := SupportOpening.draws (.retained P c) h
    let e := encoding Q
    dot (BitOpening.cells P c h e.cast b) (request m k e.cast z) (2^BitOpening.depth P c h) =
      WordTerminal.terminal e.cast (b.take m) k z (LateMask.reduce Q (SupportFrame.packed x)) := by
  intro m k e
  refine (evaluation m k e.cast _ z (PayloadBits.fits m (k*64))
    (by rw [len]; exact PayloadBits.fits m k)).trans ?_
  change WireSumcheck.evaluate (cells P c h e.cast b) z = _
  rw [packed e hit]
  rfl

-- The low bit of byte 0 and the highest digit of coin 1. A short
-- logical path gives both of them nonzero weight.
#guard Id.run do
  let cast := fun i : Nat => (i : Rat)
  let z := [2,3,4,5].map cast
  let raw := List.replicate 127 (0 : UInt8) ++ [3]
  let v := PayloadBits.encode cast [1] 128 (SupportDot.bytes cast raw)
  let weights := request 1 2 cast z
  let logical := PayloadBits.encode cast [1] 2 (vector [0,3*256^63])
  return weights 0 == ByteRound.eqWeights z 0 &&
    weights 135 == ByteRound.eqWeights z 9 * 256^63 && weights 135 != 0 &&
    weights 136 == 0 && dot v weights 256 == WireSumcheck.evaluate logical z

#print axioms bit_weight
#print axioms byte_weight
#print axioms transpose
#print axioms evaluation
#print axioms binding_iff
#print axioms packed
#print axioms terminal
end No.WordWeights
