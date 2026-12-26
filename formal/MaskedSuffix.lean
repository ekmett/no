import MaskedAD

/- Word-linear requests use one field value per 64 suffix entries. A
   canonical coin represents that value in this field alone. This does
   not replace the original vector in a byte polynomial evaluation. -/
namespace No.MaskedSuffix
open Encoding RetainedRecord PaddingMask PrimeField
open WireSumcheck (Vector vector)
open MaskedAD (request response)
open PublicMatrix (Witness Coin)
set_option exponentiation.threshold 512

variable {F : Type} [Lean.Grind.Field F] {q h : Nat} {P : Record.Plan} {c : Profile P}

-- The first entry is the low digit. This function accepts arbitrary
-- field elements, including entries outside the image of UInt8.
def word (radix : F) (v : Vector F) : Nat → Nat → F
  | _, 0 => 0
  | i, n+1 => v i + radix * word radix v (i+1) n

private def applyAt (v : Vector F) : Nat → List F → F
  | _, [] => 0
  | i, w::ws => w * v i + applyAt v (i+1) ws

private theorem apply_dot (v : Vector F) (ws : List F) (i k : Nat) (len : ws.length ≤ k) :
    Wiring.dot (fun j => v (i+j)) (vector ws) k = applyAt v i ws := by
  induction k generalizing i ws with
  | zero => simp at len; subst ws; rfl
  | succ k ih =>
    rw [WireOpening.dot_first]
    have shift : (fun j => v (i+(j+1))) = fun j => v (i+1+j) := by
      funext j
      rw [show i+(j+1) = i+1+j by omega]
    rw [shift]
    cases ws with
    | nil =>
      change 0 * v i + Wiring.dot _ (vector []) k = _
      rw [ih [] _ (by simp),applyAt,applyAt]; grind
    | cons w ws =>
      change w * v i + Wiring.dot _ (vector ws) k = _
      rw [ih ws _ (Nat.le_of_succ_le_succ len),applyAt]

private theorem append (v : Vector F) (i : Nat) (xs ys : List F) :
    applyAt v i (xs ++ ys) = applyAt v i xs + applyAt v (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [applyAt]; grind
  | cons x xs ih =>
    rw [List.cons_append,applyAt,ih,applyAt,List.length_cons,
      show i+(xs.length+1) = i+1+xs.length by omega]
    grind

private theorem zeros (v : Vector F) (i n : Nat) :
    applyAt v i (List.replicate n 0) = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,applyAt,ih]; grind

private theorem scale (cast : Nat → F) (v : Vector F) (i n : Nat) (w : F) :
    applyAt v i (WireOpening.block cast n w) = w * word (cast 256) v i n := by
  induction n generalizing i w with
  | zero => simp [WireOpening.block,applyAt,word]; grind
  | succ n ih => rw [WireOpening.block,applyAt,ih,word]; grind

private theorem payload {v t : Vector F} (ws : List F) (i : Nat)
    (agree : ∀ j < ws.length, v (i+j) = t (i+j)) : applyAt v i ws = applyAt t i ws := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih =>
    rw [applyAt,applyAt,show v i = t i from agree 0 (by simp),ih]
    intro j lt
    rw [show i+1+j = i+(j+1) by omega]
    exact agree (j+1) (Nat.succ_lt_succ lt)

private theorem reserve {v t : Vector F} (cast : Nat → F) (n : Nat) (u : F) (rs : List F)
    (i : Nat) (same : ∀ j < rs.length,
      word (cast 256) v (i+j*64) 64 = word (cast 256) t (i+j*64) 64) :
    applyAt v i (MaskedAD.reserve cast n u rs) = applyAt t i (MaskedAD.reserve cast n u rs) := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    simp only [MaskedAD.reserve,List.flatMap_cons,append,WireOpening.block_length,scale]
    have head := same 0 (by simp)
    simp only [Nat.zero_mul,Nat.add_zero] at head
    unfold MaskedAD.reserve at ih
    rw [head,ih]
    intro j lt
    rw [show i+64+j*64 = i+(j+1)*64 by omega]
    exact same (j+1) (Nat.succ_lt_succ lt)

-- A simultaneous congruence for all three column dots. The suffix
-- condition stops before the first odd lane. No condition on the
-- right-hand padding of the evaluation cube is needed.
theorem response_congr (P : Record.Plan) (c : Profile P) (h : Nat) (v t : Vector F)
    (cast : Nat → F) (agree : ∀ i < (widths P c).sum, v i = t i)
    (same : ∀ j < 3*h,
      word (cast 256) v ((widths P c).sum+j*64) 64 =
      word (cast 256) t ((widths P c).sum+j*64) 64)
    (s : Schedule F) (count : s.reserve.length = h) (u : F) :
    response P c h s cast u v = response P c h s cast u t := by
  have eq (j) : Wiring.dot v (vector (request P c h s cast u j)) (2^SupportDot.depth P c h) =
      Wiring.dot t (vector (request P c h s cast u j)) (2^SupportDot.depth P c h) := by
    have eval (w : Vector F) :
        Wiring.dot w (vector (request P c h s cast u j)) (2^SupportDot.depth P c h) =
          applyAt w 0 (request P c h s cast u j) := by
      simpa only [Nat.zero_add] using apply_dot w (request P c h s cast u j) 0
        (2^SupportDot.depth P c h) (by rw [MaskedAD.length P c count]; exact SupportDot.fits ..)
    have head := payload (v:=v) (t:=t)
      (RetainedOpening.request P c.allow c.bytes cast s.n s.active u (MaskedAD.slot j)) 0
      (by simp only [MaskedAD.head_length,Nat.zero_add]; exact agree)
    have col (k : Nat) (lt : k < 3) := reserve (v:=v) (t:=t) cast s.n u s.reserve
      ((widths P c).sum + (k*h)*64) (by
        intro i hi
        rw [show (widths P c).sum+k*h*64+i*64 = (widths P c).sum+(k*h+i)*64 by omega]
        apply same
        have := Nat.mul_le_mul_right h (show k ≤ 2 by omega)
        omega)
    rw [eval,eval,request,append,append t 0,head]
    have x := col 0 (by decide)
    have y := col 1 (by decide)
    have z := col 2 (by decide)
    simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul,Nat.two_mul,Nat.add_mul] at x y z
    cases j <;> simp only [MaskedAD.columns,append,zeros,List.length_replicate,Nat.zero_add,
      MaskedAD.head_length,MaskedAD.reserve_length,count,List.length_append,x,y,z]
  simp only [response,eq]

private theorem word_bytes (e : Air.Encoding F q) (pre bs tail : Bytes) :
    word (e.cast 256) (SupportDot.bytes e.cast (pre ++ (bs ++ tail))) pre.length bs.length =
      e.cast (decode bs) := by
  induction bs generalizing pre with
  | nil => exact (WireOpening.zero_cast e).symm
  | cons b bs ih =>
    have tailEq := ih (pre ++ [b])
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at tailEq
    have first : SupportDot.bytes e.cast (pre ++ b :: (bs ++ tail)) pre.length = e.cast b.toNat := by
      rw [SupportDot.bytes,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl
    rw [List.length_cons,word,List.cons_append,tailEq,first,decode,e.add,e.mul]

private theorem packed_word (e : Air.Encoding F q) (pre : Bytes) (cs : List Coin)
    (j : Nat) (lt : j < cs.length) :
    word (e.cast 256) (SupportDot.bytes e.cast (pre ++ cs.flatMap (fun t => little 64 t.val)))
        (pre.length+j*64) 64 = e.cast cs[j].val := by
  have split := List.take_append_drop j cs
  rw [List.drop_eq_getElem_cons lt] at split
  let put := fun t : Coin => little 64 t.val
  have eq := word_bytes e (pre ++ (cs.take j).flatMap put) (put cs[j])
    ((cs.drop (j+1)).flatMap put)
  have len : ((cs.take j).flatMap put).length = j*64 := by
    simp [put,List.length_flatMap,little_length,List.map_const',
      Nat.min_eq_left (Nat.le_of_lt lt)]
  have bound : cs[j].val < 256^64 := cs[j].isLt
  rw [List.length_append,len,List.append_assoc,← List.flatMap_cons,← List.flatMap_append,split] at eq
  simpa only [put,little_length,roundtrip bound] using eq

variable (sel : NativeProjection.Selection)
  (v : Vector (Residue sel.field))

-- This representation may depend on the selected field. It supplies
-- no distributional statement about coins, and no preselection bytes.
def representative (x : Residue sel.field) : Coin :=
  ⟨val sel.field x, Nat.lt_trans (val_lt sel.field x) (Nat.lt_trans
    (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1 (by decide))⟩

def pack (pre n : Nat) : List Coin :=
  List.ofFn fun i : Fin n =>
    representative sel (word ((encoding sel.field).cast 256) v (pre+i.val*64) 64)

theorem realize_word (pre : Bytes) (n j : Nat) (lt : j < n) :
    let e := encoding sel.field
    let cs := pack sel v pre.length n
    word (e.cast 256) (SupportDot.bytes e.cast (pre ++ cs.flatMap (fun t => little 64 t.val)))
      (pre.length+j*64) 64 = word (e.cast 256) v (pre.length+j*64) 64 := by
  intro e cs
  rw [packed_word e pre cs j (by simp [cs,pack,lt])]
  simp only [cs,pack,List.getElem_ofFn,representative,e,cast_val]

variable {payload : Bytes} {ins xs : List Nat}

-- One witness per field works simultaneously for every query. Its
-- retained record is determined by the same prefix in every field.
theorem realize (sel : NativeProjection.Selection) (h : Nat) (header : Bytes)
    (r : reconstructWith P c payload = some (ins,xs))
    (v : Vector (Residue sel.field))
    (agree : ∀ i < payload.length, v i = SupportDot.bytes (encoding sel.field).cast payload i) :
    ∃ x : Witness (.retained P c) h,
      x.record = Rows.Witness.ofRead r ∧
      SupportBody.read P c h header (SupportBody.body x) = some x ∧
      ∀ (s : Schedule (Residue sel.field)), s.Valid →
        ∀ (count : s.reserve.length = h) (u), u^s.n ≠ 1 →
          response P c h s (encoding sel.field).cast u v =
            MaskedWire.respond s x.record (encoding sel.field).cast
              (PublicMatrix.coins x s (encoding sel.field).cast count) u := by
  let e := encoding sel.field
  let n := SupportOpening.draws (.retained P c) h
  let cs := pack sel v payload.length n
  let x := SupportFrame.witness header (Rows.Witness.ofRead r) h cs
  obtain ⟨ok,_,eq,_⟩ := priorWith r
  have len : payload.length = (widths P c).sum := by rw [← eq,encode_size]
  have hit : SupportBody.read P c h header (SupportBody.body x) = some x :=
    SupportBody.read_iff.mpr ⟨ok,rfl,SupportFrame.zero_padding _ _ _ _,rfl⟩
  have packed : SupportBody.body x = payload ++ cs.flatMap (fun t => little 64 t.val) := by
    have size : cs.length = SupportOpening.draws (.retained P c) h := List.length_ofFn
    rw [SupportBody.body,show x.record.words = xs from rfl,eq,
      SupportFrame.packed_eq header (Rows.Witness.ofRead r) size]
  refine ⟨x,rfl,hit,?_⟩
  intro s valid count u away
  rw [← MaskedAD.response_eq hit e valid count away,packed]
  refine response_congr _ _ _ _ _ _ ?_ ?_ s count u
  · intro i small
    have lt : i < payload.length := by omega
    rw [agree i lt,SupportDot.bytes,SupportDot.bytes,List.getElem?_append_left lt]
  · intro j small
    rw [← len]
    exact (realize_word sel v payload n j (by unfold n SupportOpening.draws; omega)).symm

#print axioms response_congr
#print axioms realize_word
#print axioms realize
end No.MaskedSuffix
