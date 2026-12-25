import Std

/- Finite observations of the decoder's bit tape. The backing words are
   supplied data. A missing word denotes a request for more input, with
   no assumption about how the generator supplies it. -/
namespace No.BitTape

structure Tape where
  bits : Array Bool
  used : Nat
  word : UInt64
  left : Nat
  words : List UInt64
  deriving Repr

def Tape.Valid (s : Tape) := s.used ≤ s.bits.size ∧ s.left ≤ 64

def fromWords (ws : List UInt64) : Tape := ⟨#[],0,0,0,ws⟩

def digit (word : UInt64) (i : Nat) := ((word >>> i.toUInt64) &&& 1) == 1

def unread (word : UInt64) : Nat → List Bool
  | 0 => []
  | i+1 => digit word i :: unread word i

def stream (s : Tape) :=
  s.bits.toList.drop s.used ++ unread s.word s.left ++ s.words.flatMap (unread · 64)

private def fresh (s : Tape) (word : UInt64) (i : Nat) (words : List UInt64) :=
  let b := digit word i
  (b,Tape.mk (s.bits.push b) (s.used+1) word i words)

def bit (s : Tape) : Option (Bool × Tape) :=
  if h : s.used < s.bits.size then
    some (s.bits[s.used],{s with used := s.used+1})
  else
    match s.left with
    | i+1 => some (fresh s s.word i s.words)
    | 0 =>
      match s.words with
      | [] => none
      | w::ws => some (fresh s w 63 ws)

-- The permutation never restarts its bit tape. Clearing the buffer
-- is valid only after consuming it, and must preserve the current word.
def discard (s : Tape) :=
  if s.used = s.bits.size then {s with bits := #[],used := 0} else s

theorem discard_ok {s : Tape} (valid : s.Valid) : (discard s).Valid ∧ stream (discard s) = stream s := by
  unfold discard
  split
  · next empty =>
    simp [Tape.Valid,stream,empty,valid.2]
  · exact ⟨valid,rfl⟩

theorem step {s b t} (valid : Tape.Valid s) (ok : bit s = some (b,t)) :
    t.Valid ∧ stream s = b :: stream t := by
  unfold bit at ok
  split at ok
  · next inside =>
    cases ok
    refine ⟨⟨inside,valid.2⟩,?_⟩
    rw [stream,List.drop_eq_getElem_cons (by simpa using inside)]
    simp [stream]
  next out =>
    have used := Nat.le_antisymm valid.1 (Nat.le_of_not_gt out)
    have enough := valid.2
    have prior : s.bits.toList.drop s.bits.size = [] := List.drop_eq_nil_of_le (by simp)
    have reset (b) : (s.bits.push b).toList.drop (s.bits.size+1) = [] :=
      List.drop_eq_nil_of_le (by simp)
    cases rem : s.left with
    | zero =>
      cases more : s.words with
      | nil => simp [rem,more] at ok
      | cons word tail =>
        simp only [rem,more,fresh,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        refine ⟨by simp [Tape.Valid,used],?_⟩
        simp only [stream,used,prior,reset,rem,more,List.flatMap_cons,List.nil_append]
        rfl
    | succ i =>
      simp only [rem,fresh,Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      refine ⟨by simp [Tape.Valid,used]; omega,?_⟩
      simp only [stream,used,prior,reset,rem,List.nil_append]
      rfl

theorem unavailable {s : Tape} (valid : s.Valid) : bit s = none ↔ stream s = [] := by
  constructor
  · intro empty
    unfold bit at empty
    split at empty
    · contradiction
    next out =>
      have used := Nat.le_antisymm valid.1 (Nat.le_of_not_gt out)
      cases left : s.left <;> cases more : s.words <;> simp_all [stream,unread]
  · intro empty
    cases drawn : bit s with
    | none => rfl
    | some pair =>
      obtain ⟨b,t⟩ := pair
      rw [(step valid drawn).2] at empty
      contradiction

def width (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

theorem width_eq {n w : Nat} (large : 1 < n) (fits : n < 2^w) :
    width n = w - (BitVec.ofNat w (n-1)).clz.toNat := by
  let a := BitVec.ofNat w (n-1)
  have got : a.toNat = n-1 := Nat.mod_eq_of_lt (by omega)
  have pos : 0 < w := by cases w <;> simp_all
  have nonzero : a ≠ 0#w := by
    intro h
    rw [h,BitVec.toNat_ofNat] at got
    simp at got
    omega
  have low := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero pos nonzero
  have high := BitVec.toNat_lt_two_pow_sub_clz (x:=a)
  rw [got,← Nat.le_log2 (by omega)] at low
  rw [got,← Nat.log2_lt (by omega)] at high
  rw [width,if_neg (by omega)]
  change _ = w - a.clz.toNat
  omega

theorem width_bound {n} (pos : 0 < n) :
    n ≤ 2^width n ∧ (1 < n → 2^width n < 2*n) := by
  by_cases one : n = 1
  · simp [one,width]
  rw [width,if_neg (by omega)]
  have upper := Nat.lt_log2_self (n:=n-1)
  have lower := Nat.log2_self_le (n:=n-1) (by omega)
  rw [Nat.pow_succ]
  rw [Nat.pow_succ] at upper
  omega

def push (v : Nat) (b : Bool) := 2*v+b.toNat
def number (bits : List Bool) := bits.foldl push 0

def encode : Nat → Nat → List Bool
  | 0,_ => []
  | w+1,v => encode w (v/2) ++ [v%2 == 1]

theorem encode_length (w v) : (encode w v).length = w := by
  induction w generalizing v <;> simp [encode, *]

theorem number_snoc (xs : List Bool) (b : Bool) :
    number (xs ++ [b]) = 2 * number xs + b.toNat := by
  rw [number,List.foldl_append]
  rfl

theorem decode {w v} (small : v < 2^w) : number (encode w v) = v := by
  induction w generalizing v with
  | zero => simp at small; subst v; rfl
  | succ w ih =>
    rw [Nat.pow_succ] at small
    rw [encode,number,List.foldl_append]
    change push (number _) _ = _
    rw [ih (by omega),push]
    cases h : v%2 == 1 <;> simp at h ⊢ <;> omega

theorem canonical (bits : List Bool) :
    number bits < 2^bits.length ∧ encode bits.length (number bits) = bits := by
  rw [← List.reverse_reverse bits]
  induction bits.reverse with
  | nil => exact ⟨by decide,rfl⟩
  | cons b bs ih =>
    rw [List.reverse_cons,List.length_append,List.length_singleton,number_snoc,encode,Nat.pow_succ]
    obtain ⟨bound,same⟩ := ih
    have half : (2*number bs.reverse+b.toNat)/2 = number bs.reverse := by
      cases b <;> simp <;> omega
    have low : ((2*number bs.reverse+b.toNat)%2 == 1) = b := by
      cases b <;> simp <;> omega
    rw [half,low,same]
    exact ⟨by cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega,rfl⟩

def take (s : Tape) : Nat → Nat → Option (Nat × Tape)
  | 0,v => some (v,s)
  | w+1,v => do
    let (b,t) ← bit s
    take t w (push v b)

theorem taken {s t : Tape} {w v z} (valid : s.Valid) (hit : take s w v = some (z,t)) :
    t.Valid ∧ ∃ bits, bits.length = w ∧ stream s = bits ++ stream t ∧ bits.foldl push v = z := by
  induction w generalizing v s with
  | zero => cases hit; exact ⟨valid,[],rfl,rfl,rfl⟩
  | succ w ih =>
    obtain ⟨⟨b,u⟩,read,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨good,source⟩ := step valid read
    obtain ⟨endOK,xs,len,suffix,val⟩ := ih good rest
    exact ⟨endOK,b::xs,by simp [len],by rw [source,suffix]; rfl,val⟩

theorem supplied {s : Tape} {bits tail} (valid : s.Valid)
    (data : stream s = bits ++ tail) (v) :
    ∃ t, take s bits.length v = some (bits.foldl push v,t) ∧ t.Valid ∧ stream t = tail := by
  induction bits generalizing s v with
  | nil => exact ⟨_,rfl,valid,data⟩
  | cons b bs ih =>
    cases read : bit s with
    | none => rw [(unavailable valid).mp read] at data; contradiction
    | some pair =>
      obtain ⟨c,u⟩ := pair
      obtain ⟨good,cons⟩ := step valid read
      rw [cons,List.cons_append] at data
      obtain ⟨rfl,rest⟩ := List.cons.inj data
      obtain ⟨t,got,ok,left⟩ := ih good rest (push v c)
      exact ⟨t,by simp [take,read,got],ok,left⟩

-- A bound of one consumes no bit. Otherwise a rejected attempt uses
-- at least one available bit. The finite observer cannot run out of
-- iterations while another complete attempt is still present.
def available (s : Tape) := s.bits.size - s.used + s.left + 64*s.words.length

private theorem unread_length (w n) : (unread w n).length = n := by
  induction n <;> simp [unread, *]

theorem available_eq (s : Tape) : available s = (stream s).length := by
  simp only [available,stream,List.length_append,List.length_drop,Array.length_toList,
    unread_length,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  omega

private def loop (n : Nat) (s : Tape) : Nat → Option (Nat × Tape)
  | 0 => none
  | fuel+1 => do
    let (v,t) ← take s (width n) 0
    if v < n then some (v,t) else loop n t fuel

def below (n : Nat) (s : Tape) :=
  if n = 0 then none else loop n s (available s+1)

theorem singleton (s : Tape) : below 1 s = some (0,s) := by
  rw [below,if_neg (by decide),loop]
  rfl

def Rejected (n : Nat) (xs : List Nat) :=
  ∀ v ∈ xs, n ≤ v ∧ v < 2^width n

def packet (n : Nat) (misses : List Nat) (value : Nat) :=
  (misses ++ [value]).flatMap (encode (width n))

theorem packet_length (n xs v) : (packet n xs v).length = (xs.length+1)*width n := by
  simp [packet,List.length_flatMap,encode_length,List.map_const',List.sum_replicate_nat,Nat.add_mul]

private theorem observed {s t : Tape} {n i fuel} (valid : s.Valid)
    (ok : loop n s fuel = some (i,t)) :
    t.Valid ∧ i < n ∧ ∃ misses, Rejected n misses ∧ stream s = packet n misses i ++ stream t := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨⟨z,u⟩,attempt,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨usable,bs,len,read,measured⟩ := taken valid attempt
    change number bs = z at measured
    obtain ⟨bounded,spelled⟩ := canonical bs
    rw [len,measured] at spelled bounded
    rw [← spelled] at read
    dsimp only at more
    split at more
    · next accepted =>
      cases more
      exact ⟨usable,accepted,[],by simp [Rejected],by simpa [packet] using read⟩
    · obtain ⟨endOK,inside,misses,rejected,rest⟩ := ih usable more
      refine ⟨endOK,inside,z::misses,List.forall_mem_cons.mpr ⟨⟨by omega,bounded⟩,rejected⟩,?_⟩
      simp [read,rest,packet]

theorem consumed {s t : Tape} {n i} (valid : s.Valid) (ok : below n s = some (i,t)) :
    t.Valid ∧ i < n ∧ ∃ misses, Rejected n misses ∧ stream s = packet n misses i ++ stream t := by
  unfold below at ok
  split at ok
  · contradiction
  · exact observed valid ok

-- Every intermediate multiply-by-two and add is a prefix of one
-- fixed-width candidate. It remains representable in the slot type.
theorem prefix_fits {w n : Nat} (large : 1 < n) (fits : n < 2^w)
    {bs : List Bool} (limit : bs.length ≤ width n) : number bs < 2^w := by
  apply Nat.lt_of_lt_of_le (canonical bs).1
  exact Nat.pow_le_pow_right (by decide) (by rw [width_eq large fits] at limit; omega)

private theorem encoded {s : Tape} {v w tail} (valid : s.Valid)
    (data : stream s = encode w v ++ tail) (fits : v < 2^w) :
    ∃ t, take s w 0 = some (v,t) ∧ t.Valid ∧ stream t = tail := by
  obtain ⟨t,read,usable,left⟩ := supplied valid data 0
  change take s _ 0 = some (number _,t) at read
  rw [encode_length,decode fits] at read
  exact ⟨t,read,usable,left⟩

private theorem parse {s : Tape} {n i misses fuel tail} (valid : s.Valid)
    (inside : i < n) (noise : Rejected n misses) (room : misses.length < fuel)
    (data : stream s = packet n misses i ++ tail) :
    ∃ t, loop n s fuel = some (i,t) ∧ stream t = tail := by
  induction misses generalizing fuel s with
  | nil =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp [packet] at data
      obtain ⟨t,read,_,left⟩ := encoded valid data
        (Nat.lt_of_lt_of_le inside (width_bound (by omega : 0 < n)).1)
      exact ⟨t,by simp [loop,read,inside],left⟩
  | cons j js ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨⟨miss,fits⟩,rest⟩ := List.forall_mem_cons.mp noise
      have eq : packet n (j::js) i = encode (width n) j ++ packet n js i := rfl
      rw [eq,List.append_assoc] at data
      obtain ⟨u,read,usable,left⟩ := encoded valid data fits
      obtain ⟨t,hit,endOfData⟩ := ih usable rest (by simpa using room) left
      exact ⟨t,by simpa [loop,read,Nat.not_lt_of_ge miss] using hit,endOfData⟩

theorem below_iff {s : Tape} {n i tail} (valid : s.Valid) :
    (∃ t, below n s = some (i,t) ∧ stream t = tail) ↔
      i < n ∧ ∃ misses, Rejected n misses ∧ stream s = packet n misses i ++ tail := by
  constructor
  · rintro ⟨t,draw,rfl⟩
    exact (consumed valid draw).2
  · rintro ⟨inside,misses,noise,data⟩
    rw [below,if_neg (by omega)]
    apply parse valid inside noise _ data
    rw [available_eq,data,List.length_append,packet_length]
    by_cases single : n = 1
    · have empty : misses = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j mem
        have impossible := noise j mem
        simp [single,width] at impossible
        omega
      simp [empty]
    · have widthPos : 0 < width n := by rw [width,if_neg (by omega)]; omega
      have := Nat.le_mul_of_pos_right (misses.length+1) widthPos
      omega

theorem digit_eq (word : UInt64) {i : Nat} (small : i < 64) :
    digit word i = word.toNat.testBit i := by
  have cast : i.toUInt64.toNat = i := by
    rw [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  rw [digit,Bool.eq_iff_iff,beq_iff_eq,← UInt64.toNat_inj,UInt64.toNat_and,
    UInt64.toNat_shiftRight,cast,Nat.mod_eq_of_lt small,Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  change (word.toNat / 2^i &&& 1 = 1) ↔ _
  rw [Nat.and_one_is_mod]

theorem start_value (bs : List Bool) (v : Nat) :
    bs.foldl push v = v * 2^bs.length + number bs := by
  induction bs generalizing v with
  | nil => simp [number]
  | cons b bs ih =>
    conv => rhs; rw [number,List.foldl_cons,ih]
    rw [List.foldl_cons,ih,List.length_cons,Nat.pow_succ]
    simp only [push]
    grind

theorem number_append (as bs) :
    number (as ++ bs) = number as * 2^bs.length + number bs := by
  rw [number,List.foldl_append,start_value]
  rfl

theorem number_cons (b : Bool) (xs) :
    number (b::xs) = b.toNat * 2^xs.length + number xs := by
  rw [number,List.foldl_cons,start_value]
  simp [push]

theorem number_padding (n : Nat) :
    number (List.replicate n false) = 0 ∧ number (List.replicate n true) + 1 = 2^n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    simp only [List.replicate_succ,number_cons,List.length_replicate,Nat.pow_succ]
    simp; omega

-- A partially used word retains exactly its low bits, highest first.
theorem unread_value (w : UInt64) {i} (fits : i ≤ 64) :
    number (unread w i) = w.toNat % 2^i := by
  induction i with
  | zero => simp [number,unread,Nat.mod_one]
  | succ i ih =>
    have low : (digit w i).toNat = w.toNat / 2^i % 2 := by
      rw [digit_eq _ (by omega),Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : w.toNat / 2^i % 2 = 1
      · simp [h]
      · simp [show w.toNat / 2^i % 2 = 0 by omega]
    rw [unread,number,List.foldl_cons,start_value,unread_length,ih (by omega),
      Nat.pow_succ,Nat.mod_mul,push,low]
    simp [Nat.add_comm,Nat.mul_comm]

-- Enumerate only in the counting specification. Every legal slot
-- has the same number of bit prefixes with a fixed retry count.
private def misses (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range' n (2^width n-n)).flatMap (fun j => (misses n k).map (j :: ·))

private theorem member (n k : Nat) (xs : List Nat) :
    xs ∈ misses n k ↔ xs.length = k ∧ Rejected n xs := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [misses,Rejected]
  | succ k ih =>
    rw [misses]
    have possible (j) : j ∈ List.range' n (2^width n-n) ↔ n ≤ j ∧ j < 2^width n := by
      simp only [List.mem_range',Nat.one_mul]
      exact ⟨fun ⟨i,h,e⟩ => by omega,fun _ => ⟨j-n,by omega,by omega⟩⟩
    cases xs <;> simp [List.mem_flatMap,List.mem_map,possible,ih,Rejected]
    grind

private theorem distinct (n k : Nat) : (misses n k).Nodup := by
  induction k with
  | zero => simp [misses]
  | succ k ih =>
    rw [misses,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map]
      exact ih.imp (by simp)
    · apply (List.nodup_range' 1).imp
      intro i j ne x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fun h => ne (List.cons.inj h).1

private theorem chunks {w : Nat} {xs ys : List Nat} (len : xs.length = ys.length)
    (left : ∀ i ∈ xs, i < 2^w) (right : ∀ i ∈ ys, i < 2^w)
    (same : xs.flatMap (encode w) = ys.flatMap (encode w)) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      rw [List.flatMap_cons,List.flatMap_cons] at same
      obtain ⟨head,tail⟩ := List.append_inj same (by simp [encode_length])
      obtain ⟨lo,later⟩ := List.forall_mem_cons.mp left
      obtain ⟨hi,rest⟩ := List.forall_mem_cons.mp right
      have e := congrArg number head
      rw [decode lo,decode hi] at e
      rw [e, ih (by simpa using len) later rest tail]

def packets (n retries value : Nat) :=
  (misses n retries).map (fun xs => packet n xs value)

theorem packets_iff {n retries value raw} :
    raw ∈ packets n retries value ↔
      ∃ xs, xs.length = retries ∧ Rejected n xs ∧ packet n xs value = raw := by
  simp only [packets,List.mem_map,member,and_assoc]

theorem equally_many {n value : Nat} (legal : value < n) (retries : Nat) :
    (packets n retries value).Nodup ∧
    (packets n retries value).length = (2^width n-n)^retries ∧
    ∀ raw ∈ packets n retries value, raw.length = (retries+1)*width n ∧
      ∀ s : Tape, s.Valid → ∀ tail, stream s = raw ++ tail →
        ∃ t, below n s = some (value,t) ∧ stream t = tail := by
  have bound := Nat.lt_of_lt_of_le legal (width_bound (by omega : 0 < n)).1
  have fit {xs} (present : xs ∈ misses n retries) :
      ∀ v ∈ xs ++ [value], v < 2^width n := by
    intro v inside
    rcases List.mem_append.mp inside with noise | last
    · exact ((member ..).mp present).2 v noise |>.2
    · simpa [List.mem_singleton.mp last] using bound
  refine ⟨?_,?_,?_⟩
  · rw [packets,List.Nodup,List.pairwise_map]
    apply (distinct n retries).imp_of_mem
    intro xs ys left right ne eq
    apply ne
    have same : xs ++ [value] = ys ++ [value] :=
      chunks (by simp [((member ..).mp left).1,((member ..).mp right).1])
        (fit left) (fit right) eq
    exact List.append_cancel_right same
  · simp only [packets,List.length_map]
    clear fit
    induction retries with
    | zero => simp [misses]
    | succ k ih =>
      simp [misses,List.length_flatMap,ih,List.map_const',List.sum_replicate_nat,Nat.pow_succ,Nat.mul_comm]
  · intro raw mem
    obtain ⟨xs,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨len,rejected⟩ := (member ..).mp h
    exact ⟨by rw [packet_length,len],fun _ valid _ streamEq =>
      (below_iff valid).mpr ⟨legal,xs,rejected,streamEq⟩⟩

#print axioms discard_ok
#print axioms number_snoc
#print axioms number_cons
#print axioms number_append
#print axioms number_padding
#print axioms digit_eq
#print axioms unread_value
#print axioms packets_iff
#print axioms step
#print axioms unavailable
#print axioms width_eq
#print axioms width_bound
#print axioms decode
#print axioms canonical
#print axioms taken
#print axioms supplied
#print axioms available_eq
#print axioms singleton
#print axioms consumed
#print axioms prefix_fits
#print axioms below_iff
#print axioms equally_many
end No.BitTape
