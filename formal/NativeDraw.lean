import CausalFri
import NativePrior

/- The history at a fresh request is fixed. Assume the conditional
   mass bound only for the raw XOF bytes at this address, before any
   filtering by the verifier or the later search. -/
namespace No.NativeDraw
open Encoding FreshDraw PrimeField NativeFri NativeAddress NativeProjection

variable {Ω α β : Type} {s : List Ω} {hashes : Ω → Suite}

def decodeWords (bs : Bytes) :=
  (BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) bs).getD []

def reply {F : Type} [Lean.Grind.Field F] (hash : Suite) (addr : Address) (k : Nat) (g z : F) :=
  let xs := decodeWords (hash.b3 addr.bytes (512*4))
  (CheckedPaths.picked k xs).map fun i => z*g^i

theorem starts_eq {hash : Suite} {fuel : Nat} {sel : Selection} {pin proof : Bytes}
    {statement : String} {t : Transcript sel.field}
    (ok : readChecked hash fuel sel.passed pin statement proof = some t) :
    NativeRetry.starts t = reply hash (paths pin t) (t.header.size.log2-1) t.g t.shift := by
  have parsed := (framed (checked_iff.mp ok).1).sampled.2
  unfold reply decodeWords
  rw [parsed]
  rfl

private theorem transfer {d : Nat} {read : Ω → α} {f : α → β}
    (law : Fresh s read d)
    (inj : ∀ i ∈ s, ∀ j ∈ s, f (read i) = f (read j) → read i = read j) :
    Fresh s (fun ω => f (read ω)) d := by
  intro x
  by_cases hit : ∃ i ∈ s, f (read i) = x
  · obtain ⟨i,mem,rfl⟩ := hit
    apply Nat.le_trans _ (law (read i))
    exact Nat.mul_le_mul_left _ (Distance.mono fun j h => inj j h i mem)
  · rw [Distance.count_zero (fun i h eq => hit ⟨i,h,eq⟩),Nat.mul_zero]
    exact Nat.zero_le _

private theorem half {bs : Bytes} (len : bs.length = 16) :
    little 16 (Fin.ofNat (2^128) (decode bs)).val = bs := by
  have small := Encoding.decode_lt bs
  rw [len] at small
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt small,← len,Encoding.little_decode]

theorem pair_inverse {bs : Bytes} (len : bs.length = 32) :
    little 16 (NativeRetry.pair bs).1.val ++ little 16 (NativeRetry.pair bs).2.val = bs := by
  unfold NativeRetry.pair
  rw [half (by simp [len] : (bs.take 16).length = 16),
    half (by simp [len] : (bs.drop 16).length = 16),List.take_append_drop]

-- The other 128-bit word and the four unused bits together index all
-- preimages of the candidate slot.
private def discard (p : Word × Word) :=
  16*p.2.val + (CandidateMask.unpack p.1).2.val

theorem slot {pin : PriorFixation.Pin} {i : PriorFixation.Counter}
    (size : ∀ ω ∈ s, ((hashes ω).shake (Address.candidate pin i).bytes 32).length = 32)
    (raw : Fresh s (fun ω => (hashes ω).shake (Address.candidate pin i).bytes 32) (256^32))
    : Fresh s (fun ω => (CandidateMask.unpack
        (NativeRetry.pair ((hashes ω).shake (PriorFixation.projection pin i) 32)).1).1) (2^124) := by
  let read := fun ω => NativeRetry.pair ((hashes ω).shake (Address.candidate pin i).bytes 32)
  have law : Fresh s read (256^32) := by
    apply transfer (f:=NativeRetry.pair) raw
    intro u hu v hv same
    exact (pair_inverse (size u hu)).symm.trans (by rw [same]; exact pair_inverse (size v hv))
  apply CheckedPaths.forget (read:=read) (high:=fun ω => discard (read ω))
    (tags:=List.range (16*2^128))
  · rw [List.length_range]
    exact law
  · intro ω _
    apply List.mem_range.mpr
    unfold discard
    have := (read ω).2.isLt
    have := (CandidateMask.unpack (read ω).1).2.isLt
    omega
  · intro u v low high
    change (CandidateMask.unpack (read u).1).1 = (CandidateMask.unpack (read v).1).1 at low
    unfold discard at high
    have := (CandidateMask.unpack (read u).1).2.isLt
    have := (CandidateMask.unpack (read v).1).2.isLt
    refine Prod.ext ?_ (Fin.ext (by omega))
    have same := Prod.ext low (Fin.ext (by omega :
      (CandidateMask.unpack (read u).1).2.val = (CandidateMask.unpack (read v).1).2.val))
    simpa only [CandidateMask.pack_unpack] using congrArg CandidateMask.pack same

theorem candidate {pin : PriorFixation.Pin} {i : PriorFixation.Counter}
    (size : ∀ ω ∈ s, ((hashes ω).shake (Address.candidate pin i).bytes 32).length = 32)
    (raw : Fresh s (fun ω => (hashes ω).shake (Address.candidate pin i).bytes 32) (256^32))
    {p : Record.Plan} {n : Nat} (inputs xs : List Nat) :
    (Retry.Query.candidate (p:=p) (n:=n) inputs xs).law s
      (fun ω => NativeRetry.pair ((hashes ω).shake (PriorFixation.projection pin i) 32)) :=
  slot size raw

-- The assignment is determined by the earlier log, even for a
-- candidate which fails its Proth test or is never used.
theorem prior_law {pin : PriorFixation.Pin} {i : PriorFixation.Counter}
    (size : ∀ ω ∈ s, ((hashes ω).shake (Address.candidate pin i).bytes 32).length = 32)
    (raw : Fresh s (fun ω => (hashes ω).shake (Address.candidate pin i).bytes 32) (256^32))
    (m : ResidualSweep.Mode) (p : Record.Plan) (before : PriorFixation.History) :
    (NativePrior.request m p pin before).law s
      (fun ω => NativeRetry.pair ((hashes ω).shake (PriorFixation.projection pin i) 32)) := by
  unfold NativePrior.request
  split <;> exact candidate size raw _ _

private theorem word_inverse {bs tail : Bytes} {x : CheckedPaths.Word32}
    (ok : NativeFri.words bs = some (x,tail)) :
    little 4 x.val ++ tail = bs := by
  obtain ⟨_,size,read⟩ := Option.bind_eq_some_iff.mp ok
  have width : (bs.take 4).length = 4 := by simpa [guard] using size
  dsimp only at read
  split at read
  · cases read
    have eq := Encoding.little_decode (bs.take 4)
    rw [width] at eq
    exact (congrArg (· ++ bs.drop 4) eq).trans (List.take_append_drop 4 bs)
  · contradiction

private theorem words_inverse {bs : Bytes} {xs : List CheckedPaths.Word32} {n : Nat}
    (ok : BatchBytes.many NativeFri.words n bs = some (xs,[])) :
    xs.flatMap (fun x => little 4 x.val) = bs := by
  induction n generalizing bs xs with
  | zero => cases ok; rfl
  | succ n ih =>
    rw [BatchBytes.many] at ok
    obtain ⟨⟨x,rest⟩,first,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨ys,tail⟩,later,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    rw [List.flatMap_cons,ih later]
    exact word_inverse first

theorem decoded {bs : Bytes} (len : bs.length = 512*4) :
    (decodeWords bs).length = 512 ∧
    (decodeWords bs).flatMap (fun x => little 4 x.val) = bs := by
  obtain ⟨xs,ok,count⟩ := CausalFri.query_words len
  unfold decodeWords
  rw [BatchBytes.exact_iff.mpr ok]
  exact ⟨count,words_inverse ok⟩

variable {addr : Address}

def stream (hash : Suite) (addr : Address) := hash.b3 addr.bytes (512*4)

structure Raw (s : List Ω) (hashes : Ω → Suite) (addr : Address) : Prop where
  size : ∀ ω ∈ s, (stream (hashes ω) addr).length = 512*4
  law : Fresh s (fun ω => stream (hashes ω) addr) (256^(512*4))

set_option exponentiation.threshold 2048 in
theorem raw_words (raw : Raw s hashes addr) :
    Fresh s (fun ω => decodeWords (stream (hashes ω) addr)) ((2^32)^512) := by
  have scale : 256^(512*4) = (2^32)^512 := by rw [Nat.mul_comm,Nat.pow_mul]
  rw [← scale]
  apply transfer (f:=decodeWords) raw.law
  intro i hi j hj eq
  exact (decoded (raw.size i hi)).2.symm.trans (by rw [eq]; exact (decoded (raw.size j hj)).2)

variable {F : Type} [Lean.Grind.Field F] {p : Record.Plan} {n q k : Nat} {xs : List Nat}
    {g z : F} {a : Retry.Trace p n q xs F}

-- At the time of issue, the points and request are fixed on the
-- current history. This law is for all replies, in original draw order.
set_option exponentiation.threshold 520 in
theorem path_law (raw : Raw s hashes addr) (width : k ≤ 32)
    (points : a.pairs = Coset.points (2^k) g z)
    (u : F) (ws : List (Batch.Col F × F)) (f : Sampling.Transcript F) :
    (Retry.Query.paths a u ws f).law s (fun ω => reply (hashes ω) addr k g z) := by
  have sep : a.pairs.Nodup := (List.pairwise_append.mp a.domain.distinct).1
  rw [points] at sep
  change Fresh s (fun ω => reply (hashes ω) addr k g z) (a.pairs.length^512)
  rw [points,Coset.length]
  exact CheckedPaths.fresh width sep (fun ω h => (decoded (raw.size ω h)).1) (raw_words raw)

section Native
open NativeRetry
variable {m : ResidualSweep.Mode} {r : WireOpening.Bounded p}
    {sel : Selection} {t : Transcript sel.field} {hash : Suite} {fuel : Nat}
    {pin proof : Bytes} {statement : String}

-- Specialize the law to the address, mask width and coset used by
-- the native reader. The single read here determines the request
-- parameters only. It imposes no success condition on the tapes s.
theorem native_law
    (read : readChecked hash fuel sel.passed pin statement proof = some t)
    (link : Linked m r sel t)
    (raw : Raw s hashes (paths pin t))
    (trace : Residue sel.field → Air.Row (Residue sel.field))
    (f : Sampling.Transcript (Residue sel.field)) :
    (Retry.Query.paths (oracle read link trace) t.outside
      (coefficients t trace (rows m p)) f).law s
      (fun ω => reply (hashes ω) (paths pin t) (t.header.size.log2-1) t.g t.shift) := by
  obtain ⟨_,parsed,_⟩ := sources (checked_iff.mp read).1
  obtain ⟨lo,hi,_⟩ := parse_size parsed
  have small : t.header.size.log2 < 18 := by
    apply Nat.lt_of_not_ge
    intro h
    have := (Nat.le_log2 (by omega : t.header.size ≠ 0)).mp h
    omega
  apply path_law raw (by omega)
  change Coset.points (2*rows m p) t.g t.shift = _
  have width := (NativeFri.domain read).2.2.1
  have quarter : t.header.size/4 = rows m p := by rw [link.layout.2.1]; unfold rows; omega
  rw [width,quarter]

-- If another file reaches the same path key in this field, its
-- generator and shift are determined by the serialized domain size.
-- Its sampled starts use this tape's bytes, even if the first file
-- and the second file were checked on different tapes.
theorem same_reply {alt : Suite} {other : Transcript sel.field}
    {budget : Nat} {root bytes : Bytes} {text : String}
    (read : readChecked hash fuel sel.passed pin statement proof = some t)
    (next : readChecked alt budget sel.passed root text bytes = some other)
    (key : (paths root other).key = (paths pin t).key) :
    starts other = reply alt (paths pin t) (t.header.size.log2-1) t.g t.shift := by
  have eq : paths root other = paths pin t :=
    (NativeAddress.key_eq (framed (checked_iff.mp next).1).final
      (framed (checked_iff.mp read).1).final).mp key
  have size : other.header.size = t.header.size :=
    congrArg Scope.size (Address.fri.inj eq).1
  obtain ⟨_,_,gen,shift,_⟩ := sources (checked_iff.mp read).1
  obtain ⟨_,_,gen',shift',_⟩ := sources (checked_iff.mp next).1
  rw [size] at gen' shift'
  rw [starts_eq next,eq,size,gen',gen,Option.some.inj (shift'.symm.trans shift)]

-- Count only actual successful files at this key. Any refusal or extra
-- check can drop tapes from the event without shrinking its denominator.
theorem path_charge {b : SingleRun.Prices}
    (read : readChecked hash fuel sel.passed pin statement proof = some t)
    (link : Linked m r sel t)
    (raw : Raw s hashes (paths pin t))
    (trace : Residue sel.field → Air.Row (Residue sel.field))
    (f : Sampling.Transcript (Residue sel.field))
    (prime : b.N * SingleRun.divisorCap (plan m p) ≤ b.prime * 2^124)
    (valid : b.valid (rows m p) Retry.L) :
    let query := Retry.Query.paths (oracle read link trace) t.outside
      (coefficients t trace (rows m p)) f
    Charge b.N s (fun ω => ∃ budget root text bytes other,
      readChecked (hashes ω) budget sel.passed root text bytes = some other ∧
      (paths root other).key = (paths pin t).key ∧ query.bad (starts other))
      (Retry.price b (rows m p) .paths) := by
  intro query
  obtain ⟨num,den,pos,price,cost⟩ := Retry.charge prime valid (native_law read link raw trace f)
  refine ⟨num,den,pos,price,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) cost⟩
  rintro ω _ ⟨_,_,_,_,_,next,key,hit⟩
  rw [same_reply read next key] at hit
  exact hit
end Native

#print axioms pair_inverse
#print axioms candidate
#print axioms prior_law
#print axioms decoded
#print axioms raw_words
#print axioms path_law
#print axioms starts_eq
#print axioms same_reply
#print axioms native_law
#print axioms path_charge
end No.NativeDraw
