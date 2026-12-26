import SimulationStep
import ProtectedBytes

/- Random bytes for a single padded issuance. Draw complete words in
   order, consuming rejects and returning the actual unread suffix.
   The schedule reads keys, nonce, five salt tables and the bit region
   before selection. The native and remaining Gold blocks follow. -/
namespace No.GoldPaddedTape
open Encoding
open ProverBytes (Draw)
open ProtectedPrefix (height gold rows)
open Goldilocks (F)
open SaltedBatch (Word Salts)
open NativeProjection (Selection)
open LinkedComplete (Field)
set_option exponentiation.threshold 520

variable {q : Nat}

-- Tail recursion on the unread suffix. The size test touches at most
-- one word. Computing the length of the whole tape is unnecessary.
def loop (d : Draw q) (k : Nat) (tape : Bytes) (acc : List (Fin q)) :
    Option (List (Fin q) × Bytes) :=
  match k with
  | 0 => some (acc.reverse,tape)
  | i+1 =>
    let bytes := tape.take d.width
    if _h : 0 < d.width ∧ bytes.length = d.width then
      let rest := tape.drop d.width
      match d.sample (decode bytes) with
      | none => loop d (i+1) rest acc
      | some x => loop d i rest (x::acc)
    else none
termination_by tape.length
decreasing_by all_goals
  have len : (tape.take d.width).length = d.width := _h.2
  rw [List.length_take] at len
  simp only [List.length_drop]
  omega

def scan (d : Draw q) (k : Nat) (tape : Bytes) := loop d k tape []

def whole (w : Nat) : Draw (256^w) where
  width := w
  span := 256^w
  copies := 1
  fit := Nat.le_refl _
  full := (Nat.mul_one _).symm
  sample x := some (Fin.ofNat _ x)
  exact x := by
    rw [ProverBytes.canonical,dif_pos (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 256)))]
    rfl

-- The closed form avoids constructing the list of all sites.
def saltCount (P : Record.Plan) := 2*2^(height P+2) + 3*2^(gold P+2)

structure Prior where
  keys : List LateMask.Coin
  nonce : MerklePrefix.Pin
  salts : Salts
  bits : List F

def prior (P : Record.Plan) (tape : Bytes) : Option (Prior × Bytes) := do
  let (keys,more) ← scan (whole 64) 3 tape
  let nonce := more.take 32
  if h : nonce.length = 32 then
    let (salts,tail) ← scan (whole 32) (saltCount P) (more.drop 32)
    let (bits,rest) ← scan ProverBytes.gold (ProtectedBytes.firstCount P) tail
    return (⟨keys,⟨nonce,h⟩,SimulationStep.table P salts,bits⟩,rest)
  else failure

def native (P : Record.Plan) (sel : Selection) (tape : Bytes) :
    Option (List (Field sel) × Bytes) :=
  scan (ProtectedBytes.native sel) (2*rows P + 3*GoldRequest.spares P) tape

def early (P : Record.Plan) (tape : Bytes) : Option (List F × Bytes) :=
  scan ProverBytes.gold (ProtectedBytes.remaining P) tape

private theorem stopped {d : Draw q} {k : Nat} {tape rest : Bytes}
    {acc xs : List (Fin q)} (ok : loop d k tape acc = some (xs,rest)) :
    ∃ m ys, d.stop m k tape = some (ys,rest) ∧ xs = acc.reverse ++ ys := by
  cases k with
  | zero =>
    rw [loop] at ok
    cases ok
    exact ⟨0,[],rfl,(List.append_nil _).symm⟩
  | succ k =>
    rw [loop] at ok
    dsimp only at ok
    split at ok
    · rename_i good
      have width := good.2
      rw [List.length_take] at width
      have room : d.width ≤ tape.length := by omega
      cases sample : d.sample (decode (tape.take d.width)) with
      | none =>
        rw [sample] at ok
        obtain ⟨m,ys,seen,eq⟩ := stopped ok
        refine ⟨m+1,ys,?_,eq⟩
        rw [Draw.stop,if_pos room]
        simp only [sample,seen]
      | some x =>
        rw [sample] at ok
        obtain ⟨m,ys,seen,eq⟩ := stopped ok
        refine ⟨m+1,x::ys,?_,by simpa using eq⟩
        rw [Draw.stop,if_pos room]
        simp only [sample,seen,Option.map_some]
    · contradiction
termination_by tape.length
decreasing_by all_goals simp only [List.length_drop]; omega

theorem scan_ok {d : Draw q} {k : Nat} {tape rest : Bytes}
    {xs : List (Fin q)} (ok : scan d k tape = some (xs,rest)) : xs.length = k := by
  obtain ⟨m,ys,hit,rfl⟩ := stopped ok
  exact (Draw.result hit).1

variable {P : Record.Plan} {tape rest : Bytes}

theorem prior_ok {result : Prior} (hit : prior P tape = some (result,rest)) :
    result.keys.length = 3 ∧ result.bits.length = ProtectedBytes.firstCount P := by
  obtain ⟨⟨keys,b⟩,first,hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit <;> try contradiction
  obtain ⟨⟨_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨_,_⟩,last,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact ⟨scan_ok first,scan_ok last⟩

theorem native_ok {sel : Selection} {xs : List (Field sel)}
    (hit : native P sel tape = some (xs,rest)) :
    xs.length = 2*rows P + 3*GoldRequest.spares P := scan_ok hit

theorem early_ok {xs : List F} (hit : early P tape = some (xs,rest)) :
    xs.length = ProtectedBytes.remaining P := scan_ok hit

-- Draw.stop is the counting specification on exactly m whole words.
-- The executable scan needs no advance choice of m or retry limit.
private theorem replay {d : Draw q} (pos : 0 < d.width) {m k : Nat}
    {xs : List (Fin q)} (hit : d.stop m k tape = some (xs,rest))
    (acc : List (Fin q)) (extra : Bytes) :
    loop d k (tape ++ extra) acc = some (acc.reverse ++ xs,rest ++ extra) := by
  induction m generalizing k tape xs acc with
  | zero =>
    cases k with
    | zero => cases hit; simp [loop]
    | succ => contradiction
  | succ m ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Draw.stop] at hit
      split at hit <;> try contradiction
      rename_i room
      have good : (tape.take d.width).length = d.width := by
        rw [List.length_take,Nat.min_eq_left room]
      rw [loop,List.take_append_of_le_length room,dif_pos ⟨pos,good⟩,
        List.drop_append_of_le_length room]
      dsimp only at hit ⊢
      split at hit
      · rename_i miss
        rw [miss]
        exact ih hit _
      · rename_i x pass
        obtain ⟨⟨ys,tail⟩,ok,eq⟩ := Option.map_eq_some_iff.mp hit
        cases eq
        rw [pass]
        simpa using ih ok (x::acc)

theorem scan_iff {d : Draw q} (pos : 0 < d.width) {k : Nat} {xs : List (Fin q)} :
    scan d k tape = some (xs,rest) ↔ ∃ m, d.stop m k tape = some (xs,rest) := by
  constructor
  · intro ok
    obtain ⟨m,ys,hit,rfl⟩ := stopped ok
    exact ⟨m,hit⟩
  · rintro ⟨_,hit⟩
    simpa [scan] using replay pos hit [] []

theorem scan_append {d : Draw q} (pos : 0 < d.width) {k : Nat} {xs : List (Fin q)}
    (hit : scan d k tape = some (xs,rest)) (tail : Bytes) :
    scan d k (tape ++ tail) = some (xs,rest ++ tail) := by
  obtain ⟨m,ok⟩ := (scan_iff pos).mp hit
  exact replay pos ok [] tail

theorem native_iff {sel : Selection} {xs : List (Field sel)} :
    native P sel tape = some (xs,rest) ↔
      ∃ m, (ProtectedBytes.native sel).stop m (2*rows P + 3*GoldRequest.spares P) tape =
        some (xs,rest) :=
  scan_iff (d:=ProtectedBytes.native sel) (by decide : 0 < 32)

theorem early_iff {xs : List F} :
    early P tape = some (xs,rest) ↔
      ∃ m, ProverBytes.gold.stop m (ProtectedBytes.remaining P) tape = some (xs,rest) :=
  scan_iff (d:=ProverBytes.gold) (by decide)

open ProtectedBytes (encode)

private theorem fixed_prefix {w n k : Nat} {xs : List (Fin (256^w))}
    (ok : (whole w).stop n k tape = some (xs,rest)) :
    tape = encode w xs ++ rest := by
  induction n generalizing k tape xs with
  | zero =>
    cases k with
    | zero => cases ok; rfl
    | succ => contradiction
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Draw.stop] at ok
      split at ok <;> try contradiction
      rename_i room
      change w ≤ tape.length at room
      dsimp only [whole] at ok
      obtain ⟨⟨ys,tail⟩,seen,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      have next : tape.drop w = encode w ys ++ tail := ih seen
      have len : (tape.take w).length = w := by rw [List.length_take,Nat.min_eq_left room]
      have small := decode_lt (tape.take w)
      rw [len] at small
      have read := little_decode (tape.take w)
      rw [len] at read
      rw [encode,List.flatMap_cons,Fin.val_ofNat,Nat.mod_eq_of_lt small,read,List.append_assoc]
      rw [encode] at next
      rw [← next,List.take_append_drop]

private theorem fixed_read (w : Nat) (xs : List (Fin (256^w))) (rest : Bytes) :
    (whole w).stop xs.length xs.length (encode w xs ++ rest) = some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,Draw.stop]
    have h : (little w x.val).length = w := little_length ..
    have room : (whole w).width ≤ (encode w (x::xs) ++ rest).length := by
      change w ≤ _
      simp only [encode,List.flatMap_cons,List.length_append,h]
      omega
    rw [if_pos room]
    dsimp only [whole]
    rw [encode,List.flatMap_cons,List.append_assoc,List.take_left' h,roundtrip x.isLt,
      show Fin.ofNat (256^w) x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt),List.drop_left' h]
    exact congrArg (Option.map (fun y : List (Fin (256^w)) × Bytes => (x::y.1,y.2))) ih

private theorem fixed_iff {w k : Nat} {xs : List (Fin (256^w))} (pos : 0 < w) :
    scan (whole w) k tape = some (xs,rest) ↔ xs.length = k ∧ tape = encode w xs ++ rest := by
  constructor
  · intro hit
    obtain ⟨_,ok⟩ := (scan_iff pos).mp hit
    exact ⟨scan_ok hit,fixed_prefix ok⟩
  · rintro ⟨rfl,rfl⟩
    exact (scan_iff pos).mpr ⟨_,fixed_read ..⟩

theorem salt_count (P : Record.Plan) : saltCount P = (ProtectedBytes.trees P).sites.length :=
  (ProtectedBatch.salt_count _ _).symm

-- Keys and salts retain all bits. The five trees occupy one contiguous
-- region in bits, trace, auxiliary, helper and mask order.
theorem prior_iff {result : Prior} :
    prior P tape = some (result,rest) ↔
      result.keys.length = 3 ∧ ∃ salts : List Word, ∃ body m,
        salts.length = (ProtectedBytes.trees P).sites.length ∧
        result.salts = SimulationStep.table P salts ∧
        tape = encode 64 result.keys ++ (result.nonce.val ++ (encode 32 salts ++ body)) ∧
        ProverBytes.gold.stop m (ProtectedBytes.firstCount P) body = some (result.bits,rest) := by
  constructor
  · intro hit
    obtain ⟨⟨keys,b⟩,first,hit⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at hit
    split at hit <;> try contradiction
    obtain ⟨⟨salts,body⟩,got,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨bits,tail⟩,last,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    obtain ⟨m,final⟩ := (scan_iff (by decide : 0 < 8)).mp last
    obtain ⟨len,eq⟩ := (fixed_iff (by decide : 0 < 32)).mp got
    exact ⟨scan_ok first,salts,body,m,len.trans (salt_count P),rfl,by
      rw [((fixed_iff (by decide : 0 < 64)).mp first).2,← eq]
      simp only [List.take_append_drop],final⟩
  · rcases result with ⟨keys,⟨nonce,size⟩,labels,bits⟩
    rintro ⟨three,salts,body,m,len,same,order,final⟩
    dsimp only at three same order final
    subst labels tape
    have first := (fixed_iff (w:=64) (xs:=keys) (k:=3)
      (rest:=nonce ++ (encode 32 salts ++ body)) (by decide)).mpr ⟨three,rfl⟩
    have got := (fixed_iff (w:=32) (xs:=salts) (k:=saltCount P)
      (rest:=body) (by decide)).mpr ⟨len.trans (salt_count P).symm,rfl⟩
    have last := (scan_iff (d:=ProverBytes.gold) (by decide)).mpr ⟨m,final⟩
    simp only [prior,first,Option.bind_eq_bind,Option.bind_some,List.take_left' size,
      dif_pos size,List.drop_left' size,got,last]
    rfl


theorem prior_append {result : Prior} (hit : prior P tape = some (result,rest)) (extra : Bytes) :
    prior P (tape ++ extra) = some (result,rest ++ extra) := by
  obtain ⟨three,salts,body,m,len,read,eq,final⟩ := prior_iff.mp hit
  have ran := (scan_iff (d:=ProverBytes.gold) (by decide)).mpr ⟨m,final⟩
  obtain ⟨j,ok⟩ := (scan_iff (d:=ProverBytes.gold) (by decide)).mp
    (scan_append (by decide) ran extra)
  exact prior_iff.mpr ⟨three,salts,body ++ extra,j,len,read,by
    rw [eq,List.append_assoc,List.append_assoc,List.append_assoc],ok⟩

theorem native_append {sel : Selection} {xs : List (Field sel)}
    (hit : native P sel tape = some (xs,rest)) (extra : Bytes) :
    native P sel (tape ++ extra) = some (xs,rest ++ extra) :=
  scan_append (d:=ProtectedBytes.native sel) (by decide : 0 < 32) hit extra

theorem early_append {xs : List F} (hit : early P tape = some (xs,rest)) (extra : Bytes) :
    early P (tape ++ extra) = some (xs,rest ++ extra) :=
  scan_append (d:=ProverBytes.gold) (by decide) hit extra

-- Exercise both encodings at the modulus boundary. The 32-byte
-- reader clears its high two bits before comparing with the modulus.
#guard
  let p := Goldilocks.p
  let data := [p,p-1,2^64-1,3].flatMap (little 8)
  (scan ProverBytes.gold 2 (data ++ [77])).map (fun (xs,tail) => (xs.map Fin.val,tail)) ==
    some ([p-1,3],[77]) &&
    (scan ProverBytes.gold 2 data.dropLast).isNone &&
    scan ProverBytes.gold 0 [9] == some ([],[9])

#guard
  let d := ProverBytes.late Goldilocks.modulus (by decide)
  let data := [2^254+Goldilocks.p,2^255+7].flatMap (little 32)
  (scan d 1 (data ++ [41,42])).map (fun (xs,tail) => (xs.map Fin.val,tail)) ==
    some ([7],[41,42]) && (scan d 1 data.dropLast).isNone

-- Cut off just the unused suffix. The consumed bytes retain every
-- rejection, so replaying them stops at exactly the same word.
private theorem stop_strip {d : Draw q} {m k : Nat} {xs : List (Fin q)}
    (hit : d.stop m k tape = some (xs,rest)) :
    ∃ used, tape = used ++ rest ∧ d.stop m k used = some (xs,[]) := by
  induction m generalizing k tape xs with
  | zero =>
    cases k with
    | zero => cases hit; exact ⟨[],rfl,rfl⟩
    | succ => contradiction
  | succ m ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Draw.stop] at hit
      split at hit <;> try contradiction
      rename_i room
      have len : (tape.take d.width).length = d.width := by
        rw [List.length_take,Nat.min_eq_left room]
      have rebuild (us : Bytes) (eq : tape.drop d.width = us ++ rest) :
          tape = (tape.take d.width ++ us) ++ rest := by
        rw [List.append_assoc,← eq,List.take_append_drop]
      have fits (us : Bytes) : d.width ≤ (tape.take d.width ++ us).length := by
        rw [List.length_append,len]; omega
      dsimp only at hit
      split at hit
      · rename_i skip
        obtain ⟨us,eq,replay⟩ := ih hit
        refine ⟨_,rebuild us eq,?_⟩
        rw [Draw.stop,if_pos (fits us)]
        simp only [List.take_left' len,List.drop_left' len,skip,replay]
      · rename_i _ read
        obtain ⟨⟨ys,_⟩,got,eq⟩ := Option.map_eq_some_iff.mp hit
        cases eq
        obtain ⟨us,eq,replay⟩ := ih got
        refine ⟨tape.take d.width ++ us,by rw [List.append_assoc,← eq,List.take_append_drop],?_⟩
        rw [Draw.stop,if_pos (fits us)]
        simp only [List.take_left' len,List.drop_left' len,read,replay,Option.map_some]

theorem prior_strip {result : Prior} (hit : prior P tape = some (result,rest)) :
    ∃ used, tape = used ++ rest ∧ prior P used = some (result,[]) := by
  obtain ⟨len,salts,body,m,n,same,eq,got⟩ := prior_iff.mp hit
  obtain ⟨us,prefixEq,replay⟩ := stop_strip got
  refine ⟨encode 64 result.keys ++ (result.nonce.val ++ (encode 32 salts ++ us)),?_,
    prior_iff.mpr ⟨len,salts,us,m,n,same,rfl,replay⟩⟩
  simp only [eq,prefixEq,List.append_assoc]

theorem native_strip {sel : Selection} {xs : List (Field sel)}
    (hit : native P sel tape = some (xs,rest)) :
    ∃ used, tape = used ++ rest ∧ native P sel used = some (xs,[]) := by
  obtain ⟨m,ok⟩ := native_iff.mp hit
  obtain ⟨us,eq,replay⟩ := stop_strip ok
  exact ⟨us,eq,native_iff.mpr ⟨m,replay⟩⟩

theorem early_strip {xs : List F} (hit : early P tape = some (xs,rest)) :
    ∃ used, tape = used ++ rest ∧ early P used = some (xs,[]) := by
  obtain ⟨m,ok⟩ := early_iff.mp hit
  obtain ⟨us,eq,replay⟩ := stop_strip ok
  exact ⟨us,eq,early_iff.mpr ⟨m,replay⟩⟩
#print axioms scan_iff
#print axioms prior_iff
#print axioms native_iff
#print axioms early_iff
#print axioms prior_append
#print axioms native_append
#print axioms early_append
end No.GoldPaddedTape
