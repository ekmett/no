import ModuleFrame
import DecimalText
import Utf8

namespace No.ModuleFrame
open EventText.ModuleSnapshot

private theorem number_read (n : Nat) (tail : List Char) :
    readNumber (number n ++ tail) = some (n,tail) := by
  have digits := (DecimalText.decimal n).1
  rw [number,List.append_assoc,readNumber,List.dropWhile_append_of_pos digits,
    List.takeWhile_append_of_pos digits]
  simp [show ':'.isDigit = false by decide,
    show String.mk (toString n).data = toString n from rfl,DecimalText.read_nat]

private theorem split_read (cs tail acc : List Char) :
    splitBytes (String.mk cs).utf8ByteSize acc (cs ++ tail) =
      some (String.mk (acc.reverse ++ cs),tail) := by
  induction cs generalizing acc with
  | nil => rw [splitBytes.eq_def]; simp [String.utf8ByteSize,String.utf8ByteSize.go]
  | cons c cs ih =>
    have step : (String.mk (c :: cs)).utf8ByteSize = (String.mk cs).utf8ByteSize + c.utf8Size := by
      simp [String.utf8ByteSize,String.utf8ByteSize.go]
    rw [step,List.cons_append,splitBytes,if_neg (by have := c.utf8Size_pos; omega),
      if_pos (Nat.le_add_left ..),Nat.add_sub_cancel,ih]
    simp

private theorem field_read (s : String) (tail : List Char) :
    readField (field s ++ tail) = some (s,tail) := by
  rw [field,List.append_assoc,readField,number_read]
  simpa using split_read s.data tail []

-- Two length-prefixed fields can carry arbitrary strings, including
-- delimiters and newlines in either of them.
theorem fields_injective {a b x y : String}
    (eq : field a ++ field b = field x ++ field y) : a = x ∧ b = y := by
  have first := congrArg readField eq
  rw [field_read,field_read,Option.some.injEq,Prod.mk.injEq] at first
  have last := congrArg (fun cs => readField (cs ++ [])) first.2
  exact ⟨first.1,by simpa only [field_read,Option.some.injEq,Prod.mk.injEq,and_true] using last⟩

#print axioms fields_injective

private theorem file_read (role : Role) (f : File) (tail : List Char) :
    readFile role (file role f ++ tail) = some (f,tail) := by
  obtain ⟨stem,lit,text⟩ := f
  cases lit <;> simp [file,readFile,List.append_assoc,field_read,guard]

private theorem siblings_read (fs acc : List File) :
    readSiblings acc (fs.flatMap (file .sibling)) fs.length = some (acc.reverse ++ fs) := by
  induction fs generalizing acc with
  | nil => simp [readSiblings]
  | cons f fs ih => simp [readSiblings,file_read,ih]

theorem roundtrip (s : Snapshot) : decode (frame s) = some s := by
  simp [decode,frame,List.append_assoc,number_read,file_read,siblings_read,guard]

theorem decode_iff {s : Snapshot} {text : String} :
    decode text = some s ↔ frame s = text := by
  constructor
  · intro ok
    simp [decode,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,_,_,eq,rfl⟩ := ok
    exact eq
  · rintro rfl
    exact roundtrip s

theorem frame_injective {a b : Snapshot} (eq : frame a = frame b) : a = b :=
  Option.some.inj ((roundtrip a).symm.trans (eq ▸ roundtrip b))

#print axioms frame_injective
#print axioms roundtrip
#print axioms decode_iff

-- Keep the exact tuple and step of Compare.publicData. The equality
-- below is definitional, so a change to its loop is checked here.
private abbrev State := MProd Nat (MProd Nat (Array Nat))

private def step (byte : UInt8) (s : State) : Id (ForInStep State) :=
  let word := 256*s.snd.fst + byte.toNat
  if s.fst+1 == 31 then .yield ⟨0,1,s.snd.snd.push word⟩
  else .yield ⟨s.fst+1,word,s.snd.snd⟩

private def finish : State → List Nat
  | ⟨n,word,words⟩ => if n != 0 then (words.push word).toList else words.toList

private theorem packing (s : String) :
    Compare.publicData s = finish (ByteArray.forIn.loop (m:=Id) s.toUTF8 step s.toUTF8.size
      (Nat.le_refl _) ⟨0,1,#[]⟩) := by rfl

private def chunks (words : List Nat) := words.mapM fun word => unpack word [] 31

-- Completed words decode to the consumed prefix. The pending word
-- must decode its remaining bytes before any supplied accumulator.
private def Good (bs : List UInt8) (s : State) : Prop :=
  s.fst < 31 ∧ 0 < s.snd.fst ∧
  (bs ≠ [] → ∃ x, (finish s).getLast? = some x ∧ 256 ≤ x) ∧
  ∃ done tail, chunks s.snd.snd.toList = some done ∧ bs = done.flatten ++ tail ∧
    tail.length = s.fst ∧
    ∀ acc fuel, s.fst ≤ fuel → unpack s.snd.fst acc fuel = some (tail ++ acc)

private theorem fresh (acc : List UInt8) (fuel : Nat) : unpack 1 acc fuel = some acc := by
  cases fuel <;> simp [unpack]

private theorem extend {w : Nat} (pos : 0 < w) (b : UInt8) (acc : List UInt8) (fuel : Nat) :
    unpack (256*w + b.toNat) acc (fuel+1) = unpack w (b::acc) fuel := by
  have le := b.toNat_lt
  have low : (256*w+b.toNat).toUInt8 = b := by
    apply UInt8.toNat_inj.mp
    change (256*w+b.toNat) % 256 = b.toNat
    omega
  rw [unpack,if_neg (by omega),low,show (256*w + b.toNat) / 256 = w by omega]

private theorem push {words done w tail} (prior : chunks words = some done)
    (last : unpack w [] 31 = some tail) :
    chunks (words ++ [w]) = some (done ++ [tail]) := by
  unfold chunks at *
  simp [List.mapM_append,prior,last]

private theorem next {bs s} (ok : Good bs s) (b : UInt8) :
    ∃ t, step b s = .yield t ∧ Good (bs ++ [b]) t := by
  obtain ⟨n,w,words⟩ := s
  obtain ⟨lt,pos,_,done,tail,prior,rfl,len,read⟩ := ok
  dsimp only at *
  by_cases full : n+1 = 31
  · refine ⟨⟨0,1,words.push (256*w+b.toNat)⟩,by simp only [step,beq_iff_eq,full,if_true],
      by simp,by simp,by simp [finish]; omega,
      done ++ [tail ++ [b]],[],?_,by simp,rfl,by simp [fresh]⟩
    rw [Array.toList_push]
    exact push prior ((extend pos b [] 30).trans (read [b] 30 (by omega)))
  · refine ⟨⟨n+1,256*w+b.toNat,words⟩,by simp only [step,beq_iff_eq,full,if_false],
      ?_,?_,by simp [finish]; omega,done,tail ++ [b],
      prior,by simp,by simp [len],?_⟩
    · exact show n+1 < 31 by omega
    · exact show 0 < 256*w + b.toNat by omega
    intro acc fuel enough
    change n+1 ≤ fuel at enough
    cases fuel with
    | zero => omega
    | succ k =>
      dsimp only
      rw [extend pos,read _ k (by omega)]
      simp

private theorem loop (bytes : ByteArray) (i : Nat) (le : i ≤ bytes.size)
    (s : State) (ok : Good (bytes.data.toList.take (bytes.size-i)) s) :
    Good bytes.data.toList (ByteArray.forIn.loop (m:=Id) bytes step i le s) := by
  induction i generalizing s with
  | zero =>
    rw [ByteArray.forIn.loop.eq_1]
    rw [Nat.sub_zero,List.take_of_length_le (by simp [ByteArray.size])] at ok
    exact ok
  | succ i ih =>
    rw [ByteArray.forIn.loop.eq_2]
    obtain ⟨t,eq,more⟩ := next ok bytes[bytes.size-1-i]
    rw [eq]
    apply ih
    have h : bytes.size-1-i < bytes.data.toList.length := by
      rw [Array.length_toList]; change _ < bytes.size; omega
    rw [show bytes.size-i = bytes.size-1-i+1 by omega,List.take_succ_eq_append_getElem h]
    simpa [Nat.sub_sub,Nat.add_comm,Array.getElem_toList] using more

private theorem complete (text : String) :
    Good text.toUTF8.data.toList (ByteArray.forIn.loop (m:=Id) text.toUTF8 step text.toUTF8.size
      (Nat.le_refl _) ⟨0,1,#[]⟩) := by
  have start : Good (text.toUTF8.data.toList.take (text.toUTF8.size-text.toUTF8.size)) ⟨0,1,#[]⟩ :=
    ⟨by decide,by decide,by simp,[],[],rfl,by simp,rfl,by simp [fresh]⟩
  exact loop _ _ (Nat.le_refl _) _ start

theorem public_last (s : String) (ok : s.utf8ByteSize ≠ 0) :
    ∃ x, (Compare.publicData s).getLast? = some x ∧ 256 ≤ x := by
  rw [packing]
  apply (complete s).2.2.1
  intro empty
  apply ok
  rw [← String.size_toUTF8,ByteArray.size,← Array.length_toList,empty]
  rfl

private theorem packed (text : String) :
    ∃ parts, chunks (Compare.publicData text) = some parts ∧ parts.flatten = text.toUTF8.data.toList := by
  rw [packing]
  generalize hs : ByteArray.forIn.loop (m:=Id) text.toUTF8 step text.toUTF8.size
    (Nat.le_refl _) ⟨0,1,#[]⟩ = s
  have ok := complete text
  rw [hs] at ok
  obtain ⟨n,w,words⟩ := s
  obtain ⟨lt,_,_,done,tail,prior,eq,len,read⟩ := ok
  dsimp only at *
  by_cases empty : n = 0
  · have nil := List.length_eq_zero_iff.mp (len.trans empty)
    exact ⟨done,by simp [finish,empty,prior],by simp [eq,nil]⟩
  · refine ⟨done ++ [tail],?_,by simp [eq]⟩
    simpa [finish,empty] using push prior (show unpack w [] 31 = some tail by
      simpa using read [] 31 (by omega))

-- Prefix comparison survives the 31-byte chunking, independently
-- of any following public literals in an enclosing record.
theorem public_prefix {a b : String} (h : Compare.publicWords a <+: Compare.publicWords b) :
    a.toUTF8.data.toList <+: b.toUTF8.data.toList := by
  have pre : Compare.publicData a <+: Compare.publicData b := by
    simpa [Compare.publicWords,Function.comp_def] using h.map (fun x => x.getD 0)
  obtain ⟨rest,eq⟩ := pre
  obtain ⟨l,first,raw⟩ := packed a
  obtain ⟨r,last,more⟩ := packed b
  rw [← eq] at last
  unfold chunks at first last
  simp [List.mapM_append,first,Option.bind_eq_some_iff] at last
  obtain ⟨xs,_,rfl⟩ := last
  rw [← raw,← more,List.flatten_append]
  exact List.prefix_append ..

#print axioms public_prefix

-- The loop flushes after exactly 31 bytes. Count completed and pending
-- bytes together to size the public suffix before allocating it.
private theorem packing_size (bytes : ByteArray) (i : Nat) (le : i ≤ bytes.size)
    (s : State) (lt : s.fst < 31) :
    (finish (ByteArray.forIn.loop (m:=Id) bytes step i le s)).length =
      (31*s.snd.snd.size + s.fst + i + 30)/31 := by
  induction i generalizing s with
  | zero =>
    obtain ⟨n,w,ws⟩ := s
    change n < 31 at lt
    rw [ByteArray.forIn.loop.eq_1]
    by_cases h : n = 0 <;> simp [finish,h] <;> omega
  | succ i ih =>
    obtain ⟨n,w,ws⟩ := s
    change n < 31 at lt
    rw [ByteArray.forIn.loop.eq_2]
    by_cases full : n+1 = 31 <;> simp only [step,beq_iff_eq,full,if_true,if_false,Bind.bind]
    · rw [ih _ _ (show 0 < 31 by decide)]
      simp only [Array.size_push]
      omega
    · rw [ih _ _ (show n+1 < 31 by omega)]
      dsimp only
      omega

theorem public_length (text : String) :
    (Compare.publicData text).length = (text.utf8ByteSize + 30)/31 := by
  rw [packing,packing_size _ _ _ _ (by decide)]
  simp

private theorem unpack_bound {n w acc out} (ok : unpack w acc n = some out) : w < 2 * 256^n := by
  induction n generalizing w acc with
  | zero => simp [unpack] at ok; omega
  | succ n ih =>
    rw [unpack] at ok
    split at ok
    · have := Nat.pow_pos (show 0 < 256 by decide) (n:=n+1)
      omega
    · have := ih ok
      rw [Nat.pow_succ]
      omega

private theorem chunks_bound {ws parts} (ok : chunks ws = some parts) :
    ∀ w ∈ ws, w < 2^249 := by
  unfold chunks at ok
  induction ws generalizing parts with
  | nil => simp
  | cons w ws ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨_,head,_,rest,_⟩ := ok
    exact List.forall_mem_cons.mpr ⟨unpack_bound head,ih rest⟩

theorem public_bound (text : String) : ∀ w ∈ Compare.publicData text, w < 2^249 := by
  obtain ⟨_,read,_⟩ := packed text
  exact chunks_bound read

#print axioms public_length
#print axioms public_bound

theorem words_roundtrip (text : String) : readWords (Compare.publicWords text) = some text := by
  obtain ⟨parts,read,rebuild⟩ := packed text
  unfold readWords Compare.publicWords
  rw [List.mapM_map]
  change (chunks (Compare.publicData text)).bind _ = _
  rw [read,Option.bind_some,rebuild]
  simp [show ByteArray.mk text.toUTF8.data = text.toUTF8 from rfl,Utf8.roundtrip,guard]

#print axioms public_last
#print axioms words_roundtrip

theorem readWords_iff {slots text} : readWords slots = some text ↔ Compare.publicWords text = slots := by
  constructor
  · intro ok
    simp [readWords,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,eq⟩ := ok
    exact eq
  · rintro rfl
    exact words_roundtrip text

theorem recover_tagged (front : Record.Slots) (snap : Snapshot) :
    recover (front ++ Compare.publicWords (frame snap) ++
      [some (Compare.publicWords (frame snap)).length,some 1]) = some snap := by
  have take (ws : Record.Slots) : (ws.reverse ++ front.reverse).take ws.length = ws.reverse := by
    simp
  simp [recover,guard,take,words_roundtrip,roundtrip]

theorem recover_iff {slots : Record.Slots} {snap : Snapshot} :
    recover slots = some snap ↔ ∃ front, slots = front ++ Compare.publicWords (frame snap) ++
      [some (Compare.publicWords (frame snap)).length,some 1] := by
  constructor
  · intro ok
    unfold recover at ok
    split at ok
    · rename_i n rest eq
      simp [guard,Option.bind_eq_some_iff,decode_iff,readWords_iff] at ok
      refine ⟨(rest.drop n).reverse,?_⟩
      apply List.reverse_inj.mp
      simp [eq,ok.2,Nat.min_eq_left ok.1]
    · contradiction
  · rintro ⟨front,rfl⟩
    exact recover_tagged front snap

-- Even when the two plans use different numbers of prior slots, equal
-- tagged slot lists fix the entry, sibling order, suffixes and raw text.
theorem tagged_injective {left right : Record.Slots} {a b : Snapshot}
    (same : left ++ Compare.publicWords (frame a) ++
      [some (Compare.publicWords (frame a)).length,some 1] =
      right ++ Compare.publicWords (frame b) ++
      [some (Compare.publicWords (frame b)).length,some 1]) : a = b := by
  have first := recover_tagged left a
  rw [same] at first
  exact recover_unique first (recover_tagged right b)

#print axioms tagged_injective
#print axioms recover_tagged
#print axioms recover_iff

-- Splits through a multibyte character, missing separators, alternate
-- decimal spellings, stale tags and trailing bytes must fail.
#guard ["0:EP1:λ0:", "0:EP0:1:λ", "0:EP0:0", "00:EP0:0:", "0:EP00:0:",
  "0:EX0:0:", "0:SL0:0:", "1:EP0:0:EL0:0:", "1:EP0:0:", "0:EP0:0:!"].all
    fun s => (decode s).isNone

#guard Id.run do
  let a : File := ⟨"λ",true,"a\x00:\r\n"⟩
  let b : File := ⟨"x",false,"0:SL0:0:"⟩
  let snap : Snapshot := ⟨a,[b]⟩
  let s := frame snap
  let ws := Compare.publicWords s
  let slots := [none,some 1] ++ ws
  return s == "1:EL2:λ5:a\x00:\r\nSP1:x8:0:SL0:0:" &&
    decode s == some snap &&
    recover (slots ++ [some ws.length,some 1]) == some snap &&
    (recover (slots ++ [some ws.length,some 2])).isNone &&
    (recover (slots ++ [some (ws.length+1),some 1])).isNone &&
    (recover (slots ++ [none,some 1])).isNone

#guard (List.range 64).all fun n =>
  let s := String.mk (List.replicate n 'x') ++ "🌍λ\x00"
  readWords (Compare.publicWords s) == some s

end No.ModuleFrame
