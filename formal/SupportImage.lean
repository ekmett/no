import SupportBody

/- The public byte positions of the retained matrix. Arbitrary bytes
   at these positions are legal prior data, before any equations on
   the retained words have been checked. -/
namespace No.SupportImage
open PublicMatrix RetainedRecord Encoding PaddingMask
set_option exponentiation.threshold 512
variable {p : Rows} {h : Nat} {P : Record.Plan} {c : Profile P} {header b : Bytes}

abbrev count (p : Rows) (h : Nat) := 64 * 2^(depth p.plan h+3)

def reserveWidth (h i : Nat) := if i < h then 64 else 0

-- Four consecutive blocks. The first keeps original wire numbers,
-- each of the other three has a prefix of h complete coins.
def evenWidth (p : Rows) (h i : Nat) :=
  let k := span p.plan h
  if i < 2*k then
    if i < k then p.blockSize i else reserveWidth h (i-k)
  else
    let j := i-2*k
    if j < k then reserveWidth h j else reserveWidth h (j-k)

def active (p : Rows) (h i : Nat) : Bool :=
  let s := i/64
  if s%2 = 0 then decide (i%64 < evenWidth p h (s/2))
  else decide (s/2 ∈ (SupportFrame.shape p h).positions)

def Zeros (m : Frame p h) :=
  ∀ i : Fin (count p h), active p h i.val = false → m.body i = 0

private theorem even_length (x : Witness p h) (i : Nat) :
    (even x i).length = evenWidth p h i := by
  simp only [even,evenWidth,Rows.Witness.block,reserveBlock,reserveWidth]
  split <;> split <;> try split
  all_goals simp only [little_length,List.length_nil]

private theorem zero_coin {j : Nat} (lt : j < 64) : (little 64 0)[j]?.getD 0 = 0 := by
  suffices ∀ n j : Nat, j < n → (little n 0)[j]?.getD 0 = 0 from this _ _ lt
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro j lj
    cases j with
    | zero => rfl
    | succ j => exact ih j (by omega)

private theorem inside {i : Nat} (lt : i < count p h) : i/64/2 < 2^(depth p.plan h+2) := by
  rw [count,Nat.pow_succ] at lt
  omega

theorem zeros {x : Witness p h} (pad : SupportFrame.Padded x) : Zeros (frame x) := by
  intro i off
  have lt := inside (p:=p) (h:=h) i.isLt
  simp only [frame,slot,dif_pos lt,active] at off ⊢
  split
  · rename_i parity
    rw [if_pos parity,decide_eq_false_iff_not] at off
    rw [List.getElem?_eq_none (by rw [even_length]; omega)]
    rfl
  · rename_i parity
    rw [if_neg parity,decide_eq_false_iff_not] at off
    rw [pad ⟨_,lt⟩ off]
    exact zero_coin (by omega)

-- Project back to declaration order, then X, Y, Z and public odd slots.
-- All reads use the original matrix byte addresses.
def chunk (m : Frame p h) (s n : Nat) : Bytes :=
  List.ofFn fun j : Fin n => m.read (64*s+j.val)

def words (m : Frame (.retained P c) h) : Bytes :=
  (idsFor P c.allow).flatMap fun i => chunk m (2*i) (c.bytes i)

def coin (m : Frame p h) (s : Nat) : Coin := Fin.ofNat _ (decode (chunk m s 64))

def reserve (m : Frame p h) (j : Column) (i : Fin h) :=
  coin m (2*(offset p.plan h j+i.val))

def odd (m : Frame p h) (i : Fin (2^(depth p.plan h+2))) : Coin :=
  if i.val ∈ (SupportFrame.shape p h).positions then coin m (2*i.val+1) else 0

def addresses (P : Record.Plan) (c : Profile P) (h : Nat) : List Nat :=
  let bytes := fun s n => List.ofFn fun j : Fin n => 64*s+j.val
  let payload := (idsFor P c.allow).flatMap fun i => bytes (2*i) (c.bytes i)
  let col := fun j => List.ofFn fun i : Fin h => 2*(offset P h j+i.val)
  let s := SupportFrame.shape (.retained P c) h
  let lanes := List.ofFn fun k => 2*(LaneSupport.slot s k).val+1
  payload ++ (col .x ++ col .y ++ col .z ++ lanes).flatMap (fun i => bytes i 64)

def pull (m : Frame (.retained P c) h) : Bytes := (addresses P c h).map m.read

theorem pull_eq (m : Frame (.retained P c) h) :
    pull m = (addresses P c h).map m.read := rfl

private theorem coin_bytes (m : Frame p h) (s : Nat) :
    little 64 (coin m s).val = chunk m s 64 := by
  have len : (chunk m s 64).length = 64 := List.length_ofFn
  have small := decode_lt (chunk m s 64)
  have eq := little_decode (chunk m s 64)
  rw [len] at small eq
  rw [coin,Fin.val_ofNat,Nat.mod_eq_of_lt (show decode (chunk m s 64) < 2^512 from small)]
  exact eq

private theorem pull_parts (m : Frame (.retained P c) h) :
    pull m =
      let cs := List.ofFn (reserve m .x) ++ List.ofFn (reserve m .y) ++ List.ofFn (reserve m .z)
      let lanes := List.ofFn fun k =>
        odd m (LaneSupport.slot (SupportFrame.shape (.retained P c) h) k)
      words m ++ (cs ++ lanes).flatMap (fun t => little 64 t.val) := by
  have live (k) : odd m (LaneSupport.slot (SupportFrame.shape (.retained P c) h) k) =
      coin m (2*(LaneSupport.slot (SupportFrame.shape (.retained P c) h) k).val+1) := by
    exact if_pos (List.getElem_mem k.isLt)
  have mapped {n} {A B : Type} (f : A → B) (g : Fin n → A) :
      (List.ofFn g).map f = List.ofFn (fun i => f (g i)) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map,List.getElem_ofFn]
  simp only [pull,addresses,List.map_append,List.map_flatMap]
  simp only [List.flatMap_def,List.map_append,mapped,words,reserve,live,coin_bytes,chunk]
  rfl

private theorem split_blocks {is : List Nat} {f g : Nat → Bytes}
    (same : is.flatMap f = is.flatMap g) (length : ∀ i, (f i).length = (g i).length) :
    ∀ i ∈ is, f i = g i := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons] at same
    obtain ⟨head,tail⟩ := List.append_inj same (length i)
    exact List.forall_mem_cons.mpr ⟨head,ih tail⟩

variable (m : Frame (.retained P c) h)

private theorem record_exists (ok : Valid P) :
    ∃ r : Rows.Witness (.retained P c),
      encodeFor P c.allow c.bytes (Record.values r.words) = words m ∧
      ∀ i, r.block i = chunk m (2*i) ((Rows.retained P c).blockSize i) := by
  have len : (words m).length = (widths P c).sum := by
    simp [words,widths,List.length_flatMap,chunk]
  obtain ⟨⟨ins,xs⟩,hit⟩ := Option.isSome_iff_exists.mp
    ((exact_sizeWith (p:=P) (c:=c) (b:=words m)).mpr ⟨ok,len⟩)
  have same := (priorWith hit).2.2.1
  refine ⟨.ofRead hit,same,?_⟩
  intro i
  rw [Rows.Witness.block_retained]
  simp only [Rows.blockSize,Rows.retained]
  split
  · rename_i keep
    unfold encodeFor words at same
    exact split_blocks same (by intro j; rw [little_length,chunk,List.length_ofFn]) _ keep
  · simp [chunk]

private def assemble (r : Rows.Witness (.retained P c)) : Witness (.retained P c) h :=
  ⟨m.header,r,reserve m,odd m⟩

private theorem assembled {r : Rows.Witness (.retained P c)}
    (eq : encodeFor P c.allow c.bytes (Record.values r.words) = words m) :
    SupportBody.body (assemble m r) = pull m := by
  let x := assemble m r
  let cs := List.ofFn (reserve m .x) ++ List.ofFn (reserve m .y) ++ List.ofFn (reserve m .z)
  have pre : (coinList x).take (3*h) = cs := by
    have len : cs.length = 3*h := by
      simp only [cs,List.length_append,List.length_ofFn]; omega
    rw [← len]
    exact List.take_left
  change SupportBody.body x = pull m
  rw [SupportBody.body,SupportFrame.packed,pre]
  simp only [x,assemble,eq,pull_parts]
  rfl

private theorem reserve_bytes (r : Rows.Witness (.retained P c)) (col : Column) (i : Nat) :
    reserveBlock (assemble m r) col i =
      chunk m (2*(offset P h col+i)) (reserveWidth h i) := by
  unfold reserveBlock reserveWidth
  split
  · exact coin_bytes m _
  · simp [chunk]

private theorem even_bytes {r : Rows.Witness (.retained P c)}
    (blocks : ∀ i, r.block i = chunk m (2*i) ((Rows.retained P c).blockSize i)) (i : Nat) :
    even (assemble m r) i = chunk m (2*i) (evenWidth (.retained P c) h i) := by
  simp only [even,evenWidth,Rows.retained]
  split <;> split
  · exact blocks i
  all_goals rw [reserve_bytes]; simp only [offset]; congr 2 <;> omega

private theorem at_byte {k n : Nat} (i : Fin (count (.retained P c) h))
    (idx : k = i.val/64) (live : i.val%64 < n) :
    (chunk m k n)[i.val%64]?.getD 0 = m.body i := by
  simp only [chunk,List.getElem?_ofFn,dif_pos live,Option.getD_some]
  rw [idx,Nat.div_add_mod,Frame.read,dif_pos i.isLt]

-- Pulling is total even on matrices with nonzero padding. Re-scattering
-- preserves every live byte and clears precisely the inactive addresses.
theorem scatter (ok : Valid P) :
    ∃ x, SupportBody.read P c h m.header (pull m) = some x ∧
      ∀ i : Fin (count (.retained P c) h), (frame x).body i =
        if active (.retained P c) h i.val then m.body i else 0 := by
  obtain ⟨r,eq,blocks⟩ := record_exists m ok
  have pad : SupportFrame.Padded (assemble m r) := by
    intro i off
    exact if_neg off
  refine ⟨assemble m r,SupportBody.read_iff.mpr ⟨ok,rfl,pad,assembled m eq⟩,?_⟩
  intro i
  split
  · rename_i live
    have lt := inside (p:=.retained P c) (h:=h) i.isLt
    simp only [frame,slot,dif_pos lt,active] at live ⊢
    split
    · rename_i parity
      rw [if_pos parity,decide_eq_true_eq] at live
      rw [even_bytes m blocks]
      exact at_byte m i (by omega) live
    · rename_i parity
      rw [if_neg parity,decide_eq_true_eq] at live
      simp only [assemble,odd,if_pos live,coin_bytes]
      exact at_byte m i (by omega) (by omega)
  · rename_i off
    exact zeros pad i (by simpa using off)

variable {m}

theorem recover (ok : Valid P) (head : m.header = header) (zero : Zeros m) :
    ∃ x, SupportBody.read P c h header (pull m) = some x ∧ frame x = m := by
  subst header
  obtain ⟨x,hit,agree⟩ := scatter m ok
  refine ⟨x,hit,?_⟩
  have body : (frame x).body = m.body := by
    funext i
    rw [agree]
    split
    · rfl
    · rename_i off
      exact (zero i (by simpa using off)).symm
  have head : (frame x).header = m.header := (SupportBody.read_iff.mp hit).2.1.symm
  have eq := congr (congrArg (@Frame.mk (.retained P c) h) head) body
  exact eq

theorem image_iff (ok : Valid P) :
    m.header = header ∧ Zeros m ↔
      ∃ b x, SupportBody.read P c h header b = some x ∧ frame x = m := by
  constructor
  · rintro ⟨head,zero⟩
    exact ⟨pull m,recover ok head zero⟩
  · rintro ⟨b,x,read,rfl⟩
    obtain ⟨_,head,pad,_⟩ := SupportBody.read_iff.mp read
    exact ⟨head.symm,zeros pad⟩

theorem unique {d : Bytes} {x y : Witness (.retained P c) h}
    (left : SupportBody.read P c h header b = some x)
    (right : SupportBody.read P c h header d = some y)
    (same : frame x = frame y) : b = d ∧ x = y := by
  obtain ⟨ok,_,_,bx⟩ := SupportBody.read_iff.mp left
  have eq := PublicMatrix.unique x ok same
  subst y
  exact ⟨bx.symm.trans (SupportBody.read_iff.mp right).2.2.2,rfl⟩

-- No equation check on the retained words is used for this inverse.
theorem pull_frame {x : Witness (.retained P c) h}
    (hit : SupportBody.read P c h header b = some x) : pull (frame x) = b := by
  obtain ⟨ok,head,pad,_⟩ := SupportBody.read_iff.mp hit
  obtain ⟨_,read,same⟩ := recover (m:=frame x) ok head.symm (zeros pad)
  exact (unique read hit same).1

-- Each physical byte has the same value at its public dense address.
theorem byte {x : Witness (.retained P c) h} {j i : Nat}
    (hit : SupportBody.read P c h header b = some x)
    (atPos : (addresses P c h)[j]? = some i) :
    b[j]? = some ((frame x).read i) := by
  rw [← pull_frame hit,pull_eq,List.getElem?_map,atPos]
  rfl

-- Empty and implicit payload coordinates stay zero. A one-byte wire has
-- an entire odd coin even when the value at its even address is zero.
#guard Id.run do
  let P : Record.Plan := ⟨16,[none,some 0,none,some 255,none],
    [.le 0 1,.le 2 3,.add 0 2 4,.eq 4 2]⟩
  let c := Profile.honest P
  let p := Rows.retained P c
  let mask := active p 1
  let m : Frame p 1 := ⟨[7],fun i => if i.val == 256 then 0 else 22⟩
  let b := pull m
  let some x := SupportBody.read P c 1 m.header b | return false
  let get := (frame x).read
  return !mask 0 && !mask 64 && !mask 128 && mask 256 && !mask 257 && mask 320 &&
    !mask 512 && mask 1024 && mask 1151 && !mask 1152 && !mask 1216 &&
    b == (0 :: List.replicate (7*64) 22) && get 64 == 0 && get 128 == 0 &&
    get 256 == 0 && get 257 == 0 && get 320 == 22 && get 1151 == 22 && get 1152 == 0

-- A retained square occupies two bytes, whether or not it is correct.
#guard Id.run do
  let P : Record.Plan := ⟨16,[none,some 0,none],[.mul 0 0 2]⟩
  let c := Profile.full P
  return ([4,5] : Bytes).all fun out => Id.run do
    let b := [2,0,out,0] ++ List.replicate 128 0
    let some x := SupportBody.read P c 0 [] b | return false
    return pull (frame x) == b && Record.check P x.record.inputs == (out == 4)

#print axioms zeros
#print axioms scatter
#print axioms recover
#print axioms image_iff
#print axioms unique
#print axioms pull_frame
#print axioms byte
end No.SupportImage
