import PublicOpening
import CompareWidths
import WireMatrix

/- A prospective single opening. The plan, reserve count, header and
   indexed byte matrix are fixed before selecting a field. No commitment
   algorithm, hiding property or distribution of the coins is assumed. -/
namespace No.PublicMatrix
open Encoding WireOpening WireSumcheck PaddingMask InterleavedView
variable {p : Rows} {h : Nat} {P : Record.Plan} {c : RetainedRecord.Profile P}

def depth (p : Record.Plan) (h : Nat) :=
  let n := max p.slots.length h
  if n ≤ 1 then 0 else (n-1).log2+1

abbrev span (p : Record.Plan) (h : Nat) := 2^depth p h

theorem fits (p : Record.Plan) (h : Nat) :
    p.slots.length ≤ span p h ∧ h ≤ span p h := by
  let n := max p.slots.length h
  apply Nat.max_le.mp
  change n ≤ 2^(if n ≤ 1 then 0 else (n-1).log2+1)
  split
  · assumption
  · have := @Nat.lt_log2_self (n-1)
    omega

abbrev Coin := Fin (2^512)

-- Reserve labels are positions within the declared reserve, never field
-- elements. The odd lane has a coin even opposite a zero padding slot.
structure Witness (p : Rows) (h : Nat) where
  header : Bytes
  record : Rows.Witness p
  reserve : Column → Fin h → Coin
  lane : Fin (2^(depth p.plan h+2)) → Coin

-- The plan and h are public indices of the commitment relation. Its
-- input includes a separate public header, outside the MLE domain.
structure Frame (p : Rows) (h : Nat) where
  header : Bytes
  body : Fin (64 * 2^(depth p.plan h+3)) → UInt8

variable (x : Witness p h)

def reserveBlock (j : Column) (i : Nat) : Bytes :=
  if lt : i < h then little 64 (x.reserve j ⟨i,lt⟩).val else []

def even (i : Nat) : Bytes :=
  let k := span p.plan h
  if i < 2*k then
    if i < k then x.record.block i else reserveBlock x .x (i-k)
  else
    let j := i-2*k
    if j < k then reserveBlock x .y j else reserveBlock x .z (j-k)

def slot (i : Nat) : Bytes :=
  if lt : i/2 < 2^(depth p.plan h+2) then
    if i%2 = 0 then even x (i/2) else little 64 (x.lane ⟨i/2,lt⟩).val
  else []

def frame : Frame p h where
  header := x.header
  body j := (slot x (j.val/64))[j.val%64]?.getD 0

def Frame.read (m : Frame p h) (i : Nat) :=
  if lt : i < 64 * 2^(depth p.plan h+3) then m.body ⟨i,lt⟩ else 0

def ofFixed (r : Fixed P) (h : Nat) (reserve : Column → Fin h → Coin)
    (lane : Fin (2^(depth P h+2)) → Coin) : Witness (.full P) h :=
  ⟨Encoding.message r.limbs r.planHash r.nonce [],.ofFixed r,reserve,lane⟩

theorem size : (frame x).header.length + 64 * 2^(depth p.plan h+3) =
    x.header.length + 512 * span p.plan h := by
  rw [Nat.pow_add]
  simp only [frame,span]
  omega

theorem full_size (r : Fixed P) (h : Nat) (reserve : Column → Fin h → Coin)
    (lane : Fin (2^(depth P h+2)) → Coin) :
    (frame (ofFixed r h reserve lane)).header.length + 64 * 2^(depth P h+3) =
      headerSize + 512 * span P h := by
  rw [show (frame (ofFixed r h reserve lane)).header.length = headerSize from (framed r.toBounded).1,
    Nat.pow_add]
  unfold span
  omega

theorem address (i j : Nat) (lt : j < 64) :
    (frame x).read (64*i+j) = (slot x i)[j]?.getD 0 := by
  rw [Frame.read]
  split
  · simp only [frame,Nat.mul_add_div (by decide : 0 < 64),Nat.div_eq_of_lt lt,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
  · rename_i out
    rw [Nat.pow_succ] at out
    rw [slot,dif_neg (by omega)]
    simp

theorem even_slot (i : Nat) (lt : i < 2^(depth p.plan h+2)) :
    slot x (2*i) = even x i := by simp [slot,lt]

theorem lane_slot (i : Fin (2^(depth p.plan h+2))) :
    slot x (2*i.val+1) = little 64 (x.lane i).val := by
  rw [slot,Nat.mul_add_div (by decide : 0 < 2),show 1/2=0 from rfl,Nat.add_zero,
    dif_pos i.isLt,Nat.mul_add_mod]
  rfl

theorem payload (i : Nat) (live : i < p.plan.slots.length) :
    slot x (2*i) = x.record.block i := by
  have fit : i < span p.plan h := Nat.lt_of_lt_of_le live (fits p.plan h).1
  have lt : i < 2^(depth p.plan h+2) := by rw [Nat.pow_add]; unfold span at fit; omega
  rw [even_slot x i lt,even,if_pos (by omega),if_pos fit]

theorem full_payload (w : Witness (.full P) h) (i : Nat) (live : i < P.slots.length) :
    slot w (2*i) = little (P.width/8) (Record.values w.record.words i) := by
  rw [payload w i live,Rows.Witness.block_full,if_pos live]

-- The dense path still uses exactly the old fixed-width payload bytes,
-- at all positions including the zero padding beyond the last wire.
theorem full_block (r : Fixed P) (i : Nat) :
    (Rows.Witness.ofFixed r).block i = WireMatrix.block P r.bytes i := by
  rw [Rows.Witness.block_full,WireMatrix.block]
  split
  · rename_i live
    have width : P.width/8 = 2*r.limbs := by have := r.width; omega
    rw [WireStream.displacement r.toBounded live,width]
    rfl
  · rfl

def offset (p : Record.Plan) (h : Nat) : Column → Nat
  | .x => span p h
  | .y => 2*span p h
  | .z => 3*span p h

theorem reserve_slot (j : Column) (i : Nat) (lt : i < span p.plan h) :
    slot x (2*(offset p.plan h j + i)) = reserveBlock x j i := by
  have room : offset p.plan h j + i < 2^(depth p.plan h+2) := by
    rw [Nat.pow_add]
    cases j <;> simp only [offset,span] <;> unfold span at lt <;> omega
  rw [even_slot x _ room,even]
  cases j <;> simp only [offset] <;> split <;> try split
  all_goals first | omega | congr 1; omega

theorem payload_padding {i j : Nat} (slotFit : i < span p.plan h) (byteFit : j < 64)
    (empty : p.plan.slots.length ≤ i ∨ p.blockSize i ≤ j) :
    (frame x).read (64*(2*i)+j) = 0 := by
  rw [address x _ _ byteFit]
  by_cases live : i < p.plan.slots.length
  · have off := empty.resolve_left (Nat.not_le_of_gt live)
    rw [payload x _ live,Rows.Witness.block,List.getElem?_eq_none (by rw [little_length]; exact off)]
    rfl
  rw [even_slot x _ (by rw [Nat.pow_add]; unfold span at slotFit; omega),
    even,if_pos (by omega),if_pos slotFit,x.record.block_out (Nat.le_of_not_gt live)]
  simp

theorem reserve_padding (col : Column) {i j : Nat} (slotFit : i < span p.plan h)
    (byteFit : j < 64) (off : h ≤ i) :
    (frame x).read (64*(2*(offset p.plan h col+i))+j) = 0 := by
  rw [address x _ _ byteFit,reserve_slot x _ _ slotFit,reserveBlock,dif_neg (by omega)]
  simp

private theorem slot_length (ok : RetainedRecord.Valid p.plan)
    (i : Nat) : (slot x i).length ≤ 64 := by
  simp only [slot,even]
  split <;> try split
  · split <;> split
    · exact x.record.block_length ok _
    all_goals unfold reserveBlock; split <;> simp only [little_length,List.length_nil] <;> omega
  · rw [little_length]; omega
  · decide

variable {F Ω : Type} [Lean.Grind.Field F] [DecidableEq F] {q : Nat} (s : Schedule F)

-- The schedule assigns distinct field roots to the original positions.
-- No field element or sorted order enters the prior frame.
def coins (cast : Nat → F) (count : s.reserve.length = h) : s.Coins := fun t =>
  let i := s.reserve.idxOf t.2.val
  have lt : i < h := by rw [← count]; exact List.idxOf_lt_length_of_mem t.2.property
  cast (x.reserve t.1 ⟨i,lt⟩).val

def lane (cast : Nat → F) : Cells F (depth p.plan h+2) := fun i => cast (x.lane i).val

omit [Lean.Grind.Field F] in
theorem position {xs : List F} {i : Nat} {y : F} (nd : xs.Nodup)
    (hit : xs[i]? = some y) : xs.idxOf y = i := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => simp at hit; subst y; simp
    | succ i =>
      rw [List.getElem?_cons_succ] at hit
      have diff : x ≠ y := by intro eq; exact fresh (eq ▸ List.mem_of_getElem? hit)
      simp [List.idxOf_cons,show (x == y) = false by simp [diff],ih nd hit]

set_option exponentiation.threshold 512 in
private theorem coin_decode (c : Coin) : decode (little 64 c.val) = c.val :=
  roundtrip (by rw [show (256:Nat) = 2^8 from rfl, ← Nat.pow_mul]; exact c.isLt)

theorem reserve_value (e : Air.Encoding F q) (valid : s.Valid)
    (count : s.reserve.length = h) (j : Column) (i : Nat) :
    e.cast (decode (reserveBlock x j i)) =
      (s.reserve[i]?.map (s.noise (coins x s e.cast count) j)).getD 0 := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp valid.domain.distinct).1).2.1
  unfold reserveBlock
  split
  · rename_i lt
    have mem := List.getElem_mem (l:=s.reserve) (n:=i) (by omega)
    have hit := List.getElem?_eq_getElem (l:=s.reserve) (i:=i) (by omega)
    rw [coin_decode,hit]
    simp only [Option.map_some,Option.getD_some,Schedule.noise,dif_pos mem,coins]
    have eq := position nd hit
    congr 3
    exact (Fin.ext eq).symm
  · rw [List.getElem?_eq_none (by omega)]
    exact zero_cast e

private theorem data_cell (e : Air.Encoding F q) (valid : s.Valid)
    (count : s.reserve.length = h) (i : Fin (2^(depth p.plan h+2))) :
    e.cast (decode (even x i.val)) =
      PublicOpening.data s p e.cast (depth p.plan h) x.record.block (coins x s e.cast count) i := by
  let k := span p.plan h
  let r := fun j (n : Nat) => (s.reserve[n]?.map (s.noise (coins x s e.cast count) j)).getD 0
  change _ = if i.val < 2*k then
    if i.val < k then e.cast (decode (x.record.block i.val)) else r .x (i.val-k)
    else if i.val-2*k < k then r .y (i.val-2*k) else r .z (i.val-2*k-k)
  simp only [even]
  split <;> split
  · rfl
  all_goals exact reserve_value x s e valid count _ _

def matrix (cast : Nat → F) (m : Frame p h) : WireSumcheck.Vector F :=
  fun i => cast (m.read i).toNat

omit [DecidableEq F] in
theorem at_cell (e : Air.Encoding F q) (i j : Nat) (lt : j < 2^6) :
    matrix e.cast (frame x) (2^6*i+j) = WireMatrix.digit e.cast (slot x i) j := by
  change e.cast ((frame x).read (64*i+j)).toNat = _
  rw [address x i j lt,WireMatrix.digit]
  cases (slot x i)[j]? with
  | some _ => rfl
  | none => exact zero_cast e

theorem decoded (e : Air.Encoding F q) (valid : s.Valid) (count : s.reserve.length = h) :
    (fun i => e.cast (decode (slot x i))) =
      lanes (InterleavedView.cells (PublicOpening.data s p e.cast (depth p.plan h)
        x.record.block (coins x s e.cast count))) (InterleavedView.cells (lane x e.cast)) := by
  funext i
  simp only [slot,lanes,InterleavedView.cells]
  split
  · split
    · exact data_cell x s e valid count ⟨i/2, by assumption⟩
    · exact congrArg e.cast (coin_decode _)
  · split <;> exact zero_cast e

variable {k a w : Nat}

-- The six fixed coordinates consume the low byte-address bits. The
-- remaining coordinates are the original interleaved sumcheck path.
theorem compatibility (parsed : RetainedRecord.Valid p.plan)
    (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))
    (valid : s.Valid) (count : s.reserve.length = h) (zs : List F) :
    scale 6 (e.cast 256) *
      evaluate (matrix e.cast (frame x)) (WireMatrix.point 6 (e.cast 256) ++ zs) =
      evaluate (lanes (InterleavedView.cells (PublicOpening.data s p e.cast (depth p.plan h)
        x.record.block (coins x s e.cast count))) (InterleavedView.cells (lane x e.cast))) zs := by
  rw [WireMatrix.blocks passed e (Nat.le_refl 6) _ _ (slot_length x parsed) (at_cell x e),
    decoded x s e valid count]

theorem layout {u : F} (valid : s.Valid) (order : s.active.map s.selectors = MaskedWire.selectors p)
    (opening : u ∈ s.points) (count : s.reserve.length = h) :
    PublicOpening.Layout s p (depth p.plan h) u :=
  ⟨valid,order,opening,(fits p.plan h).1,count.symm ▸ (fits p.plan h).2⟩

def opened (cast : Nat → F) (auth : WireSumcheck.Opening F) : WireSumcheck.Opening F :=
  fun zs y => ∃ v, auth (WireMatrix.point 6 (cast 256) ++ zs) v ∧ y = scale 6 (cast 256)*v

theorem complete {u : F} (parsed : RetainedRecord.Valid p.plan)
    (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))
    (layout : PublicOpening.Layout s p (depth p.plan h) u) (count : s.reserve.length = h)
    {auth : WireSumcheck.Opening F}
    (opens : ∀ zs, zs.length = 6+(depth p.plan h+3) →
      auth zs (evaluate (matrix e.cast (frame x)) zs))
    (A B z : F) (nz : z ≠ 0) (xs : List F) (len : xs.length = depth p.plan h+2) :
    let d := depth p.plan h
    let c := coins x s e.cast count
    let reply := MaskedWire.respond s x.record e.cast c u
    let claim := Rows.claims e.cast p s.n s.active u reply
    let proof := PublicOpening.transcript (PublicOpening.data s p e.cast d x.record.block c)
      (lane x e.cast) (PublicOpening.coefficients s p e.cast d u A B) (z::xs)
    PublicOpening.Accept s p e.cast d u claim reply (opened e.cast auth) proof (A::B::z::xs) := by
  apply PublicOpening.complete s layout x.record e (coins x s e.cast count) (lane x e.cast)
    _ A B z nz xs len
  intro zs length
  exact ⟨_,opens _ (by rw [List.length_append,WireMatrix.length,length]),
    (compatibility x s parsed passed e layout.valid count zs).symm⟩

-- Bind one framed byte matrix before q. The two singleton predicates
-- below serve only to specialize the older two-stage theorem.
theorem sound {u : F} (parsed : RetainedRecord.Valid p.plan)
    (prior : Frame p h → Prop) (fixed : prior (frame x))
    (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))
    (layout : PublicOpening.Layout s p (depth p.plan h) u) (count : s.reserve.length = h)
    {auth : WireSumcheck.Opening F}
    (binding : ∀ m, prior m → ∀ zs y, zs.length = 6+(depth p.plan h+3) →
      auth zs y → y = evaluate (matrix e.cast m) zs)
    {reply : Reply F} (wrong : reply ≠ MaskedWire.respond s x.record e.cast
      (coins x s e.cast count) u)
    {claim : Extraction.Slot → F} {tapes : List Ω} {path : Ω → List F}
    {out : Ω → Bool} {prove : Strategy F} {proof : Ω → PublicOpening.Proof F}
    (draws : Draws (PrimeCheck.modulus k) (depth p.plan h+3+2) tapes path)
    (causal : ∀ ω ∈ tapes, PublicOpening.Causal prove (proof ω) (path ω))
    (accept : ∀ ω ∈ tapes, out ω = true →
      PublicOpening.Accept s p e.cast (depth p.plan h) u claim reply (opened e.cast auth)
        (proof ω) (path ω)) :
    PrimeCheck.modulus k * Distance.count tapes (fun ω => out ω = true) ≤
      (1+2*(depth p.plan h+3)) * tapes.length := by
  let c := coins x s e.cast count
  let R := lane x e.cast
  refine PublicOpening.sound s layout (fun m => m = x.record.block) x.record rfl e
    (by unfold PrimeCheck.modulus; omega) (fun c' R' => c' = c ∧ R' = R) c R
    ⟨rfl,rfl⟩ ?_ wrong draws causal accept
  rintro _ rfl _ _ ⟨rfl,rfl⟩ zs _ len ⟨v,hit,rfl⟩
  rw [binding _ fixed _ _ (by rw [List.length_append,WireMatrix.length,len]) hit]
  exact compatibility x s parsed passed e layout.valid count zs

private theorem equal_block {y : Witness p h} {i}
    (parsed : RetainedRecord.Valid p.plan)
    (eq : frame x = frame y) (len : (slot x i).length = (slot y i).length) :
    slot x i = slot y i := by
  apply List.ext_getElem len
  intro j hx hy
  have small := Nat.lt_of_lt_of_le hx (slot_length x parsed i)
  have same := congrArg (fun m => Frame.read m (64*i+j)) eq
  dsimp only at same
  rwa [address x _ _ small,address y _ _ small,
    List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy] at same

-- Equal framed inputs determine all integer words and both sets of
-- coins before reduction. Equality of commitments needs its own proof.
theorem unique {y : Witness p h} (parsed : RetainedRecord.Valid p.plan)
    (eq : frame x = frame y) : x = y := by
  have head : x.header = y.header := congrArg Frame.header eq
  have record : x.record = y.record := by
    apply Rows.Witness.block_injective parsed
    intro i hi
    have same := equal_block x (i:=2*i) parsed eq
      (by rw [payload x i hi,payload y i hi]; simp only [Rows.Witness.block,little_length])
    rwa [payload x i hi,payload y i hi] at same
  have reserve : x.reserve = y.reserve := by
    funext col i
    have live := Nat.lt_of_lt_of_le i.isLt (fits p.plan h).2
    have atPos (r : Witness p h) :
        slot r (2*(offset p.plan h col+i.val)) = little 64 (r.reserve col i).val := by
      rw [reserve_slot r col _ live,reserveBlock,dif_pos i.isLt]
    have same := equal_block x (i:=2*(offset p.plan h col+i.val)) parsed eq
      (by rw [atPos x,atPos y,little_length,little_length])
    rw [atPos x,atPos y] at same
    exact Fin.ext ((coin_decode _).symm.trans ((congrArg decode same).trans (coin_decode _)))
  have masks : x.lane = y.lane := by
    funext i
    have same := equal_block x (i:=2*i.val+1) parsed eq
      (by rw [lane_slot x i,lane_slot y i,little_length,little_length])
    rw [lane_slot x i,lane_slot y i] at same
    exact Fin.ext ((coin_decode _).symm.trans ((congrArg decode same).trans (coin_decode _)))
  cases x; cases y; simp_all only

def start (h : Nat) : Column → Nat
  | .x => 0
  | .y => h
  | .z => 2*h

set_option exponentiation.threshold 512 in
def fromCoins (header : Bytes) (r : Rows.Witness p) (h : Nat) (bs : List Coin) :
    Witness p h where
  header := header
  record := r
  reserve j i := bs[start h j + i.val]?.getD 0
  lane i := bs[3*h+i.val]?.getD 0

def coinList (x : Witness p h) :=
  List.ofFn (x.reserve .x) ++ List.ofFn (x.reserve .y) ++
    List.ofFn (x.reserve .z) ++ List.ofFn x.lane

def compactBody (x : Witness p h) :=
  ((List.range p.plan.slots.length).flatMap x.record.block) ++
    (coinList x).flatMap (fun r => little 64 r.val)

def message (x : Witness p h) :=
  x.header ++ (match p.profile with
    | none => List.ofFn (frame x).body
    | some _ => compactBody x)

theorem coinList_length : (coinList x).length = 3*h + 2^(depth p.plan h+2) := by
  simp only [coinList,List.length_append,List.length_ofFn]
  omega

private theorem reserve_index (j : Column) (i : Fin h) :
    (coinList x)[start h j + i.val]? = some (x.reserve j i) := by
  cases j <;> simp only [coinList,start,List.append_assoc]
  · rw [List.getElem?_append_left (by rw [List.length_ofFn]; omega),Nat.zero_add,
      List.getElem?_ofFn,dif_pos i.isLt]
  · rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,
      Nat.add_sub_cancel_left,List.getElem?_append_left (by rw [List.length_ofFn]; omega),
      List.getElem?_ofFn,dif_pos i.isLt]
  · rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,
      List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,
      show 2*h+i.val-h-h = i.val by omega,
      List.getElem?_append_left (by rw [List.length_ofFn]; omega),List.getElem?_ofFn,dif_pos i.isLt]

private theorem lane_index (i : Fin (2^(depth p.plan h+2))) :
    (coinList x)[3*h + i.val]? = some (x.lane i) := by
  rw [coinList,List.getElem?_append_right (by
      simp only [List.length_append,List.length_ofFn]; omega)]
  simp only [List.length_append,List.length_ofFn,show 3*h+i.val-(h+h+h) = i.val by omega,
    List.getElem?_ofFn,dif_pos i.isLt]

set_option exponentiation.threshold 512 in
theorem coinList_fromCoins (header : Bytes) (r : Rows.Witness p) (h : Nat) (bs : List Coin)
    (len : bs.length = 3*h + 2^(depth p.plan h+2)) :
    coinList (fromCoins header r h bs) = bs := by
  let w := fromCoins header r h bs
  apply List.ext_getElem (by rw [coinList_length,len])
  intro i hi hj
  have eq : (coinList w)[i]? = bs[i]? := by
    have step (j : Column) (k : Fin h) (atPos : i = start h j + k.val) :
        (coinList w)[i]? = bs[i]? := by
      rw [atPos,reserve_index]
      simp only [w,fromCoins,List.getElem?_eq_getElem (atPos ▸ hj),Option.getD_some]
    by_cases a : i < h
    · exact step .x ⟨i,a⟩ (by simp [start])
    by_cases b : i < 2*h
    · exact step .y ⟨i-h,by omega⟩ (by simp only [start]; omega)
    by_cases d : i < 3*h
    · exact step .z ⟨i-2*h,by omega⟩ (by simp only [start]; omega)
    let k : Fin (2^(depth p.plan h+2)) := ⟨i-3*h,by omega⟩
    have atPos : i = 3*h+k.val := by simp only [k]; omega
    rw [atPos,lane_index]
    simp only [w,fromCoins,List.getElem?_eq_getElem (atPos ▸ hj),Option.getD_some]
  exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
    (eq.trans (List.getElem?_eq_getElem hj)))

theorem fromCoins_coinList : fromCoins x.header x.record h (coinList x) = x := by
  have a : (fromCoins x.header x.record h (coinList x)).reserve = x.reserve := by
    funext j i
    simp only [fromCoins,reserve_index,Option.getD_some]
  have b : (fromCoins x.header x.record h (coinList x)).lane = x.lane := by
    funext i
    simp only [fromCoins,lane_index,Option.getD_some]
  cases x
  simp only [fromCoins] at a b ⊢
  rw [a,b]

private theorem flatten_filter (is : List Nat) (keep : Nat → Bool) (f : Nat → Bytes) :
    (is.filter keep).flatMap f = is.flatMap (fun i => if keep i then f i else []) := by
  induction is with
  | nil => rfl
  | cons i is ih => cases h : keep i <;> simp [h,ih]

open RetainedRecord in
theorem compact_eq (w : Witness (.retained P c) h) :
    compactBody w = encodeFor P c.allow c.bytes (Record.values w.record.words) ++
      (coinList w).flatMap (fun r => little 64 r.val) := by
  unfold compactBody encodeFor idsFor indices
  rw [flatten_filter]
  congr 1
  simp only [Rows.retained,Boundary.mask,List.length_mapIdx,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  rw [Rows.Witness.block_retained]
  simp only [idsFor,indices,Boundary.mask,List.mem_filter,List.mem_range,List.length_mapIdx,
    lt,true_and]

-- Omitted words and padding occupy no compact bytes. Every odd slot
-- has its own 64-byte coin.
section Compact
open RetainedRecord
set_option exponentiation.threshold 512

private def readCoins : Nat → Bytes → List Coin
  | 0, _ => []
  | n+1, bs => Fin.ofNat _ (decode (bs.take 64)) :: readCoins n (bs.drop 64)

private theorem pieces {b : Bytes} {n : Nat} (len : b.length = n) (tail : Bytes) :
    (b ++ tail).take n = b ∧ (b ++ tail).drop n = tail := by
  subst n
  exact ⟨List.take_left,List.drop_left⟩

private theorem read_coins (cs : List Coin) :
    readCoins cs.length (cs.flatMap fun r => little 64 r.val) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨first,rest⟩ := pieces (little_length 64 c.val) (cs.flatMap fun r => little 64 r.val)
    rw [List.length_cons,List.flatMap_cons,readCoins,first,rest,coin_decode,ih]
    exact congrArg (fun coin => coin :: cs) (Fin.ext (Nat.mod_eq_of_lt c.isLt))

private theorem write_coins (n : Nat) (bs : Bytes) (len : bs.length = n*64) :
    (readCoins n bs).length = n ∧
      ((readCoins n bs).flatMap fun r => little 64 r.val) = bs := by
  induction n generalizing bs with
  | zero => simp [readCoins,show bs = [] from List.eq_nil_of_length_eq_zero (by omega)]
  | succ n ih =>
    obtain ⟨size,rest⟩ := ih (bs.drop 64) (by rw [List.length_drop]; omega)
    have first : (bs.take 64).length = 64 := by rw [List.length_take]; omega
    have bound : decode (bs.take 64) < 2^512 := by
      have := decode_lt (bs.take 64)
      rw [first] at this
      exact this
    rw [readCoins,List.length_cons,size,List.flatMap_cons,rest,Fin.val_ofNat,Nat.mod_eq_of_lt bound]
    have head := little_decode (bs.take 64)
    rw [first] at head
    rw [head,List.take_append_drop]
    exact ⟨rfl,rfl⟩

def compactSize (P : Record.Plan) (c : Profile P) (h : Nat) :=
  (widths P c).sum + (3*h + 2^(depth P h+2))*64

theorem compact_length (w : Witness (.retained P c) h) :
    (compactBody w).length = compactSize P c h := by
  rw [compact_eq,List.length_append,encode_size]
  simp [List.length_flatMap,little_length,List.map_const',coinList_length,compactSize,Rows.retained]

private def readRecord (P : Record.Plan) (c : Profile P) (b : Bytes) :
    Option (Rows.Witness (.retained P c)) :=
  match read : reconstructWith P c b with
  | none => none
  | some (_,_) => some (.ofRead read)

-- Both retained layouts use the same exact-length parser. Only the
-- public number of 64-byte coins and their final scatter differ.
def readBody (P : Record.Plan) (c : Profile P) (m : Nat) (b : Bytes) :
    Option (Rows.Witness (.retained P c) × List Coin) :=
  if b.length = (widths P c).sum + m*64 then
    let n := (widths P c).sum
    (readRecord P c (b.take n)).map fun r => (r,readCoins m (b.drop n))
  else none

def decodeCompact (P : Record.Plan) (c : Profile P) (h : Nat) (header b : Bytes) :
    Option (Witness (.retained P c) h) :=
  (readBody P c (3*h+2^(depth P h+2)) b).map fun (r,cs) => fromCoins header r h cs

variable {header b : Bytes} {y : Witness (.retained P c) h}

private theorem record_read {r : Rows.Witness (.retained P c)} :
    readRecord P c b = some r ↔ Valid P ∧
      encodeFor P c.allow c.bytes (Record.values r.words) = b := by
  unfold readRecord
  split
  · rename_i no
    refine iff_of_false (by simp) ?_
    rintro ⟨ok,rfl⟩
    rw [r.read ok] at no
    contradiction
  · rename_i ins xs read
    obtain ⟨ok,_,eq,_⟩ := priorWith read
    constructor
    · rintro e
      cases Option.some.inj e
      exact ⟨ok,eq⟩
    · rintro ⟨_,rfl⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans (r.read ok)))
      rfl

theorem body_length {m} :
    (readBody P c m b).isSome ↔ Valid P ∧ b.length = (widths P c).sum + m*64 := by
  rw [readBody]
  split
  · rename_i len
    have enough : (widths P c).sum ≤ b.length := by rw [len]; omega
    simp only [Option.isSome_map,len,and_true]
    let payload := b.take (widths P c).sum
    have fit : payload.length = (widths P c).sum := by
      simp only [payload,List.length_take,Nat.min_eq_left enough]
    have accept := exact_sizeWith (p:=P) (c:=c) (b:=payload)
    simp only [fit,and_true] at accept
    change (readRecord P c payload).isSome = true ↔ _
    rw [← accept]
    unfold readRecord
    split <;> rename_i req <;> simp [req]
  · rename_i len
    simp [len]

theorem body_iff {m} {r : Rows.Witness (.retained P c)} {cs : List Coin} :
    readBody P c m b = some (r,cs) ↔
      Valid P ∧ cs.length = m ∧ encodeFor P c.allow c.bytes (Record.values r.words) ++
        cs.flatMap (fun t => little 64 t.val) = b := by
  constructor
  · intro read
    obtain ⟨ok,len⟩ := body_length.mp (Option.isSome_iff_exists.mpr ⟨_,read⟩)
    rw [readBody,if_pos len] at read
    obtain ⟨u,hit,eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨size,rest⟩ := write_coins m (b.drop (widths P c).sum)
      (by rw [List.length_drop,len,Nat.add_sub_cancel_left])
    refine ⟨ok,size,?_⟩
    rw [(record_read.mp hit).2,rest,List.take_append_drop]
  · rintro ⟨ok,rfl,rfl⟩
    have hit : readRecord P c (encodeFor P c.allow c.bytes (Record.values r.words)) =
        some r := record_read.mpr ⟨ok,rfl⟩
    obtain ⟨first,rest⟩ := pieces (encode_size c (Record.values r.words))
      (cs.flatMap fun t => little 64 t.val)
    rw [readBody,if_pos (by
      simp [encode_size,List.length_flatMap,little_length,List.map_const'])]
    simp only [first,rest,hit,Option.map_some,read_coins]

theorem exact_length :
    (decodeCompact P c h header b).isSome ↔ Valid P ∧ b.length = compactSize P c h := by
  rw [decodeCompact,Option.isSome_map]
  exact body_length

theorem compact_iff :
    decodeCompact P c h header b = some y ↔
      Valid P ∧ header = y.header ∧ compactBody y = b := by
  rw [decodeCompact,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨r,cs⟩,read,rfl⟩
    obtain ⟨ok,size,body⟩ := body_iff.mp read
    refine ⟨ok,rfl,?_⟩
    rw [compact_eq,coinList_fromCoins header r h cs size]
    exact body
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨(y.record,coinList y),body_iff.mpr ⟨ok,coinList_length _,(compact_eq y).symm⟩,
      fromCoins_coinList y⟩

-- Both formats determine the complete typed matrix, with the plan,
-- profile and reserve count fixed separately by the public statement.
theorem message_unique {t : Witness p h} (ok : Valid p.plan) (eq : message x = message t) :
    x = t := by
  obtain ⟨P,_|c⟩ := p
  · change x.header ++ List.ofFn (frame x).body = t.header ++ List.ofFn (frame t).body at eq
    have length := congrArg List.length eq
    simp only [List.length_append,List.length_ofFn] at length
    obtain ⟨head,body⟩ := List.append_inj eq (Nat.add_right_cancel length)
    have cells : (frame x).body = (frame t).body := by
      funext i
      have e := congrArg (fun bs => bs[i.val]?) body
      simpa only [List.getElem?_ofFn,dif_pos i.isLt,Option.some.injEq] using e
    apply unique x ok
    have e := congr (congrArg (@Frame.mk (.full P) h) head) cells
    exact e
  · change Witness (.retained P c) h at x t
    change x.header ++ compactBody x = t.header ++ compactBody t at eq
    have length := congrArg List.length eq
    simp only [List.length_append,compact_length] at length
    obtain ⟨head,body⟩ := List.append_inj eq (Nat.add_right_cancel length)
    have left := (compact_iff (y:=x)).mpr ⟨ok,rfl,rfl⟩
    have right := (compact_iff (y:=t)).mpr ⟨ok,head,body.symm⟩
    exact Option.some.inj (left.symm.trans right)

theorem full_unique {r t : Fixed P} {a a' : Column → Fin h → Coin}
    {l l' : Fin (2^(depth P h+2)) → Coin} (ok : Valid P)
    (eq : frame (ofFixed r h a l) = frame (ofFixed t h a' l')) :
    r = t ∧ a = a' ∧ l = l' := by
  have same := unique _ ok eq
  have head := congrArg Witness.header same
  simp only [ofFixed,Encoding.message,Encoding.cells,List.flatMap_nil,List.append_nil] at head
  obtain ⟨digest,nonce⟩ := List.append_inj (List.append_inj_right head rfl)
    (r.hashSize.trans t.hashSize.symm)
  have words : r.words = t.words := congrArg (fun w => w.record.words) same
  have inputs : r.inputs = t.inputs := congrArg (fun w => w.record.inputs) same
  have limbs : r.limbs = t.limbs := by have := r.width; have := t.width; omega
  refine ⟨?_,congrArg Witness.reserve same,congrArg Witness.lane same⟩
  clear same eq
  cases r with
  | mk r _ _ =>
    cases t with
    | mk t _ _ =>
      cases r; cases t; simp_all only

theorem compact_record (read : decodeCompact P c h header b = some y) :
    reconstructWith P c (b.take (widths P c).sum) = some (y.record.inputs,y.record.words) := by
  obtain ⟨ok,_,rfl⟩ := compact_iff.mp read
  rw [compact_eq,(pieces (encode_size c _) _).1]
  exact y.record.read ok

-- The source-aware plan uses the original bounds for comparisons. A
-- successful byte read alone does not certify the residual equations.
theorem compact_compiled {w : Witness (.retained (Compare.compile P) (CompareWidths.profile P)) h}
    (ok : Valid P)
    (read : decodeCompact (Compare.compile P) (CompareWidths.profile P) h header b = some w) :
    let n := P.slots.count none
    let orig := w.record.inputs.take n
    let words := w.record.words.take P.slots.length
    let rows := (Rows.retained (Compare.compile P) (CompareWidths.profile P)).residuals
    Record.prepare P orig = some words ∧
      (∀ g ∈ rows, Air.side (Record.values w.record.words) g) ∧
      (Accept rows (Record.values w.record.words) ↔
        Record.check P orig = true ∧
          w.record.inputs.drop n = Compare.witness (Record.values words) P.gates) :=
  compiledWith ok (compact_record read)

theorem compact_compatibility (read : decodeCompact P c h header b = some y)
    (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))
    (valid : s.Valid) (count : s.reserve.length = h) (zs : List F) :
    scale 6 (e.cast 256) *
      evaluate (matrix e.cast (frame y)) (WireMatrix.point 6 (e.cast 256) ++ zs) =
      evaluate (lanes (InterleavedView.cells (PublicOpening.data s (.retained P c) e.cast (depth P h)
        y.record.block (coins y s e.cast count))) (InterleavedView.cells (lane y e.cast))) zs :=
  compatibility y s (compact_iff.mp read).1 passed e valid count zs

-- A 16-bit square limits the operand to one byte. The retained
-- result still takes two bytes at its original address. The decoder accepts
-- the wrong square as a bounded prior record. Its residual check fails.
#guard Id.run do
  let P : Record.Plan := ⟨16,[none,some 0,none,none],[.mul 0 0 2,.le 3 1]⟩
  let c := Profile.honest P
  let header := [99,1]
  let b : Bytes := [3,1,2] ++ (List.range 22).flatMap (fun i => little 64 (i + 256))
  let read := decodeCompact P c 2 header
  let some w := read b | return false
  return w.record.words == [3,0,513,0] && !Record.check P w.record.inputs &&
    message w == header ++ b && (read b.tail).isNone && (read (b ++ [0])).isNone &&
    slot w 0 == [3] && slot w 6 == [] && slot w 2 == [] && slot w 4 == [1,2] &&
    (w.reserve .x ⟨1,by decide⟩).val == 257 &&
    (w.reserve .y ⟨0,by decide⟩).val == 258 &&
    (w.reserve .z ⟨1,by decide⟩).val == 261 &&
    (w.lane ⟨0,by decide⟩).val == 262 && (w.lane ⟨15,by decide⟩).val == 277

-- Empty reserves still require the odd coins opposite padding.
#guard Id.run do
  let P : Record.Plan := ⟨16,[],[]⟩
  let b := List.replicate 256 (255 : UInt8)
  let some w := decodeCompact P (.full P) 0 [] b | return false
  return message w == b && (coinList w).length == 4 && slot w 7 == List.replicate 64 255

#guard Id.run do
  let P := Lowering.compile (Triangle.program 256)
  let ring := Compare.compile P
  let payload : Bytes := [49,0,64,2,6,17,23,0,17,16]
  let b := payload ++ List.replicate ((3+4*span ring 1)*64) 0
  let some w := decodeCompact ring (CompareWidths.profile P) 1 [] b | return false
  return Record.check ring w.record.inputs && w.record.inputs.take 2 == [7,24] &&
    compactBody w == b && slot w 0 == [] && slot w 12 == [49,0] && slot w 14 == [64,2]

end Compact

-- Two six-byte words and three reserve rows require four cells per
-- block. Odd slots remain populated across all four zero-padded blocks.
private def examplePlan : Record.Plan := ⟨48,[none,none],[.eq 0 1]⟩

set_option exponentiation.threshold 512 in
private def exampleInput : Witness (.full examplePlan) 3 :=
  ofFixed {
    inputs := [513,19]
    words := [513,19]
    limbs := 3
    planHash := List.replicate 32 0
    nonce := List.replicate 32 1
    hashSize := by simp
    nonceSize := by simp
    width := rfl
    ready := by decide
    omitted := by
      change Accept [] _
      simp [Accept]
    comparisons := by simp [examplePlan,Air.side] } 3
  (fun j i => Fin.ofNat _ ((match j with | .x => 10 | .y => 20 | .z => 30) + i.val))
  (fun i => Fin.ofNat _ (100+i.val))

#guard
  let b := (frame exampleInput).read
  depth examplePlan 3 == 2 &&
    b 0 == 1 && b 1 == 2 && b 6 == 0 && b 63 == 0 && b 64 == 100 &&
    b 128 == 19 && b 256 == 0 && b 512 == 10 && b 1024 == 20 &&
    b 1536 == 30 && b 1792 == 32 && b 1920 == 0 && b 1984 == 115 &&
    b 2048 == 0

#print axioms fits
#print axioms size
#print axioms address
#print axioms payload
#print axioms reserve_slot
#print axioms lane_slot
#print axioms payload_padding
#print axioms reserve_padding
#print axioms unique
#print axioms full_block
#print axioms full_unique
#print axioms message_unique
#print axioms exact_length
#print axioms compact_iff
#print axioms compact_record
#print axioms compact_compiled
#print axioms compact_compatibility
#print axioms decoded
#print axioms compatibility
#print axioms complete
#print axioms sound
end No.PublicMatrix
