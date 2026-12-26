import PublicOpening
import WireMatrix

/- A prospective single opening. The plan, reserve count, header and
   indexed byte matrix are fixed before selecting a field. No commitment
   algorithm, hiding property or distribution of the coins is assumed. -/
namespace No.PublicMatrix
open Encoding WireOpening WireSumcheck PaddingMask InterleavedView
variable {p : Record.Plan} {h : Nat}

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
structure Witness (p : Record.Plan) (h : Nat) where
  record : Fixed p
  reserve : Column → Fin h → Coin
  lane : Fin (2^(depth p h+2)) → Coin

-- The plan and h are public indices of the commitment relation. Its
-- input includes the original opening header, outside the MLE domain.
structure Frame (p : Record.Plan) (h : Nat) where
  header : Bytes
  body : Fin (64 * 2^(depth p h+3)) → UInt8

variable (x : Witness p h)

def reserveBlock (j : Column) (i : Nat) : Bytes :=
  if lt : i < h then little 64 (x.reserve j ⟨i,lt⟩).val else []

def even (i : Nat) : Bytes :=
  let k := span p h
  if i < 2*k then
    if i < k then WireMatrix.block p x.record.bytes i else reserveBlock x .x (i-k)
  else
    let j := i-2*k
    if j < k then reserveBlock x .y j else reserveBlock x .z (j-k)

def slot (i : Nat) : Bytes :=
  if lt : i/2 < 2^(depth p h+2) then
    if i%2 = 0 then even x (i/2) else little 64 (x.lane ⟨i/2,lt⟩).val
  else []

def frame : Frame p h where
  header := message x.record.limbs x.record.planHash x.record.nonce []
  body j := (slot x (j.val/64))[j.val%64]?.getD 0

def Frame.read (m : Frame p h) (i : Nat) :=
  if lt : i < 64 * 2^(depth p h+3) then m.body ⟨i,lt⟩ else 0

theorem size : (frame x).header.length + 64 * 2^(depth p h+3) =
    headerSize + 512 * span p h := by
  have header : (frame x).header.length = headerSize := (framed x.record.toBounded).1
  rw [header,Nat.pow_add]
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

theorem even_slot (i : Nat) (lt : i < 2^(depth p h+2)) :
    slot x (2*i) = even x i := by simp [slot,lt]

theorem lane_slot (i : Fin (2^(depth p h+2))) :
    slot x (2*i.val+1) = little 64 (x.lane i).val := by
  rw [slot,Nat.mul_add_div (by decide : 0 < 2),show 1/2=0 from rfl,Nat.add_zero,
    dif_pos i.isLt,Nat.mul_add_mod]
  rfl

theorem payload (i : Nat) (live : i < p.slots.length) :
    slot x (2*i) = little (p.width/8) (Record.values x.record.words i) := by
  have fit : i < span p h := Nat.lt_of_lt_of_le live (fits p h).1
  have lt : i < 2^(depth p h+2) := by rw [Nat.pow_add]; unfold span at fit; omega
  have width : p.width/8 = 2*x.record.limbs := by have := x.record.width; omega
  rw [even_slot x i lt,even,if_pos (by omega),if_pos fit,WireMatrix.block,
    if_pos live,WireStream.displacement x.record.toBounded live,width]

def offset (p : Record.Plan) (h : Nat) : Column → Nat
  | .x => span p h
  | .y => 2*span p h
  | .z => 3*span p h

theorem reserve_slot (j : Column) (i : Nat) (lt : i < span p h) :
    slot x (2*(offset p h j + i)) = reserveBlock x j i := by
  have room : offset p h j + i < 2^(depth p h+2) := by
    rw [Nat.pow_add]
    cases j <;> simp only [offset,span] <;> unfold span at lt <;> omega
  rw [even_slot x _ room,even]
  cases j <;> simp only [offset] <;> split <;> try split
  all_goals first | omega | congr 1; omega

theorem payload_padding {i j : Nat} (slotFit : i < span p h) (byteFit : j < 64)
    (empty : p.slots.length ≤ i ∨ p.width/8 ≤ j) :
    (frame x).read (64*(2*i)+j) = 0 := by
  rw [address x _ _ byteFit]
  by_cases live : i < p.slots.length
  · have off := empty.resolve_left (Nat.not_le_of_gt live)
    rw [payload x _ live,List.getElem?_eq_none (by rw [little_length]; exact off)]
    rfl
  rw [even_slot x _ (by rw [Nat.pow_add]; unfold span at slotFit; omega),
    even,if_pos (by omega),if_pos slotFit,WireMatrix.block,if_neg live]
  simp

theorem reserve_padding (col : Column) {i j : Nat} (slotFit : i < span p h)
    (byteFit : j < 64) (off : h ≤ i) :
    (frame x).read (64*(2*(offset p h col+i))+j) = 0 := by
  rw [address x _ _ byteFit,reserve_slot x _ _ slotFit,reserveBlock,dif_neg (by omega)]
  simp

private theorem slot_length {source} (parsed : TextRecord.decodePlan source = some p)
    (i : Nat) : (slot x i).length ≤ 64 := by
  obtain ⟨fit,_,le,_⟩ := WireMatrix.dimensions parsed
  have width : p.width/8 ≤ 64 := Nat.le_trans fit (Nat.pow_le_pow_right (by decide) le)
  simp only [slot,even]
  split <;> try split
  · split <;> split
    · unfold WireMatrix.block; split <;> simp <;> omega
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

def lane (cast : Nat → F) : Cells F (depth p h+2) := fun i => cast (x.lane i).val

omit [Lean.Grind.Field F] in
private theorem position {xs : List F} {i : Nat} {y : F} (nd : xs.Nodup)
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

private theorem sample (e : Air.Encoding F q) (valid : s.Valid)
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
    (count : s.reserve.length = h) (i : Fin (2^(depth p h+2))) :
    e.cast (decode (even x i.val)) =
      PublicOpening.data s p e.cast (depth p h) x.record.bytes (coins x s e.cast count) i := by
  let k := span p h
  let r := fun j (n : Nat) => (s.reserve[n]?.map (s.noise (coins x s e.cast count) j)).getD 0
  change _ = if i.val < 2*k then
    if i.val < k then words p e.cast x.record.bytes i.val else r .x (i.val-k)
    else if i.val-2*k < k then r .y (i.val-2*k) else r .z (i.val-2*k-k)
  simp only [even]
  split <;> split
  · rw [WireMatrix.block,words]
    split
    · rfl
    · exact zero_cast e
  all_goals exact sample x s e valid count _ _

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
      lanes (InterleavedView.cells (PublicOpening.data s p e.cast (depth p h)
        x.record.bytes (coins x s e.cast count))) (InterleavedView.cells (lane x e.cast)) := by
  funext i
  simp only [slot,lanes,InterleavedView.cells]
  split
  · split
    · exact data_cell x s e valid count ⟨i/2, by assumption⟩
    · exact congrArg e.cast (coin_decode _)
  · split <;> exact zero_cast e

variable {k a w : Nat} {source : String}

-- The six fixed coordinates consume the low byte-address bits. The
-- remaining coordinates are the original interleaved sumcheck path.
theorem compatibility (parsed : TextRecord.decodePlan source = some p)
    (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))
    (valid : s.Valid) (count : s.reserve.length = h) (zs : List F) :
    scale 6 (e.cast 256) *
      evaluate (matrix e.cast (frame x)) (WireMatrix.point 6 (e.cast 256) ++ zs) =
      evaluate (lanes (InterleavedView.cells (PublicOpening.data s p e.cast (depth p h)
        x.record.bytes (coins x s e.cast count))) (InterleavedView.cells (lane x e.cast))) zs := by
  rw [WireMatrix.blocks passed e (Nat.le_refl 6) _ _ (slot_length x parsed) (at_cell x e),
    decoded x s e valid count]

theorem layout {u : F} (valid : s.Valid) (order : s.active.map s.selectors = MaskedWire.selectors p)
    (opening : u ∈ s.points) (count : s.reserve.length = h) :
    PublicOpening.Layout s p (depth p h) u :=
  ⟨valid,order,opening,(fits p h).1,count.symm ▸ (fits p h).2⟩

def opened (cast : Nat → F) (auth : WireSumcheck.Opening F) : WireSumcheck.Opening F :=
  fun zs y => ∃ v, auth (WireMatrix.point 6 (cast 256) ++ zs) v ∧ y = scale 6 (cast 256)*v

theorem complete {u : F} (parsed : TextRecord.decodePlan source = some p)
    (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))
    (layout : PublicOpening.Layout s p (depth p h) u) (count : s.reserve.length = h)
    {auth : WireSumcheck.Opening F}
    (opens : ∀ zs, zs.length = 6+(depth p h+3) →
      auth zs (evaluate (matrix e.cast (frame x)) zs))
    (A B z : F) (nz : z ≠ 0) (xs : List F) (len : xs.length = depth p h+2) :
    let d := depth p h
    let c := coins x s e.cast count
    let reply := MaskedWire.respond s x.record e.cast c u
    let claim := claims e.cast p s.n s.active u reply
    let proof := PublicOpening.transcript (PublicOpening.data s p e.cast d x.record.bytes c)
      (lane x e.cast) (PublicOpening.coefficients s p e.cast d u A B) (z::xs)
    PublicOpening.Accept s p e.cast d u claim reply (opened e.cast auth) proof (A::B::z::xs) := by
  apply PublicOpening.complete s layout x.record e (coins x s e.cast count) (lane x e.cast)
    _ A B z nz xs len
  intro zs length
  exact ⟨_,opens _ (by rw [List.length_append,WireMatrix.length,length]),
    (compatibility x s parsed passed e layout.valid count zs).symm⟩

-- Bind one framed byte matrix before q. The two singleton predicates
-- below serve only to specialize the older two-stage theorem.
theorem sound {u : F} (parsed : TextRecord.decodePlan source = some p)
    (prior : Frame p h → Prop) (fixed : prior (frame x))
    (passed : PrimeCheck.test k a = some w) (e : Air.Encoding F (PrimeCheck.modulus k))
    (layout : PublicOpening.Layout s p (depth p h) u) (count : s.reserve.length = h)
    {auth : WireSumcheck.Opening F}
    (binding : ∀ m, prior m → ∀ zs y, zs.length = 6+(depth p h+3) →
      auth zs y → y = evaluate (matrix e.cast m) zs)
    {reply : Reply F} (wrong : reply ≠ MaskedWire.respond s x.record e.cast
      (coins x s e.cast count) u)
    {claim : Extraction.Slot → F} {tapes : List Ω} {path : Ω → List F}
    {out : Ω → Bool} {prove : Strategy F} {proof : Ω → PublicOpening.Proof F}
    (draws : Draws (PrimeCheck.modulus k) (depth p h+3+2) tapes path)
    (causal : ∀ ω ∈ tapes, PublicOpening.Causal prove (proof ω) (path ω))
    (accept : ∀ ω ∈ tapes, out ω = true →
      PublicOpening.Accept s p e.cast (depth p h) u claim reply (opened e.cast auth)
        (proof ω) (path ω)) :
    PrimeCheck.modulus k * Distance.count tapes (fun ω => out ω = true) ≤
      (1+2*(depth p h+3)) * tapes.length := by
  let c := coins x s e.cast count
  let R := lane x e.cast
  refine PublicOpening.sound s layout (fun m => m = x.record.bytes) x.record rfl e
    (by unfold PrimeCheck.modulus; omega) (fun c' R' => c' = c ∧ R' = R) c R
    ⟨rfl,rfl⟩ ?_ wrong draws causal accept
  rintro _ rfl _ _ ⟨rfl,rfl⟩ zs _ len ⟨v,hit,rfl⟩
  rw [binding _ fixed _ _ (by rw [List.length_append,WireMatrix.length,len]) hit]
  exact compatibility x s parsed passed e layout.valid count zs

private theorem equal_block {y : Witness p h} {source i}
    (parsed : TextRecord.decodePlan source = some p)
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
theorem unique {y : Witness p h} (parsed : TextRecord.decodePlan source = some p)
    (eq : frame x = frame y) : x = y := by
  have head := congrArg Frame.header eq
  simp only [frame,message,Encoding.cells,List.flatMap_nil,List.append_nil] at head
  obtain ⟨digest,nonce⟩ := List.append_inj (List.append_inj_right head rfl)
    (x.record.hashSize.trans y.record.hashSize.symm)
  have rx := (Record.prepare_iff.mp x.record.ready).1
  have ry := (Record.prepare_iff.mp y.record.ready).1
  have values : x.record.words = y.record.words := by
    apply List.ext_getElem (rx.width.trans ry.width.symm)
    intro i hx hy
    have live : i < p.slots.length := by rwa [← rx.width]
    have same := equal_block x (i:=2*i) parsed eq
      (by rw [payload x i live,payload y i live,little_length,little_length])
    rw [payload x i live,payload y i live] at same
    have bound (r : Fixed p) : Record.values r.words i < 256^(p.width/8) := by
      rw [show p.width / 8 = 2*r.limbs by have := r.width; omega]
      exact WireStream.byte_bound r.toBounded live
    have word := congrArg decode same
    rw [roundtrip (bound x.record),roundtrip (bound y.record)] at word
    simpa [Record.values,hx,hy] using word
  have inputs := Encoding.inputs_unique rx (values.symm ▸ ry)
  have limbs : x.record.limbs = y.record.limbs := by
    have := x.record.width
    have := y.record.width
    omega
  have reserve : x.reserve = y.reserve := by
    funext col i
    have live := Nat.lt_of_lt_of_le i.isLt (fits p h).2
    have atPos (r : Witness p h) :
        slot r (2*(offset p h col+i.val)) = little 64 (r.reserve col i).val := by
      rw [reserve_slot r col _ live,reserveBlock,dif_pos i.isLt]
    have same := equal_block x (i:=2*(offset p h col+i.val)) parsed eq
      (by rw [atPos x,atPos y,little_length,little_length])
    rw [atPos x,atPos y] at same
    exact Fin.ext ((coin_decode _).symm.trans ((congrArg decode same).trans (coin_decode _)))
  have masks : x.lane = y.lane := by
    funext i
    have same := equal_block x (i:=2*i.val+1) parsed eq
      (by rw [lane_slot x i,lane_slot y i,little_length,little_length])
    rw [lane_slot x i,lane_slot y i] at same
    exact Fin.ext ((coin_decode _).symm.trans ((congrArg decode same).trans (coin_decode _)))
  have record : x.record = y.record := by
    generalize x.record = a at digest nonce values inputs limbs ⊢
    generalize y.record = b at digest nonce values inputs limbs ⊢
    cases a with
    | mk a _ _ =>
      cases b with
      | mk b _ _ =>
        cases a; cases b; simp_all only
  cases x; cases y; simp_all only

-- Two six-byte words and three reserve rows require four cells per
-- block. Odd slots remain populated across all four zero-padded blocks.
private def examplePlan : Record.Plan := ⟨48,[none,none],[.eq 0 1]⟩

set_option exponentiation.threshold 512 in
private def exampleInput : Witness examplePlan 3 where
  record := {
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
    comparisons := by simp [examplePlan,Air.side] }
  reserve j i := Fin.ofNat _ ((match j with | .x => 10 | .y => 20 | .z => 30) + i.val)
  lane i := Fin.ofNat _ (100+i.val)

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
#print axioms decoded
#print axioms compatibility
#print axioms complete
#print axioms sound
end No.PublicMatrix
