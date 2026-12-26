import PublicMatrix
import LateMask
import JointOpening

/- One fixed honest record and one selection. Sample the reserve and
   lane before the field. Draw the independent polynomial afterwards.
   The observation excludes frame bytes and authentication evidence. -/
namespace No.FrameView
open Classical PrimeField PaddingMask WireOpening InterleavedView
open PublicMatrix (Witness depth span)
open LateMask (Coin Close B ideal)
noncomputable section
set_option exponentiation.threshold 520

variable {p : Rows} {h : Nat}

def count (p : Record.Plan) (h : Nat) := 3*h + 2^(depth p h+2)

theorem count_eq (p : Record.Plan) (h : Nat) : count p h = 3*h + 4*span p h := by
  rw [count,Nat.pow_add,span,Nat.mul_comm 4]

abbrev start := PublicMatrix.start

-- Fix the header and the record before drawing the coins. The same
-- X, Y, Z and lane order is used for either representation.
variable (header : Encoding.Bytes)

abbrev witness (header : Encoding.Bytes) (r : Rows.Witness p) (h : Nat) (bs : List Coin) :=
  PublicMatrix.fromCoins header r h bs

def input (r : Rows.Witness p) (h : Nat) : LateMask.Input := fun bs =>
  PublicMatrix.message (witness header r h bs)

theorem positions (r : Rows.Witness p) (bs : List Coin) (j : Column) (i : Fin h)
    (k : Fin (2^(depth p.plan h+2))) :
    PublicMatrix.slot (witness header r h bs) (2*(PublicMatrix.offset p.plan h j + i.val)) =
      Encoding.little 64 (bs[start h j+i.val]?.getD 0).val ∧
    PublicMatrix.slot (witness header r h bs) (2*k.val+1) =
      Encoding.little 64 (bs[3*h+k.val]?.getD 0).val := by
  rw [PublicMatrix.reserve_slot _ _ _ (Nat.lt_of_lt_of_le i.isLt (PublicMatrix.fits p.plan h).2),
    PublicMatrix.reserveBlock,dif_pos i.isLt,PublicMatrix.lane_slot]
  exact ⟨rfl,rfl⟩

variable {P : Modulus} (s : Schedule (Residue P))

private def index (h : Nat) (x : Column × {z // z ∈ s.reserve}) :=
  start h x.1 + s.reserve.idxOf x.2.val

def reserve (h : Nat) (ys : List (Residue P)) : s.Coins :=
  fun x => ys[index s h x]?.getD 0

def lane (P : Modulus) (p : Record.Plan) (h : Nat) (ys : List (Residue P)) :
    Cells (Residue P) (depth p h+2) := fun i => ys[i.val]?.getD 0

def unpack (p : Record.Plan) (h : Nat) (ys : List (Residue P)) :=
  (reserve s h ys,lane P p h (ys.drop (3*h)))

theorem project (bs : List Coin) (i : Nat) :
    (LateMask.reduce P bs)[i]?.getD 0 = (encoding P).cast (bs[i]?.getD 0).val := by
  rw [LateMask.reduce,List.getElem?_map]
  cases bs[i]? with
  | none => exact (zero_cast (encoding P)).symm
  | some => rfl

theorem reduced (r : Rows.Witness p) (size : s.reserve.length = h) (bs : List Coin) :
    unpack s p.plan h (LateMask.reduce P bs) =
      (PublicMatrix.coins (witness header r h bs) s (encoding P).cast size,
        PublicMatrix.lane (witness header r h bs) (encoding P).cast) := by
  apply Prod.ext
  · funext x
    exact project bs _
  · funext i
    simp only [unpack,lane,List.getElem?_drop,project]
    rfl

-- An exact numbering gives an independent uniform function on the
-- numbered positions. Both directions matter, even for a zero length.
private theorem enumerate {A : Type} (P : Modulus) (n : Nat) (f : A → Nat)
    (inside : ∀ x, f x < n) (onto : ∀ i < n, ∃ x, f x = i)
    (inj : ∀ x y, f x = f y → x = y) :
    let read := fun (ys : List (Residue P)) x => ys[f x]?.getD 0
    let us := (ideal P n).map read
    us.Nodup ∧ ∀ v, v ∈ us := by
  have mem (ys : List (Residue P)) : ys ∈ ideal P n ↔ ys.length = n :=
    MaskSampler.mem_draws P n _
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show (ideal P n).Nodup from MaskSampler.distinct_draws P n)
    intro ys zs hy hz ne eq
    apply ne
    apply List.ext_getElem ((mem _).mp hy |>.trans ((mem _).mp hz).symm)
    intro i hi hj
    obtain ⟨x,hx⟩ := onto i (by rwa [← (mem _).mp hy])
    simpa [hx,hi,hj] using congrFun eq x
  · intro v
    let back (i : Fin n) := (onto i i.isLt).choose
    refine List.mem_map.mpr ⟨List.ofFn (v ∘ back),(mem _).mpr (by simp),?_⟩
    funext x
    have same : back ⟨f x,inside x⟩ = x := inj _ _ (onto _ (inside x)).choose_spec
    simp [inside x,same]

private theorem index_bound (size : s.reserve.length = h)
    (x : Column × {z // z ∈ s.reserve}) : index s h x < 3*h := by
  have bound := List.idxOf_lt_length_of_mem x.2.property
  rw [size] at bound
  unfold index
  cases x.1 <;> simp [start,PublicMatrix.start] <;> omega

private theorem index_exact (valid : s.Valid) (size : s.reserve.length = h) :
    (∀ i < 3*h, ∃ x, index s h x = i) ∧
    (∀ x y, index s h x = index s h y → x = y) := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp valid.domain.distinct).1).2.1
  constructor
  · intro i hi
    have slot (j : Column) (k : Nat) (lt : k < h) (eq : start h j + k = i) :
        ∃ x, index s h x = i := by
      have small : k < s.reserve.length := by omega
      have pos : s.reserve.idxOf s.reserve[k] = k := by
        apply (List.findIdx_eq small).mpr
        refine ⟨by simp,fun l le => beq_eq_false_iff_ne.mpr ?_⟩
        exact List.pairwise_iff_getElem.mp nd l k (by omega) small le
      exact ⟨(j,⟨_,List.getElem_mem small⟩),by simp [index,pos,eq]⟩
    by_cases x : i < h
    · exact slot .x i x (Nat.zero_add _)
    by_cases y : i < 2*h
    · exact slot .y (i-h) (by omega) (by simp [start,PublicMatrix.start]; omega)
    exact slot .z (i-2*h) (by omega) (by simp [start,PublicMatrix.start]; omega)
  · rintro ⟨j,x,hx⟩ ⟨k,y,hy⟩ eq
    have xi := List.idxOf_lt_length_of_mem hx
    have yi := List.idxOf_lt_length_of_mem hy
    have same : j = k ∧ s.reserve.idxOf x = s.reserve.idxOf y := by
      cases j <;> cases k <;> simp [index,start,PublicMatrix.start] at * <;> omega
    obtain ⟨rfl,id⟩ := same
    have atX : s.reserve[s.reserve.idxOf x]? = some x :=
      (List.getElem?_eq_getElem xi).trans
        (congrArg some (eq_of_beq ((List.findIdx_eq (p:=(· == x)) xi).mp rfl).1))
    have atY : s.reserve[s.reserve.idxOf y]? = some y :=
      (List.getElem?_eq_getElem yi).trans
        (congrArg some (eq_of_beq ((List.findIdx_eq (p:=(· == y)) yi).mp rfl).1))
    rw [id,atY] at atX
    obtain rfl := Option.some.inj atX
    rfl

def reserves (h : Nat) := (ideal P (3*h)).map (reserve s h)
def lanes (P : Modulus) (p : Record.Plan) (h : Nat) :=
  (ideal P (2^(depth p h+2))).map (lane P p h)

theorem reserves_uniform (valid : s.Valid) (size : s.reserve.length = h) :
    (reserves s h).Nodup ∧ ∀ c, c ∈ reserves s h :=
  enumerate P _ _ (index_bound s size) (index_exact s valid size).1 (index_exact s valid size).2

theorem cells_uniform (P : Modulus) (n : Nat) :
    let all := (ideal P n).map fun ys (i : Fin n) => ys[i.val]?.getD 0
    all.Nodup ∧ ∀ R, R ∈ all :=
  enumerate P n Fin.val Fin.isLt (fun i hi => ⟨⟨i,hi⟩,rfl⟩) (fun _ _ => Fin.ext)

theorem lanes_uniform (P : Modulus) (p : Record.Plan) (h : Nat) :
    (lanes P p h).Nodup ∧ ∀ R, R ∈ lanes P p h :=
  cells_uniform P _

private theorem split_draws {A : Type} (as : List A) (i j : Nat) :
    Sampling.draws as (i+j) =
      (Sampling.draws as i).flatMap (fun x => (Sampling.draws as j).map (x ++ ·)) := by
  induction i with
  | zero => simp [Sampling.draws]
  | succ i ih =>
    rw [Nat.succ_add,Sampling.draws,Sampling.draws,ih]
    simp only [List.map_flatMap,List.flatMap_assoc,List.flatMap_map,List.map_map,
      Function.comp_def,List.cons_append]

-- The three reserve columns precede the lane. The public shape
-- determines how many independent lane draws are read.
theorem split_order {L : Type} (n : Nat) (read : List (Residue P) → L)
    (size : s.reserve.length = h) :
    (ideal P (3*h+n)).map (fun ys => (reserve s h ys,read (ys.drop (3*h)))) =
      (reserves s h).flatMap (fun c => ((ideal P n).map read).map (c,·)) := by
  unfold reserves ideal
  rw [split_draws,List.map_flatMap,List.flatMap_map]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro xs hx
  have len : xs.length = 3*h := (MaskSampler.mem_draws P _ _).mp hx
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro ys _
  have drop : (xs ++ ys).drop (3*h) = ys := by rw [← len,List.drop_left]
  rw [drop]
  congr 1
  funext x
  unfold reserve
  rw [List.getElem?_append_left (by rw [len]; exact index_bound s size x)]

theorem ideal_order (p : Record.Plan) (size : s.reserve.length = h) :
    (ideal P (count p h)).map (unpack s p h) =
      (reserves s h).flatMap (fun c => (lanes P p h).map (c,·)) :=
  split_order s _ (lane P p h) size

-- Adding an independent draw preserves the same probability error.
-- Use counts on the full product rather than summing the error once
-- for every polynomial mask.
variable {A C D : Type} {k q : Nat} {us vs : List A}

def withMask (ms : List C) (obs : C → A → D) (ys : List A) :=
  ms.flatMap fun m => ys.map (obs m)

theorem product (near : Close k q us vs) (ms : List C) (obs : C → A → D) :
    Close k q (withMask ms obs us) (withMask ms obs vs) := by
  intro event
  have sum :
      B * (vs.length * Distance.count (withMask ms obs us) event) ≤
      B * (us.length * Distance.count (withMask ms obs vs) event) +
      (k*q*us.length)*vs.length*ms.length := by
    induction ms with
    | nil => simp [withMask,Distance.count,Distance.total]
    | cons m ms ih =>
      have one := near.map (obs m) event
      simp only [List.length_map] at one
      unfold withMask at *
      rw [List.flatMap_cons,List.flatMap_cons,Proximity.count_append,Proximity.count_append,
        List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      omega
  have len (ys : List A) : (withMask ms obs ys).length = ms.length * ys.length := by
    simp [withMask,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  have scale := Nat.mul_le_mul_left ms.length sum
  rw [Nat.mul_add ms.length] at scale
  rw [len,len]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using scale

theorem permute {ws : List A} (near : Close k q us vs) (perm : vs.Perm ws) :
    Close k q us ws := by
  intro event
  have eq : Distance.count vs event = Distance.count ws event := by
    rw [← Distance.filter_count,← Distance.filter_count]
    exact (perm.filter _).length_eq
  rw [← perm.length_eq,← eq]
  exact near event

-- The same sumcheck evaluation is obtained from the single byte frame
-- by prefixing its six low coordinates and scaling the result.
theorem terminal (ok : RetainedRecord.Valid p.plan)
    (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field))
    (valid : s.Valid) (size : s.reserve.length = h) (r : Rows.Witness p)
    (bs : List Coin) (u a b x : Residue sel.field) (tail : List (Residue sel.field)) :
    let cast := (encoding sel.field).cast
    let w := witness header r h bs
    let c := PublicMatrix.coins w s cast size
    let R := PublicMatrix.lane w cast
    (PublicOpening.transcript (PublicOpening.data s p cast (depth p.plan h) r.block c) R
      (PublicOpening.coefficients s p cast (depth p.plan h) u a b) (x::tail)).terminal =
      No.scale 6 (cast 256) * WireSumcheck.evaluate
        (PublicMatrix.matrix cast (PublicMatrix.frame w))
        (WireMatrix.point 6 (cast 256) ++ x::tail) :=
  (PublicMatrix.compatibility (witness header r h bs) s ok sel.passed (encoding sel.field)
    valid size (x::tail)).symm

open JointOpening Extraction

-- A single public script for a selected field. The FRI observer may
-- adapt to the mixed vector and earlier rows within the reserve bound.
structure Script (p : Rows) (h : Nat) (s : Schedule (Residue P)) where
  u : Residue P
  weights : List (Residue P)
  ask : MaskedView.Ask (Residue P)
  steps : Nat
  a : Residue P
  b : Residue P
  x : Residue P
  tail : List (Residue P)
  valid : s.Valid
  size : s.reserve.length = h
  order : s.active.map s.selectors = MaskedWire.selectors p
  opening : ∃ ks, s.points = u::ks
  width : weights.length = 16
  nz : x ≠ 0
  len : tail.length = depth p.plan h+2

variable {s} {xs : List (Residue P)}
  (script : Script p h s) (dom : Domain s.n xs) (r : Rows.Witness p)

def actual (script : Script p h s) (r : Rows.Witness p) (m : MaskedView.Space s.n xs)
    (c : s.Coins) (R : Cells (Residue P) (depth p.plan h+2)) :=
  encodedView (real s r (encoding P) xs script.u script.weights script.ask script.steps
    (depth p.plan h) script.a script.b script.x script.tail c m R)

def reference (script : Script p h s) (dom : Domain s.n xs) :=
  (MaskSampler.vectors P dom).flatMap fun v =>
    (reserves s h).flatMap fun c =>
      (lanes P p.plan h).map fun U =>
        encodedView (appendProof s p (encoding P).cast script.u (depth p.plan h)
          script.a script.b script.x script.tail
          (MaskedView.simulate s (encoding P) p xs script.u script.weights
            script.ask script.steps v c) U)

private theorem simulated (honest : Record.check p.plan r.inputs = true)
    (outside : ∀ z ∈ xs, z ≠ script.u) :
    (withMask (MaskSampler.vectors P dom)
      (fun m pair => actual script r m pair.1 pair.2)
      ((ideal P (count p.plan h)).map (unpack s p.plan h))).Perm (reference script dom) := by
  obtain ⟨ks,start⟩ := script.opening
  have layout := PublicMatrix.layout s script.valid script.order
    (u:=script.u) (by rw [start]; simp) script.size
  obtain ⟨sep,all⟩ := reserves_uniform s script.valid script.size
  obtain ⟨_,uniq,cover⟩ := MaskSampler.exact_space P dom
  obtain ⟨nd,full⟩ := lanes_uniform P p.plan h
  have perm := JointOpening.encoded s r (encoding P) layout start honest dom outside script.width
    script.ask script.steps script.a script.b script.x script.nz script.tail script.len
    _ sep all _ uniq cover _ nd full (fun _ _ => lanes P p.plan h) (fun _ _ => .refl _)
  simp only [List.map_flatMap,List.map_map,Function.comp_def] at perm
  apply List.Perm.trans _ perm
  rw [ideal_order s p.plan script.size]
  have swap := (MaskedView.swap (MaskSampler.vectors P dom) (reserves s h)
    (fun m c => (lanes P p.plan h).map (actual script r m c))).flatMap_right id
  simp only [List.flatMap_assoc,List.flatMap_map,id_eq] at swap
  simpa only [withMask,List.map_flatMap,List.map_map,Function.comp_def] using swap

-- Use the scaled evaluation of the actual preselection matrix for the
-- terminal scalar. No byte of the frame or opening evidence is released.
def transmitted (sel : NativeProjection.Selection) {s : Schedule (Residue sel.field)}
    {xs : List (Residue sel.field)} (script : Script p h s)
    (r : Rows.Witness p) (m : MaskedView.Space s.n xs) (bs : List Coin) :=
  let w := witness header r h bs
  let cast := (encoding sel.field).cast
  let (v,reply,claims,pairs,_) :=
    actual script r m (PublicMatrix.coins w s cast script.size) (PublicMatrix.lane w cast)
  let point := WireMatrix.point 6 (cast 256) ++ script.x::script.tail
  let y := No.scale 6 (cast 256) * WireSumcheck.evaluate
    (PublicMatrix.matrix cast (PublicMatrix.frame w)) point
  (v,reply,claims,pairs,y)

theorem transmitted_eq (ok : RetainedRecord.Valid p.plan)
    (sel : NativeProjection.Selection) {s : Schedule (Residue sel.field)}
    {xs : List (Residue sel.field)} (script : Script p h s)
    (r : Rows.Witness p) (m : MaskedView.Space s.n xs) (bs : List Coin) :
    transmitted header sel script r m bs =
      actual script r m (PublicMatrix.coins (witness header r h bs) s (encoding sel.field).cast script.size)
        (PublicMatrix.lane (witness header r h bs) (encoding sel.field).cast) := by
  have eq := terminal header ok sel s script.valid script.size r bs
    script.u script.a script.b script.x script.tail
  dsimp only [transmitted] at *
  rw [← eq]
  rfl

-- Form the selector branch first. The independent polynomial is
-- sampled in its certified field. The observation uses precisely
-- PublicMatrix's reduction of the original preselection witness.
def population (sel : NativeProjection.Selection) {s : Schedule (Residue sel.field)}
    {xs : List (Residue sel.field)} (script : Script p h s) (dom : Domain s.n xs)
    (r : Rows.Witness p) (worlds : LateMask.Worlds) :=
  let prior := LateMask.branch (count p.plan h) (input header r h) worlds (some sel)
  (MaskSampler.vectors sel.field dom).flatMap fun m =>
    prior.map (transmitted header sel script r m)

/-- Conditional on one complete honest selector outcome, including
    counter and witness, every event in the encoded joint view has
    probability error at most (3h + 4·span)·q / 2^512 on a nonempty
    branch. The count inequalities also hold on empty branches. This
    does not cover searches or reusing coins across characteristics. -/
theorem selected (ok : RetainedRecord.Valid p.plan)
    (sel : NativeProjection.Selection) {s : Schedule (Residue sel.field)}
    {xs : List (Residue sel.field)} (script : Script p h s) (dom : Domain s.n xs)
    (r : Rows.Witness p) (honest : Record.check p.plan r.inputs = true)
    (outside : ∀ z ∈ xs, z ≠ script.u)
    {copies : Nat} {worlds : LateMask.Worlds}
    (selector : LateMask.Joint (count p.plan h) copies (input header r h) worlds) :
    let real := population header sel script dom r worlds
    let sim := reference script dom
    sel.field.q < 2^254 ∧ Close (count p.plan h) sel.field.q real sim ∧
      Close (count p.plan h) sel.field.q sim real := by
  obtain ⟨short,forward,_⟩ := LateMask.selected selector sel (unpack s p.plan h)
  have near := product forward (MaskSampler.vectors sel.field dom)
    (fun m pair => actual script r m pair.1 pair.2)
  have close := permute near (simulated script dom r honest outside)
  simp only [population,show transmitted header sel script r = _ from
    funext (fun m => funext (transmitted_eq header ok sel script r m))]
  simp only [withMask,List.map_map,Function.comp_def,reduced header s r script.size] at close
  exact ⟨short,close,close.symm⟩

variable {plan : Record.Plan} {c : RetainedRecord.Profile plan}
  {payload : Encoding.Bytes} {ins words : List Nat}

/-- The full-record specialization still sends the original integer
    header and all indexed matrix cells to the selector. -/
theorem input_full (r : Fixed plan) (h : Nat) (bs : List Coin) :
    let w := PublicMatrix.ofFixed r h
      (fun j i => bs[start h j+i.val]?.getD 0) (fun i => bs[3*h+i.val]?.getD 0)
    let f := PublicMatrix.frame w
    input (Encoding.message r.limbs r.planHash r.nonce []) (.ofFixed r) h bs =
      f.header ++ List.ofFn f.body := rfl

/-- For a retained record the selector sees the very bytes decoded by
    the verifier, then X, Y, Z and the odd lane. The virtual matrix's
    zero padding and omitted slots contribute no bytes to this input. -/
theorem input_retained
    (read : RetainedRecord.reconstructWith plan c payload = some (ins,words))
    {bs : List Coin} (len : bs.length = count plan h) :
    input header (.ofRead read) h bs =
      header ++ payload ++ bs.flatMap (fun r => Encoding.little 64 r.val) := by
  let w := witness header (.ofRead read) h bs
  change header ++ PublicMatrix.compactBody w = _
  have order : PublicMatrix.coinList w = bs :=
    PublicMatrix.coinList_fromCoins header (.ofRead read) h bs len
  rw [PublicMatrix.compact_eq,order,show w.record.words = words from rfl,
    (RetainedRecord.priorWith read).2.2.1,List.append_assoc]

/-- Original full-record experiment with its parsed plan and fixed header. -/
theorem selected_full {source : String} (parsed : TextRecord.decodePlan source = some plan)
    (sel : NativeProjection.Selection) {s : Schedule (Residue sel.field)}
    {xs : List (Residue sel.field)} (script : Script (.full plan) h s) (dom : Domain s.n xs)
    (r : Fixed plan) (honest : Record.check plan r.inputs = true)
    (outside : ∀ z ∈ xs, z ≠ script.u)
    {copies : Nat} {worlds : LateMask.Worlds}
    (selector : LateMask.Joint (count plan h) copies
      (input (Encoding.message r.limbs r.planHash r.nonce []) (.ofFixed r) h) worlds) :
    let real := population (Encoding.message r.limbs r.planHash r.nonce []) sel script dom
      (.ofFixed r) worlds
    let sim := reference script dom
    sel.field.q < 2^254 ∧ Close (count plan h) sel.field.q real sim ∧
      Close (count plan h) sel.field.q sim real :=
  selected _ (RetainedRecord.valid parsed) sel script dom (.ofFixed r) honest outside selector

/-- Fix the public header, plan and profile independently. Condition on
    the selector for exactly this retained encoding and these coin draws.
    The visible observations exclude the frame and authentication evidence. -/
theorem selected_retained
    (read : RetainedRecord.reconstructWith plan c payload = some (ins,words))
    (sel : NativeProjection.Selection) {s : Schedule (Residue sel.field)}
    {xs : List (Residue sel.field)} (script : Script (.retained plan c) h s)
    (dom : Domain s.n xs) (honest : Record.check plan ins = true)
    (outside : ∀ z ∈ xs, z ≠ script.u)
    {copies : Nat} {worlds : LateMask.Worlds}
    (selector : LateMask.Joint (count plan h) copies
      (fun bs => header ++ payload ++ bs.flatMap (fun r => Encoding.little 64 r.val)) worlds) :
    let real := population header sel script dom (.ofRead read) worlds
    let sim := reference script dom
    sel.field.q < 2^254 ∧ Close (count plan h) sel.field.q real sim ∧
      Close (count plan h) sel.field.q sim real := by
  apply selected header (RetainedRecord.priorWith read).1 sel script dom (.ofRead read)
    honest outside (copies := copies)
  refine ⟨selector.positive,?_⟩
  intro bs hit
  rw [input_retained header read (LateMask.draw_length hit)]
  exact selector.fresh bs hit

#print axioms input_full
#print axioms input_retained
#print axioms selected_full
#print axioms selected_retained
#print axioms positions
#print axioms reduced
#print axioms reserves_uniform
#print axioms lanes_uniform
#print axioms ideal_order
#print axioms terminal
#print axioms transmitted_eq
#print axioms selected
end
end No.FrameView
