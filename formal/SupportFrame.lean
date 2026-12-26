import FrameView
import SupportOpening

/- One fixed compact opening and one selector outcome. The input
   contains the retained bytes, three complete reserve columns and an
   independent coin for each public lane address. Zero extension only
   occurs when evaluating the existing matrix. -/
namespace No.SupportFrame
open Classical PrimeField PaddingMask LaneSupport
open PublicMatrix (depth span)
open LateMask (Coin Close ideal)
noncomputable section
set_option exponentiation.threshold 520

variable {p : Rows} {h : Nat}

def shape (p : Rows) (h : Nat) :=
  SupportOpening.shape p (depth p.plan h) h (PublicMatrix.fits p.plan h).1
    (PublicMatrix.fits p.plan h).2

def lane {A : Type} [OfNat A 0] (p : Rows) (h : Nat) (ys : List A) :
    Coins A (shape p h) := fun i => ys[i.val]?.getD 0

def expand (p : Rows) (h : Nat) (bs : List Coin) :=
  List.ofFn (fun i : Fin (3*h) => bs[i.val]?.getD 0) ++
    List.ofFn (extend (shape p h) (lane p h (bs.drop (3*h))))

variable (header : Encoding.Bytes) (r : Rows.Witness p)

def witness (h : Nat) (bs : List Coin) :=
  FrameView.witness header r h (expand p h bs)

theorem reserve (bs : List Coin) : (witness header r h bs).reserve =
    (FrameView.witness header r h bs).reserve := by
  funext col i
  have lt : PublicMatrix.start h col + i.val < 3*h := by
    cases col <;> simp only [PublicMatrix.start] <;> omega
  simp only [witness,FrameView.witness,PublicMatrix.fromCoins,expand]
  rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact lt),
    List.getElem?_ofFn,dif_pos lt,Option.getD_some]

theorem extended (h : Nat) (bs : List Coin) : (witness header r h bs).lane =
    extend (shape p h) (lane p h (bs.drop (3*h))) := by
  funext i
  simp only [witness,FrameView.witness,PublicMatrix.fromCoins,expand]
  rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,
    Nat.add_sub_cancel_left,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

theorem positions (bs : List Coin) (j : Column) (i : Fin h)
    (k : Fin (shape p h).positions.length) :
    PublicMatrix.slot (witness header r h bs) (2*(PublicMatrix.offset p.plan h j+i.val)) =
      Encoding.little 64 (bs[PublicMatrix.start h j+i.val]?.getD 0).val ∧
    PublicMatrix.slot (witness header r h bs) (2*(slot (shape p h) k).val+1) =
      Encoding.little 64 (bs[3*h+k.val]?.getD 0).val := by
  constructor
  · rw [PublicMatrix.reserve_slot _ _ _ (Nat.lt_of_lt_of_le i.isLt (PublicMatrix.fits p.plan h).2),
      PublicMatrix.reserveBlock,dif_pos i.isLt,reserve]
    rfl
  · rw [PublicMatrix.lane_slot,extended,at_slot,lane,List.getElem?_drop]

theorem padding (bs : List Coin) (i : Fin (2^(depth p.plan h+2)))
    (off : i.val ∉ (shape p h).positions) :
    PublicMatrix.slot (witness header r h bs) (2*i.val+1) = Encoding.little 64 0 := by
  rw [PublicMatrix.lane_slot,extended,supported (shape p h) _ i off]
  rfl

-- Read the physical X/Y/Z prefix back from the original matrix
-- witness, followed by exactly the supported odd addresses.
def packed (x : PublicMatrix.Witness p h) :=
  (PublicMatrix.coinList x).take (3*h) ++
    List.ofFn (fun k => x.lane (slot (shape p h) k))

private theorem dense {bs : List Coin} {n : Nat} (len : bs.length = n) :
    List.ofFn (fun i : Fin n => bs[i.val]?.getD 0) = bs := by
  apply List.ext_getElem (by rw [List.length_ofFn,len])
  intro i hi hj
  simp only [List.getElem_ofFn,List.getElem?_eq_getElem hj,Option.getD_some]

theorem packed_eq {bs : List Coin} (len : bs.length = SupportOpening.draws p h) :
    packed (witness header r h bs) = bs := by
  have wide : (expand p h bs).length = 3*h + 2^(depth p.plan h+2) := by
    simp only [expand,List.length_append,List.length_ofFn]
  have fit : bs.length = 3*h + (shape p h).positions.length :=
    len.trans (SupportOpening.draws_eq p (depth p.plan h) h).symm
  have pre : (PublicMatrix.coinList (witness header r h bs)).take (3*h) = bs.take (3*h) := by
    rw [witness,FrameView.witness,PublicMatrix.coinList_fromCoins _ _ _ _ wide]
    let xs := List.ofFn (fun i : Fin (3*h) => bs[i.val]?.getD 0)
    have prefix_length : xs.length = 3*h := List.length_ofFn
    have eq : xs = bs.take (3*h) := by
      rw [← dense (bs:=bs.take (3*h)) (n:=3*h) (by rw [List.length_take]; omega)]
      apply congrArg List.ofFn
      funext i
      simp [i.isLt]
    exact (show (expand p h bs).take (3*h) = xs from
      by rw [← prefix_length]; exact List.take_left).trans eq
  rw [packed,pre,extended]
  simp only [at_slot,lane]
  rw [dense (by rw [List.length_drop]; omega),List.take_append_drop]

def Padded (x : PublicMatrix.Witness p h) := Supported (shape p h) x.lane

theorem zero_padding (h : Nat) (bs : List Coin) : Padded (witness header r h bs) := by
  rw [Padded,extended]
  exact supported _ _

private theorem prefix_size (x : PublicMatrix.Witness p h) :
    ((PublicMatrix.coinList x).take (3*h)).length = 3*h := by
  rw [List.length_take,PublicMatrix.coinList_length]
  exact Nat.min_eq_left (Nat.le_add_right ..)

theorem packed_length (x : PublicMatrix.Witness p h) :
    (packed x).length = SupportOpening.draws p h := by
  rw [packed,List.length_append,prefix_size,List.length_ofFn]
  exact SupportOpening.draws_eq p (depth p.plan h) h

theorem witness_packed {x : PublicMatrix.Witness p h} (ok : Padded x) :
    witness x.header x.record h (packed x) = x := by
  have left : (witness x.header x.record h (packed x)).reserve = x.reserve := by
    rw [reserve]
    have undo := congrArg PublicMatrix.Witness.reserve (PublicMatrix.fromCoins_coinList x)
    refine Eq.trans ?_ undo
    funext j i
    have lt : PublicMatrix.start h j + i.val < 3*h := by
      cases j <;> simp only [PublicMatrix.start] <;> omega
    simp only [FrameView.witness,PublicMatrix.fromCoins,packed]
    rw [List.getElem?_append_left (by rw [prefix_size]; exact lt)]
    simp [lt]
  have right : (witness x.header x.record h (packed x)).lane = x.lane := by
    rw [extended]
    have trim : (packed x).drop (3*h) =
        List.ofFn (fun k => x.lane (slot (shape p h) k)) := by
      have trim := List.drop_left (l₁:=(PublicMatrix.coinList x).take (3*h))
        (l₂:=List.ofFn (fun k => x.lane (slot (shape p h) k)))
      rw [prefix_size] at trim
      exact trim
    rw [trim]
    funext i
    by_cases hit : i.val ∈ (shape p h).positions
    · obtain ⟨j,rfl⟩ := (slot_iff _).mp hit
      rw [at_slot]
      simp [lane,j.isLt]
    · exact (supported _ _ _ hit).trans (ok _ hit).symm
  cases x
  simp only [witness,FrameView.witness,PublicMatrix.fromCoins] at left right ⊢
  rw [left,right]

variable {P : Modulus} (s : Schedule (Residue P))

def unpack (p : Rows) (h : Nat) (ys : List (Residue P)) :=
  (FrameView.reserve s h ys,lane p h (ys.drop (3*h)))

theorem reduced (size : s.reserve.length = h) (bs : List Coin) :
    let pair := unpack s p h (LateMask.reduce P bs)
    let w := witness header r h bs
    (pair.1,extend (shape p h) pair.2) =
      (PublicMatrix.coins w s (encoding P).cast size,PublicMatrix.lane w (encoding P).cast) := by
  apply Prod.ext
  · have original := congrArg Prod.fst (FrameView.reduced header s r size bs)
    apply Eq.trans original
    change PublicMatrix.coins (FrameView.witness header r h bs) s (encoding P).cast size =
      PublicMatrix.coins (witness header r h bs) s (encoding P).cast size
    unfold PublicMatrix.coins
    rw [reserve]
  · funext i
    change extend _ (lane p h ((LateMask.reduce P bs).drop (3*h))) i =
      (encoding P).cast ((witness header r h bs).lane i).val
    rw [extended,extend,extend]
    split
    · simp only [lane,List.getElem?_drop,FrameView.project]
    · exact (WireOpening.zero_cast _).symm

def lanes (P : Modulus) (p : Rows) (h : Nat) :=
  (ideal P (shape p h).positions.length).map (lane p h)

theorem lanes_uniform (P : Modulus) (p : Rows) (h : Nat) :
    (lanes P p h).Nodup ∧ ∀ R, R ∈ lanes P p h :=
  FrameView.cells_uniform P _

theorem ideal_order (p : Rows) (size : s.reserve.length = h) :
    (ideal P (SupportOpening.draws p h)).map (unpack s p h) =
      (FrameView.reserves s h).flatMap (fun c => (lanes P p h).map (c,·)) := by
  rw [← SupportOpening.draws_eq p (depth p.plan h)]
  exact FrameView.split_order s (shape p h).positions.length (lane p h) size

open FrameView (Script actual reserves withMask)
open JointOpening (encodedView appendProof)

variable {s} {xs : List (Residue P)} (script : Script p h s) (dom : Extraction.Domain s.n xs)

def observe (script : Script p h s) (r : Rows.Witness p) (m : MaskedView.Space s.n xs)
    (pair : s.Coins × Coins (Residue P) (shape p h)) :=
  actual script r m pair.1 (extend (shape p h) pair.2)

def reference (script : Script p h s) (dom : Extraction.Domain s.n xs) :=
  (MaskSampler.vectors P dom).flatMap fun v =>
    (reserves s h).flatMap fun c =>
      (lanes P p h).map fun U =>
        encodedView (appendProof s p (encoding P).cast script.u (depth p.plan h)
          script.a script.b script.x script.tail
          (MaskedView.simulate s (encoding P) p xs script.u script.weights
            script.ask script.steps v c) (extend (shape p h) U))

theorem simulated (honest : Record.check p.plan r.inputs = true)
    (outside : ∀ z ∈ xs, z ≠ script.u) :
    (withMask (MaskSampler.vectors P dom) (observe script r)
      ((ideal P (SupportOpening.draws p h)).map (unpack s p h))).Perm
        (reference script dom) := by
  obtain ⟨ks,start⟩ := script.opening
  have size := script.size
  subst h
  have layout := PublicMatrix.layout s script.valid script.order
    (u:=script.u) (by rw [start]; simp) script.size
  obtain ⟨sep,all⟩ := FrameView.reserves_uniform s script.valid script.size
  obtain ⟨_,uniq,cover⟩ := MaskSampler.exact_space P dom
  obtain ⟨nd,full⟩ := lanes_uniform P p s.reserve.length
  have perm := (SupportOpening.joint s layout r (encoding P) start honest dom outside script.width
    script.ask script.steps script.a script.b script.x script.nz script.tail script.len
    _ sep all _ uniq cover _ nd full (fun _ _ => lanes P p s.reserve.length)
    (fun _ _ => .refl _)).map encodedView
  simp only [List.map_flatMap,List.map_map,Function.comp_def] at perm
  apply List.Perm.trans _ perm
  rw [ideal_order s p script.size]
  have swap := (MaskedView.swap (MaskSampler.vectors P dom) (reserves s s.reserve.length)
    (fun m c => (lanes P p s.reserve.length).map (fun R => observe script r m (c,R)))).flatMap_right id
  simp only [List.flatMap_assoc,List.flatMap_map,id_eq] at swap
  simpa only [withMask,List.map_flatMap,List.map_map,Function.comp_def,observe,actual,shape,
    SupportOpening.support] using swap

-- The same scaled evaluation of the expanded preselection matrix
-- supplies the terminal. Only the compact stream enters the selector.
theorem transmitted_eq (ok : RetainedRecord.Valid p.plan)
    (sel : NativeProjection.Selection) {s : Schedule (Residue sel.field)}
    {xs : List (Residue sel.field)} (script : Script p h s)
    (m : MaskedView.Space s.n xs) (bs : List Coin) :
    FrameView.transmitted header sel script r m (expand p h bs) =
      observe script r m (unpack s p h (LateMask.reduce sel.field bs)) := by
  rw [FrameView.transmitted_eq header ok sel script r]
  obtain ⟨cols,lanes⟩ := Prod.mk.inj (reduced header r s script.size bs)
  unfold observe
  rw [cols,lanes]
  rfl

def input (payload : Encoding.Bytes) : LateMask.Input :=
  fun bs => header ++ payload ++ bs.flatMap (fun c => Encoding.little 64 c.val)

def population (payload : Encoding.Bytes) (sel : NativeProjection.Selection)
    {s : Schedule (Residue sel.field)} {xs : List (Residue sel.field)}
    (script : Script p h s) (dom : Extraction.Domain s.n xs)
    (r : Rows.Witness p) (worlds : LateMask.Worlds) :=
  let prior := LateMask.branch (SupportOpening.draws p h) (input header payload) worlds (some sel)
  (MaskSampler.vectors sel.field dom).flatMap fun m =>
    prior.map fun bs => FrameView.transmitted header sel script r m (expand p h bs)

variable {plan : Record.Plan} {c : RetainedRecord.Profile plan}
  {payload : Encoding.Bytes} {ins words : List Nat}

/-- For one fixed public header, profile and accepted retained record,
    condition on one selector result, including its counter and witness.
    Under Joint, each event on a nonempty branch differs by at most
    (m + 6h)·q / 2^512 for m positive-width retained words. This covers
    neither adaptive record choice nor coin reuse across primes. -/
theorem selected_retained
    (read : RetainedRecord.reconstructWith plan c payload = some (ins,words))
    (sel : NativeProjection.Selection) {s : Schedule (Residue sel.field)}
    {xs : List (Residue sel.field)} (script : Script (.retained plan c) h s)
    (dom : Extraction.Domain s.n xs) (honest : Record.check plan ins = true)
    (outside : ∀ z ∈ xs, z ≠ script.u)
    {copies : Nat} {worlds : LateMask.Worlds}
    (selector : LateMask.Joint (SupportOpening.draws (.retained plan c) h) copies
      (input header payload) worlds) :
    let k := SupportOpening.draws (.retained plan c) h
    let real := population header payload sel script dom (.ofRead read) worlds
    let sim := reference script dom
    sel.field.q < 2^254 ∧ Close k sel.field.q real sim ∧ Close k sel.field.q sim real := by
  let r := Rows.Witness.ofRead read
  obtain ⟨short,forward,_⟩ := LateMask.selected selector sel (unpack s (.retained plan c) h)
  have near := FrameView.product forward (MaskSampler.vectors sel.field dom) (observe script r)
  have close := FrameView.permute near (simulated r script dom honest outside)
  simp only [population,transmitted_eq header (.ofRead read) (RetainedRecord.priorWith read).1 sel script]
  simp only [withMask,List.map_map,Function.comp_def] at close
  exact ⟨short,close,close.symm⟩

#print axioms positions
#print axioms packed_eq
#print axioms zero_padding
#print axioms packed_length
#print axioms witness_packed
#print axioms padding
#print axioms reduced
#print axioms ideal_order
#print axioms simulated
#print axioms transmitted_eq
#print axioms selected_retained
end
end No.SupportFrame
