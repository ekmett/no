import ProjectionMeet
import ProjectionUnion
import MaskFold

/- Rust sends each operand's runs through the other operand's hull.
   Translation by a whole number of periods embeds signed intermediate
   subtraction in the natural interval sweep. It preserves overlap,
   order and residues. Clip to the target before removing this offset. -/
namespace No.Separator
namespace ProjectionImage
open ProjectionMeet ProjectionUnion

structure Ready (m : Nat) (a : Summary) : Prop where
  order : Ordered a.spans
  bounds : ∀ i ∈ a.spans, i.lo ≤ i.hi ∧ i.hi ≤ a.hull.hi
  bits : ∀ r, a.residues r → r < m
  floor : ∀ i ∈ a.spans, a.hull.lo ≤ i.lo

variable {m : Nat} {a b target : Summary}

theorem Ready.reduced [DecidablePred a.residues] (pos : 0 < m) (order : Ordered a.spans) :
    Ready m (a.reduce m) := by
  refine ⟨(a.ordered m order).1,fun i h => ?_,fun r bit => ?_,?_⟩
  · obtain ⟨valid,_,hi⟩ := a.run_endpoints m h
    exact ⟨valid,((Summary.reduce_iff pos _).mpr hi).1.2⟩
  · obtain ⟨x,_,rfl⟩ := (Summary.residue_iff pos r).mp bit
    exact Nat.mod_lt _ pos
  · exact fun i h => ((Summary.reduce_iff pos _).mpr (a.run_endpoints m h).2.1).1.1

def offset (op : Op) (m : Nat) (b : Summary) : Nat :=
  match op with
  | .sub => max b.hull.lo b.hull.hi * m
  | _ => 0

private theorem aligned (op : Op) (m : Nat) (b : Summary) (z : Nat) :
    (z + offset op m b) % m = z % m := by
  cases op <;> simp [offset,Nat.add_mul_mod_self_right]

private def shift (d : Nat) (i : Interval) : Interval := ⟨i.lo+d,i.hi+d⟩

private def unshift (d : Nat) (i : Interval) : Interval :=
  if i.hi < d then ⟨1,0⟩ else ⟨i.lo-d,i.hi-d⟩

private def raise (d : Nat) (s : Summary) : Summary :=
  ⟨shift d s.hull,s.spans.map (shift d),s.residues⟩

private def lower (d : Nat) (s : Summary) : Summary :=
  ⟨unshift d s.hull,s.spans.map (unshift d),s.residues⟩

private instance (d : Nat) (s : Summary) [DecidablePred s.residues] :
    DecidablePred (raise d s).residues := inferInstanceAs (DecidablePred s.residues)

private theorem mapped (f : Interval → Interval) (xs : List Interval) (z : Nat) :
    covered (xs.map f) z ↔ ∃ i ∈ xs, (f i).has z := by
  constructor
  · rintro ⟨_,h,hit⟩
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨i,mem,hit⟩
  · rintro ⟨i,mem,hit⟩
    exact ⟨_,List.mem_map.mpr ⟨i,mem,rfl⟩,hit⟩

private theorem raised (op : Op) (b s : Summary) (z m : Nat) :
    (raise (offset op m b) s).has m (z + offset op m b) ↔ s.has m z := by
  simp only [Summary.has,raise,mapped,aligned]
  simp [shift,Interval.has,covered]

private theorem lowered (op : Op) (b s : Summary) (z m : Nat) :
    (lower (offset op m b) s).has m z ↔ s.has m (z + offset op m b) := by
  have eq (i : Interval) : (unshift (offset op m b) i).has z ↔ i.has (z + offset op m b) := by
    unfold unshift
    split <;> simp only [Interval.has] <;> omega
  simp only [Summary.has,lower,aligned,mapped,eq]
  rfl

-- The shift in the subtraction case is at least every right endpoint.
-- This includes the temporarily negative upper end of an impossible image.
def span (op : Op) (d : Nat) (i j : Interval) : Interval :=
  match op with
  | .add => ⟨i.lo+j.lo,i.hi+j.hi⟩
  | .sub => ⟨i.lo+d-j.hi,i.hi+d-j.lo⟩
  | .mul => ⟨i.lo*j.lo,i.hi*j.hi⟩

theorem sub_signed {d : Nat} (i j : Interval) (lo : j.lo ≤ d) (hi : j.hi ≤ d) :
    ((span .sub d i j).lo : Int) = (i.lo : Int) - j.hi + d ∧
    ((span .sub d i j).hi : Int) = (i.hi : Int) - j.lo + d := by
  simp only [span]
  omega

private theorem span_iff (op : Op) (pos : 0 < m) {i j : Interval}
    (lo : j.lo ≤ max b.hull.lo b.hull.hi) (hi : j.hi ≤ max b.hull.lo b.hull.hi)
    (z : Nat) :
    (span op (offset op m b) i j).has (z + offset op m b) ↔ op.image i j z := by
  cases op with
  | sub =>
    have tall : max b.hull.lo b.hull.hi ≤ offset .sub m b :=
      Nat.le_mul_of_pos_right _ pos
    obtain ⟨low,high⟩ := sub_signed i j (Nat.le_trans lo tall) (Nat.le_trans hi tall)
    simp only [Interval.has,Op.image]
    omega
  | add | mul => simp [span,offset,Op.image]

private def left (m : Nat) (op : Op) (a b : Summary) :=
  a.spans.map fun i => span op (offset op m b) i b.hull

private def right (m : Nat) (op : Op) (a b : Summary) :=
  let rs := b.spans.map fun j => span op (offset op m b) a.hull j
  match op with
  | .sub => rs.reverse
  | _ => rs

private theorem left_order (op : Op) (ha : Ready m a) (b : Summary) :
    (left m op a b).Pairwise (fun i j => i.lo ≤ j.lo) := by
  apply List.pairwise_map.mpr
  apply ha.order.imp_of_mem
  intro i j hi _ gap
  have h := (ha.bounds i hi).1
  cases op <;> simp only [span]
  · omega
  · omega
  · exact Nat.mul_le_mul_right _ (by omega)

private theorem right_order (op : Op) (a : Summary) (hb : Ready m b) :
    (right m op a b).Pairwise (fun i j => i.lo ≤ j.lo) := by
  cases op <;> simp only [right,List.pairwise_reverse,List.pairwise_map]
  · apply hb.order.imp_of_mem
    intro i j hi _ gap
    have h := (hb.bounds i hi).1
    simp only [span]
    omega
  · apply hb.order.imp_of_mem
    intro i j _ hj gap
    have h := (hb.bounds j hj).1
    simp only [span]
    omega
  · apply hb.order.imp_of_mem
    intro i j hi _ gap
    have h := (hb.bounds i hi).1
    exact Nat.mul_le_mul_left _ (by omega)

def sweep (op : Op) (m : Nat) (a b : Summary) :=
  intersect (runs (left m op a b)) (runs (right m op a b))

theorem sweep_cost (op : Op) (m : Nat) (a b : Summary) :
    (sweep op m a b).visits ≤ a.spans.length + b.spans.length - 1 := by
  apply Nat.le_trans (cost _ _).2
  have l := runs_length (left m op a b)
  have r := runs_length (right m op a b)
  have n : (left m op a b).length = a.spans.length := by simp [left]
  have k : (right m op a b).length = b.spans.length := by cases op <;> simp [right]
  omega

private theorem sweep_iff (op : Op) (pos : 0 < m) (ha : Ready m a) (hb : Ready m b) (z : Nat) :
    covered (sweep op m a b).spans (z + offset op m b) ↔
      (∃ i ∈ a.spans, op.image i b.hull z) ∧ (∃ j ∈ b.spans, op.image a.hull j z) := by
  have lo := left_order op ha b
  have hi := right_order op a hb
  rw [sweep,intersect_iff (runs_ordered _ lo) (runs_ordered _ hi),
    runs_iff _ lo,runs_iff _ hi]
  have other : ∀ n, covered (right m op a b) n ↔
      ∃ i ∈ b.spans, (span op (offset op m b) a.hull i).has n := by
    intro n
    rw [← mapped]
    cases op <;> simp [right,covered]
  rw [left,mapped,other]
  constructor
  · rintro ⟨⟨i,h,t⟩,⟨j,g,s⟩⟩
    obtain ⟨low,high⟩ := hb.bounds j g
    exact ⟨⟨i,h,(span_iff op pos (by omega) (by omega) z).mp t⟩,
      j,g,(span_iff op pos (by omega) (by omega) z).mp s⟩
  · rintro ⟨⟨i,h,t⟩,⟨j,g,s⟩⟩
    obtain ⟨low,high⟩ := hb.bounds j g
    exact ⟨⟨i,h,(span_iff op pos (by omega) (by omega) z).mpr t⟩,
      j,g,(span_iff op pos (by omega) (by omega) z).mpr s⟩

variable [DecidablePred a.residues] [DecidablePred b.residues]

private def bits (m : Nat) (s : Summary) [DecidablePred s.residues] :=
  (List.range m).filter fun i => decide (s.residues i)

private theorem bit (ha : Ready m a) (i : Nat) : i ∈ bits m a ↔ a.residues i := by
  simp [bits]
  exact ha.bits i

private instance (op : Op) (m l r z : Nat) : Decidable (op.compatible m l r z) := by
  cases op <;> unfold Op.compatible <;> infer_instance

-- A dense product can keep a smaller period within the pair budget.
-- The streams of interval evidence use the original endpoints.
private def over (op : Op) (cap l r : Nat) : Bool :=
  match op with
  | .mul => decide (l*r > cap)
  | _ => false

def dense (op : Op) (m cap : Nat) (a b : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] :=
  over op cap (bits m a).length (bits m b).length

def mask (op : Op) (m cap : Nat) (a b : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] : Nat → Bool :=
  let ls := bits m a
  let rs := bits m b
  if over op cap ls.length rs.length then MaskFold.product m cap ls rs
  else fun z => ls.any fun l => rs.any fun r => decide (op.compatible m l r z)

def folded (m cap : Nat) (a b : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] (z : Nat) :=
  MaskFold.product m cap (bits m a) (bits m b) z = true

theorem mask_iff (op : Op) (cap : Nat) (pos : 0 < m)
    (ha : Ready m a) (hb : Ready m b) (z : Nat) :
    mask op m cap a b z = true ↔ dense op m cap a b = true ∧ folded m cap a b z ∨
      ∃ l r, a.residues l ∧ b.residues r ∧ op.compatible m l r z := by
  unfold mask dense folded
  split
  · rename_i full
    refine ⟨fun h => Or.inl ⟨full,h⟩,?_⟩
    rintro (⟨_,h⟩|⟨l,r,hl,hr,hz⟩)
    · exact h
    cases op <;> simp only [over,Bool.false_eq_true] at full
    unfold Op.compatible at hz
    exact MaskFold.sound pos cap ((bit ha _).mpr hl) ((bit hb _).mpr hr) (by simp [← hz])
  · simp only [List.any_eq_true,bit ha,bit hb,decide_eq_true_eq]
    rename_i h
    rw [or_iff_right (fun x => h x.1)]
    exact ⟨fun ⟨l,h,r,i,k⟩ => ⟨l,r,h,i,k⟩,fun ⟨l,r,h,i,k⟩ => ⟨l,h,r,i,k⟩⟩

private theorem bits_le {c : Summary} [DecidablePred c.residues] (m : Nat)
    (sub : a.Refines c) : (bits m a).length ≤ (bits m c).length := by
  apply MaskFold.filter_count
  exact fun i h => decide_eq_true (sub.2.2 i (of_decide_eq_true h))

theorem mask_monotone (op : Op) (cap : Nat) (pos : 0 < m)
    {c d : Summary} [DecidablePred c.residues] [DecidablePred d.residues]
    (ha : Ready m a) (hb : Ready m b) (hc : Ready m c) (hd : Ready m d)
    (left : a.Refines c) (right : b.Refines d) (z : Nat)
    (hit : mask op m cap a b z = true) : mask op m cap c d z = true := by
  rw [mask_iff op cap pos ha hb] at hit
  rw [mask_iff op cap pos hc hd]
  rcases hit with ⟨cost,folded⟩ | ⟨l,r,h,i,k⟩
  · left
    constructor
    · cases op <;> simp [dense,over] at cost ⊢
      exact Nat.lt_of_lt_of_le cost (Nat.mul_le_mul (bits_le m left) (bits_le m right))
    · apply MaskFold.monotone pos _ _ folded
      · exact fun {i} h => (bit hc i).mpr (left.2.2 i ((bit ha i).mp h))
      · exact fun {i} h => (bit hd i).mpr (right.2.2 i ((bit hb i).mp h))
  · exact Or.inr ⟨l,r,left.2.2 _ h,right.2.2 _ i,k⟩

def image (op : Op) (m cap : Nat) (a b : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] : Summary :=
  ⟨span op (offset op m b) a.hull b.hull, (sweep op m a b).spans, fun r => mask op m cap a b r⟩

instance (op : Op) (m cap : Nat) (a b : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] :
    DecidablePred (image op m cap a b).residues :=
  fun _ => inferInstanceAs (Decidable ((_ : Bool) = true))

private theorem image_order (op : Op) (cap : Nat) (ha : Ready m a) (hb : Ready m b) :
    Ordered (image op m cap a b).spans :=
  ProjectionMeet.ordered (runs_ordered _ (left_order op ha b)) (runs_ordered _ (right_order op a hb))

def geometry (op : Op) (a b : Summary) (z : Nat) :=
  op.image a.hull b.hull z ∧ (∃ i ∈ a.spans, op.image i b.hull z) ∧
    (∃ j ∈ b.spans, op.image a.hull j z)

theorem image_iff (op : Op) (cap : Nat) (pos : 0 < m)
    (ha : Ready m a) (hb : Ready m b) (z : Nat) :
    (image op m cap a b).has m (z + offset op m b) ↔
      op.project m a b z ∨ (dense op m cap a b = true ∧ folded m cap a b (z%m)) ∧ geometry op a b z := by
  simp only [image,Summary.has,aligned,sweep_iff op pos ha hb,mask_iff op cap pos ha hb]
  rw [span_iff op pos (by omega) (by omega)]
  constructor
  · rintro ⟨h,r,d|e⟩
    · exact Or.inr ⟨d,h,r⟩
    · exact Or.inl ⟨h,e,r⟩
  · rintro (⟨h,e,r⟩|⟨d,h,r⟩)
    · exact ⟨h,r,Or.inr e⟩
    · exact ⟨h,r,Or.inl d⟩

variable [DecidablePred target.residues]

def transfer (op : Op) (m cap : Nat) (a b target : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] [DecidablePred target.residues] :=
  let d := offset op m b
  lower d ((raise d target).meet (image op m cap a b) m)

omit [DecidablePred target.residues] in
private theorem raise_order (d : Nat) (ok : Ordered target.spans) :
    Ordered (raise d target).spans := by
  apply List.pairwise_map.mpr
  exact ok.imp fun h => Nat.add_lt_add_right h d

theorem transfer_iff (op : Op) (cap : Nat) (pos : 0 < m)
    (ha : Ready m a) (hb : Ready m b) (ht : Ordered target.spans) (z : Nat) :
    (transfer op m cap a b target).has m z ↔ target.has m z ∧
      (op.project m a b z ∨ (dense op m cap a b = true ∧ folded m cap a b (z%m)) ∧ geometry op a b z) := by
  unfold transfer
  dsimp only
  rw [lowered,Summary.meet_iff pos (raise_order _ ht) (image_order op cap ha hb),
    raised,image_iff op cap pos ha hb]

theorem exact (op : Op) (cap : Nat) (pos : 0 < m)
    (ha : Ready m a) (hb : Ready m b) (ht : Ordered target.spans) (z : Nat)
    (computed : dense op m cap a b = false) :
    (transfer op m cap a b target).has m z ↔ target.has m z ∧ op.project m a b z := by
  simp [transfer_iff op cap pos ha hb ht,computed]

-- Monotonicity compares admitted values. Translation offsets and the
-- physical boundaries of runs may change when an input is narrowed.
private theorem observe (op : Op) (cap : Nat) (pos : 0 < m)
    (ha : Ready m a) (hb : Ready m b) (ht : Ordered target.spans) (z : Nat) :
    (transfer op m cap a b target).has m z ↔
      target.has m z ∧ geometry op a b z ∧ mask op m cap a b (z%m) = true := by
  rw [transfer_iff op cap pos ha hb ht,mask_iff op cap pos ha hb]
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨i,h,rest⟩|⟨d,h⟩)
    · exact ⟨⟨i,rest⟩,Or.inr h⟩
    · exact ⟨h,Or.inl d⟩
  · rintro ⟨⟨i,rest⟩,d|h⟩
    · exact Or.inr ⟨d,i,rest⟩
    · exact Or.inl ⟨i,h,rest⟩

private theorem wider (op : Op) {i j l r : Interval} {z : Nat}
    (x : i.lo ≤ i.hi) (y : j.lo ≤ j.hi)
    (a : ∀ n, i.has n → l.has n) (b : ∀ n, j.has n → r.has n)
    (h : op.image i j z) : op.image l r z := by
  have lo := (a _ ⟨Nat.le_refl _,x⟩).1
  have hi := (a _ ⟨x,Nat.le_refl _⟩).2
  have low := (b _ ⟨Nat.le_refl _,y⟩).1
  have high := (b _ ⟨y,Nat.le_refl _⟩).2
  cases op <;> simp only [Op.image,Interval.has] at h ⊢
  · omega
  · omega
  · exact ⟨Nat.le_trans (Nat.mul_le_mul lo low) h.1,Nat.le_trans h.2 (Nat.mul_le_mul hi high)⟩

theorem monotone (op : Op) (cap : Nat) (pos : 0 < m)
    {c d now : Summary} [DecidablePred c.residues] [DecidablePred d.residues]
    [DecidablePred now.residues]
    (ha : Ready m a) (hb : Ready m b) (hc : Ready m c) (hd : Ready m d)
    (ht : Ordered target.spans) (hn : Ordered now.spans)
    (l : a.Refines c) (r : b.Refines d) (t : target.Refines now) {z : Nat}
    (hit : (transfer op m cap a b target).has m z) :
    (transfer op m cap c d now).has m z := by
  obtain ⟨old,⟨h,⟨i,ai,xi⟩,⟨j,bj,yj⟩⟩,bit⟩ := (observe op cap pos ha hb ht z).mp hit
  obtain ⟨u,cu,wide⟩ := l.2.1 i ai
  obtain ⟨v,dv,widerB⟩ := r.2.1 j bj
  obtain ⟨li,ui⟩ := ha.bounds i ai
  obtain ⟨lj,uj⟩ := hb.bounds j bj
  have x := Nat.le_trans (ha.floor i ai) (Nat.le_trans li ui)
  have y := Nat.le_trans (hb.floor j bj) (Nat.le_trans lj uj)
  exact (observe op cap pos hc hd hn z).mpr
    ⟨t.has old,⟨wider op x y l.1 r.1 h,⟨u,cu,wider op li y wide r.1 xi⟩,
      v,dv,wider op x lj l.1 widerB yj⟩,mask_monotone op cap pos ha hb hc hd l r _ bit⟩

private instance (d : Nat) (s : Summary) [DecidablePred s.residues] :
    DecidablePred (lower d s).residues := inferInstanceAs (DecidablePred s.residues)

instance (op : Op) (m cap : Nat) (a b target : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] [DecidablePred target.residues] :
    DecidablePred (transfer op m cap a b target).residues := by
  unfold transfer
  infer_instance

omit [DecidablePred a.residues] in
private theorem lower_ready (d : Nat) (ready : Ready m a)
    (above : ∀ i ∈ a.spans, d ≤ i.lo) : Ready m (lower d a) := by
  refine ⟨List.pairwise_map.mpr (ready.order.imp_of_mem ?_),?_,ready.bits,?_⟩
  · intro i j hi hj gap
    have := above i hi
    have := above j hj
    have := (ready.bounds i hi).1
    have := (ready.bounds j hj).1
    unfold unshift
    split <;> split <;> dsimp only <;> omega
  · intro s hit
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hit
    obtain ⟨nonempty,top⟩ := ready.bounds i h
    have := above i h
    simp only [lower,unshift]
    split <;> split <;> dsimp only <;> omega

  · intro i h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have := ready.floor j hj
    obtain ⟨valid,upper⟩ := ready.bounds j hj
    have := above j hj
    simp only [lower,unshift]
    split <;> split <;> dsimp only <;> omega

-- The natural target keeps every returned run above the embedding
-- offset, even if the forward subtraction had a negative lower bound.
private theorem after (pos : 0 < m) (d : Nat) (order : Ordered target.spans)
    (other : Ordered a.spans) :
    Ready m (lower d ((raise d target).meet a m)) := by
  apply lower_ready
  · unfold Summary.meet
    exact Ready.reduced pos (ProjectionMeet.ordered (raise_order _ order) other)
  · intro i h
    unfold Summary.meet at h
    obtain ⟨_,lo,_⟩ := Summary.run_endpoints _ _ h
    have bound := lo.1.1
    simp only [clip,raise,shift] at bound
    omega

theorem ready_transfer (op : Op) (cap : Nat) (pos : 0 < m)
    (ha : Ready m a) (hb : Ready m b) (ht : Ordered target.spans) :
    Ready m (transfer op m cap a b target) :=
  after pos _ ht (image_order op cap ha hb)

-- A physical singleton at one gives the exact identity, independently
-- of hull width or the number of runs on the other operand.
omit [DecidablePred target.residues] [DecidablePred a.residues] [DecidablePred b.residues] in
private theorem identity_project (hb : Ready m b)
    (fixed : a.hull = ⟨1,1⟩) (hit : a.has m 1)
    (unique : ∀ r, a.residues r → r = 1%m) (z : Nat) :
    Op.mul.project m a b z ↔ b.has m z := by
  constructor
  · rintro ⟨h,⟨i,j,hi,hj,eq⟩,_,r,hr,span⟩
    simp [fixed,Op.image] at h span
    have product : (i*j)%m = z%m := eq
    rw [unique i hi,Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt (hb.bits j hj)] at product
    exact ⟨h,⟨r,hr,span⟩,product ▸ hj⟩
  · rintro ⟨domain,⟨r,hr,span⟩,bit⟩
    obtain ⟨i,hi,lo,high⟩ := hit.2.1
    refine ⟨by simpa [fixed,Op.image],⟨_,_,hit.2.2,bit,?_⟩,
      ⟨i,hi,?_,?_⟩,r,hr,by simpa [fixed,Op.image]⟩
    · simp [Op.compatible]
    · simpa using Nat.mul_le_mul lo domain.1
    · simpa using Nat.mul_le_mul high domain.2

private theorem swap (m z : Nat) (a b : Summary) :
    Op.mul.project m a b z → Op.mul.project m b a z := by
  rintro ⟨h,⟨i,j,hi,hj,bits⟩,⟨l,hl,u⟩,⟨r,hr,v⟩⟩
  exact ⟨by simpa [Op.image,Nat.mul_comm] using h,
    ⟨j,i,hj,hi,by simpa [Op.compatible,Nat.mul_comm] using bits⟩,
    ⟨r,hr,by simpa [Op.image,Nat.mul_comm] using v⟩,
    l,hl,by simpa [Op.image,Nat.mul_comm] using u⟩

theorem identity (pos : 0 < m) (room : m ≤ cap) (order : Ordered a.spans)
    (fixed : (a.reduce m).hull = ⟨1,1⟩) (hb : Ready m b)
    (ht : Ordered target.spans) (z : Nat) :
    ((transfer .mul m cap (a.reduce m) b target).has m z ↔ target.has m z ∧ b.has m z) ∧
    ((transfer .mul m cap b (a.reduce m) target).has m z ↔ target.has m z ∧ b.has m z) := by
  have ha := Ready.reduced pos order
  have hit := (Summary.reduce_iff pos _).mpr (a.endpoints m (by simp [fixed])).1
  rw [fixed] at hit
  have unique : ∀ r, (a.reduce m).residues r → r = 1%m := by
    intro r h
    obtain ⟨n,hn,rfl⟩ := (Summary.residue_iff pos r).mp h
    have inside := ((Summary.reduce_iff pos n).mpr hn).1
    simp only [fixed,Interval.has] at inside
    rw [show n = 1 by omega]
  have small : (bits m (a.reduce m)).length ≤ 1 := by
    have asc : (bits m (a.reduce m)).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have all : ∀ i ∈ bits m (a.reduce m), i = 1%m := fun i h => unique i ((bit ha _).mp h)
    cases h : bits m (a.reduce m) with
    | nil => simp
    | cons i tail =>
      cases tail with
      | nil => simp
      | cons j tail =>
        rw [h] at asc all
        obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
        have second := (List.forall_mem_cons.mp rest).1
        have less := (List.pairwise_cons.mp asc).1 _ List.mem_cons_self
        omega
  have width : (bits m b).length ≤ m := by
    simpa using List.length_filter_le (fun r => decide (b.residues r)) (List.range m)
  have check : dense .mul m cap (a.reduce m) b = false := by
    simp only [dense,over,decide_eq_false_iff_not,Nat.not_lt]
    exact Nat.le_trans (Nat.mul_le_mul small width) (by omega)
  have reverse : dense .mul m cap b (a.reduce m) = false := by
    simpa [dense,over,Nat.mul_comm] using check
  have eq := identity_project hb fixed hit unique z
  rw [exact _ _ pos ha hb ht _ check,exact _ _ pos hb ha ht _ reverse,eq,
    show Op.mul.project m b (a.reduce m) z ↔ b.has m z from
      (Iff.intro (swap m z b (a.reduce m)) (swap m z (a.reduce m) b)).trans eq]
  exact ⟨Iff.rfl,Iff.rfl⟩

-- Two reads of one wire share a residue, even if their covers differ.
-- Scanning their common bits takes at most one pair per residue.
def diagonal (op : Op) (m r : Nat) : Nat :=
  match op with
  | .add => (r+r)%m
  | .sub => 0
  | .mul => (r*r)%m

def diagonalMask (op : Op) (m : Nat) (a b : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] (z : Nat) :=
  (bits m a).any fun r => decide (b.residues r) && diagonal op m r == z

theorem diagonalMask_iff (op : Op) (ha : Ready m a) (z : Nat) :
    diagonalMask op m a b z = true ↔
      ∃ r, a.residues r ∧ b.residues r ∧ diagonal op m r = z := by
  simp [diagonalMask,bit ha]

theorem diagonal_sound {v i z} {op : Op} (ok : (op.gate i i z).holds v) (m : Nat) :
    diagonal op m (v i % m) = v z % m := by
  cases op with
  | add | mul => exact residue_sound ok m
  | sub =>
    change v z + v i = v i at ok
    simp [diagonal,show v z = 0 by omega]

def diagonalImage (op : Op) (m : Nat) (a b : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] : Summary :=
  ⟨span op (offset op m b) a.hull b.hull, (sweep op m a b).spans, fun r => diagonalMask op m a b r⟩

instance (op : Op) (m : Nat) (a b : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] :
    DecidablePred (diagonalImage op m a b).residues :=
  fun _ => inferInstanceAs (Decidable ((_ : Bool) = true))

def diagonalTransfer (op : Op) (m : Nat) (a b target : Summary)
    [DecidablePred a.residues] [DecidablePred b.residues] [DecidablePred target.residues] :=
  let d := offset op m b
  lower d ((raise d target).meet (diagonalImage op m a b) m)

theorem diagonalTransfer_iff (op : Op) (pos : 0 < m)
    (ha : Ready m a) (hb : Ready m b) (ht : Ordered target.spans) (z : Nat) :
    (diagonalTransfer op m a b target).has m z ↔ target.has m z ∧ geometry op a b z ∧
      ∃ r, a.residues r ∧ b.residues r ∧ diagonal op m r = z%m := by
  have order : Ordered (diagonalImage op m a b).spans := image_order op m ha hb
  unfold diagonalTransfer
  dsimp only
  rw [lowered,Summary.meet_iff pos (raise_order _ ht) order,raised]
  simp only [diagonalImage,Summary.has,aligned,sweep_iff op pos ha hb,diagonalMask_iff op ha]
  rw [span_iff op pos (by omega) (by omega)]
  simp only [geometry,and_assoc]

end ProjectionImage
open ProjectionImage Record

-- A source addition can be used toward different ports. Transport the
-- equation in the requested direction, keeping the original factor.
theorem Conditional.transfer {p gs hs ts xs ys zs i j z m gate} {a b target : Summary}
    [DecidablePred a.residues] [DecidablePred b.residues] [DecidablePred target.residues]
    (op : Op) (cap : Nat) (pos : 0 < m)
    (ha : Ready m a) (hb : Ready m b) (ht : ProjectionMeet.Ordered target.spans)
    (way : ∀ v, Gate.holds v gate → (op.gate i j z).holds v)
    (lhs : Conditional p gs xs i (a.has m)) (rhs : Conditional p hs ys j (b.has m))
    (prior : Conditional p ts zs z (target.has m)) :
    Conditional p (ts ++ gate :: (gs ++ hs)) (zs ++ (xs ++ ys)) z
      ((ProjectionImage.transfer op m cap a b target).has m) := by
  have result : Conditional p (gate :: (gs ++ hs)) (xs ++ ys) z (op.project m a b) := by
    intro v fits accepted fixed
    refine Conditional.project op lhs rhs v fits ?_ fixed
    intro g h
    rcases List.mem_cons.mp h with rfl | rest
    · exact way _ (accepted _ List.mem_cons_self)
    · exact accepted g (List.mem_cons_of_mem _ rest)
  exact (prior.meet result).weaken fun x h =>
    (transfer_iff op cap pos ha hb ht x).mpr ⟨h.1,Or.inl h.2⟩

-- The gate in the requested direction must read the same original i
-- twice. Equal bounds on distinct wires cannot supply this premise.
theorem Conditional.diagonalTransfer {p gs hs ts xs ys zs i z m gate} {a b target : Summary}
    [DecidablePred a.residues] [DecidablePred b.residues] [DecidablePred target.residues]
    (op : Op) (pos : 0 < m)
    (ha : Ready m a) (hb : Ready m b) (ht : ProjectionMeet.Ordered target.spans)
    (way : ∀ v, Gate.holds v gate → (op.gate i i z).holds v)
    (lhs : Conditional p gs xs i (a.has m)) (rhs : Conditional p hs ys i (b.has m))
    (prior : Conditional p ts zs z (target.has m)) :
    Conditional p (ts ++ gate :: (gs ++ hs)) (zs ++ (xs ++ ys)) z
      ((ProjectionImage.diagonalTransfer op m a b target).has m) := by
  intro v fits accepted fixed
  have base := Conditional.transfer op m pos ha hb ht way lhs rhs prior
  obtain ⟨old,geo,_⟩ := (observe op m pos ha hb ht _).mp (base v fits accepted fixed)
  have both := (lhs.meet rhs) v fits
    (fun g h => accepted g (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
    (fun q h => fixed q (List.mem_append_right _ h))
  have gateOk := way v (accepted gate (List.mem_append_right _ List.mem_cons_self))
  exact (diagonalTransfer_iff op pos ha hb ht _).mpr
    ⟨old,geo,_,both.1.2.2,both.2.2.2,diagonal_sound gateOk m⟩

#print axioms ProjectionImage.sub_signed
#print axioms ProjectionImage.sweep_cost
#print axioms ProjectionImage.mask_iff
#print axioms ProjectionImage.mask_monotone
#print axioms ProjectionImage.transfer_iff
#print axioms ProjectionImage.exact
#print axioms ProjectionImage.identity
#print axioms ProjectionImage.monotone
#print axioms ProjectionImage.ready_transfer
#print axioms Conditional.transfer
#print axioms ProjectionImage.diagonalMask_iff
#print axioms ProjectionImage.diagonal_sound
#print axioms ProjectionImage.diagonalTransfer_iff
#print axioms Conditional.diagonalTransfer
end No.Separator
