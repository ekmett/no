import ProjectionMeet
import ProjectionUnion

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

variable {m : Nat} {a b target : Summary}

theorem Ready.reduced [DecidablePred a.residues] (pos : 0 < m) (order : Ordered a.spans) :
    Ready m (a.reduce m) := by
  refine ⟨(a.ordered m order).1,fun i h => ?_,fun r bit => ?_⟩
  · obtain ⟨valid,_,hi⟩ := a.run_endpoints m h
    exact ⟨valid,((Summary.reduce_iff pos _).mpr hi).1.2⟩
  · obtain ⟨x,_,rfl⟩ := (Summary.residue_iff pos r).mp bit
    exact Nat.mod_lt _ pos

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

-- The mask calculation can decline a dense product. It then admits
-- every residue, retaining both streams of interval evidence.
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
  if over op cap ls.length rs.length then fun _ => true
  else fun z => ls.any fun l => rs.any fun r => decide (op.compatible m l r z)

theorem mask_iff (op : Op) (cap : Nat) (ha : Ready m a) (hb : Ready m b) (z : Nat) :
    mask op m cap a b z = true ↔ dense op m cap a b = true ∨
      ∃ l r, a.residues l ∧ b.residues r ∧ op.compatible m l r z := by
  unfold mask dense
  split
  · simp [*]
  · simp only [List.any_eq_true,bit ha,bit hb,decide_eq_true_eq]
    rename_i h
    rw [or_iff_right h]
    exact ⟨fun ⟨l,h,r,i,k⟩ => ⟨l,r,h,i,k⟩,fun ⟨l,r,h,i,k⟩ => ⟨l,h,r,i,k⟩⟩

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
      op.project m a b z ∨ dense op m cap a b = true ∧ geometry op a b z := by
  simp only [image,Summary.has,aligned,sweep_iff op pos ha hb,mask_iff op cap ha hb]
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
      (op.project m a b z ∨ dense op m cap a b = true ∧ geometry op a b z) := by
  unfold transfer
  dsimp only
  rw [lowered,Summary.meet_iff pos (raise_order _ ht) (image_order op cap ha hb),
    raised,image_iff op cap pos ha hb]

theorem exact (op : Op) (cap : Nat) (pos : 0 < m)
    (ha : Ready m a) (hb : Ready m b) (ht : Ordered target.spans) (z : Nat)
    (computed : dense op m cap a b = false) :
    (transfer op m cap a b target).has m z ↔ target.has m z ∧ op.project m a b z := by
  simp [transfer_iff op cap pos ha hb ht,computed]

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
  refine ⟨List.pairwise_map.mpr (ready.order.imp_of_mem ?_),?_,ready.bits⟩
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

#print axioms ProjectionImage.sub_signed
#print axioms ProjectionImage.sweep_cost
#print axioms ProjectionImage.mask_iff
#print axioms ProjectionImage.transfer_iff
#print axioms ProjectionImage.exact
#print axioms ProjectionImage.ready_transfer
#print axioms Conditional.transfer
end No.Separator
