import ProjectionImage
import AffineView

/- A unit edge retains both original ports. Its view maps the right
   coordinate to the left. Transport one cover, meet at the left,
   then use the inverse on that common support. -/
namespace No.Separator.UnitEdge
open AffineView ProjectionMeet ProjectionImage

-- Read the source bit of a left rotation. Reversing first sends bit
-- i to 63-i, hence the extra step to obtain offset-i modulo 64.
def rotate (n : Nat) (p : Nat → Prop) (i : Nat) := p ((i+64-n%64)%64)

def mask (g : View) (p : Nat → Prop) (i : Nat) :=
  let k := (g.offset % 64).toNat
  i < 64 ∧ if g.reflected then rotate (k+1) (fun j => p (63-j)) i else rotate k p i

theorem mask_iff (g : View) (p : Nat → Prop) (x : Nat) (within : 0 ≤ g.inverse.eval x) :
    mask g p (x%64) ↔ p ((g.inverse.eval x).toNat % 64) := by
  cases sign : g.reflected <;>
    simp [mask,rotate,View.eval,View.inverse,sign,Nat.mod_lt _ (by decide : 0 < 64)] at within ⊢ <;>
    apply iff_of_eq <;> apply congrArg p <;> omega

private theorem rotate_bit (w : BitVec 64) (n i : Nat) :
    (w.rotateLeft n).getLsbD i = true ↔ i < 64 ∧ rotate n (fun j => w.getLsbD j) i := by
  rw [BitVec.getLsbD_rotateLeft]
  by_cases h : i < n % 64
  · have eq : (i+64-n%64)%64 = 64-n%64+i := by omega
    simp [h,rotate,eq,show i < 64 by omega]
  by_cases within : i < 64
  · have eq : (i+64-n%64)%64 = i-n%64 := by omega
    simp [h,rotate,eq,within]
  simp [h,within]

def through (g : View) (w : BitVec 64) :=
  let k := (g.offset % 64).toNat
  if g.reflected then w.reverse.rotateLeft (k+1) else w.rotateLeft k

theorem through_iff (g : View) (w : BitVec 64) (i : Nat) :
    (through g w).getLsbD i = true ↔ mask g (fun j => w.getLsbD j) i := by
  cases sign : g.reflected <;>
    simp only [through,sign,mask,Bool.false_eq_true,if_true,if_false,rotate_bit]
  simp only [rotate,BitVec.getLsbD_reverse,BitVec.getMsbD_eq_getLsbD]
  simp [Nat.mod_lt _ (by decide : 0 < 64)]

-- Masks carry the integer group action, before clipping coordinates to
-- the natural range. In particular a negative intermediate value is
-- still a perfectly good residue.
private theorem through_bit (g : View) (w : BitVec 64) (x : Int) :
    (through g w).getLsbD (x%64).toNat = w.getLsbD ((g.inverse.eval x)%64).toNat := by
  rw [Bool.eq_iff_iff,through_iff]
  have bound : (x%64).toNat < 64 := by omega
  rw [mask,and_iff_right bound]
  cases sign : g.reflected <;>
    simp only [rotate,View.eval,View.inverse,sign,Bool.false_eq_true,if_false,if_true] <;>
    apply Bool.eq_iff_iff.mp <;> congr 1 <;> omega

theorem through_comp (g h : View) (w : BitVec 64) :
    through (g.comp h) w = through g (through h w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq : (g.comp h).inverse.eval i = h.inverse.eval (g.inverse.eval i) := by
    rw [View.inv_eq]
    simp
  have same := (through_bit (g.comp h) w i).trans
    (by rw [eq,← through_bit,← through_bit])
  simpa only [show ((i : Int)%64).toNat = i by omega] using same

-- In the DFS pass, two signed views of the same root pair each
-- supported left bit with at most one right bit. These are signed
-- equations before any clipping to natural intervals.
namespace Linked

def relative (f g : View) : View :=
  let flip := f.reflected != g.reflected
  ⟨flip,if flip then g.offset + f.offset else g.offset - f.offset⟩

theorem related (f g : View) (t : Int) :
    (relative f g).eval (f.eval t) = g.eval t := by
  cases x : f.reflected <;> cases y : g.reflected <;>
    simp [relative,View.eval,x,y] <;> omega

def evalOp : Op → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def image (op : Op) (h : View) (x y : BitVec 64) : List Nat :=
  let input := x &&& through h.inverse y
  ((List.range 64).filter (fun r => input.getLsbD r)).map fun (r : Nat) =>
    (evalOp op r (h.eval r) % 64).toNat

theorem bounded (op : Op) (h : View) (x y : BitVec 64) :
    (image op h x y).length ≤ 64 := by
  rw [image,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (by simp)

private theorem low (op : Op) (h : View) (x : Int) :
    let r : Int := (x % 64).toNat
    evalOp op r (h.eval r) % 64 = evalOp op x (h.eval x) % 64 := by
  intro r
  have left : r%64 = x%64 := by dsimp [r];omega
  have right : h.eval r % 64 = h.eval x % 64 := by
    dsimp [r,View.eval]
    split <;> omega
  cases op with
  | add => simp only [evalOp]; rw [Int.add_emod,left,right,←Int.add_emod]
  | sub => simp only [evalOp]; rw [Int.sub_emod,left,right,←Int.sub_emod]
  | mul => simp only [evalOp]; rw [Int.mul_emod,left,right,←Int.mul_emod]

theorem survives {t : Int} {x y : BitVec 64} {f g : View}
    (left : x.getLsbD (f.eval t % 64).toNat)
    (right : y.getLsbD (g.eval t % 64).toNat) (op : Op) :
    (evalOp op (f.eval t) (g.eval t) % 64).toNat ∈ image op (relative f g) x y := by
  have back : (relative f g).inverse.inverse.eval (f.eval t) = g.eval t := by
    rw [View.inv_eq]
    exact ((View.inv_eq ..).mpr (related f g t).symm).symm
  refine List.mem_map.mpr ⟨(f.eval t % 64).toNat,?_,?_⟩
  · apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),?_⟩
    rw [BitVec.getLsbD_and,through_bit,back,left,right]
    rfl
  · rw [low,related]

end Linked

#print axioms Linked.survives
#print axioms Linked.bounded

-- A negative upper end gives an empty interval. Truncating both
-- ends to zero would admit a spurious value.
def span (g : View) (i : Interval) : Interval :=
  let lo := g.eval (if g.reflected then i.hi else i.lo)
  let hi := g.eval (if g.reflected then i.lo else i.hi)
  if hi < 0 then ⟨1,0⟩ else ⟨lo.toNat,hi.toNat⟩

theorem span_iff (g : View) (i : Interval) (x : Nat) :
    (span g i).has x ↔ 0 ≤ g.inverse.eval x ∧ i.has (g.inverse.eval x).toNat := by
  cases sign : g.reflected <;>
    simp [span,Interval.has,View.eval,View.inverse,sign] <;> split <;> simp <;> omega

def runs (g : View) (xs : List Interval) :=
  let ys := (xs.map (span g)).filter fun i => decide (i.lo ≤ i.hi)
  if g.reflected then ys.reverse else ys

theorem runs_ordered (g : View) {xs : List Interval} (order : Ordered xs) :
    Ordered (runs g xs) := by
  cases sign : g.reflected <;>
    simp only [runs,sign,Ordered,if_true,if_false,Bool.false_eq_true,List.pairwise_reverse,
      List.pairwise_filter,List.pairwise_map,decide_eq_true_eq] <;>
    apply order.imp <;> intro i j gap <;>
    simp [span,View.eval,sign] <;> split <;> split <;> simp <;> omega

private theorem runs_iff (g : View) (xs : List Interval) (x : Nat) :
    covered (runs g xs) x ↔ 0 ≤ g.inverse.eval x ∧ covered xs (g.inverse.eval x).toNat := by
  have mem (i) : i ∈ runs g xs ↔ i ∈ xs.map (span g) ∧ i.lo ≤ i.hi := by
    unfold runs
    split <;> simp
  constructor
  · rintro ⟨j,h,hit⟩
    obtain ⟨i,old,rfl⟩ := List.mem_map.mp ((mem j).mp h).1
    have yes := (span_iff ..).mp hit
    exact ⟨yes.1,i,old,yes.2⟩
  · rintro ⟨within,i,h,hit⟩
    have yes := (span_iff g i x).mpr ⟨within,hit⟩
    exact ⟨_,(mem _).mpr ⟨List.mem_map_of_mem h,Nat.le_trans yes.1 yes.2⟩,yes⟩

def image (g : View) (a : Summary) : Summary :=
  ⟨span g a.hull,runs g a.spans,mask g a.residues⟩

instance (g : View) (a : Summary) [DecidablePred a.residues] :
    DecidablePred (image g a).residues := by
  intro i
  unfold image mask rotate
  infer_instance

theorem image_iff (g : View) (a : Summary) (x : Nat) :
    (image g a).has 64 x ↔ ∃ y : Nat, a.has 64 y ∧ (x : Int) = g.eval y := by
  simp only [Summary.has,image,span_iff,runs_iff]
  constructor
  · rintro ⟨⟨within,bounds⟩,⟨_,run⟩,bit⟩
    exact ⟨_,⟨bounds,run,(mask_iff g _ _ within).mp bit⟩,
      (g.inv_eq ..).mp (by omega)⟩
  · rintro ⟨y,⟨bounds,run,bit⟩,eq⟩
    have inv := (g.inv_eq ..).mpr eq
    have within : 0 ≤ g.inverse.eval x := by omega
    rw [mask_iff g _ _ within,inv,Int.toNat_natCast]
    exact ⟨⟨by omega,bounds⟩,⟨by omega,run⟩,bit⟩

variable {a b : Summary} [DecidablePred a.residues] [DecidablePred b.residues]
  {e : Equation}

-- Keep the image first in the sweep, as ties retire the second run.
def common (g : View) (a b : Summary) [DecidablePred a.residues] [DecidablePred b.residues] :=
  (image g b).meet a 64

instance (g : View) (a b : Summary) [DecidablePred a.residues] [DecidablePred b.residues] :
    DecidablePred (common g a b).residues := by
  unfold common
  infer_instance

theorem common_iff (g : View) (left : Ordered a.spans) (right : Ordered b.spans) (x : Nat) :
    (common g a b).has 64 x ↔ ∃ y : Nat, a.has 64 x ∧ b.has 64 y ∧ (x : Int) = g.eval y := by
  rw [common,Summary.meet_iff (by decide) (runs_ordered g right) left,image_iff]
  exact ⟨fun ⟨⟨y,r,eq⟩,l⟩ => ⟨y,l,r,eq⟩,fun ⟨y,l,r,eq⟩ => ⟨⟨y,r,eq⟩,l⟩⟩

theorem inverse_iff (g : View) (left : Ordered a.spans) (right : Ordered b.spans) (y : Nat) :
    (image g.inverse (common g a b)).has 64 y ↔
      ∃ x : Nat, a.has 64 x ∧ b.has 64 y ∧ (x : Int) = g.eval y := by
  simp only [image_iff,common_iff g left right,← flip_edge]
  constructor
  · rintro ⟨x,⟨z,l,r,eq⟩,same⟩
    have equal := congrArg g.inverse.eval (eq.symm.trans same)
    simp only [View.cancel,Int.ofNat_inj] at equal
    exact ⟨x,l,equal ▸ r,same⟩
  · rintro ⟨x,l,r,eq⟩
    exact ⟨x,⟨y,l,r,eq⟩,eq⟩

-- Equality and multiplication by one use this same intersection
-- in both directions, even for disconnected sets of runs.
theorem identity_iff (left : Ordered a.spans) (right : Ordered b.spans) (x : Nat) :
    ((common View.identity a b).has 64 x ↔ a.has 64 x ∧ b.has 64 x) ∧
    ((image View.identity.inverse (common View.identity a b)).has 64 x ↔
      a.has 64 x ∧ b.has 64 x) := by
  rw [common_iff _ left right,inverse_iff _ left right]
  simp [View.identity,View.eval,Int.ofNat_inj]

private theorem inside {s : Summary} [DecidablePred s.residues] {j : Interval} {z : Nat}
    (old : j ∈ (s.reduce 64).spans) (hit : j.has z) : (s.reduce 64).hull.has z := by
  obtain ⟨_,lo,hi⟩ := s.run_endpoints 64 old
  have l := ((Summary.reduce_iff (by decide : 0 < 64) _).mpr lo).1.1
  have h := ((Summary.reduce_iff (by decide : 0 < 64) _).mpr hi).1.2
  exact ⟨Nat.le_trans l hit.1,Nat.le_trans hit.2 h⟩

-- The image in the reverse direction needs no second sweep. Its
-- source was just reduced, so each run lies within the new hull.
theorem ready (g : View) (left : Ordered a.spans) (right : Ordered b.spans) :
    Ready 64 (common g a b) ∧ Ready 64 (image g.inverse (common g a b)) := by
  let c := common g a b
  have order : Ready 64 c := by
    unfold c common Summary.meet
    exact Ready.reduced (by decide) (ProjectionMeet.ordered (runs_ordered g right) left)
  have bounds : ∀ i ∈ (image g.inverse c).spans,
      i.lo ≤ i.hi ∧ ∀ x, i.has x → (image g.inverse c).hull.has x := by
    intro i mem
    change i ∈ runs g.inverse c.spans at mem
    have kept : i ∈ c.spans.map (span g.inverse) ∧ i.lo ≤ i.hi := by
      unfold runs at mem
      split at mem <;> simpa using mem
    obtain ⟨j,old,rfl⟩ := List.mem_map.mp kept.1
    refine ⟨kept.2,fun x hit => ?_⟩
    obtain ⟨valid,within⟩ := (span_iff g.inverse j x).mp hit
    exact (span_iff g.inverse c.hull x).mpr ⟨valid,inside old within⟩
  refine ⟨order,runs_ordered _ order.order,?_,fun _ bit => bit.1,?_⟩
  · intro i h
    obtain ⟨valid,inside⟩ := bounds i h
    exact ⟨valid,(inside _ ⟨valid,Nat.le_refl _⟩).2⟩
  · intro i h
    obtain ⟨valid,inside⟩ := bounds i h
    exact (inside _ ⟨Nat.le_refl _,valid⟩).1

private def empty : Summary := ⟨⟨1,0⟩,[],fun _ => False⟩

def fixed (g : View) (a : Summary) [DecidablePred a.residues] :=
  if g.reflected then
    if 0 ≤ g.offset ∧ g.offset % 2 = 0 then
      let k := (g.offset / 2).toNat
      a.restrictRuns 64 [⟨k,k⟩]
    else empty
  else if g.offset = 0 then a else empty

theorem fixed_iff (g : View) (left : Ordered a.spans) (x : Nat) :
    (fixed g a).has 64 x ↔ a.has 64 x ∧ (x : Int) = g.eval x := by
  have one (i : Interval) : Ordered [i] := by simp [Ordered]
  have none : ¬empty.has 64 x := by simp [empty,Summary.has]
  rw [← View.fixed_iff]
  unfold fixed View.fixed
  split
  · split
    · simp [Summary.restrictRuns_iff (by decide : 0 < 64) left (one _),covered,Interval.has]
      omega
    · rw [iff_false_intro none]
      constructor
      · exact False.elim
      rintro ⟨_,even,eq⟩
      omega
  · split <;> simp_all

def link (e : Equation) (a b : Summary) [DecidablePred a.residues] [DecidablePred b.residues] :=
  if e.x = e.y then
    let c := fixed e.view a
    (c,c)
  else
    let c := common e.view a b
    (c,image e.view.inverse c)

def Pair (e : Equation) (a b : Summary) (x y : Nat) :=
  a.has 64 x ∧ b.has 64 y ∧ (x : Int) = e.view.eval y ∧ (e.x = e.y → x = y)

-- Exact projections of pairs admitted by these two covers and
-- this edge. Repeated port numbers read the same original cover.
theorem link_iff (e : Equation) (left : Ordered a.spans) (right : Ordered b.spans)
    (same : e.x = e.y → a = b) (x y : Nat) :
    ((link e a b).1.has 64 x ↔ ∃ t, Pair e a b x t) ∧
    ((link e a b).2.has 64 y ↔ ∃ t, Pair e a b t y) := by
  by_cases h : e.x = e.y
  · simp only [link,h,if_true,Pair,fixed_iff _ left,← same h]
    constructor
    · exact ⟨fun t => ⟨x,t.1,t.1,t.2,fun _ => rfl⟩,
        fun ⟨z,l,_,eq,id⟩ => ⟨l,(id trivial).symm ▸ eq⟩⟩
    · exact ⟨fun t => ⟨y,t.1,t.1,t.2,fun _ => rfl⟩,
        fun ⟨z,_,r,eq,id⟩ => ⟨r,(id trivial) ▸ eq⟩⟩
  · simp [link,h,Pair,common_iff _ left right,inverse_iff _ left right]

-- If the signed image already equals the left cover, its lower
-- endpoint is nonnegative. The equality shortcut loses no information
-- on the reverse trip, including at an empty right cover.
theorem unchanged (g : View) (left : Ordered a.spans) (right : Ordered b.spans)
    (same : ∀ x, a.has 64 x ↔ (image g b).has 64 x)
    (floor : b.hull.lo ≤ b.hull.hi → 0 ≤ g.eval (if g.reflected then b.hull.hi else b.hull.lo))
    (x y : Nat) :
    ((common g a b).has 64 x ↔ a.has 64 x) ∧
    ((image g.inverse (common g a b)).has 64 y ↔ b.has 64 y) := by
  constructor
  · rw [common,Summary.meet_iff (by decide) (runs_ordered g right) left,← same,and_self]
  · rw [inverse_iff g left right]
    refine ⟨fun ⟨_,_,h,_⟩ => h,fun h => ?_⟩
    have nonneg : 0 ≤ g.eval y := by
      have inside := h.1
      have floor := floor (Nat.le_trans inside.1 inside.2)
      cases sign : g.reflected <;> simp [View.eval,sign,Interval.has] at floor inside ⊢ <;> omega
    have eq := Int.toNat_of_nonneg nonneg
    exact ⟨_,(same _).mpr ((image_iff ..).mpr ⟨y,h,eq⟩),h,eq⟩

-- A position identifies one occurrence, even when IDs coincide.
def port (x y z : Nat) : Fin 3 → Nat
  | 0 => x
  | 1 => y
  | 2 => z

def pivot (x y z k : Nat) : Op → Fin 3 → Option Equation
  | .add,0 => some ⟨z,y,⟨false,k⟩⟩
  | .add,1 => some ⟨z,x,⟨false,k⟩⟩
  | .add,2 => some ⟨x,y,⟨true,k⟩⟩
  | .sub,0 => some ⟨z,y,⟨true,k⟩⟩
  | .sub,1 => some ⟨x,z,⟨false,k⟩⟩
  | .sub,2 => some ⟨x,y,⟨false,k⟩⟩
  | .mul,0 => if k = 1 then some ⟨z,y,View.identity⟩ else none
  | .mul,1 => if k = 1 then some ⟨z,x,View.identity⟩ else none
  | .mul,2 => none

theorem pivot_iff {x y z k} {op : Op} {i : Fin 3} {v : Values}
    (hit : pivot x y z k op i = some e) (known : v (port x y z i) = k) :
    (op.gate x y z).holds v ↔ e.holds (fun j => v j) := by
  match op,i with
  | .mul,0 | .mul,1 =>
    simp [pivot] at hit
    obtain ⟨rfl,rfl⟩ := hit
    simp [port] at known
    simp [Op.gate,Gate.holds,Equation.holds,View.identity,View.eval,known]
    omega
  | .mul,2 => contradiction
  | .add,0 | .add,1 | .add,2 | .sub,0 | .sub,1 | .sub,2 =>
    cases hit
    simp [port] at known
    simp [Op.gate,Gate.holds,Equation.holds,View.eval]
    omega

-- Track the assumptions used to recognize the edge separately from
-- the original gate. Use one supported singleton occurrence.
abbrev Evidence (p : Record.Plan) (gs : List Gate) (pins : Pins) (gate : Gate) (e : Equation) :=
  ∀ v, Fits p v → Accept gs v → Pinned pins v →
    (gate.holds v ↔ e.holds (fun i => v i))

theorem equality (p : Record.Plan) (x y : Nat) :
    Evidence p [] [] (.eq x y) ⟨x,y,View.identity⟩ := by
  intro v _ _ _
  simp [Gate.holds,Equation.holds,View.eval,View.identity]
  omega

theorem singleton {p gs pins x y z} {s : Summary} {op : Op} {i : Fin 3}
    (old : Conditional p gs pins (port x y z i) (s.has 64))
    (point : s.hull.lo = s.hull.hi) (hit : pivot x y z s.hull.lo op i = some e) :
    Evidence p gs pins (op.gate x y z) e := by
  intro v fit ok fixed
  have bound := (old v fit ok fixed).1
  exact pivot_iff hit (by unfold Interval.has at bound; omega)

-- With a unit factor the unequal run boundaries and the residue bit
-- both constrain the result. A repeated port tests its own midpoint.
#guard Id.run do
  let some e := pivot 0 1 2 1 .mul 1 | return false
  let a : Summary := ⟨⟨0,130⟩,[⟨0,2⟩,⟨64,66⟩,⟨128,130⟩],fun r => r = 2⟩
  let b : Summary := ⟨⟨0,130⟩,[⟨0,66⟩,⟨128,129⟩],fun _ => True⟩
  letI : DecidablePred a.residues := fun i => inferInstanceAs (Decidable (i = 2))
  letI : DecidablePred b.residues := fun _ => isTrue trivial
  let (l,r) := link e a b
  let ends := fun s : Summary => s.spans.map (fun i => (i.lo,i.hi))
  return ends l == [(2,2),(66,66)] && ends r == ends l &&
    ends (link ⟨0,0,⟨true,132⟩⟩ a a).1 == [(66,66)] &&
    (fixed ⟨true,131⟩ a).spans.isEmpty && (fixed ⟨true,-4⟩ a).spans.isEmpty &&
    (fixed ⟨false,1⟩ a).spans.isEmpty && ends (fixed View.identity a) == ends a

#print axioms mask_iff
#print axioms through_iff
#print axioms through_comp
#print axioms span_iff
#print axioms runs_ordered
#print axioms image_iff
#print axioms common_iff
#print axioms inverse_iff
#print axioms identity_iff
#print axioms ready
#print axioms fixed_iff
#print axioms link_iff
#print axioms unchanged
#print axioms pivot_iff
#print axioms equality
#print axioms singleton

end No.Separator.UnitEdge
namespace No.Separator
open UnitEdge ProjectionMeet

theorem Conditional.link {p gs hs ts xs ys zs gate} {e : AffineView.Equation}
    {a b : Summary} [DecidablePred a.residues] [DecidablePred b.residues]
    (left : Ordered a.spans) (right : Ordered b.spans) (same : e.x = e.y → a = b)
    (edge : Evidence p gs xs gate e)
    (l : Conditional p hs ys e.x (a.has 64)) (r : Conditional p ts zs e.y (b.has 64)) :
    Conditional p (gate :: gs ++ hs ++ ts) (xs ++ ys ++ zs) e.x ((link e a b).1.has 64) ∧
    Conditional p (gate :: gs ++ hs ++ ts) (xs ++ ys ++ zs) e.y ((link e a b).2.has 64) := by
  have both {v} (fit : Fits p v) (ok : Accept (gate :: gs ++ hs ++ ts) v)
      (fixed : Pinned (xs ++ ys ++ zs) v) :
      (UnitEdge.link e a b).1.has 64 (v e.x) ∧ (UnitEdge.link e a b).2.has 64 (v e.y) := by
    have eq := (edge v fit (fun g h => ok g (by simp [h]))
      (fun q h => fixed q (by simp [h]))).mp (ok gate (by simp))
    have pair : Pair e a b (v e.x) (v e.y) :=
      ⟨l.reuse (by intro g h; simp [h]) (by simp) v fit ok fixed,
        r.reuse (by intro g h; simp [h]) (by simp) v fit ok fixed,
        eq,congrArg v⟩
    have laws := link_iff e left right same (v e.x) (v e.y)
    exact ⟨laws.1.mpr ⟨_,pair⟩,laws.2.mpr ⟨_,pair⟩⟩
  exact ⟨fun _ f o t => (both f o t).1,fun _ f o t => (both f o t).2⟩

#print axioms Conditional.link
end No.Separator
