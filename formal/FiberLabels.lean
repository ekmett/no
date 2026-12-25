import QuadraticOrigin
import Fiber
import ZeroProbe

/- Keep the signed difference and an interval for the constant term
   at one original input. The two completions agree on the marked
   fields. Nothing is assumed about the remaining input. -/
namespace No.Fiber
open AffineView (Assignment View Domain)
open RankedRuns (Span Normal values)
open Separator (Producer Operation)
open DirectedBounds (signed holds)
open ZeroProbe (Index Satisfies)

structure Label where
  slope : Delta
  offset : Domain

def Label.apply (limit : Nat) (op : Operation) (l r : Label) : Option Label := do
  let p ← Delta.apply limit (signed op) l.slope r.slope
  let d := ScalarBounds.image (signed op) false l.offset r.offset
  guard (DirectedBounds.fits limit d)
  return ⟨p,d⟩

def Label.valid (l : Label) (v : Assignment) (x y a b : Int) :=
  x - y = l.slope.eval v * (a - b) ∧
    l.offset.allows (x - l.slope.eval v * a)

def Label.factor (l : Label) (v : Assignment) (x y : Int) :=
  x = y ∧ l.slope.eval v = x ∧ l.offset.allows x

variable {l r d : Label} {v w : Assignment} {x y t u a b : Int} {limit : Nat}

private theorem transfer {d : Domain} {x y : Int} (h : d.allows x) (eq : y = x) : d.allows y :=
  eq ▸ h

theorem apply_ok {op} (hit : Label.apply limit op l r = some d)
    (left : if op = .mul then l.factor v x y else l.valid v x y a b)
    (right : r.valid v t u a b) :
    d.valid v ((signed op).eval x t) ((signed op).eval y u) a b := by
  obtain ⟨p,got,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have value := Delta.apply_ok got v
  obtain ⟨diff,off⟩ := right
  cases op with
  | add | sub =>
    rw [if_neg (by decide)] at left
    obtain ⟨dl,ol⟩ := left
    simp only [Label.valid,value]
    constructor
    · simp only [signed,SignedText.Op.eval] at *; grind
    · apply transfer (ScalarBounds.image_ok _ false ol off (by simp))
      simp only [signed,SignedText.Op.eval]
      grind
  | mul =>
    rw [if_pos rfl] at left
    obtain ⟨same,scale,on⟩ := left
    simp only [Label.valid,value,signed,SignedText.Op.eval,scale]
    constructor
    · grind
    · apply transfer (ScalarBounds.image_ok .mul false on off (by simp))
      simp only [SignedText.Op.eval]
      grind

-- A known producer may be centered away from zero. First bound its
-- polynomial in the physical coordinate, including the discriminant
-- endpoint. A second evaluation at the lower endpoint can recover
-- correlations lost between x and (a*x+b).
private def point (x : Int) : Domain := ⟨some x,some x,[]⟩

private theorem point_ok (x : Int) : (point x).allows x := by simp [point,Domain.allows]

private def multiplierRange (d : Domain) (a b : Int) :=
  let factor := if a = 0 then point b else
    ScalarBounds.image .add false (ScalarBounds.image .mul false d (point a)) (point b)
  let box := ScalarBounds.image .mul false d factor
  if 0 < a then
    let floor := -(b*b / (4*a))
    {box with low := some (max floor (box.low.getD floor))}
  else if a < 0 then
    let top := b*b / (4*(-a))
    {box with high := some (min top (box.high.getD top))}
  else box

private theorem range_ok {d : Domain} {x : Int} (inBand : d.allows x) (a b : Int) :
    (multiplierRange d a b).allows (QuadraticBounds.term a b x) := by
  let factor := if a = 0 then point b else
    ScalarBounds.image .add false (ScalarBounds.image .mul false d (point a)) (point b)
  have known : factor.allows (x*a+b) := by
    unfold factor
    split
    · next zero => simpa [zero] using point_ok b
    · exact ScalarBounds.image_ok .add false
        (ScalarBounds.image_ok .mul false inBand (point_ok a) (by simp)) (point_ok b) (by simp)
  let box := ScalarBounds.image .mul false d factor
  have valid : box.allows (QuadraticBounds.term a b x) := by
    rw [show QuadraticBounds.term a b x = x*(x*a+b) by unfold QuadraticBounds.term; grind]
    exact ScalarBounds.image_ok .mul false inBand known (by simp)
  change (if 0 < a then _ else if a < 0 then _ else box).allows _
  split
  · next pos =>
    have floor := QuadraticBounds.lower pos b x
    refine ⟨?_,valid.2⟩
    have lo := valid.1
    cases h : box.low <;> simp [h,box,factor] at lo ⊢ <;> omega
  · split
    · next neg =>
      have top := QuadraticBounds.lower (a:=-a) (by omega) (-b) x
      rw [QuadraticBounds.negative,Int.neg_mul_neg] at top
      refine ⟨valid.1,?_,valid.2.2⟩
      have hi := valid.2.1
      cases h : box.high <;> simp [h,box,factor] at hi ⊢ <;> omega
    · exact valid

private def rawImage (d : Domain) (p : SpanRows.Poly) :=
  ScalarBounds.image .add false (multiplierRange d p.y p.x) (point p.bias)

private theorem rawImage_ok {d : Domain} {x : Int} (hx : d.allows x) (p) :
    (rawImage d p).allows (SpanCheck.eval p x) := by
  rw [SpanCheck.eval,Int.add_comm]
  exact ScalarBounds.image_ok .add false (range_ok hx p.y p.x) (point_ok p.bias) (by simp)

def image (limit : Nat) (d : Domain) (p : SpanRows.Poly) :=
  let raw := rawImage d p
  match d.low,d.high with
  | some lo,some hi =>
    if p.y = 0 ∨ lo = 0 ∨ (hi-lo).natAbs > limit then raw else
    let localForm := QuadraticOrigin.shift lo p
    if ZeroProbe.fits limit localForm then
      ScalarBounds.meet raw (rawImage ⟨some 0,some (hi-lo),[]⟩ localForm)
    else raw
  | _,_ => raw

theorem image_ok {d : Domain} {x : Int} (hx : d.allows x) (limit p) :
    (image limit d p).allows (SpanCheck.eval p x) := by
  have raw := rawImage_ok hx p
  simp only [image]
  split
  · next lo hi first last =>
    split
    · exact raw
    split
    · have lower := hx.1 lo first
      have upper := hx.2.1 hi last
      have offset : Domain.allows ⟨some 0,some (hi-lo),[]⟩ (x-lo) := by
        simp [Domain.allows]
        omega
      exact ScalarBounds.meet_ok raw
        (by simpa only [QuadraticOrigin.shifted] using rawImage_ok offset (QuadraticOrigin.shift lo p))
    · exact raw
  · exact raw

structure Local where
  owner : Nat
  form : QuadraticOrigin.Form

structure Chart where
  pivot : Nat
  seed : View
  view : View

structure Data where
  index : Index
  marked : Nat → Bool
  chart : Nat → Option Chart
  runs : Nat → Option (List Span)
  pivots : Array Nat
  producers : Nat → Option Local
  -- Measure the input's offset from this origin. All slot and rank
  -- identities stay in their original coordinates.
  center : Int

structure Pair (s : Data) (v w : Assignment) : Prop where
  first : Satisfies s.index.source v
  second : Satisfies s.index.source w
  agree : ∀ i, s.marked i = true → v i = w i
  projected : ∀ i c, s.chart i = some c →
    ∃ t, v c.pivot = c.seed.eval t ∧ v i = c.view.eval t
  produced : ∀ i slot j rs, s.producers i = some slot → s.pivots[slot.owner]? = some j →
    s.runs j = some rs → slot.form.read (v j) = v i
  covered : ∀ i rs, s.runs i = some rs → Normal rs ∧ v i ∈ values rs

def Data.fixed (s : Data) (i : Nat) :=
  s.marked i || s.index.source.literals[i]?.isSome

def Data.rawScale (s : Data) (i : Nat) : Option Label := do
  if let some k := s.index.source.literals[i]? then
    return ⟨.literal k,⟨some k,some k,[]⟩⟩
  else
    guard (s.marked i)
    let c ← s.chart i
    let rs ← s.runs c.pivot
    let d ← DirectedBounds.window rs
    let f := c.view.comp c.seed.inverse
    return ⟨multiplier c.pivot c.seed c.view,d.pull f.inverse⟩

-- Owner ordinals index the original producer table, even after
-- restriction has removed some axes. Require a live range for that
-- same physical pivot. A surviving ordinal alone cannot justify it.
def Data.produced (s : Data) (i : Nat) : Option Label := do
  guard (s.marked i)
  let src ← s.producers i
  let j ← s.pivots[src.owner]?
  let rs ← s.runs j
  let raw := src.form.raw
  guard (ZeroProbe.fits s.index.source.limit raw)
  let span ← DirectedBounds.window rs
  return ⟨Delta.ofPoly j raw,image s.index.source.limit span raw⟩

def Data.scale (s : Data) (i : Nat) :=
  (s.rawScale i <|> s.produced i).filter fun m => DirectedBounds.fits s.index.source.limit m.offset

variable {s : Data} {i : Nat}

theorem rawScale_ok (ok : Pair s v w) (hit : s.rawScale i = some l) :
    l.factor v (v i) (w i) := by
  unfold Data.rawScale at hit
  split at hit
  · next k pin =>
    cases hit
    simp [Label.factor,Delta.eval,ok.first.pins _ _ pin,ok.second.pins _ _ pin,Domain.allows]
  · obtain ⟨_,checked,rest⟩ := Option.bind_eq_some_iff.mp hit
    have marked : s.marked i = true := by simpa [guard] using checked
    obtain ⟨c,projected,next⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rs,legal,last⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨d,found,done⟩ := Option.bind_eq_some_iff.mp last
    cases done
    obtain ⟨t,pivot,observed⟩ := ok.projected _ _ projected
    obtain ⟨normal,inside⟩ := ok.covered _ _ legal
    refine ⟨ok.agree _ marked,(multiplier_ok pivot).trans observed.symm,?_⟩
    have rel : (c.view.comp c.seed.inverse).eval (v c.pivot) = v i := by
      rw [pivot,View.comp_eval,View.cancel,observed]
    rw [Domain.transport,←rel,View.cancel]
    exact DirectedBounds.window_ok normal inside found

theorem produced_ok (ok : Pair s v w) (hit : s.produced i = some l) :
    l.factor v (v i) (w i) := by
  simp only [Data.produced,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,checked,src,atSlot,j,axis,rs,legal,_,_,d,win,done⟩ := hit
  cases done
  have marked : s.marked i = true := by simpa [guard] using checked
  have same := ok.produced _ _ _ _ atSlot axis legal
  obtain ⟨normal,inside⟩ := ok.covered _ _ legal
  have eq : SpanCheck.eval src.form.raw (v j) = v i := (QuadraticOrigin.raw_eval ..).trans same
  exact ⟨ok.agree _ marked,(Delta.ofPoly_ok ..).trans eq,
    eq ▸ image_ok (DirectedBounds.window_ok normal inside win) _ _⟩

theorem scale_ok (ok : Pair s v w) (hit : s.scale i = some l) :
    l.factor v (v i) (w i) := by
  have seen := (Option.filter_eq_some_iff.mp hit).1
  cases h : s.rawScale i with
  | some z => exact rawScale_ok ok (by simpa [h] using seen)
  | none => exact produced_ok ok (by simpa [h] using seen)

abbrev Labels := Std.HashMap Nat Label

def Data.read (s : Data) (cells : Labels) (i : Nat) :=
  if s.fixed i then (s.scale i).map (fun m => {m with slope := .literal 0})
  else cells[i]?

def Good (s : Data) (v w : Assignment) (input : Nat) (cells : Labels) :=
  ∀ (i : Nat) (p : Label), cells[i]? = some p → p.valid v (v i) (w i) (v input - s.center) (w input - s.center)

variable {cells : Labels} {input : Nat}

theorem read_ok (ok : Pair s v w) (good : Good s v w input cells) (hit : s.read cells i = some l) :
    l.valid v (v i) (w i) (v input - s.center) (w input - s.center) := by
  unfold Data.read at hit
  split at hit
  · obtain ⟨m,has,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨same,_,atValue⟩ := scale_ok ok has
    simp [Label.valid,Delta.eval,←same,atValue]
  · exact good _ _ hit

-- Reverse additions and subtractions by choosing a different
-- destination. A product can only propagate forward through an
-- independently known multiplier on the first operand.
def Delta.separate (l r : Delta) :=
  l.root.isSome && r.root.isSome && l.root != r.root

-- When all three terms are available, keep contributions from the
-- same pivot on the same side of an additive equation.
private inductive Direction where
  | left | right | output

private def direction : Option Label → Option Label → Option Label → Direction
  | none,_,_ => .left
  | _,none,_ => .right
  | some l,some r,some z =>
    if l.slope.separate r.slope then
      if !(l.slope.separate z.slope) then .right
      else if !(r.slope.separate z.slope) then .left else .output
    else .output
  | _,_,_ => .output

def Data.orient (s : Data) (cells : Labels) (e : Producer) : Producer :=
  if e.op = .mul then
    if s.fixed e.x then e else ⟨.mul,e.y,e.x,e.z⟩
  else
    let read := s.read cells
    match direction (read e.x) (read e.y) (read e.z) with
    | .left => if e.op = .add then ⟨.sub,e.z,e.y,e.x⟩ else ⟨.add,e.y,e.z,e.x⟩
    | .right => if e.op = .add then ⟨.sub,e.z,e.x,e.y⟩ else ⟨.sub,e.x,e.z,e.y⟩
    | .output => e

theorem orient_ok {e} (held : holds v e) : holds v (s.orient cells e) := by
  cases op : e.op <;> simp [Data.orient,op]
  all_goals repeat' split
  all_goals simp [holds,signed,op,SignedText.Op.eval] at held ⊢ <;> first | omega | grind

private def Data.first (s : Data) (cells : Labels) (e : Producer) :=
  if e.op = .mul then s.scale e.x else s.read cells e.x

def Data.derive (s : Data) (cells : Labels) (e : Producer) : Option (Nat × Label) := do
  let f := s.orient cells e
  let a ← s.first cells f
  let b ← s.read cells f.y
  let d ← Label.apply s.index.source.limit f.op a b
  return (f.z,d)

theorem derive_ok {e} (ok : Pair s v w) (good : Good s v w input cells)
    (left : holds v e) (right : holds w e)
    (hit : s.derive cells e = some (i,l)) :
    l.valid v (v i) (w i) (v input - s.center) (w input - s.center) := by
  let f := s.orient cells e
  have first : (signed f.op).eval (v f.x) (v f.y) = v f.z := orient_ok left
  have second : (signed f.op).eval (w f.x) (w f.y) = w f.z := orient_ok right
  simp only [Data.derive] at hit
  obtain ⟨a,read,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨b,seen,last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨label,computed,done⟩ := Option.bind_eq_some_iff.mp last
  cases done
  change l.valid v (v f.z) (w f.z) (v input - s.center) (w input - s.center)
  rw [← first,← second]
  apply apply_ok computed _ (read_ok ok good seen)
  unfold Data.first at read
  split
  · next eq => exact scale_ok ok (by simpa [eq] using read)
  · next eq => exact read_ok ok good (by simpa [eq] using read)

#print axioms image_ok
#print axioms produced_ok
#print axioms derive_ok
end No.Fiber
