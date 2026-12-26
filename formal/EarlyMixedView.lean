import EarlyView
import EarlyComplete
import MaskedView

/- Joint view at fixed public weights. Rows and queries are over F.
   The composition, its independent mask and all mixing weights live
   in E. We expose the entire mixed evaluation vector, the queried
   rows and the mask only at the two signs of each query. -/
namespace No.EarlyMixedView
open EarlyGeometry EarlyRows EarlyMasked
open EarlyView (Coins Data)
open Polynomial
variable {F E A : Type} [Lean.Grind.Field F] [Lean.Grind.Field E]

-- Only the action on the image of the base field matters.
structure Inclusion (F E : Type) [Lean.Grind.Field F] [Lean.Grind.Field E] where
  up : F → E
  down : E → F
  left : ∀ x, down (up x) = x
  add : ∀ x y, up (x+y) = up x + up y
  mul : ∀ x y, up (x*y) = up x * up y

def identity (F : Type) [Lean.Grind.Field F] : Inclusion F F :=
  ⟨id,id,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

-- Canonical inclusion into any field carrying a Goldilocks encoding.
-- Off the embedded points the inverse is irrelevant.
noncomputable def gold (e : Air.Encoding E Goldilocks.p) :
    Inclusion Goldilocks.F E := by
  classical
  let f := fun a => e.cast (PrimeField.val Goldilocks.modulus a)
  have cast (n : Nat) : f (Goldilocks.encoding.cast n) = e.cast n := by
    unfold f
    exact (e.eq _ _).mpr (Nat.mod_mod ..)
  have recover (a b : Goldilocks.F) (eq : f a = f b) : a = b := by
    have same := (e.eq _ _).mp eq
    exact (PrimeField.cast_val Goldilocks.modulus a).symm.trans
      (((Goldilocks.encoding.eq _ _).mpr same).trans (PrimeField.cast_val Goldilocks.modulus b))
  refine ⟨f,fun y => if h : ∃ x, f x = y then h.choose else 0,?_,?_,?_⟩
  · intro x
    have h : ∃ z, f z = f x := ⟨x,rfl⟩
    simp only [dif_pos h]
    exact recover _ _ h.choose_spec
  · intro x y
    obtain ⟨a,ha⟩ : ∃ a, Goldilocks.encoding.cast a = x := ⟨_,PrimeField.cast_val _ x⟩
    obtain ⟨b,hb⟩ : ∃ b, Goldilocks.encoding.cast b = y := ⟨_,PrimeField.cast_val _ y⟩
    rw [← ha,← hb,← Goldilocks.encoding.add,cast,cast,cast,e.add]
  · intro x y
    obtain ⟨a,ha⟩ : ∃ a, Goldilocks.encoding.cast a = x := ⟨_,PrimeField.cast_val _ x⟩
    obtain ⟨b,hb⟩ : ∃ b, Goldilocks.encoding.cast b = y := ⟨_,PrimeField.cast_val _ y⟩
    rw [← ha,← hb,← Goldilocks.encoding.mul,cast,cast,cast,e.mul]

namespace Inclusion
variable (ι : Inclusion F E)

def column (p : F → F) (x : E) := ι.up (p (ι.down x))

private theorem extend {n : Nat} {p : F → F} (h : Degree n p) :
    ∃ q : E → E, Degree n q ∧ ∀ x, q (ι.up x) = ι.up (p x) := by
  induction h with
  | constant a => exact ⟨_,.constant (ι.up a),fun _ => rfl⟩
  | step a _ ih =>
    obtain ⟨q,hq,agree⟩ := ih
    refine ⟨_,.step (ι.up a) hq,?_⟩
    intro x
    rw [ι.add,ι.mul,agree]

theorem fit {xs : List F} {n : Nat} {p : F → F} (h : Composition.Fits xs n p) :
    Composition.Fits (xs.map ι.up) n (ι.column p) := by
  obtain ⟨a,deg,eq⟩ := h
  obtain ⟨q,d,agree⟩ := ι.extend deg
  refine ⟨q,d,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [agree,eq x hx,column,ι.left]

end Inclusion

structure Plan (F E A : Type) [Lean.Grind.Field F] [Lean.Grind.Field E] where
  e : Air.Encoding F Goldilocks.p
  ι : Inclusion F E
  s : Statement A
  r : Nat
  cols : List (Column A)
  rules : List (Rule A)
  weights : List E

namespace Plan
variable (p : Plan F E A)
abbrev w := width p.s.bytes p.r
abbrev n := 2^depth p.w
abbrev xs := (points p.e p.w).map p.ι.up
abbrev Rows (F A : Type) := List F × List (Column A → F)
abbrev Masks := MaskedView.Space p.n p.xs
abbrev Draws := Coins F A p.s.bytes p.r
abbrev Ask := (E → E) → EarlyView.Ask p.e p.s.bytes p.r A
abbrev R := EarlyMasked.residual p.e p.s (depth p.w) (h p.e p.w)

def weighted (t : F → Column A → F) :=
  let cols := EarlyAgreement.columnsFor p.n (g p.e p.w) p.R (fun i x => t x i)
    localOnly p.cols p.rules
  (cols.map p.ι.column).zip p.weights

theorem low (room : p.w < 2^30) (z : Data F A) (c : p.Draws)
    (valid : EarlyAgreement.Valid p.n (g p.e p.w) p.R
      (fun i x => EarlyView.read p.e p.s.bytes p.r z c x i)) :
    Composition.Fits p.xs (2*p.n-1)
      (Batch.sum (fun _ => 0) (p.weighted (EarlyView.read p.e p.s.bytes p.r z c))) := by
  apply HonestFri.mix_degree ⟨_,const _ 0,fun _ _ => rfl⟩
  intro v hv
  obtain ⟨⟨f,weight⟩,mem,rfl⟩ := List.mem_map.mp hv
  obtain ⟨col,hit,rfl⟩ := List.mem_map.mp (List.of_mem_zip mem).1
  have cap := (fits p.w).mpr room
  exact p.ι.fit (EarlyComplete.column_fits (roots p.e p.w cap) (domain p.e p.w cap)
    (perm p.e p.w cap) (EarlyMasked.bound p.e p.s _ _)
    (fun i => FFT.polynomial_degree ..) valid (fun _ _ _ => rfl) col hit)

-- Evaluate the actual local and rotated quotient tests from just
-- the current and adjacent rows. The weights are applied in E.
def payload (x : F) (u v : Column A → F) :=
  let tests := fun y => [y,x^p.n*y]
  let values := p.cols.flatMap (fun i => tests (u i)) ++ p.rules.flatMap fun j =>
    let q := p.R j x u v / (x^p.n-1)
    if localOnly j then [q] else tests q
  ((values.map p.ι.up).zip p.weights).foldl (fun a b => a+b.2*b.1) 0

omit [Lean.Grind.Field F] in
private theorem at_point (x : E) (base : Batch.Col E)
    (vs : List (Batch.Col E)) (ws : List E) :
    Batch.sum base (vs.zip ws) x =
      ((vs.map (· x)).zip ws).foldl (fun a b => a+b.2*b.1) (base x) := by
  induction vs generalizing ws base with
  | nil => rfl
  | cons v vs ih =>
    cases ws with
    | nil => rfl
    | cons a ws => exact ih (Batch.mix base v a) ws

theorem payload_eq (t : F → Column A → F) (x : F) :
    p.payload x (t x) (t (g p.e p.w*x)) =
      Batch.sum (fun _ => 0) (p.weighted t) (p.ι.up x) := by
  unfold weighted payload
  dsimp only
  rw [at_point]
  simp only [EarlyAgreement.columnsFor,List.map_append,List.map_flatMap,List.map_map,
    Function.comp_def,Inclusion.column,p.ι.left,EarlyAgreement.tests,
    EarlyAgreement.quotient,EarlyAgreement.eval,List.map_cons,List.map_nil]
  congr 4
  funext j
  split <;> rfl

-- Consume readings in groups of four. Only M(x) and M(-x) are exposed.
def recover (V : E → E) : List F → List (Column A → F) → List E
  | x::y::_::_::xs, u::v::w::t::rest =>
    (V (p.ι.up x) - p.payload x u w) :: (V (p.ι.up y) - p.payload y v t) ::
      recover V xs rest
  | _, _ => []

def opened (M : E → E) : List F → List E
  | x::y::_::_::xs => M (p.ι.up x) :: M (p.ι.up y) :: opened M xs
  | _ => []

variable [DecidableEq E]

-- A degree below 2n is uniquely determined on the embedded coset of
-- size 4n. Thus observing V on that domain also determines its entire
-- polynomial, including any subsequent deterministic evaluation.
omit [DecidableEq E] in
theorem unique (room : p.w < 2^30) {a b : E → E}
    (da : Degree (2*p.n-1) a) (db : Degree (2*p.n-1) b)
    (eq : ∀ x ∈ p.xs, a x = b x) : a = b := by
  have dom := domain p.e p.w ((fits p.w).mpr room)
  have sep : p.xs.Nodup := List.pairwise_map.mpr (dom.distinct.imp (by
    intro i j ne h
    have same := congrArg p.ι.down h
    rw [p.ι.left,p.ι.left] at same
    exact ne same))
  have len : p.xs.length = 4*p.n := by rw [xs,List.length_map]; exact dom.length
  have enough : 2*p.n-1 < p.xs.length := by
    have pos : 0 < p.n := Nat.two_pow_pos _
    omega
  have diff := (da.sub db).zeros _ sep enough (fun x hx => by rw [eq x hx]; grind)
  funext x
  have := diff x
  grind

theorem polynomial (room : p.w < 2^30) (z : Data F A) (c : p.Draws) (M : p.Masks)
    (valid : EarlyAgreement.Valid p.n (g p.e p.w) p.R
      (fun i x => EarlyView.read p.e p.s.bytes p.r z c x i)) :
    let V := MaskedView.mix p.xs M.val (p.weighted (EarlyView.read p.e p.s.bytes p.r z c))
    ∃ q : E → E, Degree (2*p.n-1) q ∧ (∀ x ∈ p.xs, q x = V x) ∧
      ∀ q', Degree (2*p.n-1) q' → (∀ x ∈ p.xs, q' x = V x) → q' = q := by
  intro V
  obtain ⟨q,d,h⟩ := M.property.1.add (p.low room z c valid)
  have agrees (x : E) (hx : x ∈ p.xs) : q x = V x := by
    rw [h x hx]
    unfold V
    rw [MaskedView.mix,if_pos hx,MaskedMix.sum_eq M.val]
  exact ⟨q,d,agrees,fun _ d' h' => p.unique room d' d (fun x hx => (h' x hx).trans (agrees x hx).symm)⟩

private theorem recovered (M : E → E) (t : F → Column A → F)
    (qs : List (EarlyView.Query p.e p.s.bytes p.r)) :
    let V := MaskedView.mix p.xs M (p.weighted t)
    let xs := qs.flatMap (fun q => EarlyView.sites p.e p.s.bytes p.r q.val)
    p.recover V xs (xs.map t) = p.opened M xs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    dsimp only at ih ⊢
    have left : p.ι.up q.val ∈ p.xs :=
      List.mem_map.mpr ⟨_,List.mem_append_left _ q.property,rfl⟩
    have right : p.ι.up (-q.val) ∈ p.xs :=
      List.mem_map.mpr ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,q.property,rfl⟩),rfl⟩
    simp only [List.flatMap_cons,EarlyView.sites,List.cons_append,List.nil_append,
      List.map_cons,recover,opened] at ih ⊢
    rw [ih,show -(g p.e p.w*q.val) = g p.e p.w*(-q.val) by grind,payload_eq,payload_eq]
    simp only [MaskedView.mix,if_pos left,if_pos right]
    rw [MaskedMix.sum_eq M]
    simp only [show ∀ a b : E, a+b-b = a by intro a b; grind]

omit [DecidableEq E] in
private theorem grouped (ask : EarlyView.Ask p.e p.s.bytes p.r A) (t : F → Column A → F)
    (steps : Nat) : ∃ qs : List (EarlyView.Query p.e p.s.bytes p.r),
    EarlyView.branch p.e p.s.bytes p.r ask t steps =
      qs.flatMap (fun q => EarlyView.sites p.e p.s.bytes p.r q.val) := by
  induction steps with
  | zero => exact ⟨[],rfl⟩
  | succ steps ih =>
    obtain ⟨qs,eq⟩ := ih
    rw [EarlyView.branch,eq]
    split
    · exact ⟨qs,List.append_nil _⟩
    · rename_i x _
      exact ⟨qs ++ [x],by simp⟩

abbrev View (F E A : Type) := (E → E) × Rows F A × List E

def actual (ask : p.Ask) (steps : Nat) (z : Data F A) (c : p.Draws) (M : p.Masks) :
    View F E A :=
  let t := EarlyView.read p.e p.s.bytes p.r z c
  let V := MaskedView.mix p.xs M.val (p.weighted t)
  let obs := EarlyView.view p.e p.s.bytes p.r (ask V) steps z c
  (V,obs,p.opened M.val obs.1)

def release (V : E → E) (obs : Rows F A) : View F E A :=
  (V,obs,p.recover V obs.1 obs.2)

def simulate (ask : p.Ask) (steps : Nat) (V : p.Masks) (c : p.Draws) :=
  p.release V.val (EarlyView.simulate p.e p.s.bytes p.r (ask V.val) steps c)

private theorem actual_eq (ask : p.Ask) (steps : Nat) (z : Data F A)
    (c : p.Draws) (M : p.Masks) :
    p.actual ask steps z c M =
      let V := MaskedView.mix p.xs M.val (p.weighted (EarlyView.read p.e p.s.bytes p.r z c))
      p.release V (EarlyView.view p.e p.s.bytes p.r (ask V) steps z c) := by
  let t := EarlyView.read p.e p.s.bytes p.r z c
  let V := MaskedView.mix p.xs M.val (p.weighted t)
  obtain ⟨qs,eq⟩ := p.grouped (ask V) t steps
  unfold actual release EarlyView.view
  dsimp only
  rw [eq,p.recovered M.val t qs]

private theorem groups {X Y : Type} (xs : List X) (a b : X → List Y)
    (eq : ∀ x, (a x).Perm (b x)) : (xs.flatMap a).Perm (xs.flatMap b) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (eq x).append ih

-- The observer can select a query from the mixed word V and previous
-- rows. All earlier mask answers are computable from this information.
theorem uniform (room : p.w < 2^30) (z : Data F A)
    (valid : ∀ c : p.Draws, EarlyAgreement.Valid p.n (g p.e p.w) p.R
      (fun i x => EarlyView.read p.e p.s.bytes p.r z c x i))
    (ask : p.Ask) (steps : Nat) (budget : 4*steps ≤ p.r)
    (coins : List p.Draws) (once : coins.Nodup) (full : ∀ c, c ∈ coins)
    (masks : List p.Masks) (unique : masks.Nodup) (all : ∀ M, M ∈ masks) :
    (coins.flatMap fun c => masks.map (p.actual ask steps z c)).Perm
      (masks.flatMap fun V => coins.map (p.simulate ask steps V)) := by
  let middle := fun c V =>
    p.release V (EarlyView.view p.e p.s.bytes p.r (ask V) steps z c)
  apply List.Perm.trans (l₂:=coins.flatMap fun c => masks.map (fun V => middle c V.val))
  · apply groups
    intro c
    have perm := (MaskedView.translation (p.low room z c (valid c)) masks unique all).map
      (middle c)
    rw [show p.actual ask steps z c =
      (fun M : p.Masks => middle c (MaskedView.mix p.xs M.val
        (p.weighted (EarlyView.read p.e p.s.bytes p.r z c)))) from
      funext (p.actual_eq ask steps z c)]
    simpa only [List.map_map,Function.comp_def] using perm
  apply (MaskedView.swap coins masks (fun c V => middle c V.val)).trans
  apply groups
  intro V
  have perm := (EarlyView.uniform p.e p.s.bytes p.r (ask V.val) room steps budget z
    coins once full).map (p.release V.val)
  simpa only [List.map_map,Function.comp_def,middle,simulate] using perm

-- For a true batch of responses, choose a witness independent of both
-- random tapes. Every row filling obeys the same public constraints.
open PrimeField (Modulus Residue encoding)
theorem honest512 (room : p.w < 2^30) (limit : p.s.bytes ≤ 2^20)
    (Q : Modulus) (cs : A → List (Residue Q)) (ys : A → Residue Q)
    (shape : p.s = statement p.s.bytes Q cs ys)
    (size : Q.q < 2^254) (len : ∀ a, (cs a).length = p.s.bytes)
    (b : Encoding.Bytes) (length : b.length = p.s.bytes)
    (ok : ∀ a, WireOpening.linear (encoding Q).cast (cs a) b = ys a)
    (ask : p.Ask) (steps : Nat) (count : steps ≤ 512) (enough : 2048 ≤ p.r)
    (coins : List p.Draws) (once : coins.Nodup) (full : ∀ c, c ∈ coins)
    (masks : List p.Masks) (unique : masks.Nodup) (all : ∀ M, M ∈ masks) :
    ∃ z : Data F A, (∀ c : p.Draws,
        (∀ j, (fun x => EarlyView.read p.e p.s.bytes p.r z c x (.bit j)) =
          EarlyMasked.first p.e (depth p.w) (h p.e p.w) b
            (fun i j => EarlyView.pad p.s.bytes p.r c i (.bit j)) j) ∧
        EarlyAgreement.Valid p.n (g p.e p.w) p.R
          (fun i x => EarlyView.read p.e p.s.bytes p.r z c x i)) ∧
      (coins.flatMap fun c => masks.map (p.actual ask steps z c)).Perm
        (masks.flatMap fun V => coins.map (p.simulate ask steps V)) := by
  obtain ⟨z,good,_⟩ := EarlyView.honest512 p.e p.s.bytes p.r (fun _ _ => none) limit room
    Q cs ys size len b length ok steps count enough coins once full
  have valid (c : p.Draws) : EarlyAgreement.Valid p.n (g p.e p.w) p.R
      (fun i x => EarlyView.read p.e p.s.bytes p.r z c x i) := by
    have v := (good c).2
    rw [← shape] at v
    exact v
  exact ⟨z,fun c => ⟨(good c).1,valid c⟩,
    p.uniform room z valid ask steps (by omega) coins once full masks unique all⟩
end Plan

-- A nonzero weight for the first trace column. Four row disclosures
-- give exactly two recovered mask values, preserving both signs.
#guard Id.run do
  let cast := Goldilocks.encoding.cast
  let p : Plan Goldilocks.F Goldilocks.F Unit :=
    ⟨Goldilocks.encoding,identity _,⟨1,3,fun _ _ => 0,fun _ => 0⟩,4,[.bit 0],[],[cast 3,0]⟩
  let x := EarlyGeometry.shift Goldilocks.encoding
  let xs := EarlyView.sites p.e p.s.bytes p.r x
  let observations := [1,2,30,40].map (fun i _ => cast i)
  return p.recover (fun _ => cast 99) xs observations == [cast 96,cast 93]

#print axioms gold
#print axioms Inclusion.fit
#print axioms Plan.low
#print axioms Plan.polynomial
#print axioms Plan.payload_eq
#print axioms Plan.uniform
#print axioms Plan.honest512
end No.EarlyMixedView
