import Goldilocks
import SplitReserve
import ReserveFactor
import FrameView

/- One fixed outside point and two disjoint public sample domains.
   The original schedule and all query locations are public. Only the
   arithmetic row observations are simulated here. -/
namespace No.ReserveView
open PaddingMask ScalarReserve SplitReserve
open PrimeField (Modulus Residue)
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
    (s : Schedule F) (b u scale : F) (xs : List F)

-- At every revealed point Z is nonzero. Map the D observations to
-- the actual R openings, leaving X unchanged.
def expose (v : View F) : View F :=
  ⟨v.outside,fun j => v.atOutside j / ReserveFactor.Z s u,
    v.samples.map fun (x,row,ds) => (x,row,fun j => ds j / ReserveFactor.Z s (scale*x))⟩

def observe (data : Schedule.Data F) (k : Seed F) (d : s.Coins) :=
  expose s u scale (view s b u scale xs data k d)

def simulate := observe s b u scale xs (fun _ _ => 0)

theorem polynomial (ok : Geometry s b u scale xs) (d : s.Coins) :
    ∃ R : Column → F → F, (∀ j, Polynomial.Degree (s.reserve.length-1) (R j)) ∧
      (∀ j x, noise s d j x = ReserveFactor.Z s x * R j x) ∧
      ∀ data k, let X := wires s data b k d
        observe s b u scale xs data k d =
          ⟨X u,fun j => R j u,xs.map fun x => (x,X x,fun j => R j (scale*x))⟩ := by
  have pos := List.length_pos_of_mem ok.hit
  let pick := fun j => ReserveFactor.factor s ok.valid pos d j
  let R := fun j => (pick j).choose
  have hits (j x) : noise s d j x = ReserveFactor.Z s x * R j x :=
    (pick j).choose_spec.2 x
  have back (x : F) (away : x^s.n ≠ 1) :
      (fun j => noise s d j x / ReserveFactor.Z s x) = fun j => R j x := by
    have nz := ReserveFactor.nonzero s ok.valid away
    funext j
    rw [hits]
    grind
  refine ⟨R,fun j => (pick j).choose_spec.1,hits,?_⟩
  intro data k X
  simp only [observe,expose,view,List.map_map,Function.comp_def,back u ok.away]
  congr 1
  apply List.map_congr_left
  intro x hx
  dsimp only
  rw [back _ (ok.shifted x hx).1]

-- Neither K nor D is needed to recover the prior AD reply. The
-- verifier subtracts Z(u)R(u) and the public affine offsets.
def recover (p : Rows) (cast : Nat → F) (v : View F) :=
  MaskedWire.recover s cast p u
    (subtract v.outside (fun j => ReserveFactor.Z s u * v.atOutside j))

theorem reply {p : Rows} {q : Nat} (e : Air.Encoding F q)
    (valid : s.Valid) (order : s.active.map s.selectors = MaskedWire.selectors p)
    (r : Rows.Witness p) :
    ∃ data, ∀ b u scale xs, Geometry s b u scale xs → ∀ k d,
      recover s u p e.cast (observe s b u scale xs data k d) =
        MaskedWire.respond s r e.cast (seed s b k) u := by
  obtain ⟨data,eq⟩ := claims s e valid order r
  refine ⟨data,?_⟩
  intro b u scale xs ok k d
  obtain ⟨R,_,prod,obs⟩ := polynomial s b u scale xs ok d
  have atU : (fun j => ReserveFactor.Z s u * R j u) = fun j => noise s d j u :=
    funext fun j => (prod j u).symm
  rw [recover,obs]
  dsimp only
  rw [atU]
  let t := subtract (wires s data b k d u) (fun j => noise s d j u)
  let a := MaskedWire.respond s r e.cast (seed s b k) u
  have all := eq b k d u ok.away
  have x : Rows.claims e.cast p s.n s.active u a .x = t.x := congrFun all .x
  have y : Rows.claims e.cast p s.n s.active u a .y = t.y := congrFun all .y
  have z : Rows.claims e.cast p s.n s.active u a .z = t.z := congrFun all .z
  change MaskedWire.recover s e.cast p u t = a
  rw [MaskedWire.recover]
  dsimp only
  rw [← x,← y,← z]
  have cancel (v w : F) : v + w - v = w := by grind
  simp [Rows.claims,RetainedOpening.claims,Rows.query,WireOpening.Reply.get,cancel]

theorem uniform (ok : Geometry s b u scale xs) (data : Schedule.Data F)
    (ks : List (Seed F)) (ksOnce : ks.Nodup) (ksFull : ∀ k, k ∈ ks)
    (ds : List s.Coins) (dsOnce : ds.Nodup) (dsFull : ∀ d, d ∈ ds) :
    (ks.flatMap fun k => ds.map (observe s b u scale xs data k)).Perm
      (ks.flatMap fun k => ds.map (simulate s b u scale xs k)) := by
  have eq := (SplitReserve.uniform s b u scale xs ok data ks ksOnce ksFull ds dsOnce dsFull).map
    (expose s u scale)
  simpa only [List.map_flatMap,List.map_map,Function.comp_def,observe,
    simulate,SplitReserve.simulate] using eq

-- Exactly three independent scalar seeds, in X,Y,Z order.
def triple (ys : List F) : Seed F
  | .x => ys[0]?.getD 0
  | .y => ys[1]?.getD 0
  | .z => ys[2]?.getD 0

noncomputable section
set_option exponentiation.threshold 520
variable (Q : Modulus)

def seeds := (LateMask.ideal Q 3).map triple

theorem exact_seeds : (seeds Q).Nodup ∧ ∀ k, k ∈ seeds Q := by
  have mem (ys : List (Residue Q)) : ys ∈ LateMask.ideal Q 3 ↔ ys.length = 3 :=
    MaskSampler.mem_draws Q 3 _
  have back (ys : List (Residue Q)) (h : ys ∈ LateMask.ideal Q 3) :
      [triple ys .x,triple ys .y,triple ys .z] = ys := by
    have len := (mem ys).mp h
    rcases ys with _|⟨a,_|⟨b,_|⟨c,_|⟨d,rest⟩⟩⟩⟩ <;> simp at len <;> rfl
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show (LateMask.ideal Q 3).Nodup from MaskSampler.distinct_draws Q 3)
    intro ys zs hy hz diff eq
    apply diff
    have path := back ys hy
    rw [show triple ys = triple zs from eq,back zs hz] at path
    exact path.symm
  · intro k
    exact List.mem_map.mpr ⟨[k .x,k .y,k .z],(mem _).mpr rfl,by funext j; cases j <;> rfl⟩

variable {Q} (s : Schedule (Residue Q)) (b u scale : Residue Q)
    (xs : List (Residue Q))

def population (data : Schedule.Data (Residue Q)) (raw : List (List LateMask.Coin)) :=
  FrameView.withMask (FrameView.reserves s s.reserve.length)
    (fun d k => observe s b u scale xs data k d) (raw.map (triple ∘ LateMask.reduce Q))

def reference :=
  (seeds Q).flatMap fun k =>
    (FrameView.reserves s s.reserve.length).map (simulate s b u scale xs k)

-- Preserve the reduction cost only for the three raw words. All late
-- free cells are sampled independently in the selected field.
theorem reduced (ok : Geometry s b u scale xs) (data : Schedule.Data (Residue Q))
    {raw : List (List LateMask.Coin)}
    (near : LateMask.Close 3 Q.q (raw.map (triple ∘ LateMask.reduce Q)) (seeds Q)) :
    LateMask.Close 3 Q.q (population s b u scale xs data raw) (reference s b u scale xs) := by
  let ds := FrameView.reserves s s.reserve.length
  have draw := FrameView.reserves_uniform s ok.valid rfl
  have ks := exact_seeds Q
  have pass := uniform s b u scale xs ok data _ ks.1 ks.2 ds draw.1 draw.2
  let run := fun d k => observe s b u scale xs data k d
  exact FrameView.permute (FrameView.product near ds run)
    ((MaskedView.swap ds (seeds Q) run).trans pass)

theorem fixed (ok : Geometry s b u scale xs) (data : Schedule.Data (Residue Q)) :
    let real := population s b u scale xs data (LateMask.raw 3)
    let sim := reference s b u scale xs
    LateMask.Close 3 Q.q real sim ∧ LateMask.Close 3 Q.q sim real := by
  have near := (LateMask.bound Q 3).map triple
  rw [LateMask.actual,List.map_map] at near
  have h := reduced s b u scale xs ok data near
  exact ⟨h,h.symm⟩

def input (head : Encoding.Bytes) : LateMask.Input :=
  fun bs => head ++ bs.flatMap fun i => Encoding.little 64 i.val

theorem length (head : Encoding.Bytes) {bs : List LateMask.Coin} (len : bs.length = 3) :
    (input head bs).length = head.length + 192 := by
  simp [input,List.length_flatMap,Encoding.little_length,List.map_const',len]

theorem selected (sel : NativeProjection.Selection) (s : Schedule (Residue sel.field))
    (b u scale : Residue sel.field) (xs : List (Residue sel.field))
    (ok : Geometry s b u scale xs) (data : Schedule.Data (Residue sel.field))
    (head : Encoding.Bytes) {copies : Nat} {worlds : LateMask.Worlds}
    (selector : LateMask.Joint 3 copies (input head) worlds) :
    let raw := LateMask.branch 3 (input head) worlds (some sel)
    let real := population s b u scale xs data raw
    let sim := reference s b u scale xs
    LateMask.Close 3 sel.field.q real sim ∧ LateMask.Close 3 sel.field.q sim real := by
  obtain ⟨_,near,_⟩ := LateMask.selected selector sel triple
  rw [List.map_map] at near
  have h := reduced s b u scale xs ok data near
  exact ⟨h,h.symm⟩
end

-- Two signed samples at ±5, shifted to ±15. Only the outside
-- observation at 11 contains both a row and its own mask value.
#guard Id.run do
  let w := Goldilocks.radix 2
  let s : Schedule Goldilocks.F :=
    ⟨[1],(List.range 7).map (fun i => w^(i+1)),[],fun _ => (0,0),[],[11,5,-5]⟩
  let data : Schedule.Data Goldilocks.F := fun _ _ => 29
  let k : Seed Goldilocks.F := fun _ => 17
  let d : s.Coins := fun i => i.2.val + 2
  let project := fun v : View Goldilocks.F =>
    (v.outside.x,v.atOutside .x,v.samples.map fun a => (a.1,a.2.1.x,a.2.2 .x))
  let v := observe s w 11 3 [5,-5] data k d
  let sim := simulate s w 11 3 [5,-5] (change s w 11 data k) (move s w 11 3 [5,-5] data d)
  return s.n == 8 && project v == project sim &&
    project v != project (simulate s w 11 3 [5,-5] k d) &&
    v.outside.x - ReserveFactor.Z s 11 * v.atOutside .x ==
      (s.extend data (seed s w k) 11).x

#print axioms polynomial
#print axioms reply
#print axioms uniform
#print axioms exact_seeds
#print axioms fixed
#print axioms selected
end No.ReserveView
