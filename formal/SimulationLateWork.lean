import SimulationTransform
import SimulationLate
import GoldSizes

/- Logical work in the late view given the public geometry, the
   selectors and access to the sampled tape. Count array cells, fold
   steps and weighted columns. These counts give no machine cost for
   arithmetic within a cell, exponentiation, list allocation, addressing
   or dictionary access. -/
namespace No.SimulationLateWork
set_option autoImplicit false
open ProtectedPrefix (height rows)
open ProtectedSetup (Limits Chosen script shift)
open NativeProjection (Selection)
open LinkedComplete (Field)
open SplitReserve (Seed View)
open SimulationLate (Slot Cell pack pick)
open SimulationTransform (Work profile)

-- A twist counts one entry of the per-column power vector. A
-- denominator is shared by all three shifted coordinates. Its
-- factors count the active rows scanned, including repetitions.
structure Cost where
  cells : Nat
  inverse : Work
  normalized : Nat
  horner : Nat
  forward : Work
  twists : Nat
  samples : Nat
  denominators : Nat
  factors : Nat
  deriving DecidableEq, Repr

instance : Zero Cost := ⟨⟨0,0,0,0,0,0,0,0,0⟩⟩

def covers (w : Work) (k : Nat) :=
  let cap := (profile k).times 8
  w.leaves ≤ cap.leaves ∧ w.scaled ≤ cap.scaled ∧
  w.outputs ≤ cap.outputs ∧ w.twiddles ≤ cap.twiddles

-- This envelope holds separately for each call. The early head and
-- subsequent sampled view each compile the eight columns.
def Within (P : Record.Plan) (c : Cost) :=
  c.cells ≤ rows P ∧ covers c.inverse (height P) ∧
  c.normalized ≤ 8*rows P ∧ c.horner ≤ 8*rows P ∧
  covers c.forward (height P+2) ∧ c.twists ≤ 8*rows P ∧
  c.samples ≤ 1024 ∧ c.denominators ≤ 1025 ∧ c.factors ≤ 1025*GoldRequest.active P

theorem zero_bound (P : Record.Plan) : Within P 0 := by
  change Within P ⟨0,⟨0,0,0,0⟩,0,0,⟨0,0,0,0⟩,0,0,0,0⟩
  simp [Within,covers]

-- Materialize the eight results once, then project their outputs
-- and accumulate the counters from those same calls.
private def eight {A : Type} (f : Slot → A × Work × Nat) :=
  let c := pack f
  let sum := fun (x : A × Work × Nat) (s : Work × Nat) => (x.2.1+s.1,x.2.2+s.2)
  let cost := [c.1.x,c.1.y,c.1.z,c.1.add,c.1.mul,c.2.1,c.2.2.1,c.2.2.2].foldr sum (0,0)
  (pack (fun j => (pick c j).1),cost)

private def walk {A B : Type} (f : A → B × Nat × Nat) : List A → List B × Nat × Nat
  | [] => ([],0,0)
  | x::xs =>
    let (y,k,h) := f x
    let (ys,ks,hs) := walk f xs
    (y::ys,k+ks,h+hs)

section
variable {F : Type} [Lean.Grind.Field F]
attribute [local instance] Lean.Grind.Semiring.natCast

private def coefficients (k : Nat) (w : F) (read : Nat → F) :=
  let scale := ((2^k : Nat) : F)⁻¹
  let (a,cost) := SimulationTransform.transform k w⁻¹ read
  let out := a.map (· * scale)
  (out,cost,out.size)

private def grow (k : Nat) (g s : F) (cs : Array F) :=
  let n := 2^k
  let powers := FastExtend.powers s n 1 #[]
  let (out,cost) := SimulationTransform.transform (k+2) g fun i =>
    if i < n then cs[i]?.getD 0 * powers[i]?.getD 0 else 0
  (out,cost,powers.size)

private def eval (z : F) (xs : List F) : F × Work × Nat :=
  let (v,n) := xs.foldr (fun a b => (a + z*b.1,b.2+1)) ((0 : F),(0 : Nat))
  (v,0,n)

private def vanish (xs : List F) (u : F) (a : F) (n : Nat) :=
  xs.foldl (fun acc x => (acc.1 * (u-x), acc.2+1)) (a,n)

private def send (s : PaddingMask.Schedule F) (u : F) (c : Cell F) :=
  let (z,n) := vanish (s.active ++ s.alignment) u 1 0
  let m := z⁻¹
  let x := c.2.1*m
  let y := c.2.2.1*m
  let z := c.2.2.2*m
  ((c.1,fun j : PaddingMask.Column => match j with | .x => x | .y => y | .z => z),n)

private theorem walk_eq {A B : Type} {f : A → B × Nat × Nat} {out : A → B} {n m : Nat}
    (each : ∀ i, f i = (out i,n,m)) (xs : List A) :
    walk f xs = (xs.map out,xs.length*n,xs.length*m) := by
  induction xs with
  | nil => simp [walk]
  | cons x xs ih => simp [walk,each,ih,Nat.succ_mul,Nat.add_comm]

private theorem eight_eq {A : Type} {f : Slot → A × Work × Nat} {out : Slot → A} {n : Nat}
    {w : Work} (each : ∀ j, f j = (out j,w,n)) :
    eight f = (pack out,w.times 8,8*n) := by
  rw [show f = fun j => (out j,w,n) from funext each]
  have eq : w+(w+(w+(w+(w+(w+(w+(w+0))))))) = w.times 8 := by
    have add (x y : Work) : x+y = ⟨x.leaves+y.leaves,x.scaled+y.scaled,
        x.outputs+y.outputs,x.twiddles+y.twiddles⟩ := rfl
    simp only [add,show (0:Work) = ⟨0,0,0,0⟩ from rfl,Work.times,Work.mk.injEq]
    omega
  refine Prod.ext ?_ ?_
  · rfl
  exact Prod.ext eq (show n+(n+(n+(n+(n+(n+(n+(n+0))))))) = 8*n by omega)

private theorem coefficients_eq (k : Nat) (w : F) (read : Nat → F) :
    coefficients k w read = (SimulationLate.coefficients k w read,profile k,2^k) := by
  simp [coefficients,SimulationTransform.transform_eq,FastExtend.transform_size,
    SimulationLate.coefficients]

private theorem grow_eq (k : Nat) (g s : F) (cs : Array F) :
    grow k g s cs = (SimulationLate.grow k g s cs,profile (k+2),2^k) := by
  simp [grow,SimulationTransform.transform_eq,SimulationTransform.size,SimulationLate.grow]

private theorem eval_eq (u : F) (xs : List F) :
    eval u xs = (MaskSampler.eval xs u,0,xs.length) := by
  suffices xs.foldr (fun a b => (a + u*b.1,b.2+1)) ((0 : F),(0 : Nat)) =
      (MaskSampler.eval xs u,xs.length) by rw [eval,this]
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldr_cons,ih]; rfl

private theorem send_eq (s : PaddingMask.Schedule F) (u : F) (c : Cell F) :
    send s u c = (SimulationLate.send s u c,(s.active ++ s.alignment).length) := by
  have go (xs : List F) (a : F) (n : Nat) :
      vanish xs u a n = (xs.foldl (fun acc x => acc * (u-x)) a,n+xs.length) := by
    induction xs generalizing a n with
    | nil => rfl
    | cons x xs ih =>
      change vanish xs u (a*(u-x)) (n+1) = _
      rw [ih,List.length_cons,List.foldl_cons]; congr 1; omega
  rw [send,go,Nat.zero_add]
  rfl
end

section
variable {P : Record.Plan} {sel : Selection} {u : Field sel}
    (lim : Limits P) (ok : Chosen P sel u)
    (k : Seed (Field sel)) (d : (script lim ok).late.s.Coins)

private def prepare :=
  let t := (script lim ok).late
  let table := SimulationLate.cells lim ok k d
  let (cs,inv,norm) := eight fun j =>
    coefficients (height P) (SimulationLate.original P sel) (SimulationLate.get table j)
  let (c,_,horner) := eight fun j => eval u (pick cs j).toList
  let (pair,factors) := send t.s u c
  let work : Cost := ⟨table.size,inv,norm,horner,0,0,0,1,factors⟩
  (cs,pair,work)

def claims : View (Field sel) × Cost :=
  let (_,pair,cost) := prepare lim ok k d
  (⟨pair.1,pair.2,[]⟩,cost)

private def sample (grid : Cell (Array (Field sel))) (i : Nat) :=
  let t := (script lim ok).late
  let x := shift P sel * SimulationLate.outer P sel ^ i
  let (row,n) := send t.s (t.scale*x) (SimulationLate.lookup grid i)
  ((x,row),n,1)

def observe (ids : List Nat) : View (Field sel) × Cost :=
  let t := (script lim ok).late
  let (cs,pair,cost) := prepare lim ok k d
  let (grid,forward,twists) := eight fun j =>
    grow (height P) (SimulationLate.outer P sel)
      (SimulationLate.columnShift (shift P sel) t.scale j) (pick cs j)
  let (points,factors,denominators) := walk (sample lim ok grid) (Merkle.Batch.paired (height P+1) ids)
  (⟨pair.1,pair.2,points⟩,{cost with
    forward, twists, samples := points.length,
    denominators := cost.denominators+denominators, factors := cost.factors+factors})

theorem samples_length (ids : List Nat) :
    (SimulationLate.observe lim ok k d ids).samples.length = 2*ids.length := by
  simp [SimulationLate.observe,GoldSizes.paired_length]

end

section
variable {F : Type} [Lean.Grind.Field F]
open PaddingMask (Column)

private def sum (x : F) (base : Batch.Col F) : List (Batch.Col F × F) → F × Nat
  | [] => (base x,0)
  | (v,w)::vs =>
    let (y,k) := sum x (Batch.mix base v w) vs
    (y,k+1)

variable [DecidableEq F] (batch : ScaledView.Setup F) (v : View F) (V : F → F)

private def localValue (x : F) (row : Air.Row F) (shifted : Column → F) :=
  let h := batch.s.reserve.length
  let cols := ScaledMix.columns batch.s.n h batch.u batch.scale
    (fun _ => row) (fun j _ => shifted j) (HonestFri.claims (fun _ => v.outside) batch.u) v.atOutside
  let (y,k) := sum x (fun _ => 0) (cols.zip batch.weights)
  (y,k,h)

-- Account for the 25 weighted columns separately from reserve
-- length traversal. The mask V is read once per sampled occurrence.
def releaseWork : ScaledView.Setup.Transcript F × Nat × Nat :=
  let (pts,n,h) := walk (fun (x,row,shifted) =>
    let (y,k,h) := localValue batch v x row shifted
    ((x,V x - y),k,h)) v.samples
  ((v,V,pts),n,h)

def release : ScaledView.Setup.Transcript F × Nat :=
  let (out,n,_) := releaseWork batch v V
  (out,n)

omit [DecidableEq F] in
private theorem sum_eq (x : F) (base : Batch.Col F) (vs : List (Batch.Col F × F)) :
    sum x base vs = (Batch.sum base vs x,vs.length) := by
  induction vs generalizing base with
  | nil => rfl
  | cons y vs ih =>
    cases y
    rw [sum,ih]
    rfl

private theorem local_eq (x : F) (row : Air.Row F) (shifted : Column → F) :
    localValue batch v x row shifted =
      (batch.localValue v.outside v.atOutside x row shifted,25,batch.s.reserve.length) := by
  simp [localValue,sum_eq,ScaledView.Setup.localValue,List.length_zip,ScaledMix.width,batch.width]

theorem release_work :
    releaseWork batch v V =
      (batch.release v V,v.samples.length*25,v.samples.length*batch.s.reserve.length) := by
  let src := fun (x,row,shifted) =>
    let (y,k,h) := localValue batch v x row shifted
    ((x,V x - y),k,h)
  let out := fun (x,row,shifted) =>
    (x,V x - batch.localValue v.outside v.atOutside x row shifted)
  have each (j) : src j = (out j,25,batch.s.reserve.length) := by
    rcases j with ⟨x,row,shifted⟩
    simp only [src,out,local_eq]
  rw [releaseWork,walk_eq each]
  rfl

theorem release_profile :
    release batch v V = (batch.release v V,v.samples.length*25) := by
  rw [release,release_work]

theorem release_eq : (release batch v V).1 = batch.release v V :=
  congrArg Prod.fst (release_profile batch v V)

theorem release_exact : (release batch v V).2 = v.samples.length*25 :=
  congrArg Prod.snd (release_profile batch v V)

theorem release_bound (len : v.samples.length ≤ 1024) : (release batch v V).2 ≤ 25600 := by
  rw [release_exact]; omega

end

variable {P : Record.Plan} {sel : Selection} {u : Field sel}
    (lim : Limits P) (ok : Chosen P sel u)
    (k : Seed (Field sel)) (d : (script lim ok).late.s.Coins)

private theorem active :
    let s := (script lim ok).late.s
    (s.active ++ s.alignment).length = GoldRequest.active P := by
  intro s
  have align : s.alignment = [] := (GoldRequest.scalar_layout P sel).1
  rw [align,List.append_nil]
  exact (GoldRequest.lengths P (GoldRequest.spares P) sel
    (Nat.le_of_eq (GoldRequest.spares_spec P).2.symm)).1

private theorem cells_size : (SimulationLate.cells lim ok k d).size = rows P := by
  have eq := SimulationLate.cells_eq lim ok k d
  dsimp only at eq
  rw [eq,List.size_toArray,List.length_map,(script lim ok).late.layout.valid.domain.length]
  exact ProtectedSetup.count P sel

private theorem compiled :
    (eight fun j => coefficients (height P) (SimulationLate.original P sel)
      (SimulationLate.get (SimulationLate.cells lim ok k d) j)) =
      (SimulationLate.compile lim ok k d,(profile (height P)).times 8,8*rows P) := by
  unfold SimulationLate.compile
  apply eight_eq
  intro j
  rw [coefficients_eq,GoldLateAccept.rows_eq lim.native]

private theorem evaluated :
    let cs := SimulationLate.compile lim ok k d
    (eight fun j => eval u (pick cs j).toList) =
      (SimulationLate.outside cs u,(0 : Work).times 8,8*rows P) := by
  intro cs
  unfold SimulationLate.outside
  apply eight_eq
  intro j
  rw [eval_eq,Array.length_toList]
  have size : (pick cs j).size = rows P := by
    simp only [cs,SimulationLate.compile,SimulationLate.pick_pack,SimulationLate.coefficients,
      Array.size_map,FastExtend.transform_size,GoldLateAccept.rows_eq lim.native]
  rw [size]
  rfl

def headWork (P : Record.Plan) : Cost :=
  ⟨rows P,(profile (height P)).times 8,8*rows P,8*rows P,0,0,0,1,GoldRequest.active P⟩

private theorem prepare_eq :
    let cs := SimulationLate.compile lim ok k d
    prepare lim ok k d = (cs,
      SimulationLate.send (script lim ok).late.s u (SimulationLate.outside cs u),headWork P) := by
  simp only [prepare,compiled,evaluated,send_eq,active,cells_size,headWork]

theorem claims_profile :
    claims lim ok k d = (SimulationLate.claims lim ok k d,headWork P) := by
  simp only [claims,prepare_eq]
  rfl

theorem claims_eq : (claims lim ok k d).1 = SimulationLate.claims lim ok k d :=
  congrArg Prod.fst (claims_profile lim ok k d)

theorem claims_bound : Within P (claims lim ok k d).2 := by
  rw [claims_profile]
  simp [Within,headWork,covers,show (0:Work) = ⟨0,0,0,0⟩ from rfl] <;> omega

private theorem grown (cs : Cell (Array (Field sel))) :
    let t := (script lim ok).late
    (eight fun j => grow (height P) (SimulationLate.outer P sel)
      (SimulationLate.columnShift (shift P sel) t.scale j) (pick cs j)) =
      (SimulationLate.grid cs (height P) (SimulationLate.outer P sel) (shift P sel) t.scale,
        (profile (height P+2)).times 8,8*rows P) := by
  intro t
  unfold SimulationLate.grid
  apply eight_eq
  intro j
  rw [grow_eq,GoldLateAccept.rows_eq lim.native]

private theorem points (grid : Cell (Array (Field sel))) (is : List Nat) :
    let t := (script lim ok).late
    walk (sample lim ok grid) is =
      (is.map (fun i =>
        let x := shift P sel * SimulationLate.outer P sel ^ i
        (x,SimulationLate.send t.s (t.scale*x) (SimulationLate.lookup grid i))),
      is.length*GoldRequest.active P,is.length*1) := by
  intro t
  apply walk_eq
  intro j
  simp only [sample,send_eq,active,t]

def gridWork (P : Record.Plan) (n : Nat) : Cost :=
  {headWork P with
   forward := (profile (height P+2)).times 8
   twists := 8*rows P
   samples := 2*n
   denominators := 1+2*n
   factors := (1+2*n)*GoldRequest.active P}

theorem observe_profile (ids : List Nat) :
    observe lim ok k d ids = (SimulationLate.observe lim ok k d ids,gridWork P ids.length) := by
  simp only [observe,prepare_eq,grown,points,List.length_map,GoldSizes.paired_length,
    gridWork,headWork,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  rfl

theorem observe_eq (ids : List Nat) :
    (observe lim ok k d ids).1 = SimulationLate.observe lim ok k d ids :=
  congrArg Prod.fst (observe_profile lim ok k d ids)

theorem observe_bound (ids : List Nat) (len : ids.length = 512) :
    Within P (observe lim ok k d ids).2 := by
  simp [observe_profile,len,Within,gridWork,headWork,covers]

-- Independently of how the identifiers were selected, all point
-- exponents used in this pass are below four times the row count.
include lim in
theorem exponent_bound (ids : List Nat) (i : Nat)
    (mem : i ∈ Merkle.Batch.paired (height P+1) ids) : i < 4*rows P ∧ i < 2^17 := by
  have hi : i < 2^(height P+2) := Merkle.Batch.paired_range _ _ i mem
  rw [Nat.pow_add,GoldLateAccept.rows_eq lim.native] at hi
  have := lim.native
  omega

private theorem mono {w : Work} {j k : Nat} (le : j ≤ k) (b : covers w j) : covers w k := by
  have p := Nat.pow_le_pow_right (by decide : 1 ≤ 2) le
  have := Nat.mul_le_mul le p
  simp only [covers,profile,Work.times] at *
  omega

-- One late pass. Use the mandatory 2049 reserve rows to cap the
-- number of active factors processed in each vanishing polynomial.
include lim in
theorem ceiling {c : Cost} (b : Within P c) :
    c.cells ≤ 2^15 ∧ covers c.inverse 15 ∧ c.normalized ≤ 8*2^15 ∧ c.horner ≤ 8*2^15 ∧
    covers c.forward 17 ∧ c.twists ≤ 8*2^15 ∧ c.samples ≤ 1024 ∧ c.denominators ≤ 1025 ∧
    c.factors ≤ 1025*(2^15-2049) := by
  obtain ⟨cells,inv,norm,horner,fwd,twist,samples,denom,factors⟩ := b
  have h : height P ≤ 15 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans (Nat.le_of_eq (GoldLateAccept.rows_eq lim.native)) lim.native)
  have rows := lim.native
  have size := ProtectedSetup.size_eq P
  have spares := (GoldRequest.spares_spec P).1
  exact ⟨by omega,mono h inv,by omega,by omega,mono (by omega) fwd,
    by omega,samples,denom,by omega⟩

-- ScaledMix.columns uses the reserve length afresh on every sampled
-- occurrence. Charge even repeated entries and do not rely on sharing.
theorem release_scan (batch : ScaledView.Setup (Field sel))
    (v : View (Field sel)) (V : Field sel → Field sel)
    (same : batch.s = (script lim ok).late.s) (len : v.samples.length ≤ 1024) :
    (releaseWork batch v V).2.2 = v.samples.length * GoldRequest.spares P ∧
    (releaseWork batch v V).2.2 ≤ 1024 * 2^15 := by
  have length : (script lim ok).late.s.reserve.length = GoldRequest.spares P :=
    (GoldRequest.lengths P (GoldRequest.spares P) sel
      (Nat.le_of_eq (GoldRequest.spares_spec P).2.symm)).2
  rw [release_work]
  dsimp only
  rw [same,length]
  have := ProtectedSetup.size_eq P
  have := lim.native
  exact ⟨rfl,Nat.mul_le_mul len (by omega)⟩

#print axioms zero_bound
#print axioms claims_profile
#print axioms claims_eq
#print axioms claims_bound
#print axioms observe_profile
#print axioms observe_eq
#print axioms samples_length
#print axioms observe_bound
#print axioms exponent_bound
#print axioms release_work
#print axioms release_eq
#print axioms release_exact
#print axioms release_bound
#print axioms release_scan
#print axioms ceiling
end No.SimulationLateWork
