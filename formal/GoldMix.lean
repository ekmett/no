import GoldExtend
import GoldCompress
import GoldSelectors

/- Fix the public statement and roots before deriving weights.
   Use separate hash inputs for batching and the FRI context. -/
namespace No.GoldMix
open Encoding GoldTables
open GoldCubic (E embed)
open GoldRate (Axis)
open EarlyRows (Column Rule Statement)
open GoldMerkle (enc point)
open EarlyGeometry (depth outer shift g h)

def cachedMix (P : Nat) (s : Spec) (ws : List E) (c : GoldSelectors.Cache)
    (ab : GoldCompress.Tables) : Mix :=
  fun i => GoldCompress.atRow P s ws (GoldSelectors.lookup c i) (ab.get i)

-- The authenticated trace cells are embedded base-field elements.
-- Scale the other operand directly in this common case.
private def scaled (x y : E) : E :=
  if y.c1 = 0 ∧ y.c2 = 0 then
    if x.c1 = 0 ∧ x.c2 = 0 then
      embed (GoldWord.unpack (GoldWord.mul (GoldWord.pack x.c0) (GoldWord.pack y.c0)))
    else GoldExtend.scale x y.c0
  else if x.c1 = 0 ∧ x.c2 = 0 then GoldExtend.scale y x.c0
  else x*y

private theorem scaled_eq (x y : E) : scaled x y = x*y := by
  have base (z : E) (h : z.c1 = 0 ∧ z.c2 = 0) : embed z.c0 = z := by
    cases z
    exact GoldCubic.E.mk.injEq .. |>.mpr ⟨rfl,h.1.symm,h.2.symm⟩
  unfold scaled
  split
  · rename_i hy
    split
    · rename_i hx
      rw [GoldWord.unpack_mul,GoldWord.unpack_pack,GoldWord.unpack_pack,
        ← GoldCubic.embed_mul,base _ hx,base _ hy]
    · rw [GoldExtend.scale_eq,base _ hy]
  · split
    · rename_i hx
      rw [GoldExtend.scale_eq,base _ hx]
      grind
    · rfl

-- The 24 carry biases depend on the statement alone.
private structure Bias where
  x : Vector E 8
  y : Vector E 8
  z : Vector E 8

@[noinline] private def biases (s : Spec) : Bias :=
  let row := fun a => Vector.ofFn fun j : Fin 8 => CarryBits.bias enc s.q (s.reply a) j
  ⟨row .x, row .y, row .z⟩

private def Bias.read (v : Bias) (a : Axis) (j : Fin 8) : E :=
  match a with
  | .x => v.x[j.val]
  | .y => v.y[j.val]
  | .z => v.z[j.val]

private theorem biases_eq (s : Spec) (a : Axis) (j : Fin 8) :
    (biases s).read a j = CarryBits.bias enc s.q (s.reply a) j := by
  cases a <;> simp only [Bias.read,biases,Vector.getElem_ofFn]

-- The compressed public columns have zero digit weights. Avoid
-- recomputing the same byte for all 24 zero-weight terms. Each
-- adjustment is shared by the three coordinates of the late claim.
@[macro_inline] private def stripped (bias : Axis → Fin 8 → E) (p : Public E) (u v : Row) : Rules :=
  let adjust := Vector.ofFn p.adjust
  fun
  | .bit b => scaled p.bits (scaled (u (.bit b)) (GoldExtend.minusE (u (.bit b)) 1))
  | .late a => scaled p.helper (scaled (u (.late a)) (GoldExtend.minusE (u (.late a)) 1))
  | .init a j => scaled p.initial (u (.acc a j))
  | .step a j =>
    let here := scaled p.live (u (.acc a j))
    let delta := scaled (u (.late a)) adjust[j.val]
    let rhs := GoldExtend.plusE (GoldExtend.plusE here delta) (scaled (bias a j) p.initial)
    GoldExtend.minusE (scaled p.next (v (.acc a j))) rhs

private theorem stripped_eq (s : Spec) (c : GoldSelectors.Cache) (i : Nat) (u v : Row) :
    stripped (biases s).read (GoldSelectors.lookup c i) u v =
      evaluate s (GoldSelectors.lookup c i) u v := by
  funext j
  cases j <;> simp only [stripped,biases_eq,evaluate,scaled_eq,
    GoldExtend.plusE_eq,GoldExtend.minusE_eq,Vector.getElem_ofFn]
  simp only [GoldSelectors.lookup,Lean.Grind.Semiring.mul_zero,Lean.Grind.AddCommMonoid.add_zero]

open GoldExtend (Total pack unpack unpack_pack)

-- Authenticated base rows use a scalar multiply per coordinate.
-- Arbitrary cubic arguments still use the full product.
private def accumulate (s : Total) (pair : E × E) : Total :=
  let (x,w) := pair
  if x.c1 = 0 ∧ x.c2 = 0 then
    Total.plus s (Total.scale (GoldWord.pack x.c0) (pack w))
  else pack (unpack s + scaled w x)

private theorem accumulate_eq (s : Total) (pair : E × E) :
    unpack (accumulate s pair) = unpack s + scaled pair.2 pair.1 := by
  rcases pair with ⟨⟨a,b,c⟩,w⟩
  simp only [accumulate]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [scaled_eq,show (⟨a,0,0⟩ : E) = embed a from rfl,GoldCubic.mul_base]
    simp only [unpack,Total.plus,Total.scale,pack,GoldWord.unpack_add,GoldWord.unpack_mul,
      GoldWord.unpack_pack]
    rfl
  · exact unpack_pack _

private theorem total_eq (xs : List (E × E)) (s : Total) :
    unpack (xs.foldl accumulate s) =
      xs.foldl (fun z pair => z + scaled pair.2 pair.1) (unpack s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons,List.foldl_cons,ih,accumulate_eq]

private def mixRows (P : Nat) (correction : Bias) (ws : List E)
    (c : GoldSelectors.Cache) (ab : GoldCompress.Tables) : Mix :=
  fun i x first last next more mask =>
    let u := join first last
    let r := stripped correction.read (GoldSelectors.lookup c i) u (join next more)
    let xn := x^(2^depth P : Nat)
    let inv := (xn-1)⁻¹
    let terms := GoldRate.columns.flatMap (fun j => [u j,scaled xn (u j)]) ++
      GoldRate.rules.flatMap fun j =>
        let q := scaled (r j) inv
        if EarlyMasked.localOnly j then [q] else [q,scaled xn q]
    let value := unpack ((terms.zip ws).foldl accumulate (pack mask))
    let pair := ab.get i
    value - scaled (scaled (EarlyRows.chunk u) (pair.1 + scaled xn pair.2)) inv

def mixFast (P : Nat) (s : Spec) (ws : List E)
    (c : GoldSelectors.Cache) (ab : GoldCompress.Tables) : Mix :=
  mixRows P (biases s) ws c ab

@[csimp] theorem mixFast_eq : cachedMix = mixFast := by
  funext P s ws c ab i x first last next more mask
  simp only [mixFast,mixRows,total_eq,unpack_pack,stripped_eq,scaled_eq,cachedMix,
    GoldCompress.atRow,GoldCompress.corrected,mixAt,values]

-- On each of the four cosets the value xn = x^N is constant.
-- A pair [v,xn*v] contributes (a+xn*b)*v. Local rules consume just
-- one weight. Fold the factor (xn-1)⁻¹ into every rule coefficient.
private abbrev Slot := Column Axis ⊕ Rule Axis
private def slots : List Slot := GoldRate.columns.map .inl ++ GoldRate.rules.map .inr
private def single : Slot → Bool
  | .inl _ => false
  | .inr j => EarlyMasked.localOnly j
private def factor (inv : E) : Slot → E
  | .inl _ => 1
  | .inr _ => inv

private def combine (xn inv : E) : List Slot → List E → List (Slot × E)
  | [], _ | _, [] => []
  | j::js, a::ws =>
    let z := factor inv j
    if single j then (j,a*z)::combine xn inv js ws
    else match ws with
      | [] => [(j,a*z)]
      | b::rest => (j,(a+xn*b)*z)::combine xn inv js rest

private def atSlot (u : Row) (r : Rules) : Slot → E := Sum.elim u r

private def expanded (xn inv : E) (f : Slot → E) (j : Slot) :=
  let v := f j * factor inv j
  if single j then [v] else [v, xn*v]

private def addSlot (f : Slot → E) (s : Total) (p : Slot × E) :=
  accumulate s (f p.1, p.2)

-- Match zip even if the weights end partway through a pair.
private theorem combine_eq (xn inv : E) (f : Slot → E) (js : List Slot) (ws : List E) (s : Total) :
    unpack ((combine xn inv js ws).foldl (addSlot f) s) =
    ((js.flatMap (expanded xn inv f)).zip ws).foldl (fun t p => t+p.2*p.1) (unpack s) := by
  induction js generalizing s ws with
  | nil => simp [combine]
  | cons j js ih =>
    cases ws with
    | nil => simp [combine]
    | cons a ws =>
      cases h : single j <;> cases ws <;>
        simp only [combine,h,expanded,List.flatMap_cons,List.cons_append,List.nil_append,
          Bool.false_eq_true,↓reduceIte,List.zip_cons_cons,List.zip_nil_right,
          List.foldl_cons,List.foldl_nil,ih,addSlot,accumulate_eq,scaled_eq] <;>
        first | congr 1 <;> grind | grind

private theorem terms_eq (xn : E) (u : Row) (r : Rules) :
    slots.flatMap (expanded xn (xn-1)⁻¹ (atSlot u r)) = values xn u r := by
  simp only [slots,List.flatMap_append,List.flatMap_map,values,
    expanded,atSlot,Sum.elim_inl,Sum.elim_inr,factor,single,Lean.Grind.Semiring.mul_one,
    Bool.false_eq_true,↓reduceIte]

private theorem period {P : Nat} (fit : depth P ≤ 30) (i : Nat) :
    point P (i % 4)^(2^depth P : Nat) = point P i^(2^depth P : Nat) := by
  have step (a : Nat) : point P (a+4) = point P a * g enc P := by
    rw [point,point,g,Lean.Grind.Semiring.pow_add,Lean.Grind.Semiring.mul_assoc]
  have same (j : Nat) : point P (i%4 + 4*j)^(2^depth P : Nat) =
      point P (i%4)^(2^depth P : Nat) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,step,Coset.product_power,
        FFT.root_cycle (EarlyGeometry.root enc P fit),Lean.Grind.Semiring.mul_one,ih]
  simpa only [Nat.mod_add_div] using (same (i/4)).symm

private structure Phase where
  xn : E
  inv : E
  weights : List (Slot × E)

@[noinline] private def phases (P : Nat) (ws : List E) : Vector Phase 4 :=
  Vector.ofFn fun j =>
    let xn := point P j.val ^ (2^depth P : Nat)
    let inv := (xn-1)⁻¹
    ⟨xn,inv,combine xn inv slots ws⟩

-- Provers request the entire domain. Keep the arbitrary-point mixer
-- for verifier calls and as the specification of every array entry.
def tabulate (P : Nat) (s : Spec) (ws : List E) (c : GoldSelectors.Cache)
    (ab : GoldCompress.Tables) (bits : Nat → First) (helpers : Nat → Last)
    (mask : Nat → E) : Array E :=
  Array.ofFn fun i : Fin (2^(depth P+2)) =>
    let j := GoldMerkle.rotate (depth P) i.val
    cachedMix P s ws c ab i.val (point P i.val)
      (bits i.val) (helpers i.val) (bits j) (helpers j) (mask i.val)

private def tabulateFast (P : Nat) (s : Spec) (ws : List E) (c : GoldSelectors.Cache)
    (ab : GoldCompress.Tables) (bits : Nat → First) (helpers : Nat → Last)
    (mask : Nat → E) : Array E :=
  if depth P ≤ 30 then
    let bias := biases s
    let table := phases P ws
    Array.ofFn fun i : Fin (2^(depth P+2)) =>
      let j := GoldMerkle.rotate (depth P) i.val
      let d := table[i.val % 4]'(Nat.mod_lt _ (by decide))
      let u := join (bits i.val) (helpers i.val)
      let r := stripped bias.read (GoldSelectors.lookup c i.val) u (join (bits j) (helpers j))
      let sum := d.weights.foldl (addSlot (atSlot u r)) (pack (mask i.val))
      let pair := ab.get i.val
      unpack sum -
        scaled (scaled (EarlyRows.chunk u) (pair.1 + scaled d.xn pair.2)) d.inv
  else tabulate P s ws c ab bits helpers mask

@[csimp] private theorem tabulate_eq : tabulate = tabulateFast := by
  funext P s ws c ab bits helpers mask
  unfold tabulateFast
  split
  · rename_i fit
    apply congrArg Array.ofFn
    funext i
    simp only [phases,Vector.getElem_ofFn,period fit,combine_eq,terms_eq,unpack_pack,
      stripped_eq,scaled_eq,cachedMix,GoldCompress.atRow,GoldCompress.corrected,mixAt]
  · rfl

def mix (P : Nat) (s : Spec) (ws : List E) : Mix :=
  cachedMix P s ws (GoldSelectors.cache P s) (GoldCompress.build P s ws)

theorem agree {P : Nat} (fit : depth P ≤ 30) (s : Spec) (ws : List E)
    (room : max s.bytes 231 ≤ 2^depth P) (i : Nat) (hi : i < 2^(depth P+2)) :
    mix P s ws i (point P i) = direct P s ws (point P i) := by
  have eq := GoldSelectors.correct (s:=s) fit room i hi
  unfold GoldSelectors.build at eq
  unfold mix cachedMix
  rw [eq]
  exact GoldCompress.agree fit s ws i hi

def seed (late : Bytes) (r : Roots) :=
  (if r.mask.isSome then "No/gold/agreement/v3" else "No/gold/agreement/v1").toUTF8.data.toList ++ late ++ r.last.val ++
    match r.mask with | none => [0] | some m => 1::m.val

def context (hash : GoldFri.Hash) (late : Bytes) (r : Roots) :=
  hash (seed late r ++ "fri".toUTF8.data.toList) 32

def weights (hash : GoldFri.Hash) (late : Bytes) (r : Roots) : Option (List E) := do
  let raw := hash (seed late r ++ "weights".toUTF8.data.toList) (8*1024)
  guard (raw.length = 8*1024)
  let ws ← GoldSampler.challenges 177 raw
  guard (ws.length = 177)
  return ws

-- Build the bias vectors once when returning the context and mixer,
-- before running the closure on the individual checked rows.
private abbrev attach (ctx : Bytes) (P : Nat) (s : Spec) (ws : List E)
    (c : GoldSelectors.Cache) (ab : GoldCompress.Tables) :=
  (ctx,cachedMix P s ws c ab)

private def attachFast (ctx : Bytes) (P : Nat) (s : Spec) (ws : List E)
    (c : GoldSelectors.Cache) (ab : GoldCompress.Tables) :=
  (ctx,mixRows P (biases s) ws c ab)

@[csimp] private theorem attach_eq : attach = attachFast := by
  funext ctx P s ws c ab
  rw [attach,mixFast_eq]
  rfl

-- The calling verifier supplies the late statement and the context
-- binding its whole packet. Bound the trace size before allocation.
def prepare (hash : GoldFri.Hash) (reserve : Nat) (s : Spec) (late : Bytes) (r : Roots) :
    Option (Bytes × Mix) := do
  guard (late.length = 32 ∧ width reserve s < 2^18 ∧ r.mask.isSome = decide (0 < reserve))
  let ctx := context hash late r
  guard (ctx.length = 32)
  let ws ← weights hash late r
  -- Force the arrays in this one-time action, before returning a
  -- function that will be called separately at each signed index.
  let P := width reserve s
  let c := GoldSelectors.cache P s
  let ab := GoldCompress.build P s ws
  return attach ctx P s ws c ab

variable {P : Nat}

def table (first : E → First) (last : E → Last) (j : Column Axis) (x : E) :=
  join (first x) (last x) j

-- The first eight columns are exactly the original table, with no
-- dependence on the helpers, selected prime or weights.
theorem table_eq (first : E → First) (last : E → Last) :
    table first last = GoldSample.columns
      (fun i x => embed (first x i))
      (fun a x => embed (last x ⟨axis a,by cases a <;> decide⟩))
      (fun a j x => embed (last x ⟨3+8*axis a+j.val,by cases a <;> simp [axis] <;> omega⟩)) := by
  funext j; cases j <;> rfl

def terms (P : Nat) (s : Spec) (t : Column Axis → Batch.Col E) :=
  EarlyAgreement.columnsFor (2^depth P) (g enc P)
    (EarlyMasked.residual enc s (depth P) (h enc P)) t
    EarlyMasked.localOnly GoldRate.columns GoldRate.rules

theorem values_eq (s : Spec) (t : Column Axis → Batch.Col E) (x : E) :
    let u := fun j => t j x
    let v := fun j => t j (g enc P*x)
    values (x^(2^depth P : Nat)) u
      (fun j => EarlyMasked.residual enc s (depth P) (h enc P) j x u v) =
    (terms P s t).map (fun f => f x) := by
  intro u v
  rw [values,terms,EarlyAgreement.columnsFor,List.map_append,List.map_flatMap,List.map_flatMap]
  congr 2
  funext j
  dsimp only [Function.comp_apply]
  split <;> rfl

private theorem sum_at (x : E) (ws : List E) (vs : List (Batch.Col E)) (base : Batch.Col E) :
    (((vs.map (fun f => f x)).zip ws).foldl (fun z pair => z + pair.2*pair.1) (base x)) =
      Batch.sum base (vs.zip ws) x := by
  induction vs generalizing base ws with
  | nil => rfl
  | cons v vs ih =>
    cases ws with
    | nil => rfl
    | cons w ws => exact ih ws (Batch.mix base v w)

theorem composition_eq (s : Spec) (ws : List E) (first : E → First) (last : E → Last)
    (mask : E → E) :
    GoldTables.composition (direct P s ws) (g enc P) first last mask =
      Batch.sum mask ((terms P s (table first last)).zip ws) := by
  funext x
  rw [← sum_at,← values_eq]
  unfold GoldTables.composition direct mixAt
  dsimp only
  rw [evaluate_eq]
  rfl

theorem term_count (P : Nat) (s : Spec) (t : Column Axis → Batch.Col E) :
    (terms P s t).length = 177 := by
  rw [terms,EarlyRun.width]
  exact (GoldRate.sizes 0).2.2.1

def readChecked (hash : GoldFri.Hash) (reserve : Nat) (s : Spec)
    (late : Bytes) (r : Roots) (proof : Bytes) : Option Packet := do
  let P := width reserve s
  let (ctx,prepared) ← prepare hash reserve s late r
  let pkt ← GoldTables.readChecked hash (2^depth P) ctx r proof
  guard (pkt.check P r prepared)
  return pkt

noncomputable def committed (P : Nat) (fit : depth P ≤ 30) (pre : Prefixes) (r : Roots) :=
  table (GoldTables.fixed r.saltNonce .bits GoldMerkle.early P fit pre.first r.first)
    (GoldTables.fixed r.saltNonce .helper GoldMerkle.late P fit pre.last r.last)

variable {pre : Prefixes} {r : Roots} {pkt : Packet} {late proof : Bytes}
  {suite : NativeFri.Suite} {log : MerklePrefix.History} {s : Spec} {reserve : Nat}

theorem prepared {hash : GoldFri.Hash} {ctx : Bytes} {f : Mix}
    (ok : prepare hash reserve s late r = some (ctx,f)) :
    width reserve s < 2^18 ∧ r.mask.isSome = decide (0 < reserve) ∧
    ctx = context hash late r ∧
    ∃ ws, weights hash late r = some ws ∧ ws.length = 177 ∧ f = mix (width reserve s) s ws := by
  obtain ⟨_,h,h'⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,h'⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨ws,got,done⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  have shape : late.length = 32 ∧ width reserve s < 2^18 ∧
      r.mask.isSome = decide (0 < reserve) := by simpa [guard] using h
  refine ⟨shape.2.1,shape.2.2,rfl,ws,got,?_,rfl⟩
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,len,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  simpa [guard] using len

-- The mixed composition and the scalar fold transcript are derived
-- from the very same proof. Neither a column-weight list nor a mixed
-- value at any open position is assumed.
theorem checked (valid : NativeMerkle.Proper suite)
    (safe : MerklePrefix.Safe log) (calls : Logged r pre log pkt)
    (hit : readChecked suite.b3 reserve s late r proof = some pkt) :
    let P := width reserve s
    let k := depth P
    let t := GoldFri.transcript pre.folds pkt.fri.terminal pkt.fri.commitments
      (outer enc P) GoldFri.shift
    let points := pkt.fri.draws.map (point P)
    ∃ (fit : k ≤ 30) (ws : List E),
      weights suite.b3 late r = some ws ∧ ws.length = 177 ∧
      let cols := terms P s (committed P fit pre r)
      (cols.zip ws).map Prod.fst = cols ∧
      Sampling.bound t = 2*2^k-1 ∧
      points ∈ Sampling.draws (EarlyGeometry.pairs enc P) 512 ∧
      ∀ x ∈ points, Combined.Checked t (Batch.sum (maskAt P fit pre r) (cols.zip ws)) x := by
  obtain ⟨⟨ctx,f⟩,setup,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨packet,read,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,pass,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨small,_,rfl,ws,draws,len,rfl⟩ := prepared setup
  intro P k t points
  have fit : depth P ≤ 30 := (EarlyGeometry.fits _).mpr (by unfold P; omega)
  have room : max s.bytes 231 ≤ 2^depth P := by
    have := EarlyGeometry.padded P
    unfold P width EarlyMasked.width at *
    omega
  have good := GoldTables.checked fit (agree fit s ws room) valid safe calls read
    (by simpa [guard] using pass)
  refine ⟨fit,ws,draws,len,List.map_fst_zip (by rw [term_count,len]; exact Nat.le_refl _),?_⟩
  unfold evaluation at good
  rw [composition_eq] at good
  exact good

#print axioms agree
#print axioms table_eq
#print axioms composition_eq
#print axioms checked
#print axioms total_eq
#print axioms mixFast_eq
#print axioms tabulate_eq
#print axioms attach_eq
end No.GoldMix
