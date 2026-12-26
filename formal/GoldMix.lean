import GoldTables
import GoldRate
import FastExtend

/- The verifier reconstructs the public columns from the statement.
   Only base table values and a possible composition mask are opened.
   Both reserve settings use the masked rules in the staged reader. -/
namespace No.GoldMix
open Encoding GoldTables
open GoldCubic (E embed)
open GoldRate (Axis)
open EarlyRows (Column Rule Statement)
open GoldMerkle (enc point)
open EarlyGeometry (depth outer shift g h)

abbrev Spec := Statement Axis
abbrev Row := Column Axis → E
abbrev Rules := Rule Axis → E

def axis : Axis → Nat
  | .x => 0
  | .y => 1
  | .z => 2

def join (first : First) (last : Last) : Row
  | .bit i => embed (first i)
  | .late a => embed (last ⟨axis a,by cases a <;> decide⟩)
  | .acc a j => embed (last ⟨3+8*axis a+j.val,by cases a <;> simp [axis] <;> omega⟩)

-- Materialize each of the 37 public transforms only once.
structure Public (X : Type) where
  bits : X
  helper : X
  initial : X
  live : X
  next : X
  adjust : Fin 8 → X
  weight : Axis → Fin 8 → X

variable {X : Type}

@[noinline] private def octet (f : Fin 8 → X) : Fin 8 → X :=
  let v := Vector.ofFn f
  fun i => v[i]

@[noinline] private def triple (f : Axis → X) : Axis → X :=
  let a := f .x
  let b := f .y
  let c := f .z
  fun j => match j with | .x => a | .y => b | .z => c

private theorem octet_eq (f : Fin 8 → X) : octet f = f := by
  funext i; simp [octet]

private theorem triple_eq (f : Axis → X) : triple f = f := by
  funext i; cases i <;> rfl

def publicCols (k : Nat) (s : Spec) (f : (Nat → E) → X) : Public X :=
  let live := EarlyRows.active (F:=E) (max s.bytes 231)
  ⟨f (EarlyRows.active s.bytes),f (EarlyRows.active 231),f (EarlyRows.active 1),
    f live,f (fun i => live ((i+1)%2^k)),
    octet (fun j => f (EarlyRows.adjust enc s.q j)),
    triple (fun a => octet (fun j => f (EarlyRows.weight enc s a j)))⟩

def Public.atIndex (v : Public (Array E)) (i : Nat) : Public E :=
  let get := fun (a : Array E) => a[i]?.getD 0
  ⟨get v.bits,get v.helper,get v.initial,get v.live,get v.next,
    fun j => get (v.adjust j),fun a j => get (v.weight a j)⟩

def evaluate (s : Spec) (p : Public E) (u v : Row) : Rules
  | .bit b => p.bits * (u (.bit b) * (u (.bit b) - 1))
  | .late a => p.helper * (u (.late a) * (u (.late a) - 1))
  | .init a j => p.initial * u (.acc a j)
  | .step a j =>
    p.next * v (.acc a j) - (p.live * u (.acc a j) +
      EarlyRows.chunk u * p.weight a j + u (.late a) * p.adjust j +
      CarryBits.bias enc s.q (s.reply a) j * p.initial)

def values (xn : E) (u : Row) (r : Rules) :=
  let inv := (xn-1)⁻¹
  GoldRate.columns.flatMap (fun j => [u j,xn*u j]) ++ GoldRate.rules.flatMap fun j =>
    let q := r j * inv
    if EarlyMasked.localOnly j then [q] else [q,xn*q]

def mixAt (n : Nat) (s : Spec) (weights : List E) (p : Public E) : Eval :=
  fun x first last next more mask =>
    let u := join first last
    let v := join next more
    let terms := values (x^n) u (evaluate s p u v)
    (terms.zip weights).foldl (fun z pair => z + pair.2 * pair.1) mask

abbrev width (r : Nat) (s : Spec) := EarlyMasked.width s.bytes r

def mix (P : Nat) (s : Spec) (weights : List E) : Mix :=
  let k := depth P
  let tables := publicCols k s (FastExtend.table k (h enc P) (outer enc P) (shift enc))
  fun i => mixAt (2^k) s weights (tables.atIndex i)

def seed (late : Bytes) (r : Roots) :=
  "No/gold/agreement/v1".toUTF8.data.toList ++ late ++ r.last.val ++
    match r.mask with | none => [0] | some m => 1::m.val

def context (hash : GoldFri.Hash) (late : Bytes) (r : Roots) :=
  hash (seed late r ++ "fri".toUTF8.data.toList) 32

def weights (hash : GoldFri.Hash) (late : Bytes) (r : Roots) : Option (List E) := do
  let raw := hash (seed late r ++ "weights".toUTF8.data.toList) (8*1024)
  guard (raw.length = 8*1024)
  let ws ← GoldSampler.challenges 177 raw
  guard (ws.length = 177)
  return ws

-- The calling verifier supplies the late statement and the context
-- binding its whole packet. Bound the trace size before allocation.
def prepare (hash : GoldFri.Hash) (reserve : Nat) (s : Spec) (late : Bytes) (r : Roots) :
    Option (Bytes × Mix) := do
  guard (late.length = 32 ∧ width reserve s < 2^18 ∧ r.mask.isSome = decide (0 < reserve))
  let ctx := context hash late r
  guard (ctx.length = 32)
  let ws ← weights hash late r
  return (ctx,mix (width reserve s) s ws)

def direct (P : Nat) (s : Spec) (ws : List E) : Eval :=
  fun x => mixAt (2^depth P) s ws
    (publicCols (depth P) s (fun v => FFT.polynomial (depth P) (h enc P) v x)) x

variable {P i : Nat}

theorem agree (fit : depth P ≤ 30) (s : Spec) (ws : List E)
    (i : Nat) (hi : i < 2^(depth P+2)) :
    mix P s ws i (point P i) = direct P s ws (point P i) := by
  have eq (v : Nat → E) :
      (FastExtend.table (depth P) (h enc P) (outer enc P) (shift enc) v)[i]?.getD 0 =
        FFT.polynomial (depth P) (h enc P) v (point P i) :=
    (FastExtend.lookup _ _ _ _ _ hi).trans
      (FFT.extended _ _ _ _ (EarlyGeometry.outer_ok enc P fit) hi)
  simp only [mix,direct,publicCols,Public.atIndex,triple_eq,octet_eq,eq]

theorem evaluate_eq (k : Nat) (inv : E) (s : Spec) (x : E) (u v : Row) :
    evaluate s (publicCols k s (fun z => FFT.polynomial k inv z x)) u v =
      fun j => EarlyMasked.residual enc s k inv j x u v := by
  funext j
  simp only [publicCols,triple_eq,octet_eq]
  cases j <;> rfl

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
  table (GoldMerkle.fixed GoldMerkle.early P fit pre.first r.first)
    (GoldMerkle.fixed GoldMerkle.late P fit pre.last r.last)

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
  have good := GoldTables.checked fit (agree fit s ws) valid safe calls read
    (by simpa [guard] using pass)
  refine ⟨fit,ws,draws,len,List.map_fst_zip (by rw [term_count,len]; exact Nat.le_refl _),?_⟩
  unfold evaluation at good
  rw [composition_eq] at good
  exact good

#print axioms agree
#print axioms table_eq
#print axioms composition_eq
#print axioms checked
end No.GoldMix
