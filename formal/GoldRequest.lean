import FastPull
import ScalarSound
import FriSize

/- Recover the public request from the same selected field and outside
   claim that passed the late packet. No witness bytes enter this path. -/
namespace No.GoldRequest
open Record RetainedRecord PaddingMask PrimeField
open NativeProjection (Selection)

def ring (p : Plan) := Compare.compile p
def active (p : Plan) := (Residual.active (MaskedSound.layout p).residuals).length
def payload (p : Plan) := (widths (ring p) (CompareWidths.profile p)).sum
def zeroCap (p : Plan) := RetainedBound.cap (ring p) (CompareWidths.profile p) == 0

-- The early transcript includes zero-width coordinates as well.
def coordinates (p : Plan) : List (Nat × Nat) :=
  let c := CompareWidths.profile p
  (idsFor (ring p) c.allow).map fun i => (i,c.bytes i)

theorem coordinate_bytes (p : Plan) :
    ((coordinates p).map Prod.snd).sum = payload p := by
  simp only [coordinates,List.map_map,Function.comp_def]
  rfl

-- The native roots are ordered by increasing exponent, with the alignment
-- tail after the reserve. Only the first two slices contribute coefficients.
def schedule (p : Plan) (h : Nat) (s : Selection) : Schedule (Residue s.field) :=
  let rows := active p
  let roots := NativeProjection.roots s (rows + h)
  let first := roots.take rows
  let flags := first.zip (MaskedWire.selectors (F:=Residue s.field) (MaskedSound.layout p))
  ⟨first,(roots.drop rows).take h,roots.drop (rows + h),
    fun x => (flags.lookup x).getD (0,0),[],[]⟩

-- Cache the common Lagrange factor before traversing either slice.
-- This is Wiring.weight, including its root orientation.
private def query (P : Plan) (c : Profile P) {Q : Modulus}
    (s : Schedule (Residue Q)) (u : Residue Q) (scale : Residue Q)
    (j : Extraction.Slot) :=
  let rows := s.active.zip (Residual.active (AffinePartition.residuals P c.allow))
  let form := Wiring.pull (fun t => ResidualSweep.column j t.2)
    (fun t => scale * (t.1 / (u-t.1))) rows ⟨0,fun _ => 0⟩
  AffinePartition.request P c.allow (encoding Q).cast form

-- The two selector checks and the three column requests use exactly
-- the same row weights. Keep the zip before weighting, so a truncated
-- schedule consumes precisely the original prefix.
@[inline] private def sharedQuery (P : Plan) (c : Profile P) {Q : Modulus}
    (s : Schedule (Residue Q)) (u scale : Residue Q) :=
  let rows := s.active.zip (Residual.active (AffinePartition.residuals P c.allow))
  let weighted := rows.map fun t => (scale * (t.1 / (u-t.1)),t.2)
  let pull := AffinePartition.request P c.allow (encoding Q).cast
  fun j => pull (Wiring.pull (fun t => ResidualSweep.column j t.2)
    Prod.fst weighted ⟨0,fun _ => 0⟩)

@[csimp] private theorem query_eq : @query = @sharedQuery := by
  funext P c Q s u scale j
  simp only [query,sharedQuery,Wiring.pull,List.foldl_map]

#print axioms query_eq

-- Convert each physical byte vector to an array once. The verifier may
-- read a given byte many times across the sampled cosets.
private def pack {Q : Modulus} (bytes : Nat) (x y z : List (Residue Q))
    (a : WireOpening.Reply (Residue Q)) : EarlyRows.Statement Column :=
  let xs := x.toArray
  let ys := y.toArray
  let zs := z.toArray
  let coeff := fun (j : Column) (i : Nat) =>
    let v := match j with | .x => xs | .y => ys | .z => zs
    val Q (v[i]?.getD 0)
  ⟨bytes,Q.q,coeff,fun j => val Q (a.get (MaskedAD.slot j))⟩

private def fromRoots (P : Plan) (c : Profile P) (h : Nat) {Q : Modulus}
    (s : Schedule (Residue Q)) (u : Residue Q) (claim : Air.Row (Residue Q)) :
    List (Residue Q) → Option (EarlyRows.Statement Column) := fun roots => do
  let scale := (u^s.n - 1) / Opening.count s.n
  let form := query P c s u scale
  guard (claim.add = (form .add).bias ∧ claim.mul = (form .mul).bias)
  let x := form .x
  let y := form .y
  let z := form .z
  let cast := (encoding Q).cast
  let head := RetainedOpening.weights P c.allow c.bytes cast
  let reserve := roots.flatMap fun t =>
    WireOpening.block cast 64 (scale * (t / (u-t)))
  let tail := MaskedAD.columns reserve (List.replicate (h*64) 0)
  return pack (GoldOpening.size P c h)
    (head x ++ tail .x) (head y ++ tail .y) (head z ++ tail .z)
    ⟨claim.x - x.bias,claim.y - y.bias,claim.z - z.bias⟩

def fromClaim (P : Plan) (c : Profile P) (h : Nat) {Q : Modulus}
    (s : Schedule (Residue Q)) (u : Residue Q) (claim : Air.Row (Residue Q)) :
    Option (EarlyRows.Statement Column) :=
  fromRoots P c h s u claim s.reserve

-- The padded mode consumes every spare row in the late trace, but
-- fixes only one 64-byte word per column before selecting the field.
def spares (p : Plan) := NativeProjection.size (active p + 2049) - active p
def scalarBytes (p : Plan) := payload p + 192

def firstRoot (p : Plan) (h : Nat) (sel : Selection) : Residue sel.field :=
  radix sel.passed (NativeProjection.depth (active p+h)) ^ active p

-- Compute the vanishing factor in one pass. No alignment rows
-- remain when all spare positions are reserved.
def vanishing {F : Type} [Lean.Grind.Field F] (xs : List F) (u : F) :=
  xs.foldl (fun acc x => acc * (u-x)) 1

def corrected {F : Type} [Lean.Grind.Field F] (xs : List F) (u : F)
    (v : Air.Row F) (r : Column → F) : Air.Row F :=
  let z := vanishing xs u
  ⟨v.x - z * r .x, v.y - z * r .y, v.z - z * r .z, v.add, v.mul⟩

def deriveScalar (p : Plan) (h : Nat) (sel : Selection) (t : NativeFri.Transcript sel.field)
    (r : Column → Residue sel.field) : Option (EarlyRows.Statement Column) :=
  if h = spares p then
    let s := schedule p h sel
    let v := corrected s.active t.outside t.claim r
    fromRoots (ring p) (CompareWidths.profile p) 1 s t.outside v [firstRoot p h sel]
  else none

def derive (p : Plan) (h : Nat) (s : Selection) (t : NativeFri.Transcript s.field) :
    Option (EarlyRows.Statement Column) :=
  let rows := active p + h
  if rows ≤ NativeProjection.size rows then
    fromClaim (ring p) (CompareWidths.profile p) h (schedule p h s) t.outside t.claim
  else none

theorem lengths (p : Plan) (h : Nat) (s : Selection)
    (room : active p + h ≤ NativeProjection.size (active p + h)) :
    (schedule p h s).active.length = active p ∧
    (schedule p h s).reserve.length = h := by
  simp only [schedule,List.length_take,List.length_drop,NativeProjection.roots,
    Coset.points,List.length_map,List.length_range]
  omega

private theorem restore {α β : Type} [DecidableEq α] {keys : List α} {vals : List β}
    (z : β) (same : keys.length = vals.length) (nd : keys.Nodup) :
    keys.map (fun i => ((keys.zip vals).lookup i).getD z) = vals := by
  induction keys generalizing vals with
  | nil => cases vals <;> first | rfl | contradiction
  | cons k ks ih =>
    cases vals with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      simp only [List.length_cons,Nat.succ.injEq] at same
      simp only [List.zip_cons_cons,List.map_cons,List.lookup_cons_self,Option.getD_some,
        List.cons.injEq,true_and]
      refine Eq.trans (List.map_congr_left ?_) (ih same tail)
      intro i hi
      have ne : i ≠ k := fun eq => fresh (eq ▸ hi)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]

theorem schedule_spec (p : Plan) (h : Nat) (sel : Selection)
    (room : active p + h ≤ NativeProjection.size (active p + h))
    (small : NativeProjection.depth (active p + h) ≤ 127) :
    let s := schedule p h sel
    s.Valid ∧ s.active.map s.selectors = MaskedWire.selectors (MaskedSound.layout p) ∧
    s.n = NativeProjection.size (active p + h) ∧ s.roots = NativeProjection.roots sel (active p + h) := by
  let s := schedule p h sel
  let used := active p + h
  obtain ⟨count,reserve⟩ := lengths p h sel room
  have size : s.n = NativeProjection.size used := by
    unfold s Schedule.n
    rw [count,reserve]
    rfl
  have order : s.roots = NativeProjection.roots sel used := by
    simp only [s,Schedule.roots,schedule,List.append_assoc,← List.drop_drop,
      List.take_append_drop]
    rfl
  have width : NativeProjection.size used = 2 * 2^NativeProjection.depth used := by
    have power : 2^((NativeProjection.size used).log2 + 2) = NativeProjection.size used * 4 :=
      Merkle.Batch.rate_four (active p) h
    have lower : 2 ≤ NativeProjection.size used := Nat.le_max_left ..
    have le : 1 ≤ (NativeProjection.size used).log2 := by
      apply Nat.le_of_not_gt
      intro no
      rw [show (NativeProjection.size used).log2 = 0 by omega] at power
      omega
    unfold NativeProjection.depth
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel le]
    rw [Nat.pow_add] at power
    omega
  have roots : Extraction.Roots s.n s.roots := by
    rw [order,size]
    unfold NativeProjection.roots
    rw [width]
    exact Coset.trace_roots (checked_odd sel.passed) (checked_radix sel.passed small)
  refine ⟨⟨roots,by simp [schedule],by simp [schedule]⟩,?_,size,order⟩
  apply restore
  · simpa only [MaskedWire.selectors,List.length_map] using count
  · exact (List.nodup_append.mp (List.nodup_append.mp roots.distinct).1).1

variable {P : Plan} {c : Profile P} {h : Nat} {sel : Selection}
  {s : Schedule (Residue sel.field)} {u : Residue sel.field}

-- Drop the all-zero lane suffix of MaskedAD without ever allocating it.
private theorem compact (P : Plan) (c : Profile P) (count : s.reserve.length = h)
    (u : Residue sel.field) (j : Column) :
    GoldSound.weights P c h sel s u j =
      RetainedOpening.request P c.allow c.bytes (encoding sel.field).cast s.n s.active u
        (MaskedAD.slot j) ++
      MaskedAD.columns (MaskedAD.reserve (encoding sel.field).cast s.n u s.reserve)
        (List.replicate (h*64) 0) j := by
  have eq := (GoldOpening.shape P c count (encoding sel.field).cast u j).2
  rw [MaskedAD.request,← List.append_assoc] at eq
  exact List.append_cancel_right eq.symm

private theorem packed (P : Plan) (c : Profile P) (sel : Selection)
    (s : Schedule (Residue sel.field)) (u : Residue sel.field)
    (a : WireOpening.Reply (Residue sel.field)) :
    let w := GoldSound.weights P c h sel s u
    pack (GoldOpening.size P c h) (w .x) (w .y) (w .z) a =
      GoldSample.statement P c h sel s u a := by
  unfold GoldSample.statement EarlyRows.statement pack
  dsimp only
  congr 1
  funext j i
  cases j <;> rfl

-- Exact correspondence with the formal statement, including the two
-- selector checks and the three affine offsets in the late claim.
theorem fromClaim_iff (count : s.reserve.length = h) (v : Air.Row (Residue sel.field))
    (r : EarlyRows.Statement Column) :
    fromClaim P c h s u v = some r ↔
      let cast := (encoding sel.field).cast
      let query := Rows.query cast (.retained P c) s.n s.active u
      v.add = (query .add).bias ∧ v.mul = (query .mul).bias ∧
      r = GoldSample.statement P c h sel s u (MaskedWire.recover s cast (.retained P c) u v) := by
  dsimp only
  rw [← packed P c sel s u]
  simp only [compact P c count]
  simp only [fromClaim,fromRoots,guard]
  split
  · rename_i yes
    exact ⟨fun eq => ⟨yes.1,yes.2,(Option.some.inj eq).symm⟩,fun ⟨_,_,eq⟩ => by rw [eq]; rfl⟩
  · rename_i no
    exact ⟨(fun eq => nomatch eq),fun ⟨a,b,_⟩ => (no ⟨a,b⟩).elim⟩

-- The selector equations and the three recovered offsets determine
-- exactly one five-slot claim in both modes.
private theorem recovered {F : Type} [Lean.Grind.Field F] [DecidableEq F]
    (s : Schedule F) (cast : Nat → F) (layout : Rows) (u : F) (v : Air.Row F)
    (stmt : WireOpening.Reply F → EarlyRows.Statement Column) (out : EarlyRows.Statement Column) :
    let f := Rows.query cast layout s.n s.active u
    v.add = (f .add).bias ∧ v.mul = (f .mul).bias ∧
      out = stmt (MaskedWire.recover s cast layout u v) ↔
    ∃ a, (fun j => Extraction.column (fun _ => v) j u) =
        Rows.claims cast layout s.n s.active u a ∧ out = stmt a := by
  intro f
  constructor
  · rintro ⟨ha,hm,eq⟩
    refine ⟨_,?_,eq⟩
    funext j
    change Extraction.column (fun _ => v) j u = (f j).bias + _
    have cancel (x b : F) : x = b + (x-b) := by grind
    cases j
    · exact cancel _ _
    · exact cancel _ _
    · exact cancel _ _
    · exact ha.trans (Lean.Grind.Semiring.add_zero _).symm
    · exact hm.trans (Lean.Grind.Semiring.add_zero _).symm
  · rintro ⟨a,eq,rfl⟩
    have hit (j) : Extraction.column (fun _ => v) j u = (f j).bias + a.get j := congrFun eq j
    have ha := hit .add
    have hm := hit .mul
    simp only [WireOpening.Reply.get,Lean.Grind.Semiring.add_zero] at ha hm
    refine ⟨ha,hm,congrArg stmt ?_⟩
    have hx := hit .x
    have hy := hit .y
    have hz := hit .z
    cases a
    simp only [Extraction.column,WireOpening.Reply.get,MaskedWire.recover,f] at hx hy hz ⊢
    congr 1 <;> grind

theorem derive_iff (p : Plan) (h : Nat) (sel : Selection) (t : NativeFri.Transcript sel.field)
    (r : EarlyRows.Statement Column) :
    derive p h sel t = some r ↔
      let sched := schedule p h sel
      active p + h ≤ NativeProjection.size (active p + h) ∧
      ∃ a, t.claimAt = Rows.claims (encoding sel.field).cast (MaskedSound.layout p)
          sched.n sched.active t.outside a ∧
        r = GoldSample.statement (ring p) (CompareWidths.profile p) h sel sched t.outside a := by
  dsimp only [derive]
  split
  · rename_i room
    rw [fromClaim_iff (lengths p h sel room).2, and_iff_right room]
    let sched := schedule p h sel
    exact recovered sched (encoding sel.field).cast (MaskedSound.layout p) t.outside t.claim
      (GoldSample.statement (ring p) (CompareWidths.profile p) h sel sched t.outside) r
  · rename_i no
    simp only [no, false_and, reduceCtorEq]


theorem spares_spec (p : Plan) :
    2049 ≤ spares p ∧ NativeProjection.size (active p + spares p) = active p + spares p := by
  let n := active p + 2049
  have lo : n ≤ NativeProjection.size n :=
    (FriSize.padded_to (Nat.succ_pos n.log2) n (Nat.le_of_lt Nat.lt_log2_self)).1
  have rows : active p + spares p = NativeProjection.size n := by
    unfold spares n at *
    omega
  have enough : 2049 ≤ spares p := by unfold n at *; omega
  have high : 1 ≤ (NativeProjection.size n).log2 :=
    (Nat.le_log2 (by unfold n at *; omega)).mpr (by unfold n at *; omega)
  have eq : 2^((NativeProjection.size n).log2) = NativeProjection.size n := by
    have pow : 2^((NativeProjection.size n).log2 + 2) = NativeProjection.size n * 4 :=
      Merkle.Batch.rate_four (active p) 2049
    rw [Nat.pow_add] at pow
    omega
  obtain ⟨l,h⟩ := FriSize.padded_to high _ (Nat.le_of_eq eq.symm)
  rw [eq] at h
  exact ⟨enough,by rw [rows]; exact Nat.le_antisymm h l⟩

theorem scalar_layout (p : Plan) (sel : Selection) :
    let h := spares p
    let s := schedule p h sel
    s.alignment = [] ∧ ∃ tail, s.reserve = firstRoot p h sel :: tail := by
  obtain ⟨pos,eq⟩ := spares_spec p
  let rs := NativeProjection.roots sel (active p + spares p)
  have size : rs.length = active p + spares p :=
    (Coset.length _ _ _).trans eq
  have lt : active p < rs.length := by omega
  constructor
  · exact List.drop_eq_nil_of_le (Nat.le_of_eq size)
  · have first : rs[active p] = firstRoot p (spares p) sel := by
      simp [rs,NativeProjection.roots,Coset.points,firstRoot,Lean.Grind.Semiring.one_mul]
    change ∃ tail, (rs.drop (active p)).take (spares p) = _ :: tail
    rw [List.drop_eq_getElem_cons lt,first]
    cases h : spares p with
    | zero => omega
    | succ n => exact ⟨_,rfl⟩

private theorem factors {F : Type} [Lean.Grind.Field F] (xs : List F) (u a : F) :
    xs.foldl (fun acc x => acc * (u-x)) a = a * Streaming.factors xs u := by
  induction xs generalizing a with
  | nil => simp [Streaming.factors]; grind
  | cons x xs ih => rw [List.foldl_cons,ih,Streaming.factors]; grind

theorem corrected_eq {F : Type} [Lean.Grind.Field F] (s : Schedule F)
    (empty : s.alignment = []) (u : F) (v : Air.Row F) (r : Column → F) :
    (fun j => Extraction.column (fun _ => corrected s.active u v r) j u) =
      ScaledMix.reduced s u (fun j => Extraction.column (fun _ => v) j u) r := by
  have factor : vanishing s.active u = ReserveFactor.Z s u := by
    rw [ReserveFactor.Z,empty,List.append_nil,vanishing,factors,Lean.Grind.Semiring.one_mul]
  funext j
  cases j <;> simp only [Extraction.column,corrected,factor,ScaledMix.reduced,
    ScaledMix.adjust] <;> grind

private theorem scalarPacked (p : Plan) (sel : Selection)
    (s : Schedule (Residue sel.field)) (b u : Residue sel.field)
    (a : WireOpening.Reply (Residue sel.field)) :
    let w := ScalarSound.weights p sel s b u
    pack (scalarBytes p) (w .x) (w .y) (w .z) a =
      EarlyRows.statement (scalarBytes p) sel.field w (fun j => a.get (MaskedAD.slot j)) := by
  unfold EarlyRows.statement pack
  dsimp only
  congr 1
  funext j i
  cases j <;> rfl

private theorem scalar_claim (p : Plan) (sel : Selection)
    (s : Schedule (Residue sel.field)) (b u : Residue sel.field)
    (v : Air.Row (Residue sel.field)) (out : EarlyRows.Statement Column) :
    fromRoots (ring p) (CompareWidths.profile p) 1 s u v [b] = some out ↔
      let cast := (encoding sel.field).cast
      let f := Rows.query cast (MaskedSound.layout p) s.n s.active u
      let a := MaskedWire.recover s cast (MaskedSound.layout p) u v
      v.add = (f .add).bias ∧ v.mul = (f .mul).bias ∧
      out = EarlyRows.statement (scalarBytes p) sel.field (ScalarSound.weights p sel s b u)
        (fun j => a.get (MaskedAD.slot j)) := by
  dsimp only
  rw [← scalarPacked p sel s b u]
  simp only [fromRoots,guard,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  split
  · rename_i yes
    exact ⟨fun eq => ⟨yes.1,yes.2,(Option.some.inj eq).symm⟩,fun ⟨_,_,eq⟩ => by rw [eq]; rfl⟩
  · rename_i no
    exact ⟨(fun eq => nomatch eq),fun ⟨a,b,_⟩ => (no ⟨a,b⟩).elim⟩

theorem deriveScalar_iff (p : Plan) (h : Nat) (sel : Selection) (t : NativeFri.Transcript sel.field)
    (r : Column → Residue sel.field) (out : EarlyRows.Statement Column) :
    deriveScalar p h sel t r = some out ↔
      let s := schedule p h sel
      h = spares p ∧
      ∃ a, ScaledMix.reduced s t.outside t.claimAt r =
          Rows.claims (encoding sel.field).cast (MaskedSound.layout p) s.n s.active t.outside a ∧
        out = EarlyRows.statement (scalarBytes p) sel.field
          (ScalarSound.weights p sel s (firstRoot p h sel) t.outside)
          (fun j => a.get (MaskedAD.slot j)) := by
  dsimp only [deriveScalar]
  split
  · rename_i eq
    subst h
    let sched := schedule p (spares p) sel
    let b := firstRoot p (spares p) sel
    let v := corrected sched.active t.outside t.claim r
    let stmt := fun a : WireOpening.Reply (Residue sel.field) =>
      EarlyRows.statement (scalarBytes p) sel.field (ScalarSound.weights p sel sched b t.outside)
        (fun j => a.get (MaskedAD.slot j))
    rw [scalar_claim p sel sched b t.outside v out,and_iff_right rfl]
    have h := recovered sched (encoding sel.field).cast (MaskedSound.layout p)
      t.outside v stmt out
    dsimp only [v] at h
    rw [corrected_eq sched (scalar_layout p sel).1] at h
    exact h
  · rename_i no
    simp only [no,false_and,reduceCtorEq]


-- A small arithmetic control. With two roots, u=3 and b=1 the
-- Lagrange basis has value 2. An empty active prefix gives Z(u)=1.
#guard Id.run do
  let p : Plan := ⟨16,[],[]⟩
  let s : Schedule Goldilocks.F := ⟨[],[1,-1],[],fun _ => (0,0),[],[]⟩
  let claim : Air.Row Goldilocks.F := ⟨7,11,13,0,0⟩
  let r : Column → Goldilocks.F := fun j => match j with
    | .x => 2 | .y => 3 | .z => 5
  let v := corrected s.active 3 claim r
  let build := fun row => fromRoots (ring p) (CompareWidths.profile p) 1 s 3 row [1]
  let some a := build v | return false
  return scalarBytes p == 192 && spares p == 4096 && a.bytes == 192 &&
    a.reply .x == 5 && a.reply .y == 8 && a.reply .z == 8 &&
    a.coeff .x 0 == 2 && a.coeff .x 1 == 512 && a.coeff .y 0 == 0 &&
    a.coeff .y 64 == 2 && a.coeff .z 128 == 2 && a.coeff .z 192 == 0 &&
    (build {v with add := 1}).isNone && (build {v with mul := 1}).isNone

#guard
  let p := Lowering.compile (Triangle.program 256)
  let used := active p + spares p
  scalarBytes p == 202 && used == 4096 && vanishing ([1,2] : List Rat) 5 == 12

#print axioms spares_spec
#print axioms scalar_layout
#print axioms corrected_eq
#print axioms deriveScalar_iff

#print axioms coordinate_bytes
#print axioms schedule_spec
#print axioms derive_iff

end No.GoldRequest
