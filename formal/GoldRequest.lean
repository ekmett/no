import GoldSample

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

def fromClaim (P : Plan) (c : Profile P) (h : Nat) {Q : Modulus}
    (s : Schedule (Residue Q)) (u : Residue Q) (claim : Air.Row (Residue Q)) :
    Option (EarlyRows.Statement Column) := do
  let scale := (u^s.n - 1) / Opening.count s.n
  let form := query P c s u scale
  guard (claim.add = (form .add).bias ∧ claim.mul = (form .mul).bias)
  let x := form .x
  let y := form .y
  let z := form .z
  let cast := (encoding Q).cast
  let head := RetainedOpening.weights P c.allow c.bytes cast
  let reserve := s.reserve.flatMap fun t =>
    WireOpening.block cast 64 (scale * (t / (u-t)))
  let tail := MaskedAD.columns reserve (List.replicate (h*64) 0)
  return pack (GoldOpening.size P c h)
    (head x ++ tail .x) (head y ++ tail .y) (head z ++ tail .z)
    ⟨claim.x - x.bias,claim.y - y.bias,claim.z - z.bias⟩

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
  simp only [fromClaim,guard]
  split
  · rename_i yes
    exact ⟨fun eq => ⟨yes.1,yes.2,(Option.some.inj eq).symm⟩,fun ⟨_,_,eq⟩ => by rw [eq]; rfl⟩
  · rename_i no
    exact ⟨(fun eq => nomatch eq),fun ⟨a,b,_⟩ => (no ⟨a,b⟩).elim⟩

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
    let cast := (encoding sel.field).cast
    let sched := schedule p h sel
    let f := Rows.query cast (MaskedSound.layout p) sched.n sched.active t.outside
    constructor
    · rintro ⟨ha,hm,eq⟩
      refine ⟨_,?_,eq⟩
      funext j
      change t.claimAt j = (f j).bias + _
      change t.claim.add = (f .add).bias at ha
      change t.claim.mul = (f .mul).bias at hm
      have cancel (x b : Residue sel.field) : x = b + (x-b) := by grind
      cases j
      · exact cancel _ _
      · exact cancel _ _
      · exact cancel _ _
      · exact ha.trans (Lean.Grind.Semiring.add_zero _).symm
      · exact hm.trans (Lean.Grind.Semiring.add_zero _).symm
    · rintro ⟨a,eq,rfl⟩
      have hit (j) : t.claimAt j = (f j).bias + a.get j := congrFun eq j
      have ha := hit .add
      have hm := hit .mul
      simp only [WireOpening.Reply.get, Lean.Grind.Semiring.add_zero] at ha hm
      refine ⟨ha,hm,?_⟩
      apply congrArg (GoldSample.statement (ring p) (CompareWidths.profile p) h sel sched t.outside)
      change a = MaskedWire.recover sched cast (MaskedSound.layout p) t.outside t.claim
      have hx := hit .x
      have hy := hit .y
      have hz := hit .z
      cases a
      simp only [NativeFri.Transcript.claimAt, Extraction.column, WireOpening.Reply.get,
        MaskedWire.recover, f] at hx hy hz ⊢
      congr 1 <;> grind
  · rename_i no
    simp only [no, false_and, reduceCtorEq]

#print axioms coordinate_bytes
#print axioms schedule_spec
#print axioms derive_iff

end No.GoldRequest
