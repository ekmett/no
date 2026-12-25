import SingleRun
import PreparedProjection
import Judgment
import SourceText

/- One linked run with the verifier's residual layout. The record stays
   fixed at its original width, including every omitted destination.
   No equation on a retained ring row is an input to the proof. -/
namespace No.ResidualRun
open Record SingleRun WireOpening

def plan (p : Plan) : Plan := { p with gates := ForwardSweep.chosen .residual p }

variable {p : Plan} {Ω : Type} {out : Ω → Bool} {s : List Ω} {A n : Nat}

/-- The same input fills all the same addresses. Only the list of gates
    changes. Its order and multiplicities are those of the public scan. -/
theorem restrict {inputs xs} (ready : prepare p inputs = some xs)
    (omitted : Accept ((Boundary.definitions .affine p).map AffineTape.Def.gate) (values xs)) :
    prepare (plan p) inputs = some xs ∧ check (plan p) inputs = check p inputs := by
  obtain ⟨bound,ranges,reads⟩ := prepare_iff.mp ready
  have kept : prepare (plan p) inputs = some xs := by
    apply prepare_iff.mpr
    refine ⟨bound,ranges,?_⟩
    intro g h
    exact reads g ((Residual.covers (Boundary.partition .affine p) g).mpr (.inr h))
  refine ⟨kept,Bool.eq_iff_iff.mpr ?_⟩
  rw [Residual.check_iff .affine ready,and_iff_right omitted]
  unfold check
  rw [kept]
  simp only [List.all_eq_true,test_iff]
  rfl

/-- Apply the one-run theorem on the smaller domain and divisor cap.
    Fixed supplies bounded preparation, omissions and exact comparisons. -/
theorem fixed (r : Fixed p) (bad : check p r.inputs = false)
    (room : 0 < 2^253 - 1 - 5*n)
    (game : Run n (Boundary.residuals p) (values r.words) out A s) :
    Bound n A (divisorCap (plan p)) out s := by
  obtain ⟨ready,same⟩ := restrict r.ready r.omitted
  exact uniform ready (same.trans bad) room game

-- Build the required table from the resident projection in the selected
-- field. Only the prover's extension t is arbitrary. On every eligible
-- outside point the five checks use the actual resident evaluation.
theorem table (r : Fixed p) {F : Type} [Lean.Grind.Field F] {q depth : Nat}
    (e : Air.Encoding F q) (odd : (2:F) ≠ 0) {xs pad pairs : List F}
    (size : xs.length = (ForwardSweep.active .residual p).length)
    (roots : Extraction.Roots n (xs ++ pad))
    (arity : pairs.length = 2*n) (domain : Extraction.Domain n (Combined.domain pairs))
    (radix : pairs.length = 2^depth) (t : F → Air.Row F) :
    let rows := (PreparedProjection.pack .residual p e.cast r.bytes).read
    ∃ a : Table F n q (Boundary.residuals p) (values r.words),
      a.rs = xs ++ pad ∧ a.pairs = pairs ∧ a.t = t ∧
      a.rs.map a.w = rows ++ List.replicate pad.length (Air.idle 0 0 0) ∧
      ∀ u, u^n ≠ 1 → ForwardSweep.evaluate rows n u xs =
        some (Extraction.expected n a.rs a.w u) := by
  intro rows
  have read : rows = (ForwardSweep.active .residual p).map
      (Wiring.gather (e.cast ∘ values r.words)) := PreparedProjection.readback ..
  have count : xs.length = rows.length := by rw [read,List.length_map,size]
  obtain ⟨w,order⟩ := ForwardSweep.prescribe
    (rows:=rows ++ List.replicate pad.length (Air.idle 0 0 0)) roots.distinct (by simp [count])
  let f := fun i => values r.words i % q
  have same : e.cast ∘ f = e.cast ∘ values r.words :=
    funext fun _ => (e.eq _ _).mpr (Nat.mod_mod _ _)
  refine ⟨⟨e,odd,f,fun _ _ _ _ => rfl,List.replicate pad.length (Air.idle 0 0 0),
    xs ++ pad,pairs,w,t,?_,?_,roots,arity,domain,depth,radix⟩,
    rfl,rfl,rfl,order,fun u away => (ForwardSweep.evaluate_eq count roots away w order).1⟩
  · rw [same,order,read,ForwardSweep.active,Wiring.layout_agrees]; rfl
  · intro row h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact ⟨rfl,rfl⟩

-- Preparation identifies one matching record for the supplied bytes.
-- Using it for a run requires fixing it before the first candidate query.
theorem prepared {F : Type} [Lean.Grind.Field F]
    {source digest nonce pin cast input} {stored : PreparedProjection.Stored F}
    (parsed : TextRecord.decodePlan source = some p)
    (hashSize : List.length digest = 32) (nonceSize : List.length nonce = 32)
    (ok : PreparedProjection.prepare .residual p digest nonce pin cast input = some stored) :
    ∃ r : Fixed p, r.planHash = digest ∧ r.nonce = nonce ∧
      input.Valid .residual r.toBounded ∧ pin r.bytes = true ∧
      stored = PreparedProjection.pack .residual p cast r.bytes ∧
      ∀ {n A : Nat} {out : Ω → Bool} {s : List Ω},
        check p r.inputs = false → 0 < 2^253 - 1 - 5*n →
        Run n (Boundary.residuals p) (values r.words) out A s →
        Bound n A (divisorCap (plan p)) out s := by
  obtain ⟨_,b,hash,salt,valid,pinned,packed⟩ :=
    (PreparedProjection.prepare_iff parsed hashSize nonceSize).mp ok
  obtain ⟨r,rfl⟩ : ∃ r : Fixed p, r.toBounded = b := by
    cases input with
    | compact data => exact ⟨b.fixed valid.2,rfl⟩
    | full ys => exact ⟨⟨b,valid.2.2 rfl,valid.2.1⟩,rfl⟩
  exact ⟨r,hash,salt,valid,pinned,packed,fun bad room game => fixed r bad room game⟩

/-- The compiled plan keeps the original inputs followed by comparison
    scratch cells. The source and annotation checks refer to the original
    plan. A false grounded query rules out every checked scratch suffix. -/
theorem compiled {source planText inputs d xs scratch}
    (decoded : SourceText.problemWith source planText inputs = some d)
    (certified : Source.certified d.query d.plan d.formula = true)
    (ready : prepare d.plan d.inputs = some xs) (positive : 0 < d.plan.width)
    (r : Fixed (Compare.compile d.plan)) (same : r.inputs = inputs ++ scratch)
    (wrong : ¬∀ v R, Source.statement d.query (values xs) v R)
    (room : 0 < 2^253 - 1 - 5*n)
    (game : Run n (Boundary.residuals (Compare.compile d.plan)) (values r.words) out A s) :
    Bound n A (divisorCap (plan (Compare.compile d.plan))) out s := by
  apply fixed r _ room game
  rw [same,← SourceText.problemWith_inputs decoded]
  cases h : check (Compare.compile d.plan) (d.inputs ++ scratch) with
  | false => rfl
  | true =>
    have accepted := ((Compare.compile_iff ready positive scratch).mp h).1
    exact False.elim (wrong fun v R => ((Source.exact certified ready v R).mp accepted).2)

/-- Normalized LF judgment for the actual lowered triangle plan. -/
theorem triangle {w} (r : Fixed (Lowering.compile (Triangle.program w)))
    (wrong : ¬∃ t, Core.Has [] t (Judgment.triple (values r.words 0) (values r.words 1) 25))
    (room : 0 < 2^253 - 1 - 5*n)
    (game : Run n (Boundary.residuals (Lowering.compile (Triangle.program w)))
      (values r.words) out A s) :
    Bound n A (divisorCap (plan (Lowering.compile (Triangle.program w)))) out s := by
  apply fixed r _ room game
  cases h : check (Lowering.compile (Triangle.program w)) r.inputs with
  | false => rfl
  | true => exact False.elim (wrong ⟨_,Judgment.record_evidence r.ready h⟩)

#print axioms restrict
#print axioms fixed
#print axioms table
#print axioms prepared
#print axioms compiled
#print axioms triangle
end No.ResidualRun
