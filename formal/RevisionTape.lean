import RevisionExact
import CurrentSweep

/- The borrowed and packed readers need only agree where the affine
   tape actually reads its inputs. Reconstructed affine destinations
   can differ between them, even for the expanded layout. -/
namespace No.TapeRevision
open Record RecordLimbs AffineTape Wiring ResidualSweep SlotSweep

variable {p : Plan} {n : Nat} {data : Data}

theorem Ready.packed (ok : Ready p n data) :
    ∃ t, Inputs.build .affine n p (Inputs.buffer .affine p (declarations p n data)) = some t ∧
      ∀ i ∉ (Boundary.definitions .affine p).map Def.z, load p n data i = t.read i := by
  obtain ⟨t,start,aligned⟩ := Inputs.from_full ok.width ok.prepare .affine
  refine ⟨t,start,?_⟩
  intro i outside
  have hit := aligned i outside
  rw [reads] at hit
  exact Option.some.inj ((ok.loaded i).symm.trans hit)

variable {F : Type} [Lean.Grind.Field F] {u v : Nat → F} {ds : List Def}

private def Same (ds : List Def) (u v : Nat → F) :=
  ∀ i ∉ ds.map Def.z, u i = v i

-- Prefill consults only fresh inputs. The remainder of the forward
-- transfer uses the local buffer, including the result of this row.
omit [Lean.Grind.Field F] in
private theorem prefill_same (c : Colors) (x : Access) (fresh : Nat → Bool)
    (eq : ∀ i, fresh i → u i = v i) (buf : Array F) :
    prefill c x fresh u buf = prefill c x fresh v buf := by
  have atId (i) (mem : i ∈ starts fresh [] x.reads) := eq i (first_read.mp mem).2.1
  let ids := starts fresh [] x.reads
  change ids.foldl (fun a i => a.setIfInBounds (c.slot i) (u i)) buf =
    ids.foldl (fun a i => a.setIfInBounds (c.slot i) (v i)) buf
  change ∀ i ∈ ids, u i = v i at atId
  clear_value ids
  induction ids generalizing buf with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp atId
    simp only [List.foldl_cons,head]
    exact ih _ more

private theorem run_same (same : Same ds u v) (c : Colors)
    (emit : Nat × Event → (Nat → F) → α → α) (finish : α) (buf : Array F)
    (es : List (Nat × Event)) (ok : ∀ x ∈ es, x.2.action.Valid ds) :
    CurrentSweep.run c u emit finish buf es = CurrentSweep.run c v emit finish buf es := by
  induction es generalizing buf with
  | nil => rfl
  | cons a es ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
    have step : CurrentSweep.advance c u buf a = CurrentSweep.advance c v buf a := by
      have stage := prefill_same c (access a.2) a.2.action.retire
        (fun i hi => same i (first.2 i hi)) buf
      simp [CurrentSweep.advance,CurrentSweep.stage,stage]
    rw [CurrentSweep.run,CurrentSweep.run,step,ih _ tail]

private theorem release_same (fresh : Nat → Bool) (eq : ∀ i, fresh i → u i = v i)
    (a : Form F) (width : Nat) :
    specialize width fresh u a = specialize width fresh v a := by
  let weights := fun i => if fresh i then a.coeff i else 0
  have equal : dot u weights width = dot v weights width := by
    induction width with
    | zero => rfl
    | succ k ih =>
      rw [dot,dot,ih]
      cases h : fresh k with
      | true => rw [eq k h]
      | false => simp [weights,h]; grind
  unfold specialize
  rw [show (fun i => if fresh i then a.coeff i else 0) = weights from rfl,equal]

-- The reverse transfer consults only the retiring inputs and the
-- literal coefficient of a scale. All other values are adjoints.
private theorem action_same {fixed : Nat → Bool} {width : Nat} {t : LiveTape.Action}
    (region : Region ds width fixed) (same : Same ds u v)
    (ok : t.Valid ds) (a : Form F) :
    t.apply width u a = t.apply width v a := by
  have transfer : t.transfer u a = t.transfer v a := by
    unfold LiveTape.Action.transfer
    cases h : t.defn with
    | none => rfl
    | some d =>
      by_cases add : d.op = .add
      · simp [back,add]
      have eq := same d.y (region.retained _ (region.scales d (ok.1 _ h) add))
      simp [back,eq]
  rw [LiveTape.Action.apply,LiveTape.Action.apply,transfer]
  exact release_same _ (fun i hi => same i (ok.2 i hi)) _ _

private theorem physical_same {fixed : Nat → Bool} {width : Nat}
    (region : Region ds width fixed) (same : Same ds u v)
    (c : Colors) (m : Mode) (ts : List (Event × F))
    (ok : ∀ x ∈ ts, x.1.action.Valid ds) :
    physical c (.fused m u (fun _ => none)) width ts =
    physical c (.fused m v (fun _ => none)) width ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨h,tail⟩ := List.forall_mem_cons.mp ok
    have step : (Pass.fused m u (fun _ => none)).apply width t =
        (Pass.fused m v (fun _ => none)).apply width t := by
      funext a
      exact action_same region same h _
    simp only [physical,List.foldr_cons,step] at ih ⊢
    rw [ih tail]

def forward (p : Plan) (c : Colors) (mode : Mode) (j : Extraction.Slot) (input : Nat → F) :=
  let es := timeline p.slots.toArray j p.gates ∅ []
  CurrentSweep.run c input (CurrentSweep.emit mode) [] (Array.replicate c.peak 0)
    ((CurrentSweep.indices p.gates).zip es)

def reverse (p : Plan) (c : Colors) (mode : Mode) (j : Extraction.Slot)
    (ws : List F) (input : Nat → F) :=
  let es := timeline p.slots.toArray j p.gates ∅ []
  (FusedSweep.pair mode es ws).map fun ts =>
    physical c (.fused mode input (fun _ => none)) p.slots.length ts

-- The choice of projection is local to this proof. Preserve the
-- complete physical reverse state and wrong-weight rejection as well.
theorem borrowed (ok : Ready p n data) :
    ∃ table, Inputs.build .affine n p (Inputs.buffer .affine p (declarations p n data)) = some table ∧
    ∀ (cast : Words → F) c mode j,
      let a := cast ∘ load p n data
      let b := cast ∘ table.read
      forward p c mode j a = forward p c mode j b ∧
      ∀ ws, reverse p c mode j ws a = reverse p c mode j ws b := by
  obtain ⟨table,packed,reads⟩ := ok.packed
  refine ⟨table,packed,?_⟩
  intro cast c mode j a b
  have same : Same (Boundary.definitions .affine p) a b :=
    fun i hi => congrArg cast (reads i hi)
  constructor
  · apply run_same same
    intro x mem
    exact valid_action ok.scope (List.of_mem_zip mem).2
  intro ws
  simp only [reverse]
  cases pairs : FusedSweep.pair mode (timeline p.slots.toArray j p.gates ∅ []) ws with
  | none => rfl
  | some ts =>
    refine congrArg some (physical_same (Boundary.region p ok.scope) same c mode ts ?_)
    intro x mem
    apply valid_action (j:=j) ok.scope
    rw [← FusedSweep.paired pairs]
    exact List.mem_map_of_mem mem

#print axioms Ready.packed
#print axioms borrowed
end No.TapeRevision
