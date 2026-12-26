import MatrixCheck
import MaskedMix
import RetainedSound

/- A conditional frequency argument for one compact message. The table
   and mask oracle are fixed within each field. Different outside points
   describe alternative executions, each with its own observation list. -/
namespace No.MaskedSound
open Record RetainedRecord PaddingMask PublicCheck PublicMatrix PrimeField
open WireOpening (Reply)

variable {p : Rows} {h : Nat} {F K A : Type} [Lean.Grind.Field F] [DecidableEq F]
  {q : Nat} {auth : Authenticator F K A} {key : K} {x : Witness p h} {s : Schedule F}

-- Every accepted token at this key must authenticate the matrix
-- derived from the same prior message, for every possible path.
def Binding (x : Witness p h) (cast : Nat → F) (auth : Authenticator F K A) (key : K) :=
  ∀ zs : List F, zs.length = depth p.plan h+3 →
    let pt := WireMatrix.point 6 (cast 256) ++ zs
    ∀ v token, auth key pt v token = true → v = WireSumcheck.evaluate (matrix cast (frame x)) pt

-- Fix all five claims and the reply before the batching draws.
-- This premise is strictly stronger than one successful path.
def Often (p : Rows) (h : Nat) (s : Schedule F) (e : Air.Encoding F q)
    (auth : Authenticator F K A) (key : K) (u : F) (claim : Extraction.Slot → F) :=
  let d := depth p.plan h
  ∃ (observed : List F) (reply : Reply F) (Ω : Type) (tapes : List Ω)
    (path : Ω → List F) (packets : Ω → Packet F A) (issue : Issue F),
    WireSumcheck.Draws q (d+3+2) tapes path ∧
    (∀ ω ∈ tapes, issued issue (packets ω) (path ω)) ∧
    (1+2*(d+3)) * tapes.length < q * Distance.count tapes (fun ω =>
      MatrixCheck.verify {s with points := observed} auth key p h e.cast u claim reply
        (packets ω) (path ω) = true)

theorem claims {k a w} (passed : PrimeCheck.test k a = some w)
    (e : Air.Encoding F (PrimeCheck.modulus k)) (valid : Valid p.plan)
    (count : s.reserve.length = h) (binding : Binding x e.cast auth key)
    {u : F} {claim : Extraction.Slot → F} (hit : Often p h s e auth key u claim) :
    claim = Rows.claims e.cast p s.n s.active u
      (MaskedWire.respond s x.record e.cast (coins x s e.cast count) u) := by
  obtain ⟨observed,reply,Ω,tapes,path,packets,issue,draws,causal,many⟩ := hit
  let run := {s with points := observed}
  have somePath : ∃ ω ∈ tapes, MatrixCheck.verify run auth key p h e.cast u claim reply
      (packets ω) (path ω) = true := by
    apply Classical.byContradiction
    intro no
    rw [Distance.count_zero (fun ω mem yes => no ⟨ω,mem,yes⟩),Nat.mul_zero] at many
    exact Nat.not_lt_zero _ many
  obtain ⟨ω,_,ok⟩ := somePath
  have lay := (MatrixCheck.required run auth key ok).2.1
  have eq : reply = MaskedWire.respond run x.record e.cast (coins x run e.cast count) u := by
    apply Classical.byContradiction
    intro wrong
    refine Nat.not_le.mpr many (MatrixCheck.sound passed e run auth key x valid lay count
      (fun _ m => m = frame x) rfl ?_ wrong issue draws causal claim)
    rintro _ rfl
    exact binding
  obtain ⟨_,_,_,acc⟩ := (MatrixCheck.verify_iff passed e run auth key).mp ok
  rw [eq] at acc
  generalize path ω = seq at acc
  rcases seq with _ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩ <;> try exact False.elim acc
  exact acc.2.1

-- All challenges here are in one selected field. The path tapes
-- and observations may depend on u. The same M, t, schedule of roots,
-- interpretation of the public claims serve every such branch.
def Trials (p : Rows) (h : Nat) (sel : NativeProjection.Selection)
    (evidence : Schedule (Residue sel.field) → Residue sel.field →
      (Extraction.Slot → Residue sel.field) → Prop) : Prop :=
  let R := Residue sel.field
  ∃ (s : Schedule R) (pairs us : List R) (M : R → R) (t : R → Air.Row R),
    s.Valid ∧ s.reserve.length = h ∧
    s.active.map s.selectors = MaskedWire.selectors p ∧
    pairs.length = 2*s.n ∧ Extraction.Domain s.n (Combined.domain pairs) ∧
    us.Nodup ∧ s.n ≤ us.length ∧
    (∀ u ∈ us, u^s.n ≠ 1 ∧ ∀ z ∈ Combined.domain pairs, z ≠ u) ∧
    ∀ u ∈ us, ∃ claim, evidence s u claim ∧ MaskedMix.Heavy M s.n pairs t u claim

def Runs (p : Rows) (h : Nat) (sel : NativeProjection.Selection)
    (auth : Authenticator (Residue sel.field) K A) (key : K) : Prop :=
  Trials p h sel (fun s u claim => Often p h s (encoding sel.field) auth key u claim)

def Frequent (x : Witness p h) (sel : NativeProjection.Selection) : Prop :=
  ∃ (K A : Type) (auth : Authenticator (Residue sel.field) K A) (key : K),
    Binding x (encoding sel.field).cast auth key ∧ Runs p h sel auth key

theorem active_of_trials {sel : NativeProjection.Selection} {evidence}
    (trials : Trials p h sel evidence)
    (correct : ∀ s : Schedule (Residue sel.field), s.Valid →
      ∀ (count : s.reserve.length = h) (u : Residue sel.field), u^s.n ≠ 1 →
      ∀ claim, evidence s u claim →
        let cast := (encoding sel.field).cast
        claim = Rows.claims cast p s.n s.active u
          (MaskedWire.respond s x.record cast (coins x s cast count) u)) :
    Air.Valid ((Residual.active p.residuals).map
      (Wiring.gather ((encoding sel.field).cast ∘ values x.record.words))) := by
  obtain ⟨s,pairs,us,M,t,layout,count,order,arity,dom,sep,many,away,heavy⟩ := trials
  let e := encoding sel.field
  let c := coins x s e.cast count
  obtain ⟨data,bridge⟩ := MaskedWire.bridge s layout order x.record e
  obtain ⟨rows,_,_,answer⟩ := bridge c
  have constraints : Air.Valid (s.roots.map (s.table data c)) := by
    apply MaskedMix.constraints (M:=M) (t:=t) arity (checked_odd sel.passed) dom layout.domain
      sep many away
    intro u hu
    obtain ⟨claim,hit,mix⟩ := heavy u hu
    have eq : claim = Extraction.expected s.n s.roots (s.table data c) u := by
      rw [correct s layout count u (away u hu).1 claim hit]
      funext j
      have outside := (away u hu).1
      rw [answer u outside,Extraction.expected,Opening.eval _ _ layout.domain.roots outside]
      cases j <;> rfl
    exact eq ▸ mix
  rw [← rows]
  simp only [Schedule.roots,List.map_append] at constraints
  exact fun r mem => constraints r (List.mem_append_left _ (List.mem_append_left _ mem))

theorem active {sel} (valid : Valid p.plan) (frequent : Frequent x sel) :
    Air.Valid ((Residual.active p.residuals).map
      (Wiring.gather ((encoding sel.field).cast ∘ values x.record.words))) := by
  obtain ⟨_,_,_,_,binding,runs⟩ := frequent
  apply active_of_trials runs
  exact fun _ _ count _ _ _ hit => claims sel.passed _ valid count binding hit

abbrev layout (P : Plan) := Rows.retained (Compare.compile P) (CompareWidths.profile P)

variable {P : Plan} {header b : Encoding.Bytes} {w : Witness (layout P) h}

def FrequentAt (w : Witness (layout P) h) (q : Nat) :=
  ∃ sel : NativeProjection.Selection, sel.field.q = q ∧ Frequent w sel

theorem selection (sel : NativeProjection.Selection) : Candidates.Certified sel.field.q := by
  exact ⟨[(sel.k,sel.a)],⟨1,sel.field.q,sel.w⟩,by
    simp only [Candidates.select,Candidates.selectFrom,sel.passed]
    rfl,rfl⟩

theorem certified (frequent : FrequentAt w q) : Candidates.Certified q := by
  obtain ⟨sel,rfl,_⟩ := frequent
  exact selection sel

theorem pass_of_active (ok : Valid P) {sel : NativeProjection.Selection}
    (read : reconstructWith (Compare.compile P) (CompareWidths.profile P) b =
      some (w.record.inputs,w.record.words))
    (valid : Air.Valid ((Residual.active (layout P).residuals).map
      (Wiring.gather ((encoding sel.field).cast ∘ values w.record.words)))) :
    Bridge.Pass (Compare.compile P).gates (values w.record.words)
      (fun i => values w.record.words i % sel.field.q) sel.field.q := by
  let e := encoding sel.field
  let v := values w.record.words
  let f := fun i => v i % sel.field.q
  have link : Bridge.Linked (Compare.compile P).gates v f sel.field.q := fun _ _ _ _ => rfl
  apply (Residual.split_pass_iff (AffinePartition.partition _ (CompareWidths.profile P).allow)
    w.record.omitted link).mpr
  have side := (compiledWith ok read).2.1
  refine (Air.trace_iff e (gs:=(layout P).residuals) (fun _ _ _ _ => rfl) [] (by simp)).mpr
    ⟨side,?_⟩
  have eq : e.cast ∘ f = e.cast ∘ v :=
    funext fun i => (e.eq _ _).mpr (Nat.mod_mod _ _)
  rw [eq,List.append_nil,← Wiring.layout_agrees]
  exact valid

theorem pass (ok : Valid P)
    (read : decodeCompact (Compare.compile P) (CompareWidths.profile P) h header b = some w)
    (frequent : FrequentAt w q) :
    Bridge.Pass (Compare.compile P).gates (values w.record.words)
      (fun i => values w.record.words i % q) q := by
  obtain ⟨sel,rfl,hit⟩ := frequent
  exact pass_of_active ok (compact_record read) (active ok.compile hit)

def Correct (w : Witness (layout P) h) :=
  let n := P.slots.count none
  check P (w.record.inputs.take n) = true ∧
    w.record.inputs.drop n = Compare.witness (values (w.record.words.take P.slots.length)) P.gates

-- No validity assumption on comparisons, omitted results or residuals.
-- All integer projection accounting is shared with the retained bound.
theorem count {qs : List Nat} (ok : Valid P)
    (read : decodeCompact (Compare.compile P) (CompareWidths.profile P) h header b = some w)
    (bad : ¬Correct w) (distinct : qs.Nodup) (passes : ∀ q ∈ qs, FrequentAt w q) :
    qs.length ≤ RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) :=
  RetainedSound.count_of_pass ok (compact_record read) bad distinct
    (fun q hq => certified (passes q hq)) (fun q hq => ⟨_,pass ok read (passes q hq)⟩)

theorem accepted {qs : List Nat} (ok : Valid P)
    (read : decodeCompact (Compare.compile P) (CompareWidths.profile P) h header b = some w)
    (distinct : qs.Nodup) (passes : ∀ q ∈ qs, FrequentAt w q)
    (many : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) < qs.length) :
    Correct w :=
  Classical.byContradiction fun bad => Nat.not_le.mpr many (count ok read bad distinct passes)

-- One characteristic when the public projection cap vanishes.
-- The hypotheses at that characteristic still quantify over many
-- outside points and fresh paths, even for a single fixed message.
theorem accepted_one (ok : Valid P)
    (read : decodeCompact (Compare.compile P) (CompareWidths.profile P) h header b = some w)
    (zero : RetainedBound.cap (Compare.compile P) (CompareWidths.profile P) = 0)
    {sel : NativeProjection.Selection} (frequent : Frequent w sel) : Correct w :=
  accepted (qs:=[sel.field.q]) ok read (by simp)
    (by simpa using (show FrequentAt w sel.field.q from ⟨sel,rfl,frequent⟩)) (by simp [zero])

#print axioms claims
#print axioms active_of_trials
#print axioms pass_of_active
#print axioms active
#print axioms certified
#print axioms pass
#print axioms count
#print axioms accepted
#print axioms accepted_one
end No.MaskedSound
