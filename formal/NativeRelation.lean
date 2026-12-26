import NativeSearch
import SourceText

/- Public transparent natural-number queries over the supplied plan.
   Reconstruct the displayed answer from the opened declarations.
   Full records keep the native sampled check on retained arithmetic. -/
namespace No.NativeRelation
open Encoding NativeProjection NativeRetry
open PreparedProjection (Input)
open ResidualSweep (Mode)
open SourceText (Problem)

def expand (p : Record.Plan) : Input → Option (List Nat)
  | .full values => some values
  | .compact data => Boundary.reconstruct p data

def display (d : Problem) (xs : List Nat) :=
  SourceText.render d.name (Source.answer d.query xs) (d.hidden.map (Record.values xs))

-- Only the public annotation is checked here. The full input contributes
-- its supplied words and the plan's literals, without evaluating gates.
def verify (hash : NativeFri.Suite) (fuel : Nat) (source planText opening : String)
    (nonce pin : Bytes) (m : Mode) (statement : String) (proof : Bytes) : Option String := do
  let d ← SourceText.problemWith source planText []
  guard (Source.certified d.query d.plan d.formula)
  guard (NativeProjection.verify hash fuel planText opening nonce pin m statement proof)
  let input ← parseInput opening
  let values ← expand d.plan input
  let xs ← Record.fill d.plan.slots values
  return display d xs

variable {hash : NativeFri.Suite} {fuel : Nat} {source planText opening statement answer : String}
    {nonce pin proof : Bytes} {m : Mode} {p : Record.Plan} {d : Problem}
    {input : Input} {r : WireOpening.Bounded p}

structure Public (source planText opening answer : String) (m : Mode) (d : Problem)
    (input : Input) (r : WireOpening.Bounded p) : Prop where
  problem : SourceText.problemWith source planText r.inputs = some d
  plan : d.plan = p
  certified : Source.certified d.query p d.formula = true
  opened : parseInput opening = some input
  valid : input.Valid m r
  output : answer = display d r.words

structure Ground (d : Problem) (xs : List Nat) : Prop where
  statement : ∀ v R, Source.statement d.query (Record.values xs) v R
  quoted : ∀ v R, Index.holds v R (Record.values (Source.answer d.query xs)) d.query.body
  closed : Quantitative.closed (Scalar.claim (Record.values xs) d.formula) .decide = true
  judgment : Core.Has [] .decide (Scalar.claim (Record.values xs) d.formula)

theorem Ground.of_checked (cert : Source.certified d.query p d.formula = true)
    (ok : Record.check p r.inputs = true) : Ground d r.words := by
  have stmt := fun v R => ((Source.exact cert r.ready v R).mp ok).2
  have closed := ((Certification.checked_iff r.ready
    (Bool.and_eq_true_iff.mp cert).2).mp ok).2
  exact ⟨stmt,fun v R => by rw [Source.quoted]; exact stmt v R,
    closed, Quantitative.derives closed⟩

theorem Public.ground (pub : Public source planText opening answer m d input r)
    (ok : Record.check p r.inputs = true) : Ground d r.words :=
  Ground.of_checked pub.certified ok

theorem decoded {values : List Nat}
    (src : SourceText.problemWith source planText values = some d) :
    TextRecord.decodePlan planText = some d.plan := by
  simp [SourceText.problemWith,guard,Option.bind_eq_some_iff] at src
  obtain ⟨_,_,_,_,_,_,parsed,_,_,_,_,rfl⟩ := src
  exact parsed

private theorem expanded (h : input.Valid m r) : expand p input = some r.inputs := by
  cases input with
  | full _ => exact congrArg some h.1
  | compact _ => exact h.1

theorem accepted
    (ok : verify hash fuel source planText opening nonce pin m statement proof = some answer) :
    NativeProjection.verify hash fuel planText opening nonce pin m statement proof = true ∧
    ∃ (p : Record.Plan) (d : Problem) (input : Input) (r : WireOpening.Bounded p),
      TextRecord.decodePlan planText = some p ∧
      Public source planText opening answer m d input r ∧
      r.planHash = digest hash planText ∧ r.nonce = nonce ∧ hash.b3 r.bytes 32 = pin := by
  simp [verify,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d,src,cert,native,i,read,ys,full,xs,fill,rfl⟩ := ok
  obtain ⟨p,input,r,_,_,parsed,opened,planHash,salt,valid,_,pinned,_⟩ :=
    NativeProjection.accepted native
  obtain rfl := Option.some.inj (parsed.symm.trans (decoded src))
  obtain rfl := Option.some.inj (read.symm.trans opened)
  obtain rfl := Option.some.inj (full.symm.trans (expanded valid))
  obtain rfl := Option.some.inj (fill.symm.trans
    (Record.fill_iff.mpr (Record.prepare_iff.mp r.ready).1))
  exact ⟨native,_,{d with inputs := r.inputs},i,r,parsed,
    ⟨SourceText.problemWith_replace src _,rfl,cert,opened,valid,rfl⟩,planHash,salt,pinned⟩

def Proven (source planText opening answer : String) (m : Mode) (p : Record.Plan) :=
  ∃ (d : Problem) (input : Input) (r : WireOpening.Bounded p),
    Public source planText opening answer m d input r ∧ Ground d r.words

-- The existential formulation cannot change the source problem or
-- swap in another assignment to justify the displayed proposition.
theorem Public.iff_ground (pub : Public source planText opening answer m d input r) :
    Proven source planText opening answer m p ↔ Ground d r.words := by
  refine ⟨?_,fun h => ⟨_,_,_,pub,h⟩⟩
  rintro ⟨other,i,b,found,good⟩
  obtain rfl := Option.some.inj (found.opened.symm.trans pub.opened)
  have inputs := Option.some.inj ((expanded pub.valid).symm.trans (expanded found.valid))
  have same := pub.problem
  have ready := r.ready
  rw [inputs] at same ready
  rw [Option.some.inj (same.symm.trans found.problem),
    Option.some.inj (ready.symm.trans b.ready)]
  exact good

-- The concrete public annotation and query ports used for pythagoras.no.
theorem Public.triangle (pub : Public source planText opening answer m d input r)
    (shape : d.formula = Judgment.annotated)
    (args : d.query.args = [.var 0,.var 1,.lit 25]) (hidden : d.hidden = []) :
    let a := Record.values r.words 0
    let b := Record.values r.words 1
    answer = SourceText.render d.name [a,b,25] [] ∧
      (Proven source planText opening answer m p → Core.Has [] .decide (Judgment.triple a b 25)) := by
  intro a b
  constructor
  · rw [pub.output,display,Source.answer,args,hidden]; rfl
  · intro ok
    have judgment := (pub.iff_ground.mp ok).judgment
    rw [shape,Judgment.declared_claim] at judgment
    exact judgment

-- Reconstruction already checks all gates before any compact opening
-- escapes native preparation. This implication needs no oracle model.
theorem compact {data}
    (parsed : TextRecord.decodePlan planText = some p)
    (short : parseInput opening = some (.compact data))
    (ok : verify hash fuel source planText opening nonce pin m statement proof = some answer) :
    Proven source planText opening answer m p := by
  obtain ⟨_,_,d,i,r,plan,pub,_⟩ := accepted ok
  obtain rfl := Option.some.inj (plan.symm.trans parsed)
  obtain rfl := Option.some.inj (pub.opened.symm.trans short)
  exact ⟨d,_,r,pub,pub.ground pub.valid.2⟩

-- A wrong grounded answer implies a rejected assignment in the very
-- same native check. This reduction does not depend on the budget.
theorem rejected
    (parsed : TextRecord.decodePlan planText = some p)
    (ok : verify hash fuel source planText opening nonce pin m statement proof = some answer)
    (wrong : ¬Proven source planText opening answer m p) :
    NativeProjection.verify hash fuel planText opening nonce pin m statement proof = true ∧
      ∃ values, parseInput opening = some (.full values) ∧ Record.check p values = false := by
  obtain ⟨native,_,d,i,r,plan,pub,_⟩ := accepted ok
  obtain rfl := Option.some.inj (plan.symm.trans parsed)
  cases i with
  | compact data => exact False.elim (wrong ⟨_,_,_,pub,pub.ground pub.valid.2⟩)
  | full values =>
    refine ⟨native,values,pub.opened,?_⟩
    rw [pub.valid.1]
    exact Bool.eq_false_iff.mpr fun yes => wrong ⟨_,_,_,pub,pub.ground yes⟩

-- Quantify over every supported relation certified against this fixed
-- plan. An equivalent spelling of a relation can use the same proof.
def FalseAnswer (p : Record.Plan) (planText : String) (m : Mode)
    (hash : NativeFri.Suite) (files : List Attempt) :=
  ∃ file ∈ files, ∃ source answer,
    verify hash file.fuel source planText file.opening file.nonce file.pin m
      file.statement file.proof = some answer ∧
    ¬Proven source planText file.opening answer m p

theorem false_file {files : List Attempt}
    (parsed : TextRecord.decodePlan planText = some p)
    (bad : FalseAnswer p planText m hash files) :
    NativePrior.FalseFile p planText m hash files := by
  obtain ⟨file,mem,_,_,ok,wrong⟩ := bad
  exact (NativePrior.full_iff parsed).mpr ⟨file,mem,rejected parsed ok wrong⟩

variable {Ω : Type} {hashes : Ω → NativeFri.Suite} {tapes : List Ω}
    {files : Ω → List Attempt}

theorem transfer {den num : Nat}
    (parsed : TextRecord.decodePlan planText = some p)
    (cost : den * Distance.count tapes (fun ω =>
      NativePrior.FalseFile p planText m (hashes ω) (files ω)) ≤ num) :
    den * Distance.count tapes (fun ω =>
      FalseAnswer p planText m (hashes ω) (files ω)) ≤ num :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono fun _ _ => false_file parsed)) cost

section
open NativeExposure
variable {logs : Ω → PriorFixation.History} {I C : Nat}
    {valid : ∀ ω, NativeMerkle.Proper (hashes ω)}
    {shake : ∀ ω msg, ((hashes ω).shake msg 32).length = 32}

-- Same ideal experiment, histories and numerator as NativeSearch.sound.
theorem sound {D R : Nat} {merkle : Ω → MerklePrefix.History}
    {limits : Retry.Limits} {events : Ω → List Event}
    (room : 0 < Retry.points (rows m p))
    (parsed : TextRecord.decodePlan planText = some p)
    (game : PriorFixation.Run (NativePrior.calls valid shake) logs tapes [] I C)
    (trees : MerklePrefix.Run (fun msg ω => NativeMerkle.digest (valid ω) msg)
      merkle tapes [] D R)
    (search : NativeSearch.Search m p hashes fuel events limits tapes)
    (order : ∀ ω ∈ tapes, Schedule (hashes ω) (logs ω) (merkle ω) (events ω))
    (covered : ∀ ω ∈ tapes, Counters (logs ω) (events ω))
    (reads : ∀ ω ∈ tapes, ∀ file ∈ files ω,
      NativePrior.Reads planText p file (hashes ω) (logs ω))
    (laterReads : ∀ ω ∈ tapes, MerklePrefix.Safe (merkle ω) → ∀ file ∈ files ω,
      NativeExposure.Reads (valid ω) fuel (merkle ω) (events ω) file) :
    let n := rows m p
    let b := SingleRun.standard (plan m p) n room
    (2^256 * b.N) * Distance.count tapes (fun ω =>
      FalseAnswer p planText m (hashes ω) (files ω)) ≤
      (2^256 * limits.total b n +
        b.N * (D*R + 3*(D*(D-1)/2) + (I*C + I*(I-1)/2))) * tapes.length :=
  transfer parsed (NativeSearch.sound room parsed game trees search order covered reads laterReads)
end

#print axioms accepted
#print axioms Ground.of_checked
#print axioms Public.ground
#print axioms Public.iff_ground
#print axioms Public.triangle
#print axioms compact
#print axioms rejected
#print axioms false_file
#print axioms transfer
#print axioms sound
end No.NativeRelation
