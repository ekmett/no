import AnswerPhases
import InputCharge
import ApplicationCalc

namespace No.ComputedReplay
open SignedText AnswerPhases
open ComputedLine (plan)
open ReplayTrace (Tick Report trace meter)

-- Re-evaluate each displayed occurrence against the supplied operands
-- with its own declared sort. Equal values need not have equal sorts.
private def equation (d : Application) (vs : Array Int) (e : Equation) :=
  (e.expr.run (d.native vs) vs).any fun (z,n) =>
    decide ((d.shown vs)[e.output]? = some z ∧ (e.natural = true → n = true))

private instance (args vs) : Decidable (Bindings args vs) := by
  unfold Bindings
  infer_instance

def premises (d : Application) (vs : Array Int) :=
  decide (d.args.size = vs.size ∧ Bindings d.args vs ∧ d.arity = (d.shown vs).size ∧
    ∀ t ∈ d.family.atoms, t.holds (d.shown vs))

def accepts (d : Application) (vs : Array Int) :=
  premises d vs && d.equations.all (equation d vs)

private theorem equation_iff (d vs e) :
    equation d vs e = true ↔
      ∃ z n, (d.shown vs)[e.output]? = some z ∧
        e.expr.run (d.native vs) vs = some (z,n) ∧ (e.natural = true → n = true) := by
  simp only [equation,Option.any_eq_true,Prod.exists,decide_eq_true_eq]
  exact ⟨fun ⟨z,n,hit,h,t⟩ => ⟨z,n,h,hit,t⟩,fun ⟨z,n,h,hit,t⟩ => ⟨z,n,hit,h,t⟩⟩

theorem accepts_iff (d vs) : accepts d vs = true ↔ d.Realizes vs := by
  simp only [accepts,premises,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,equation_iff,
    Application.Realizes,and_assoc]

-- A successful parser supplies the variable scope, exact slot layout
-- and output domains needed by shared arithmetic. This holds for
-- invalid witnesses too, before any assumption of LF acceptance.
theorem accepts_shared {source all d} (parsed : Application.parse source all = some d)
    (vs : Array Int) :
    accepts d vs = (premises d vs && SharedCalc.computations d vs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,equation_iff,
    SharedCalc.computations_iff parsed]

#print axioms accepts_shared

def reader (s : Shape) (b : Program) : ComputedLine.Reader :=
  ⟨sites s,fun _ => b.before ++ b.after⟩

def ticks (s : Shape) (b : Program) (vs : Array Int) (inputs : List Nat) : List Tick :=
  trace (sites s) b.before vs ++ inputs.map (.inputs,·) ++ trace (sites s) b.after vs

theorem length (s : Shape) (b : Program) (d : Application) (p : AffineLine.Line) (x : Int) :
    let vs := SpanRows.values p.fields x
    (ticks s b vs (InputCharge.visits d vs)).length = (reader s b).cost d p #[] x := by
  simp [ticks,InputCharge.visits_length,reader,ComputedLine.Reader.cost,trace_append,
    InputCharge.count,InputCharge.widths,ComputedLine.digits]
  omega

theorem same_trace {d p x y} (eq : ComputedLine.profile d p #[] x = ComputedLine.profile d p #[] y)
    (s : Shape) (b : Program) :
    let vs := SpanRows.values p.fields x
    let ws := SpanRows.values p.fields y
    ticks s b vs (InputCharge.visits d vs) = ticks s b ws (InputCharge.visits d ws) := by
  obtain ⟨_,width,same⟩ := ComputedLine.preserves eq
  simp only [Array.append_empty] at same
  dsimp only [ticks]
  rw [same,same,InputCharge.visits_eq width]

-- A malformed or stale input list fails independently of the fuel
-- check. The key is the declared tuple, never the appended suffix.
def trial (d : Application) (s : Shape) (limit : Nat) (shown : Array Int)
    (loaded : Option (Array Int × List Nat)) : Report :=
  match AnswerPhases.compile d s,loaded with
  | some b,some (inputs,visits) =>
    let vs := shown ++ inputs
    if shown.size = d.arity ∧ accepts d vs then
      meter limit (readKey d vs) (ticks s b vs visits)
    else .invalid
  | _,_ => .invalid

-- Any accepted input stream, even one supplied independently of
-- the query witness, contains the unique original preimage.
theorem recovered {source all d p s limit shown loaded k cost}
    (parsed : Application.parse source all = some d)
    (line : AffineLine.compile (plan d) = some p)
    (ok : (trial d s limit shown loaded).result = some (k,cost)) :
    ∃ inputs visits, loaded = some (inputs,visits) ∧ k = shown.toList ∧
      AffineLine.recover (plan d) p k = some (shown ++ inputs).toList := by
  unfold trial at ok
  split at ok
  · rename_i b inputs visits built
    dsimp only at ok
    split at ok
    · next h =>
      obtain ⟨width,valid⟩ := h
      have actual := (accepts_iff ..).mp valid
      have head : d.shown (shown ++ inputs) = shown := by
        simp [Application.shown,← width]
      rw [key_value parsed actual,head] at ok
      unfold meter at ok
      split at ok <;> simp [Report.result] at ok
      obtain ⟨rfl,_⟩ := ok
      refine ⟨inputs,visits,rfl,rfl,(ComputedLine.recover_iff parsed line).mpr ?_⟩
      rw [Array.toArray_toList,head]
      exact ⟨actual,rfl⟩
    · contradiction
  · contradiction

def replay (d : Application) (s : Shape) (limit : Nat) (vs : Array Int) :=
  trial d s limit (d.shown vs)
    (InputCharge.scan (d.args.size-d.arity) (LFSyntax.tokens (InputCharge.suffix d vs)))

-- This entry point takes only the source, the fixed phase model and
-- the submitted text. No visible tuple or token offset is an input.
def read (d : Application) (s : Shape) (limit : Nat) (text : String) : Report :=
  match InputCharge.decode d text with
  | none => .invalid
  | some (shown,loaded) => trial d s limit shown (some loaded)

theorem serialized {width source p vs} (src : problem width source = some p)
    (ok : p.call.Realizes vs) (s : Shape) (limit : Nat) :
    read p.call s limit (certificate p vs) = replay p.call s limit vs := by
  rw [read,replay,InputCharge.decoded src ok,InputCharge.declared ok]

theorem readback {source all d p s limit text k cost}
    (parsed : Application.parse source all = some d)
    (line : AffineLine.compile (plan d) = some p)
    (ok : (read d s limit text).result = some (k,cost)) :
    ∃ inputs visits, InputCharge.decode d text = some (k.toArray,inputs,visits) ∧
      AffineLine.recover (plan d) p k = some (k ++ inputs.toList) := by
  rw [read] at ok
  split at ok
  · contradiction
  · next shown loaded decoded =>
    obtain ⟨inputs,visits,found,rfl,inverse⟩ := recovered parsed line ok
    obtain rfl := Option.some.inj found
    exact ⟨_,_,by rw [Array.toArray_toList,decoded],by simpa using inverse⟩

theorem scheduled {source all d s b vs} (parsed : Application.parse source all = some d)
    (built : AnswerPhases.compile d s = some b) (ok : d.Realizes vs) (limit) :
    replay d s limit vs =
      meter limit (d.shown vs).toList (ticks s b vs (InputCharge.visits d vs)) := by
  rw [replay,InputCharge.declared ok]
  simp [trial,built,d.rejoin,(accepts_iff d vs).mpr ok,ok.2.2.1.1.symm,key_value parsed ok]

def checker (d : Application) (s : Shape) (limit : Nat) : SignEnvelope.Checker :=
  ⟨d.args.size-d.arity,fun _ => (AnswerPhases.compile d s).isSome,
    fun _ row => (replay d s limit row.toArray).result⟩

theorem correspondence {source all d p s b} (parsed : Application.parse source all = some d)
    (line : AffineLine.compile (plan d) = some p)
    (built : AnswerPhases.compile d s = some b) (limit) :
    ComputedLine.Corresponds (reader s b) (checker d s limit) limit d p #[] := by
  intro x mem
  let vs := SpanRows.values p.fields x
  have actual : d.Realizes vs := by
    rw [← Application.realizes_iff parsed,← AnswerSupport.analysis_iff]
    exact ((AffineLine.compiled line).rows vs).mpr ⟨x,mem,rfl⟩
  have chosen : AffineLine.key (plan d) p x = (d.shown vs).toList := by
    simp [AffineLine.key,RunEnvelope.key,RunEnvelope.full,AffineCover.Dense.Alternative.source,
      plan,AnswerSupport.display_eq,vs]
  rw [AffineLine.read,chosen,SignEnvelope.run,RunEnvelope.full,checker]
  simp only [Array.toArray_toList]
  rw [scheduled parsed built actual]
  unfold meter
  rw [← length s b d p x]
  split <;> simp [ReplayTrace.Report.result,guard, *]

-- The paid prefix survives exhaustion even if the final key is
-- withheld. Two successful profiles need not have the same key.
def paid : Report → Option (Bool × List Tick)
  | .invalid => none
  | .accepted _ t => some (true,t)
  | .exhausted t => some (false,t)

theorem paid_eq {source all d p x y s b} (parsed : Application.parse source all = some d)
    (built : AnswerPhases.compile d s = some b)
    (eq : ComputedLine.profile d p #[] x = ComputedLine.profile d p #[] y)
    (ok : d.Realizes (SpanRows.values p.fields x)) (next : d.Realizes (SpanRows.values p.fields y))
    (limit) :
    paid (replay d s limit (SpanRows.values p.fields x)) =
      paid (replay d s limit (SpanRows.values p.fields y)) := by
  rw [scheduled parsed built ok,scheduled parsed built next,same_trace eq s b]
  unfold meter
  split <;> rfl

theorem first_rank {source all d p s b limit}
    (parsed : Application.parse source all = some d)
    (line : AffineLine.compile (plan d) = some p)
    (built : AnswerPhases.compile d s = some b)
    (pass : ComputedLine.checks (checker d s limit) limit d p #[] = true) (draw) :
    AffineLine.first (checker d s limit) limit (plan d) p draw =
      (AffineLine.keys (plan d) p)[draw (RankedRuns.size p.runs)]? :=
  ComputedLine.first_rank line (by simp) (correspondence parsed line built limit) pass draw

-- Hold the external visits empty to isolate the source charges.
-- One shared definition feeds two result reads. The third argument
-- supplies the sort of X and must agree with its serialized copy.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> int -> type = a b c => " ++
    "lt -99 a & lt b 253 & lt c a. %query p (int_add X 1) (int_add X 1) X.")
    | return false
  let s : Shape := ⟨[],[],[],[],fun _ _ _ => []⟩
  let row := #[100,100,99,99]
  let .accepted key t := replay d s 100 row | return false
  let .accepted neg u := replay d s 100 #[-2,-2,-3,-3] | return false
  let count := fun (xs : List Tick) p => xs.countP (·.1 == p)
  return key == [100,100,99] && neg == [-2,-2,-3] &&
    [t,u].all (fun xs => count xs .matching == count xs .key + 1) &&
    count t .inputs == count u .inputs + 1 && count t .key > count u .key &&
    replay d s t.length row == .exhausted t &&
    replay d s (t.length+1) row == .accepted key t &&
    replay d s (t.length+1) #[100,100,99,98] == .invalid

-- The earlier temporary, separated from its use by an unrelated
-- definition, occurs both bare and under a source widening. Only the
-- latter match omits the two widening visits. The key still sees both.
#guard Id.run do
  let text := "p : int -> int -> int -> nat -> type = a b c d => " ++
    "lt a 12 & lt b 13 & lt c 12 & lt d 12. %query p (add X 1) (add X 2) "
  let some plain := Application.parse (text ++ "(add X 1) X.") | return false
  let some cast := Application.parse (text ++ "(of_nat (add X 1)) X.") | return false
  let s : Shape := ⟨[],[],[],[],fun _ _ _ => []⟩
  let row := #[1,2,1,0,0]
  let .accepted a t := replay plain s 100 row | return false
  let .accepted b u := replay cast s 100 row | return false
  let keep := fun v : Tick => v.1 != .matching
  return a == b && t.filter keep == u.filter keep && t.length == u.length + 2

#guard Id.run do
  let some d := Application.parse
    "p : int -> int -> type = a b => lt -9 a & lt b 9. %query p X (int_add X 1)."
    | return false
  let s : Shape := ⟨[],[],[],[],fun _ _ _ => []⟩
  let ok := "%check decide : (p -1 0). %inputs -1."
  let .accepted key _ := read d s 100 ok | return false
  let .accepted zero _ := read d s 100 "%check decide : (p 0 1). %inputs -0."
    | return false
  return key == [-1,0] && zero == [0,1] &&
    ["%check decide : (q -1 0). %inputs -1.",
     "%check decide : (p -1 0). %inputs 0.",
     "%check decide : (p -1). %inputs -1 0.",
     "%check decide : (p -1 -0). %inputs -1.", ok ++ " extra"].all
      (fun t => read d s 100 t == .invalid)

#print axioms readback
#print axioms recovered
#print axioms serialized
#print axioms first_rank
#print axioms accepts_iff
#print axioms length
#print axioms same_trace
#print axioms scheduled
#print axioms correspondence
#print axioms paid_eq
end No.ComputedReplay
