import MixedRun
import FoldLimits
import MixedUsage

/- Each operand is one complete object in the original family order.
   Retain every hidden index in the assignment. Only the containing
   telescope determines whether the printed argument needs braces. -/
namespace No.Coverage.Schedule.Data
open RuleTree (Term Spine)
open RuleTree.Replay (parseTree render)

private def readObject (d : Checked) (text : String) : Option P :=
  parseTree text fun name => do
    let k := 2 * d.names.idxOf name
    let decl ← d.sig.lookup k
    return (decl.params.length,fun args => some (args.foldl P.app (.symbol k)))

def inputs (d : Checked) := (d.family d.group.root).params

def spine (d : Checked) (args : List Term) : Spine :=
  ((inputs d).map Parameter.hidden).zip args

def prepare (d : Checked) (words : List String) : Option (Row × List Term) := do
  guard (words.length ≤ 16)
  let xs ← words.mapM (readObject d)
  guard (arguments d.sig (inputs d) xs)
  let args ← xs.mapM (emit d)
  guard (args.map render = words)
  return (xs,args)

private def start (d : Checked) (words : List String) : Fold.Attempt String := do
  let (xs,args) ← Fold.require (prepare d words)
  Fold.printRun (program d) xs (spine d args)

def issue (d : Checked) (words : List String) := (start d words).toOption

private theorem quote_args {d : Checked} {xs : Row} {args : List Term}
    (seen : xs.mapM (emit d) = some args) :
    args.map (Ground.quoteTerm d.names) = xs ∧
      ∀ t ∈ args, ∃ f, Charged d t f := by
  induction xs generalizing args with
  | nil => cases seen; simp
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at seen
    obtain ⟨a,printed,tail,more,rfl⟩ := seen
    obtain ⟨eq,fields⟩ := ih more
    exact ⟨by simp [emit_quote printed,eq],List.forall_mem_cons.mpr ⟨emit_usage printed,fields⟩⟩

-- The output is checked separately from the annotated query. Its
-- appearance in a type alone would not justify a live resource claim.
def Accounted (d : Checked) (t : Term) :=
  ∃ f, Charged d t f ∧ ∀ r, Usage.run f r = some r

private theorem accounted {d : Checked} {t} (tr : ∃ f, Charged d t f) : Accounted d t := by
  obtain ⟨f,proof⟩ := tr
  exact ⟨f,proof,proof.residual⟩

-- The family telescope and input list have exactly the same length.
-- Neither a hidden column nor an explicit argument is lost by zipping.
def Printed (d : Checked) (words : List String) (text : String) : Prop :=
  ∃ (xs : Row) (args : List Term) (y : P) (answer proof : Term),
    arguments d.sig (inputs d) xs = true ∧
    xs.mapM (emit d) = some args ∧ args.map render = words ∧
    args.map (Ground.quoteTerm d.names) = xs ∧
    (spine d args).map Prod.fst = (inputs d).map Parameter.hidden ∧
    (spine d args).map Prod.snd = args ∧
    Typed d.sig y (act (assignment xs) (d.family d.group.root).result) ∧
    emit d y = some answer ∧ Ground.quoteTerm d.names answer = y ∧
    Fold.Execution d.group d.parameter ordered d.group.root xs y proof ∧
    Grounded d d.group.root xs y proof ∧ Group.Derives d.group d.group.root xs y ∧
    Accounted d proof ∧ Accounted d answer ∧
    Accounted d (.app d.group.root (spine d args ++ [(false,answer)])) ∧
    text = Fold.proofText d.group.root (spine d args) answer proof

theorem issued {d : Checked} {words text} (valid : Valid d) (ok : issue d words = some text) :
    Printed d words text := by
  simp only [issue,Fold.option_ok,start,Fold.bind_ok,Fold.require_ok] at ok
  obtain ⟨⟨row,terms⟩,ready,printed⟩ := ok
  obtain ⟨w,result,answer,out,rfl⟩ := Fold.print_ok.mp printed
  simp [prepare,guard,Option.bind_eq_some_iff] at ready
  obtain ⟨_,xs,_,given,args,seen,canonical,rfl,rfl⟩ := ready
  obtain ⟨typed,orderedProof⟩ := ordered_ground (program:=program d) valid rfl rfl given result
  have ground : Grounded d d.group.root xs w.value w.proof := orderedProof.forget
  obtain ⟨values,fields⟩ := quote_args seen
  have len : ((inputs d).map Parameter.hidden).length = args.length := by
    rw [List.length_map,←(arguments_iff.mp given).1,←values,List.length_map]
  have flags : (spine d args).map Prod.fst = (inputs d).map Parameter.hidden :=
    List.map_fst_zip (Nat.le_of_eq len)
  have actual : (spine d args).map Prod.snd = args := List.map_snd_zip (Nat.le_of_eq len.symm)
  have answerUse := emit_usage out
  have goalUse := query_usage (d:=d) flags (by rwa [actual]) answerUse
  exact ⟨xs,args,w.value,answer,w.proof,given,seen,canonical,values,flags,actual,typed,out,
    emit_quote out,orderedProof,ground,ground.scheduled,accounted ground.usage,accounted answerUse,
    accounted goalUse,rfl⟩

def attempt (src : String) (words : List String) : Fold.Attempt String := do
  let d ← Fold.require (check src)
  start d words

def certificate (src : String) (words : List String) := (attempt src words).toOption

theorem certified {src words text} (ok : certificate src words = some text) :
    ∃ d, check src = some d ∧ Valid d ∧ Printed d words text := by
  simp only [certificate,Fold.option_ok,attempt,Fold.bind_ok,Fold.require_ok] at ok
  obtain ⟨d,parsed,run⟩ := ok
  have valid := checked parsed
  exact ⟨d,parsed,valid,issued valid (Fold.option_ok.mpr run)⟩

-- Exhaustion is the only way a checked plan and canonical input row
-- can fail. In particular no unmatched clause or unbound variable can
-- be reported as a budget shortfall.
theorem outcome {d src words xs args} (parsed : check src = some d)
    (ready : prepare d words = some (xs,args)) :
    (∃ text, attempt src words = .ok text ∧ Printed d words text) ∨
      ∃ short, attempt src words = .error (.exhausted short) := by
  have valid := checked parsed
  have given : arguments d.sig (inputs d) xs := by
    simp [prepare,guard,Option.bind_eq_some_iff] at ready
    obtain ⟨_,_,_,typed,_,_,_,rfl,rfl⟩ := ready
    exact typed
  have accepted := run_allowed valid given
  have launch : attempt src words = Fold.printRun (program d) xs (spine d args) := by
    rw [attempt,parsed]
    change start d words = _
    rw [start,ready]
    rfl
  rw [launch]
  cases hit : Fold.run (program d) xs with
  | error e =>
    cases e with
    | invalid => rw [hit] at accepted; cases accepted
    | exhausted s => exact .inr ⟨s,by rw [Fold.printRun,hit]; rfl⟩
  | ok w =>
    rw [hit] at accepted
    cases accepted with
    | ok typed =>
      obtain ⟨answer,printed,_⟩ := emit_of_typed (d:=d) typed
      have done := (Fold.print_ok (d:=program d) (xs:=xs) (args:=spine d args)
        (text:=Fold.proofText d.group.root (spine d args) answer w.proof)).mpr
        ⟨w,Fold.option_ok.mpr hit,answer,printed,rfl⟩
      refine .inl ⟨_,done,issued valid ?_⟩
      rw [issue,Fold.option_ok,start,ready]
      exact done

#print axioms issued
#print axioms certified
#print axioms outcome
end No.Coverage.Schedule.Data
