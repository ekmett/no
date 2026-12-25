import FoldReplay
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

private def program (d : Checked) : Fold.Program := ⟨d.group,d.names,emit d⟩

def inputs (d : Checked) := (d.family d.group.root).params

def spine (d : Checked) (args : List Term) : Spine :=
  ((inputs d).map Parameter.hidden).zip args

def issue (d : Checked) (words : List String) : Option String := do
  guard (words.length ≤ 16)
  let xs ← words.mapM (readObject d)
  guard (arguments d.sig (inputs d) xs)
  let args ← xs.mapM (emit d)
  guard (args.map render = words)
  let w ← Fold.produce (program d) xs
  let answer ← emit d w.value
  return Fold.proofText d.group.root (spine d args) answer w.proof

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
    Grounded d d.group.root xs y proof ∧ Group.Derives d.group d.group.root xs y ∧
    Accounted d proof ∧ Accounted d answer ∧
    Accounted d (.app d.group.root (spine d args ++ [(false,answer)])) ∧
    text = Fold.proofText d.group.root (spine d args) answer proof

theorem issued {d : Checked} {words text} (valid : Valid d) (ok : issue d words = some text) :
    Printed d words text := by
  simp [issue,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,xs,_,given,args,seen,canonical,w,result,answer,out,rfl⟩ := ok
  have trace : Trace d d.group.root xs w.value w.proof := Fold.produced result
  obtain ⟨typed,ground⟩ := Trace.typed valid trace given
  obtain ⟨values,fields⟩ := quote_args seen
  have len : ((inputs d).map Parameter.hidden).length = args.length := by
    rw [List.length_map,←(arguments_iff.mp given).1,←values,List.length_map]
  have flags : (spine d args).map Prod.fst = (inputs d).map Parameter.hidden :=
    List.map_fst_zip (Nat.le_of_eq len)
  have actual : (spine d args).map Prod.snd = args := List.map_snd_zip (Nat.le_of_eq len.symm)
  have answerUse := emit_usage out
  have goalUse := query_usage (d:=d) flags (by rwa [actual]) answerUse
  exact ⟨xs,args,w.value,answer,w.proof,given,seen,canonical,values,flags,actual,typed,out,
    emit_quote out,ground,ground.scheduled,accounted ground.usage,accounted answerUse,
    accounted goalUse,rfl⟩

def certificate (src : String) (words : List String) : Option String := do
  let d ← check src
  issue d words

theorem certified {src words text} (ok : certificate src words = some text) :
    ∃ d, check src = some d ∧ Valid d ∧ Printed d words text := by
  simp [certificate,Option.bind_eq_some_iff] at ok
  obtain ⟨d,parsed,run⟩ := ok
  have valid := checked parsed
  exact ⟨d,parsed,valid,issued valid run⟩

#print axioms issued
#print axioms certified
end No.Coverage.Schedule.Data
