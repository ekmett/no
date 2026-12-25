import AmbientBudget
import OpenContinuation

/- Link the supplied open binding with an independent ordered run on
   its input alone. A different proof can yield the very same answer.
   Compare every argument of the rule tree, including implicit slots. -/
namespace No.Coverage.Schedule.Data.Live.Ambient
open RuleTree (Term Spine)

mutual
  private def equalTerm : (x y : Term) → Decidable (x = y)
    | .app n xs, .app m ys => by
      letI := equalSpine xs ys
      exact decidable_of_iff (n = m ∧ xs = ys) (Term.app.injEq n xs m ys).symm.to_iff
  private def equalSpine : (xs ys : Spine) → Decidable (xs = ys)
    | [], [] => .isTrue rfl
    | [], _::_ => .isFalse (by simp)
    | _::_, [] => .isFalse (by simp)
    | (b,x)::xs, (c,y)::ys => by
      letI := equalTerm x y
      letI := equalSpine xs ys
      exact decidable_of_iff ((b = c ∧ x = y) ∧ xs = ys) (by simp only [List.cons.injEq,Prod.mk.injEq])
end

def agrees (d : Checked) (a : Frame) (t : Term) (w : Fold.Witness) :=
  letI := equalTerm w.proof t
  decide (reopen d w.value = a.answer ∧ w.proof = t)

-- This is a stronger, optional check on the result of checkOpen.
def selected (d : Checked) (a : Frame) (t : Term) : Option Fold.Witness := do
  guard (uniform d)
  let w ← choose d a.ctx a.input
  guard (agrees d a t w)
  return w

theorem reified {metadata headers frozen plan name dag d a t w}
    (built : Live.check metadata headers frozen plan = some d)
    (read : checkOpen metadata headers frozen plan name dag = some (a,t))
    (pick : selected d a t = some w) :
    choose d a.ctx a.input = some w ∧ w.proof = t ∧ reopen d w.value = a.answer ∧
    Presents d a.proof w.proof ∧
    Fold.Execution d.group (argument d a.ctx) ordered d.group.root [a.input] a.answer w.proof ∧
    execute d a.ctx (full a) a.input = some [] ∧ execute d a.ctx (full a) a.answer = some [] ∧
    ∃ g, ∃ ty term : Nat,
      EventText.tableBody "NO-LF-1" dag 1048576 = some (g ++ [s!"bind {name} {ty} {term}"]) ∧
      Source.Replay.declarations d g ∧ Cursor d g a 0 a.ctx.reverse ty term := by
  simp [selected,agrees,guard,Option.bind_eq_some_iff] at pick
  obtain ⟨ok,run,y,rfl⟩ := pick
  obtain ⟨e,p,g,ty,term,same,mem,root,footer,decls,spine,_,_,_,world,safe,_,tree,_,x,out,_⟩ :=
    checked_open read
  cases Option.some.inj (built.symm.trans same)
  have order := (chosen (repetitions ok mem world) mem root (Bool.and_eq_true_iff.mp safe).1 run).2
  rw [root,y] at order
  exact ⟨run,rfl,y,tree,order,x,out,g,ty,term,footer,decls,spine⟩

-- This judgment takes the checked schedule as its authority. The
-- original source and the graph's full LF validity are checked by Rust.
-- Run once. A later proof is a valid link with a negative comparison.
def checkOrdered (plan dag : String) : Fold.Attempt Bool := do
  let d ← Fold.require (checkPlan plan)
  let (_,a,t) ← Fold.require (binding d dag)
  let w ← attempt d a.ctx a.input
  return agrees d a t w

-- Once plan and graph are linked the only error possible in ordered
-- selection is the exact resource shortfall of the bounded interpreter.
theorem linked_outcome {plan dag d name a t}
    (built : checkPlan plan = some d) (read : binding d dag = some (name,a,t)) :
    (∃ b, checkOrdered plan dag = .ok b) ∨
      ∃ e, attempt d a.ctx a.input = .error (.exhausted e) ∧
        checkOrdered plan dag = .error (.exhausted e) := by
  obtain ⟨_,_,balance,ok,_⟩ := checked_plan built
  obtain ⟨p,_,_,_,mem,root,_,_,_,_,_,_,world,safe,_⟩ := binding_ok balance read
  have given := (Bool.and_eq_true_iff.mp safe).1
  have result := outcome_of_balance balance ok mem root world given
  rcases result with ⟨w,run,_⟩ | ⟨e,short⟩
  · left
    refine ⟨agrees d a t w,?_⟩
    simp only [checkOrdered,Fold.bind_ok,Fold.pure_ok,Fold.require_ok]
    exact ⟨d,built,⟨name,a,t⟩,read,w,run,rfl⟩
  · right
    refine ⟨e,short,?_⟩
    simp only [checkOrdered,built,Fold.require,Bind.bind,Except.bind,read,short]

theorem ordered_ok {plan dag first}
    (hit : checkOrdered plan dag = .ok first) :
    ∃ d name a t w, checkPlan plan = some d ∧ binding d dag = some (name,a,t) ∧
      LinkedBinding d dag name a t ∧ choose d a.ctx a.input = some w ∧
      typed d a.ctx d.group.root a.input (reopen d w.value) ∧
      Fold.Execution d.group (argument d a.ctx) ordered d.group.root
        [a.input] (reopen d w.value) w.proof ∧
      (first ↔ reopen d w.value = a.answer ∧ w.proof = t) := by
  simp only [checkOrdered,Fold.bind_ok,Fold.require_ok,Fold.pure_ok] at hit
  obtain ⟨d,built,⟨name,a,t⟩,read,w,run,rfl⟩ := hit
  obtain ⟨_,_,balance,ok,_⟩ := checked_plan built
  have link := binding_ok balance read
  have pick : choose d a.ctx a.input = some w := Fold.option_ok.mpr run
  refine ⟨d,name,a,t,w,built,read,link,pick,?_⟩
  obtain ⟨p,_,_,_,mem,root,_,_,_,_,_,_,world,safe,_⟩ := link
  have selected := chosen (repetitions ok mem world) mem root (Bool.and_eq_true_iff.mp safe).1 pick
  rw [root] at selected
  exact ⟨selected.1,selected.2,by simp [agrees]⟩

#print axioms reified
#print axioms linked_outcome
#print axioms ordered_ok
end No.Coverage.Schedule.Data.Live.Ambient
