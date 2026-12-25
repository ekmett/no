import AmbientOrder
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

-- This is a stronger, optional check on the result of checkOpen.
def selected (d : Checked) (a : Frame) (t : Term) : Option Fold.Witness := do
  guard (uniform d)
  let w ← choose d a.ctx a.input
  guard (reopen d w.value = a.answer)
  letI := equalTerm w.proof t
  guard (w.proof = t)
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
  simp [selected,guard,Option.bind_eq_some_iff] at pick
  obtain ⟨ok,w,run,y,rfl,rfl⟩ := pick
  obtain ⟨e,p,g,ty,term,same,mem,root,footer,decls,spine,_,_,_,world,safe,_,tree,_,x,out,_⟩ :=
    checked_open read
  cases Option.some.inj (built.symm.trans same)
  have order := (chosen (repetitions ok mem world) mem root (Bool.and_eq_true_iff.mp safe).1 run).2
  rw [root,y] at order
  exact ⟨run,rfl,y,tree,order,x,out,g,ty,term,footer,decls,spine⟩

#print axioms reified
end No.Coverage.Schedule.Data.Live.Ambient
