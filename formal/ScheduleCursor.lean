import OpenExecution

/- Locate a supplied open execution on the spine of a linear
   continuation. The second argument must be the very answer used
   in its first argument's result index, under one more binder. -/
namespace No.Coverage.Schedule.Data.Live
open Kernel (Grade)

structure Frame where
  ctx : Context
  input : P
  answer : P
  proof : P

-- Ambient terms use de Bruijn indices. Convert them into the absolute
-- levels expected by the declaration reader before entering k.
def levels (n : Nat) (t : P) := act (fun i => .var (n-1-i)) t

theorem moved {n i : Nat} (bound : i < n) :
    n+1-1-(n-1-i) = i+1 := by omega

def Frame.claim (a : Frame) (d : Checked) : Source.Subject :=
  .claim d.group.root [levels a.ctx.length a.input] (levels a.ctx.length a.answer)

def Frame.result (a : Frame) (d : Checked) :=
  levels a.ctx.length (act (assignment [a.input]) (d.family d.group.root).result)

def Frame.body (a : Frame) :=
  let n := a.ctx.length
  P.app (.app (.var n) (levels n a.proof)) (levels n a.answer)

-- The cursor follows both sides of each ambient binder. The last three
-- occurrences of B can share graph addresses, but each is checked at
-- its actual depth.
inductive Cursor (d : Checked) (g : Source.Rows) (a : Frame) :
    Nat → Context → Nat → Nat → Prop where
  | terminal {n goal value claim first second out k term : Nat} :
      Source.Seen g d.names n (a.claim d) claim →
      Source.Pattern g d.names (n+1) (a.result d) first →
      Source.Pattern g d.names (n+2) (a.result d) second →
      g[out]? = some s!"arrow 1 {first} {second}" →
      g[k]? = some s!"arrow w {claim} {out}" →
      g[goal]? = some s!"pi 1 {k} {first}" →
      Source.Pattern g (Source.required d) (n+1) a.body term →
      g[value]? = some s!"lam {term}" →
      Cursor d g a n [] goal value
  | field {i q t rest goal value dom next body} :
      Source.Pattern g d.names i (levels a.ctx.length t) dom →
      g[goal]? = some s!"pi {Source.quantity q} {dom} {next}" →
      g[value]? = some s!"lam {body}" →
      Cursor d g a (i+1) rest next body →
      Cursor d g a i ((q,t)::rest) goal value

def roots (d : Checked) (g : Source.Rows) (a : Frame) : Nat → Context → Option (Nat × Nat)
  | n, [] => do
    let claim ← Source.resolve g d.names n (a.claim d)
    let first ← Source.patternAt g d.names (n+1) (a.result d)
    let second ← Source.patternAt g d.names (n+2) (a.result d)
    let out ← Source.address g s!"arrow 1 {first} {second}"
    let k ← Source.address g s!"arrow w {claim} {out}"
    let goal ← Source.address g s!"pi 1 {k} {first}"
    let term ← Source.patternAt g (Source.required d) (n+1) a.body
    return (goal,← Source.address g s!"lam {term}")
  | i, (q,t)::rest => do
    let (next,body) ← roots d g a (i+1) rest
    let dom ← Source.patternAt g d.names i (levels a.ctx.length t)
    let goal ← Source.address g s!"pi {Source.quantity q} {dom} {next}"
    return (goal,← Source.address g s!"lam {body}")

theorem cursor {d g a i ctx goal value} (ok : roots d g a i ctx = some (goal,value)) :
    Cursor d g a i ctx goal value := by
  induction ctx generalizing i goal value with
  | nil =>
    simp [roots,Option.bind_eq_some_iff] at ok
    obtain ⟨_,claim,_,first,_,second,_,out,_,k,_,ty,_,term,body,rfl⟩ := ok
    exact .terminal (Source.resolved claim) (Source.pattern_ok first) (Source.pattern_ok second)
      (Source.address_ok out) (Source.address_ok k) (Source.address_ok ty)
      (Source.pattern_ok term) (Source.address_ok body)
  | cons b rest ih =>
    cases b
    simp [roots,Option.bind_eq_some_iff] at ok
    obtain ⟨next,body,recursed,_,dom,ty,lam⟩ := ok
    exact .field (Source.pattern_ok dom) (Source.address_ok ty) (Source.address_ok lam) (ih recursed)

-- The two application edges end at this cursor's own proof and answer.
-- Neither can refer to k: every ambient variable is below n and hence
-- has a positive index at depth n+1.
theorem Cursor.application {d g a ty value}
    (ok : Cursor d g a 0 a.ctx.reverse ty value) :
    ∃ k proof answer mid body : Nat, g[k]? = some "var 0" ∧
      Source.Pattern g (Source.required d) (a.ctx.length+1) (levels a.ctx.length a.proof) proof ∧
      Source.Pattern g (Source.required d) (a.ctx.length+1) (levels a.ctx.length a.answer) answer ∧
      Source.Edge g mid k proof ∧ Source.Edge g body mid answer := by
  generalize start : 0 = n, suffix : a.ctx.reverse = rest at ok
  have total : n + rest.length = a.ctx.length := by simp [← start,← suffix]
  clear start suffix
  induction ok with
  | @terminal n _ _ _ _ _ _ _ _ _ _ _ _ _ _ term _ =>
    simp only [List.length_nil,Nat.add_zero] at total
    subst n
    unfold Frame.body at term
    cases term with
    | app left right call =>
      cases left with
      | app head given partialEdge =>
        cases head with
        | var _ slot => exact ⟨_,_,_,_,_,by simpa using slot,given,right,partialEdge,call⟩
  | field _ _ _ _ ih => exact ih (by simp at total; omega)

#print axioms cursor
#print axioms Cursor.application
end No.Coverage.Schedule.Data.Live
