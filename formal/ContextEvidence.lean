import ContextGoal
import ContextSyntax
import Adequacy

/- A continuation takes a preservation argument and then an actual
   typing derivation. Compare that derivation with the result index in
   the claim before the HOAS model erases hidden arguments. -/
namespace No.Stlc.Hoas.Contextual
open No.Coverage.Schedule.Source (Rows named named_ok Constant)
open Eliminators (lift refs shift)

structure Evidence where
  source : Explicit.Raw
  result : Explicit.Raw
  type : Explicit.Raw
  eval : Explicit.Raw
  typing : Explicit.Raw
  answer : Explicit.Raw

def Evidence.claim (e : Evidence) (op : Nat) : Explicit.Raw :=
  .app (.app (.app (.app (.app (.app (.atom op) e.source) e.result) e.type) e.eval) e.typing) e.answer

def Evidence.output (e : Evidence) (op : Nat) : Explicit.Raw := .app (.app (.atom op) e.result) e.type

private def readClaim (op : Nat) : Explicit.Raw → Option Evidence
  | .app (.app (.app (.app (.app (.app (.atom i) m) v) t) e) d) a =>
    if op = i then some ⟨m,v,t,e,d,a⟩ else none
  | _ => none

private theorem read_claim {op r e} (h : readClaim op r = some e) : r = e.claim op := by
  unfold readClaim at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next eq => subst op; cases h; rfl

-- All three typing domains describe the claim's output. The second
-- arrow is under two binders. The final live argument is under k alone.
def domains (x : Located) : Option (Evidence × Nat) := do
  let g := x.rows
  let (dom,result) ← children g "pi 1" x.ty
  let (claim,inner) ← children g "arrow w" dom
  let (first,second) ← children g "arrow 1" inner
  let op ← named g x.seen.plan.family
  let e ← readClaim op.slot (← syntaxAt g claim)
  let pos := x.seen.roles.idxOf "of"
  guard (x.seen.roles[pos]? = some "of")
  let label ← x.seen.plan.names[pos]?
  let ofType ← named g label
  let out := e.output ofType.slot
  guard (syntaxAt g first = some (lift 1 0 out) ∧
    syntaxAt g second = some (lift 2 0 out) ∧ syntaxAt g result = some (lift 1 0 out))
  let b ← lambdaBody g x.term
  let (mid,live) ← children g "app" b
  let (k,_) ← children g "app" mid
  guard (g[k]? = some "var 0")
  return (e,live)

def compare (x : Located) : Option Evidence := do
  let (e,live) ← domains x
  guard (syntaxAt x.rows live = some (lift 1 0 e.answer))
  return e

def Linked (x : Located) (e : Evidence) :=
  let g := x.rows
  ∃ dom result claim inner first second op, ∃ pos : Nat, ∃ label typing b mid live k witness,
    Edge g "pi 1" x.ty dom result ∧
    Edge g "arrow w" dom claim inner ∧ Edge g "arrow 1" inner first second ∧
    Constant g x.seen.plan.family op ∧ Occurs g claim (e.claim op) ∧
    x.seen.roles[pos]? = some "of" ∧ x.seen.plan.names[pos]? = some label ∧
    Constant g label typing ∧
    Occurs g first (lift 1 0 (e.output typing)) ∧
    Occurs g second (lift 2 0 (e.output typing)) ∧
    Occurs g result (lift 1 0 (e.output typing)) ∧
    b < x.term ∧ g[x.term]? = some s!"lam {b}" ∧
    Edge g "app" b mid live ∧ Edge g "app" mid k witness ∧ g[k]? = some "var 0" ∧
    ∃ t, Occurs g live t ∧ t = lift 1 0 e.answer ∧
      refs 0 t = (refs 0 e.answer).map (shift 1)

theorem compared {x e} (ok : compare x = some e) : Linked x e := by
  simp [compare,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨e,live,read,hit,rfl⟩ := ok
  simp [domains,guard,Option.bind_eq_some_iff] at read
  obtain ⟨dom,result,a,claim,inner,b,first,second,c,op,name,raw,start,
    evidence,recovered,role,label,index,typ,atType,⟨firstEq,secondEq,returnEq⟩,
    bodyAt,lam,mid,idx,f,k,⟨w,h⟩,kEq,rfl,rfl⟩ := read
  rw [read_claim recovered] at start
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,edge a,edge b,edge c,
    ⟨_,named_ok name⟩,observed start,role,index,⟨_,named_ok atType⟩,observed firstEq,
    observed secondEq,observed returnEq,(body lam).1,(body lam).2,edge f,edge h,kEq,
    _,observed hit,rfl,Eliminators.refs_lift _ _ _⟩

def replay (text name dag : String) : Option (Located × Evidence) := do
  let x ← locate text name dag
  return (x,← compare x)

theorem replayed {text name dag x e} (hit : replay text name dag = some (x,e)) :
    check text name dag = some x.seen ∧ Bound text name dag x.seen ∧
    Linked x e ∧ ∃ ty tm : Nat,
      EventText.tableBody "NO-LF-1" dag 1048576 =
        some (x.rows ++ [s!"bind {name} {ty} {tm}"]) ∧
      focus x.seen.plan x.rows 0 ty tm (telescope x.seen.plan x.seen.roles x.seen.path) =
        some (x.ty,x.term) := by
  simp [replay,Option.bind_eq_some_iff] at hit
  obtain ⟨read,valid⟩ := hit
  obtain ⟨bound,position⟩ := located read
  exact ⟨by simp [check,read],bound,compared valid,position⟩

#print axioms compared
#print axioms replayed

-- In ordinary STLC the ignored function may take either hidden type.
-- The erased typing and its outer judgment agree, while presLam fixes
-- the derivation itself. This is why replay compares the full LF terms.
open No.Core

private def value := Term.lam (.app (.lam (.var 2)) (.lam (.var 0)))
private def typedVia (a : Tp) : Of [.base] value (.arr .base .base) :=
  .lam (.app (a:=.arr a a) (.lam (.hyp rfl)) (.lam (.hyp rfl)))

theorem same_erasure : ∃ (m : Term) (e : Eval m m) (a : Tp) (d other : Of [.base] m a),
    proof d = proof other ∧ Pres e d d ∧ ¬ Pres e d other := by
  refine ⟨value,.lam,_,typedVia .base,typedVia (.arr .base .base),rfl,.lam,?_⟩
  intro h
  cases h

#print axioms same_erasure
end No.Stlc.Hoas.Contextual
