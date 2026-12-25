import ContextRows
import ScheduleSource

/- A context ends at a linear continuation for an indexed preservation
   judgment. Constructors in block domains are resolved by their schedule
   positions. Every named product has its own lambda in the binding. -/
namespace No.Stlc.Hoas.Contextual
open No.Coverage
open No.Coverage.Schedule (Plan)
open No.Kernel (Grade)
open No.Coverage.Schedule.Source (Rows quantity Pattern patternAt named)

def children (g : Rows) (tag : String) (i : Nat) : Option (Nat × Nat) := do
  let row ← g[i]?
  let right :: left :: _ := (row.splitOn " ").reverse | failure
  let j ← EventText.number left
  let k ← EventText.number right
  guard (j < i ∧ k < i ∧ row = s!"{tag} {j} {k}")
  return (j,k)

def lambdaBody (g : Rows) (i : Nat) : Option Nat := do
  let row ← g[i]?
  let [_,body] := row.splitOn " " | failure
  let j ← EventText.number body
  guard (j < i ∧ row = s!"lam {j}")
  return j

def Edge (g : Rows) (tag : String) (i j k : Nat) :=
  j < i ∧ k < i ∧ g[i]? = some s!"{tag} {j} {k}"

theorem edge {g tag i j k} (hit : children g tag i = some (j,k)) :
    Edge g tag i j k := by
  unfold children at hit
  obtain ⟨row,pos,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,⟨a,b,rfl⟩,rfl,rfl⟩ := hit
  exact ⟨a,b,pos⟩

theorem body {g i j} (hit : lambdaBody g i = some j) :
    j < i ∧ g[i]? = some s!"lam {j}" := by
  unfold lambdaBody at hit
  obtain ⟨row,pos,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,a,rfl⟩ := hit
  exact ⟨a,pos⟩

-- Keep the physical claim spine. Its evaluation and typing terms
-- can themselves contain LF abstractions, outside the block grammar.
private def spine (g : Rows) : Nat → Nat → Option Nat
  | 0,i => some i
  | n+1,i => do spine g n (← children g "app" i).1

inductive Spine (g : Rows) (head : Nat) : Nat → Nat → Prop where
  | empty : Spine g head 0 head
  | app : Edge g "app" i j k → Spine g head n j → Spine g head (n+1) i

private theorem followed {g n i head} (hit : spine g n i = some head) :
    Spine g head n i := by
  induction n generalizing i with
  | zero => cases hit; exact .empty
  | succ n ih =>
    obtain ⟨⟨j,k⟩,seen,rest⟩ := Option.bind_eq_some_iff.mp hit
    exact .app (edge seen) (ih rest)

private def terminal (p : Plan) (g : Rows) (ty tm : Nat) : Option Unit := do
  let (dom,_) ← children g "pi 1" ty
  let (claim,next) ← children g "arrow w" dom
  let _ ← children g "arrow 1" next
  let op ← named g p.family
  guard (spine g 6 claim = some op.slot)
  let b ← lambdaBody g tm
  let (mid,_) ← children g "app" b
  let (k,_) ← children g "app" mid
  guard (g[k]? = some "var 0")

def Terminal (p : Plan) (g : Rows) (ty tm : Nat) :=
  (∃ dom goal claim next a b op, Edge g "pi 1" ty dom goal ∧
    Edge g "arrow w" dom claim next ∧ Edge g "arrow 1" next a b ∧
    Coverage.Schedule.Source.Constant g p.family op ∧ Spine g op 6 claim) ∧
  ∃ b mid out k proof, b < tm ∧ g[tm]? = some s!"lam {b}" ∧
    Edge g "app" b mid out ∧ Edge g "app" mid k proof ∧ g[k]? = some "var 0"

private theorem final {p g ty tm} (hit : (terminal p g ty tm).isSome) :
    Terminal p g ty tm := by
  obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp hit
  simp [terminal,guard,Option.bind_eq_some_iff] at h
  obtain ⟨d,⟨y,e⟩,c,n,f,⟨a,b,t⟩,op,decl,sp,x,l,j,⟨v,m⟩,k,⟨w,r⟩,pos⟩ := h
  exact ⟨⟨_,_,_,_,_,_,_,edge e,edge f,edge t,⟨_,Coverage.Schedule.Source.named_ok decl⟩,
    followed sp⟩,_,_,_,_,_,(body l).1,(body l).2,edge m,edge r,pos⟩

-- Retain the two addresses reached by this exact binder path so an
-- optional stronger check can compare the terms at the continuation.
def focus (p : Plan) (g : Rows) :
    Nat → Nat → Nat → List (Grade × P) → Option (Nat × Nat)
  | _,ty,tm,[] => do
    terminal p g ty tm
    return (ty,tm)
  | n,ty,tm,(q,d)::rest => do
    let (a,b) ← children g s!"pi {quantity q}" ty
    guard (patternAt g p.names n d = some a)
    focus p g (n+1) b (← lambdaBody g tm) rest

def visit (p : Plan) (g : Rows) (n ty tm : Nat) (ds : List (Grade × P)) :=
  (focus p g n ty tm ds).isSome

inductive Cursor (p : Plan) (g : Rows) : Nat → Nat → Nat → List (Grade × P) → Prop where
  | done : Terminal p g ty tm → Cursor p g n ty tm []
  | field : Edge g s!"pi {quantity q}" ty a b → Pattern g p.names n d a →
      u < tm → g[tm]? = some s!"lam {u}" → Cursor p g (n+1) b u rest →
      Cursor p g n ty tm ((q,d)::rest)

theorem visited {p g n ty tm ds} (hit : visit p g n ty tm ds) :
    Cursor p g n ty tm ds := by
  obtain ⟨pair,read⟩ := Option.isSome_iff_exists.mp hit
  clear hit
  induction ds generalizing n ty tm with
  | nil =>
    obtain ⟨_,terminalHit,_⟩ := Option.bind_eq_some_iff.mp read
    exact .done (final (Option.isSome_iff_exists.mpr ⟨_,terminalHit⟩))
  | cons field ds ih =>
    cases field
    simp [focus,guard,Option.bind_eq_some_iff] at read
    obtain ⟨a,b,step,domain,u,lam,rest⟩ := read
    exact .field (edge step) (Coverage.Schedule.Source.pattern_ok domain)
      (body lam).1 (body lam).2 (ih rest)

theorem Cursor.slot {p g n ty tm ds} (cursor : Cursor p g n ty tm ds)
    {i : Nat} {q x} (hit : ds[i]? = some (q,x)) :
    Coverage.Schedule.Source.At g p.names (n+i) ⟨.named,q,.pattern x⟩ := by
  induction cursor generalizing i with
  | done => contradiction
  | field edge seen _ _ _ ih =>
    cases i with
    | zero =>
      cases hit
      exact ⟨_,"pi",_,_,.term seen,rfl,edge.1,edge.2⟩
    | succ i =>
      rw [← Nat.add_assoc,Nat.add_right_comm]
      exact ih hit

#print axioms visited
end No.Stlc.Hoas.Contextual
