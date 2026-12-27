import OpenLawTemplateTyping

/- Recover the typed template of a concrete checked neutral. Only a
   live linear operand of a nondependent product varies. Every other
   operand is checked at its original type and grade and must contribute
   no live reads. Slots are resolved against the complete LF scope. -/
namespace No.OpenLaw.Template
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature lift instantiate refs Ref Scoped)
open EventText.Subject
open EventText.CoreReduct (visit dimensions extent)
open ClassEvaluation (neutral)
open Permutation (Assigned)

variable {q : Request} {s : Service q} {a x : Raw}

private theorem parts {f} (h : Local s (.app f x)) : Local s f ∧ Local s x := by
  have pair := Bool.and_eq_true_iff.mp h.1
  have inside : Scoped s.binders.length f ∧ Scoped s.binders.length x := by
    simpa [Scoped,refs,or_imp,forall_and] using h.2
  exact ⟨⟨pair.1,inside.1⟩,pair.2,inside.2⟩

private structure Head (s : Service q) where
  ty : Raw
  shape : Template
  typed : Typed s shape ty

private def keep (s : Service q) (x : Raw) (ok : Local s x) (ty : Raw) : Option (Head s) := do
  let ⟨u,h⟩ ← (Replay.check s.context ty x).attach
  if free : LFRelative.footprint u = some [] then
    return ⟨ty,.fixed x,.fixed ok (Replay.checked h) free⟩
  failure

private def price (t : Raw) (fuel : Nat) : Option Nat := do
  let left ← visit t (min 32768 fuel)
  return fuel - (min 32768 fuel-left)

private def infer (s : Service q) :
    (x : Raw) → Local s x → Nat → Option (Head s × Nat)
  | .var i,ok,fuel => do
    let width := s.binders.length+1
    guard (width ≤ fuel)
    let (grade,ty) ← s.context.locals[i]?
    let left ← price ty (fuel-width)
    let a := lift (i+1) 0 ty
    if grade == .one then return (⟨a,.hole a,.hole⟩,left)
    return (← keep s (.var i) ok a,left)
  | .proj side t,ok,fuel => do
    let (⟨.both a b,shape,proof⟩,left) ← infer s t ok fuel | failure
    return (⟨if side then a else b,.proj side shape,.proj proof⟩,left)
  | .app f x,ok,fuel => do
    let (⟨.pi g a b,shape,proof⟩,left) ← infer s f (parts ok).1 fuel | failure
    let left ← price (.pi g a b) left
    if fresh : g = .one ∧ Ref.bound 0 ∉ refs 0 b then
      let (op,rest) ← infer s x (parts ok).2 left
      if eq : op.ty = a then
        return (⟨instantiate [.var 0] 0 b,.app shape op.shape,
          .app (fresh.1 ▸ proof) (eq ▸ op.typed) fresh.2⟩,rest)
      failure
    else
      -- The fixed subtrees are disjoint. Reserve the maximum allowed
      -- intermediate type per node before replaying that argument.
      let d := dimensions x
      let size := extent [d] 0 b
      let work := d.1*32768 + size.1
      guard (work ≤ left && size.1 ≤ 32768 && size.2 ≤ 256)
      let ⟨u,h⟩ ← (Replay.check s.context a x).attach
      if free : LFRelative.reads g u = some [] then
        return (⟨instantiate [x] 0 b,.app shape (.fixed x),
          .argument proof (parts ok).2 (Replay.checked h) free⟩,left-work)
      failure
  | _,_,_ => none

private theorem price_left {ty : Raw} {fuel left} (done : price ty fuel = some left) : left ≤ fuel := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp done
  cases ok
  exact Nat.sub_le ..

private theorem infer_left {ok fuel left} {p : Head s} (hit : infer s x ok fuel = some (p,left)) :
    left ≤ fuel := by
  induction x generalizing fuel left p with
  | var i =>
    rw [infer] at hit
    obtain ⟨_,_,_,_,_,paid,hit⟩ := (by simpa only [Option.bind_eq_bind,
      Option.bind_eq_some_iff] using hit)
    split at hit
    · cases hit
      exact Nat.le_trans (price_left paid) (Nat.sub_le ..)
    simp only [Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,hit⟩ := hit
    cases hit
    exact Nat.le_trans (price_left paid) (Nat.sub_le ..)
  | proj side t ih =>
    rw [infer] at hit
    obtain ⟨⟨⟨ty,_,_⟩,_⟩,done,rest⟩ := Option.bind_eq_some_iff.mp hit
    cases ty <;> cases rest
    exact ih done
  | app f x l r =>
    rw [infer] at hit
    obtain ⟨⟨⟨ty,_,_⟩,_⟩,first,tail⟩ := Option.bind_eq_some_iff.mp hit
    cases ty <;> try contradiction
    obtain ⟨_,price,step⟩ := Option.bind_eq_some_iff.mp tail
    have le := Nat.le_trans (price_left price) (l first)
    split at step
    · obtain ⟨⟨_,_⟩,second,finish⟩ := Option.bind_eq_some_iff.mp step
      dsimp only at finish
      split at finish <;> cases finish
      exact Nat.le_trans (r second) le
    · obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨⟨_,_⟩,_,step⟩ := Option.bind_eq_some_iff.mp step
      dsimp only at step
      split at step <;> cases step
      exact Nat.le_trans (Nat.sub_le ..) le
  | _ => contradiction

structure Example (s : Service q) (a : Raw) where
  shape : Template
  typed : Typed s shape a
  order : List Nat
  assigned : Assigned (supply s.binders) shape.demand order

def capture (s : Service q) (a x : Raw) (checked : s.Branch a x) (fuel : Nat) :
    Option (Example s a × Nat) := do
  let n := s.binders.length
  guard (n < 256)
  let left ← visit x (min fuel 32768)
  let size := min fuel 32768-left
  -- Pay for the tree, lexical lookups, the dense order check and
  -- the lifted supply labels at this leaf before inspecting them.
  let overhead := (n+6)*size + (n+1)*(n+1)
  guard (overhead ≤ fuel)
  let balance ← price s.expanded.dataRaw (fuel-overhead)
  if plain : neutral n x then
    let (p,left) ← infer s x ⟨plain,checked.1⟩ balance
    if eq : p.ty = a then
      let js ← p.shape.read (slots s.binders) x
      let tys := supply s.binders
      if ok : js.Perm (List.range tys.length) ∧
          js.map (fun j => tys[j]?) = p.shape.demand.map some then
        return (⟨p.shape,eq ▸ p.typed,js,(Permutation.matches_iff.mpr ok.2),ok.1⟩,left)
  failure

theorem captured {checked fuel left} {e : Example s a}
    (hit : capture s a x checked fuel = some (e,left)) :
    e.shape.fill (slots s.binders) e.order = some x ∧ left ≤ fuel := by
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,_,_,_,paid,h⟩ := hit
  split at h <;> try contradiction
  obtain ⟨⟨p,_⟩,built,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  obtain ⟨js,read,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> cases h
  exact ⟨(fill_iff (slots_distinct _)).mpr read,
    Nat.le_trans (infer_left built) (Nat.le_trans (price_left paid) (Nat.sub_le ..))⟩

#print axioms captured
end No.OpenLaw.Template
