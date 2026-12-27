import LFRelativeEta
import LFRelativeSupport
import LFRelativeForced
import LFRelativeCall
import LFRelativeAbstract
import LFRelative

/- Enumerate source heads and fixed dependent arguments. Each independent domain
   contributes one port with its own list of terms. No step takes the
   Cartesian product of those lists. -/
namespace No.LFRelative
open Explicit (Raw)
open Kernel (Grade)
open Eliminators (Telescope telescope Ref refs)
set_option autoImplicit false

namespace Catalog

def selectors (b : Branch) := 1 + (b.ports.map List.length).sum

private structure State where
  fuel : Nat
  room : Nat := 4096
  rev : List Branch := []
  exactRoom : (rev.map selectors).sum + room = 4096

private abbrev Work := StateT State Option

private def charge (n : Nat) : Work Unit := do
  let s ← get
  guard (n ≤ s.fuel)
  set {s with fuel := s.fuel-n}

private def pay {α : Type} (f : Nat → Option (α × Nat)) : Work α := fun s => do
  let (x,n) ← f s.fuel
  guard (n ≤ s.fuel)
  return (x,{s with fuel := n})

private def reserve (t : Raw) : Work Unit :=
  pay fun n => (Meter.reserve t n).map fun k => ((),k.val)

private def insert (args : List Raw) (t : Raw) : Work Raw :=
  pay fun n => (Meter.subst args t n).map Subtype.val

-- Retain a charge for structural comparisons without rescanning a
-- large type at every inexpensive mismatch.
private structure Normal where
  ty : Raw
  size : Nat

private def norm (t : Raw) : Work Normal := do
  let v ← pay fun n => (Meter.normalize t n).map Subtype.val
  return ⟨v,(EventText.CoreReduct.dimensions v).1⟩

private def same (a b : Normal) : Work Bool := do
  charge (1 + min a.size b.size)
  return decide (a.ty = b.ty)

private structure Candidate where
  term : Raw
  type : Normal

-- Track occurrences of the current binder through nested domains.
private def uses (d : Nat) : Raw → Bool
  | .var j => j == d
  | .pi _ x y => uses d x || uses (d+1) y
  | .app x y => uses d x || uses d y
  | t => decide (Ref.bound 0 ∈ refs d t)

private theorem uses_iff (t : Raw) (d : Nat) :
    uses d t = true ↔ Ref.bound 0 ∈ refs d t := by
  induction t generalizing d with
  | var i =>
    simp only [uses,beq_iff_eq,refs]
    split <;> simp <;> omega
  | _ => simp_all [uses,refs]

private structure Unary where
  head : Raw
  dom : Normal
  result : Normal

-- If a product ignores its input, dropping the binder still lowers
-- the indices of captured locals. Compute the codomain once per head.
private def unaries (xs : List Candidate) : Work (Array Unary) := do
  let mut fs := #[]
  for x in xs do
    charge 1
    if let .pi _ dom body := x.type.ty then
      reserve body
      unless uses 0 body do
        let result ← norm (← insert [.var 0] body)
        fs := fs.push ⟨x.term,⟨dom,x.type.size⟩,result⟩
  return fs

private structure Context where
  rows : Array Entry
  locals : Telescope
  goal : Normal
  target : Raw
  linear : Nat
  leaves : List Candidate
  functions : Array Unary

-- Binder types are relative to the older locals, as in Signature.infer.
private def candidates (rows : Array Entry) (ls : Telescope) : Work (List Candidate) := do
  let mut rev : List Candidate := []
  for ((_,ty),i) in ls.zipIdx do
    reserve ty
    rev := ⟨.var i,← norm (Eliminators.lift (i+1) 0 ty)⟩ :: rev
  let mut xs := rev.reverse
  for (e,i) in rows.toList.zipIdx do
    xs := ⟨.atom (i+3),← norm e.ty⟩ :: xs
  for (t,a) in [(Raw.nat,Raw.universe),(intTy,.universe),(voidTy,.universe),(widen,widenTy)] do
    xs := ⟨t,← norm a⟩ :: xs
  return xs.reverse

-- A singleton argument fixes an exact term, including any widening
-- operation. The grade-specific footprint is taken from kernel flow.
private def operand (ctx : Context) (q : Grade) (a term : Raw) : Work (Option Operand) := do
  let some u ← pay (tryCheckOpen ctx.rows ctx.locals a term) | return none
  let some rs := reads q u | return none
  unless rs.all (· < ctx.linear) do return none
  return some ⟨term,rs⟩

-- Only a rigid occurrence in the public result supplies a filter.
-- The candidate term is normalized before comparing it to this hint.
def permits (hint : Option Raw) (normal : Raw) : Bool :=
  hint.all fun t => decide (normal = t)

theorem permits_forced {body goal x : Raw} {post pre : List Raw}
    (len : post.length = (telescope body).1.length)
    (hit : Eliminators.aliases primitive 1 (Eliminators.instantiate
      (post ++ x::pre) 0 (telescope body).2) = goal) :
    permits (forced body goal) (Eliminators.aliases primitive 1 x) = true := by
  cases hint : forced body goal with
  | none => rfl
  | some t => simpa [permits] using forced_eq hint len hit

private def append (ctx : Context) (q : Grade) (a : Raw) (hint : Option Raw) (term : Raw)
    (out : Array Operand) : Work (Array Operand) := do
  if hint.isSome then
    let actual ← norm term
    charge actual.size
    unless permits hint actual.ty do return out
  let some x ← operand ctx q a term | return out
  guard (out.size < 4096)
  return out.push x

-- A unary application occupies one operand position. Keep all its
-- reads together. A natural result may also be widened explicitly.
private def ordinary (ctx : Context) (q : Grade) (a : Raw) (want : Normal) (hint : Option Raw) :
    Work (Array Operand) := do
  let mut out := #[]
  for x in ctx.leaves do
    if ← same x.type want then out ← append ctx q a hint x.term out
  for f in ctx.functions do
    let direct ← same f.result want
    let convert := want.ty == intTy && f.result.ty == .nat
    if direct || convert then
      for y in ctx.leaves do
        if ← same y.type f.dom then
          let applied := Raw.app f.head y.term
          out ← append ctx q a hint (if convert then .app widen applied else applied) out
  return out

private def unroll (xs : List Raw) : Raw → Raw × List Raw
  | .app f x => unroll (x::xs) f
  | t => (t,xs)

private def reference (prior : List Raw) (skip : Nat) (arg : Raw) : Option Raw := do
  let x ← match arg with
    | .var j => if skip ≤ j then prior[j-skip]? else none
    | t => some t
  match x with
  | .var _ | .atom _ | .nat => some x
  | _ => none

-- In the final codomain the current binder sits below every remaining
-- product. Actual arguments preceding it occur in reverse stack order.
private def indices (body : Raw) (prior : List Raw) (arity : Nat) : Option (List Raw) := do
  let (tail,target) := telescope body
  let (.var j,args) := unroll [] target | failure
  guard (j = tail.length ∧ args.length = arity)
  args.mapM (reference prior (j+1))

-- The two possible abstractions are a small separate list. An
-- expansion below can already be the full goal abstraction.
private def endpoints (ctx : Context) (a body : Raw) (prior : List Raw)
    (hint : Option Raw) (arity : Nat) : Work (List Operand) := do
  reserve body
  charge (arity*(1+prior.length))
  let some refs := indices body prior arity | return []
  reserve ctx.target
  let dim := EventText.CoreReduct.dimensions ctx.target
  unless dim.1+arity ≤ 32768 ∧ dim.2+arity ≤ 256 do return []
  charge (dim.1*(2*arity+3)+3*arity)
  let full := EventText.closeLams arity (abstractMotive refs ctx.target)
  let fixed := EventText.closeLams arity (Eliminators.lift arity 0 ctx.target)
  let out ← append ctx .zero a hint full #[]
  if full = fixed then return out.toList
  return (← append ctx .zero a hint fixed out).toList

-- A covered family may keep both its reference and its full expansion
-- in one port. Only the reference specializes the rest of the call.
private def families (ctx : Context) (a body : Raw) (prior : List Raw)
    (hint : Option Raw) (arity : Nat) (xs : Array Operand) : Work (List (List Operand)) := do
  let mut extra ← endpoints ctx a body prior hint arity
  reserve body
  let covered := hint.isNone && 2*arity+1 ≤ 256 && Eta.covered 0 arity body
  let mut groups := #[]
  let mut total := xs.size
  for x in xs do
    if covered && Eta.lexical x.term then
      -- n lambdas, n applications, n variables and one lexical head.
      -- Include comparisons with at most two existing endpoints.
      charge (3*(3*arity+1))
      let term := Eta.expand arity x.term
      if let some y ← operand ctx .zero a term then
        guard (total < 4096)
        total := total + 1
        extra := extra.filter (·.term != term)
        groups := groups.push [x,y]
        continue
    groups := groups.push [x]
  guard (total + extra.length ≤ 4096)
  return groups.toList ++ extra.map (fun x => [x])

private def options (ctx : Context) (q : Grade) (a body : Raw) (prior : List Raw)
    (hint : Option Raw) : Work (List (List Operand)) := do
  let want ← norm a
  let xs ← ordinary ctx q a want hint
  if q = .zero then
    let (args,last) := telescope want.ty
    if !args.isEmpty && last == .universe then
      return ← families ctx a body prior hint args.length xs
  return xs.toList.map (fun x => [x])

-- The space account includes every branch selector and every alternative
-- before the additional occupancy equations of the tape compiler.
private def save (linear head : Nat) (ports : List (List Operand)) (cells : Nat)
    (counted : 1 + (ports.map List.length).sum = cells) : Work Unit := do
  charge (cells+linear)
  let b : Branch := ⟨head,ports.reverse⟩
  unless supported linear b.ports do return ()
  let state ← get
  if fits : cells ≤ state.room then
    have price : selectors b = cells := by
      simpa only [selectors,b,List.map_reverse,List.sum_reverse_nat] using counted
    set { state with
      room := state.room-cells
      rev := b::state.rev
      exactRoom := by
        rw [List.map_cons,List.sum_cons,price]
        have room := state.exactRoom
        omega}
  else failure

private def descend (ctx : Context) (head : Nat) :
    Raw → List Raw → (ports : List (List Operand)) → (cells : Nat) →
      1 + (ports.map List.length).sum = cells → Work Unit
  | .pi q dom body,args,ports,cells,counted => do
    charge 1
    let a ← insert args dom
    reserve body
    let dependent := uses 0 body
    let hint ← if dependent then do
        reserve body
        charge ctx.goal.size
        pure (forced body ctx.goal.ty)
      else pure none
    let groups ← options ctx q a body args hint
    let rows := if dependent then groups else [groups.flatten]
    for row in rows do
      let x::_ := row | continue
      let next := cells+row.length
      guard (next ≤ 4096)
      descend ctx head body (x.term::args) (row::ports) next (by
        simp only [List.map_cons,List.sum_cons,next]; omega)
  | ty,args,ports,cells,counted => do
    let endType ← norm (← insert args ty)
    if ← same endType ctx.goal then save ctx.linear head ports cells counted


-- The same open-goal environment supplies both global applications
-- and candidate bodies under a callback's own telescope.
private def context (s : Source) (rows : Array Entry) : Work (Context × Raw) := do
  reserve s.goal
  let (locals,goal) ← pay fun n => (Call.openGoal s n).map fun (ls,a,k) => ((ls,a),k)
  let leaves ← candidates rows locals
  let ctx : Context := ⟨rows,locals,← norm goal,(telescope s.goal).2,s.linear,leaves,← unaries leaves⟩
  return (ctx,goal)

-- Only declarations before stop are available. Ordinary operands
-- include local variables and unary applications of matching types.
-- These are proposals: registration must check each closed lambda
-- again at the actual domain and grade of the receiving application.
private def closures (ds : Array Entry) (stop : Nat) (erased : Bool) (a : Raw) : Work (List Raw) := do
  guard (stop ≤ ds.size ∧ stop ≤ 4096)
  charge (1 + 3*stop)
  let rows := ds.extract 0 stop
  let (ctx,goal) ← context ⟨rows.toList,"",a,[]⟩ rows
  let arity := ctx.locals.length
  -- Before closing the telescope, reusable and linear arguments
  -- both need the local reads. An erased argument skips its entire
  -- flow, including its own binders. Its type is still checked.
  let bodies ← ordinary ctx (if erased then .zero else .one) goal ctx.goal none
  let mut rev := []
  for x in bodies do
    charge (2 + arity + 5*(ctx.linear + x.reads.length))
    unless erased || supported ctx.linear [[x]] do continue
    reserve x.term
    let dim := EventText.CoreReduct.dimensions x.term
    unless dim.1+arity ≤ 32768 ∧ dim.2+arity ≤ 256 do continue
    rev := EventText.closeLams arity x.term :: rev
  return rev.reverse

def lambdaProposals (ds : Array Entry) (stop : Nat) (q : Grade) (a : Raw) (fuel : Nat) :
    Option (List Raw × Nat) := do
  let (terms,final) ← (closures ds stop (q == .zero) a).run ⟨fuel,4096,[],rfl⟩
  guard (final.fuel ≤ fuel)
  return (terms,final.fuel)

private def generate (s : Source) : Work Unit := do
  let (ctx,_) ← context s s.decls.toArray
  for (e,i) in s.decls.zipIdx do
    charge 1
    unless (telescope e.ty).2 == .universe do
      descend ctx (i+3) e.ty [] [] 1 rfl
  descend ctx 2 widenTy [] [] 1 rfl

end Catalog

def catalog (s : Source) : Option (List Branch) := do
  guard (s.decls.length ≤ 4096)
  let (_,final) ← (Catalog.generate s).run ⟨allowance,4096,[],rfl⟩
  return final.rev.reverse

theorem catalog_bound {s : Source} {bs : List Branch} (ok : catalog s = some bs) :
    (bs.map Catalog.selectors).sum ≤ 4096 := by
  simp only [catalog,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,⟨_,final⟩,_,rfl⟩ := ok
  rw [List.map_reverse,List.sum_reverse_nat]
  exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq final.exactRoom)

#print axioms Catalog.lambdaProposals
#print axioms catalog_bound
#print axioms Catalog.permits_forced
#print axioms Catalog.uses_iff
#print axioms catalog
end No.LFRelative
