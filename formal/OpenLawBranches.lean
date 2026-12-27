import OpenLawCatalog
import RawDistinct

/- Find neutral terms for a single open component. Search consults no
   caller or assignment. Replay at the original telescope, independently
   of the search and its pruning, is what certifies each alternative. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open Kernel (Grade)
open Eliminators (lift instantiate)
open EventText.CoreReduct (dimensions extent visit)

namespace Branches

-- The limit is shared across goals, siblings and failed branches.
-- A rejected charge aborts discovery, not just the current candidate.
private abbrev Work := ReaderT Nat (StateT Nat Option)

private def spend (n : Nat) : Work Unit := do
  let used ← get
  guard (used + n ≤ (← readThe Nat))
  set (used+n)

-- The bit is the original mixed de Bruijn position, irrespective
-- of the type of the binder. An erased subterm may refer to any slot.
private abbrev Stock := Option Nat

private def take (q : Grade) (i : Nat) : Stock → Option Stock
  | none => some none
  | some w =>
    match q with
    | .one => if w.testBit i then some (some (w-2^i)) else none
    | .many => some (some w)
    | .zero => none

private def operand (q : Grade) (stock : Stock) : Stock :=
  match q,stock with
  | .zero,_ | _,none => none
  | .many,_ => some 0
  | .one,w => w

private structure Seed where
  id : Nat
  grade : Grade
  ty : Raw
  nodes : Nat
  earlier : Nat

private structure Context where
  heads : Array Seed
  live : Nat
  depth : Nat

-- A binder's domain is relative to the older part of the telescope.
-- Lift it once to the whole scope before making any projections.
private def context (bs : Eliminators.Telescope) (grouped : Bool) : Work Context := do
  let n := bs.length
  guard (n < 256)
  spend n
  let mut heads : Array Seed := #[]
  let mut live := 0
  for ((q,a),j) in bs.zipIdx do
    let i := n-1-j
    let some left := visit a 32768 | failure
    let nodes := 32768-left
    spend nodes
    let ty := lift (i+1) 0 a
    -- A representative takes the earliest still available member
    -- of each exact linear domain. The ordinary collector keeps
    -- every original position, in the same order and at the same cost.
    let mut earlier := 0
    if grouped && q == .one then
      spend ((nodes+1)*(heads.size+1))
      for v in heads do
        if v.grade == .one && v.ty == ty then earlier := earlier + 2^v.id
    heads := heads.push ⟨i,q,ty,nodes,earlier⟩
    if q == .one then live := live + 2^i
  return ⟨heads,live,256-n⟩

-- Carry actual open types, including dependencies on earlier arguments.
-- Counts bound copying a term and repeating its lexical lookups at replay.
private structure Term where
  raw : Raw
  ty : Raw
  left : Stock
  size : Nat
  height : Nat
  typeSize : Nat
  replay : Nat

private def project (t : Term) (side : Bool) (a : Raw) : Term :=
  ⟨.proj side t.raw,a,t.left,t.size+1,t.height+1,t.typeSize,t.replay+1⟩

-- The size of the substituted result is known before any copies are
-- made. Reserve the complete new type and term before retaining them.
private def apply (q : Grade) (body : Raw) (f x : Term) : Work (Option Term) := do
  spend (1+f.typeSize)
  let size := f.size+x.size+1
  let height := max f.height x.height + 1
  let dim := extent [(x.size,x.height)] 0 body
  if size > 32768 || dim.1 > 32768 || dim.2 > 256 then return none
  spend (size+dim.1)
  let rest := if q == .one then x.left else f.left
  let cost := f.replay + x.replay + f.typeSize + dim.1 + 1
  return some ⟨.app f.raw x.raw,instantiate [x.raw] 0 body,rest,size,height,dim.1,cost⟩

-- Look only at the rigid head for pruning. Actual type equality
-- (including every index) is still required at the candidate.
private def root : Raw → Raw
  | .app f _ => root f
  | t => t

private def possible (goal : Raw) : Raw → Bool
  | .pi _ _ b => match goal with | .pi .. => true | _ => possible goal b
  | .both a b => match goal with | .both .. => true | _ => possible goal a || possible goal b
  | a => root a == goal

-- A later live operand can consume a slot after the recursive argument.
-- For example, f (f u v) w must not reserve an arbitrary address for w.
private def pending : Raw → Bool
  | .pi q _ b => q == .one || pending b
  | .both a b => pending a || pending b
  | _ => false

private abbrev History := List ((Raw × Stock) × Nat)

private structure Query where
  target : Raw
  key : Raw
  size : Nat
  history : History
  later : Nat
  applications : Bool

-- Direct reads and projections are always available. At an identical
-- goal and stock, another application requires a new pending opportunity
-- since the last visit. At most one productive repetition per remaining
-- slot can spend a distinct resource in a delayed sibling.
private def request (a : Raw) (size : Nat) (stock : Stock) (past : History) (later : Nat) :
    Work Query := do
  spend (1 + (1+size) * (1+past.length))
  let key := (a,stock)
  let prior := past.filter (·.1 == key)
  let active ← match prior with
    | [] => pure true
    | (_,before) :: _ => do
      let bits := stock.getD 0
      spend (1 + bits.log2)
      pure (before < later && prior.length ≤ UseCount.population bits)
  return ⟨a,root a,size,(key,later)::past,later,active⟩

-- One transition enters the request and one inspects its head.
-- Heights count actual syntax, including each projection and argument.
private def collect (ctx : Context) :
    Nat → Query → Stock → Option Term → Array Term → Work (Array Term)
  | 0,_,_,_,out => pure out
  | d+1,g,stock,none,out => do
    spend (ctx.heads.size+1)
    let mut out := out
    for v in ctx.heads do
      let some left := take v.grade v.id stock | continue
      -- Erased arguments have no live stock and preserve every
      -- possible address. They are fixed syntax in a template.
      if v.earlier != 0 && (v.earlier &&& stock.getD 0) != 0 then continue
      let t := Term.mk (.var v.id) v.ty left 1 1 v.nodes (1+ctx.heads.size+v.nodes)
      out ← collect ctx d g stock (some t) out
    return out
  | d+1,g,stock,some t,out => do
    spend (1+t.typeSize+g.size)
    if t.height > ctx.depth then return out
    if g.target = t.ty then return out.push t
    if t.height = ctx.depth || t.size ≥ 32768 then return out
    match t.ty with
    | .both a b =>
      spend (2*(t.size+1))
      let left ← collect ctx d g stock (some (project t true a)) out
      collect ctx d g stock (some (project t false b)) left
    | .pi q a b =>
      if !g.applications || !possible g.key b then return out
      let available := operand q t.left
      let sub ← request a (dimensions a).1 available g.history (g.later + (pending b).toNat)
      let args ← collect ctx d sub available none #[]
      let mut out := out
      for x in args do
        spend 1
        if x.height ≥ ctx.depth then continue
        let some next ← apply q b t x | continue
        out ← collect ctx d g stock (some next) out
      return out
    | _ => return out

variable {q : Request}

-- Hashing is used only to check distinctness after validation. Branch
-- ordinals follow source and projection order, never hash iteration.
private def checked (grouped : Bool) (s : Service q) (a : Raw) : Work (List {t : Raw // s.Branch a t}) := do
  let some left := visit a 32768 | failure
  let ctx ← context s.binders grouped
  let active := some ctx.live
  let root ← request a (32768-left) active [] 0
  let terms ← collect ctx (2*ctx.depth) root active none #[]
  let mut checked := []
  for t in terms do
    if t.left != some 0 then continue
    spend (1+ctx.heads.size+root.size+t.size+t.replay)
    guard (visit t.raw 32768).isSome
    let some ⟨proof⟩ := s.branch a t.raw | continue
    checked := (⟨t.raw,proof⟩ : {x : Raw // s.Branch a x}) :: checked
  return checked.reverse

def verified (s : Service q) (a : Raw) : Work (List {t : Raw // s.Branch a t}) :=
  checked false s a

-- A second checked skeleton makes this leaf ineligible. In particular,
-- never discard distinct projections from one reusable or linear head.
def representative (s : Service q) (a : Raw) (fuel : Nat) :
    Option ({t : Raw // s.Branch a t} × Nat) := do
  let ([x],used) ← ((checked true s a).run fuel).run 0 | failure
  return (x,fuel-used)

theorem representative_left {s : Service q} {a fuel left} {x : {t : Raw // s.Branch a t}}
    (ok : representative s a fuel = some (x,left)) : left ≤ fuel := by
  obtain ⟨⟨_ | ⟨_,_ | _⟩,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp ok <;> cases hit
  exact Nat.sub_le ..

-- Retained terms are paid for by the existing replay charge.
-- Use the loop invariant directly without another pass at runtime.
private theorem accumulated {α : Type} (fuel : Nat) {used spent : Nat}
    {f : Term → List α → Work (ForInStep (List α))} {ts : Array Term} {ys : List α}
    (ok : ((forIn ts [] f).run fuel).run used = some (ys,spent))
    (step : ∀ t xs n out m, ((f t xs).run fuel).run n = some (out,m) →
      xs.length ≤ n → xs.length ≤ fuel →
        ∃ zs, out = .yield zs ∧ zs.length ≤ m ∧ zs.length ≤ fuel) :
    ys.length ≤ fuel := by
  rw [← Array.forIn_toList] at ok
  suffices applyAll : ∀ (items : List Term) (xs : List α) (n : Nat),
      ((forIn items xs f).run fuel).run n = some (ys,spent) →
      xs.length ≤ n → xs.length ≤ fuel → ys.length ≤ fuel from
    applyAll ts.toList [] used ok (Nat.zero_le _) (Nat.zero_le _)
  intro items
  induction items with
  | nil => intro xs n hit _ le; cases hit; exact le
  | cons t ts ih =>
    intro xs n hit count le
    rw [List.forIn_cons,ReaderT.run_bind,StateT.run_bind] at hit
    obtain ⟨⟨out,m⟩,pass,tail⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨zs,rfl,bound,small⟩ := step t xs n out m pass count le
    exact ih zs m tail bound small

private theorem verified_bound {s : Service q} {a fuel terms used}
    (hit : ((verified s a).run fuel).run 0 = some (terms,used)) :
    terms.length ≤ fuel := by
  unfold verified checked at hit
  split at hit <;> try contradiction
  simp only [ReaderT.run_bind,StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨ctx,_⟩,_,⟨root,_⟩,_,⟨ts,n⟩,_,⟨ys,spent⟩,ok,eq⟩ := hit
  cases eq
  rw [List.length_reverse]
  apply accumulated fuel ok
  intro t xs n out m pass count le
  dsimp only at pass
  split at pass
  · cases pass; exact ⟨_,rfl,count,le⟩
  simp [spend,guard,ReaderT.run_bind,StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at pass
  obtain ⟨_,_,current,_,_,limit,_,_,budget,_,_,update,_,_,valid,done⟩ := pass
  cases current
  cases limit
  split at budget <;> try contradiction
  cases budget
  cases update
  split at valid <;> try contradiction
  cases valid
  split at done <;> cases done
  · exact ⟨_,rfl,by simp; omega,by simp; omega⟩
  · exact ⟨_,rfl,by omega,le⟩

end Branches

variable {q : Request}

def catalog (s : Service q) (a : Raw) (fuel : Nat) : Option (Catalog s a × Nat) := do
  let (xs,used) ← ((Branches.verified s a).run fuel).run 0
  let terms := xs.map Subtype.val
  if ok : terms ≠ [] ∧ RawDistinct.fresh terms ∅ then
    return (⟨terms,ok.1,(RawDistinct.nodup ok.2).1,by
      intro t hit
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hit
      exact x.property⟩,fuel-used)
  failure

theorem catalog_left {s : Service q} {a : Raw} {fuel left : Nat} {c : Catalog s a}
    (ok : catalog s a fuel = some (c,left)) : left ≤ fuel := by
  unfold catalog at ok
  obtain ⟨⟨_,_⟩,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at hit
  split at hit <;> cases hit
  exact Nat.sub_le ..

theorem catalog_bounded {s : Service q} {a : Raw} {fuel left : Nat} {c : Catalog s a}
    (ok : catalog s a fuel = some (c,left)) : c.terms.length ≤ fuel := by
  unfold catalog at ok
  obtain ⟨⟨_,_⟩,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> cases ok
  simpa using Branches.verified_bound hit

#print axioms catalog_bounded
#print axioms catalog
#print axioms catalog_left
#print axioms Branches.representative
end No.OpenLaw
