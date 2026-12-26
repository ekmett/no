import LFGroundOpen
import LFRelative

/- Size the public forest up to its first structural cutoff.
   Sizes describe the table of alternatives, before any proof is chosen.
   The forest and plan are still built and checked at the selected height. -/
namespace No.LFRelative.Ground.Open
set_option autoImplicit false
open Std (HashMap)

namespace Sizing

-- A single allowance covers indexing and all successive layers. Outer
-- failure is exhaustion. An unavailable or oversized subtree only marks
-- its own key, so an unrelated rule cannot shorten the selected horizon.
private abbrev Work := StateT Nat Option

private def spend (cost : Nat) : Work Unit := do
  let left ← get
  guard (cost ≤ left)
  set (left - cost)

private structure Row where
  first : Nat
  localIndex : Option Nat
  children : List Nat
  arity : Nat

private abbrev Index := HashMap Nat (List Row)

private def index (rs : List Rule) (level : Heights) (cut limit : Nat) : Work Index := do
  let mut idx := (∅ : Index)
  for r in rs do
    spend 1
    let mut first := 1
    let mut size := 0
    for (_,k) in r.args do
      spend 1
      let h := level k
      if h == 0 || h ≥ limit then
        first := limit + 1
        break
      first := max first (h + 1)
      size := size + 1
    if first ≤ limit then
      let row : Row := ⟨first,(charge cut r.out r.head).head?,r.needs,size⟩
      idx := idx.insert r.out (row :: idx.getD r.out [])
  return idx

-- Only keys reachable within the maximum horizon matter. The first
-- visit in breadth-first order gives the greatest possible remaining
-- height. Even cyclic families enter this queue at most once.
private structure Group where
  goal : Nat
  first : Nat
  last : Nat
  rows : List Row

private def reachable (idx : Index) (level : Heights) (root limit : Nat) :
    Work (Array Group) := do
  let mut todo := #[(root,limit)]
  let mut seen : Std.HashSet Nat := {root}
  let mut groups := #[]
  for i in [:idx.size] do
    let some (k,h) := todo[i]? | break
    let rows := idx.getD k []
    spend 1
    for row in rows do
      spend 1
      if row.first > h then continue
      spend row.arity
      for child in row.children do
        unless seen.contains child do
          seen := seen.insert child
          todo := todo.push (child,h-1)
    groups := groups.push (Group.mk k (level k) h rows)
  return groups

-- The largest multiplicity of one key in any eligible arm counts its
-- distinct children. The largest offset gives the deepest occurrence
-- of that child's subtree in a left-associated LF application.
private structure Demand where
  count : Nat := 0
  offset : Nat := 0

private structure Size where
  sites : Nat := 1
  arms : Nat := 0
  edges : Nat := 0
  depth : Nat := 1
  uses : HashMap Nat Nat := ∅
  reads : Nat := 0
  extra : Nat := 0

private def Size.addReads (x : Size) (j n : Nat) : Size :=
  let prior := x.uses.getD j 0
  {x with uses := x.uses.insert j (prior+n), reads := x.reads+n,
          extra := x.extra + (prior+n-2) - (prior-2)}

-- Two initial reads of a linear token need no intermediate sum.
-- Every further read contributes a slot and a gate.
private def Size.fits (x : Size) (locals frame : Nat) : Bool :=
  x.depth + locals ≤ 256 &&
  3 + x.sites + x.arms ≤ 4096 &&
  1 + x.sites + x.edges + x.reads ≤ 16384 &&
  6 + x.sites + 2*x.arms + x.edges + locals + x.extra + frame ≤ 4096 &&
  5 + 2*x.sites + x.arms + x.edges + 2*locals + x.extra ≤ 16384

private abbrev Layer := HashMap Nat Size

private def measure (rows : List Row) (h locals frame : Nat) (prev : Layer) :
    Work (Option Size) := do
  let mut shared : HashMap Nat Demand := ∅
  let mut x : Size := {}
  for row in rows do
    spend 1
    if h < row.first then continue
    x := {x with arms := x.arms+1, edges := x.edges+row.arity,
                 depth := max x.depth (row.arity+1)}
    if let some j := row.localIndex then x := x.addReads j 1
    unless x.fits locals frame do return none
    spend row.arity
    let mut used : HashMap Nat Nat := ∅
    let mut offset := row.arity
    for k in row.children do
      let n := used.getD k 0 + 1
      used := used.insert k n
      let old := shared.getD k {}
      shared := shared.insert k ⟨max old.count n,max old.offset offset⟩
      offset := offset - 1
  if x.arms == 0 then return none
  for (k,need) in shared do
    spend 1
    let some child := prev[k]? | return none
    x := {x with sites := x.sites + need.count * child.sites,
                 arms := x.arms + need.count * child.arms,
                 edges := x.edges + need.count * child.edges,
                 depth := max x.depth (need.offset + child.depth)}
    unless x.fits locals frame do return none
    spend child.uses.size
    for (j,n) in child.uses do
      x := x.addReads j (need.count * n)
    unless x.fits locals frame do return none
  return some x

def choose (p : Spec) (rs : List Rule) (level : Heights) (frame : Nat) : Work Nat := do
  let locals := p.locals.length
  let root := key .one p.goal
  let first := level root
  spend (1 + locals + rs.length)
  let limit := min (bound rs locals) (256-locals)
  guard (0 < first ∧ first ≤ limit ∧ frame ≤ 4096)
  let idx ← index rs level p.cut limit
  let groups ← reachable idx level root limit
  let mut prev : Layer := ∅
  for h in [1:limit+1] do
    let mut curr : Layer := ∅
    spend (1 + groups.size)
    for group in groups do
      if group.first ≤ h && h ≤ group.last then
        if let some x ← measure group.rows h locals frame prev then
          curr := curr.insert group.goal x
    -- After the least productive height, increasing the horizon can
    -- only add arms, child sites, reads and application depth.
    if first ≤ h && !curr.contains root then
      guard (first < h)
      return h-1
    prev := curr
  return limit

end Sizing

def horizon (p : Spec) (rs : List Rule) (level : Heights) (frameSize : Nat) : Option Nat :=
  (Sizing.choose p rs level frameSize).run' allowance

-- Two alternatives share both child sites. At height two the linear
-- leaf occurs at three sites, so the last read needs a scratch slot.
#guard Id.run do
  let p : Spec := ⟨[],[⟨[],0⟩],0,20⟩
  let args : List (Kernel.Grade × Nat) := [(.one,0),(.one,0)]
  let rs : List Rule := [⟨20,[],0⟩,⟨3,args,0⟩,⟨4,args,0⟩]
  let level := fun _ => 1
  return horizon p rs level (4096-25) == some 2 &&
    horizon p rs level (4096-24) == some 1 &&
    horizon p rs level (4096-9) == none &&
    horizon {p with locals := List.replicate 254 ⟨[],0⟩} rs level 0 == some 1

#print axioms horizon
end No.LFRelative.Ground.Open
