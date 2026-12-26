import LFGround
import LFRelative
import Std.Data.HashSet.Lemmas

/- Expand a site breadth first, in declaration and argument order.
   Alternatives of one site exclude each other, so they can request
   the same child. Repeated arguments within an arm must stay distinct. -/
namespace No.LFRelative.Ground
set_option autoImplicit false

namespace Forest

structure Bucket where
  rules : List Rule := []
  cost : Nat := 0

abbrev Index := Std.HashMap Nat Bucket

def index (rs : List Rule) : Index :=
  rs.foldr (fun r idx =>
    let b := idx.getD r.out {}
    idx.insert r.out ⟨r :: b.rules, b.cost + 1 + r.args.length⟩) ∅

-- The dummy request, pinned unit and branch take three wires.
-- Reserve an OFF wire and at least one arm for each queued site.
-- Depth counts applications in the original left-associated LF term.
def propose (idx : Index) (level : Heights) (g h binders : Nat) : Option Table := do
  guard (0 < level g ∧ level g ≤ h ∧ binders+h ≤ 256)
  let mut sites : Array Site := #[⟨g,h,0,[]⟩]
  let mut depth := #[binders+1]
  let mut wires := 5
  let mut reads := 2
  let mut fuel := allowance
  for i in [:4096] do
    let some s := sites[i]? | break
    let d ← depth[i]?
    let b := idx.getD s.goal {}
    guard (b.cost ≤ fuel)
    fuel := fuel - b.cost
    let mut shared : Std.HashMap (Nat × Nat) Nat := ∅
    let mut arms : List Arm := []
    for r in b.rules do
      unless viable level s.height r do continue
      let mut offset := r.args.length
      unless arms.isEmpty do wires := wires + 1
      reads := reads + offset
      guard (d + offset ≤ 256 ∧ wires ≤ 4096 ∧ reads ≤ 16384)
      let mut next : Std.HashMap Nat Nat := ∅
      let mut kids := []
      for (_,k) in r.args do
        let j := next.getD k 0
        next := next.insert k (j+1)
        if let some id := shared[(k,j)]? then
          depth := depth.modify id (max (d+offset))
          kids := id :: kids
        else
          wires := wires + 2
          reads := reads + 1
          guard (wires ≤ 4096 ∧ reads ≤ 16384)
          shared := shared.insert (k,j) sites.size
          kids := sites.size :: kids
          sites := sites.push ⟨k,s.height-1,i,[]⟩
          depth := depth.push (d+offset)
        offset := offset - 1
      arms := ⟨r.head,kids.reverse⟩ :: arms
    guard (!arms.isEmpty)
    sites := sites.setIfInBounds i {s with arms := arms.reverse}
  return sites.toList

def distinct (xs : List Nat) := (Std.HashSet.ofList xs).size == xs.length

def matchesRule (a : Array Site) (arm : Arm) (r : Rule) : Bool :=
  arm.head == r.head && arm.kids.mapM (fun j => a[j]?.map Site.goal) == some r.needs

def validSite (a : Array Site) (idx : Index) (level : Heights) (s : Site) (i : Nat) : Bool :=
  let rs := (idx.getD s.goal {}).rules.filter (viable level s.height)
  !s.arms.isEmpty && distinct (s.arms.map Arm.head) && s.arms.length == rs.length &&
    (s.arms.zip rs).all (fun x => matchesRule a x.1 x.2) &&
    s.arms.all fun arm => distinct arm.kids && arm.kids.all fun j =>
      a[j]?.any fun v => decide (i < j ∧ v.parent = i ∧ v.height+1 = s.height)

def validate (idx : Index) (level : Heights) (g h : Nat) (ss : Table) :=
  let a := ss.toArray
  0 < level g && ss.head?.any (fun s => s.goal == g && s.height == h) &&
    ss.zipIdx.all (fun x => validSite a idx level x.1 x.2)

end Forest

def forestAt (rs : List Rule) (level : Heights) (g h binders : Nat) : Option Table := do
  let idx := Forest.index rs
  let ss ← Forest.propose idx level g h binders
  guard (Forest.validate idx level g h ss)
  return ss

def forest (rs : List Rule) (level : Heights) (g : Nat) : Option Table :=
  forestAt rs level g (level g) 0

#print axioms forestAt
#print axioms forest
end No.LFRelative.Ground
