import PermutationTuples
import PermutationCheck

/- Propose a caller from the source rows. Components are joined by
   reindexing the smaller side. A cycle compares two existing alignments
   and leaves both intact. Public plan construction never calls this. -/
namespace No.PermutationRelation
set_option autoImplicit false
open Pattern
open Std (TreeMap)

inductive Issue where
  | bookkeeping
  | replay
  deriving BEq

inductive Outcome {α : Type} (rs : List (Row α)) (ts : List Observation) where
  | found (js : List (List Nat)) (ok : Valid rs ts js)
  | impossible (proof : ∀ js, ¬ Valid rs ts js)
  | unsupported
  | exhausted
  | inconclusive (reason : Issue)

namespace Proposal

variable {α : Type} {rs : List (Row α)} {ts : List Observation}

private inductive Stop (rs : List (Row α)) (ts : List Observation) where
  | conflict (no : ∀ js, ¬ Valid rs ts js)
  | failed

private theorem allowed_at {js : List (List Nat)} {r : Row α} {i : Nat}
    (ok : Allowed rs js) (here : rs[i]? = some r) :
    ∃ xs, js[i]? = some xs ∧ r.Allows xs := by
  induction ok generalizing i with
  | nil => contradiction
  | cons first _ ih =>
    cases i
    · cases here; exact ⟨_,rfl,first⟩
    exact ih here

-- Erased proof coordinates. Under a hypothetical solution the root's
-- actual order induces one common move on every row in its component.
private def rootOrder (js : List (List Nat)) (root : Nat) := js[root]?.getD []

private def steps (js : List (List Nat)) (root : Nat) :=
  let xs := rootOrder js root
  (Exchange.align (List.range xs.length) xs).getD []

private structure Coherent (js : List (List Nat)) (root idx : Nat) (c : Aligned α) : Prop where
  perm : c.slots.Perm (List.range (rootOrder js root).length)
  order : js[idx]? = some (Exchange.move (steps js root) c.slots)
  allowed : c.row.Allows (Exchange.move (steps js root) c.slots)

private structure Member (rs : List (Row α)) (ts : List Observation) where
  root : Nat
  idx : Nat
  data : Aligned α
  ok : ∀ js, Valid rs ts js → Coherent js root idx data

private structure Component (rs : List (Row α)) (ts : List Observation) where
  root : Nat
  count : Nat
  rows : List (Member rs ts)
  common : ∀ m ∈ rows, m.root = root

private structure Groups (rs : List (Row α)) (ts : List Observation) where
  members : TreeMap Nat (Member rs ts) := ∅
  parts : TreeMap Nat (Component rs ts) := ∅

private def single (r : Row α) (i : Nat) (here : rs[i]? = some r) : Member rs ts :=
  ⟨i,i,⟨r,List.range r.supply.length⟩,by
    intro js ok
    obtain ⟨xs,hit,allowed⟩ := allowed_at ok.1 here
    have len : xs.length = r.supply.length := by simpa using allowed.1.2.length_eq
    obtain ⟨moves,found⟩ := Option.isSome_iff_exists.mp (Exchange.align_iff.mpr allowed.1.2.symm)
    have root : rootOrder js i = xs := by simp [rootOrder,hit]
    constructor
    · rw [root,len]
    · simp [steps,root,len,found,Exchange.aligned found,hit]
    · simpa [steps,root,len,found,Exchange.aligned found] using allowed⟩

private def start (rs : List (Row α)) (ts : List Observation) : Groups rs ts :=
  rs.zipIdx.attach.foldl (init := {}) fun g p =>
    let m : Member rs ts := single p.val.1 p.val.2 (List.mem_zipIdx_iff_getElem?.mp p.property)
    ⟨g.members.insert m.idx m,g.parts.insert m.root ⟨m.root,1,[m],by simp⟩⟩

private structure Side (rs : List (Row α)) (ts : List Observation) (e : Endpoint) where
  part : Component rs ts
  labels : List (Option Nat)
  width : ∀ js, Valid rs ts js → labels.length = (rootOrder js part.root).length
  read : ∀ js, Valid rs ts js → ∀ x, js[e.row]? = some x →
    Permutation.addresses e.labels x = Exchange.move (steps js part.root) labels

private def side (g : Groups rs ts) (e : Endpoint) : Option (Side rs ts e) := do
  let m ← g.members[e.row]?
  let p ← g.parts[m.root]?
  if aligned : m.idx = e.row ∧ m.root = p.root then
    return ⟨p,Permutation.addresses e.labels m.data.slots,by
      intro js ok
      simpa [Permutation.addresses,aligned.2] using (m.ok js ok).perm.length_eq,by
      intro js ok x hit
      rw [← aligned.1,(m.ok js ok).order] at hit
      cases hit
      rw [Permutation.addresses,Permutation.addresses,← aligned.2,Exchange.move_map]⟩
  none

private theorem relabel {as : List (Option Nat)} (unique : as.Nodup) (ys : List Nat)
    (len : as.length = ys.length) : ∃ f : Option Nat → Nat, as.map f = ys := by
  induction as generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a as ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
      obtain ⟨f,rfl⟩ := ih rest ys (by simpa using len)
      refine ⟨fun k => if k = a then y else f k,?_⟩
      simp only [List.map_cons,if_true,List.cons.injEq,true_and]
      apply List.map_congr_left
      intro k h
      have ne : k ≠ a := fun eq => fresh (eq ▸ h)
      simp [ne]

private theorem input_move (c : Aligned α) (moves : List Nat) (n : Nat)
    (len : c.slots.length = n) :
    c.inputs (Exchange.move moves (List.range n)) = Exchange.move moves c.slots := by
  unfold Aligned.inputs
  rw [← Exchange.move_map]
  congr 1
  apply List.ext_getElem (by simp [len])
  intro i _ h
  simp [List.getElem?_eq_getElem h]

variable {a b : Endpoint}

-- Full support matters here. Agreement on a list of distinct addresses
-- determines the move on every vector of the same length.
private def transfer (l : Side rs ts a) (r : Side rs ts b)
    (same : ∀ js, Valid rs ts js → Exchange.move (steps js l.part.root) l.labels =
        Exchange.move (steps js r.part.root) r.labels)
    (unique : l.labels.Nodup) (ns : List Nat) (aligned : Exchange.move ns l.labels = r.labels)
    (m : Member rs ts) (mem : m ∈ l.part.rows) (positions : List Nat)
    (made : positions = Exchange.move ns (List.range l.labels.length)) : Member rs ts :=
  ⟨r.part.root,m.idx,{m.data with slots := m.data.inputs positions},by
    intro js ok
    have old := m.ok js ok
    rw [l.part.common m mem] at old
    have len : m.data.slots.length = l.labels.length := by
      simpa [l.width js ok] using old.perm.length_eq
    have widths := (Exchange.perm ns l.labels).length_eq
    rw [aligned,l.width js ok,r.width js ok] at widths
    obtain ⟨f,h⟩ := relabel unique m.data.slots len.symm
    have transport := congrArg (List.map f) (same js ok)
    rw [← aligned,← Exchange.move_map,← Exchange.move_map,← Exchange.move_map,h] at transport
    have changed := input_move m.data ns _ len
    simp only [made,changed]
    constructor
    · rw [← widths]
      exact (Exchange.perm ns _).symm.trans old.perm
    · rw [← transport]; exact old.order
    · rw [← transport]; exact old.allowed⟩

private def join (g : Groups rs ts) (small : Side rs ts a) (large : Side rs ts b)
    (same : ∀ js, Valid rs ts js → Exchange.move (steps js small.part.root) small.labels =
      Exchange.move (steps js large.part.root) large.labels) :
    Except (Stop rs ts) (Groups rs ts) := do
  if unique : small.labels.Nodup then
    match hit : Exchange.align small.labels large.labels with
    | none => throw (.conflict (by
        intro js ok
        have perm := Exchange.perm (steps js small.part.root) small.labels
        rw [same js ok] at perm
        have found := Exchange.align_iff.mpr
          (perm.trans (Exchange.perm (steps js large.part.root) _).symm)
        rw [hit] at found; contradiction))
    | some ns =>
      let positions := Exchange.move ns (List.range small.labels.length)
      let moved := small.part.rows.attach.map fun m =>
        transfer small large same unique ns (Exchange.aligned hit) m.val m.property positions rfl
      let members := moved.foldl (fun acc m => acc.insert m.idx m) g.members
      let merged : Component rs ts :=
        ⟨large.part.root,small.part.count+large.part.count,moved ++ large.part.rows,by
          intro m mem
          rcases List.mem_append.mp mem with movedHere|stayed
          · obtain ⟨_,_,rfl⟩ := List.mem_map.mp movedHere
            rfl
          exact large.part.common _ stayed⟩
      return ⟨members,(g.parts.erase small.part.root).insert large.part.root merged⟩
  throw .failed

private def connect (g : Groups rs ts) (t : { t // t ∈ ts }) :
    Except (Stop rs ts) (Groups rs ts) := do
  let some l := side g t.val.left | throw .failed
  let some r := side g t.val.right | throw .failed
  have same : ∀ js, Valid rs ts js → Exchange.move (steps js l.part.root) l.labels =
      Exchange.move (steps js r.part.root) r.labels := by
    intro js ok
    obtain ⟨x,y,left,right,eq⟩ := ok.2 t.val t.property
    rwa [← l.read js ok x left,← r.read js ok y right]
  if linked : l.part.root = r.part.root then
    if agree : l.labels = r.labels then return g
    else throw (.conflict (by
      intro js ok
      have eq := same js ok
      rw [linked] at eq
      apply agree
      simpa using congrArg (Exchange.undo (steps js r.part.root)) eq))
  if l.part.count ≤ r.part.count then join g l r same
  else join g r l (fun js ok => (same js ok).symm)

private theorem Coherent.fits {js root idx c} (ok : Coherent (α := α) js root idx c) :
    c.Fits (rootOrder js root).length := by
  have len : (Exchange.move (steps js root) c.slots).length = (rootOrder js root).length := by
    rw [← (Exchange.perm _ c.slots).length_eq,ok.perm.length_eq,List.length_range]
  obtain ⟨⟨typed,all⟩,pin⟩ := ok.allowed
  refine ⟨ok.perm,?_,typed.length_eq.symm.trans len,?_⟩
  · simpa [len] using all.length_eq.symm
  intro p h
  rwa [← pin p h]

private theorem aligned_solution (p : Component rs ts) {js : List (List Nat)} (ok : Valid rs ts js) :
    let n := (rootOrder js p.root).length
    let cs := p.rows.map Member.data
    (∀ c ∈ cs, c.Fits n) ∧ ∃ xs, Aligned.Solution n cs xs := by
  have coherent (m : Member rs ts) (mem : m ∈ p.rows) :
      Coherent js p.root m.idx m.data := p.common m mem ▸ m.ok js ok
  constructor
  · intro c mem
    obtain ⟨m,h,rfl⟩ := List.mem_map.mp mem
    exact (coherent m h).fits
  let n := (rootOrder js p.root).length
  let moves := steps js p.root
  refine ⟨_,(Exchange.perm moves (List.range n)).symm,?_⟩
  intro c mem
  obtain ⟨m,h,rfl⟩ := List.mem_map.mp mem
  have inv := coherent m h
  have len : m.data.slots.length = n := by simpa [n] using inv.perm.length_eq
  rw [input_move _ _ _ len]
  exact inv.allowed

private abbrev Orders := TreeMap Nat (List Nat)

private def fill [DecidableEq α] (done : Orders) (p : Component rs ts) :
    Except (Stop rs ts) Orders := do
  match cells : p.rows with
  | [] => throw .failed
  | first::_ =>
    match hit : Aligned.propose first.data.slots.length (p.rows.map Member.data) with
    | none => throw (.conflict (by
        intro js ok
        obtain ⟨fit,solution⟩ := aligned_solution p ok
        have all := (Aligned.propose_iff fit).mpr solution
        have h := fit first.data (by simp [cells])
        rw [h.1.length_eq,List.length_range] at hit
        rw [hit] at all; contradiction))
    | some order =>
      return p.rows.foldl (fun m row => m.insert row.idx (row.data.inputs order)) done

private def choose [DecidableEq α] (rs : List (Row α)) (ts : List Observation) :
    Except (Stop rs ts) (List (List Nat)) := do
  let groups ← ts.attach.foldlM connect (start rs ts)
  let chosen ← groups.parts.toList.foldlM (fun done p => fill done p.2) (∅ : Orders)
  let some orders := (List.range rs.length).mapM (fun i => chosen[i]?) | throw .failed
  return orders


-- The first pass checks lengths before any alignment or tuple
-- comparison. The quadratic terms pay for erase-and-match and the
-- repeated scans of the same endpoints. A width-n component of r
-- rows contributes r*n² label comparisons in the worst case.
private def square (n : Nat) := (n+1)*(n+1)

private def charge (rs : List (Row α)) (ts : List Observation) : Option Nat := do
  guard (rs.length ≤ 4096 ∧ ts.length ≤ 16384)
  let sizes := rs.map (fun r => r.supply.length)
  guard (sizes.sum ≤ 4096)
  let mut work := 0
  for r in rs do
    let n := r.supply.length
    guard (n ≤ 256 ∧ r.demand.length = n)
    if let some p := r.pin then guard (p.length = n)
    work := work + 8*square n + 12*(n+1)
  let widths := sizes.toArray
  let mut refs := 0
  for t in ts do
    for e in [t.left,t.right] do
      let n ← widths[e.row]?
      guard (e.labels.length = n)
      refs := refs + n
      guard (refs ≤ 32768)
      work := work + 4*square n
  return work

end Proposal
open Proposal

def solve {α : Type} [DecidableEq α] (rs : List (Row α)) (ts : List Observation)
    (fuel : Nat := 50000000) : Outcome rs ts :=
  match charge rs ts with
  | none => .unsupported
  | some work =>
    if work > fuel then .exhausted
    else if !ts.all (fun t => decide (t.left.labels.Nodup ∧ t.right.labels.Nodup)) then
      .unsupported
    else
      match choose rs ts with
      | .error (.conflict no) => .impossible no
      | .error .failed => .inconclusive .bookkeeping
      | .ok js =>
        if pass : check rs ts js then .found js (check_iff.mp pass)
        else .inconclusive .replay

namespace Controls

private def arc (i j : Nat) : Observation := ⟨⟨i,[9,3,7]⟩,⟨j,[7,9,3]⟩⟩
private def flat : Row Nat := ⟨[0,0,0],[0,0,0],none⟩
private def rows : List (Row Nat) :=
  [⟨[5,5,9],[5,9,5],some [1,2,0]⟩,⟨[9,5,5],[5,9,5],none⟩,flat,flat]

-- Merge two components using nonidentity address maps. The single
-- pin fixes all four original source orders.
#guard match solve rows [arc 0 1,arc 2 3,arc 1 2] with
  | .found js _ => js == [[1,2,0],[2,0,1],[0,1,2],[1,2,0]]
  | _ => false

#guard match solve (List.replicate 3 flat) [arc 0 1,arc 1 2,arc 2 0] with
  | .found _ _ => true
  | _ => false

#guard match solve [flat,flat] [arc 0 1,arc 1 0] with
  | .impossible _ => true
  | _ => false

#guard match solve [flat] [arc 0 0] with
  | .impossible _ => true
  | _ => false

#guard match solve [flat] [⟨⟨0,[3,3,9]⟩,⟨0,[3,3,9]⟩⟩] with
  | .unsupported => true
  | _ => false

#guard match solve [{flat with pin := some [0,0,2]}] [] with
  | .impossible _ => true
  | _ => false

#guard match solve (List.replicate 64 flat) [] with
  | .found _ _ => true
  | _ => false

#guard match solve [flat,flat] (List.replicate 100 (arc 0 1)) 1000 with
  | .exhausted => true
  | _ => false

-- Both rows fit separately. Mismatched supports, incompatible columns,
-- and conflicting full pins each refute the joint order.
#guard match solve [flat,flat] [⟨⟨0,[9,3,7]⟩,⟨1,[9,3,2^200]⟩⟩] with
  | .impossible _ => true
  | _ => false

#guard match solve [⟨[0,1],[0,1],none⟩,⟨[0,1],[1,0],none⟩]
    [⟨⟨0,[5,9]⟩,⟨1,[5,9]⟩⟩] with
  | .impossible _ => true
  | _ => false

#guard match solve (List.replicate 2 {flat with pin := some [1,2,0]}) [arc 0 1] with
  | .impossible _ => true
  | _ => false

end Controls

#print axioms solve
end No.PermutationRelation
