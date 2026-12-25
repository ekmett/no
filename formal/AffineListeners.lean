import AffineProjection

/- A listener is registered in the coordinate of its current root.
   The Rust edge sends a new root value to the old one. On a link we
   compose this edge on the right of the tag for a whole queue. -/
namespace No.AffineView

private theorem comp_assoc (a b c : View) : (a.comp b).comp c = a.comp (b.comp c) := by
  have eq : ((a.comp b).comp c).reflected = (a.comp (b.comp c)).reflected := by
    cases ha : a.reflected <;> cases hb : b.reflected <;> cases hc : c.reflected <;>
      simp [View.comp,ha,hb,hc]
  have law := congr (congrArg View.mk eq) (View.comp_eval a b c.offset)
  exact law

private def identity : View := ⟨false,0⟩

private theorem comp_left (v : View) : identity.comp v = v := by
  cases v with
  | mk b n => cases b <;> simp [identity,View.comp,View.eval]

private theorem comp_right (v : View) : v.comp identity = v := by
  cases v with
  | mk b n => cases b <;> simp [identity,View.comp,View.eval]

def Domain.image (d : Domain) (v : View) := d.pull v.inverse

theorem Domain.image_iff (d : Domain) (v : View) (x : Int) :
    (d.image v).allows x ↔ d.allows (v.inverse.eval x) := Domain.transport ..

namespace Projection

structure Watch where
  slot : Nat
  wire : Nat
  read : View

-- The pending visit stack takes the second child first. Results are
-- indexed by registration slot, including repeated watches on a wire.
inductive Readers where
  | leaf (slot : Nat)
  | pair (l : Readers) (left : View) (r : Readers) (right : View)

def Readers.visit : Readers → View → List (Nat × View)
  | .leaf slot, tag => [(slot,tag)]
  | .pair l a r b, tag => r.visit (b.comp tag) ++ l.visit (a.comp tag)

structure Queue where
  root : Nat
  tree : Readers
  tag : View

def register (f : Forest) (w : Watch) : Queue :=
  ⟨f.root w.wire,.leaf w.slot,w.read.comp (f.view w.wire)⟩

def append (old fresh : Queue) : Queue :=
  ⟨old.root,.pair old.tree old.tag fresh.tree fresh.tag,identity⟩

def Queue.link (q : Queue) (e : Equation) : Queue :=
  if e.x = e.y then q
  else if q.root = e.x then {q with root := e.y, tag := q.tag.comp e.view}
  else q

def Queue.follow (q : Queue) (f : Forest) : List Step → Queue
  | [] => q
  | p::ps => (q.link ((f.edgeAt p.1).orient p.2)).follow (insert f p) ps

structure Installed (f : Forest) (q : Queue) (ws : List Watch) : Prop where
  shared : ∀ w ∈ ws, f.root w.wire = q.root
  tags : ∀ suffix, q.tree.visit (q.tag.comp suffix) =
    ws.map fun w => (w.slot,(w.read.comp (f.view w.wire)).comp suffix)

theorem registered (f : Forest) (w : Watch) : Installed f (register f w) [w] :=
  ⟨by simp [register],fun _ => rfl⟩

variable {f : Forest} {q : Queue} {ws : List Watch}

theorem Installed.append {r more} (old : Installed f q ws) (fresh : Installed f r more)
    (same : r.root = q.root) : Installed f (Projection.append q r) (more ++ ws) := by
  constructor
  · intro w hit
    rcases List.mem_append.mp hit with h|h
    · exact (fresh.shared w h).trans same
    · exact old.shared w h
  · intro extra
    simp only [Projection.append,comp_left,Readers.visit,fresh.tags,old.tags,List.map_append]

theorem Installed.link (ok : Installed f q ws) (e : Equation) :
    Installed (f.join e) (q.link e) ws := by
  unfold Forest.join Queue.link
  by_cases cycle : e.x = e.y
  · simp only [cycle,if_true]
    exact ⟨ok.shared,ok.tags⟩
  simp only [if_neg cycle]
  constructor
  · intro w hit
    rw [Forest.attach]
    simp only [ok.shared w hit]
    split <;> rfl
  · intro extra
    split
    next moved =>
      rw [comp_assoc,ok.tags]
      exact List.map_congr_left fun w hit => by
        simp [Forest.attach,ok.shared w hit,moved,comp_assoc]
    next stayed =>
      rw [ok.tags]
      exact List.map_congr_left fun w hit => by simp [Forest.attach,ok.shared w hit,stayed]

theorem Installed.follow (ok : Installed f q ws) (steps : List Step) :
    Installed (steps.foldl insert f) (q.follow f steps) ws := by
  induction steps generalizing f q with
  | nil => exact ok
  | cons p _ ih => exact ih (ok.link ((f.edgeAt p.1).orient p.2))

def Queue.force (q : Queue) (d : Nat → Domain) (t : Table) :=
  (q.tree.visit q.tag).map fun (slot,v) => (slot, ((t q.root).getD (d q.root)).image v)

def eager (f : Forest) (ws : List Watch) (d : Nat → Domain) (t : Table) :=
  ws.map fun w =>
    let k := f.root w.wire
    (w.slot,((t k).getD (d k)).image (w.read.comp (f.view w.wire)))

theorem Installed.force (ok : Installed f q ws) (d t) :
    q.force d t = eager f ws d t := by
  have reads := ok.tags identity
  simp only [comp_right] at reads
  rw [Queue.force,reads,List.map_map,eager]
  exact List.map_congr_left fun w hit => by simp [ok.shared w hit]

-- Compare late eager reads on the dense projection with a queue
-- already installed before the entire suffix. The result includes
-- rejection, endpoint orientation and the exact list of exclusions.
theorem correspondence {before after ids d} (cover : Covers ids (before ++ after))
    (ok : Installed (build before).forest q ws) :
    let s := build (before ++ after)
    (project false s ids d).map ((q.follow (build before).forest after).force d) =
      (project true s ids d).map (eager s.forest ws d) := by
  have later := ok.follow after
  rw [built,← List.foldl_append,← built,← built before] at later
  dsimp only
  rw [(ready cover).equal]
  exact congrArg (fun read => Option.map read _) (funext (later.force d))

-- The same two queue shapes as observers_follow_both_inverse_links_and_rollback.
-- Compute the expected values in the original x and y coordinates, without
-- consulting the forest. The missing x = 11 is a hole supplied by y alone.
private def checkListeners (largerLeft reflected : Bool) : Bool := Id.run do
  let ids := [0,1,2,3,4]
  let first : List Step := [(⟨0,2,⟨false,2⟩⟩,false), (⟨3,1,⟨true,5⟩⟩,false),
    (⟨4,if largerLeft then 2 else 1,identity⟩,false)]
  let last : List Step := [(⟨0,1,⟨reflected,3⟩⟩,largerLeft)]
  let f := (build first).forest
  let s := build (first ++ last)
  let early := fun slot wire h => (register start ⟨slot,wire,h⟩).follow start first
  let left := (append (early 2 2 ⟨true,2⟩) (early 0 0 identity)).follow f last
  let right := (append (append (early 1 1 ⟨false,4⟩) (early 4 1 identity))
    (early 3 3 identity)).follow f last
  let joined := if largerLeft then append left right else append right left
  let q := append joined (register s.forest ⟨5,1,identity⟩)
  let sign : Int := if reflected then -1 else 1
  let observe := fun (x : Int) =>
    let y := sign * (x-3)
    [x,y+4,4-x,5-y,y,y]
  let bounds : Nat → Domain
    | 0 => ⟨some 10,some 13,[]⟩
    | 1 => ⟨none,none,[sign * 8]⟩
    | _ => .unrestricted
  let some t := project false s ids bounds | return false
  let observed := q.force bounds t
  unless (observed.map Prod.fst).mergeSort == [0,1,2,3,4,5] do return false
  for (slot,d) in observed do
    let a := (observe 10)[slot]!
    let b := (observe 13)[slot]!
    unless d.low == some (min a b) && d.high == some (max a b) &&
        d.excluded == [(observe 11)[slot]!] do return false
  let lower : Nat → Domain
    | 0 => ⟨some 10,none,[]⟩
    | _ => .unrestricted
  let some t := project false s ids lower | return false
  let some (_,d) := (q.force lower t).find? (fun r => r.1 == 1) | return false
  return (d.low,d.high) == if reflected then (none,some (-3)) else (some 11,none)

#guard [true,false].all fun big => [true,false].all (checkListeners big)

-- No source bounds. A fixed point is saved on wire 0 before wire 0
-- is reparented. An odd reflection already fails at link time.
private def cycle (offset : Int) : Option Domain := do
  let steps : List Step := [(⟨0,0,⟨true,offset⟩⟩,false), (⟨2,1,identity⟩,false),
    (⟨0,1,⟨false,7⟩⟩,false)]
  let t ← project false (build steps) [0,1,2] fun _ => .unrestricted
  t 1

#guard (cycle (-2)).map (fun d => (d.low,d.high)) == some (some (-8),some (-8))
#guard (cycle (-3)).isNone

#print axioms Domain.image_iff
#print axioms registered
#print axioms Installed.append
#print axioms Installed.follow
#print axioms correspondence

end Projection
end No.AffineView
