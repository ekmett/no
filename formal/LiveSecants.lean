import AnswerSupport
import AffineProjection
import SourceComponents

/- The live arithmetic queue stores rule indices, not producer identities.
   Several ports can name the same root, and several roots can request
   the same visit. Read domains at dispatch, never at registration. -/
namespace No.AnswerSupport.Live
open AffineView SignedText
open Separator.Incidence (subscribers mem_subscribers distinct mem_distinct)
open QuadraticBounds (assignment)

-- Rust's five irreversible facts are independent of numerical credit.
-- A late singleton inside a finite interval can instead spend credit.
private def facts (d : Domain) :=
  (d.low.isSome,d.high.isSome,d.low.any (0 ≤ ·),d.high.any (· ≤ 0),
   decide (0 < d.low.getD 0 ∨ d.high.getD 0 < 0 ∨ 0 ∈ d.excluded))

private def extent (d : Domain) := (d.low,d.high,d.excluded.length)

def notify (root : Nat) (old fresh : Domain) (credit : Nat) :=
  if facts old ≠ facts fresh then (credit,[root])
  else if extent old ≠ extent fresh ∧ 0 < credit then (credit-1,[root])
  else (credit,[])

theorem endpoint {old fresh : Domain} (root credit : Nat)
    (new : old.low.isSome ≠ fresh.low.isSome ∨ old.high.isSome ≠ fresh.high.isSome) :
    notify root old fresh credit = (credit,[root]) := by
  unfold notify
  rw [if_pos]
  simp only [facts]
  grind

theorem singleton {old fresh : Domain} (root : Nat) {credit : Nat} (budget : 0 < credit)
    (changed : ScalarBounds.singleton old ≠ ScalarBounds.singleton fresh) :
    (notify root old fresh credit).2 = [root] := by
  have diff : extent old ≠ extent fresh := by
    intro eq
    simp only [extent,Prod.mk.injEq] at eq
    obtain ⟨lo,hi,_⟩ := eq
    simp [ScalarBounds.singleton,lo,hi] at changed
  simp [notify,diff,budget]
  split <;> rfl

-- The head is the top of the LIFO stack. Membership models the pending
-- bit. A rule cleared by pop can be posted again by its own writes.
private def post (todo : List Nat) (k : Nat) := if k ∈ todo then todo else k::todo

private def push (todo readers : List Nat) := readers.foldl post todo

private theorem pushed {todo : List Nat} (nd : todo.Nodup) (readers : List Nat) :
    (push todo readers).Nodup ∧ ∀ k, k ∈ push todo readers ↔ k ∈ todo ∨ k ∈ readers := by
  induction readers generalizing todo with
  | nil => simp [push,nd]
  | cons i is ih =>
    have next : (post todo i).Nodup := by
      unfold post
      split
      · exact nd
      · exact List.nodup_cons.mpr ⟨by assumption,nd⟩
    obtain ⟨unique,visit⟩ := ih next
    refine ⟨unique,fun k => ?_⟩
    change k ∈ push (post todo i) is ↔ _
    rw [visit]
    simp only [post,List.mem_cons]
    split <;> grind

def wake (readers : Nat → List Nat) (todo roots : List Nat) :=
  roots.foldl (fun stack i => push stack (readers i)) todo

theorem scheduled {todo : List Nat} (nd : todo.Nodup) (readers : Nat → List Nat) (roots) :
    (wake readers todo roots).Nodup ∧
      ∀ k, k ∈ wake readers todo roots ↔ k ∈ todo ∨ ∃ i ∈ roots, k ∈ readers i := by
  induction roots generalizing todo with
  | nil => simp [wake,nd]
  | cons i is ih =>
    obtain ⟨next,mem⟩ := pushed nd (readers i)
    obtain ⟨unique,visit⟩ := ih next
    refine ⟨unique,fun k => ?_⟩
    change k ∈ wake readers (push todo (readers i)) is ↔ _
    rw [visit,mem]
    simp only [List.mem_cons]
    grind

-- Each batch records all wakes in order after one pop. Finishing with
-- a pending visit or reading a batch from an empty stack is an error.
def drain (readers : Nat → List Nat) : List Nat → List (List Nat) → Option (List Nat)
  | [],[] => some []
  | k::todo,roots::rest => (drain readers (wake readers todo roots) rest).map (k::·)
  | _,_ => none

theorem dispatched {readers todo events seen} (nd : todo.Nodup)
    (done : drain readers todo events = some seen) (k : Nat) :
    k ∈ seen ↔ k ∈ todo ∨ ∃ roots ∈ events, ∃ i ∈ roots, k ∈ readers i := by
  induction events generalizing todo seen with
  | nil =>
    cases todo <;> simp [drain] at done
    simp [← done]
  | cons roots rest ih =>
    cases todo with
    | nil => contradiction
    | cons j todo =>
      obtain ⟨tail,run,rfl⟩ := Option.map_eq_some_iff.mp done
      obtain ⟨unique,posted⟩ := scheduled (List.nodup_cons.mp nd).2 readers roots
      rw [List.mem_cons,ih unique run,posted]
      simp only [List.mem_cons]
      grind

-- A suffix beginning immediately after the last intersection may have
-- no queued rules at all. Posting a changed root suffices to force the
-- next visit of every subscriber, even if the prior scan saw that rule.
theorem revisited {ports : α → List Nat} {fs : List α} {todo roots rest seen k i t}
    (nd : todo.Nodup) (done : drain (subscribers ports fs)
      (wake (subscribers ports fs) todo roots) rest = some seen)
    (hit : fs[k]? = some t) (read : i ∈ ports t) (changed : i ∈ roots) : k ∈ seen := by
  obtain ⟨unique,posted⟩ := scheduled nd (subscribers ports fs) roots
  exact (dispatched unique done k).mpr (.inl ((posted k).mpr
    (.inr ⟨i,changed,mem_subscribers.mpr ⟨t,hit,read⟩⟩)))

-- Register typed free occurrences before projecting to the representative.
-- Read the final table once per dispatched source occurrence. Keeping
-- earlier valid observations is sound even across a change to singleton.
private def projected (q : Query) (f : Forest) (t : Atom) :=
  (Components.ports q t).map f.root

def rescan (q : Query) (f : Forest) (s : ScalarBounds.Table)
    (todo roots : List Nat) (events : List (List Nat)) : Option (List ProductBounds.Reading) := do
  let fs := q.atoms.toList
  let readers := subscribers (projected q f) fs
  let seen ← drain readers (wake readers todo roots) events
  return (distinct seen).flatMap fun k => (fs[k]?).toList.flatMap (readings q f s)

theorem rescan_ok {q f s todo roots events fresh a}
    (stmt : Statement q a) (lift : f.lift (assignment a) = assignment a)
    (good : ScalarBounds.Good s a) (nd : todo.Nodup)
    (done : rescan q f s todo roots events = some fresh) :
    (∀ t ∈ q.atoms, ∀ i ∈ Components.ports q t, f.root i ∈ roots →
      ∀ p ∈ readings q f s t, p ∈ fresh) ∧
    ∀ p ∈ fresh, ProductBounds.Reading.valid (assignment a) p := by
  simp only [rescan,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
  obtain ⟨seen,ran,rfl⟩ := done
  constructor
  · intro t member i port changed p hit
    obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp (Array.mem_toList_iff.mpr member)
    have saw := revisited nd ran atK (List.mem_map_of_mem (f:=f.root) port) changed
    exact List.mem_flatMap.mpr ⟨k,mem_distinct.mpr saw,
      List.mem_flatMap.mpr ⟨t,Option.mem_toList.mpr atK,hit⟩⟩
  · intro p hit
    obtain ⟨k,_,row⟩ := List.mem_flatMap.mp hit
    obtain ⟨t,found,used⟩ := List.mem_flatMap.mp row
    have member := Array.mem_toList_iff.mp (List.mem_of_getElem? (Option.mem_toList.mp found))
    exact readings_ok stmt lift good member p used

-- One late sweep collects before publishing. Drop oversized endpoints
-- separately, after combining proposals. No hole in the live root moves.
private def proposal (i : Nat) : List (Nat × Domain) → Domain
  | [] => .unrestricted
  | (k,d)::rest => if k = i then d.intersect (proposal i rest) else proposal i rest

def tighten (s : ScalarBounds.Table) (ps : List (Nat × Domain)) (keep : Int → Bool) (i : Nat) :=
  let bound := proposal i ps
  (ScalarBounds.atSlot s i).intersect ⟨bound.low.filter keep,bound.high.filter keep,[]⟩

private theorem proposal_ok (i : Nat) {ps : List (Nat × Domain)} {a : Assignment}
    (h : ∀ p ∈ ps, p.2.allows (a p.1)) : (proposal i ps).allows (a i) := by
  induction ps with
  | nil => exact Domain.full _
  | cons row rest ih =>
    obtain ⟨k,d⟩ := row
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    rw [proposal]
    split
    · subst k
      exact (Domain.intersect_iff ..).mpr ⟨head,ih tail⟩
    · exact ih tail

private theorem tighten_ok {s a ps} (good : ScalarBounds.Good s a)
    (valid : ∀ p ∈ ps, Domain.allows p.2 (assignment a p.1)) (keep i) :
    (tighten s ps keep i).allows (assignment a i) := by
  obtain ⟨lo,hi,_⟩ := proposal_ok i valid
  rw [tighten,Domain.intersect_iff]
  exact ⟨good i,fun j hit => lo j (Option.filter_eq_some_iff.mp hit).1,
    fun j hit => hi j (Option.filter_eq_some_iff.mp hit).1,by simp⟩

theorem narrowed {q f s todo roots events fresh a old}
    (stmt : Statement q a) (lift : f.lift (assignment a) = assignment a)
    (good : ScalarBounds.Good s a) (nd : todo.Nodup)
    (done : rescan q f s todo roots events = some fresh)
    (saved : ∀ p ∈ old, ProductBounds.Reading.valid (assignment a) p)
    (keep : Int → Bool) (i : Nat) :
    (tighten s (ProductBounds.summarize (old ++ fresh)).2 keep i).allows (assignment a i) := by
  have live := (rescan_ok stmt lift good nd done).2
  have ok := ProductBounds.summarize_ok (List.forall_mem_append.mpr ⟨saved,live⟩)
  exact tighten_ok good ok.2 keep i

def limits (d : Domain) := (d.low,d.high)

def changed (s : ScalarBounds.Table) (ps : List (Nat × Domain)) (keep : Int → Bool) :=
  (distinct (ps.map Prod.fst)).mergeSort.filter fun i =>
    decide (limits (ScalarBounds.atSlot s i) ≠ limits (tighten s ps keep i))

theorem changed_iff {i s ps keep} : i ∈ changed s ps keep ↔
    limits (ScalarBounds.atSlot s i) ≠ limits (tighten s ps keep i) := by
  rw [changed,List.mem_filter,List.mem_mergeSort,mem_distinct,decide_eq_true_eq]
  refine ⟨And.right,fun diff => ⟨?_,diff⟩⟩
  have absent (rows : List (Nat × Domain)) (missing : i ∉ rows.map Prod.fst) :
      proposal i rows = .unrestricted := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨j,d⟩ := row
      simp only [List.map_cons,List.mem_cons,not_or] at missing
      rw [proposal,if_neg (Ne.symm missing.1),ih missing.2]
  by_cases miss : i ∈ ps.map Prod.fst
  · exact miss
  exfalso
  rw [tighten,absent ps miss] at diff
  exact diff (by change _ = limits ((ScalarBounds.atSlot s i).intersect .unrestricted); simp)

-- Late endpoint publication bypasses numerical credit once. It adds no
-- new rule or root. Ordinary notifications resume on the drained stack.
theorem reopened {ports : α → List Nat} {fs : List α} {rest seen k i t s ps keep}
    (done : drain (subscribers ports fs)
      (wake (subscribers ports fs) [] (changed s ps keep)) rest = some seen)
    (hit : fs[k]? = some t) (read : i ∈ ports t)
    (diff : limits (ScalarBounds.atSlot s i) ≠ limits (tighten s ps keep i)) : k ∈ seen := by
  exact revisited .nil done hit read (changed_iff.mpr diff)

-- Several rules with repeated ports. A simultaneous wake posts each
-- rule once. The first pop is eligible to post itself again.
#guard
  let listen := subscribers id [[2,2],[2,3],[3]]
  let initial := wake listen [] [2,3]
  drain listen initial [[3],[],[],[]] == some [2,2,1,0] &&
    (drain listen initial [[3],[],[]]).isNone

-- A late finite endpoint still posts after credit exhaustion, and a
-- clipped proposal cannot erase a hole or the other endpoint.
#guard
  let before : Domain := ⟨some 1,some 9,[4]⟩
  let table : ScalarBounds.Table := Std.HashMap.ofList [(0,before)]
  let ps : List (Nat × Domain) := [(0,⟨some 2,some 8,[]⟩),(0,⟨some 100,some 7,[]⟩)]
  let keep := fun n : Int => decide (n.natAbs < 10)
  let after := tighten table ps keep 0
  limits after == (some 1,some 7) && after.excluded == before.excluded &&
    (notify 0 before after 0).2.isEmpty && changed table ps keep == [0]

#print axioms endpoint
#print axioms singleton
#print axioms scheduled
#print axioms dispatched
#print axioms revisited
#print axioms rescan_ok
#print axioms narrowed
#print axioms changed_iff
#print axioms reopened
end No.AnswerSupport.Live
