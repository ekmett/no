import WordSplit
import ProjectionUnion
import ProjectionMeet
import ProjectionReuse

/- A split is proposed in private coordinates. Replaying the root
   establishes the current range. No single branch, even a proven
   contradiction, supplies a reusable conclusion on the separator. -/
namespace No.Separator.Slice
open WordPool SharedCalc.Pooled Record Incidence

-- The callbacks observe the original replay inputs, available fuel
-- and the current word pool. Only completed calls return a value.
structure Root where
  hull : Split.Span
  state : Store
  left : Nat

structure Reply where
  image : Summary
  state : Store
  left : Nat

structure Driver where
  root : Store → Nat → Option Root
  branch : Store → Split.Span → Nat → Nat → Option Reply
  order : List Interval → Option (List Interval × Nat)

structure Answer where
  spans : List Interval
  state : Store
  left : Nat

-- The replay checker establishes these bounds on a freshly seeded
-- component. Sorting may choose any tie order for equal lower bounds.
structure Verified (h : Hash) (p : Plan) (gs : List Gate) (pins : Pins)
    (wire cut modulus : Nat) (driver : Driver) : Prop where
  root : ∀ s fuel r, History h s → driver.root s fuel = some r →
    History h r.state ∧ Preserves s.values r.state.values ∧ r.left ≤ fuel ∧
      ∃ hull, Split.Named r.state r.hull hull ∧ Conditional p gs pins wire hull.has
  branch : ∀ s span cell quota fuel r, History h s → Split.Named s span cell →
    driver.branch s span quota fuel = some r →
    History h r.state ∧ Preserves s.values r.state.values ∧ r.left ≤ fuel ∧
      ∀ z, cell.has z → Conditional p gs ((wire,z)::pins) cut (r.image.has modulus)
  ordered : ∀ xs ys cost, driver.order xs = some (ys,cost) →
    ys.Perm xs ∧ ys.Pairwise (fun a b => a.lo ≤ b.lo)

def charge (fuel cost : Nat) := if cost ≤ fuel then some (fuel-cost) else none

-- Accepting an enclosing hull is deliberately weaker than retaining
-- all the spans. This fallback still includes every feasible value.
def image (a : Summary) (quota : Nat) : List Interval × Nat :=
  if crossed a then ([],0)
  else if a.spans.length ≤ quota then (a.spans,a.spans.length)
  else ([a.hull],0)

theorem image_ok {a : Summary} {m x : Nat} (hit : a.has m x) (quota : Nat) :
    covered (image a quota).1 x := by
  have full : a.hull.lo ≤ a.hull.hi := Nat.le_trans hit.1.1 hit.1.2
  rw [image,if_neg (by simp [crossed,full])]
  split
  · exact hit.2.1
  · exact ⟨a.hull,List.mem_singleton_self _,hit.1⟩

def branches (driver : Driver) (setup quota : Nat) :
    Store → List Split.Span → Nat → Option Answer
  | s,[],fuel => some ⟨[],s,fuel⟩
  | s,w::ws,fuel => do
    let start ← charge fuel setup
    let answer ← driver.branch s w quota start
    let (spans,cost) := image answer.image quota
    let left ← charge answer.left cost
    let tail ← branches driver setup quota answer.state ws left
    return ⟨spans ++ tail.spans,tail.state,tail.left⟩

variable {h : Hash} {p : Plan} {gs : List Gate} {pins : Pins}
  {wire cut modulus setup quota fuel : Nat} {driver : Driver}
  {s : Store} {ws : List Split.Span} {cells : List Interval} {out : Answer}

private theorem charge_le {budget cost left} (call : charge budget cost = some left) :
    left ≤ budget := by
  rw [charge] at call
  split at call <;> first | contradiction | cases call;exact Nat.sub_le ..

theorem branches_ok (live : History h s) (verified : Verified h p gs pins wire cut modulus driver)
    (named : Split.Parts s ws cells) (call : branches driver setup quota s ws fuel = some out) :
    History h out.state ∧ Preserves s.values out.state.values ∧ out.left ≤ fuel ∧
      ∀ cell ∈ cells, ∀ z, cell.has z →
        Conditional p gs ((wire,z)::pins) cut (covered out.spans) := by
  induction cells generalizing ws s fuel out with
  | nil =>
    cases named
    cases call
    exact ⟨live,fun _ _ prev => prev,Nat.le_refl _,by simp⟩
  | cons cell cells ih =>
    cases named with
    | @more w _ rest _ head tail =>
      rw [branches] at call
      obtain ⟨start,prepared,call⟩ := Option.bind_eq_some_iff.mp call
      obtain ⟨answer,step,call⟩ := Option.bind_eq_some_iff.mp call
      obtain ⟨left,spent,call⟩ := Option.bind_eq_some_iff.mp call
      obtain ⟨later,next,done⟩ := Option.bind_eq_some_iff.mp call
      cases done
      obtain ⟨fresh,kept,balance,conclusion⟩ := verified.branch _ _ _ _ _ _ live head step
      obtain ⟨finished,saved,limit,others⟩ := ih fresh (tail.kept kept) next
      have pay := charge_le prepared
      have used := charge_le spent
      refine ⟨finished,fun i x old => saved i x (kept i x old),by dsimp only;omega,?_⟩
      intro c member z inside
      rcases List.mem_cons.mp member with same|remaining
      · subst c
        refine (conclusion z inside).weaken ?_
        intro x hit
        obtain ⟨span,contains,allowed⟩ := image_ok hit quota
        exact ⟨_,List.mem_append_left _ contains,allowed⟩
      · refine (others _ remaining z inside).weaken ?_
        rintro x ⟨span,contains,allowed⟩
        exact ⟨_,List.mem_append_right _ contains,allowed⟩

-- A missing allocation or any failed replay, coverage test or debit
-- gives no answer. The driver reports the successful sort and its
-- measured comparison count. The interval budget is shared equally.
def verify (h : Hash) (driver : Driver) (initial : Store) (setup spans fuel : Nat)
    (proposal : Option (List Split.Span)) : Option Answer := do
  let parts ← proposal
  let start ← charge fuel setup
  let root ← driver.root initial start
  let left ← charge root.left parts.length
  let (valid,t) ← Split.covers h root.state root.hull parts
  guard valid
  let images ← branches driver setup (spans / parts.length) t parts left
  let (ordered,comparisons) ← driver.order images.spans
  let balance ← charge images.left (comparisons + images.spans.length)
  return ⟨ProjectionUnion.runs ordered,images.state,balance⟩

variable {spans : Nat}

theorem all_branches (live : History h s) (verified : Verified h p gs pins wire cut modulus driver)
    (named : Split.Parts s ws cells)
    (room : ∀ n root, driver.root s n = some root → root.state.values.size + cells.length ≤ radix)
    (call : verify h driver s setup spans fuel (some ws) = some out) :
    History h out.state ∧ Preserves s.values out.state.values ∧ out.left ≤ fuel ∧
      cells ≠ [] ∧ out.spans.Pairwise (fun a b => a.hi < b.lo) ∧
      Conditional p gs pins cut (covered out.spans) := by
  rw [verify] at call
  obtain ⟨_,someStep,call⟩ := Option.bind_eq_some_iff.mp call
  cases someStep
  obtain ⟨start,spent,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨root,initial,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨left,paid,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨⟨valid,t⟩,step,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨_,tested,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨images,ran,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨⟨sorted,comparisons⟩,ordered,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨balance,debit,done⟩ := Option.bind_eq_some_iff.mp call
  cases done
  cases valid <;> try contradiction
  obtain ⟨fresh,keep,first,hull,extent,sound⟩ := verified.root _ _ _ live initial
  obtain ⟨pass,q,checked,growth,exact⟩ :=
    Split.covers_iff fresh (room _ _ initial) extent (named.kept keep)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (checked.symm.trans step))
  obtain ⟨positive,partition⟩ := exact.mp rfl
  have source : Preserves s.values q.values := fun i e old => growth.same i e (keep i e old)
  obtain ⟨finished,allHeld,limit,buckets⟩ := branches_ok growth.live verified (named.kept source) ran
  have one := charge_le spent
  have two := charge_le paid
  have last := charge_le debit
  obtain ⟨same,order⟩ := verified.ordered _ _ _ ordered
  refine ⟨finished,fun i e old => allHeld i e (source i e old),by dsimp only;omega,positive,
    ProjectionUnion.runs_ordered sorted order,?_⟩
  refine (Conditional.discharge (image:=fun _ => covered images.spans) sound partition buckets).weaken ?_
  rintro x ⟨_,_,member⟩
  exact (ProjectionUnion.runs_perm_iff same order x).mpr member

-- Root and branch obligations use the same unmodified replay scope.
-- Only the private interval is discharged. The original private pins
-- remain attached to the refined result for later reuse decisions.
variable {fs : Graph} {b : Block p cut fs} {old : Store} {w : Witness} {original : Nat → Prop}

def overhead (fs : Graph) (part : List Nat) (w : Witness) :=
  (Std.TreeSet.ofList (reads fs part)).size + w.required.length

def stage (h : Hash) (d : Driver) (s : Store) (fs : Graph) (part : List Nat)
    (cut wire : Nat) (w : Witness) (spans fuel runs candidates : Nat)
    (proposal : Option (List Split.Span)) : Option Answer := do
  guard (wire ≠ cut ∧ wire ∈ reads fs part)
  let complete ← verify h d s (overhead fs part w) spans fuel proposal
  let balance ← charge complete.left (complete.spans.length+runs+candidates)
  return {complete with left := balance}

theorem discharge (reason : Checked p cut fs b old w original) (live : History h s)
    (verified : Verified h p (gates fs w) (assumptions old w) wire cut modulus driver)
    (named : Split.Parts s ws cells)
    (room : ∀ n root, driver.root s n = some root → root.state.values.size + cells.length ≤ radix)
    {runs candidates}
    (call : stage h driver s fs (indices p cut fs b) cut wire w spans fuel runs candidates
      (some ws) = some out) :
    wire ≠ cut ∧ wire ∈ reads fs (indices p cut fs b) ∧ cells ≠ [] ∧
      out.left ≤ fuel ∧ History h out.state ∧ Preserves s.values out.state.values ∧
      out.spans.Pairwise (fun a b => a.hi < b.lo) ∧
      Checked p cut fs b old w (fun x => original x ∧ covered out.spans x) := by
  rw [stage] at call
  obtain ⟨_,inside,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨complete,checked,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨balance,paid,done⟩ := Option.bind_eq_some_iff.mp call
  cases done
  have scope : wire ≠ cut ∧ wire ∈ reads fs (indices p cut fs b) := by
    apply Classical.byContradiction
    intro bad
    simp [guard,bad] at inside
  obtain ⟨fresh,kept,limit,positive,sorted,sound⟩ := all_branches live verified named room checked
  exact ⟨scope.1,scope.2,positive,Nat.le_trans (charge_le paid) limit,fresh,kept,sorted,
    reason.scope,reason.cycle,reason.live,
    fun v fit ok pins => ⟨reason.replayed v fit ok pins,sound v fit ok pins⟩⟩

-- The result is unavailable until every original branch has returned.
-- Equal images do not license skipping a later replay.
private theorem visited (call : branches driver setup quota s ws fuel = some out) :
    ∀ part ∈ ws, ∃ t budget reply, driver.branch t part quota budget = some reply := by
  induction ws generalizing s fuel out with
  | nil => simp
  | cons w ws ih =>
    rw [branches] at call
    obtain ⟨start,_,call⟩ := Option.bind_eq_some_iff.mp call
    obtain ⟨answer,step,call⟩ := Option.bind_eq_some_iff.mp call
    obtain ⟨left,_,call⟩ := Option.bind_eq_some_iff.mp call
    obtain ⟨later,next,_⟩ := Option.bind_eq_some_iff.mp call
    intro piece hit
    rcases List.mem_cons.mp hit with first|after
    · subst piece;exact ⟨s,start,answer,step⟩
    · exact ih next _ after

def commit (h : Hash) (p : Plan) (driver : Driver) (s : Store) (fs : Graph) (part : List Nat)
    (cut wire : Nat) (w : Witness) (now : Bindings) (spans fuel runs candidates : Nat)
    (proposal : Option (List Split.Span)) : Option Answer :=
  if replay p fs part cut w now then
    stage h driver s fs part cut wire w spans fuel runs candidates proposal
  else none

variable {now : Bindings} {part : List Nat} {runs candidates : Nat} {proposal : Option (List Split.Span)}

theorem missing {q} (stored : q ∈ w.required) (stale : now q.1 ≠ some q.2) :
    commit h p driver s fs part cut wire w now spans fuel runs candidates proposal = none := by
  have blocked : applies w now ≠ true := fun hit => stale (applies_iff.mp hit q stored)
  simp [commit,replay,blocked]

theorem visited_all (call :
    commit h p driver s fs part cut wire w now spans fuel runs candidates proposal = some out) :
    ∃ parts, proposal = some parts ∧
      ∀ part ∈ parts, ∃ t budget reply,
        driver.branch t part (spans/parts.length) budget = some reply := by
  rw [commit] at call
  split at call <;> try contradiction
  rw [stage] at call
  obtain ⟨_,_,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨answer,checked,_⟩ := Option.bind_eq_some_iff.mp call
  rw [verify] at checked
  obtain ⟨parts,allocated,checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_,_,checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_,_,checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_,_,checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_,_,checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_,_,checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_,done,_⟩ := Option.bind_eq_some_iff.mp checked
  exact ⟨parts,allocated,visited done⟩

-- This case is pinned by its own current words. Later cases must still
-- satisfy the ordinary retention test for this same checked reason.
theorem published {back : Incidence.Links} (graph : valid p cut fs back)
    {a : Summary} [DecidablePred a.residues] (pos : 0 < modulus)
    (left : a.spans.Pairwise (fun i j => i.hi < j.lo))
    (reason : Checked p cut fs b old w (a.has modulus)) (live : History h s)
    (preserve : Preserves old.values s.values)
    (verified : Verified h p (gates fs w) (assumptions old w) wire cut modulus driver)
    (named : Split.Parts s ws cells)
    (room : ∀ n root, driver.root s n = some root → root.state.values.size + cells.length ≤ radix)
    {xs : List Nat} (asc : xs.Pairwise (· ≤ ·))
    (call : commit h p driver s fs (indices p cut fs b) cut wire w now spans fuel a.spans.length xs.length
      (some ws) = some out) :
    let claim := (a.restrictRuns modulus out.spans).has modulus
    let scan := out.spans.length + a.spans.length + xs.length
    let selected := ProjectionUnion.retain xs out.spans
    selected.kept = xs.filter (ProjectionUnion.selects out.spans) ∧
      selected.visits ≤ scan ∧
      (ProjectionMeet.intersect a.spans out.spans).visits ≤ scan ∧
      Checked p cut fs b old w claim ∧
      Conditional p ((Incidence.cut graph).part b) (bindings p s now) cut claim := by
  rw [commit] at call
  split at call <;> try contradiction
  next approved =>
    obtain ⟨_,_,_,_,_,_,right,updated⟩ := discharge reason live verified named room call
    have final : Checked p cut fs b old w ((a.restrictRuns modulus out.spans).has modulus) :=
      ⟨updated.scope,updated.cycle,updated.live,updated.replayed.weaken fun x =>
        (Summary.restrictRuns_iff pos left right x).mpr⟩
    have hit := (Bool.and_eq_true_iff.mp approved).1
    obtain ⟨same,steps⟩ := ProjectionUnion.retain_ok asc right
    have cost := (ProjectionMeet.cost a.spans out.spans).2
    exact ⟨same,by omega,by omega,final,final.replayed.reuse (gates_subset graph reason.scope reason.cycle)
      (pins_subset reason.scope reason.live preserve hit)⟩

#print axioms missing
#print axioms visited_all
#print axioms published
#print axioms image_ok
#print axioms branches_ok
#print axioms all_branches
#print axioms discharge
end No.Separator.Slice
