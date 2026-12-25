import ExteriorWrites
import TrialLedger

/- A grouped retry shares one original incidence queue. Each numeric
   assignment has one physical seed, while literals and guards remain
   visible at their original addresses. -/
namespace No.DirectedBounds.Sections
open Separator (Producer)
open AffineView (Assignment)
open Attachment (Move Prefix)
open Exterior (Trace)

abbrev Owners := Nat → Option Nat

def visible (home : Owners) (a i : Nat) := home i = none ∨ home i = some a

def sectionOf (home : Owners) (a : Nat) (tr : Trace) :=
  tr.filter fun p => home p.2 == some a

def Shared (home : Owners) (eqs : Array Producer) (seen : Nat → Prop) :=
  ∀ e ∈ eqs, ∀ i ∈ ports e, home i = none → seen i

def Independent (home : Owners) (eqs : Array Producer) :=
  ∀ e ∈ eqs, ∃ a, ∀ i ∈ ports e, visible home a i

variable {home : Owners} {eqs : Array Producer} {seen later : Nat → Prop}
  {v w : Assignment} {e : Producer} {a i : Nat} {trace : Trace}

private theorem restrict (m : Move v seen e i)
    (keep : ∀ j ∈ ports e, seen j → later j) : Move v later e i := by
  have x := keep e.x (by simp [ports])
  have y := keep e.y (by simp [ports])
  have z := keep e.z (by simp [ports])
  cases m with
  | forward l r => exact .forward (x l) (y r)
  | left b out nz => exact .left (y b) (z out) nz
  | right b out nz => exact .right (x b) (z out) nz
  | twice add alias out => exact .twice add alias (z out)
  | zeroLeft mul b zero => exact .zeroLeft mul (x b) zero
  | zeroRight mul b zero => exact .zeroRight mul (y b) zero

-- Project an arbitrary interleaving to an actual subsequence, with
-- unchanged equation indices. Only previously known literals are shared.
theorem project (a : Nat) (separate : Independent home eqs) (initial : Shared home eqs seen)
    (steps : Prefix eqs v seen trace) :
    Prefix eqs v (fun i => seen i ∧ visible home a i) (sectionOf home a trace) := by
  induction steps with
  | nil => exact .nil
  | @cons now j f k tail pos fresh fire rest ih =>
    have here := Array.mem_of_getElem? pos
    have mutable : home k ≠ none := fun fixed => fresh (initial _ here _ fire.port fixed)
    have next := ih (fun e h i mem pin => Or.inr (initial e h i mem pin))
    by_cases chosen : home k = some a
    · obtain ⟨b,vis⟩ := separate _ here
      have same := (vis _ fire.port).resolve_left mutable
      cases Option.some.inj (same.symm.trans chosen)
      have eq : (fun i => (i = k ∨ now i) ∧ visible home a i) =
          fun i => i = k ∨ (now i ∧ visible home a i) := by
        funext i
        by_cases h : i = k <;> simp [h,visible,same]
      rw [eq] at next
      simp only [sectionOf,List.filter_cons,beq_iff_eq,same,if_true]
      exact .cons pos (fun h => fresh h.1)
        (restrict fire (fun i mem h => ⟨h,vis _ mem⟩)) next
    · have eq : (fun i => (i = k ∨ now i) ∧ visible home a i) =
          fun i => now i ∧ visible home a i := by
        funext i
        by_cases h : i = k <;> simp [h,visible,mutable,chosen]
      rw [eq] at next
      simpa [sectionOf,chosen] using next

theorem executed (a : Nat) (home : Owners) (used : Executed eqs trace v) :
    Executed eqs (sectionOf home a trace) v :=
  fun i k e hit => used i k e (List.mem_filter.mp hit).1

-- The actual audit stores a stable filtered array. The local
-- position counts surviving equations strictly before this one.
def incident (home : Owners) (a : Nat) (e : Producer) :=
  (ports e).any fun i => home i == some a

def equations (home : Owners) (a : Nat) (eqs : Array Producer) :=
  (eqs.toList.filter (incident home a)).toArray

def address (home : Owners) (a : Nat) (eqs : Array Producer) (j : Nat) :=
  ((eqs.toList.take j).filter (incident home a)).length

private theorem rank {xs : List Producer} {test : Producer → Bool} {j}
    (read : xs[j]? = some e) (present : test e = true) :
    (xs.filter test)[((xs.take j).filter test).length]? = some e := by
  induction xs generalizing j with
  | nil => simp at read
  | cons x xs ih =>
    cases j with
    | zero =>
      simp at read
      subst x
      simp [present]
    | succ j =>
      simp at read
      cases keep : test x <;> simp [keep,ih read]

private theorem compact {seen} {a} (ok : Prefix eqs v seen trace) (used : Executed eqs trace v)
    (chosen : ∀ p ∈ trace, home p.2 = some a) :
    let xs := trace.map fun p => (address home a eqs p.1,p.2)
    Prefix (equations home a eqs) v seen xs ∧ Executed (equations home a eqs) xs v := by
  induction ok with
  | nil => exact ⟨.nil,by simp [Executed]⟩
  | @cons now j f k tail pos fresh fire _ ih =>
    have keep : incident home a f :=
      List.any_eq_true.mpr ⟨k,fire.port,beq_iff_eq.mpr (chosen _ List.mem_cons_self)⟩
    have atIndex : (equations home a eqs)[address home a eqs j]? = some f := by
      have here : eqs.toList[j]? = some f := by simpa using pos
      simpa [equations,address] using rank here keep
    obtain ⟨steps,held⟩ := ih (fun _ _ _ h => used _ _ _ (List.mem_cons_of_mem _ h))
      (fun _ h => chosen _ (List.mem_cons_of_mem _ h))
    refine ⟨.cons atIndex fresh fire steps,?_⟩
    intro i l e hit edge
    rcases List.mem_cons.mp hit with same|later
    · cases same
      cases Option.some.inj (atIndex.symm.trans edge)
      exact used _ _ _ List.mem_cons_self pos
    · exact held _ _ _ later edge

-- Each local certificate can use its own arithmetic criterion. No
-- Cartesian product of assignments or second global scan is needed.
def Protected (eqs : Array Producer) (v : Assignment) (seen : Nat → Prop) (limit : Nat) :=
  ∀ xs, Prefix eqs v seen xs → Executed eqs xs v →
    ∀ i ∈ xs.map Prod.snd, (v i).natAbs ≤ limit

-- Project the common initial state as well as the assignment tape.
-- Distinct seeds own themselves, including on a reflected source.
def initially (pins : Std.HashMap Nat Int) (seeds : List Nat) (i : Nat) :=
  pins[i]?.isSome ∨ i ∈ seeds

theorem supplied {s : Source} {seeds : List Nat} (chosen : s.seed ∈ seeds)
    (mutable : ∀ i ∈ seeds, home i = some i)
    (fixed : ∀ i, s.literals[i]?.isSome → home i = none) :
    PointReplay.supplied s =
      fun i => initially s.literals seeds i ∧ visible home s.seed i := by
  funext i
  apply propext
  constructor
  · rintro (rfl | lit)
    · exact ⟨.inr chosen,.inr (mutable _ chosen)⟩
    · exact ⟨.inl lit,.inl (fixed _ lit)⟩
  · rintro ⟨lit | seed,seen⟩
    · exact .inr lit
    · simp [visible,mutable i seed] at seen
      exact .inl seen

theorem initial {s : Source} {t : Table} {limit} (start : s.start limit = some t) :
    (fun i => known t i = true) = PointReplay.supplied s := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  funext i
  by_cases isSeed : i = s.seed
  · subst i; simp [known,PointReplay.supplied]
  · cases slot : s.literals[i]? <;>
      simp [known,PointReplay.supplied,Std.HashMap.getElem?_insert,Ne.symm isSeed,isSeed,slot]

theorem direct {s : Source} {t r limit} (legal : s.Legal v)
    (cert : Exterior.Certificate eqs s limit (known t) t r) :
    Protected eqs v (fun i => known t i = true) limit :=
  fun _ steps used => Exterior.direct cert legal steps used

theorem localForms {s : Source} {t r limit cells} (legal : s.Legal v)
    (cert : Exterior.Certificate eqs s limit (Exterior.interior s cells) t r)
    (verified : Exterior.retained s cells eqs = true) :
    Protected eqs v (fun i => known t i = true) limit := by
  intro xs steps used i hit
  have base := Exterior.retained_ok verified legal
  exact ((Exterior.safe cert legal base steps used).1 _ hit).2.2

theorem points {plans work left} (paid : TrialLedger.Paid plans work left)
    {q : PointReplay.Plan} (member : q ∈ plans) (legal : q.source.Legal v) :
    Protected q.eqs v (PointReplay.supplied q.source) q.limit := by
  obtain ⟨w,comp⟩ := paid.checked.2 _ member _ legal.member
  intro xs steps used i hit
  exact ((comp.safe legal steps used).1 _ hit).2

theorem safe {limit} (separate : Independent home eqs) (initial : Shared home eqs seen)
    (localSafe : ∀ a, (∃ i, home i = some a) →
      Protected (equations home a eqs) v (fun i => seen i ∧ visible home a i) limit) :
    Protected eqs v seen limit := by
  intro xs steps used i hit
  obtain ⟨⟨j,k⟩,mem,rfl⟩ := List.mem_map.mp hit
  have supplied : ∀ j k, (j,k) ∈ xs → home k ≠ none := by
    clear used mem localSafe hit
    induction steps with
    | nil => simp
    | @cons now p e q tail read fresh fire _ ih =>
      intro u z known
      rcases List.mem_cons.mp known with eq|later
      · cases eq
        exact fun fixed => fresh (initial _ (Array.mem_of_getElem? read) _ fire.port fixed)
      · exact ih (fun f h i member pin => Or.inr (initial f h i member pin)) u z later
  obtain ⟨a,owner⟩ := Option.isSome_iff_exists.mp
    (Option.isSome_iff_ne_none.mpr (supplied j k mem))
  obtain ⟨localSteps,localUsed⟩ := compact (project a separate initial steps)
    (executed a home used)
    (fun p h => beq_iff_eq.mp (List.mem_filter.mp h).2)
  have retained : (j,k) ∈ sectionOf home a xs := List.mem_filter.mpr ⟨mem,by simp [owner]⟩
  apply localSafe a ⟨k,owner⟩ _ localSteps localUsed
  exact List.mem_map.mpr ⟨(address home a eqs j,k),
    List.mem_map.mpr ⟨(j,k),retained,rfl⟩,rfl⟩

-- Restore every observed coordinate in its caller order, including
-- repeated aliases. Comparison ports need not have the same owner.
def assembled (home : Owners) (prior : Assignment) (localRows : Nat → Assignment) : Assignment :=
  fun i => match home i with
    | none => prior i
    | some a => localRows a i

def Restored (home : Owners) (prior : Assignment) (localRows : Nat → Assignment)
    (v : Assignment) (i : Nat) : Prop :=
  (home i = none → prior i = v i) ∧ ∀ a, home i = some a → localRows a i = v i

variable {prior : Assignment} {rows : Nat → Assignment}

theorem Restored.read (ok : Restored home prior rows v i) : assembled home prior rows i = v i := by
  unfold assembled
  split
  · exact ok.1 (by assumption)
  · exact ok.2 _ (by assumption)

theorem observations {keys : List Nat} (supplied : ∀ i ∈ keys, Restored home prior rows v i) :
    keys.map (assembled home prior rows) = keys.map v :=
  List.map_congr_left fun i h => (supplied i h).read

theorem occurrence {rule : ZeroProbe.Rule}
    (supplied : ∀ i ∈ rule.ports, Restored home prior rows v i) :
    rule.holds (assembled home prior rows) ↔ rule.holds v := by
  have same := fun i (h : i ∈ rule.ports) => (supplied _ h).read
  cases rule with
  | integer => rfl
  | factor f =>
    cases f <;> simp [ZeroProbe.Rule.ports,Separator.Incidence.Factor.ports,
      ZeroProbe.Rule.holds,ZeroProbe.guardHolds,holds] at same ⊢ <;> grind

theorem guards {rules : Array ZeroProbe.Rule}
    (supplied : ∀ rule ∈ rules, ∀ i ∈ rule.ports, Restored home prior rows v i) :
    (∀ rule ∈ rules, rule.holds (assembled home prior rows)) ↔
    (∀ rule ∈ rules, rule.holds v) :=
  forall_congr' fun _ => forall_congr' fun h => occurrence (supplied _ h)

-- With 2d = 81 an exterior interval can still bound the attempted
-- operation. Replaying at that point cannot return a rounded answer.
#guard Id.run do
  let s : Source := ⟨0,[⟨81,81⟩],∅⟩
  let e : Producer := ⟨.add,1,1,0⟩
  let some t := s.start 81 | return false
  let some (k,d) := infer t s.nonzero e | return false
  let q : PointReplay.Plan := ⟨s,#[e],[(0,1)],81⟩
  return k == 1 && d.low == some 40 && d.high == some 41 && (PointReplay.replay q 81).isNone

#print axioms project
#print axioms direct
#print axioms localForms
#print axioms points
#print axioms safe
#print axioms guards
end No.DirectedBounds.Sections
