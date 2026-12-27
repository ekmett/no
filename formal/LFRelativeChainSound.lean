import LFRelativeChain
import LFRelativeRootsSound
import LFRelativeSound

/- A single derivation runs through the file in lexical order. The
   declaration and body tables are extended together only after the
   corresponding formation and typing obligations have been met. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Usage (Flow)
open Explicit (Raw)
open EventText.Subject.Replay (Has)

structure Checked (rows : Array Entry) (past : History)
    (goal : Raw) (r : Root) (u : Flow) : Prop where
  target : InScope past.size goal
  formed : FormedObject (scope rows past) goal
  localRefs : InScope past.size r.term
  derived : Derives (scope rows past) r.term goal u

structure BoundTerm (rows : Array Entry) (past : History)
    (d : Entry) (r : Root) (u : Flow) : Prop extends Checked rows past d.ty r u where
  position : r.ordinal = past.size

-- The whole terminal suffix keeps a single completed context.
inductive Replies (rows : Array Entry) (past : History) :
    Nat → List Query → List Root → List Flow → Prop where
  | done {i} : Replies rows past i [] [] []
  | check {i} {q : Query} {r : Root} {u qs rs us} :
      r.ordinal = past.size+i → Realizes (scope rows past) q (q.selected r.actual) →
      Checked rows past (q.selected r.actual) r u →
      Replies rows past (i+1) qs rs us →
      Replies rows past i (q::qs) (r::rs) (u::us)

structure FixedAt (rows : Array Entry) (past : History) (c : Check) : Prop where
  stop : c.stop = past.size
  target : InScope past.size c.goal
  formed : FormedObject (scope rows past) c.goal
  localRefs : InScope past.size c.term
  proof : ∃ u, Derives (scope rows past) c.term c.goal u ∧ Usage.run u [] = some []

inductive Readings (defs : Definitions) (rows : Array Entry) (qs : List Query) :
    History → List Entry → List Root → List Flow → Prop where
  | done {past rs us} : Replies rows past 0 qs rs us → Readings defs rows qs past [] rs us
  | decl {past : History} {d : Entry} {ds roots us sortClass} :
      defs[past.size]? = none → InScope past.size d.ty → Classified (scope rows past) d.ty sortClass →
      Readings defs rows qs (past.push none) ds roots us →
      Readings defs rows qs past (d::ds) roots us
  | defined {past : History} {d : Entry} {ds roots us t} :
      defs[past.size]? = some t → FixedAt rows past ⟨past.size,t,d.ty⟩ →
      Readings defs rows qs (past.push (some t)) ds roots us →
      Readings defs rows qs past (d::ds) roots us
  | bind {past : History} {d ds r roots u us} : defs[past.size]? = none → BoundTerm rows past d r u →
      Readings defs rows qs (past.push (some r.term)) ds roots us →
      Readings defs rows qs past (d::ds) (r::roots) (u::us)

variable {defs : Definitions} {s : Schedule} {roots : List Root} {past : History} {us rev : List Flow}
    {rows : Array Entry} {ds : List Entry} {qs : List Query} {fuel left i : Nat}

private theorem inspectedTerm {goal term : Raw} {u : Flow}
    (hit : inspectTerm .extended rows past goal term fuel = .ok (u,left)) :
    left < fuel ∧ InScope past.size goal ∧
      FormedObject (scope rows past) goal ∧ InScope past.size term ∧
      Derives (scope rows past) term goal u := by
  simp only [inspectTerm,Formation.classify,bind,Except.bind,pure,Except.pure,throw] at hit
  split at hit <;> try contradiction
  rename_i inc
  split at hit <;> try contradiction
  rename_i ty n got
  obtain ⟨formation,lower⟩ := Object.classified got
  split at hit <;> try contradiction
  rename_i sort
  split at hit <;> try contradiction
  rename_i inside
  split at hit <;> try contradiction
  rename_i flow remaining check
  obtain ⟨typed,decrease⟩ := converted_ok check
  cases hit
  exact ⟨by omega,inScope_iff.mp inc,by subst ty; exact formation,inScope_iff.mp inside,typed⟩

private theorem inspected {goal : Raw} {r : Root} {u : Flow}
    (hit : inspect .extended rows past goal r fuel = .ok (u,left)) :
    left < fuel ∧ Checked rows past goal r u := by
  obtain ⟨le,inc,formed,inside,typed⟩ := inspectedTerm hit
  exact ⟨le,inc,formed,inside,typed⟩

theorem fixedAt_ok {c : Check} (hit : fixedAt rows past c fuel = .ok left) :
    left < fuel ∧ FixedAt rows past c := by
  simp only [fixedAt,checkFixed,bind,Except.bind,pure,Except.pure] at hit
  split at hit <;> try contradiction
  rename_i pos
  split at hit <;> try contradiction
  rename_i result step
  obtain ⟨u,n⟩ := result
  obtain ⟨le,inc,formed,inside,typed⟩ := inspectedTerm step
  split at hit <;> try contradiction
  rename_i paid
  cases hit
  exact ⟨le,pos,inc,formed,inside,u,typed,paid⟩

-- The strict judgment embeds with the same term and exact cost.
theorem inspectTerm_exact {goal term : Raw} {u : Flow}
    (prior : inspectTerm .strict rows past goal term fuel = .ok (u,left)) :
    inspectTerm .extended rows past goal term fuel = .ok (u,left) := by
  simp only [inspectTerm,Formation.classify,bind,Except.bind,pure,Except.pure,throw] at prior ⊢
  split at prior <;> try contradiction
  rename_i inc
  split at prior <;> try contradiction
  rename_i sort n formed
  rw [if_pos inc,Object.exact (once:=rfl) (empty:=rfl) formed]
  exact prior

theorem fixedAt_exact {c : Check} {u : Flow} (pos : c.stop = past.size)
    (prior : inspectTerm .strict rows past c.goal c.term fuel = .ok (u,left))
    (paid : Usage.run u [] = some []) : fixedAt rows past c fuel = .ok left := by
  simp [fixedAt,checkFixed,bind,Except.bind,pure,Except.pure,pos,inspectTerm_exact prior,paid]

#print axioms fixedAt_exact

#print axioms fixedAt_ok

-- Expose different numbers of earlier definitions on the two sides
-- of the same argument. A completed strict mismatch alone neither
-- rejects the assertion nor buys a fresh checking allowance.
#guard Id.run do
  let source := "%synth y : nat\n%synth x : nat\nr : (0 i : nat) -> lt i 1 -> type\n" ++
    "z : lt y 1\nyes : r y z\n%check yes : r x z"
  let some schedule := parseAny source | return false
  let [c] := schedule.checks | return false
  let ds := schedule.decls.toArray
  let h : History := #[some (.num 0),some (.atom 3),none,none,none]
  let σ := scope ds h
  let fuel := 10000
  let some ⟨(none,left),_,_⟩ := Meter.tryDomain σ rfl c.goal fuel | return false
  let .ok remaining := fixedAt ds h c fuel | return false
  let cost := fuel-remaining
  return (Object.classify σ rfl rfl c.goal (fuel-left)).isNone &&
    (fixedAt ds h c cost).isOk && !(fixedAt ds h c (cost-1)).isOk


private theorem checksAt_ok {cs later : List Check}
    (hit : checksAt .extended rows past cs fuel = .ok (later,left)) :
    left ≤ fuel ∧ ∀ c ∈ cs, FixedAt rows past c ∨ c ∈ later := by
  induction cs generalizing fuel with
  | nil =>
    cases hit
    simp
  | cons c cs ih =>
    simp only [checksAt,bind,Except.bind,pure,Except.pure] at hit
    split at hit
    · split at hit <;> try contradiction
      rename_i n step
      obtain ⟨lt,ok⟩ := fixedAt_ok step
      obtain ⟨le,tail⟩ := ih hit
      exact ⟨by omega,fun d mem => (List.mem_cons.mp mem).elim
        (fun eq => .inl (eq.symm ▸ ok)) (tail d)⟩
    · cases hit
      exact ⟨Nat.le_refl _,fun _ h => .inr h⟩

private theorem answered (hit : replies .extended rows past i qs roots rev fuel = .ok (us,left)) :
    left ≤ fuel ∧ ∃ rest, us = rev.reverse ++ rest ∧ Replies rows past i qs roots rest := by
  induction qs generalizing roots i fuel rev with
  | nil =>
    cases roots <;> cases hit
    exact ⟨Nat.le_refl _,[],by simp,.done⟩
  | cons q qs ih =>
    cases roots with
    | nil => contradiction
    | cons r rs =>
      simp only [replies,bind,Except.bind,pure,Except.pure] at hit
      split at hit <;> try contradiction
      rename_i pos
      split at hit <;> try contradiction
      rename_i cost valid _
      obtain ⟨reserved,matched⟩ := valid
      split at hit <;> try contradiction
      rename_i result step
      obtain ⟨u,n⟩ := result
      obtain ⟨le,bound⟩ := inspected step
      obtain ⟨after,rest,same,tail⟩ := ih hit
      exact ⟨Nat.le_trans after (Nat.le_trans (Nat.le_of_lt le) reserved),u::rest,
        by simpa using same,.check pos matched bound tail⟩

-- Every visible body is either a checked source definition in this
-- prefix or an earlier binding with its exact submitted term.
def Installed (defs : Definitions) (past : History) (before : List Root) :=
  ∀ i t, past[i]?.join = some t ↔
    (i < past.size ∧ defs[i]? = some t) ∨ ∃ r ∈ before, r.ordinal = i ∧ r.term = t

variable {before : List Root}

theorem Installed.source (h : Installed defs past before) :
    Installed defs (past.push defs[past.size]?) before := by
  intro i t
  have prior := h i t
  rw [Array.getElem?_push,Array.size_push]
  by_cases eq : i = past.size
  · subst i; simp at prior ⊢; grind
  · simp [eq,prior]; grind

theorem Installed.definition {r : Root} (h : Installed defs past before)
    (empty : defs[past.size]? = none) (key : r.ordinal = past.size) :
    Installed defs (past.push (some r.term)) (before ++ [r]) := by
  intro i t
  have prior := h i t
  rw [Array.getElem?_push,Array.size_push]
  by_cases eq : i = past.size
  · subst i; simp [empty] at prior ⊢; grind
  · simp [eq,prior]; grind

theorem Replies.after (h : Replies rows past i qs roots us) {r : Root} (mem : r ∈ roots) :
    past.size ≤ r.ordinal := by
  induction h with
  | done => contradiction
  | check position _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · omega
    exact ih later

theorem Readings.after (h : Readings defs rows qs past ds roots us) {r : Root} (mem : r ∈ roots) :
    past.size ≤ r.ordinal := by
  induction h with
  | done tail => exact tail.after mem
  | decl _ _ _ _ ih | defined _ _ _ ih => exact Nat.le_of_succ_le (by simpa using ih mem)
  | bind _ bound _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact Nat.le_of_eq bound.position.symm
    exact Nat.le_of_succ_le (by simpa using ih later)

-- The installed prefix contains precisely the earlier roots. No root
-- of the remaining suffix can have a position before the check.
def Covered (defs : Definitions) (rows : Array Entry) (past : History) (roots : List Root) (cs : List Check) :=
  ∀ c ∈ cs, ∀ before, Installed defs past before →
    ∃ earlier later st, before ++ roots = earlier ++ later ∧ Installed defs st earlier ∧
      (∀ r ∈ later, c.stop ≤ r.ordinal) ∧ FixedAt rows st c

structure Replay (defs : Definitions) (rows : Array Entry) (qs : List Query) (past : History) (ds : List Entry)
    (roots : List Root) (us : List Flow) (cs : List Check) : Prop where
  readings : Readings defs rows qs past ds roots us
  fixed : Covered defs rows past roots cs

private theorem Replay.prepend {cs later : List Check}
    (h : Replay defs rows qs past ds roots us later)
    (checks : ∀ c ∈ cs, FixedAt rows past c ∨ c ∈ later) :
    Replay defs rows qs past ds roots us cs := by
  refine ⟨h.readings,?_⟩
  intro c mem pre history
  rcases checks c mem with ok|remain
  · exact ⟨pre,roots,past,rfl,history,fun _ h' => ok.stop ▸ h.readings.after h',ok⟩
  exact h.fixed c remain pre history

private theorem checked {cs : List Check}
    (hit : loop defs .extended rows qs ds roots past rev cs fuel = .ok (us,left)) :
    left ≤ fuel ∧ ∃ rest, us = rev.reverse ++ rest ∧ Replay defs rows qs past ds roots rest cs := by
  induction ds generalizing roots past fuel rev cs with
  | nil =>
    rw [loop] at hit
    simp only [bind,Except.bind,pure,Except.pure] at hit
    split at hit <;> try contradiction
    rename_i result step
    obtain ⟨later,n⟩ := result
    obtain ⟨le,checks⟩ := checksAt_ok step
    cases later with
    | cons => contradiction
    | nil =>
      obtain ⟨after,rest,same,tail⟩ := answered hit
      exact ⟨by omega,rest,same,.prepend ⟨.done tail,by simp [Covered]⟩ checks⟩
  | cons d ds ih =>
    rw [loop] at hit
    simp only [bind,Except.bind,pure,Except.pure,throw] at hit
    split at hit <;> try contradiction
    rename_i result step
    obtain ⟨later,f⟩ := result
    obtain ⟨le,checks⟩ := checksAt_ok step
    split at hit
    · rename_i t written
      split at hit <;> try contradiction
      rename_i n verified
      have pass := fixedAt_ok verified
      split at hit <;> try contradiction
      rename_i more
      cases hit
      obtain ⟨after,rest,same,tail,covered⟩ := ih more
      refine ⟨by omega,_,same,.prepend ⟨.defined written pass.2 tail,?_⟩ checks⟩
      intro c mem pre history
      exact covered c mem pre (by simpa only [written] using history.source)
    rename_i noDef
    have empty : defs[past.size]? = none := by cases e : defs[past.size]? <;> grind
    have opaqueDecl (inc : inScope past.size d.ty)
        {k n} (got : Object.classify (scope rows past) rfl rfl d.ty f = some (k,n))
        (done : loop defs .extended rows qs ds roots (past.push none) rev later n = .ok (us,left)) :
        left ≤ fuel ∧ ∃ rest, us = rev.reverse ++ rest ∧
          Replay defs rows qs past (d::ds) roots rest cs := by
      obtain ⟨formation,lower⟩ := Object.classified got
      obtain ⟨after,rest,same,tail,more⟩ := ih done
      exact ⟨by omega,_,same,.prepend ⟨.decl empty (inScope_iff.mp inc) formation tail,
        fun c mem pre history => more c mem pre (by simpa only [empty] using history.source)⟩ checks⟩
    cases roots with
    | nil =>
      dsimp only at hit
      split at hit <;> try contradiction
      split at hit <;> try contradiction
      exact opaqueDecl (by assumption) (by assumption) hit
    | cons r rs =>
      dsimp only at hit
      split at hit
      · rename_i pos
        split at hit <;> try contradiction
        rename_i result step
        obtain ⟨u,n⟩ := result
        obtain ⟨lt,bound⟩ := inspected step
        split at hit <;> try contradiction
        rename_i done
        cases hit
        obtain ⟨after,rest,same,tail,more⟩ := ih done
        refine ⟨by omega,u::rest,by simpa using same,.prepend ⟨.bind empty ⟨bound,pos⟩ tail,?_⟩ checks⟩
        intro c mem pre history
        simpa using more c mem _ (history.definition empty pos)
      · split at hit <;> try contradiction
        split at hit <;> try contradiction
        exact opaqueDecl (by assumption) (by assumption) hit

private theorem checksAt_exact {cs later : List Check}
    (hit : checksAt .strict rows past cs fuel = .ok (later,left)) :
    checksAt .extended rows past cs fuel = .ok (later,left) := by
  induction cs generalizing fuel with
  | nil => exact hit
  | cons c cs ih =>
    by_cases atStop : c.stop = past.size
    · simp only [checksAt,atStop,↓reduceIte,bind,Except.bind] at hit ⊢
      split at hit <;> try contradiction
      rename_i next passed
      have same : checkFixed .extended rows past c fuel = .ok next := by
        simp only [checkFixed,atStop,↓reduceIte,bind,Except.bind,pure,Except.pure] at passed
        split at passed <;> try contradiction
        rename_i result step
        obtain ⟨u,n⟩ := result
        split at passed <;> try contradiction
        rename_i used
        cases passed
        exact fixedAt_exact atStop step used
      rw [same]
      exact ih hit
    · simpa only [checksAt,atStop,↓reduceIte] using hit

private theorem replies_exact
    (hit : replies .strict rows past i qs roots rev fuel = .ok (us,left)) :
    replies .extended rows past i qs roots rev fuel = .ok (us,left) := by
  induction qs generalizing roots i fuel rev with
  | nil => cases roots <;> exact hit
  | cons q qs ih =>
    cases roots with
    | nil => contradiction
    | cons r rs =>
      simp only [replies,bind,Except.bind,pure,Except.pure,inspect] at hit ⊢
      split at hit <;> try contradiction
      rename_i pos
      rw [if_pos pos]
      split at hit <;> try contradiction
      split at hit <;> try contradiction
      rename_i result step
      obtain ⟨u,n⟩ := result
      rw [inspectTerm_exact step]
      exact ih hit

private theorem loop_exact {cs : List Check}
    (hit : loop defs .strict rows qs ds roots past rev cs fuel = .ok (us,left)) :
    loop defs .extended rows qs ds roots past rev cs fuel = .ok (us,left) := by
  induction ds generalizing roots past fuel rev cs with
  | nil =>
    rw [loop] at hit ⊢
    simp only [bind,Except.bind,pure,Except.pure] at hit ⊢
    split at hit <;> try contradiction
    rename_i result step
    rw [checksAt_exact step]
    obtain ⟨later,n⟩ := result
    cases later with
    | cons => contradiction
    | nil => exact replies_exact hit
  | cons d ds ih =>
    rw [loop] at hit ⊢
    simp only [bind,Except.bind,pure,Except.pure,throw,inspect,Formation.classify] at hit ⊢
    split at hit <;> try contradiction
    rename_i result step
    rw [checksAt_exact step]
    obtain ⟨later,n⟩ := result
    cases written : defs[past.size]? with
    | some t =>
      simp only [written] at hit ⊢
      split at hit <;> try contradiction
      rename_i rem read
      have pass : checkFixed .extended rows past ⟨past.size,t,d.ty⟩ n = .ok rem := by
        simp only [checkFixed,↓reduceIte,bind,Except.bind,pure,Except.pure] at read
        split at read <;> try contradiction
        rename_i result step
        obtain ⟨u,m⟩ := result
        split at read <;> try contradiction
        rename_i paid
        cases read
        exact fixedAt_exact rfl step paid
      rw [pass]
      split at hit <;> try contradiction
      rename_i done
      cases hit
      rw [ih done]
    | none =>
      simp only [written] at hit ⊢
      cases roots with
      | nil =>
        dsimp only at hit ⊢
        split at hit <;> try contradiction
        rename_i inside
        split at hit <;> try contradiction
        rename_i k rem ready
        rw [if_pos inside,Object.exact (once:=rfl) (empty:=rfl) ready]
        exact ih hit
      | cons r rs =>
        dsimp only at hit ⊢
        split at hit
        · rename_i pos
          split at hit <;> try contradiction
          rename_i result step
          obtain ⟨u,left⟩ := result
          rw [if_pos pos,inspectTerm_exact step]
          split at hit <;> try contradiction
          rename_i rest next
          cases hit
          rw [ih next]
        · rename_i pos
          split at hit <;> try contradiction
          rename_i inside
          split at hit <;> try contradiction
          rename_i k rem ready
          rw [if_neg pos,if_pos inside,Object.exact (once:=rfl) (empty:=rfl) ready]
          exact ih hit

-- Every complete replay with strict formation of declarations,
-- bindings, assertions and answers keeps the exact same roots, flows and cost.
theorem derive_exact (hit : loop s.definitions .strict s.decls.toArray s.queries s.decls roots #[] [] s.checks
    allowance = .ok (us,left)) : derive s roots = .ok (us,left) := loop_exact hit

#print axioms derive_exact

theorem derive_ok (ok : derive s roots = .ok (us,left)) :
    left ≤ allowance ∧ Replay s.definitions s.decls.toArray s.queries #[] s.decls roots us s.checks := by
  obtain ⟨le,tail,rfl,h⟩ := checked ok
  exact ⟨le,h⟩

theorem Readings.previous (h : Readings defs rows qs past ds roots us)
    (rest : rows.toList.drop past.size = ds) (history : Installed defs past before)
    {r : Root} (mem : r ∈ roots) (slot : r.ordinal < rows.size) :
    ∃ earlier later st d u, before ++ roots = earlier ++ r::later ∧
      rows[r.ordinal]? = some d ∧ Installed defs st earlier ∧ u ∈ us ∧ BoundTerm rows st d r u := by
  induction h generalizing before with
  | done tail =>
    have len := congrArg List.length rest
    simp at len
    have := tail.after mem
    omega
  | decl src _ _ _ ih | defined src _ _ ih =>
    exact ih (by rw [Array.size_push,←List.drop_drop,rest]; rfl) (by simpa only [src] using history.source) mem
  | @bind past d ds x xs u us clear bound _ ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst r
      refine ⟨before,xs,past,d,u,rfl,?_,history,List.mem_cons_self,bound⟩
      have first := congrArg (fun ys => ys[0]?) rest
      simpa [bound.position,List.getElem?_drop] using first
    obtain ⟨pre,after,st,d',v,eq,slot,installed,present,valid⟩ :=
      ih (by rw [Array.size_push,←List.drop_drop,rest]; rfl)
        (history.definition clear bound.position) later
    exact ⟨pre,after,st,d',v,by simpa using eq,slot,installed,List.mem_cons_of_mem _ present,valid⟩

#print axioms derive_ok
#print axioms Readings.previous

theorem Readings.complete (h : Readings defs rows qs past ds roots us)
    (count : past.size + ds.length = rows.size) (history : Installed defs past before) :
    ∃ st bs rs vs ws, st.size = rows.size ∧ Installed defs st bs ∧
      before ++ roots = bs ++ rs ∧ us = vs ++ ws ∧ before.length + vs.length = bs.length ∧
      Replies rows st 0 qs rs ws := by
  induction h generalizing before with
  | done tail => exact ⟨_,_,_,[],_,count,history,rfl,rfl,rfl,tail⟩
  | decl src _ _ _ ih | defined src _ _ ih =>
    exact ih (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using count)
      (by simpa only [src] using history.source)
  | @bind past d ds r roots u us clear bound _ ih =>
    obtain ⟨st,bs,rs,vs,ws,endAt,installed,terms,flows,len,tail⟩ :=
      ih (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using count)
        (history.definition clear bound.position)
    refine ⟨st,bs,rs,u::vs,ws,endAt,installed,by simpa using terms,
      by rw [flows]; rfl,?_,tail⟩
    simp at len ⊢
    omega

theorem Replies.length (h : Replies rows past i qs roots us) : roots.length = qs.length := by
  induction h <;> simp_all

theorem Replies.entry (h : Replies rows past i qs roots us)
    {j : Nat} {q : Query} (pos : qs[j]? = some q) :
    ∃ r u, roots[j]? = some r ∧ us[j]? = some u ∧ r.ordinal = past.size+i+j ∧
      Realizes (scope rows past) q (q.selected r.actual) ∧
      Checked rows past (q.selected r.actual) r u := by
  induction h generalizing j with
  | done => contradiction
  | check slot matched verified _ ih =>
    cases j with
    | zero => cases pos; exact ⟨_,_,rfl,rfl,slot,matched,verified⟩
    | succ j =>
      obtain ⟨r,u,term,flow,indexed,ok⟩ := ih (j:=j) pos
      exact ⟨_,_,term,flow,by omega,ok⟩

variable {src dag : String}

structure Certificate (src dag : String) (s : Schedule)
    (roots : List Root) (us : List Flow) : Prop where
  parsed : Parsed src s
  graph : read s dag = some roots
  origin : Authenticated s dag roots
  checked : Replay s.definitions s.decls.toArray s.queries #[] s.decls roots us s.checks
  uses : ∀ u ∈ us, Usage.run u [] = some []

-- Source-only plans replay every declaration in the fixed prefix,
-- even when no chosen term depends on it.
theorem prefix_checked
    (ok : loop defs .extended rows [] ds [] #[] [] [] fuel = .ok ([],left)) :
    Readings defs rows [] #[] ds [] [] := by
  obtain ⟨_,tail,same,h⟩ := checked ok
  simp at same
  subst tail
  exact h.readings

theorem Readings.definitionAt {decls : List Entry} {rs vs} {t : Raw}
    (written : defs[i]? = some t) (lt : i < decls.length)
    (trace : Readings defs rows qs past ds rs vs)
    (rest : decls.drop past.size = ds) (history : Installed defs past [])
    (pos : past.size ≤ i) (first : ∀ r ∈ rs, i < r.ordinal) :
    ∃ d st, decls[i]? = some d ∧ Installed defs st [] ∧
      FixedAt rows st ⟨i,t,d.ty⟩ := by
  induction trace with
  | done =>
    have len := congrArg List.length rest
    simp at len
    omega
  | decl empty _ _ _ ih =>
    apply ih (by rw [Array.size_push,←List.drop_drop,rest]; rfl)
      (by simpa only [empty] using history.source) _ first
    rw [Array.size_push]
    exact Nat.lt_of_le_of_ne pos (by intro eq; rw [eq,written] at empty; contradiction)
  | @defined st d ds rs vs x defn checked _ ih =>
    by_cases atSlot : st.size = i
    · subst i
      cases Option.some.inj (defn.symm.trans written)
      have head := congrArg (fun xs => xs[0]?) rest
      exact ⟨d,st,by simpa [List.getElem?_drop] using head,history,checked⟩
    exact ih (by rw [Array.size_push,←List.drop_drop,rest]; rfl)
      (by simpa only [defn] using history.source)
      (by rw [Array.size_push]; omega) first
  | @bind _ _ _ r _ _ _ _ bound _ _ =>
    have := first r List.mem_cons_self
    have := bound.position
    omega

-- A declared constant is checked even if the graph never references
-- its name. Earlier bodies at that point come from the source alone.
theorem Readings.declared
    (done : Readings s.definitions s.decls.toArray s.queries #[] s.decls roots us)
    (parsed : Parsed src s) (order : roots.map Root.ordinal = s.slots) {t : Raw}
    (written : s.definitions[i]? = some t) :
    ∃ d past, s.decls[i]? = some d ∧ Installed s.definitions past [] ∧
      FixedAt s.decls.toArray past ⟨i,t,d.ty⟩ := by
  obtain ⟨lt,prior⟩ := parsed.prior written
  apply Readings.definitionAt written lt done (by simp) (by simp [Installed]) (by simp)
  intro r mem
  have live := List.mem_map_of_mem (f := Root.ordinal) mem
  rw [order,Schedule.slots] at live
  rcases List.mem_append.mp live with target|query
  · exact prior _ target
  obtain ⟨k,_,slot⟩ := List.mem_range'.mp query
  rw [slot]
  exact Nat.lt_of_lt_of_le lt (Nat.le_add_right ..)

theorem Certificate.declared (cert : Certificate src dag s roots us) {t : Raw}
    (written : s.definitions[i]? = some t) :
    ∃ d past, s.decls[i]? = some d ∧ Installed s.definitions past [] ∧
      FixedAt s.decls.toArray past ⟨i,t,d.ty⟩ :=
  cert.checked.readings.declared cert.parsed cert.origin.slots written

#print axioms Certificate.declared

-- An interpretation for a particular original binding under exactly
-- the preceding transparent definitions. Every earlier body is the
-- checked source value or the exact term at a submitted root.
theorem Certificate.binding (cert : Certificate src dag s roots us) {r : Root} (mem : r ∈ roots)
    (slot : r.ordinal < s.decls.length) :
    ∃ before later past, ∃ σ : Eliminators.Signature, ∃ d u, σ = scope s.decls.toArray past ∧
      past.size = r.ordinal ∧ roots = before ++ r::later ∧
      s.decls[r.ordinal]? = some d ∧
      (∀ i, σ.globals (i+3) = if i < r.ordinal then s.decls[i]?.map Entry.ty else none) ∧
      (∀ i t, σ.env.body (i+3) = some t ↔
        (i < past.size ∧ s.definitions[i]? = some t) ∨ ∃ x ∈ before, x.ordinal = i ∧ x.term = t) ∧
      FormedObject σ d.ty ∧ Has σ r.term d.ty u ∧ Usage.run u [] = some [] := by
  obtain ⟨earlier,later,past,d,u,order,slot,installed,present,proof⟩ :=
    cert.checked.readings.previous (before:=[]) (by simp) (by simp [Installed]) mem (by simpa using slot)
  refine ⟨earlier,later,past,scope s.decls.toArray past,d,u,rfl,proof.position.symm,order,by simpa using slot,?_,
    fun i t => installed i t,proof.formed,proof.derived.has,cert.uses _ present⟩
  intro i
  rw [proof.position,(scope_at ..).1, List.getElem?_toArray]

-- Each assertion is compulsory at the prefix where it was written.
-- The proof and goal both come from the source.
theorem Certificate.fixed (cert : Certificate src dag s roots us)
    {c : Check} (mem : c ∈ s.checks) :
    ∃ past, ∃ σ : Eliminators.Signature, ∃ u, σ = scope s.decls.toArray past ∧
      past.size = c.stop ∧
      (∀ i, σ.globals (i+3) = if i < c.stop then s.decls[i]?.map Entry.ty else none) ∧
      (∀ i t, σ.env.body (i+3) = some t ↔
        i < c.stop ∧ (s.definitions[i]? = some t ∨ ∃ r ∈ roots, r.ordinal = i ∧ r.term = t)) ∧
      FormedObject σ c.goal ∧ Has σ c.term c.goal u ∧ Usage.run u [] = some [] := by
  obtain ⟨earlier,later,st,order,installed,after,ok⟩ :=
    cert.checked.fixed c mem [] (by simp [Installed])
  obtain ⟨u,typed,closed⟩ := ok.proof
  refine ⟨st,scope s.decls.toArray st,u,rfl,ok.stop.symm,?_,?_,ok.formed,typed.has,closed⟩
  · intro i
    rw [ok.stop,(scope_at ..).1,List.getElem?_toArray]
  · intro i t
    rw [(scope_at ..).2]
    simp only [List.nil_append] at order
    rw [order]
    rw [installed]
    constructor
    · rintro (⟨lt,src⟩|⟨r,mem,pos,term⟩)
      · exact ⟨ok.stop.symm ▸ lt,.inl src⟩
      refine ⟨?_,.inr ⟨r,List.mem_append_left _ mem,pos,term⟩⟩
      have h := (installed i t).mpr (.inr ⟨r,mem,pos,term⟩)
      rw [ok.stop]
      by_cases outside : i < st.size
      · exact outside
      simp [Array.getElem?_eq_none (Nat.le_of_not_gt outside)] at h
    · rintro ⟨lt,src|⟨r,mem,pos,term⟩⟩
      · exact .inl ⟨ok.stop ▸ lt,src⟩
      rcases List.mem_append.mp mem with pre|post
      · exact .inr ⟨r,pre,pos,term⟩
      have := after r post
      omega

#print axioms Certificate.fixed

-- All queries use the same completed environment. Earlier answers
-- in this suffix contribute no declarations and no delta steps.
theorem Certificate.query (cert : Certificate src dag s roots us)
    {j : Nat} {q : Query} (pos : s.queries[j]? = some q) :
    ∃ r u, ∃ σ : Eliminators.Signature,
      roots[s.targets.length+j]? = some r ∧ us[s.targets.length+j]? = some u ∧
      r.ordinal = s.decls.length+j ∧
      (∀ i, σ.globals (i+3) = s.decls[i]?.map Entry.ty) ∧
      (∀ i t, σ.env.body (i+3) = some t ↔
        (i < s.decls.length ∧ s.definitions[i]? = some t) ∨
        ∃ x ∈ roots.take s.targets.length, x.ordinal = i ∧ x.term = t) ∧
      Realizes σ q r.actual ∧ FormedObject σ r.actual ∧
      Has σ r.term r.actual u ∧ Usage.run u [] = some [] := by
  obtain ⟨st,bs,rs,vs,ws,size,installed,terms,flows,width,tail⟩ :=
    cert.checked.readings.complete (before:=[]) (by simp) (by simp [Installed])
  simp only [List.nil_append,List.length_nil,Nat.zero_add,List.size_toArray] at terms width size
  have count := congrArg List.length cert.origin.slots
  simp [terms,Schedule.slots,tail.length] at count
  obtain ⟨r,u,term,flow,ord,matched,ok⟩ := tail.entry pos
  have atTerm : roots[s.targets.length+j]? = some r := by
    rw [terms,← count,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,term]
  have atFlow : us[s.targets.length+j]? = some u := by
    rw [flows,← count,← width,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,flow]
  have selected : q.selected r.actual = r.actual := by
    obtain ⟨r',pos',_,_,_,_,_,_,_,_,_,_,_,same,_⟩ := cert.origin.answer pos
    cases Option.some.inj (atTerm.symm.trans pos')
    unfold Query.selected
    split
    · rename_i plain
      cases op : q.arithmetic with
      | true => rfl
      | false => exact (same plain op).symm
    · rfl
  rw [selected] at matched ok
  refine ⟨r,u,scope s.decls.toArray st,atTerm,atFlow,by simpa [size] using ord,?_,?_,matched,
    ok.formed,ok.derived.has,cert.uses _ (List.mem_of_getElem? atFlow)⟩
  · intro i
    rw [(scope_at ..).1,size,List.getElem?_toArray]
    split
    · rfl
    · rw [List.getElem?_eq_none (by omega)]; rfl
  · rw [terms,←count,List.take_left]
    simpa only [Installed,size] using installed

#print axioms Certificate.query

-- The same submitted evidence checks the original ground statement,
-- with the same quantitative flow, before its operands were evaluated.
theorem Realizes.original {σ : Eliminators.Signature} {q : Query} {actual term : Raw} {u : Flow}
    (matched : Realizes σ q actual) (closed : q.arity = 0)
    (formed : FormedObject σ actual) (proof : Has σ term actual u) :
    FormedObject σ q.goal ∧ Eliminators.Forward σ.env q.goal actual ∧ Has σ term q.goal u := by
  rw [Realizes,if_pos closed] at matched
  split at matched
  · have step := matched.1.forward
    exact ⟨matched.2,step,.convert proof ⟨actual,.refl,step⟩⟩
  · subst actual
    exact ⟨formed,.refl,proof⟩

#print axioms Realizes.original

-- Formation checks every written application, even inside a partial
-- operand. At each edge the function's actual product supplies both
-- the operand's grade and the type at which it was checked.
def TypedOperands (σ : Eliminators.Signature) : Raw → Prop
  | .app f x =>
    (∃ q a b u v, Derives σ f (.pi q a b) u ∧ Derives σ x a v) ∧
    TypedOperands σ f ∧ TypedOperands σ x
  | _ => True

private theorem inferredOperands {σ : Eliminators.Signature} {t : Raw} {p : Eliminators.Spine}
    (hit : σ.infer t = some p) : TypedOperands σ t := by
  induction t generalizing p with
  | app f x hf hx =>
    rw [Eliminators.Signature.infer] at hit
    obtain ⟨⟨rest,args,u⟩,fn,step⟩ := Option.bind_eq_some_iff.mp hit
    simp only [Eliminators.Signature.view_strict,Eliminators.Signature.push,
      Eliminators.Signature.argument_strict] at step
    split at step <;> try contradiction
    obtain ⟨v,checked,_⟩ := Option.bind_eq_some_iff.mp step
    have head := inferred fn
    simp only [Eliminators.Spine.ty,Eliminators.instantiate] at head
    refine ⟨⟨_,_,_,_,_,head,LFRelative.derive checked⟩,hf fn,?_⟩
    by_cases lam : ∃ b, x = .lam b
    · obtain ⟨b,rfl⟩ := lam
      trivial
    rw [Eliminators.Signature.check.eq_2 _ _ _ _ (by simpa using lam)] at checked
    exact hx (Option.bind_eq_some_iff.mp checked).choose_spec.1
  | _ => trivial

theorem typedOperands {σ : Eliminators.Signature} {t : Raw}
    (ok : σ.formed t = some .object) : TypedOperands σ t := by
  cases t with
  | app f x =>
    simp [Eliminators.Signature.formed,Eliminators.Signature.shape,
      Option.bind_eq_some_iff] at ok
    obtain ⟨_,⟨⟨_,typed⟩,_⟩,_⟩ := ok
    rw [Eliminators.Signature.check.eq_2 _ _ _ _ (by simp)] at typed
    exact inferredOperands (Option.bind_eq_some_iff.mp typed).choose_spec.1
  | _ => trivial

private theorem derivedOperands {σ : Eliminators.Signature} {t a : Raw} {u : Flow}
    (typed : Derives σ t a u) (form : Object.supported t) : TypedOperands σ t := by
  induction typed with
  | app fn arg f x =>
    rw [Object.supported,Bool.and_eq_true] at form
    exact ⟨⟨_,_,_,_,_,fn,arg⟩,f form.1,x form.2⟩
  | convert _ _ ih => exact ih form
  | productArg => simp [Object.supported] at form
  | _ => trivial

theorem fixedOperands {σ : Eliminators.Signature} {t : Raw}
    (valid : FormedObject σ t) : TypedOperands σ t := by
  cases valid with
  | strict hit => exact typedOperands hit
  | application _ _ form _ _ _ _ typed => exact derivedOperands typed form

#print axioms fixedOperands

#print axioms typedOperands

theorem Certificate.query_operands (cert : Certificate src dag s roots us)
    {j : Nat} {q : Query} (pos : s.queries[j]? = some q) :
    ∃ r σ, roots[s.targets.length+j]? = some r ∧ Realizes σ q r.actual ∧
      TypedOperands σ r.actual := by
  obtain ⟨r,_,σ,term,_,_,_,_,matched,formed,_⟩ := cert.query pos
  exact ⟨r,σ,term,matched,fixedOperands formed⟩

#print axioms Certificate.query_operands

theorem accepted (ok : assess src dag = .ok left) :
    left ≤ allowance ∧ ∃ s roots us, Certificate src dag s roots us := by
  simp only [assess,bind,Except.bind,pure,Except.pure,throw] at ok
  split at ok <;> try contradiction
  rename_i s parsed
  split at ok <;> try contradiction
  rename_i rs found
  split at ok <;> try contradiction
  rename_i result hit
  obtain ⟨flows,endAt⟩ := result
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i paidAll
  cases ok
  obtain ⟨le,checked⟩ := derive_ok hit
  exact ⟨le,s,rs,flows,parseAny_iff.mp parsed,found,authenticated found,checked,by
    simpa [paid,List.all_eq_true] using paidAll⟩

#print axioms Certificate.binding
#print axioms accepted

-- The additional single-judgment case uses the same exact source,
-- graph and source signature, including all unused declarations.
structure Additive (src dag : String) (s : Source)
    (g : EventText.Subject.Graph) (u : Flow) : Prop where
  parsed : LFRelative.Parsed src s
  valid : ValidSource s
  decoded : LFRelative.read s dag = some g
  graph : LFRelative.Authenticated s dag g
  scope : InScope s.decls.length g.term
  mismatch : s.signature.check s.goal g.term true = none
  additive : usesAdditive g.term
  derivation : Derives s.signature g.term s.goal u
  usage : Usage.run u [] = some []

theorem Additive.typed {s : Source} {g : EventText.Subject.Graph} {u : Flow}
    (ok : Additive src dag s g u) : Has s.signature g.term g.goal u := by
  rw [ok.graph.goal]
  exact ok.derivation.has

theorem singleTerm_ok {a t : Raw} {u : Flow}
    (ok : singleTerm rows a t fuel = some (u,left)) :
    let σ := arrayPrefix rows rows.size
    left < fuel ∧ Derives σ t a u ∧
      (σ.check a t true = some u ∨ (σ.check a t true = none ∧ usesAdditive t)) := by
  obtain ⟨⟨⟨out,m⟩,attempt⟩,_,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,typed,less⟩ := attemptAt_ok attempt
  cases out with
  | some flow => cases done; exact ⟨less,LFRelative.derive typed,.inl typed⟩
  | none =>
    obtain ⟨⟨n,cost⟩,_,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,visible,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨_,lt,proof⟩,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨Nat.lt_trans lt (Nat.lt_trans cost less),proof,.inr ⟨typed,by simpa [guard] using visible⟩⟩

def Evidence (src dag : String) :=
  (∃ s g u, LFRelative.Certificate src dag s g u ∨ Additive src dag s g u) ∨
    (LFRelative.parse src = none ∧ ∃ s rs us, Certificate src dag s rs us)

theorem source_sound (ok : checkSource src dag = .ok left) : Evidence src dag := by
  cases parsed : LFRelative.parse src with
  | none =>
    rw [checkSource,parsed] at ok
    exact .inr ⟨parsed,(accepted ok).2⟩
  | some s =>
    rw [checkSource,parsed] at ok
    simp only [bind,Except.bind] at ok
    split at ok <;> try contradiction
    rename_i n ready
    split at ok <;> try contradiction
    rename_i result graph
    unfold checkGraphWith at graph
    simp only [List.size_toArray] at graph
    split at graph <;> try contradiction
    rename_i g decoded
    split at graph <;> try contradiction
    rename_i localRefs
    split at graph <;> try contradiction
    rename_i u rest checked
    split at graph <;> try contradiction
    rename_i usage
    have pass := singleTerm_ok checked
    simp only [List.size_toArray,Source.array_eq] at pass
    refine .inl ⟨s,g,u,?_⟩
    rcases pass with ⟨_,typed,strict|⟨miss,add⟩⟩
    · exact .inl ⟨LFRelative.parse_iff.mp parsed,validSource ready,decoded,
        LFRelative.authenticated decoded,inScope_iff.mp localRefs,strict,typed,usage⟩
    · exact .inr ⟨LFRelative.parse_iff.mp parsed,validSource ready,decoded,
        LFRelative.authenticated decoded,inScope_iff.mp localRefs,miss,add,typed,usage⟩

#print axioms Additive.typed
#print axioms singleTerm_ok

theorem file_sound {path raw : String} (ok : file path raw dag = .ok left) :
    ∃ code, Literate.source path raw = .ok code ∧ raw.utf8ByteSize = code.utf8ByteSize ∧
      Evidence code dag := by
  unfold file at ok
  cases h : Literate.source path raw with
  | error => rw [h] at ok; contradiction
  | ok code =>
    rw [h] at ok
    change (checkSource code dag).mapError Failure.message = .ok left at ok
    cases done : checkSource code dag with
    | error => rw [done] at ok; contradiction
    | ok n =>
      have valid : Evidence code dag := source_sound (src:=code) (dag:=dag) (left:=n) done
      refine ⟨code,rfl,?_,valid⟩
      exact (Literate.source_size h).symm

#print axioms source_sound
#print axioms file_sound
end No.LFRelative.Sequence
