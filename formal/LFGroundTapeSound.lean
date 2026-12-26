import LFGroundTape
import LFGroundRulesSound
import LFGroundPlantSound
import LFGroundOpenUsage
import LFGroundPump
import LFGroundComplete
import LFGroundCharged
import LFRelativeTapeSound
import LFRelativeLimits

/- Closed inputs keep their least-height trees. Open inputs add
   exact linear usage at the public height selected by the compiler.
   Every physical word is fixed by the decoded tree, including
   deactivated sites and the addition scratch space. -/
namespace No.LFRelative.Ground.Target
set_option autoImplicit false
open Explicit (Raw)
open Select (Pick)
variable {source path : String} (t : Target source path) {ws : List Nat}
    {p : Pick} {e : Raw}

theorem validSource : ValidSource t.s := LFRelative.validSource t.valid

theorem rank : Ranks t.rs t.level := levels_ok t.ranked

theorem determined {other file : String} (u : Target other file)
    (bytes : source = other) (same : t.s = u.s) :
    t.spec = u.spec ∧ t.rs = u.rs ∧ t.g = u.g ∧ t.level = u.level ∧ t.ss = u.ss := by
  have rows := t.extracted
  rw [same,u.extracted] at rows
  obtain ⟨kind,rest⟩ := Prod.mk.inj (Option.some.inj rows.symm)
  obtain ⟨rules,goal⟩ := Prod.mk.inj rest
  have hi := t.ranked
  rw [same,kind,rules,u.ranked] at hi
  have ranks := Option.some.inj hi.symm
  have table := t.planted
  rw [rules,ranks,goal,congrArg String.utf8ByteSize bytes,kind,u.planted] at table
  exact ⟨kind,rules,goal,ranks,Option.some.inj table.symm⟩

variable {a : Open.Spec}

theorem closed_facts (ok : t.closed) :
    Ground.extract t.s = some (t.rs,t.g) ∧ forest t.rs t.level t.g = some t.ss := by
  have origin := t.extracted
  have planted := t.planted
  unfold closed at ok
  rw [ok] at origin planted
  refine ⟨?_,planted⟩
  unfold problem at origin
  split at origin
  · rename_i _ _ hit
    cases origin
    exact hit
  · simp [Option.bind_eq_some_iff] at origin

theorem open_facts (ok : t.spec = some a) :
    Open.extract t.s = some a ∧ t.rs = Open.product a ∧ t.g = Open.key .one a.goal := by
  have origin := t.extracted
  rw [ok] at origin
  unfold problem at origin
  split at origin
  · cases origin
  simp [Option.bind_eq_some_iff] at origin
  obtain ⟨_,hit,rfl,rules,goal⟩ := origin
  exact ⟨hit,rules.symm,goal.symm⟩

theorem good : Good t.rs t.level t.g t.ss := by
  cases ok : t.spec with
  | none => exact forest_ok (t.closed_facts ok).2
  | some spec =>
    have planted := t.planted
    rw [ok] at planted
    rw [(t.open_facts ok).2.2]
    exact Open.plant_ok (p:=spec) planted

theorem closed_height (ok : t.closed) : height t.ss = t.level t.g :=
  forest_height (t.closed_facts ok).2

theorem open_height (ok : t.spec = some a) :
    Open.horizon a t.rs t.level ((source.utf8ByteSize+30)/31+2) = some (height t.ss) ∧
    height t.ss ≤ Open.bound t.rs a.locals.length := by
  have made := t.planted
  rw [ok,sites] at made
  exact ⟨(Open.planted made).1,(Open.planted made).2.1⟩

theorem closed_valid (ok : t.closed) :
    Select.Valid t.n t.ports p ↔ Select.Valid t.ss.length (layout t.ss) p := by
  unfold closed at ok
  rw [n,ports,ok]
  rfl

theorem open_valid (ok : t.spec = some a) :
    Select.Valid t.n t.ports p ↔
      Coherent t.ss p ∧ (Open.used a.cut t.ss p).Perm (List.range a.locals.length) := by
  rw [n,ports,ok]
  exact Open.open_valid_iff t.good

theorem closed_iff (ok : t.closed) :
    t.Claim e ↔ Derives t.rs t.g (t.level t.g) e := by
  unfold closed at ok
  rw [Claim,ok]

theorem open_iff (ok : t.spec = some a) :
    t.Claim e ↔ ∃ body uses, Open.Paid t.rs a.cut t.g (height t.ss) body uses ∧
      uses.Perm (List.range a.locals.length) ∧ Open.close a body = e := by
  rw [Claim,ok]

-- Before solving, the grammar establishes typing only. Acceptance
-- additionally requires the exact permutation of charged local uses.
theorem replay (ok : t.spec = some a) {h : Nat} {uses : List Nat}
    (paid : Open.Paid t.rs a.cut t.g h e uses) :
    ∃ u, t.s.signature.check t.s.goal (Open.close a e) = some u ∧
      (Usage.run u [] = some [] ↔ uses.Perm (List.range a.locals.length)) := by
  obtain ⟨source,rules,goal⟩ := t.open_facts ok
  rw [rules,goal] at paid
  exact Open.replay source paid

theorem possible : ∃ term u, t.s.signature.check t.s.goal term = some u := by
  obtain ⟨term,tree⟩ := (t.rank t.g (t.level t.g)).mpr ⟨t.good.positive,Nat.le_refl _⟩
  cases ok : t.spec with
  | none =>
    obtain ⟨u,checked,_⟩ := typed (t.closed_facts ok).1 tree
    exact ⟨term,u,checked⟩
  | some a =>
    obtain ⟨_,paid⟩ := Open.paid_of_derives a.cut tree
    obtain ⟨_,checked,_⟩ := t.replay ok paid
    exact ⟨_,_,checked⟩

theorem checked : Record.check t.tape ws = true ↔ Record.check t.block.plan ws = true :=
  Framed.checked (base:=5) (path:=path)
    ⟨t.tape,t.text,t.slots,t.gates,t.width,t.rendered,t.decoded⟩ t.built (by decide) t.size

theorem limits : t.tape.slots.length ≤ 4096 ∧ t.tape.gates.length ≤ 16384 ∧
    ∀ g ∈ t.tape.gates, ∀ i ∈ g.reads, i < t.block.plan.slots.length := by
  obtain ⟨_,_,_,_,slots,gates⟩ := TextRecord.decoded_layout t.decoded
  exact ⟨slots,gates,t.gates.symm ▸ (Select.limits t.built).2.2⟩

theorem admission : Compare.supported t.tape = true ∧ ProtectedSetup.Limits t.tape ∧
    GoldTrial.cap t.tape = 0 :=
  Select.admission t.built t.slots t.gates t.width (t.rendered ▸ t.decoded)

theorem decoded_pick (ok : Record.check t.tape ws = true) (term : t.read ws = some e) :
    ∃ p, Select.Valid t.n t.ports p ∧ t.instantiate p = some e ∧
      t.block.encode p = some ws := by
  obtain ⟨cells,ready,chosen⟩ := Option.bind_eq_some_iff.mp term
  obtain ⟨valid,words⟩ := Select.sound t.built ready (t.checked.mp ok)
  exact ⟨_,valid,chosen,words⟩

theorem complete (solution : Solution t e) :
    ∃ words, Record.check t.tape words = true ∧ t.read words = some e := by
  obtain ⟨p,valid,term⟩ := solution.picked
  obtain ⟨ws,_,_,ready,checked,same⟩ := Select.complete t.built valid
  exact ⟨ws,t.checked.mpr checked,by simp [read,ready,same,term]⟩

theorem solution_iff : Solution t e ↔ t.Claim e := by
  refine ⟨Solution.derived,fun claim => ?_⟩
  cases ok : t.spec with
  | none =>
    have tree := (t.closed_iff ok).mp claim
    have typed := typed (t.closed_facts ok).1 tree
    rw [← t.closed_height ok] at tree
    obtain ⟨p,valid,hit⟩ := complete_pick t.good t.rank tree
    exact ⟨⟨p,(t.closed_valid ok).mpr valid,by rw [instantiate,ok]; exact hit⟩,claim,typed⟩
  | some a =>
    obtain ⟨body,uses,paid,perm,rfl⟩ := (t.open_iff ok).mp claim
    obtain ⟨p,coh,built,charge⟩ := Open.realize_paid t.good t.rank paid
    obtain ⟨u,checked,usage⟩ := t.replay ok paid
    have valid := (t.open_valid ok).mpr ⟨coh,charge.symm.trans perm⟩
    exact ⟨⟨p,valid,by simp [instantiate,ok,built.decode t.good]⟩,
      claim,u,checked,usage.mpr perm⟩

theorem inhabited (closed : t.closed) : ∃ ws, Record.check t.tape ws = true := by
  obtain ⟨_,tree⟩ := (t.rank t.g (t.level t.g)).mpr ⟨t.good.positive,Nat.le_refl _⟩
  obtain ⟨ws,accepted,_⟩ := t.complete (t.solution_iff.mpr ((t.closed_iff closed).mpr tree))
  exact ⟨ws,accepted⟩

theorem derivation (solution : Solution t e) :
    ∃ u, LFRelative.Derives t.s.signature e t.s.goal u ∧ Usage.run u [] = some [] := by
  obtain ⟨u,checked,usage⟩ := solution.checked
  exact ⟨u,derive checked,usage⟩

theorem selected (valid : Select.Valid t.n t.ports p) :
    ∃ term, t.instantiate p = some term ∧ t.invert term = some p ∧ t.Claim term := by
  cases ok : t.spec with
  | none =>
    obtain ⟨term,hit,inv,tree⟩ := Ground.valid t.good ((t.closed_valid ok).mp valid)
    rw [t.closed_height ok] at tree
    exact ⟨term,by rw [instantiate,ok]; exact hit,by rw [invert,ok]; exact inv,
      (t.closed_iff ok).mpr tree⟩
  | some a =>
    obtain ⟨coh,perm⟩ := (t.open_valid ok).mp valid
    obtain ⟨body,built,tree⟩ := Ground.realized t.good coh
    obtain ⟨uses,paid,charge⟩ := Open.charged t.good t.rank coh built a.cut
    exact ⟨Open.close a body,by simp [instantiate,ok,built.decode t.good],
      by simp [invert,ok,Open.unclose_close a tree,built.encode t.good coh],
      (t.open_iff ok).mpr ⟨body,uses,paid,charge.trans perm,rfl⟩⟩

theorem realize (valid : Select.Valid t.n t.ports p) :
    ∃ term, t.instantiate p = some term ∧ Solution t term := by
  obtain ⟨term,hit,_,claim⟩ := t.selected valid
  exact ⟨term,hit,t.solution_iff.mpr claim⟩

theorem extract (ok : Record.check t.tape ws = true) :
    ∃ term, t.read ws = some term ∧ Solution t term := by
  have before := t.checked.mp ok
  obtain ⟨_,bind,fit,_⟩ := Record.check_iff.mp before
  have ready := Record.prepare_iff.mpr (And.intro bind fit)
  obtain ⟨valid,_⟩ := Select.sound t.built ready before
  obtain ⟨e,picked,typed⟩ := t.realize valid
  exact ⟨e,by simp [read,ready,picked],typed⟩

theorem sound (ok : Record.check t.tape ws = true) : ∃ term, Solution t term := by
  obtain ⟨e,_,solution⟩ := t.extract ok
  exact ⟨e,solution⟩

theorem represented :
    (∃ ws, Record.check t.tape ws = true ∧ t.read ws = some e) ↔
      t.Claim e := by
  constructor
  · rintro ⟨ws,ok,pick⟩
    obtain ⟨_,same,sol⟩ := t.extract ok
    cases Option.some.inj (pick.symm.trans same)
    exact sol.derived
  · exact fun tree => t.complete (t.solution_iff.mpr tree)

theorem canonical (ok : Record.check t.tape ws = true) (term : t.read ws = some e) :
    (t.invert e).bind t.block.encode = some ws := by
  obtain ⟨p,allowed,shown,words⟩ := t.decoded_pick ok term
  obtain ⟨_,pick,encoded,_⟩ := t.selected allowed
  cases Option.some.inj (shown.symm.trans pick)
  rw [encoded,Option.bind_some,words]

theorem unique_words {other : List Nat}
    (ok : Record.check t.tape ws = true) (term : t.read ws = some e)
    (ok' : Record.check t.tape other = true) (term' : t.read other = some e) :
    ws = other :=
  Option.some.inj ((t.canonical ok term).symm.trans (t.canonical ok' term'))

theorem exact_words :
    Record.check t.tape ws = true ∧ t.read ws = some e ↔
      t.Claim e ∧ (t.invert e).bind t.block.encode = some ws := by
  constructor
  · rintro ⟨ok,read⟩
    exact ⟨t.represented.mp ⟨ws,ok,read⟩,t.canonical ok read⟩
  · rintro ⟨tree,words⟩
    obtain ⟨_,ok,read⟩ := t.represented.mpr tree
    cases Option.some.inj (words.symm.trans (t.canonical ok read))
    exact ⟨ok,read⟩

-- A loose rank alone ignores multiplicities. With open inputs the
-- feasibility condition is that all charges fit, exactly once.
theorem feasible (ok : t.spec = some a) :
    (∃ ws, Record.check t.tape ws = true) ↔
      ∃ body uses, Open.Paid t.rs a.cut t.g (height t.ss) body uses ∧
        uses.Perm (List.range a.locals.length) := by
  constructor
  · rintro ⟨ws,accepted⟩
    obtain ⟨_,sol⟩ := t.sound accepted
    obtain ⟨body,uses,paid,perm,_⟩ := (t.open_iff ok).mp sol.derived
    exact ⟨body,uses,paid,perm⟩
  · rintro ⟨body,uses,paid,perm⟩
    obtain ⟨ws,accepted,_⟩ :=
      t.represented.mpr ((t.open_iff ok).mpr ⟨body,uses,paid,perm,rfl⟩)
    exact ⟨ws,accepted⟩

-- If the whole finite height bound fit, existence is independent of
-- the original tree's depth. Exact readback still uses the public table.
theorem full_iff (ok : t.spec = some a)
    (enough : Open.bound t.rs a.locals.length ≤ height t.ss) :
    (∃ ws, Record.check t.tape ws = true) ↔
      ∃ d body uses, Open.Paid t.rs a.cut t.g d body uses ∧
        uses.Perm (List.range a.locals.length) :=
  (t.feasible ok).trans (Open.pump_iff enough).symm

-- State both results directly on source-level calls. At a chosen
-- height, every covered caller is recovered exactly. At the full
-- height, a deeper caller need only have some feasible replacement.
theorem represented_calls (ok : t.spec = some a) :
    (∃ ws, Record.check t.tape ws = true ∧ t.read ws = some e) ↔
      ∃ body, Open.SourceCall t.s a body ∧ Open.callHeight body ≤ height t.ss ∧
        EventText.closeLams a.locals.length body = e := by
  obtain ⟨source,rules,goal⟩ := t.open_facts ok
  rw [t.represented,t.open_iff ok,rules,goal]
  constructor
  · rintro ⟨raw,xs,paid,perm,rfl⟩
    have sourceCall := (Open.source_iff source).mpr ⟨raw,xs,paid,perm,rfl⟩
    exact ⟨_,sourceCall.1,sourceCall.2,rfl⟩
  · rintro ⟨body,call,room,rfl⟩
    obtain ⟨raw,xs,paid,perm,rfl⟩ := (Open.source_iff source).mp ⟨call,room⟩
    exact ⟨raw,xs,paid,perm,rfl⟩

theorem full_calls (ok : t.spec = some a)
    (enough : Open.bound t.rs a.locals.length ≤ height t.ss) :
    (∃ ws, Record.check t.tape ws = true) ↔ ∃ body, Open.SourceCall t.s a body := by
  obtain ⟨source,rules,goal⟩ := t.open_facts ok
  rw [t.full_iff ok enough,rules,goal]
  constructor
  · rintro ⟨h,raw,xs,paid,perm⟩
    exact ⟨_,((Open.source_iff source).mpr ⟨raw,xs,paid,perm,rfl⟩).1⟩
  · rintro ⟨body,call⟩
    obtain ⟨raw,xs,paid,perm,_⟩ := (Open.source_iff source).mp ⟨call,Nat.le_refl _⟩
    exact ⟨_,raw,xs,paid,perm⟩

#print axioms represented_calls
#print axioms full_calls
#print axioms validSource
#print axioms determined
#print axioms closed_facts
#print axioms open_facts
#print axioms closed_height
#print axioms open_height
#print axioms closed_valid
#print axioms open_valid
#print axioms closed_iff
#print axioms open_iff
#print axioms replay
#print axioms selected
#print axioms feasible
#print axioms full_iff
#print axioms rank
#print axioms good
#print axioms possible
#print axioms checked
#print axioms limits
#print axioms admission
#print axioms decoded_pick
#print axioms complete
#print axioms solution_iff
#print axioms inhabited
#print axioms derivation
#print axioms realize
#print axioms extract
#print axioms sound
#print axioms represented
#print axioms canonical
#print axioms unique_words
#print axioms exact_words
end No.LFRelative.Ground.Target
