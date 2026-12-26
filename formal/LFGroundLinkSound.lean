import LFGroundLink
import LFGroundTapeSound
import LFRelativeReadbackSound
import LFRelativeSolveSound

namespace No.LFRelative.Ground
set_option autoImplicit false

namespace Counts

private theorem checked {n : Nat} {ps : ExactCover.Ports} {js : List Nat}
    (hit : accepts n ps js) : Select.Valid n [ps] ⟨0,js⟩ := by
  obtain ⟨inside,actual⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨rows,found⟩ := Option.isSome_iff_exists.mp actual
  obtain ⟨cover,eq⟩ := ExactCover.Dispatch.assign_ok found
  have room : ∀ p ∈ ps, ∀ row ∈ p, ∀ i ∈ row, i < n := by
    simpa [ExactCover.inside,List.all_eq_true] using inside
  obtain ⟨rs,sel,used⟩ := ExactCover.recover_ok room cover
  exact ⟨ps,rs,rfl,eq ▸ sel,used⟩

variable {n fuel : Nat} {l : Select.Layout} {p : Select.Pick}

theorem localShortage_sound {ps : ExactCover.Ports} {start : Option Nat}
    (blocked : localShortage n ps start) : ¬ ∃ p, Select.Valid n [ps] p := by
  obtain _|i := start
  · contradiction
  have test : ExactCover.obstructed n ps (Std.HashSet.ofList (List.range' i (n-i))) := blocked
  rintro ⟨⟨j,js⟩,ports,rs,atPort,selected,used⟩
  cases j <;> simp at atPort
  subst ports
  exact ExactCover.obstructed_sound test ⟨js,rs,selected,used⟩

-- No viable table loses fuel or changes its choice. This holds even
-- for a caller too low on fuel to finish the count pass.
theorem solve_viable {ps : ExactCover.Ports} (possible : ∃ p, Select.Valid n [ps] p) :
    solve n [ps] fuel =
      let (guess,left) := attempt n ps fuel
      match guess with
      | some js =>
        if accepts n ps js then .found ⟨0,js⟩ else ExactCover.Dispatch.solve n [ps] left
      | none => ExactCover.Dispatch.solve n [ps] left := by
  simp only [solve,attempt]
  rw [if_neg (fun h => localShortage_sound h possible)]
  split <;> simp_all only

theorem sound (hit : solve n l fuel = .found p) : Select.Valid n l p := by
  unfold solve at hit
  split at hit
  · dsimp only at hit
    split at hit
    · contradiction
    split at hit
    · split at hit
      · cases hit
        exact checked (by assumption)
      · exact ExactCover.Dispatch.sound hit
    · exact ExactCover.Dispatch.sound hit
  · exact ExactCover.Dispatch.sound hit

theorem absent (hit : solve n l fuel = .absent) :
    ¬ ∃ p, Select.Valid n l p := by
  unfold solve at hit
  split at hit
  · dsimp only at hit
    split at hit
    · exact localShortage_sound (by assumption)
    split at hit
    · split at hit
      · contradiction
      · exact ExactCover.Dispatch.absent hit
    · exact ExactCover.Dispatch.absent hit
  · exact ExactCover.Dispatch.absent hit

#print axioms localShortage_sound
#print axioms solve_viable
#print axioms sound
#print axioms absent
end Counts

namespace First
open Std (HashSet)
variable {ss : Table} {seen : HashSet Nat} {i j : Nat}
  {rs : List Rule} {level : Heights} {g : Nat}

private theorem pushed (kids : List Nat) (seen : HashSet Nat) :
    j ∈ kids.foldl (fun acc k => acc.insert k) seen ↔ j ∈ seen ∨ j ∈ kids := by
  induction kids generalizing seen with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons,ih,HashSet.mem_insert,beq_iff_eq,List.mem_cons]
    grind

private def Requests (ss : Table) (seen : HashSet Nat) (i j : Nat) :=
  i ∈ seen ∧ ∃ s a, ss[i]? = some s ∧ s.arms.head? = some a ∧ j ∈ a.kids

private def PrefixOK (ss : Table) (i : Nat) (seen : HashSet Nat) :=
  ∀ j, j ∈ seen ↔ j = 0 ∨ ∃ k < i, Requests ss seen k j

private theorem step_iff {s : Site} (slot : ss[i]? = some s) :
    j ∈ step seen i s ↔ j ∈ seen ∨ Requests ss seen i j := by
  unfold step
  simp [Requests,slot]
  split <;> cases s.arms <;> simp_all [pushed]

private theorem forward (ok : Good rs level g ss) (req : Requests ss seen i j) :
    ∃ child, ss[j]? = some child ∧ i < j ∧ child.parent = i := by
  obtain ⟨_,_,_,slot,first,used⟩ := req
  obtain ⟨c,hit,ord,par,_⟩ := ok.child slot (List.mem_of_mem_head? first) used
  exact ⟨c,hit,ord,par⟩

-- Everything that enters the active set now is strictly later.
-- In particular, processing a child cannot revise its parent.
private theorem next (ok : Good rs level g ss) {s : Site} (slot : ss[i]? = some s)
    (inv : PrefixOK ss i seen) : PrefixOK ss (i+1) (step seen i s) := by
  intro j
  have stable (k : Nat) (le : k ≤ i) :
      Requests ss (step seen i s) k j ↔ Requests ss seen k j := by
    unfold Requests
    rw [step_iff slot]
    apply and_congr_left'
    exact or_iff_left_of_imp fun h => by
      obtain ⟨_,_,lt,_⟩ := forward ok h
      omega
  rw [step_iff slot,inv j]
  constructor
  · rintro (old|new)
    · exact old.imp_right fun ⟨k,lt,r⟩ => ⟨k,by omega,(stable k (by omega)).mpr r⟩
    · exact .inr ⟨i,Nat.lt_succ_self _,(stable i (Nat.le_refl _)).mpr new⟩
  · rintro (rfl|⟨k,lt,r⟩)
    · exact .inl (.inl rfl)
    · have prior := (stable k (by omega)).mp r
      by_cases equal : k = i
      · exact .inr (equal ▸ prior)
      · exact .inl (.inr ⟨k,by omega,prior⟩)

private theorem visited (ok : Good rs level g ss) (rest : Table)
    (suffix : ss.drop i = rest) (bounds : i ≤ ss.length) (inv : PrefixOK ss i seen) :
    PrefixOK ss ss.length (visit rest i seen) := by
  induction rest generalizing i seen with
  | nil =>
    have len := congrArg List.length suffix
    rw [List.length_drop,List.length_nil] at len
    rw [visit,← show i = ss.length by omega]
    exact inv
  | cons s rest ih =>
    have slot : ss[i]? = some s := by
      simpa [suffix] using (List.getElem?_drop (xs:=ss) (i:=i) (j:=0)).symm
    have lt := (List.getElem?_eq_some_iff.mp slot).choose
    apply ih _ lt (next ok slot inv)
    rw [List.drop_eq_getElem_cons lt] at suffix
    exact (List.cons.inj suffix).2

private theorem finalSet (ok : Good rs level g ss) :
    PrefixOK ss ss.length (active ss) := by
  exact visited ok ss rfl (Nat.zero_le _) fun j => by
    simp [HashSet.mem_insert]
    exact eq_comm

private theorem digit {s : Site} (slot : ss[i]? = some s) :
    (first ss).choices[i+1]? = some (if i ∈ active ss then 1 else 0) := by
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  simp [first,lt]

theorem chosen {s : Site} (slot : ss[i]? = some s) (a : Arm) :
    decision ss (first ss) i = some a ↔ i ∈ active ss ∧ s.arms.head? = some a := by
  rw [decision_some]
  simp [slot,digit slot,List.head?_eq_getElem?]
  split <;> simp_all

theorem coherent (ok : Good rs level g ss) : Coherent ss (first ss) := by
  have valid (j : Nat) (s : Site) (slot : ss[j]? = some s) :
      (decision ss (first ss) j).isSome ↔ j ∈ active ss := by
    rw [Option.isSome_iff_exists]
    simp only [chosen slot]
    cases h : s.arms with
    | nil => exact False.elim (ok.live slot h)
    | cons => simp
  obtain ⟨s,root,_⟩ := ok.root
  refine ⟨rfl,rfl,by simp [first],?_,(valid 0 s root).mpr ((finalSet ok 0).mpr (.inl rfl)),?_⟩
  · intro j t slot
    refine ⟨_,digit slot,?_⟩
    have := List.length_pos_iff.mpr (ok.live slot)
    split <;> omega
  · intro j t slot nz
    rw [valid j t slot,finalSet ok j,or_iff_right nz]
    constructor
    · rintro ⟨k,lt,req⟩
      obtain ⟨_,same,_,eq⟩ := forward ok req
      cases Option.some.inj (same.symm.trans slot)
      obtain ⟨mem,_,a,head,sel,used⟩ := req
      rw [eq]
      exact ⟨a,(chosen head a).mpr ⟨mem,sel⟩,used⟩
    · rintro ⟨a,sel,used⟩
      obtain ⟨u,_,head,_⟩ := decision_some.mp sel
      obtain ⟨mem,yes⟩ := (chosen head a).mp sel
      exact ⟨_,(List.getElem?_eq_some_iff.mp head).choose,mem,u,a,head,yes,used⟩

end First

theorem first_valid {ss : Table} {rs : List Rule} {level : Heights} {g : Nat}
    (ok : Good rs level g ss) : Select.Valid ss.length (layout ss) (first ss) :=
  (valid_iff ok).mpr (First.coherent ok)

#print axioms First.chosen
#print axioms first_valid

namespace Target
variable {source path dag plan record full out : String} (t : Target source path)
  {ws words : List Nat}

theorem inputs_iff : t.inputs dag = some ws ↔
    Record.check t.tape ws = true ∧ verify t.code dag = true ∧
    ∃ g, LFRelative.read t.s dag = some g ∧ t.read ws = some g.term := by
  simp only [inputs,Option.bind_eq_bind,Option.bind_eq_some_iff,plainGraph_iff t.parsed t.valid,
    guard,pure,Option.some.injEq]
  constructor
  · rintro ⟨g,⟨yes,graph,_⟩,_,_,_,ok,_,term,rfl⟩
    exact ⟨by simpa using ok,yes,g,graph,by simpa using term⟩
  · rintro ⟨ok,yes,g,graph,term⟩
    obtain ⟨_,same,sol⟩ := t.extract ok
    cases Option.some.inj (same.symm.trans term)
    obtain ⟨_,strict,_⟩ := sol.checked
    have tags := no_term_binders graph (Eliminators.Signature.check_plain strict)
    exact ⟨g,⟨yes,graph,tags⟩,ws,Option.bind_eq_some_iff.mp (t.canonical ok term),
      (),by simp [ok],(),by simp [term],rfl⟩

theorem record_iff : t.record dag = some full ↔
    ∃ ws, full = Compare.words ws ++ "\n" ∧ t.inputs dag = some ws := by
  rw [record,Option.map_eq_some_iff]
  exact exists_congr fun _ => and_comm.trans (and_congr_left' eq_comm)

theorem graph_record (ok : t.record dag = some full) :
    t.link t.text full (some dag) = true := by
  obtain ⟨words,rfl,hit⟩ := t.record_iff.mp ok
  have fixed := GoldValues.record t.decoded (t.inputs_iff.mp hit).1
  unfold GoldValues.render at fixed
  simp [link,fixed,hit]

theorem link_iff :
    t.link plan record none = true ↔
      plan = t.text ∧ ∃ words, Boundary.record t.tape record = some words ∧
        Record.check t.tape words = true := by
  simp [link,Option.any_eq_true]

theorem attributed :
    t.link plan record (some dag) = true ↔
      plan = t.text ∧ ∃ ws, Boundary.record t.tape record = some ws ∧
        Record.check t.tape ws = true ∧ verify t.code dag = true ∧
        ∃ g, LFRelative.read t.s dag = some g ∧ t.read ws = some g.term := by
  simp only [link,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,inputs_iff]

theorem linked (ok : t.link plan record (some dag) = true) : t.link plan record none = true := by
  obtain ⟨eq,ws,read,checked,_⟩ := t.attributed.mp ok
  exact t.link_iff.mpr ⟨eq,ws,read,checked⟩

theorem exact_record (hit : t.record dag = some full) :
    ∃ g xs, LFRelative.read t.s dag = some g ∧ full = Compare.words xs ++ "\n" ∧
      Record.check t.tape xs = true ∧ t.read xs = some g.term ∧ Solution t g.term ∧
      verify t.code dag = true := by
  obtain ⟨xs,eq,inputs⟩ := t.record_iff.mp hit
  obtain ⟨pass,valid,g,graph,term⟩ := t.inputs_iff.mp inputs
  obtain ⟨_,actual,solution⟩ := t.extract pass
  cases Option.some.inj (term.symm.trans actual)
  exact ⟨g,xs,graph,eq,pass,term,solution,valid⟩

theorem opened (hit : t.record dag = some full) :
    ∃ g, LFRelative.read t.s dag = some g ∧ Solution t g.term ∧ verify t.code dag = true := by
  obtain ⟨g,_,graph,_,_,_,typed,valid⟩ := t.exact_record hit
  exact ⟨g,graph,typed,valid⟩

theorem produced (hit : t.record dag = some full) :
    ∃ xs, full = Compare.words xs ++ "\n" ∧ Record.check t.tape xs = true := by
  obtain ⟨_,xs,_,eq,ok,_⟩ := t.exact_record hit
  exact ⟨xs,eq,ok⟩

theorem graph_iff :
    (∃ full, t.record dag = some full) ↔
      verify t.code dag = true ∧ ∃ g, LFRelative.read t.s dag = some g ∧ Solution t g.term := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨g,graph,typed,yes⟩ := t.opened hit
    exact ⟨yes,g,graph,typed⟩
  · rintro ⟨yes,g,graph,typed⟩
    obtain ⟨ws,pass,term⟩ := t.complete typed
    exact ⟨_,t.record_iff.mpr ⟨ws,rfl,t.inputs_iff.mpr ⟨pass,yes,g,graph,term⟩⟩⟩

variable {fuel : Nat}

theorem choose_closed (closed : t.closed) :
    t.choose fuel = .found (first t.ss) := by
  simp [choose,show t.spec = none from closed]

theorem choose_open (opened : ¬ t.closed) :
    t.choose fuel = Counts.solve t.n t.ports fuel :=
  if_neg (fun h => opened (Option.isNone_iff_eq_none.mp h))

-- Only closed callers can use every first arm without checking
-- additional linear addresses. Their choice remains independent of fuel.
theorem closed_solved (closed : t.closed) (fuel : Nat) :
    ∃ ws, t.solve fuel = .ok ws ∧ t.block.encode (first t.ss) = some ws := by
  have valid := (t.closed_valid closed).mpr (first_valid t.good)
  obtain ⟨ws,_,encoded,_⟩ := Select.complete t.built valid
  exact ⟨ws,ExactCover.Result.encoded.mpr ⟨_,t.choose_closed closed,encoded⟩,encoded⟩

theorem solved_some (closed : t.closed) : ∃ words, t.solve = .ok words := by
  obtain ⟨ws,hit,_⟩ := t.closed_solved closed allowance
  exact ⟨ws,hit⟩

private theorem legal {p : Select.Pick} (found : t.choose fuel = .found p) :
    Select.Valid t.n t.ports p := by
  by_cases closed : t.closed
  · rw [t.choose_closed closed] at found
    cases found
    exact (t.closed_valid closed).mpr (first_valid t.good)
  · rw [t.choose_open closed] at found
    exact Counts.sound found

theorem chosen (hit : t.solve fuel = .ok words) :
    ∃ p, t.choose fuel = .found p ∧ Select.Valid t.n t.ports p ∧
      t.block.encode p = some words := by
  obtain ⟨p,found,encoded⟩ := ExactCover.Result.encoded.mp hit
  exact ⟨p,found,t.legal found,encoded⟩

theorem solved (hit : t.solve fuel = .ok words) : Record.check t.tape words = true := by
  obtain ⟨_,_,valid,enc⟩ := t.chosen hit
  obtain ⟨_,_,checked,_⟩ := (Select.exact_iff t.built).mpr ⟨valid,enc⟩
  exact t.checked.mpr checked

theorem solved_caller (hit : t.solve fuel = .ok words) :
    ∃ p e, t.choose fuel = .found p ∧ t.instantiate p = some e ∧
      t.read words = some e ∧ Solution t e := by
  obtain ⟨p,picked,valid,enc⟩ := t.chosen hit
  obtain ⟨_,ready,_,decoded⟩ := (Select.exact_iff t.built).mpr ⟨valid,enc⟩
  obtain ⟨e,built,solution⟩ := t.realize valid
  exact ⟨p,e,picked,built,by simp [read,ready,decoded,built],solution⟩

-- A successful choice fixes both the active sites and the use
-- of each binder, even if its spelling also occurs under erasure.
theorem open_caller {a : Open.Spec} (opened : t.spec = some a)
    (hit : t.solve fuel = .ok words) :
    ∃ p e, t.choose fuel = .found p ∧ Coherent t.ss p ∧
      (Open.used a.cut t.ss p).Perm (List.range a.locals.length) ∧
      t.instantiate p = some e ∧ t.read words = some e ∧ Solution t e := by
  obtain ⟨p,e,picked,caller⟩ := t.solved_caller hit
  obtain ⟨active,used⟩ := (t.open_valid opened).mp (t.legal picked)
  exact ⟨p,e,picked,active,used,caller⟩

theorem failed_iff {why : SolveFailure} :
    t.solve fuel = .error why ↔
      t.choose fuel = match why with | .absent => .absent | .exhausted => .exhausted := by
  cases hit : t.choose fuel with
  | found p =>
    obtain ⟨_,_,encoded,_⟩ := Select.complete t.built (t.legal hit)
    cases why <;> simp [solve,hit,ExactCover.Result.encode,encoded]
  | exhausted | absent => cases why <;> simp [solve,hit,ExactCover.Result.encode]

theorem exhausted_iff : t.solve fuel = .error .exhausted ↔
    ¬ t.closed ∧ t.choose fuel = .exhausted := by
  rw [t.failed_iff]
  refine ⟨fun hit => ⟨?_,hit⟩, fun h => h.2⟩
  intro closed
  rw [t.choose_closed closed] at hit
  contradiction

-- Completed search rules out only callers represented by this tape.
theorem absent (hit : t.solve fuel = .error .absent) :
    ¬ ∃ ws, Record.check t.tape ws = true := by
  intro yes
  obtain ⟨ws,ok⟩ := yes
  obtain ⟨_,term,_⟩ := t.extract ok
  obtain ⟨p,valid,_⟩ := t.decoded_pick ok term
  have choose : t.choose fuel = .absent := t.failed_iff.mp hit
  by_cases closed : t.closed
  · rw [t.choose_closed closed] at choose
    contradiction
  · rw [t.choose_open closed] at choose
    exact Counts.absent choose ⟨p,valid⟩

theorem no_graph (hit : t.solve fuel = .error .absent) (dag : String) :
    t.record dag = none := by
  cases out : t.record dag with
  | none => rfl
  | some text =>
    obtain ⟨xs,_,ok⟩ := t.produced out
    exact (t.absent hit ⟨xs,ok⟩).elim

theorem decided (done : t.solve fuel ≠ .error .exhausted) :
    (∃ ws, t.solve fuel = .ok ws) ↔ ∃ e, Solution t e := by
  constructor
  · rintro ⟨ws,hit⟩
    obtain ⟨e,_,sol⟩ := t.extract (t.solved hit)
    exact ⟨e,sol⟩
  · rintro ⟨e,sol⟩
    cases result : t.solve fuel with
    | ok ws => exact ⟨ws,rfl⟩
    | error why =>
      cases why with
      | absent =>
        obtain ⟨_,pass,_⟩ := t.complete sol
        exact (t.absent result ⟨_,pass⟩).elim
      | exhausted => contradiction

theorem printed (hit : t.solve fuel = .ok words) :
    Boundary.record t.tape (GoldValues.render words) = some words ∧
    GoldWriterInput.parse t.text.toUTF8 (GoldValues.encode words) = .ok (t.text,words) :=
  GoldValues.printed t.decoded (t.solved hit)

theorem solved_link (hit : t.solve fuel = .ok words) :
    t.link t.text (GoldValues.render words) none = true := by
  simp [link,(t.printed hit).1,t.solved hit]

-- Another accepted graph must still encode this particular term.
theorem solved_graph (hit : t.solve fuel = .ok words) (dag : String) :
    t.link t.text (GoldValues.render words) (some dag) = true ↔
      verify t.code dag = true ∧
        ∃ g, LFRelative.read t.s dag = some g ∧ t.read words = some g.term := by
  rw [t.attributed]
  simp [(t.printed hit).1,t.solved hit]

theorem render_checked (hit : t.render words = some out) :
    Record.check t.tape words = true := by
  unfold render at hit
  split at hit <;> first | assumption | contradiction

theorem renderedCaller (hit : t.render words = some out) :
    ∃ e, t.read words = some e ∧ Solution t e ∧
      Readback.readProof t.s out = some e ∧ out.utf8ByteSize ≤ 262144 ∧ Readback.Sized t.s out := by
  have checked := t.render_checked hit
  obtain ⟨e,read,solution⟩ := t.extract checked
  rw [render,if_pos checked,display,read,Option.bind_some] at hit
  exact ⟨e,read,solution,Readback.read_render t.parsed hit⟩

-- All private selector and scratch cells are determined by the printed
-- caller for this public tape, even when two operands have the same type.
theorem same_words {other : List Nat} (left : t.render words = some out)
    (right : t.render other = some out) : words = other := by
  obtain ⟨a,ra,_,pa,_⟩ := t.renderedCaller left
  obtain ⟨b,rb,_,pb,_⟩ := t.renderedCaller right
  cases Option.some.inj (pa.symm.trans pb)
  exact t.unique_words (t.render_checked left) ra (t.render_checked right) rb

-- A submitted graph must pass the source-authenticated reader, and
-- must open to the same caller as the text, to project to these words.
theorem rendered_graph {dag : String} (hit : t.render words = some out) :
    t.inputs dag = some words ↔
      verify t.code dag = true ∧ ∃ g, LFRelative.read t.s dag = some g ∧
        Readback.readProof t.s out = some g.term := by
  obtain ⟨_,read,_,printed,_⟩ := t.renderedCaller hit
  rw [inputs_iff,and_iff_right (t.render_checked hit),printed,read]

#print axioms inputs_iff
#print axioms record_iff
#print axioms graph_record
#print axioms link_iff
#print axioms attributed
#print axioms linked
#print axioms exact_record
#print axioms opened
#print axioms produced
#print axioms graph_iff
#print axioms choose_closed
#print axioms choose_open
#print axioms closed_solved
#print axioms solved_some
#print axioms chosen
#print axioms solved
#print axioms solved_caller
#print axioms open_caller
#print axioms failed_iff
#print axioms exhausted_iff
#print axioms absent
#print axioms no_graph
#print axioms decided
#print axioms printed
#print axioms solved_link
#print axioms solved_graph
#print axioms render_checked
#print axioms renderedCaller
#print axioms same_words
#print axioms rendered_graph
end Target

-- The first arm at the intermediate site is a global constant.
-- A caller that actually consumes the local must take a longer path.
#guard Id.run do
  let src := "a : type\nb : type\nc : type\nseed : b\njoin : a -o b\nemit : b -o c\n"
  let some closed := target (src ++ "%synth goal : c") "" | return false
  let some live := target (src ++ "%synth goal : a -o c") "" | return false
  let some blocked := target (src ++ "%synth goal : a -o a -o c") "" | return false
  let .ok _ := closed.solve 0 | return false
  let .error .exhausted := live.solve 0 | return false
  let .error .exhausted := blocked.solve 0 | return false
  let .error .absent := blocked.solve | return false
  let .ok ws := live.solve | return false
  return Record.check live.tape ws && (live.render ws).isSome

-- The cheapest count-only tree chooses two copies of the same
-- family. The full solver can instead supply one input of each type.
#guard Id.run do
  let src := "a : type\nb : type\nc : type\nd : type\n" ++
    "left : a -o c\nright : b -o c\npair : c -o c -o d\n%synth goal : a -o b -o d"
  let some t := target src "" | return false
  let [ps] := t.ports | return false
  let (guess,left) := Counts.attempt t.n ps allowance
  let .ok words := t.solve | return false
  return guess.isNone && left < allowance && Record.check t.tape words
end No.LFRelative.Ground
