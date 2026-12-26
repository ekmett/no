import LFGroundLink
import LFGroundTapeSound
import LFRelativeReadbackSound

namespace No.LFRelative.Ground
set_option autoImplicit false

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
  rw [verify_iff t.parsed t.valid]
  cases hit : checkGraph t.s dag t.left with
  | error => simp [inputs,hit,Except.toOption]
  | ok pair =>
    obtain ⟨g,left⟩ := pair
    have decoded := checkGraph_read hit
    simp [inputs,hit,Except.toOption,decoded,guard,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨_,_,ok,term,rfl⟩
      exact ⟨ok,term⟩
    · rintro ⟨ok,term⟩
      exact ⟨ws,Option.bind_eq_some_iff.mp (t.canonical ok term),ok,term,rfl⟩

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

-- Choose the first viable arm even when a different arm is checked
-- by another assignment. This choice is used only in source-only mode.
theorem solved_some : ∃ words, t.solve = .ok words := by
  obtain ⟨ws,_,hit,_⟩ := Select.complete t.built (first_valid t.good)
  exact ⟨ws,by simp [solve,hit]⟩

theorem chosen (hit : t.solve = .ok words) :
    t.block.encode (first t.ss) = some words := by
  cases enc : t.block.encode (first t.ss) with
  | none => simp [solve,enc] at hit
  | some xs => simpa [solve,enc] using hit

theorem solved (hit : t.solve = .ok words) : Record.check t.tape words = true := by
  have enc := t.chosen hit
  obtain ⟨_,_,checked,_⟩ := (Select.exact_iff t.built).mpr ⟨first_valid t.good,enc⟩
  exact t.checked.mpr checked

theorem solved_caller (hit : t.solve = .ok words) :
    ∃ e, decode t.ss (first t.ss) = some e ∧ t.read words = some e ∧ Solution t e := by
  have valid := first_valid t.good
  obtain ⟨_,ready,_,chosen⟩ := (Select.exact_iff t.built).mpr ⟨valid,t.chosen hit⟩
  obtain ⟨e,built,solution⟩ := t.realize valid
  exact ⟨e,built,by simp [read,ready,chosen,built],solution⟩

theorem printed (hit : t.solve = .ok words) :
    Boundary.record t.tape (GoldValues.render words) = some words ∧
    GoldWriterInput.parse t.text.toUTF8 (GoldValues.encode words) = .ok (t.text,words) :=
  GoldValues.printed t.decoded (t.solved hit)

theorem solved_link (hit : t.solve = .ok words) :
    t.link t.text (GoldValues.render words) none = true := by
  simp [link,(t.printed hit).1,t.solved hit]

-- Another accepted graph must still encode this particular term.
theorem solved_graph (hit : t.solve = .ok words) (dag : String) :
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
#print axioms solved_some
#print axioms chosen
#print axioms solved
#print axioms solved_caller
#print axioms printed
#print axioms solved_link
#print axioms solved_graph
#print axioms render_checked
#print axioms renderedCaller
#print axioms same_words
#print axioms rendered_graph
end Target
end No.LFRelative.Ground
