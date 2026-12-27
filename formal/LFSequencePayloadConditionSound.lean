import LFSequencePayloadCondition
import LFSequenceRowsSound

/- Numeric agreement never changes the selected LF term. An alias
   reads its installed body through strictly earlier declaration slots.
   A named proof is converted at its declared type even when the
   comparison it asserts is false. -/
namespace No.LFSequencePlan.Payload
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry NatRead DecisionAt InScope Derives)
open LFRelative.Sequence (Definitions History scope Schedule Check FixedAt)
open ChoiceRelation.Payload (Arg Test)
open Eliminators (Forward Signature)

def Spelling (start : Nat) (values : List Nat) (i : Nat) (t : Raw) : Prop :=
  t = .num (Arg.eval values (.cell i)) ∨
    ∃ j, j < i ∧ t = .atom (start+j+3) ∧
      Arg.eval values (.cell i) = Arg.eval values (.cell j)

structure Selected (ds : Array Entry) (start count : Nat) (terms : List Raw)
    (values : List Nat) : Prop where
  length : values.length = count
  bounded : ∀ n ∈ values, n < 2^256
  size : count ≤ terms.length
  natural : ∀ i < count, ds[start+i]?.map Entry.ty = some .nat
  spelling : ∀ i < count, ∃ t, terms[i]? = some t ∧ Spelling start values i t

def Reads (σ : Signature) (start count stop : Nat) (values : List Nat) :=
  ∀ i, i < count → start+i < stop →
    ∃ k, k ≤ i+1 ∧ NatRead σ (.atom (start+i+3)) (Arg.eval values (.cell i)) k

variable {ds : Array Entry} {start count stop i : Nat} {terms : List Raw}
  {values : List Nat} {σ : Signature} {past : History}
  {goal term : Raw} {tests : List Test}

theorem Selected.small (chosen : Selected ds start count terms values) (lt : i < count) :
    Arg.eval values (.cell i) < 2^256 := by
  have h : i < values.length := chosen.length.symm ▸ lt
  simpa [Arg.eval,h] using chosen.bounded _ (List.getElem_mem h)

theorem Selected.reads (chosen : Selected ds start count terms values)
    (len : past.size = stop)
    (installed : ∀ j, j < count → start+j < stop → past[start+j]?.join = terms[j]?) :
    Reads (scope ds past) start count stop values := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro lt before
    have decl : (scope ds past).globals (start+j+3) = some .nat := by
      rw [(LFRelative.Sequence.scope_at ..).1,len,if_pos before,chosen.natural _ lt]
    obtain ⟨t,index,actual⟩ := chosen.spelling _ lt
    have body : (scope ds past).env.body (start+j+3) = some t :=
      (installed _ lt before).trans index
    rcases actual with rfl | ⟨r,prior,rfl,eq⟩
    · exact ⟨1,by omega,.name decl body (by intros; contradiction) (.literal (chosen.small lt))⟩
    · obtain ⟨k,bound,read⟩ := ih r prior (by omega) (by omega)
      rw [eq]
      exact ⟨k+1,by omega,.name decl body (by intro i h; cases h; omega) read⟩

theorem Selected.prefix (defs : Definitions) (chosen : Selected ds start count terms values) (after : start ≤ stop) :
    let visible := min count (stop-start)
    let h := history defs start terms visible stop
    h.size = stop ∧ Reads (scope ds h) start count stop values := by
  let visible := min count (stop-start)
  have room : visible ≤ terms.length := Nat.le_trans (Nat.min_le_left ..) chosen.size
  have len := history_size (start:=start) (endPos:=stop) defs room (by unfold visible; omega)
  refine ⟨len,chosen.reads len ?_⟩
  intro j lt before
  rw [history_body defs room,if_pos (by unfold visible; omega),Nat.add_sub_cancel_left]

private theorem operand_ok {x : Raw} {a : Arg} {prior : Nat}
    (reads : Reads σ start count stop values) (le : prior ≤ stop)
    (hit : operand ds start count prior x = some a) :
    ∃ k, NatRead σ x (Arg.eval values a) k := by
  unfold operand at hit
  split at hit <;> try contradiction
  · split at hit <;> try contradiction
    cases hit
    exact ⟨_,.literal (by assumption)⟩
  · rename_i j
    simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨⟨lo,hi,lt,_⟩,rfl⟩ := hit
    obtain ⟨k,_,ok⟩ := reads (j-start) (by omega) (by omega)
    rw [Nat.add_sub_of_le lo] at ok
    exact ⟨_,ok⟩

-- Equality tests only couple two operands. No LF proposition is
-- synthesized for these tests.
private def normal (values : List Nat) : Test → Option Raw
  | .lt x y => some (.app (.app .lt (.num (Arg.eval values x))) (.num (Arg.eval values y)))
  | .ne x y => some (.app (.app .ne (.num (Arg.eval values x))) (.num (Arg.eval values y)))
  | .eq .. => none

private theorem read_small {x : Raw} {n k : Nat} (ok : NatRead σ x n k) : n < 2^256 := by
  induction ok with
  | literal small => exact small
  | name _ _ _ _ ih => exact ih

private theorem comparison_ok {t : Test} {prior : Nat}
    (reads : Reads σ start count stop values) (le : prior ≤ stop)
    (hit : comparison ds start count prior goal = some t) :
    (∃ z, normal values t = some z ∧ Forward σ.env goal z) ∧
      (Test.Holds values t → ∃ k, DecisionAt σ goal k) := by
  unfold comparison at hit
  split at hit <;> try contradiction
  all_goals
    obtain ⟨x,l,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨y,r,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    obtain ⟨i,a⟩ := operand_ok reads le l
    obtain ⟨j,b⟩ := operand_ok reads le r
    refine ⟨⟨_,rfl,.app (.app .refl a.forward) b.forward⟩,fun ok => ⟨_,.checked a b ?_⟩⟩
  · exact .less (read_small a) (read_small b) (.ltYes ok)
  · exact .different (read_small a) (read_small b) (.neYes ok)

private theorem same {x y : Arg}
    (ok : ∀ t ∈ equalities x y, Test.Holds values t) : Arg.eval values x = Arg.eval values y := by
  unfold equalities at ok
  split at ok
  · congr 1
  exact ok _ List.mem_cons_self

private theorem agreed {u v : Test} (hit : agreement u v = some tests)
    (ok : ∀ t ∈ tests, Test.Holds values t) : normal values u = normal values v := by
  cases u <;> cases v <;> cases hit
  all_goals
    rw [List.forall_mem_append] at ok
    simp only [normal,same ok.1,same ok.2]

theorem condition_ok
    (len : past.size = stop) (reads : Reads (scope ds past) start count stop values)
    (hit : condition ds start count stop goal term = some tests)
    (ok : ∀ t ∈ tests, Test.Holds values t) :
    InScope stop term ∧ Derives (scope ds past) term goal .skip := by
  unfold condition at hit
  obtain ⟨t,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨z,normalized,path⟩,decision⟩ := comparison_ok reads (Nat.le_refl _) read
  split at hit <;> try contradiction
  · cases hit
    obtain ⟨_,proved⟩ := decision (ok t List.mem_cons_self)
    exact ⟨by simp [InScope,Eliminators.refs],proved.typed⟩
  · rename_i i _
    obtain ⟨_,before,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨d,decl,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨u,prior,got⟩ := Option.bind_eq_some_iff.mp hit
    have earlier : i < stop := by simpa [guard] using before
    have typed : (scope ds past).globals (i+3) = some d.ty := by
      rw [(LFRelative.Sequence.scope_at ..).1,len,if_pos earlier,decl]; rfl
    obtain ⟨_,same,left⟩ := (comparison_ok reads (Nat.le_of_lt earlier) prior).1
    rw [agreed got ok,normalized] at same
    cases same
    exact ⟨by simp [InScope,Eliminators.refs,earlier],.convert (.global typed) ⟨_,left,path⟩⟩

variable {s : Schedule}

theorem Selected.fixed (defs : Definitions) {c : Check}
    (chosen : Selected ds start count terms values) (after : start ≤ c.stop)
    (formed : Schema.formed ds c.stop c.goal)
    (hit : condition ds start count c.stop c.goal c.term = some tests)
    (ok : ∀ t ∈ tests, Test.Holds values t) :
    FixedAt ds (history defs start terms (Fixed.visible start count c) c.stop) c := by
  obtain ⟨len,reads⟩ := chosen.prefix defs after
  obtain ⟨inc,typed⟩ := condition_ok len reads hit ok
  refine ⟨len.symm,?_,.strict (Schema.formed_ok formed _ len),?_,_,typed,rfl⟩
  · rw [Fixed.visible,len]; exact Schema.formed_scope formed
  · rw [Fixed.visible,len]; exact inc

theorem Selected.binding (chosen : Selected s.decls.toArray start s.targets.length terms values)
    (before : i < s.targets.length) (slot : terms[i]? = some term) :
    Proven s start terms i (start+i) .nat term := by
  obtain ⟨t,index,actual⟩ := chosen.spelling _ before
  cases Option.some.inj (index.symm.trans slot)
  let p := history s.definitions start terms i (start+i)
  have size : p.size = start+i :=
    history_size s.definitions (Nat.le_trans (Nat.le_of_lt before) chosen.size) (Nat.le_refl _)
  have formed : Schema.formed s.decls.toArray (start+i) .nat := rfl
  refine ⟨Schema.formed_scope formed,Schema.formed_ok formed p size,?_⟩
  rcases actual with rfl | ⟨j,lt,rfl,_⟩
  · exact ⟨by simp [InScope,Eliminators.refs],_,.numeral,rfl⟩
  · refine ⟨by simp [InScope,Eliminators.refs,lt],_,.global ?_,rfl⟩
    rw [(LFRelative.Sequence.scope_at ..).1,size,if_pos (by omega),chosen.natural j (by omega)]

theorem Selected.query (chosen : Selected s.decls.toArray start s.targets.length terms values)
    (bound : start + s.targets.length ≤ s.decls.length)
    (formed : Schema.formed s.decls.toArray s.decls.length goal)
    (hit : condition s.decls.toArray start s.targets.length s.decls.length goal term = some tests)
    (ok : ∀ t ∈ tests, Test.Holds values t) :
    Proven s start terms s.targets.length s.decls.length goal term true := by
  have pre := chosen.prefix s.definitions (stop:=s.decls.length) (by omega)
  dsimp only at pre
  rw [Nat.min_eq_left (by omega)] at pre
  obtain ⟨inc,typed⟩ := condition_ok pre.1 pre.2 hit ok
  exact ⟨Schema.formed_scope formed,LFRelative.FormedObject.strict
    (Schema.formed_ok formed _ pre.1),inc,_,typed,rfl⟩

-- These are the ordinary, uncomputed LF positions. The payload
-- cannot invoke the distinct arithmetic-query replay rule.
private theorem simple {x : Raw} {a : Arg} (hit : operand ds start count stop x = some a) :
    LFRelative.Sequence.computedArgument x = false := by
  unfold operand at hit
  split at hit <;> first | rfl | contradiction

theorem ordinary {q : LFRelative.Sequence.Query}
    (hit : condition ds start count stop q.goal term = some tests) : q.arithmetic = false := by
  obtain ⟨_,seen,_⟩ := Option.bind_eq_some_iff.mp hit
  unfold LFRelative.Sequence.Query.arithmetic
  unfold comparison at seen
  split at seen <;> try contradiction
  all_goals
    rename_i x y eq
    obtain ⟨_,left,seen⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨_,right,_⟩ := Option.bind_eq_some_iff.mp seen
    simp [eq,Eliminators.spine,simple left,simple right]


-- An alias can make a named false hypothesis applicable. It cannot
-- make decide establish the same strict comparison.
#guard Id.run do
  let lt := fun (x y : Raw) => Raw.app (.app .lt x) y
  let goal := lt (.atom 3) (.atom 4)
  let fact := lt (.atom 3) (.atom 3)
  let ds : Array Entry := #[⟨"a",.nat,[]⟩,⟨"b",.nat,[]⟩,⟨"prior",fact,[]⟩]
  let selected := history ∅ 0 [.num 7,.atom 3] 2 3
  let valid := fun t => (LFRelative.Sequence.fixedAt ds selected ⟨3,t,goal⟩ 1024).isOk
  return condition ds 0 2 3 goal (.atom 5) == some [.eq (.cell 0) (.cell 1)] &&
    condition ds 0 2 3 goal .decide == some [.lt (.cell 0) (.cell 1)] &&
    valid (.atom 5) && !valid .decide &&
    (condition ds 0 2 2 goal (.atom 5)).isNone &&
    (condition ds 0 2 1 goal .decide).isNone &&
    (condition ds 0 1 3 goal .decide).isNone &&
    (condition ds 0 2 3 (lt (.num (2^256)) (.atom 3)) .decide).isNone

#print axioms ordinary
#print axioms Selected.reads
#print axioms Selected.prefix
#print axioms condition_ok
#print axioms Selected.fixed
#print axioms Selected.binding
#print axioms Selected.query

end No.LFSequencePlan.Payload
