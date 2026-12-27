import LFSequencePlanSound
import LFSequenceLiteralSource

/- A selected whole numeral can come only from a fixed binding.
   Changing a template operand preserves the application structure,
   so a generated query cannot impersonate a numeric declaration. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative.Sequence (Schedule Root)
variable {s : Schedule} {gs ts : List Raw} {i n : Nat}
    {source path dag : String} {words : List Nat}

private theorem literal_candidate (p : Problem s)
    {js : List Nat} {ds : List (List Nat)}
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts))
    (lt : i < p.rows.length) (hit : ts[i]? = some (.num n)) :
    ∃ row c, p.rows[i]? = some row ∧ c ∈ row ∧ c.term = .num n ∧ gs[i]? = some c.actual := by
  have atRow := List.getElem?_eq_getElem lt
  obtain ⟨j,c,t,d,_,slot,goal,term,render,valid⟩ := drawn_at p drawn atRow
  cases Option.some.inj (hit.symm.trans term)
  refine ⟨_,c,atRow,List.mem_of_getElem? slot,?_,goal⟩
  cases eq : c.template with
  | none =>
    rw [Candidate.form,eq] at render
    cases d with
    | nil => exact Option.some.inj render
    | cons => contradiction
  | some x =>
    rw [Candidate.form,eq] at render
    simp only [Candidate.confirm,eq,Bool.and_eq_true,Option.any_eq_true,Prod.exists] at valid
    obtain ⟨_,_,_,checked,_⟩ := valid
    cases validTemplate_path checked render

-- Ground query goals are fixed at registration. Their original
-- occurrence follows the bindings in the opened goal vector.
private theorem ground_goal (p : Problem s)
    {js : List Nat} {ds : List (List Nat)} {j : Nat} {q : LFRelative.Sequence.Query}
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts))
    (slot : s.queries[j]? = some q) (closed : q.arity = 0) :
    gs[s.targets.length+j]? = some q.goal := by
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  have atRow := List.getElem?_eq_getElem (l:=p.rows) (i:=s.targets.length+j)
    (by rw [p.size]; omega)
  obtain ⟨_,c,_,_,_,read,actual,_⟩ := drawn_at p drawn atRow
  obtain ⟨_,g,site,_,checked⟩ := registered_at p atRow
  simp [siteAt,slot,Nat.not_lt_of_ge (Nat.le_add_right s.targets.length j)] at site
  subst g
  have auth := (checked c (List.mem_of_getElem? read)).1
  simp [localCheck,closed] at auth
  exact actual.trans (congrArg some auth.1)

-- A literal keeps its own slot. The evidence identifies the earlier
-- fact, the original query goal, or the mandatory source operation.
def FromSource (s : Schedule) (start : Nat) (gs : List Raw) (i n : Nat) :=
  s.targets[i]? = some (start+i) ∧ gs[i]? = some .nat ∧ n < 2^256 ∧
    (Numerals.Earlier s (start+i) n ∨ (i = 0 ∧ Fixed.Proposed s start n) ∨
      ∃ j, Numerals.QueryBound s start i n j ∧
      gs[s.targets.length+j]? = s.queries[j]?.map LFRelative.Sequence.Query.goal)

theorem Problem.draw_literal (p : Problem s)
    {js : List Nat} {ds : List (List Nat)}
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts))
    (count : ts.length = p.rows.length) (hit : ts[i]? = some (.num n)) :
    FromSource s p.start gs i n := by
  have lt : i < p.rows.length := count ▸ (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨r,c,atRow,mem,eq,goal⟩ := literal_candidate p drawn lt hit
  obtain ⟨bound,origin⟩ := p.prior_num atRow mem eq
  obtain ⟨_,_,_,ty,small⟩ := p.literal_goal atRow mem eq bound
  refine ⟨?_,by rw [goal,ty],small,?_⟩
  · rw [p.order,List.getElem?_range' bound,Nat.one_mul]
  rcases origin with earlier | ⟨j,query⟩ | check
  · exact .inl earlier
  · right; right
    refine ⟨j,query,?_⟩
    obtain ⟨_,_,_,q,h,slot,closed,_⟩ := query
    rw [ground_goal p drawn slot closed,slot]
    rfl
  exact .inr (.inl check)

#print axioms Problem.draw_literal

namespace Target
variable (t : Target source path)

theorem literal_source (check : Record.check t.tape words = true)
    (opened : t.decodePair words = some (gs,ts)) (hit : ts[i]? = some (.num n)) :
    FromSource t.s t.problem.start gs i n := by
  obtain ⟨as_,bs,decoded,answers⟩ := t.opened check
  cases Option.some.inj (opened.symm.trans decoded)
  obtain ⟨cells,_,draw⟩ := Option.bind_eq_some_iff.mp opened
  exact t.problem.draw_literal draw (answers.size.trans t.problem.size.symm) hit

theorem projected_literals (ok : t.project dag = some words) :
    ∃ roots us, LFRelative.Sequence.Certificate t.code dag t.s roots us ∧
      t.decodePair words = some (roots.map Root.actual,roots.map Root.term) ∧
      ∀ (i : Nat) r n, roots[i]? = some r → r.term = .num n →
        FromSource t.s t.problem.start (roots.map Root.actual) i n := by
  obtain ⟨roots,us,cert,terms,goals⟩ := t.supplied ok
  have check := t.projected ok
  obtain ⟨gs,ts,opened,_⟩ := t.opened check
  simp only [decode,actuals,opened,Option.map_some,Option.some.injEq] at terms goals
  subst gs ts
  refine ⟨roots,us,cert,opened,?_⟩
  intro i r n slot num
  exact t.literal_source check opened (by simp [slot,num])


-- Apply the source check to the actual drawn proof, including
-- literals in a fixed prefix before arbitrary independent operands.
theorem operand_source (check : Record.check t.tape words = true)
    (opened : t.decodePair words = some (gs,ts)) {term : Raw}
    (hit : ts[i]? = some term) (occ : Numerals.Occurs n term) :
    Numerals.SourceAt t.s t.problem.start i n term := by
  obtain ⟨_,_,decoded,answers⟩ := t.opened check
  cases Option.some.inj (opened.symm.trans decoded)
  obtain ⟨_,_,draw⟩ := Option.bind_eq_some_iff.mp opened
  have lt : i < t.problem.rows.length := by
    rw [t.problem.size,←answers.size]
    exact (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨_,_,atRow,mem,_,render,same⟩ := t.problem.draw_literals draw lt hit
  exact t.problem.operand_source atRow mem render same occ

theorem projected_operands (ok : t.project dag = some words) :
    ∃ roots us, LFRelative.Sequence.Certificate t.code dag t.s roots us ∧
      t.decodePair words = some (roots.map Root.actual,roots.map Root.term) ∧
      ∀ (i : Nat) r n, roots[i]? = some r → Numerals.Occurs n r.term →
        Numerals.SourceAt t.s t.problem.start i n r.term := by
  obtain ⟨roots,us,cert,decoded,_⟩ := t.projected_literals ok
  refine ⟨roots,us,cert,decoded,?_⟩
  intro i r n slot occ
  exact t.operand_source (t.projected ok) decoded (by simp [slot]) occ

#print axioms operand_source
#print axioms projected_operands
#print axioms literal_source
#print axioms projected_literals
end Target
end No.LFSequencePlan
