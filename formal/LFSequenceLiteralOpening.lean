import LFSequenceCaller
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

-- At a computed query the registered fact determines the concrete
-- goal. All other ground queries keep their written goal.
def GroundAt (s : Schedule) (start : Nat) (gs : List Raw) (j : Nat)
    (q : LFRelative.Sequence.Query) :=
  if q.arithmetic then ∃ actual t xs, gs[s.targets.length+j]? = some actual ∧
    Preimage.claim s.decls.toArray start s.targets.length q.goal actual t = some xs
  else gs[s.targets.length+j]? = some q.goal

private theorem ground_goal (p : Problem s)
    {js : List Nat} {ds : List (List Nat)} {j : Nat} {q : LFRelative.Sequence.Query}
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts))
    (slot : s.queries[j]? = some q) (closed : q.arity = 0) :
    GroundAt s p.start gs j q := by
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  have atRow := List.getElem?_eq_getElem (l:=p.rows) (i:=s.targets.length+j)
    (by rw [p.size]; omega)
  obtain ⟨_,c,_,_,_,read,actual,_⟩ := drawn_at p drawn atRow
  obtain ⟨_,g,site,_,checked⟩ := registered_at p atRow
  simp [siteAt,slot,Nat.not_lt_of_ge (Nat.le_add_right s.targets.length j)] at site
  subst g
  have auth := (checked c (List.mem_of_getElem? read)).1
  unfold GroundAt
  split
  · rename_i computed
    simp [localCheck,closed,computed] at auth
    obtain ⟨xs,hit⟩ := Option.isSome_iff_exists.mp auth.1
    exact ⟨_,_,xs,actual,auth.2.trans hit⟩
  · rename_i ordinary
    simp [localCheck,closed,ordinary] at auth
    exact actual.trans (congrArg some auth.1)

-- A path uses absolute binding slots and original query ordinals.
-- Recover the declared type at each endpoint and the written goal
-- at every closed edge, including repeated queries.
def ExactSites (s : Schedule) (start : Nat) (gs : List Raw) :=
  (∀ slot, start ≤ slot → slot < start+s.targets.length →
    s.targets[slot-start]? = some slot ∧ gs[slot-start]? = s.decls[slot]?.map LFRelative.Entry.ty) ∧
  ∀ (j : Nat) (q : LFRelative.Sequence.Query), s.queries[j]? = some q → q.arity = 0 →
    GroundAt s start gs j q

-- Even an intermediate path node names an actual natural binding.
theorem ExactSites.endpoint {start slot : Nat} (exactSites : ExactSites s start gs)
    (role : Numerals.NaturalSlot s.decls.toArray start s.targets.length slot) :
    s.targets[slot-start]? = some slot ∧ gs[slot-start]? = some .nat := by
  obtain ⟨low,high,d,entry,ty⟩ := role
  rw [List.getElem?_toArray] at entry
  simpa only [entry,Option.map_some,ty] using exactSites.1 slot low high

private theorem Problem.exact_sites (p : Problem s) {js : List Nat} {ds : List (List Nat)}
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts)) :
    ExactSites s p.start gs := by
  refine ⟨?_,fun _ _ slot closed => ground_goal p drawn slot closed⟩
  intro slot first last
  have before : slot-p.start < s.targets.length := by omega
  have eq : p.start + (slot-p.start) = slot := by omega
  have atRow := List.getElem?_eq_getElem (l:=p.rows) (i:=slot-p.start) (by rw [p.size]; omega)
  obtain ⟨_,c,_,_,_,choice,actual,_⟩ := drawn_at p drawn atRow
  obtain ⟨d,entry,_,checked⟩ := registered_bind p atRow before
  have ty := (checked c (List.mem_of_getElem? choice)).1
  rw [eq] at entry
  rw [actual,ty,entry,p.order,List.getElem?_range' before,Nat.one_mul,eq]
  exact ⟨rfl,rfl⟩

#print axioms Problem.exact_sites

def FromSource (s : Schedule) (start : Nat) (gs : List Raw) (i n : Nat) :=
  s.targets[i]? = some (start+i) ∧ gs[i]? = some .nat ∧ n < 2^256 ∧
    (Numerals.Earlier s (start+i) n ∨ Numerals.Offered s start i n) ∧ ExactSites s start gs

theorem Problem.draw_literal (p : Problem s)
    {js : List Nat} {ds : List (List Nat)}
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts))
    (count : ts.length = p.rows.length) (hit : ts[i]? = some (.num n)) :
    FromSource s p.start gs i n := by
  have lt : i < p.rows.length := count ▸ (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨r,c,atRow,mem,eq,goal⟩ := literal_candidate p drawn lt hit
  obtain ⟨bound,origin⟩ := p.prior_num atRow mem eq
  obtain ⟨_,_,_,ty,small⟩ := p.literal_goal atRow mem eq bound
  refine ⟨?_,by rw [goal,ty],small,origin,p.exact_sites drawn⟩
  rw [p.order,List.getElem?_range' bound,Nat.one_mul]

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

-- The independently parsed output gives exactly the assignments
-- and comparison goals used by the checked record.
theorem displayed_literals {out : String} (shown : t.display words = some out) :
    ∃ gs ts, t.decodePair words = some (gs,ts) ∧ interpretPair t.s out = some (gs,ts) ∧
      ∀ (i n : Nat), ts[i]? = some (.num n) → FromSource t.s t.problem.start gs i n := by
  obtain ⟨checked,gs,ts,pair,read⟩ := t.displayed shown
  exact ⟨gs,ts,pair,read,fun _ _ hit => t.literal_source checked pair hit⟩

#print axioms displayed_literals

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
