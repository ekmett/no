import LFSequenceLiteralSource
import LFSequencePortAnchor
import LFSequencePortTypingSound
import LFSequenceTableSound

/- Binding rows never acquire independent ports. Drawn query operands
   can change proof terms but cannot change the installed history, the
   actual goals, or the requests used to establish their conversions. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry Derives InScope)
open LFRelative.Sequence (Schedule History scope)
open ChoiceRelation

variable {s : Schedule} {rows : List Row} {row : Row} {js : List Nat} {ds : List (List Nat)}
    {gs ts reps : List Raw} {i j : Nat} {c : Candidate} {t : Template} {term : Raw}

private theorem representatives (drawn : Template.draw (table rows) js ds = some (gs,ts)) :
    ts.length = rows.length ∧ goals rows js = some gs ∧ ∃ reps, choose rows js = some reps := by
  induction rows generalizing js ds gs ts with
  | nil =>
    cases js <;> cases ds <;> cases drawn
    exact ⟨rfl,rfl,[],rfl⟩
  | cons r rs ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      cases ds with
      | nil => contradiction
      | cons d ds =>
        simp [table,Template.draw,Option.bind_eq_some_iff] at drawn
        obtain ⟨g,t,hit,x,_,ls,ys,rest,rfl,rfl⟩ := drawn
        obtain ⟨c,get,rfl,rfl⟩ := hit
        obtain ⟨sz,go,vs,ok⟩ := ih rest
        exact ⟨congrArg Nat.succ sz,by simp [goals,get,go],c.term::vs,by simp [choose,get,ok]⟩

theorem drawn_at (p : Problem s)
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts))
    (atRow : p.rows[i]? = some row) :
    ∃ j c term d, js[i]? = some j ∧ row[j]? = some c ∧ gs[i]? = some c.actual ∧
      ts[i]? = some term ∧ c.form.render d = some term ∧
      c.confirm s.decls.toArray p.start s.targets.length i := by
  obtain ⟨j,d,a,t,raw,digit,_,slot,render,g,body⟩ := Template.draw_at drawn
    (by unfold table; rw [List.getElem?_map,atRow]; rfl)
  rw [List.getElem?_map] at slot
  obtain ⟨c,hit,eq⟩ := Option.map_eq_some_iff.mp slot
  cases eq
  have good := List.all_eq_true.mp p.templateCheck (row,i) (List.mem_zipIdx_iff_getElem?.mpr atRow)
  exact ⟨j,c,raw,d,digit,hit,g,body,render,List.all_eq_true.mp good c (List.mem_of_getElem? hit)⟩

-- Fixed arguments remain identical between independent name choices.
-- A test of their literals is invariant across any two
-- successful renders, even if neither term is the representative.
private theorem Template.select_literals {args : List (List Raw)} {left right : List Raw}
    {is js : List Nat} (fixed : ∀ xs ∈ args, Ports.Shape xs)
    (x : Template.select args is = some left) (y : Template.select args js = some right)
    (accept : Nat → Bool) :
    left.all (Numerals.everyLiteral accept) = right.all (Numerals.everyLiteral accept) := by
  induction args generalizing is js left right with
  | nil => cases is <;> cases js <;> cases x <;> cases y; rfl
  | cons xs args ih =>
    cases is <;> cases js <;> try contradiction
    simp [Template.select,Option.bind_eq_some_iff] at x y
    obtain ⟨a,ha,ls,l,rfl⟩ := x
    obtain ⟨b,hb,rs,r,rfl⟩ := y
    obtain ⟨kind,tail⟩ := List.forall_mem_cons.mp fixed
    rw [List.all_cons,List.all_cons,ih tail l r]
    have ma := List.mem_of_getElem? ha
    have mb := List.mem_of_getElem? hb
    rcases kind with names | ⟨_,rfl,_⟩
    · obtain ⟨_,rfl⟩ := names _ ma
      obtain ⟨_,rfl⟩ := names _ mb
      rfl
    · rw [List.mem_singleton.mp ma,List.mem_singleton.mp mb]

private theorem Template.plug_literals (args : List Raw) (head : Raw) (accept : Nat → Bool) :
    Numerals.everyLiteral accept (Template.plug head args) =
      (Numerals.everyLiteral accept head && args.all (Numerals.everyLiteral accept)) := by
  induction args generalizing head with
  | nil => simp [Template.plug]
  | cons x xs ih =>
    rw [show Template.plug head (x::xs) = Template.plug (.app head x) xs from rfl]
    rw [ih,Numerals.everyLiteral,List.all_cons,Bool.and_assoc]

theorem Template.render_literals {is js : List Nat} {other : Raw}
    (fixed : ∀ xs ∈ t.args, Ports.Shape xs)
    (hit : t.render is = some term) (also : t.render js = some other)
    (accept : Nat → Bool) :
    Numerals.everyLiteral accept term = Numerals.everyLiteral accept other := by
  obtain ⟨_,x,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,y,rfl⟩ := Option.map_eq_some_iff.mp also
  rw [Template.plug_literals,Template.plug_literals,Template.select_literals fixed x y]

-- Arbitrary port selections keep every non-name in the same slot.
private theorem Template.select_slots {args : List (List Raw)} {left right : List Raw}
    {is js : List Nat} (fixed : ∀ xs ∈ args, Ports.Shape xs)
    (x : Template.select args is = some left) (y : Template.select args js = some right) :
    Numerals.SameSlots left right := by
  induction args generalizing is js left right with
  | nil =>
    cases is <;> cases js <;> cases x <;> cases y
    exact ⟨rfl,fun _ _ _ => Iff.rfl⟩
  | cons xs args ih =>
    cases is <;> cases js <;> try contradiction
    simp [Template.select,Option.bind_eq_some_iff] at x y
    obtain ⟨a,ha,ls,l,rfl⟩ := x
    obtain ⟨b,hb,rs,r,rfl⟩ := y
    obtain ⟨kind,tail⟩ := List.forall_mem_cons.mp fixed
    obtain ⟨len,same⟩ := ih tail l r
    refine ⟨by simp [len],?_⟩
    rintro (_|i) z notName
    · have ma := List.mem_of_getElem? ha
      have mb := List.mem_of_getElem? hb
      rcases kind with names | ⟨_,rfl,_⟩
      · obtain ⟨_,rfl⟩ := names _ ma
        obtain ⟨_,rfl⟩ := names _ mb
        simp [eq_comm,notName]
      · rw [List.mem_singleton.mp ma,List.mem_singleton.mp mb]
        simp
    · exact same i z notName

private theorem Template.plug_spine (head : Raw) (xs : List Raw) :
    Eliminators.spine (Template.plug head xs) =
      ((Eliminators.spine head).1,(Eliminators.spine head).2 ++ xs) := by
  induction xs generalizing head with
  | nil => simp [Template.plug]
  | cons x xs ih =>
    rw [show Template.plug head (x::xs) = Template.plug (.app head x) xs from rfl]
    simp [ih,Eliminators.spine]

theorem Template.render_spine {is js : List Nat} {other : Raw}
    (fixed : ∀ xs ∈ t.args, Ports.Shape xs)
    (hit : t.render is = some term) (also : t.render js = some other) :
    Numerals.SameSpine term other := by
  obtain ⟨_,x,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,y,rfl⟩ := Option.map_eq_some_iff.mp also
  obtain ⟨len,same⟩ := Template.select_slots fixed x y
  unfold Numerals.SameSpine
  rw [Template.plug_spine,Template.plug_spine]
  refine ⟨rfl,by simp [len],?_⟩
  intro i z notName
  dsimp only
  rw [List.getElem?_append,List.getElem?_append]
  split
  · exact Iff.rfl
  · exact same _ z notName

theorem Problem.draw_literals (p : Problem s)
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts))
    (lt : i < p.rows.length) (hit : ts[i]? = some term) :
    ∃ row c, p.rows[i]? = some row ∧ c ∈ row ∧ gs[i]? = some c.actual ∧
      (∀ accept, Numerals.everyLiteral accept term = Numerals.everyLiteral accept c.term) ∧
      Numerals.SameSpine term c.term := by
  have atRow := List.getElem?_eq_getElem lt
  obtain ⟨_,c,_,_,_,slot,goal,body,render,confirmed⟩ := drawn_at p drawn atRow
  cases Option.some.inj (body.symm.trans hit)
  have picked := List.mem_of_getElem? slot
  have anchor := p.confirmed_anchor (List.mem_of_getElem? atRow) picked
  rw [Template.anchor_eq] at anchor
  have stable : ∀ xs ∈ c.form.args, Ports.Shape xs := by
    cases eq : c.template with
    | none => simp [Candidate.form,eq,Template.fixed]
    | some t =>
      simp only [Candidate.confirm,eq,Bool.and_eq_true,Option.any_eq_true,Prod.exists] at confirmed
      obtain ⟨_,_,_,hit,_⟩ := confirmed
      rw [Candidate.form,eq]
      exact validTemplate_literals hit
  exact ⟨_,c,atRow,picked,goal,Template.render_literals stable render anchor,
    Template.render_spine stable render anchor⟩

#print axioms Template.render_spine
#print axioms Template.render_literals
#print axioms Problem.draw_literals

private theorem fixed {d : List Nat} (none_ : c.template = none)
    (read : c.form.render d = some term) : term = c.term := by
  rw [Candidate.form,none_] at read
  cases d <;> cases read
  rfl

private theorem unchanged (p : Problem s)
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts))
    (opened : choose p.rows js = some reps) (before : i < s.targets.length) :
    ts[i]? = reps[i]? := by
  have atRow := List.getElem?_eq_getElem (l:=p.rows) (i:=i) (by rw [p.size]; omega)
  obtain ⟨j,c,raw,_,digit,slot,_,body,render,confirmed⟩ := drawn_at p drawn atRow
  obtain ⟨_,_,first,second,term⟩ := pick opened atRow
  cases Option.some.inj (digit.symm.trans first)
  cases Option.some.inj (slot.symm.trans second)
  have empty : c.template = none := by
    unfold Candidate.confirm at confirmed
    split at confirmed
    · assumption
    simp [Nat.not_le.mpr before] at confirmed
  rw [fixed empty render] at body
  exact body.trans term.symm

private theorem sameHistory (p : Problem s)
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts))
    (opened : choose p.rows js = some reps)
    (bound : i ≤ s.targets.length) (stop : Nat) :
    history s.definitions p.start ts i stop = history s.definitions p.start reps i stop := by
  suffices ts.take i = reps.take i by rw [history,history,this]
  apply List.ext_getElem?
  intro k
  by_cases h : k < i
  · simp [h,unchanged p drawn opened (Nat.lt_of_lt_of_le h bound)]
  simp [List.getElem?_take,h]

-- Registration checks the fixed prefix once and separately checks
-- the representative as an ordinary spine. Determinism of the two
-- paths identifies its exact residual type, requests, and all
-- conditional comparisons in their original order.
private theorem certified {rows : Array Entry} {start count : Nat} {ty : Raw}
    {needs lits : Requests} {guards : List Condition}
    (confirmed : c.confirm rows start count i) (changed : c.template = some t)
    (derived : inferred rows start rows.size c.term c.spineFuel = some (ty,needs,lits,guards)) :
    ∃ a left, validTemplate rows start rows.size t c.templateFuel = some (a,left) ∧
      a.ty = ty ∧ a.needs = needs ∧ a.literals = lits ∧ a.guards = guards := by
  simp only [Candidate.confirm,changed,Bool.and_eq_true,Option.isSome_iff_exists,
    Option.any_eq_true,Prod.exists,decide_eq_true_eq] at confirmed
  obtain ⟨⟨_,grant,credit⟩,a,left,checked,eq,app⟩ := confirmed
  split at app <;> try contradiction
  rename_i f x applied
  rw [credit,applied,inferred] at derived
  obtain ⟨⟨b,n⟩,again,result⟩ := Option.bind_eq_some_iff.mp derived
  have anchor := validTemplate_zero checked
  rw [eq,applied] at anchor
  have same := validTemplate_unique checked anchor again
  cases result
  exact ⟨a,left,checked,by rw [same],by rw [same],by rw [same],by rw [same]⟩

private theorem query_term (p : Problem s)
    (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js)
    (opened : choose p.rows js = some reps)
    (atRow : p.rows[i]? = some row) (digit : js[i]? = some j) (slot : row[j]? = some c)
    (confirmed : c.confirm s.decls.toArray p.start s.targets.length i)
    (changed : c.template = some t) {d : List Nat} (render : t.render d = some term)
    {pattern : Option LFRelative.Sequence.Query}
    (proposed : (Site.mk s.decls.length c.actual false pattern).candidate s.decls.toArray
      p.start s.targets.length c.term c.spineFuel = some c.base) :
    InScope s.decls.length term ∧ ∃ u, Derives
      (scope s.decls.toArray (history s.definitions p.start reps s.targets.length s.decls.length))
      term c.actual u ∧ Usage.run u [] = some [] := by
  have live : s.targets.length ≤ reps.length := by rw [(chosen_size opened).1,p.size]; omega
  have size := history_size s.definitions (start:=p.start) live p.bound
  obtain ⟨ty,domain,ls,_,get,_,names,nums,guards,⟨v,l,r⟩⟩ :=
    offered_conditions p opened atRow digit slot proposed (Nat.le_refl _) rfl valid
  rw [← List.size_toArray] at get
  obtain ⟨a,n,checked,rfl,rfl,rfl,rfl⟩ := certified confirmed changed get
  obtain ⟨u,typed,usage⟩ :=
    validTemplate_typed _ (by simpa using size) checked names nums guards render
  exact ⟨by simpa using validTemplate_scope checked render,u,.convert typed ⟨v,r,l⟩,usage⟩

-- Original declaration scope, history and all query judgments for the
-- exact terms recovered from the selector rows and their operand digits.
theorem Problem.draw_answers (p : Problem s)
    (valid : p.tier.Valid (Label.base p.start) (factors p.rows) js)
    (drawn : Template.draw (table p.rows) js ds = some (gs,ts)) :
    Answers s p.start ts gs := by
  obtain ⟨length,goals,reps,opened⟩ := representatives drawn
  have old := p.answers valid opened goals
  have installed := sameHistory p drawn opened (Nat.le_refl _)
  refine ⟨p.order,p.bound,length.trans p.size,old.source,old.assumed,?_,?_,?_,?_⟩
  · intro i term before slot
    rw [unchanged p drawn opened before] at slot
    obtain ⟨d,decl,goal,proof⟩ := old.typed i term before slot
    refine ⟨d,decl,goal,?_⟩
    rw [Proven,sameHistory p drawn opened (Nat.le_of_lt before)]
    exact proof
  · intro j d later slot
    rw [installed]
    exact old.trailing j d later slot
  · intro c mem
    rw [sameHistory p drawn opened (i:=Fixed.visible p.start s.targets.length c) (Nat.min_le_left ..)]
    exact old.fixed c mem
  · intro i q before
    have within := (List.getElem?_eq_some_iff.mp before).choose
    have atRow := List.getElem?_eq_getElem (l:=p.rows) (i:=s.targets.length+i)
      (by rw [p.size]; omega)
    obtain ⟨j,c,raw,d,digit,slot,goal,term,render,confirmed⟩ := drawn_at p drawn atRow
    obtain ⟨a,x,g,t,match_,proof⟩ := old.queries i q before
    cases Option.some.inj (goal.symm.trans g)
    refine ⟨c.actual,raw,goal,term,?_,?_⟩
    · rw [installed]; exact match_
    rw [Proven,installed]
    cases changed : c.template with
    | none =>
      obtain ⟨_,_,first,second,oldTerm⟩ := pick opened atRow
      cases Option.some.inj (digit.symm.trans first)
      cases Option.some.inj (slot.symm.trans second)
      cases Option.some.inj (oldTerm.symm.trans t)
      rw [fixed changed render]
      exact proof
    | some templ =>
      obtain ⟨_,g,site,_,checked⟩ := registered_at p atRow
      simp [siteAt,before,Nat.not_lt_of_ge (Nat.le_add_right s.targets.length i)] at site
      subst g
      have offered := (checked c (List.mem_of_getElem? slot)).2
      have app : ∃ f x, c.term = .app f x := by
        simp only [Candidate.confirm,changed,Bool.and_eq_true,Option.any_eq_true] at confirmed
        obtain ⟨_,⟨spine,_⟩,_,_,kind⟩ := confirmed
        split at kind
        · exact ⟨_,_,by assumption⟩
        · contradiction
      rw [Candidate.form,changed] at render
      exact ⟨proof.1,proof.2.1,query_term p valid opened atRow digit slot confirmed changed render
        (registered_app offered app)⟩

#print axioms Problem.draw_answers
end No.LFSequencePlan
