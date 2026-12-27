import LFSequenceCaller
import LFSequencePlanSound

/- The concrete operands recovered from an emitted %check are the
   same terms as in the typed judgment for that query position. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative.Sequence (Query Realizes)

theorem Target.displayed_answers {source path out : String} {ws : List Nat}
    (t : Target source path) (shown : t.display ws = some out) :
    ∃ gs ts, t.decodePair ws = some (gs,ts) ∧ interpretPair t.s out = some (gs,ts) ∧
      Answers t.s t.problem.start ts gs := by
  obtain ⟨checked,gs,ts,pair,read⟩ := t.displayed shown
  obtain ⟨terms,goals,decoded,actuals,valid⟩ := t.answers checked
  have eq : (goals,terms) = (gs,ts) := by
    simpa [Target.decodePair,decoded,actuals] using pair
  cases eq
  exact ⟨_,_,pair,read,valid⟩

theorem Target.displayed_query {source path out : String} {ws : List Nat} {i : Nat}
    {q : Query} (p : Target source path) (shown : p.display ws = some out)
    (hit : p.s.queries[i]? = some q) :
    let s := p.s
    let start := p.problem.start
    ∃ gs ts, p.decodePair ws = some (gs,ts) ∧
    ∃ σ : Eliminators.Signature, ∃ line goal t u,
      (out.splitOn "\n")[s.targets.length+i]? = some line ∧
      readJudgment (querySite s q) (line ++ "\n") = some (goal,t) ∧
      gs[s.targets.length+i]? = some goal ∧ ts[s.targets.length+i]? = some t ∧
      (∀ j, σ.globals (j+3) = s.decls[j]?.map LFRelative.Entry.ty) ∧
      (∀ j, σ.env.body (j+3) =
        if start ≤ j ∧ j < start+s.targets.length then ts[j-start]? else none) ∧
      Realizes σ q goal ∧ σ.formed goal = some .object ∧
      EventText.Subject.Replay.Has σ t goal u ∧ Usage.run u [] = some [] := by
  obtain ⟨gs,ts,pair,read,valid⟩ := p.displayed_answers shown
  obtain ⟨line,goal,t,site,hg,ht,_,parsed⟩ := query_at read hit
  obtain ⟨σ,a,term,u,_,g,e,rest⟩ := valid.query hit
  cases Option.some.inj (hg.symm.trans g)
  cases Option.some.inj (ht.symm.trans e)
  exact ⟨gs,ts,pair,σ,line,goal,t,u,site,parsed,hg,ht,rest⟩

-- Exercise every proof selection without assuming the table order.
#guard Id.run do
  let source := "a : type\nx : a\ny : a\np : a -> type\npx : p x\npy : p y\n%query p X"
  let some p := target source "open.no" | return false
  let [row] := p.problem.rows | return false
  let texts := (List.range row.length).filterMap fun i =>
    (p.block.encode (p.problem.reduced.lift [i])).bind p.display
  return texts.contains "%check px : (p x)\n" && texts.contains "%check py : (p y)\n"

-- Hidden visibility and the written alias survive a nested substitution.
#guard Id.run do
  let source := "a : type\nx : a\ny : a\nf : a -> a\np : {0 i : a}. a -> type\n\
    yes : p {x} (f y)\n%synth pick : a\n%query p {pick} (f X)"
  let some p := target source "nested.no" | return false
  let .ok out := p.proof none | return false
  return out == "pick = x\n%check yes : (p {pick} (f y))\n"

-- Read and reprint a supplied instance, independently of proof search
-- order. A hidden zero and a full-width numeral occupy distinct slots.
#guard Id.run do
  let high := toString (2^256-1 : Nat)
  let some s := LFRelative.Sequence.parse
    ("p : {0 i : nat}. nat -> type\nyes : p {0} " ++ high ++ "\n%query p {X} _")
    | return false
  let [q] := s.queries | return false
  let line := fun n => "%check yes : (p {" ++ n ++ "} " ++ high ++ ")\n"
  let some (goal,term) := readCheck s q (line "0") | return false
  let .app (.app _ (.num 0)) (.num n) := goal | return false
  return n+1 == 2^256 && renderCheck s q goal term == some (line "0") &&
    ["00","0x","0_"].all fun bad => (readCheck s q (line bad)).isNone

-- A hole cannot make a numeral inhabit an unrelated opaque type.
#guard ((target "a : type\np : a -> type\nyes : p 1\n%query p _" "domain.no").bind
  fun p => (p.proof none).toOption).isNone

#print axioms Target.displayed_answers
#print axioms Target.displayed_query
end No.LFSequencePlan
