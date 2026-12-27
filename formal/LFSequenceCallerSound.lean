import LFSequenceCaller
import LFSequencePlanSound

/- The concrete operands recovered from an emitted %check are the
   same terms as in the typed judgment for that query position. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative.Sequence (Query Realizes)

-- The same caller text recovers the same checked goals and terms.
-- In particular a partial call and its expansion cannot share a line.
theorem Target.display_injective {source path out : String} {xs ys : List Nat}
    (p : Target source path) (left : p.display xs = some out) (right : p.display ys = some out) :
    xs = ys := by
  obtain ⟨a,_,_,first,read⟩ := p.displayed left
  obtain ⟨b,_,_,second,again⟩ := p.displayed right
  cases Option.some.inj (read.symm.trans again)
  apply p.unique a b
  simp [Target.decode,Target.actuals,first,second]

#print axioms Target.display_injective

theorem Target.displayed_answers {source path out : String} {ws : List Nat}
    (t : Target source path) (shown : t.display ws = some out) :
    ∃ gs ts, t.decodePair ws = some (gs,ts) ∧ interpretPair t.s out = some (gs,ts) ∧
      Answers t.s t.problem.start ts gs := by
  obtain ⟨checked,gs,ts,pair,read⟩ := t.displayed shown
  obtain ⟨_,_,opened,valid⟩ := t.opened checked
  have eq := Option.some.inj (opened.symm.trans pair)
  cases eq
  exact ⟨_,_,pair,read,valid⟩

-- This includes a lone final binding. The term read from its line
-- is the term checked under just the preceding declarations.
theorem Target.displayed_binding {source path out : String} {ws : List Nat} {i slot : Nat}
    (p : Target source path) (shown : p.display ws = some out)
    (hit : p.s.targets[i]? = some slot) :
    let s := p.s
    let start := p.problem.start
    ∃ gs ts, p.decodePair ws = some (gs,ts) ∧
    ∃ σ : Eliminators.Signature, ∃ line d t u,
      (out.splitOn "\n")[i]? = some line ∧ s.decls[slot]? = some d ∧
      readBinding ⟨s.decls.take slot,d.name,d.ty,d.binders⟩ (line ++ "\n") = some t ∧
      gs[i]? = some d.ty ∧ ts[i]? = some t ∧
      (∀ j, σ.globals (j+3) = if j < slot then s.decls[j]?.map LFRelative.Entry.ty else none) ∧
      (∀ j, σ.env.body (j+3) =
        if start ≤ j ∧ j < slot then ts[j-start]? else if j < start then s.definitions[j]? else none) ∧
      σ.formed d.ty = some .object ∧
      EventText.Subject.Replay.Has σ t d.ty u ∧ Usage.run u [] = some [] := by
  obtain ⟨gs,ts,pair,read,valid⟩ := p.displayed_answers shown
  obtain ⟨line,t,d,site,term,decl,goal,parsed⟩ := binding_at read hit
  obtain ⟨σ,d',u,slotEq,row,_,rest⟩ := valid.binding (List.getElem?_eq_some_iff.mp hit).choose term
  cases Option.some.inj (hit.symm.trans slotEq)
  cases Option.some.inj (decl.symm.trans row)
  exact ⟨gs,ts,pair,σ,line,d,t,u,site,decl,parsed,goal,term,rest⟩

#print axioms Target.displayed_binding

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
        if start ≤ j ∧ j < start+s.targets.length then ts[j-start]? else if j < start then s.definitions[j]? else none) ∧
      Realizes σ q goal ∧ LFRelative.FormedObject σ goal ∧
      EventText.Subject.Replay.Has σ t goal u ∧ Usage.run u [] = some [] := by
  obtain ⟨gs,ts,pair,read,valid⟩ := p.displayed_answers shown
  obtain ⟨line,goal,t,site,hg,ht,_,parsed⟩ := query_at read hit
  obtain ⟨σ,a,term,u,_,g,e,rest⟩ := valid.query hit
  cases Option.some.inj (hg.symm.trans g)
  cases Option.some.inj (ht.symm.trans e)
  exact ⟨gs,ts,pair,σ,line,goal,t,u,site,parsed,hg,ht,rest⟩

-- The proof at this line also establishes the original ground query
-- using the same definitions and quantitative flow. Computed follows
-- the actual operand trees, including the order of both subterms.
theorem Target.displayed_original {source path out : String} {ws : List Nat} {i : Nat}
    {q : Query} (p : Target source path) (shown : p.display ws = some out)
    (hit : p.s.queries[i]? = some q) (closed : q.arity = 0) :
    let s := p.s
    let start := p.problem.start
    ∃ gs ts, p.decodePair ws = some (gs,ts) ∧
    ∃ σ : Eliminators.Signature, ∃ line goal t u,
      (out.splitOn "\n")[s.targets.length+i]? = some line ∧
      readJudgment (querySite s q) (line ++ "\n") = some (goal,t) ∧
      gs[s.targets.length+i]? = some goal ∧ ts[s.targets.length+i]? = some t ∧
      (∀ j, σ.globals (j+3) = s.decls[j]?.map LFRelative.Entry.ty) ∧
      (∀ j, σ.env.body (j+3) =
        if start ≤ j ∧ j < start+s.targets.length then ts[j-start]? else if j < start then s.definitions[j]? else none) ∧
      (q.arithmetic → LFRelative.Sequence.Computed σ q.goal goal) ∧
      LFRelative.FormedObject σ q.goal ∧ Eliminators.Forward σ.env q.goal goal ∧
      EventText.Subject.Replay.Has σ t goal u ∧
      EventText.Subject.Replay.Has σ t q.goal u ∧ Usage.run u [] = some [] := by
  obtain ⟨gs,ts,pair,σ,line,goal,t,u,site,parsed,hg,ht,globals,bodies,matched,formed,typed,usage⟩ :=
    p.displayed_query shown hit
  obtain ⟨valid,step,original⟩ := matched.original closed formed typed
  refine ⟨gs,ts,pair,σ,line,goal,t,u,site,parsed,hg,ht,globals,bodies,?_,valid,step,typed,original,usage⟩
  intro arithmetic
  rw [Realizes,if_pos closed,if_pos arithmetic] at matched
  exact matched.1

#print axioms Target.displayed_original

section
open LFRelative (Source)
open LFRelative.Readback
open Explicit (Raw)

-- Named readback can recover a variable, a declared global, a lambda
-- or an application. Literal evidence must therefore have passed the
-- sequence's decimal check.
private theorem named_not_literal {s : Source} {line : String} {n : Nat}
    (ok : readProof s line = some (.num n)) : False := by
  unfold readProof at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tree,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨goal,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨t,ty⟩,parsed,eq⟩ := Option.bind_eq_some_iff.mp more
  change some t = some (.num n) at eq
  cases eq
  cases tree with
  | name k =>
    simp [Surface.interpret,lookup,Option.bind_eq_some_iff,asTerm] at parsed
    obtain ⟨_,_,⟨sym,found,_,rfl⟩,_,bad,_⟩ := parsed
    obtain ⟨l,r,parts,_⟩ := List.lookup_eq_some_iff.mp found
    have mem : (k,sym) ∈ s.symbols := by rw [parts]; simp
    rcases List.mem_append.mp mem with builtin | glob
    · simp [LFRelative.builtinSymbols] at builtin
      rcases builtin with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> contradiction
    · obtain ⟨⟨d,i⟩,_,eq⟩ := List.mem_map.mp glob
      cases eq
      contradiction
  | app =>
    simp [Surface.interpret,Option.bind_eq_some_iff,asTerm] at parsed
    obtain ⟨_,shape,_,bad⟩ := parsed
    cases shape <;> simp [Option.bind_eq_some_iff] at bad
  | lam =>
    cases goal <;> simp [Surface.interpret,Option.bind_eq_some_iff] at parsed

-- The exact selected ordinal determines both the declaration and
-- the decimal spelling in the emitted caller.
theorem Target.displayed_natural {source path out : String} {ws : List Nat}
    {gs ts : List Raw} {i slot n : Nat} (t : Target source path)
    (shown : t.display ws = some out) (decoded : t.decodePair ws = some (gs,ts))
    (bind : t.s.targets[i]? = some slot) (selected : ts[i]? = some (.num n)) :
    ∃ d, t.s.decls[slot]? = some d ∧ d.ty = .nat ∧ gs[i]? = some .nat ∧
      n < 2^256 ∧ (toString n).length ≤ 78 ∧
      (out.splitOn "\n")[i]? = some (d.name ++ " = " ++ toString n) := by
  obtain ⟨_,_,_,found,read⟩ := t.displayed shown
  cases Option.some.inj (found.symm.trans decoded)
  obtain ⟨line,_,d,here,term,decl,goal,bound⟩ := binding_at read bind
  cases Option.some.inj (term.symm.trans selected)
  rcases readBinding_cases bound with
    ⟨impossible,_⟩ | old | ⟨impossible,_⟩ | ⟨m,same,kind,_,size,len,spelling⟩
  · contradiction
  · exact False.elim (named_not_literal old)
  · contradiction
  cases same
  change d.ty = .nat at kind
  change line ++ "\n" = d.name ++ " = " ++ toString n ++ "\n" at spelling
  have literal : line = d.name ++ " = " ++ toString n := by
    apply String.ext
    exact List.append_cancel_right (congrArg String.data spelling)
  exact ⟨d,decl,kind,kind ▸ goal,size,len,literal ▸ here⟩

#print axioms Target.displayed_natural
end

-- Exercise every proof selection without assuming the table order.
#guard Id.run do
  let source := "a : type\nx : a\ny : a\np : a -> type\npx : p x\npy : p y\n%query p X"
  let some p := target source "open.no" | return false
  let [row] := p.problem.rows | return false
  let texts := row.filterMap fun c => do
    let full ← p.problem.index [c.actual] [c.term]
    p.display (← p.block.encode full)
  return texts.contains "%check px : (p x)\n" && texts.contains "%check py : (p y)\n"

-- Hidden visibility and the written alias survive a nested substitution.
#guard Id.run do
  let source := "a : type\nx : a\ny : a\nf : a -> a\np : {0 i : a}. a -> type\n\
    yes : p {x} (f y)\n%synth pick : a\n%query p {pick} (f X)"
  let some p := target source "nested.no" | return false
  let .ok out := p.proof none | return false
  return out == "pick = x\n%check yes : (p {pick} (f y))\n"

-- Exercise the binding reader without fixing a search order. A name
-- and a literal remain different terms at the same binding site.
#guard Id.run do
  let some s := LFRelative.Sequence.parse
    "x : nat\np : nat -> type\npy : p 1\n%synth n : nat\n%synth token : p 1\n%query p n"
    | return false
  let [slot,next] := s.targets | return false
  let some scope := site s slot | return false
  let some other := site s next | return false
  let some (.atom x) := readBinding scope "n = x\n" | return false
  let some ([.nat,_,_],[.num 1,_,_]) := interpretPair s "n = 1\ntoken = py\n%check token : (p n)\n"
    | return false
  return renderBinding scope (.atom x) == some "n = x\n" &&
    [0,1,2^256-1].all (fun n =>
      let line := "n = " ++ toString n ++ "\n"
      renderBinding scope (.num n) == some line && readBinding scope line == some (.num n)) &&
    ["01","-1","1_",toString (2^256 : Nat)].all
      (fun t => (readBinding scope ("n = " ++ t ++ "\n")).isNone) &&
    (renderBinding scope (.num (2^256))).isNone &&
    (readBinding other "token = 1\n").isNone &&
    (readBinding scope "m = 1\n").isNone

-- Both proof positions retain the written hidden index. The second
-- domain is rigid too, but it expects evidence of p i, never a number.
#guard Id.run do
  let some s := LFRelative.Sequence.parse
    "p : nat -> type\nq : nat -> type\none : p 1\nuse : {0 i : nat}. p i -o q i\n\
      %synth w : q 1\n%query q 1"
    | return false
  let [slot] := s.targets | return false
  let [q] := s.queries | return false
  let some scope := site s slot | return false
  let binding := fun body => "w = " ++ body ++ "\n"
  let check := fun body => "%check (" ++ body ++ ") : (q 1)\n"
  let body := "use {1} one"
  let some (_,[a,b]) := interpretPair s (binding body ++ check body) | return false
  let .app (.app _ (.num 1)) _ := a | return false
  return a == b && renderBinding scope a == some (binding body) &&
    renderCheck s q q.goal b == some (check body) &&
    ["use 1 one","use {01} one","use {1} 1"].all (fun wrong =>
      (readBinding scope (binding wrong)).isNone && (readCheck s q (check wrong)).isNone)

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

-- An unused comparison premise carries no extra argument or
-- binder tag into the selected caller.
#guard Id.run do
  let src := "win : type\nok : win\nf : lt 1 2 -> win\ng : ne 2 2 -o win\n%query win"
  let some t := target src "unused.no" | return false
  let .ok ws := t.solve | return false
  return t.display ws == some "%check ok : win\n"

-- A decision and a callback are distinct operands. Keep the braces,
-- the callback's binder and the applied lexical head on readback.
#guard Id.run do
  let some s := LFRelative.Sequence.parse
    "u : type\ntoken : type\nlift : (u -o u) -> token\nwin : type\n\
     join : {0 d : lt 1 2} -> token -> win\nfalseCase : lt 2 1 -> win\n%query win"
    | return false
  let [q] := s.queries | return false
  let line := fun t => "%check (" ++ t ++ ") : win\n"
  let good := line "join {decide} (lift (X0 => X0))"
  let some (a,t) := readCheck s q good | return false
  let .app (.app (.atom _) .decide) (.app (.atom _) (.lam (.var 0))) := t | return false
  return renderCheck s q a t == some good &&
    ["join decide (lift (X0 => X0))","join {decide} (lift (X1 => X1))",
      "join {decide} decide","falseCase decide"].all fun bad =>
        (readCheck s q (line bad)).isNone

-- Lexical readback never replaces an alias with the value it denotes.
-- Check a binding and a hidden proof operand against the same prefix.
#guard Id.run do
  let some s := LFRelative.Sequence.parse
    "p : nat -> type\none : p 1\n%synth n : nat\n%synth alias : nat\n\
     %synth ok : lt 0 alias\nstep : {0 d : ne alias 0}. p alias\n%query p alias"
    | return false
  let [_,_,slot] := s.targets | return false
  let [q] := s.queries | return false
  let some scope := site s slot | return false
  let line := "%check (step {decide}) : (p alias)\n"
  let some (goals,[.num 1,.atom _,.decide,term]) :=
    interpretPair s ("n = 1\nalias = n\nok = decide\n" ++ line) | return false
  let some goal := goals.getLast? | return false
  return goal == q.goal && renderCheck s q goal term == some line &&
    renderBinding scope .decide == some "ok = decide\n" &&
    (readBinding scope "ok = decide 1\n").isNone &&
    (readCheck s q "%check (step {decide}) : (p n)\n").isNone

-- A decision is a proof of the selected comparison. A declared
-- hypothesis keeps its own address even for a false literal comparison.
#guard Id.run do
  let some s := LFRelative.Sequence.parse
    "p : nat -> type\none : p 1\ntwo : p 2\n%synth n : nat\n%synth m : nat\n\
     same : lt 2 1\n%query lt 2 1\n%query ne n m\n%query p X"
    | return false
  let [fact,both,user] := s.queries | return false
  let named := "%check same : (lt 2 1)\n"
  let some (a,t) := readCheck s fact named | return false
  let decision := "%check decide : (ne n m)\n"
  -- Lexical checking of the names is independent of the selected
  -- values. Unknown operands alone cannot pass record checking.
  let some (b,.decide) := readCheck s both decision | return false
  return renderCheck s fact a t == some named &&
    renderCheck s both b .decide == some decision &&
    (readCheck s fact "%check decide : (lt 2 1)\n").isNone &&
    (readCheck s user "%check decide : (ne 1 2)\n").isNone &&
    ["ne m n","lt n m","ne n m m","ne {n} m","ne n 2"].all fun wrong =>
      (readCheck s both ("%check decide : (" ++ wrong ++ ")\n")).isNone

-- The two decisions use the same hidden and visible naturals in
-- different orders. The intervening premise shifts both indices.
#guard Id.run do
  let some s := LFRelative.Sequence.parse
    "win : type\ntake : {0 a : nat}. (0 b : nat) -> ne a b -> lt b a -> win\n%query win"
    | return false
  let [q] := s.queries | return false
  let line := fun args => "%check (take " ++ args ++ " decide decide) : win\n"
  let good := line "{3} 2"
  let some (goal,t) := readCheck s q good | return false
  return renderCheck s q goal t == some good &&
    ["{2} 3","{2} 2","3 2","{3} {2}"].all fun args => (readCheck s q (line args)).isNone

-- The same hidden index supports a partial call and an expansion.
-- A nested callback starts after the two enclosing binder slots.
#guard Id.run do
  let some s := LFRelative.Sequence.parseAny
    "u : type\ntoken : type\nstep : {0 i : nat}. lt 1 i -> (u -o u) -> u -o u -o token\n\
     %synth run : u -o u -o token" | return false
  let [slot] := s.targets | return false
  let some scope := site s slot | return false
  let short := "run = step {3} decide (X0 => X0)\n"
  let long := "run = X0 X1 => step {3} decide (X2 => X2) X0 X1\n"
  let some partialCall := readBinding scope short | return false
  let some expanded := readBinding scope long | return false
  let .app (.app (.app (.atom 5) (.num 3)) .decide) (.lam (.var 0)) := partialCall | return false
  return expanded == .lam (.lam (.app (.app partialCall (.var 1)) (.var 0))) &&
    renderBinding scope partialCall == some short && renderBinding scope expanded == some long &&
    ["step 3 decide (X2 => X2)", "step {1} decide (X2 => X2)",
     "step {03} decide (X2 => X2)", "step {3} decide (X0 => X0)"].all fun head =>
      (readBinding scope ("run = X0 X1 => " ++ head ++ " X0 X1\n")).isNone

-- The application retains the visibility of a remaining binder.
#guard Id.run do
  let some s := LFRelative.Sequence.parseAny
    "a : type\np : nat -> type\nhead : (0 n : nat) -> {0 f : a} -> p 3\n\
     %synth use : {0 f : a} -> p 3" | return false
  let [slot] := s.targets | return false
  let some scope := site s slot | return false
  let line := "use = X0 => head 3 {X0}\n"
  let some body := readBinding scope line | return false
  return body == .lam (.app (.app (.atom 5) (.num 3)) (.var 0)) &&
    renderBinding scope body == some line &&
    ["X0 => head 3 X0","X1 => head 3 {X1}","X0 => head 3 {X1}"].all fun wrong =>
      (readBinding scope ("use = " ++ wrong ++ "\n")).isNone

-- Read back the exact syntax, even when swapping the operands
-- preserves every observed value. Erasure does not activate a local.
#guard Id.run do
  let scope := fun q => (⟨[],"f",.pi q .nat .nat,["pi"]⟩ : LFRelative.Source)
  let linear := scope .one
  let line := fun body => "f = X0 => " ++ body ++ "\n"
  let some l := readBinding linear (line "mul X0 0") | return false
  let some r := readBinding linear (line "mul 0 X0") | return false
  unless l != r && renderBinding linear l == some (line "mul X0 0") &&
    renderBinding linear r == some (line "mul 0 X0") do return false
  for q in [Kernel.Grade.one,.many,.zero] do
    for t in Scalar.terms q [0,2^256-1] ++ Scalar.repeats q do
      let some text := renderBinding (scope q) t | return false
      unless readBinding (scope q) text == some t do return false
  unless (readBinding (scope .many) (line "add X0 X0")) ==
    some (.lam (.app (.app .add (.var 0)) (.var 0))) do return false
  return (readBinding (scope .zero) (line "mul X0 X0")).isNone &&
    (readBinding (scope .zero) (line "add X0 0")).isNone &&
    ["0","mul X0 X0","add 01 X0","mul {0} X0","add X1 0","mul X0 " ++ toString (2^256 : Nat)].all
      fun body => (readBinding linear (line body)).isNone

-- Distinct computations can return the same checked operand. The
-- caller keeps the selected literal and every other written field.
#guard Id.run do
  let some s := LFRelative.Sequence.parse
    "a : nat\nb : nat\np : nat -> nat -> type\nok : p a 8\n%synth n : nat\n\
     %query p a (add (mul n 2) 2)\n%query p a (mul (add n 1) 2)" | return false
  let [q,r] := s.queries | return false
  let line := "%check ok : (p a 8)\n"
  let some (goal,proof) := readCheck s q line | return false
  return q.goal != r.goal && q.pattern != r.pattern && readCheck s r line == some (goal,proof) &&
    renderCheck s q goal proof == some line && renderCheck s r goal proof == some line &&
    (readCheck s q "%check ok : (p b 8)\n").isNone &&
    (readCheck s q "%check ok : (p a n)\n").isNone

-- A hole cannot make a numeral inhabit an unrelated opaque type.
#guard ((target "a : type\np : a -> type\nyes : p 1\n%query p _" "domain.no").bind
  fun p => (p.proof none).toOption).isNone

#print axioms Target.displayed_answers
#print axioms Target.displayed_query
end No.LFSequencePlan
