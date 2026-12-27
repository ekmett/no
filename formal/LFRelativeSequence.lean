import LFRelativeSource

/- A query checks a judgment at the completed signature. Its event
   ordinal follows the declaration slots, but it never adds a name. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)

structure Query where
  goal : Raw
  pattern : String

structure Schedule where
  decls : List Entry
  targets : List Nat
  queries : List Query

def Schedule.slots (s : Schedule) :=
  s.targets ++ List.range' s.decls.length s.queries.length

#print axioms Schedule.slots

-- The ground ANF pattern has a pair of parentheses at every
-- global call, including nullary names. Resolve all spellings in
-- the same checked source table as the explicit application.
def pattern (c : Context) : Raw → List String → Option String
  | .atom (i+3),args => do
    let name := (← c.decls[i]?).name
    let (j,params) ← c.names[name]?
    guard (j = i ∧ args.length = params.length)
    return "(" ++ String.intercalate " " (name :: args) ++ ")"
  | .app f x,args => do pattern c f ((← pattern c x [])::args)
  | _,_ => none

def requests (c : Context) : List (List String) → Nat → Option (List Query)
  | [],_ => some []
  | fields::more,left => do
    guard (fields.head? ≠ some "all" ∧ "public" ∉ fields)
    let (t,[";"]) ← Syntax.expression c.names [] 257 (fields ++ [";"]) | failure
    guard (t.nodes ≤ left)
    let row ← pattern c t.raw []
    return ⟨t.raw,"query " ++ row⟩ :: (← requests c more (left-t.nodes))

def splitQuery (fields : List String) : Option (List String × List String) := do
  let (body,";"::tail) := fields.span (· != ";") | failure
  return (body,tail)

-- Buffer query fields, not judgments. A query can precede names
-- that it uses. A declaration or binding still sees only its prefix.
private def steps : Nat → Context → List Nat → List (List String) → List String → Option Schedule
  | _,c,ids,pending,[] => do
    guard (pending ≠ [] ∨ (2 ≤ ids.length ∧ ids.head? = some (c.decls.size - 1)))
    return ⟨c.decls.toList,ids.reverse,← requests c pending.reverse c.budget⟩
  | n+1,c,ids,pending,command::fields =>
    if command = "%query" then do
      let (body,tail) ← splitQuery fields
      steps n c ids (body::pending) tail
    else if command = "%synth" then do
      let name::":"::body := fields | failure
      let (t,rest) ← c.row name body true
      steps n (c.add name t) (c.decls.size::ids) pending rest
    else do
      let ":"::body := fields | failure
      let (t,tail) ← c.row command body true
      steps n (c.add command t) ids pending tail
  | _,_,_,_,_ => failure

def parse (src : String) : Option Schedule := do
  guard (src.utf8ByteSize ≤ 262144)
  steps 4097 {} [] [] (LFSyntax.tokens src)

-- Graph-free finite selectors currently cover binding goals alone.
def bindings (src : String) := (parse src).filter (·.queries.isEmpty)

theorem bindings_iff {src s} : bindings src = some s ↔ parse src = some s ∧ s.queries = [] := by
  unfold bindings
  cases parse src <;> simp [Option.filter]
  grind

#print axioms bindings_iff

inductive Requested (c : Context) : List (List String) → Nat → List Query → Prop where
  | done {left} : Requested c [] left []
  | ask {fields : List String} {more left} {t : Syntax.Term} {row qs}
      (single : fields.head? ≠ some "all" ∧ "public" ∉ fields)
      (written : Syntax.expression c.names [] 257 (fields ++ [";"]) = some (t,[";"]))
      (small : t.nodes ≤ left) (raw : pattern c t.raw [] = some row)
      (tail : Requested c more (left-t.nodes) qs) :
      Requested c (fields::more) left (⟨t.raw,"query " ++ row⟩::qs)

theorem requested_iff {c : Context} {xs : List (List String)} {left : Nat} {qs : List Query} :
    requests c xs left = some qs ↔ Requested c xs left qs := by
  constructor
  · intro h
    induction xs generalizing left qs with
    | nil => cases h; exact .done
    | cons fields rest ih =>
      rw [requests] at h
      obtain ⟨_,single,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,term,more⟩ := Option.bind_eq_some_iff.mp h
      split at more <;> try contradiction
      simp [guard,Option.bind_eq_some_iff] at more
      obtain ⟨small,row,hit,tail,suffix,rfl⟩ := more
      exact .ask (by simpa [guard] using single) term small hit (ih suffix)
  · intro h
    induction h with
    | done => rfl
    | ask legal written small raw _ ih =>
      simp [requests,guard,legal,written,small,raw,ih]

inductive Ordered : Nat → Context → List Nat → List (List String) → List String → Schedule → Prop where
  | done {n} {c : Context} {ids : List Nat} {pending : List (List String)} {qs}
      (last : pending ≠ [] ∨ (2 ≤ ids.length ∧ ids.head? = some (c.decls.size - 1)))
      (answers : Requested c pending.reverse c.budget qs) :
      Ordered n c ids pending [] ⟨c.decls.toList,ids.reverse,qs⟩
  | query {n c ids pending fields body tail s} (split : splitQuery fields = some (body,tail))
      (next : Ordered n c ids (body::pending) tail s) :
      Ordered (n+1) c ids pending ("%query"::fields) s
  | goal {n c ids pending name body t tail s} (w : Written c name body t true)
      (next : Ordered n (c.add name t) (c.decls.size::ids) pending tail s) :
      Ordered (n+1) c ids pending ("%synth"::name::":"::(body ++ ";"::tail)) s
  | decl {n c ids pending name body t tail s} (w : Written c name body t true)
      (next : Ordered n (c.add name t) ids pending tail s) :
      Ordered (n+1) c ids pending (name::":"::(body ++ ";"::tail)) s

structure Parsed (src : String) (s : Schedule) : Prop where
  bounded : src.utf8ByteSize ≤ 262144
  rows : Ordered 4097 {} [] [] (LFSyntax.tokens src) s

variable {n : Nat} {c : Context} {ids : List Nat} {pending : List (List String)}
  {tokens : List String} {s : Schedule}

private theorem ordered_iff :
    steps n c ids pending tokens = some s ↔ Ordered n c ids pending tokens s := by
  constructor
  · intro ok
    induction n,c,ids,pending,tokens using steps.induct with
    | case1 _ _ _ _ =>
      rw [steps.eq_def] at ok
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨good,_,asked,rfl⟩ := ok
      exact .done (by grind) (requested_iff.mp asked)
    | case2 _ _ _ _ _ ih =>
      rw [steps.eq_def] at ok
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨body,tail,split,more⟩ := ok
      exact .query split (ih body tail more)
    | case3 _ _ _ _ _ _ _ ih =>
      rw [steps.eq_def] at ok
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨t,rest,got,more⟩ := ok
      obtain ⟨_,rfl,w⟩ := row_iff.mp got
      exact .goal w (ih t rest more)
    | case4 _ _ _ _ _ bad _ =>
      rw [steps.eq_def] at ok
      simp at ok
    | case5 _ _ _ _ _ no1 no2 _ ih =>
      rw [steps.eq_def] at ok
      simp [no1,no2,Option.bind_eq_some_iff] at ok
      obtain ⟨t,rest,got,more⟩ := ok
      obtain ⟨_,rfl,w⟩ := row_iff.mp got
      exact .decl w (ih t rest more)
    | case6 _ _ _ _ _ _ no1 no2 bad =>
      rw [steps.eq_def] at ok
      simp [no1,no2] at ok
    | case7 _ _ _ _ _ empty command =>
      rw [steps.eq_def] at ok
      split at ok <;> first | contradiction | grind
  · intro h
    induction h with
    | done last asked =>
      rw [steps.eq_def]
      simp [last,guard,requested_iff.mpr asked]
    | query split _ ih =>
      rw [steps.eq_def]
      simp [split,ih]
    | goal w _ ih =>
      rw [steps.eq_def]
      simp [row_iff.mpr ⟨_,rfl,w⟩,ih]
    | @decl _ _ _ _ name _ _ _ _ w _ ih =>
      have legal := w.legal
      have a : name ≠ "%query" := by rintro rfl; contradiction
      have b : name ≠ "%synth" := by rintro rfl; contradiction
      rw [steps.eq_def]
      simp [a,b,row_iff.mpr ⟨_,rfl,w⟩,ih]

theorem parse_iff {src} : parse src = some s ↔ Parsed src s := by
  simp [parse,guard,Option.bind_eq_some_iff,ordered_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.bounded,h.rows⟩⟩

#print axioms parse_iff
end No.LFRelative.Sequence
