import LFRelativeReadback

/- Parse the writer's exact token grammar from right to left. At each
   depth an arrow changes the preceding names from operands to binders.
   A matched pair of delimiters contributes exactly one operand. -/
namespace No.LFRelative.Readback.Surface
set_option autoImplicit false
open LFSyntax (identifier)

private abbrev Args := List (Bool × Surface)
private abbrev Stack := List (Bool × Args)

private inductive Row where
  | args (xs : Args)
  | binders (body : Surface)

private abbrev State := Option (Row × Stack)

private def applyAll (head : Surface) (xs : Args) :=
  xs.foldl (fun f x => app x.1 f x.2) head

private def finish : State → Option (Surface × Stack)
  | some (.args ((false,.name n) :: xs),s) => some (applyAll (.name n) xs,s)
  | some (.binders body,s) => some (body,s)
  | _ => none

private def enter (hidden : Bool) : State → State
  | some (.args xs,s) => some (.args [],(hidden,xs)::s)
  | _ => none

private def leave (hidden : Bool) (state : State) : State := do
  let (x,(flag,xs)::s) ← finish state | failure
  guard (hidden = flag)
  return (.args ((hidden,x)::xs),s)

private def step (token : String) (state : State) : State :=
  if identifier token then
    state.map fun (row,s) => match row with
      | .args xs => (.args ((false,.name token)::xs),s)
      | .binders b => (.binders (.lam token b),s)
  else if token = "=>" then (finish state).map fun (b,s) => (.binders b,s)
  else if token = ")" then enter false state
  else if token = "}" then enter true state
  else if token = "(" then leave false state
  else if token = "{" then leave true state
  else none

private def scan (ts : List String) : State := ts.foldr step (some (.args [],[]))

private theorem cons (n : String) (ts : List String) :
    scan (n::ts) = step n (scan ts) := rfl

private theorem group {hidden : Bool} {xs : Args} {s : Stack} {ts : List String} {x : Surface}
    (seen : finish (scan ts) = some (x,(hidden,xs)::s)) :
    scan ((if hidden then "{" else "(")::ts) = some (.args ((hidden,x)::xs),s) := by
  cases hidden <;> rw [cons] <;>
    change leave _ (scan ts) = _ <;> simp [leave,seen,guard]

-- A spine can be read before any pending operands. A lambda occupies
-- its entire group, so no unparenthesized application follows it.
private theorem collect {t : Surface} (valid : t.valid) (tail : List String)
    (xs : Args) (s : Stack) (prior : scan tail = some (.args xs,s))
    (room : t.lambda = false ∨ xs = []) :
    finish (scan (t.emit tail)) = some (applyAll t xs,s) ∧
      (t.lambda = true → scan (t.emit tail) = some (.binders t,s)) := by
  induction t generalizing tail xs s with
  | name n =>
    change identifier n = true at valid
    simp [emit,cons,prior,step,valid,finish,lambda]
  | lam n b ih =>
    obtain ⟨ok,body⟩ := valid
    obtain rfl : xs = [] := room.resolve_left (by simp [lambda])
    have middle := ih body tail [] s prior (.inr rfl)
    have ready : scan (if b.lambda then b.emit tail else "=>" :: b.emit tail) =
        some (.binders b,s) := by
      split
      · exact middle.2 ‹_›
      · rw [cons]
        change (finish (scan (b.emit tail))).map _ = _
        rw [middle.1]
        rfl
    simp [emit,cons,ready,step,ok,finish,applyAll]
  | app h f x hf hx =>
    obtain ⟨flat,fn,arg⟩ := valid
    let rest := if h then "{" :: emit x ("}"::tail)
      else if x.atomic then emit x tail else "(" :: emit x (")"::tail)
    have next : scan rest = some (.args ((h,x)::xs),s) := by
      have packed (hidden : Bool) :
          scan ((if hidden then "{" else "(") ::
            x.emit ((if hidden then "}" else ")")::tail)) =
              some (.args ((hidden,x)::xs),s) := by
        apply group
        exact (hx arg _ [] _ (by cases hidden <;> rw [cons,prior] <;> rfl) (.inr rfl)).1
      cases h with
      | true => exact packed true
      | false =>
        by_cases bare : x.atomic
        · cases x <;> try contradiction
          rename_i n
          change identifier n = true at arg
          change scan (n::tail) = _
          simp [cons,step,prior,arg]
        · simpa only [rest,Bool.false_eq_true,if_false,if_neg bare] using packed false
    exact ⟨(hf fn _ _ _ next (.inl flat)).1,by simp [lambda]⟩

private def validDec : (t : Surface) → Decidable t.valid
  | .name n => inferInstanceAs (Decidable (identifier n = true))
  | .lam n b =>
    letI := validDec b
    inferInstanceAs (Decidable (identifier n = true ∧ b.valid))
  | .app _ f x =>
    letI := validDec f
    letI := validDec x
    inferInstanceAs (Decidable (f.lambda = false ∧ f.valid ∧ x.valid))

-- Match the emitted spelling exactly. Parentheses around a bare
-- name or two arrows within one binder group change that spelling.
def parse (ts : List String) : Option Surface := do
  let (t,[]) ← finish (scan ts) | failure
  letI := validDec t
  guard (t.valid ∧ t.tokens = ts)
  return t

-- The sequence caller also has expected-type-only operands. Keep
-- their exact token in the argument stack. The caller must still
-- check the operand against its domain and compare the full spelling.
def sequenceTree (ts : List String) : Option Surface := do
  let advance := fun (token : String) (st : State) =>
    if token == "decide" || token.front.isDigit then
      match st with
      | some (.args xs,s) => some (.args ((false,.name token)::xs),s)
      | _ => none
    else step token st
  let (t,[]) ← finish (ts.foldr advance (some (.args [],[]))) | failure
  return t

#print axioms sequenceTree

theorem parse_tokens {t : Surface} (ok : t.valid) : parse t.tokens = some t := by
  have read : finish (scan t.tokens) = some (t,[]) :=
    (collect ok [] [] [] rfl (.inr rfl)).1
  simp [parse,read,guard,ok]

theorem parse_iff {ts : List String} {t : Surface} :
    parse ts = some t ↔ t.valid ∧ t.tokens = ts := by
  constructor
  · intro hit
    obtain ⟨⟨u,_|_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    · obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj (show some u = some t from eq)
      simpa [guard] using ok
    · contradiction
  · rintro ⟨ok,rfl⟩
    exact parse_tokens ok

theorem tokens_inj {a b : Surface} (va : a.valid) (vb : b.valid) (h : a.tokens = b.tokens) :
    a = b := by
  have result := parse_tokens va
  rw [h,parse_tokens vb] at result
  exact (Option.some.inj result).symm

-- Repeated operands stay in order. The two uses of X have
-- different visibility.
#guard Id.run do
  let x := name "X"
  let y := name "Y"
  let body := app false (app true (app false (name "f") x) x)
    (app false (name "g") y)
  let expr := lam "X" (lam "Y" (app true body (lam "Z" (app false (name "h") (name "Z")))))
  let ts := ["X","Y","=>","f","X","{","X","}","(","g","Y",")","{","Z","=>","h","Z","}"]
  return expr.tokens == ts && parse ts == some expr &&
    (parse ["f","{","X",")"]).isNone && (parse ["f","(","X",")"]).isNone &&
    (parse ["X","=>","Y","=>","X"]).isNone && (parse ["f","{","}"]).isNone &&
    (parse ["(","X","=>","X",")","Y"]).isNone

#print axioms parse_tokens
#print axioms parse_iff
#print axioms tokens_inj
end No.LFRelative.Readback.Surface

namespace No.LFRelative.Readback
set_option autoImplicit false
open Explicit (Raw)

-- A fresh lexical lookup. Bound names use the nearest binder, while
-- free names use the source list directly, independent of writer slots.
def lookup (s : Source) (ctx : List Shape) (name : String) : Option (Raw × Shape) :=
  match ((List.range ctx.length).reverse.map binder).idxOf? name with
  | some i => return (.var i,← ctx[i]?)
  | none => do
    let g ← s.symbols.lookup name
    return (g.head,← shape g.ty g.binders)

def asTerm (want : Option Shape) (e : Raw) (actual : Shape) :=
  if compatible want actual then some (e,actual) else none

-- Accept exactly the printed sequence of explicit and hidden operands.
-- Nothing is synthesized at a missing application or a missing lambda.
def Surface.interpret (s : Source) :
    List Shape → Option Shape → Surface → Option (Raw × Shape)
  | ctx,want,.name n => do
    let (t,ty) ← lookup s ctx n
    asTerm want t ty
  | ctx,want,.app hidden f x => do
    let (fn,.pi marked dom cod) ← interpret s ctx none f | failure
    guard (marked = hidden)
    let (arg,_) ← interpret s ctx (some dom) x
    asTerm want (.app fn arg) cod
  | ctx,some (.pi hidden dom cod),.lam n body => do
    guard (n = binder ctx.length)
    let (inner,_) ← interpret s (dom::ctx) (some cod) body
    return (.lam inner,.pi hidden dom cod)
  | _,_,.lam .. => none

def readProof (s : Source) (out : String) : Option Raw := do
  let name :: "=" :: rest := LFSyntax.tokens out | failure
  guard (name = s.name ∧ rest.getLast? = some ";")
  let syntaxTree ← Surface.parse rest.dropLast
  let goal ← goalShape s
  return (← syntaxTree.interpret s [] (some goal)).1

#print axioms readProof
end No.LFRelative.Readback
