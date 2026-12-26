import RefineSource

/- Normalization requests are complete top-level statements. Keep
   their original tokens and both sides of the final proof request.
   A run of adjacent commands has a single declaration prefix. -/
namespace No.ClassNorm
set_option autoImplicit false
open RefineSource (Expr expression)

structure Command where
  words : List String
  carrier : String
  term : Expr
  parsed : expression 257 words = some (term,[])

def Command.tokens (x : Command) := "%norm" :: x.words ++ [":",x.carrier,";"]

structure Group where
  declarations : List String
  plain : "%norm" ∉ declarations
  commands : List Command

def Group.tokens (g : Group) :=
  g.declarations ++ g.commands.flatMap Command.tokens

structure Layout where
  earlier : List Group
  last : Group
  afterGoal : List Command

def Layout.members (l : Layout) :=
  l.earlier.flatMap Group.declarations ++ l.last.declarations

def Layout.tokens (l : Layout) (goal : List String) :=
  l.earlier.flatMap Group.tokens ++ l.last.tokens ++ goal ++ l.afterGoal.flatMap Command.tokens

private def commands (ts : List String) : Option (List Command × List String) := do
  let mut out := []
  let mut rest := ts
  for _ in [:4097] do
    let "%norm" :: input := rest | return (out.reverse,rest)
    let (words,":" :: carrier :: ";" :: tail) := input.span (· != ":") | failure
    let ⟨(term,[]),parsed⟩ ← (expression 257 words).attach | failure
    out := ⟨words,carrier,term,parsed⟩ :: out
    rest := tail
  failure

-- The caller compares Layout.tokens with the entire original token
-- stream, so malformed or unconsumed statements cannot disappear.
def layout (members afterGoal : List String) : Option Layout := do
  let (after,[]) ← commands afterGoal | failure
  let mut left := 4096-after.length
  let mut earlier := []
  let mut rest := members
  for _ in [:4097] do
    let (decls,tail) := rest.span (· != "%norm")
    let (batch,more) ← commands tail
    guard (batch.length ≤ left)
    if plain : "%norm" ∉ decls then
      let group : Group := ⟨decls,plain,batch⟩
      if more.isEmpty then return ⟨earlier.reverse,group,after⟩
      guard (!batch.isEmpty)
      earlier := group :: earlier
      left := left - batch.length
      rest := more
    else failure
  failure

#print axioms layout
end No.ClassNorm
