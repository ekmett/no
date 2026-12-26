import ClassLawSyntax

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
  laws : List ClassLaw.Law
  commands : List Command

def Group.tokens (g : Group) :=
  g.declarations ++ g.laws.flatMap ClassLaw.Law.tokens ++ g.commands.flatMap Command.tokens

-- After a dependent block, only more laws and normalization commands
-- can precede the final claim. Thus all laws share one class signature.
def ordered : List Group → Bool
  | [] => true
  | g::gs => if g.laws.isEmpty then ordered gs else gs.all (·.declarations.isEmpty)

structure Layout where
  earlier : List Group
  last : Group
  afterGoal : List Command
  stable : ordered (earlier ++ [last])

def Layout.laws (l : Layout) :=
  (l.earlier ++ [l.last]).flatMap Group.laws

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
    let (members,laws) ← ClassLaw.separate decls
    if plain : "%norm" ∉ members then
      let group : Group := ⟨members,plain,laws,batch⟩
      if more.isEmpty then
        if stable : ordered (earlier.reverse ++ [group]) then
          return ⟨earlier.reverse,group,after,stable⟩
        failure
      guard (!batch.isEmpty)
      earlier := group :: earlier
      left := left - batch.length
      rest := more
    else failure
  failure


-- A dependent law may be followed by further laws or commands. The
-- ordinary declarations used to check it are precisely its prefix.
private theorem sealed {before : List Group} {g : Group} {after}
    (ok : ordered (before ++ g::after)) (has : g.laws ≠ []) :
    after.flatMap Group.declarations = [] := by
  have empty : ∀ gs : List Group, gs.all (·.declarations.isEmpty) →
      gs.flatMap Group.declarations = [] := by
    intro gs hit
    simpa [List.flatMap_eq_nil_iff,List.all_eq_true] using hit
  induction before with
  | nil =>
    simp only [List.nil_append,ordered] at ok
    split at ok
    · next eq => exact False.elim (has (List.isEmpty_iff.mp eq))
    · exact empty _ ok
  | cons f fs ih =>
    simp only [List.cons_append,ordered] at ok
    split at ok
    · exact ih ok
    · apply empty
      exact List.all_eq_true.mpr fun x hx =>
        List.all_eq_true.mp ok x (List.mem_append_right fs (.tail _ hx))

theorem Layout.prefixAt {l : Layout} {law} (hit : law ∈ l.laws) :
    ∃ before g after, l.earlier ++ [l.last] = before ++ g::after ∧ law ∈ g.laws ∧
      l.members = before.flatMap Group.declarations ++ g.declarations := by
  obtain ⟨g,member,inside⟩ := List.mem_flatMap.mp hit
  obtain ⟨before,after,eq⟩ := List.append_of_mem member
  have stable := l.stable
  rw [eq] at stable
  have rest := sealed stable (List.ne_nil_of_mem inside)
  refine ⟨_,g,_,eq,inside,?_⟩
  have parts : l.members = (l.earlier ++ [l.last]).flatMap Group.declarations := by
    simp [Layout.members]
  rw [parts,eq,List.flatMap_append,List.flatMap_cons,rest,List.append_nil]

#print axioms Layout.prefixAt
#print axioms layout
end No.ClassNorm
