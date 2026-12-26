import RefineSource

/- A law introduces a motive and a dependent case proof together. Keep
   the erased and linear binder grades, the full open expression and the
   original order of all case arms for checking the source boundary. -/
namespace No.ClassLaw
set_option autoImplicit false
open RefineSource (Expr expression)

inductive Witness where
  | refl
  | identity (marked : Bool) (pred arg : String)

structure Arm where
  label : String
  witness : Witness

def Arm.intro (a : Arm) : Foundation.Intro :=
  ⟨false,match a.witness with | .refl => false | .identity .. => true⟩

private def mark (b : Bool) (s : String) := if b then [s] else []

def Arm.tokens (carrier : String) (a : Arm) :=
  [a.label,"=>"] ++ match a.witness with
    | .refl => ["refl",carrier,a.label]
    | .identity b p x => mark b "λ" ++ [p,x,"=>",x]

-- A closed candidate cannot capture the erased argument of its motive.
-- Use the same bounded application fragment as class action replay.
private def free (name : String) : Nat → Expr → Bool
  | n+1,.app f x => free name n f && free name n x
  | _+1,.name x => x != name
  | _,_ => false

def avoids (name : String) := free name 256

private def binderName (x : String) := LFSyntax.identifier x && x != "_"

def Witness.safe (carrier subject label : String) : Witness → Bool
  | .refl => !["refl",carrier,label].contains subject
  | .identity _ p x => binderName p && binderName x && p != x

structure Law where
  motive : String
  name : String
  carrier : String
  domain : String
  binder : String
  index : String
  subject : String
  marks : Bool × Bool × Bool × Bool
  words : List String
  fn : Expr
  arms : List Arm
  parsed : expression 257 words = some
    (.app (.app (.app (.name "eq") (.name carrier)) (.app fn (.name binder))) (.name binder),[])
  free : avoids binder fn
  lexical : LFSyntax.constantName motive ∧ LFSyntax.constantName name ∧
    binderName domain ∧ binderName binder ∧ binderName index ∧ binderName subject ∧
    binder ≠ "eq" ∧ binder ≠ carrier ∧ index ≠ motive ∧ subject ≠ motive
  safe : ∀ a ∈ arms, a.witness.safe carrier subject a.label

def Law.tokens (l : Law) :=
  [l.motive,":"] ++ mark l.marks.1 "Π" ++ ["0",l.domain,":",l.carrier,".","type","="] ++
    mark l.marks.2.1 "λ" ++ [l.binder,"=>"] ++ l.words ++ [";",l.name,":"] ++
    mark l.marks.2.2.1 "Π" ++ ["1",l.index,":",l.carrier,".",l.motive,l.index,"="] ++
    mark l.marks.2.2.2 "λ" ++ [l.subject,"=>","case",l.subject,"return",l.motive,"of","<arms>"] ++
    List.intercalate ["<arm>"] (l.arms.map (Arm.tokens l.carrier)) ++ ["<endcase>",";"]

private def optional (token : String) : List String → Bool × List String
  | x::xs => if x == token then (true,xs) else (false,x::xs)
  | [] => (false,[])

private def arm (carrier label : String) (ts : List String) : Option Arm := do
  match ts with
  | ["refl",a,x] =>
    guard (a == carrier && x == label)
    return ⟨label,.refl⟩
  | _ =>
    let (marker,[p,x,"=>",y]) := optional "λ" ts | failure
    guard (x == y)
    return ⟨label,.identity marker p x⟩

private def casesAt (a : String) (ts : List String) :
    Option (List Arm × List String) := do
  let mut arms := []
  let mut input := ts
  for _ in [:256] do
    let label :: "=>" :: rhs := input | failure
    let (body,stop :: tail) := rhs.span fun x => x != "<arm>" && x != "<endcase>" | failure
    arms := (← arm a label body) :: arms
    if stop == "<endcase>" then
      let ";" :: rest := tail | failure
      return (arms.reverse,rest)
    input := tail
  failure

private def pair (ts : List String) : Option (Law × List String) := do
  let m :: ":" :: more := ts | failure
  let (mPi,"0"::dom::":"::a::"."::"type"::"="::more) := optional "Π" more | failure
  let (mLam,x::"=>"::more) := optional "λ" more | failure
  let (words,";"::name::":"::more) := more.span (· != ";") | failure
  let (pPi,"1"::i::":"::arg::"."::result::v::"="::more) := optional "Π" more | failure
  guard (arg == a && result == m && v == i)
  let (pLam,y::"=>"::"case"::z::"return"::family::"of"::"<arms>"::more) :=
    optional "λ" more | failure
  guard (y == z && family == m)
  let (arms,tail) ← casesAt a more
  if lexical : LFSyntax.constantName m ∧ LFSyntax.constantName name ∧
      binderName dom ∧ binderName x ∧ binderName i ∧ binderName y ∧
      x ≠ "eq" ∧ x ≠ a ∧ i ≠ m ∧ y ≠ m then
    if safe : ∀ b ∈ arms, b.witness.safe a y b.label then
      let ⟨(term,[]),parsed⟩ ← (expression 257 words).attach | failure
      match term with
      | .app (.app (.app (.name "eq") (.name t)) (.app f (.name u))) (.name w) =>
        if ok : t = a ∧ u = x ∧ w = x ∧ avoids x f then
          return (⟨m,name,a,dom,x,i,y,(mPi,mLam,pPi,pLam),words,f,arms,
            by rw [ok.1,ok.2.1,ok.2.2.1] at parsed; exact parsed,ok.2.2.2,lexical,safe⟩,tail)
      | _ => failure
  failure

-- Ordinary class members cannot introduce a named type family body.
-- Split at a declaration boundary and consume the complete suffix.
private def begins : List String → Bool
  | _::":"::ts =>
    match (optional "Π" ts).2 with
    | "0"::_::":"::_::"."::"type"::"="::_ => true
    | _ => false
  | _ => false

def separate (ts : List String) : Option (List String × List Law) := do
  let mut input := ts
  let mut boundary := true
  let mut prior := []
  for x in ts do
    if boundary && begins input then break
    prior := x :: prior
    boundary := x == ";"
    input := input.tail
  let mut laws := []
  for _ in [:2049] do
    if input.isEmpty then return (prior.reverse,laws.reverse)
    let (law,tail) ← pair input
    laws := law :: laws
    input := tail
  failure

#print axioms Law.tokens
#print axioms separate
end No.ClassLaw
