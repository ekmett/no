import OpenLawAssembly

/- Both sides of an open law use the same service. Keep every argument
   position and the original projection path. The proof checks under
   the erased law telescope. The calls must also work under live grades. -/
namespace No.OpenLaw.Related
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Forward instantiate apps variables)
open EventText.Subject.Replay (Has wrap checked)
open EventText (closeLams)

variable {q : Request} {s : Service q} {a t x y : Raw}

def active (s : Service q) :=
  {(declare s.signature s.expanded.dataRaw) with locals := s.context.locals}

def Usable (s : Service q) (a t : Raw) :=
  ∃ u, Has (active s) t a u ∧ Usage.run (wrap s.binders u) [] = some []

structure Call (s : Service q) (a t : Raw) where
  path : Path
  args : List Raw
  original : t = observe path (apps (.atom callerKey) args)
  slots : args.Perm (variables s.binders.length 0)
  result : ∃ b, component path s.result = some b ∧ instantiate args.reverse 0 b = a
  typed : Usable s a t

private def focus : Raw → Path → Path × Raw
  | .proj side x,ps => focus x (side::ps)
  | x,ps => (ps,x)

private def call (s : Service q) (a t : Raw) : Option (Call s a t) := do
  let (ps,f) := focus t []
  let (.atom name,xs) := Eliminators.spine f | failure
  guard (name = callerKey ∧ xs.length = s.binders.length)
  let ⟨b,result⟩ ← (component ps s.result).attach
  if h : xs.Perm (variables s.binders.length 0) ∧ t = observe ps (apps (.atom callerKey) xs) then
    if same : instantiate xs.reverse 0 b = a then
      let ⟨u,ok⟩ ← (EventText.Subject.Replay.check (active s) a t).attach
      if paid : Usage.run (wrap s.binders u) [] = some [] then
        return ⟨ps,xs,h.2,h.1,⟨b,result,same⟩,u,checked ok,paid⟩
  failure

-- A constant side is an ordinary scoped neutral checked with exactly
-- the same resource policy as an independently chosen result leaf.
inductive Side (s : Service q) (a t : Raw) where
  | selected (c : Call s a t)
  | constant (valid : s.Branch a t) (plain : ClassEvaluation.neutral s.binders.length t)

def side (s : Service q) (a t : Raw) : Option (Side s a t) := do
  if plain : ClassEvaluation.neutral s.binders.length t then
    let ⟨valid⟩ ← s.branch a t
    return .constant valid plain
  return .selected (← call s a t)

def Side.path : Side s a t → Option Path
  | .selected c => some c.path
  | .constant .. => none

def Side.steps : Side s a t → Nat
  | .constant .. => 1
  | .selected c => s.binders.length + c.path.length + 2

def Side.value : Side s a t → Raw → Raw
  | .constant ..,_ => t
  | .selected c,e => instantiate c.args.reverse 0 e

def Side.run : Side s a t → Raw → Option Raw
  | .constant ..,_ => some t
  | .selected c,body => (select c.path body).map (instantiate c.args.reverse 0)

theorem Side.forward {body value} {e : Side s a t} (hit : e.run body = some value) :
    Forward (s.after body).env t value := by
  cases e with
  | constant => cases hit; exact .refl
  | selected c =>
    obtain ⟨leaf,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨path,args,rfl,slots,_⟩ := c
    exact observe_applied (key:=callerKey) (n:=s.binders.length) rfl
      (by simpa [variables] using slots.length_eq) found

structure Test (s : Service q) (c : Claim) where
  prepared : Prepared (declare s.signature s.expanded.dataRaw) c
  domains : prepared.domains = erase s.binders
  left : Side s c.carrier c.lhs
  right : Side s c.carrier c.rhs
  mentions : left.path.isSome ∨ right.path.isSome
  witness : c.witness = c.lhs ∨ c.witness = c.rhs

variable {c : Claim}

def Test.Agrees (test : Test s c) (body : Raw) :=
  ∃ z, test.left.run body = some z ∧ test.right.run body = some z

theorem Test.proved {t : Test s c} {body} (hit : t.Agrees body) :
    Proved (s.after body) c := by
  obtain ⟨z,l,r⟩ := hit
  have left := Side.forward l
  have right := Side.forward r
  refine ⟨_,t.prepared.installed_common (by rw [s.exactSignature]; rfl)
    s.prior.2 (s.library .refl) ?_ ⟨_,left,right,?_⟩⟩
  · rw [t.domains]
    intro b mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  · rcases t.witness with h | h
    · rw [h]; exact left
    · rw [h]; exact right

-- The witness is one of the checked sides. If it contains a call,
-- account for its initial exact match as well as its shared continuation.
def test (s : Service q) (c : Claim) (budget : Budget) : Option (Test s c × Budget) := do
  let h ← prepare (declare s.signature s.expanded.dataRaw) c budget.nodes
  let l ← side s c.carrier c.lhs
  let r ← side s c.carrier c.rhs
  let x := l.steps + (if l.path.isSome && c.witness == c.lhs then 1 else 0)
  let y := r.steps + (if r.path.isSome && c.witness == c.rhs then 1 else 0)
  guard (x ≤ 256 ∧ y ≤ 256 ∧ x+y ≤ budget.steps)
  if ok : h.domains = erase s.binders ∧ (l.path.isSome ∨ r.path.isSome) ∧
      (c.witness = c.lhs ∨ c.witness = c.rhs) then
    return (⟨h,ok.1,l,r,ok.2.1,ok.2.2⟩,⟨h.remaining,budget.steps-(x+y)⟩)
  failure

#print axioms Side.forward
#print axioms Test.proved
#print axioms test

-- Keep the first exact pin as the singleton supplying that slot, just
-- as for a public service. A later pin still contributes its own test,
-- including when the two obligations contradict each other.
abbrev Guide (s : Service q) := {n : Need // Need.Valid s n s.result}

private def mark (current : Guide s) (f : Call s a x) (h : s.Branch a y) : Guide s :=
  if f.args = variables s.binders.length 0 then
    if same : component f.path s.result = some a then
      match ok : current.val.insert f.path y with
      | some n => ⟨n,Need.insert_valid current.property ok same h⟩
      | none => current
    else current
  else current

def Test.guide (current : Guide s) (t : Test s c) : Guide s :=
  match t.left,t.right with
  | .selected l,.constant r _ => mark current l r
  | .constant l _,.selected r => mark current r l
  | _,_ => current

abbrev Entry (s : Service q) := (c : Claim) × Test s c

structure Batch (s : Service q) where
  reversed : List (Entry s) := []
  guide : Guide s := ⟨.free,.free⟩
  budget : Budget := ⟨s.remaining,16384⟩

def accept (s : Service q) (batch : Batch s) (c : Claim) : Option (Batch s) := do
  let (t,budget) ← test s c batch.budget
  return ⟨⟨c,t⟩ :: batch.reversed,t.guide batch.guide,budget⟩

theorem accepted {claims : List Claim} {initial out : Batch s}
    (hit : claims.foldlM (accept s) initial = some out) :
    out.reversed.map Sigma.fst = claims.reverse ++ initial.reversed.map Sigma.fst := by
  induction claims generalizing initial with
  | nil => cases hit; rfl
  | cons c cs ih =>
    rw [List.foldlM_cons] at hit
    obtain ⟨b,ok,rest⟩ := Option.bind_eq_some_iff.mp hit
    simp [accept,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,rfl⟩ := ok
    rw [ih rest]
    simp

#print axioms accepted
end No.OpenLaw.Related
