import PublicSelection
import SignedAir
import PublicValues

/- Public signed values name displayed positions of one application.
   Resolve them before biasing, and test uniqueness on physical wires
   so that either occurrence of a shared argument can be selected. -/
namespace No.PublicSigned
open SignedText (Problem recover)
open SignedRetained (original)
open PublicValues (Claims Pins Valid Matches specialize)

def resolve (d : Problem) (c : Nat × Int) : Option (Nat × Nat) := do
  guard (c.1 < d.call.arity)
  let arg ← d.call.args[c.1]?
  guard (arg.value = none)
  guard ((arg.natural || d.call.matchSort c.1) = true → 0 ≤ c.2)
  guard (-(Signed.bias d.plan.k : Int) ≤ c.2 ∧ c.2 < (Signed.bias d.plan.k : Int))
  let i ← d.reference c.1
  return (i,Signed.encode d.plan.k c.2)

def translate (d : Problem) (claims : Claims) : Option Pins := do
  let pins ← claims.mapM (resolve d)
  guard (Valid (original d) pins)
  return pins

def Shown (d : Problem) (claims : Claims) (a : Array Int) :=
  ∀ c ∈ claims, (d.call.shown a)[c.1]? = some c.2

def Satisfied (d : Problem) (claims : Claims) :=
  ∃ a, d.call.Realizes a ∧ SignedText.Fits d.plan.k d.query a ∧ Shown d claims a

variable {d : Problem} {claims : Claims} {pins : Pins} {xs ys ws : List Nat} {a : Array Int}
    {width source plan : String}

theorem resolve_iff {c : Nat × Int} {p : Nat × Nat} :
    resolve d c = some p ↔ c.1 < d.call.arity ∧
      (∃ arg, d.call.args[c.1]? = some arg ∧ arg.value = none ∧
        ((arg.natural || d.call.matchSort c.1) = true → 0 ≤ c.2)) ∧
      Signed.Fits d.plan.k c.2 ∧ d.reference c.1 = some p.1 ∧
      p.2 = Signed.encode d.plan.k c.2 := by
  obtain ⟨i,n⟩ := p
  simp [resolve,guard,Option.bind_eq_some_iff,Signed.Fits]
  grind

theorem translate_iff : translate d claims = some pins ↔
    claims.mapM (resolve d) = some pins ∧ Valid (original d) pins := by
  simp [translate,Option.bind_eq_some_iff,guard]

-- Every source coordinate decodes using the signed width, even
-- though the arithmetic scratch in the plan has twice that width.
private theorem position {c : Nat × Int} {p : Nat × Nat}
    (step : resolve d c = some p) (ready : Record.prepare (original d) xs = some ws)
    (readback : recover d xs = some a) :
    (d.call.shown a)[c.1]? = some c.2 ↔ Record.values ws p.1 = p.2 := by
  obtain ⟨visible,_,fit,ref,code⟩ := resolve_iff.mp step
  rw [SignedText.shown_reference ready readback visible ref,Option.some.injEq,code]
  constructor
  · intro eq
    unfold Signed.encode
    rw [← eq,Signed.decode]
    omega
  · intro eq
    rw [eq]
    exact (Signed.roundtrip fit).2

theorem matches_iff (bound : translate d claims = some pins)
    (ready : Record.prepare (original d) xs = some ws) (readback : recover d xs = some a) :
    Shown d claims a ↔ Matches pins ws := by
  have steps := (translate_iff.mp bound).1
  clear bound
  induction claims generalizing pins with
  | nil =>
    cases steps
    simp [Shown,Matches]
  | cons c cs ih =>
    rw [List.mapM_cons] at steps
    obtain ⟨p,head,steps⟩ := Option.bind_eq_some_iff.mp steps
    obtain ⟨ps,tail,done⟩ := Option.bind_eq_some_iff.mp steps
    cases done
    simp only [Shown,Matches,List.forall_mem_cons]
    exact and_congr (position head ready readback) (ih tail)

-- The complete tuple still realizes the original application, including
-- all hidden operands, expression equations, casts and alias equalities.
def Answer (d : Problem) (claims : Claims) (xs : List Nat) :=
  ∃ a, recover d xs = some a ∧ d.call.Realizes a ∧
    SignedText.Fits d.plan.k d.query a ∧ Shown d claims a

theorem project_some (agreement : SignedAir.Agrees width source plan d)
    (bound : translate d claims = some pins) :
    (PublicValues.project (original d) pins xs).isSome = true ↔
      Record.check (original d) xs = true ∧ Answer d claims xs := by
  rw [PublicValues.project_some (translate_iff.mp bound).2]
  apply and_congr_right
  intro checked
  obtain ⟨a,readback,realizes,fits⟩ := SignedAir.readback agreement.parsed checked
  constructor
  · rintro ⟨_,ready,matchPins⟩
    exact ⟨a,readback,realizes,fits,(matches_iff bound ready readback).mpr matchPins⟩
  · rintro ⟨b,found,_,_,shown⟩
    obtain ⟨ws,fixed,ranges,_⟩ := Record.check_iff.mp checked
    have ready := Record.prepare_iff.mpr ⟨fixed,ranges⟩
    exact ⟨ws,ready,(matches_iff bound ready found).mp shown⟩

theorem check_iff (agreement : SignedAir.Agrees width source plan d)
    (bound : translate d claims = some pins) :
    Record.check (specialize (original d) pins) ys = true ↔
      ∃ xs, PublicValues.restore (original d) pins ys = some xs ∧
        Record.check (original d) xs = true ∧ Answer d claims xs := by
  have ok := (translate_iff.mp bound).2
  rw [PublicValues.check_iff ok]
  exact exists_congr fun _ => and_congr_right fun _ =>
    (PublicValues.project_some ok).symm.trans (project_some agreement bound)

theorem project_iff (agreement : SignedAir.Agrees width source plan d)
    (bound : translate d claims = some pins) :
    PublicValues.project (original d) pins xs = some ys ↔
      PublicValues.restore (original d) pins ys = some xs ∧
        Record.check (original d) xs = true ∧ Answer d claims xs := by
  rw [PublicValues.project_iff (translate_iff.mp bound).2,check_iff agreement bound]
  apply and_congr_right
  intro restored
  rw [restored]
  simp

-- Restoring a successful specialization recovers every private
-- operand in its original position. The expanded word vector is
-- identical, including the signed scratch and comparison inputs.
theorem restored (agreement : SignedAir.Agrees width source plan d)
    (bound : translate d claims = some pins)
    (checked : Record.check (specialize (original d) pins) ys = true) :
    ∃ xs ws a, PublicValues.restore (original d) pins ys = some xs ∧
      ys.length + pins.length = xs.length ∧
      Record.prepare (original d) xs = some ws ∧
      Record.prepare (specialize (original d) pins) ys = some ws ∧
      recover d xs = some a ∧ d.call.shown a ++ d.call.hidden a = a ∧
      d.call.Realizes a ∧ SignedText.Fits d.plan.k d.query a ∧ Shown d claims a := by
  obtain ⟨xs,restore,_,a,found,yes⟩ := (check_iff agreement bound).mp checked
  have valid := (translate_iff.mp bound).2
  obtain ⟨size,ws,left,right⟩ :=
    PublicValues.projected valid ((PublicValues.roundtrip valid).mpr restore)
  exact ⟨xs,ws,a,restore,size,left,right,found,d.call.rejoin a,yes⟩

theorem satisfied_iff (agreement : SignedAir.Agrees width source plan d)
    (bound : translate d claims = some pins) :
    Satisfied d claims ↔ ∃ ys, Record.check (specialize (original d) pins) ys = true := by
  constructor
  · rintro ⟨ans,realizes,fits,shown⟩
    obtain ⟨_,built⟩ := Option.isSome_iff_exists.mp
      ((SignedText.application_iff agreement.parsed ans).mpr ⟨realizes,fits⟩)
    obtain ⟨checked,found⟩ := SignedAir.built built
    obtain ⟨ys,issued⟩ := Option.isSome_iff_exists.mp
      ((project_some agreement bound).mpr ⟨checked,ans,found,realizes,fits,shown⟩)
    exact ⟨ys,((PublicValues.project_iff (translate_iff.mp bound).2).mp issued).2⟩
  · rintro ⟨_,checked⟩
    obtain ⟨_,_,_,ans,_,yes⟩ := (check_iff agreement bound).mp checked
    exact ⟨ans,yes⟩

-- Select values from the checked display only. The caller cannot
-- substitute a different list of positions or include a hidden operand.
def publish (d : Problem) (marks : List Nat) (xs : List Nat) : Option Claims := do
  guard (marks = d.call.publicPositions ∧ marks ≠ [])
  guard (Record.check (original d) xs)
  let a ← recover d xs
  let claims ← PublicValues.select marks (d.call.shown a)
  let _ ← translate d claims
  return claims

variable {marks : List Nat}

theorem publish_iff :
    publish d marks xs = some claims ↔
      marks = d.call.publicPositions ∧ marks ≠ [] ∧
      Record.check (original d) xs = true ∧ claims.map Prod.fst = marks ∧
      (∃ a, recover d xs = some a ∧ Shown d claims a) ∧
      ∃ ps, translate d claims = some ps := by
  simp [publish,guard,Option.bind_eq_some_iff,PublicValues.select_iff,Shown]
  grind

theorem publish_ok (hit : publish d marks xs = some claims) :
    marks = d.call.publicPositions ∧ marks ≠ [] ∧
    Record.check (original d) xs = true ∧ claims.map Prod.fst = marks ∧
    (∃ a, recover d xs = some a ∧ Shown d claims a) ∧
    ∃ ps, translate d claims = some ps := publish_iff.mp hit

theorem publish_complete (checked : Record.check (original d) xs = true)
    (found : recover d xs = some a) (marked : d.call.publicPositions ≠ [])
    (positions : claims.map Prod.fst = d.call.publicPositions)
    (shown : Shown d claims a) (bound : translate d claims = some pins) :
    publish d d.call.publicPositions xs = some claims :=
  publish_iff.mpr ⟨rfl,marked,checked,positions,⟨a,found,shown⟩,pins,bound⟩

-- A published line is exactly the requested projection of a realizing
-- answer. The same full record projects onto the specialized plan.
theorem published (agreement : SignedAir.Agrees width source plan d)
    (hit : publish d marks xs = some claims) :
    claims.map Prod.fst = d.call.publicPositions ∧ Answer d claims xs ∧
      ∃ pins ys, translate d claims = some pins ∧
        PublicValues.project (original d) pins xs = some ys ∧
        Record.check (specialize (original d) pins) ys = true := by
  obtain ⟨rfl,_,checked,same,⟨a,found,shown⟩,ps,translated⟩ := publish_ok hit
  obtain ⟨b,got,realizes,fits⟩ := SignedAir.readback agreement.parsed checked
  cases Option.some.inj (got.symm.trans found)
  have answer : Answer d claims xs := ⟨_,found,realizes,fits,shown⟩
  obtain ⟨ys,projected⟩ := Option.isSome_iff_exists.mp
    ((project_some agreement translated).mpr ⟨checked,answer⟩)
  exact ⟨same,answer,ps,ys,translated,projected,
    ((PublicValues.project_iff (translate_iff.mp translated).2).mp projected).2⟩

#guard Id.run do
  let src := "digit : int -> int -> type = x y => lt y x\n%query digit "
  let plain := src ++ "(X*X) Y"
  let marked := src ++ "public (X*X) Y"
  let some plan := SignedAir.planText "8" plain | return false
  let some d := SignedAir.readMarked "8" marked plan | return false
  let some q := SignedAir.read "8" plain plan | return false
  unless d.call.publicPositions == [0] && d.call.rows == q.call.rows &&
      d.call.casts == q.call.casts && (SignedAir.readMarked "8" plain plan).isNone do return false
  for y in [(-2 : Int),2] do
    let a := #[4,-2,y]
    let some full := SignedText.build d a | return false
    let xs := SignedRetained.middle d full
    unless SignedText.build q a == some full && SignedText.certificate d a == SignedText.certificate q a &&
      publish d [0] xs == some [(0,4)] && (publish d [1] xs).isNone &&
      (publish d [2] xs).isNone do return false
  return true

#print axioms published
#print axioms publish_ok
#print axioms publish_complete

-- The square is public. Its sign choice is still recoverable from
-- each private record and cannot be selected as a second argument.
#guard Id.run do
  let src := "p : int -> type = z => lt 0 z & lt z 10\n%query p (X*X)"
  let some d := SignedText.problem "8" src | return false
  let some claims := PublicValues.parse "1=4" | return false
  let some pins := translate d claims | return false
  for y in [(-2 : Int),2] do
    let some full := SignedText.build d #[4,y] | return false
    let xs := SignedRetained.middle d full
    let some ys := PublicValues.project (original d) pins xs | return false
    let some back := PublicValues.restore (original d) pins ys | return false
    unless back == xs && recover d back == some #[4,y] && ys.length+1 == xs.length do
      return false
  return (translate d [(1,-2)]).isNone

#guard Id.run do
  let src := "q : nat -> int -> type = n z => not (ne (of_nat n) z)\n%query q X (of_nat X)"
  let some d := SignedText.problem "8" src | return false
  let some separate := SignedText.problem "8" (src.replace "X (of_nat X)" "_ _") | return false
  return translate d [(0,7)] == some [(0,135)] && translate d [(1,7)] == some [(0,135)] &&
    (translate d [(0,7),(1,7)]).isNone && (translate d [(1,-1)]).isNone &&
    (translate separate [(0,7),(1,7)]).isSome && (translate separate [(1,-128)]).isSome &&
    (translate separate [(1,-129)]).isNone && (translate separate [(1,128)]).isNone

#print axioms resolve_iff
#print axioms translate_iff
#print axioms matches_iff
#print axioms project_some
#print axioms project_iff
#print axioms check_iff
#print axioms restored
#print axioms satisfied_iff
end No.PublicSigned
