import GoldRelation
import PublicValues

/- Natural source positions refer to the displayed argument list.
   Recover each physical result in the original unspecialized plan,
   then replace only the chosen slots with literals. All gates and
   wire indices are unchanged. -/
namespace No.PublicNatural
open SourceText (Problem annotate)
open PublicValues (Claims Pins Distinct Matches)
open Index (Ix)
open Scalar (Expr wire definitions)
open Record (Plan values)

variable {d : Problem} {p : Plan} {xs ws : List Nat}

-- A successful annotation of an expression selects its actual
-- defining gates. This includes argument calculations omitted by
-- substitution into a family which ignores the parameter.
theorem annotated {a : Ix} {e : Expr} (hit : annotate p a = some e) :
    Source.forget e = a ∧ definitions e ⊆ p.gates := by
  induction a generalizing e with
  | var i =>
    cases hit
    exact ⟨rfl,by simp [definitions]⟩
  | lit n =>
    simp [annotate,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,rfl⟩ := hit
    exact ⟨rfl,by simp [definitions]⟩
  | add x y hx hy | mul x y hx hy =>
    simp only [annotate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨a,ha,b,hb,z,hz,rfl⟩ := hit
    obtain ⟨xa,suba⟩ := hx ha
    obtain ⟨yb,subb⟩ := hy hb
    refine ⟨by simp only [Source.forget,xa,yb],?_⟩
    intro gate mem
    simp only [definitions,List.mem_append,List.mem_singleton] at mem
    rcases mem with (l|r)|rfl
    · exact suba l
    · exact subb r
    obtain ⟨g,hg,out⟩ := List.exists_of_findSome?_eq_some hz
    cases g <;> simp at out <;> grind

def port (p : Plan) (a : Ix) : Option Nat := do
  let e ← annotate p a
  guard (Scalar.address p.slots e)
  return wire e

-- Preserve source order and aliases in the entire display vector.
-- Validate even the arguments not selected by a public claim.
def ports (d : Problem) : Option (List Nat) := d.query.args.mapM (port d.plan)

theorem correct {a : Ix} {i : Nat}
    (ready : Record.prepare p xs = some ws) (accept : Record.check p xs = true)
    (got : port p a = some i) : values ws i = Index.eval (values ws) a := by
  obtain ⟨expr,ann,ok⟩ := Option.bind_eq_some_iff.mp got
  simp [guard,Option.bind_eq_some_iff,Scalar.address_iff] at ok
  obtain ⟨scope,rfl⟩ := ok
  have binding := (Record.prepare_iff.mp ready).1
  obtain ⟨ys,bound,_,pass⟩ := Record.check_iff.mp accept
  have eq := binding.unique bound
  subst ys
  obtain ⟨name,covered⟩ := annotated ann
  have good := (Scalar.definitions_iff binding scope).mp (fun g h => pass g (covered h))
  rw [← name,Source.evaluate]
  exact Scalar.value_of good

theorem answer {ids : List Nat} (got : ports d = some ids)
    (ready : Record.prepare d.plan xs = some ws) (accept : Record.check d.plan xs = true) :
    Source.answer d.query ws = ids.map (values ws) := by
  unfold ports at got
  unfold Source.answer
  generalize d.query.args = args at got ⊢
  induction args generalizing ids with
  | nil => cases got; rfl
  | cons a args ih =>
    rw [List.mapM_cons] at got
    obtain ⟨i,hit,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨is,tail,got⟩ := Option.bind_eq_some_iff.mp got
    cases got
    rw [List.map_cons,List.map_cons,ih tail,correct ready accept hit]

-- Read checked result cells without re-evaluating source arithmetic.
def lookup (d : Problem) (ws : List Nat) : Option (Array Int) := do
  let ids ← ports d
  return ids.toArray.map (fun i => Int.ofNat (values ws i))

theorem lookup_ok {out} (ready : Record.prepare d.plan xs = some ws)
    (yes : Record.check d.plan xs = true) (got : lookup d ws = some out) :
    out = (Source.answer d.query ws).toArray.map Int.ofNat := by
  obtain ⟨ids,hit,done⟩ := Option.bind_eq_some_iff.mp got
  cases done
  simp [answer hit ready yes]

private def pin (ids : Array Nat) (slots : Array (Option Nat)) (claim : Nat × Int) :
    Option (Nat × Nat) := do
  let i ← ids[claim.1]?
  guard (slots[i]? = some none ∧ 0 ≤ claim.2)
  return (i,claim.2.toNat)

-- PublicValues.parse already converted one-based displayed positions
-- to zero-based indices. Only the nominated results are pinned.
def translate (d : Problem) (shown : Claims) : Option Pins := do
  let ids ← ports d
  let pins ← shown.mapM (pin ids.toArray d.plan.slots.toArray)
  guard (Distinct pins)
  return pins

def Agrees (shown : Claims) (d : Problem) (ws : List Nat) :=
  ∀ p ∈ shown, ((Source.answer d.query ws)[p.1]?).map Int.ofNat = some p.2

private theorem projected {ids : List Nat} {shown : Claims} {pins : Pins}
    (same : Source.answer d.query ws = ids.map (values ws))
    (got : shown.mapM (pin ids.toArray d.plan.slots.toArray) = some pins) :
    Matches pins ws ↔ Agrees shown d ws := by
  induction shown generalizing pins with
  | nil => cases got; simp [Matches,Agrees]
  | cons c cs ih =>
    rw [List.mapM_cons] at got
    obtain ⟨v,head,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨vs,tail,got⟩ := Option.bind_eq_some_iff.mp got
    cases got
    simp only [Matches,Agrees,List.forall_mem_cons]
    refine and_congr ?_ (ih tail)
    simp [pin,guard,Option.bind_eq_some_iff] at head
    obtain ⟨i,atPos,⟨_,pos⟩,rfl⟩ := head
    rw [same,List.getElem?_map,atPos]
    simp only [Option.map_some,Option.some.injEq]
    rw [← Int.ofNat_inj,Int.toNat_of_nonneg pos]
    rfl

variable {shown : Claims} {pins : Pins} {source planText : String}

theorem matched (hit : translate d shown = some pins)
    (ready : Record.prepare d.plan xs = some ws) (yes : Record.check d.plan xs = true) :
    Matches pins ws ↔ Agrees shown d ws := by
  obtain ⟨ids,read,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ps,mapped,done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  exact projected (answer read ready yes) mapped

-- Appending auxiliary cells cannot change a selected positional value.
theorem matched_prefix {zs : List Nat} (hit : translate d shown = some pins)
    (ready : Record.prepare d.plan xs = some ws) (yes : Record.check d.plan xs = true)
    (old : zs.take d.plan.slots.length = ws) : Matches pins zs ↔ Agrees shown d ws := by
  rw [← matched hit ready yes]
  obtain ⟨ids,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ps,mapped,finish⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,dist,done⟩ := Option.bind_eq_some_iff.mp finish
  cases done
  clear hit dist finish rest
  induction shown generalizing pins with
  | nil => cases mapped; simp [Matches]
  | cons c cs ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨v,head,more⟩ := Option.bind_eq_some_iff.mp mapped
    obtain ⟨vs,tail,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    simp only [Matches,List.forall_mem_cons]
    refine and_congr ?_ (ih tail)
    simp [pin,guard,Option.bind_eq_some_iff] at head
    obtain ⟨i,_,⟨free,_⟩,rfl⟩ := head
    have small : i < d.plan.slots.length := (List.getElem?_eq_some_iff.mp free).choose
    simp only [← old,values,List.getElem?_toArray,List.getElem?_take_of_lt small]

theorem check_iff {ys : List Nat}
    (hit : translate d shown = some pins) (valid : PublicValues.Valid d.plan pins) :
    Record.check (PublicValues.specialize d.plan pins) ys = true ↔
      ∃ xs, PublicValues.restore d.plan pins ys = some xs ∧
        Record.check d.plan xs = true ∧
        ∃ ws, Record.prepare d.plan xs = some ws ∧ Agrees shown d ws := by
  rw [PublicValues.check_iff valid]
  apply exists_congr
  intro xs
  apply and_congr_right
  intro _
  apply and_congr_right
  intro yes
  apply exists_congr
  intro ws
  exact and_congr_right fun prep => matched hit prep yes

theorem project_some (hit : translate d shown = some pins) (valid : PublicValues.Valid d.plan pins) :
    (PublicValues.project d.plan pins xs).isSome = true ↔
      Record.check d.plan xs = true ∧
      ∃ ws, Record.prepare d.plan xs = some ws ∧ Agrees shown d ws := by
  rw [PublicValues.project_some valid]
  apply and_congr_right
  intro yes
  apply exists_congr
  intro ws
  exact and_congr_right fun prep => matched hit prep yes

theorem project_iff {ys : List Nat} (hit : translate d shown = some pins)
    (valid : PublicValues.Valid d.plan pins) :
    PublicValues.project d.plan pins xs = some ys ↔
      PublicValues.restore d.plan pins ys = some xs ∧ Record.check d.plan xs = true ∧
      ∃ ws, Record.prepare d.plan xs = some ws ∧ Agrees shown d ws := by
  rw [PublicValues.project_iff valid,check_iff hit valid]
  apply and_congr_right
  intro restored
  rw [restored]
  simp

-- Restoring the fixed coordinates gives one ordered witness for
-- the source assertion, all intermediate equations and the claims.
theorem source_iff {ys : List Nat} (a : GoldRelation.Agrees source planText d)
    (hit : translate d shown = some pins) (valid : PublicValues.Valid d.plan pins) :
    Record.check (PublicValues.specialize d.plan pins) ys = true ↔
      ∃ xs, PublicValues.restore d.plan pins ys = some xs ∧
      ∃ ws, Record.prepare d.plan xs = some ws ∧
        Scalar.intermediates (values ws) d.formula ∧
        (∀ v R, Source.statement d.query (values ws) v R) ∧ Agrees shown d ws := by
  rw [check_iff hit valid]
  constructor
  · rintro ⟨xs,restored,yes,ws,ready,same⟩
    have truth := fun v R => (Source.exact a.certified ready v R).mp yes
    exact ⟨xs,restored,ws,ready,(truth (fun _ => False) (fun _ _ => False)).1,
      fun v R => (truth v R).2,same⟩
  · rintro ⟨xs,restored,ws,ready,coherent,truth,same⟩
    exact ⟨xs,restored,(Source.exact a.certified ready (fun _ => False) (fun _ _ => False)).mpr
      ⟨coherent,truth _ _⟩,ws,ready,same⟩

-- The displayed claims must hold on the very tuple satisfying the
-- original query, including private operands of displayed expressions.
def Satisfied (d : Problem) (shown : Claims) : Prop :=
  ∃ xs ws, Record.prepare d.plan xs = some ws ∧
    Scalar.intermediates (values ws) d.formula ∧
    (∀ v R, Source.statement d.query (values ws) v R) ∧ Agrees shown d ws

theorem satisfied_iff (a : GoldRelation.Agrees source planText d)
    (hit : translate d shown = some pins) (valid : PublicValues.Valid d.plan pins) :
    Satisfied d shown ↔ ∃ ys, Record.check (PublicValues.specialize d.plan pins) ys = true := by
  constructor
  · rintro ⟨xs,ws,ready,coherent,truth,same⟩
    have yes := (Source.exact a.certified ready (fun _ => False) (fun _ _ => False)).mpr
      ⟨coherent,truth _ _⟩
    have existsProj := (project_some hit valid).mpr ⟨yes,ws,ready,same⟩
    obtain ⟨ys,proj⟩ := Option.isSome_iff_exists.mp existsProj
    exact ⟨ys,((PublicValues.project_iff valid).mp proj).2⟩
  · rintro ⟨ys,h⟩
    obtain ⟨xs,_,rest⟩ := (source_iff a hit valid).mp h
    exact ⟨xs,rest⟩


-- Both hidden operands stay in their original order. Only the sum
-- moves from the witness into the statement and the product stays private.
#guard Id.run do
  let src := "p : nat -> nat -> nat -> type\np x y z = lt x z & ne y z\n%query p (add X Y) (mul X Y) 9"
  let plan := "NO-NAT-1 256\nv\nv\nv\nadd 0 2 1\nv\nmul 0 2 3\nk 9\nlt 1 4\nne 3 4"
  let some d := SourceText.problemWith src plan [] | return false
  let some claims := PublicValues.parse "1=7" | return false
  let some pins := translate d claims | return false
  let malformed := {d with plan := {d.plan with gates := [.add 0 2 1,.mul 0 2 10]}}
  let some text := PublicValues.render d.plan pins | return false
  let some fixed := TextRecord.decodePlan text | return false
  return GoldRelation.check src plan && d.hidden == [0,2] && ports d == some [1,3,4] &&
    PublicValues.project d.plan pins [3,7,4,12] == some [3,4,12] &&
    PublicValues.restore d.plan pins [3,4,12] == some [3,7,4,12] &&
    Record.check fixed [2,5,10] && !(Record.check fixed [2,4,8]) &&
    !(Record.check fixed [3,4,11]) && pins == [(1,7)] && (translate malformed claims).isNone &&
    (translate d [(0,-1)]).isNone && (translate d [(2,9)]).isNone &&
    (translate d [(3,7)]).isNone

#guard Id.run do
  let src := "p : nat -> nat -> nat -> type\np x y z = lt x z & lt y z\n%query p X X 9"
  let plan := "NO-NAT-1 256\nv\nk 9\nlt 0 1\nlt 0 1"
  let some d := SourceText.problemWith src plan [] | return false
  return ports d == some [0,0,1] && translate d [(1,5)] == some [(0,5)] &&
    (translate d [(0,5),(1,5)]).isNone && (translate d [(0,5),(1,6)]).isNone
#print axioms annotated
#print axioms answer
#print axioms lookup_ok
#print axioms check_iff
#print axioms project_some
#print axioms project_iff
#print axioms source_iff
#print axioms satisfied_iff
end No.PublicNatural
