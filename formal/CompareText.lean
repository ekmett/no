import CompareLink
import BoundaryText
import SourceText
import CoreText

namespace No.Compare
open No.Record No.TextRecord

def renderGate : Gate → String
  | .add i j k => s!"add {i} {j} {k}"
  | .mul i j k => s!"mul {i} {j} {k}"
  | .eq i j => s!"eq {i} {j}"
  | .ne i j => s!"ne {i} {j}"
  | .le i j => s!"le {i} {j}"
  | .lt i j => s!"lt {i} {j}"

def render (p : Plan) :=
  let wires := p.slots.map fun s => match s with
    | none => "v"
    | some n => s!"k {n}"
  String.intercalate "\n" (s!"NO-NAT-1 {p.width}" :: wires ++ p.gates.map renderGate) ++ "\n"

-- Public text fits 31 bytes per 256-bit word. The leading one in each
-- word preserves the size and any zero bytes of the final chunk.
def publicData (text : String) : List Nat := Id.run do
  let mut words := #[]
  let mut word := 1
  let mut n := 0
  for byte in text.toUTF8 do
    word := 256*word + byte.toNat
    n := n+1
    if n == 31 then
      words := words.push word
      n := 0
      word := 1
  if n != 0 then words := words.push word
  return words.toList

def publicWords (text : String) : Slots := (publicData text).map some

def supported (p : Plan) : Bool :=
  let c := compile p
  c.slots.length ≤ 4096 && c.gates.length ≤ 16384 && decide (decodePlan (render c) = some c)

def planText (s : String) : Option String := do
  let p ← decodePlan s
  if supported p then some (render (compile p)) else none

def words (full : List Nat) :=
  String.intercalate " " ("$values" :: full.map toString)

def recordText (s record : String) : Option String := do
  let p ← decodePlan s
  let [line] := lines record | failure
  let inputs ← decodeValues line
  if !supported p then none else
    let full ← expand p inputs
    let out := words full
    if decodeValues out = some full then some (out ++ "\n") else none

theorem plan_ok {s out} (ok : planText s = some out) :
    ∃ p, decodePlan s = some p ∧ decodePlan out = some (compile p) := by
  cases h : decodePlan s with
  | none => simp [planText,h] at ok
  | some p =>
    simp [planText,h] at ok
    obtain ⟨yes,rfl⟩ := ok
    simp [supported] at yes
    exact ⟨p,rfl,yes.2⟩

theorem record_ok {s record out} (ok : recordText s record = some out) :
    ∃ p line inputs full, decodePlan s = some p ∧ lines record = [line] ∧
      decodeValues line = some inputs ∧ check p inputs = true ∧
      out = words full ++ "\n" ∧ decodeValues (words full) = some full ∧
      check (compile p) full = true := by
  cases h : decodePlan s with
  | none => simp [recordText,h] at ok
  | some p =>
    unfold recordText at ok
    rw [h] at ok
    dsimp only at ok
    split at ok
    · rename_i line eq
      cases v : decodeValues line with
      | none => simp [v] at ok
      | some inputs =>
        cases sup : supported p with
        | false => simp [v,sup] at ok
        | true =>
          cases e : expand p inputs with
          | none => simp [v,sup,e] at ok
          | some full =>
            simp [v,sup,e] at ok
            obtain ⟨read,rfl⟩ := ok
            obtain ⟨xs,ready,pos,old,rfl⟩ := expand_iff.mp e
            exact ⟨p,line,inputs,_,rfl,eq,v,old,rfl,read,(compile_iff ready pos _).mpr ⟨old,rfl⟩⟩
    · contradiction

-- Both representations decode into the same private vector. The linker
-- checks that the supplied plan is the original query's ring expansion.
def linkText (graph source original expanded record : String) : Bool :=
  let result : Option Bool := do
    let (a,t) ← Explicit.decode graph
    let p ← decodePlan expanded
    let full ← Boundary.record p record
    let d ← SourceText.problemWith source original full
    return linked d.query d.plan d.formula p full a t
  result == some true

theorem text_evidence {graph source original expanded record}
    (h : linkText graph source original expanded record = true) :
    ∃ a t d xs c, Explicit.decode graph = some (a,t) ∧
      SourceText.problemWith source original d.inputs = some d ∧
      decodePlan expanded = some (compile d.plan) ∧
      Boundary.record (compile d.plan) record = some d.inputs ∧
      check (compile d.plan) d.inputs = true ∧
      expand d.plan (d.inputs.take (d.plan.slots.count none)) = some d.inputs ∧
      prepare d.plan (d.inputs.take (d.plan.slots.count none)) = some xs ∧
      Explicit.verify a t = some c ∧ Core.Has [] (Core.erase c.term) c.ty ∧
      ∀ v R, Source.statement d.query (values xs) v R := by
  simp [linkText, Option.bind_eq_some_iff] at h
  obtain ⟨a,t,ha,p,hp,full,recorded,d,hd,pass⟩ := h
  have checked : check p full = true := by
    unfold linked at pass
    dsimp only at pass
    split at pass
    · contradiction
    · simp only [Bool.and_eq_true] at pass
      exact pass.1.2
  obtain ⟨rfl,ext,ok⟩ := recover pass
  rw [← SourceText.problemWith_inputs hd] at ext ok recorded checked hd
  obtain ⟨xs,c,prepared,verified,_,typed,truth⟩ := ArithmeticLink.evidence ok
  exact ⟨a,t,d,xs,c,ha,hd,hp,recorded,checked,ext,prepared,verified,typed,truth⟩

#print axioms text_evidence
#print axioms plan_ok
#print axioms record_ok
end No.Compare
