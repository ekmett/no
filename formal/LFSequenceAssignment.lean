import LFSequenceDispatchCaller
import LFSequenceDispatchSound
import ChoicePayloadSound
import LFSequencePayloadAnswers

namespace No.LFSequencePlan.Dispatch
set_option autoImplicit false
open LFRelative.Sequence (Root)
open Explicit (Raw)
open ChoiceRelation.Payload (Assignment Valid)
variable {source path dag : String} {ws ys : List Nat} {gs ts : List Raw}

theorem Selected.decoded (t : Selected source path) :
    TextRecord.decodePlan t.text = some t.tape := by
  cases t with
  | finite p _ => exact p.decoded
  | payload p _ => exact p.decoded

private def recover (slots : Record.Slots) :=
  LFRelative.Tagged.recover 13 slots <|> LFRelative.Tagged.recover 15 slots

theorem Selected.recovered (t : Selected source path) :
    recover t.tape.slots = some (source,path.endsWith ".lno") := by
  cases t with
  | finite p _ =>
    rw [tape,p.layout]
    change recover (p.block.plan.slots ++ LFRelative.Tagged.frame 13 source path) = _
    rw [recover,LFRelative.Tagged.roundtrip]; rfl
  | payload p _ =>
    obtain ⟨front,eq⟩ := ChoiceRelation.Payload.layout p.built
    rw [tape,eq]
    change recover (front ++ LFRelative.Tagged.frame 15 source path) = _
    have hit := LFRelative.Tagged.roundtrip 15 front source path
    obtain ⟨_,last,tag⟩ := LFRelative.Tagged.marker 15 hit
    rw [recover,LFRelative.Tagged.foreign 13 last (by omega),hit]; rfl

-- The source frame of an ordinary sequence plan cannot also be
-- the suffix of an automatically lowered arithmetic plan.
theorem Selected.no_limb (t : Selected source path) :
    LimbSuffix.recover t.tape.slots = none := by
  cases found : LimbSuffix.recover t.tape.slots with
  | none => rfl
  | some text =>
    obtain ⟨_,front,ending⟩ := LimbSuffix.recover_iff.mp found
    have last : t.tape.slots.getLast? = some (some 2) := by
      simp [ending,List.getLast?_append,LimbSuffix.slots,LimbSuffix.words]
    have hit := t.recovered
    rw [recover,LFRelative.Tagged.foreign 13 last (by decide),
      LFRelative.Tagged.foreign 15 last (by decide)] at hit
    contradiction

theorem Selected.same_source {other file : String} (t : Selected source path) (u : Selected other file)
    (same : t.text = u.text) :
    source = other ∧ path.endsWith ".lno" = file.endsWith ".lno" := by
  have eq := t.decoded
  rw [same,u.decoded] at eq
  have read := u.recovered
  rw [Option.some.inj eq,t.recovered] at read
  exact Prod.mk.inj (Option.some.inj read)

section
variable (p : Comparison source path) (hit : (inspect source path).1 = some p)

private theorem opened (checked : Record.check p.block.plan ws) :
    ∃ a, Valid p.spec.spec a ∧ p.block.encode a = some ws ∧
      (Selected.payload p hit).decodePair ws = p.spec.opening a := by
  obtain ⟨cells,b,r,_⟩ := Record.check_iff.mp checked
  have read := Record.prepare_iff.mpr ⟨b,r⟩
  obtain ⟨valid,written⟩ := ChoiceRelation.Payload.sound p.built read checked
  exact ⟨_,valid,written,by simp [Selected.decodePair,read]⟩

theorem record_iff :
    (∃ a, p.spec.index gs ts = some a ∧ p.block.encode a = some ws) ↔
      Record.check (Selected.payload p hit).tape ws = true ∧ (Selected.payload p hit).decode ws = some ts ∧ (Selected.payload p hit).actuals ws = some gs := by
  constructor
  · rintro ⟨a,index,enc⟩
    have valid := (ChoiceRelation.Payload.encode_iff p.built).mp (Option.isSome_iff_exists.mpr ⟨_,enc⟩)
    obtain ⟨_,ready,checked,got⟩ := ChoiceRelation.Payload.encoded p.built enc
    have pair : (Selected.payload p hit).decodePair ws = some (gs,ts) := by
      simp [Selected.decodePair,ready,got,(p.spec.index_iff valid).mp index]
    exact ⟨checked,by simp [Selected.decode,pair],by simp [Selected.actuals,pair]⟩
  · rintro ⟨checked,terms,goals⟩
    obtain ⟨_,valid,enc,pair⟩ := opened p hit checked
    obtain ⟨_,_,got⟩ := p.spec.opening_exists valid
    simp only [Selected.decode,Selected.actuals,pair,got,Option.map_some,Option.some.injEq] at terms goals
    exact ⟨_,by rw [←terms,←goals]; exact (p.spec.index_iff valid).mpr got,enc⟩
end

namespace Selected
variable (t : Selected source path)

theorem project_iff : t.project dag = some ws ↔ ∃ roots, authenticate t.s dag = some roots ∧
    Record.check t.tape ws = true ∧ t.decode ws = some (roots.map Root.term) ∧
    t.actuals ws = some (roots.map Root.actual) := by
  cases t with
  | finite p _ => exact p.project_iff
  | payload p hit =>
    simp only [project,Payload.Layout.project,Option.bind_eq_bind,Option.bind_assoc,
      Option.bind_eq_some_iff,s,←record_iff p hit]

private theorem proposed {A : Type} {pick : Except String A} {encode : A → Option (List Nat)}
    {err : String}
    (ok : (do let a ← pick; (encode a).elim (.error err) .ok) = (Except.ok ws : Except String _)) :
    ∃ a, encode a = some ws := by
  cases pick with
  | error => contradiction
  | ok a =>
    change (encode a).elim (.error err) .ok = Except.ok ws at ok
    cases h : encode a <;> rw [h] at ok
    · contradiction
    cases ok; exact ⟨_,h⟩

theorem solved (ok : t.solve = .ok ws) : Record.check t.tape ws = true := by
  cases t with
  | finite p _ => exact p.solved ok
  | payload p _ =>
    rw [solve] at ok
    obtain ⟨_,h⟩ := proposed ok
    exact (ChoiceRelation.Payload.encoded p.built h).choose_spec.2.1

theorem answers (checked : Record.check t.tape ws = true) :
    ∃ ts gs, t.decode ws = some ts ∧ t.actuals ws = some gs ∧ Answers t.s t.start ts gs := by
  cases t with
  | finite p _ => exact p.answers checked
  | payload p hit =>
    obtain ⟨_,valid,_,pair⟩ := opened p hit checked
    obtain ⟨_,_,got⟩ := p.spec.opening_exists valid
    rw [got] at pair
    exact ⟨_,_,by simp [decode,pair],by simp [actuals,pair],p.spec.answers valid got⟩

theorem unique (checked : Record.check t.tape ws = true) (other : Record.check t.tape ys = true)
    (same : t.actuals ws = t.actuals ys ∧ t.decode ws = t.decode ys) : ws = ys := by
  cases t with
  | finite p _ => exact p.unique checked other same
  | payload p hit =>
    obtain ⟨_,_,terms,goals,_⟩ := (payload p hit).answers checked
    obtain ⟨a,one,first⟩ := (record_iff p hit).mpr ⟨checked,terms,goals⟩
    obtain ⟨b,two,second⟩ := (record_iff p hit).mpr
      ⟨other,same.2.symm.trans terms,same.1.symm.trans goals⟩
    cases Option.some.inj (one.symm.trans two)
    exact Option.some.inj (first.symm.trans second)

theorem linked {plan record : String} {graph : Option String} :
    t.link plan record graph = true ↔ plan = t.text ∧ ∃ ws,
      Boundary.record t.tape record = some ws ∧ Record.check t.tape ws = true ∧
      ∀ g, graph = some g → t.project g = some ws := by
  unfold link
  cases graph <;> cases h : Boundary.record t.tape record <;> simp
  intro _ ok
  exact (t.project_iff.mp ok).choose_spec.2.1

theorem displayed_answers {out : String} (shown : t.display ws = some out) :
    ∃ gs ts, t.decodePair ws = some (gs,ts) ∧ interpretPair t.s out = some (gs,ts) ∧
      Answers t.s t.start ts gs := by
  obtain ⟨checked,gs,ts,pair,read⟩ := t.displayed shown
  obtain ⟨_,_,proof,goal,typed⟩ := t.answers checked
  simp only [decode,actuals,pair,Option.map_some,Option.some.injEq] at proof goal
  exact ⟨_,_,pair,read,by rw [proof,goal]; exact typed⟩

#print axioms linked
#print axioms displayed_answers
#print axioms same_source
#print axioms project_iff
#print axioms solved
#print axioms answers
#print axioms unique
end Selected
end No.LFSequencePlan.Dispatch
