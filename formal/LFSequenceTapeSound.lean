import LFSequenceTape
import ChoicePairingSound

namespace No.LFSequencePlan.Encoding
set_option autoImplicit false
open ChoiceRelation (Tape build framed)
open ChoiceRelation.Pairing (View pack pack_forward pack_backward)

variable {v : View} {post js ws : List Nat} {b : Tape}
    (hit : (place v post).map Published.block = some b)

private theorem admitted {a : Published post} (ok : admit post b = some a) : a.block = b := by
  unfold admit at ok
  simp [guard,Option.bind_eq_some_iff] at ok
  split at ok <;> simp_all
  cases ok.2; rfl

include hit in
private theorem alternatives :
    build v.sizes v.tests = some b ∨
      ∃ p, build (pack v).physical.sizes (pack v).physical.tests = some p ∧
        b = wrap v.sizes (pack v) p := by
  obtain ⟨a,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  cases candidate : compact v post with
  | none =>
    rw [place,candidate] at ok
    obtain ⟨p,built,done⟩ := Option.bind_eq_some_iff.mp ok
    exact .inl ((admitted done).symm ▸ built)
  | some x =>
    rw [place,candidate] at ok
    cases ok
    unfold compact at candidate
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp candidate
    obtain ⟨_,built,done⟩ := Option.bind_eq_some_iff.mp rest
    exact .inr ⟨_,built,admitted done⟩

include hit in
theorem physical :
    ∃ w : View, ∃ p, build w.sizes w.tests = some p ∧ b.plan = p.plan ∧
      w.price.1 ≤ v.price.1 ∧ w.price.2 ≤ v.price.2 := by
  rcases alternatives hit with old | ⟨p,fresh,rfl⟩
  · exact ⟨v,b,old,rfl,Nat.le_refl _,Nat.le_refl _⟩
  · exact ⟨_,p,fresh,rfl,ChoiceRelation.Pairing.pack_price v⟩

include hit in
theorem preflight : v.paid := by
  rcases alternatives hit with old | ⟨p,fresh,_⟩
  · obtain ⟨valid,room,_⟩ := ChoiceRelation.built old
    exact ChoiceRelation.room_preflight valid room
  · obtain ⟨valid,room,_⟩ := ChoiceRelation.built fresh
    exact ChoiceRelation.Pairing.pack_paid.mp (ChoiceRelation.room_preflight valid room)

private theorem encoded {p : Tape} :
    (wrap v.sizes (pack v) p).encode js = some ws ↔
      ChoiceTape.Within v.sizes js ∧ (pack v).decode ((pack v).encode js) = js ∧
      p.encode ((pack v).encode js) = some ws := by
  simp [wrap,guard,Option.bind_eq_some_iff,ChoiceRelation.range_iff]

include hit in
theorem encode_iff : (b.encode js).isSome ↔ v.accepted js := by
  rcases alternatives hit with old | ⟨p,fresh,rfl⟩
  · exact ChoiceRelation.encode_iff old
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨ws,ok⟩
    obtain ⟨_,same,fields⟩ := encoded.mp ok
    exact ChoiceRelation.Pairing.pack_iff.mpr
      ⟨(ChoiceRelation.encode_iff fresh).mp (Option.isSome_iff_exists.mpr ⟨_,fields⟩),same⟩
  · intro valid
    obtain ⟨mapped,same⟩ := pack_forward valid
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ((ChoiceRelation.encode_iff fresh).mpr mapped)
    exact ⟨_,encoded.mpr ⟨valid.1,same,ok⟩⟩

include hit in
theorem exact_iff (small : ∀ x ∈ post, x < 2^256) :
    b.encode js = some ws ↔ ∃ cells,
      Record.prepare (framed b post) ws = some cells ∧
      Record.check (framed b post) ws = true ∧ b.decode (Record.values cells) = js := by
  rcases alternatives hit with old | ⟨p,fresh,rfl⟩
  · exact ChoiceRelation.framed_exact_iff old small
  rw [encoded]
  constructor
  · rintro ⟨_,back,fields⟩
    obtain ⟨cells,ready,ok,read⟩ := (ChoiceRelation.framed_exact_iff fresh small).mp fields
    exact ⟨cells,ready,ok,(congrArg (pack v).decode read).trans back⟩
  · rintro ⟨cells,ready,ok,rfl⟩
    obtain ⟨valid,raw⟩ := ChoiceRelation.framed_sound fresh (post:=post) (words:=ws) ready ok
    obtain ⟨logical,same⟩ := pack_backward (v:=v) valid
    exact ⟨logical.1,congrArg (pack v).decode same,(congrArg p.encode same).trans raw⟩

-- The old slot and text limits suffice. A rejected compact plan
-- cannot lose an accepted column vector or require additional gates.
theorem preserved (old : build v.sizes v.tests = some b)
    (room : b.plan.slots.length + post.length ≤ 4096)
    (parsed : TextRecord.decodePlan (Compare.render (framed b post)) = some (framed b post)) :
    ∃ t, place v post = some t ∧ t.block.plan.slots.length ≤ b.plan.slots.length ∧
      t.block.plan.gates.length ≤ b.plan.gates.length ∧
      ∀ js, (t.block.encode js).isSome ↔ (b.encode js).isSome := by
  have existsLayout : (place v post).isSome := by
    cases use : compact v post with
    | some => simp [place,use]
    | none => simp [place,use,old,admit,room,parsed,guard]
  obtain ⟨t,placed⟩ := Option.isSome_iff_exists.mp existsLayout
  have installed : (place v post).map Published.block = some t.block := by rw [placed]; rfl
  obtain ⟨w,p,actual,plan,slots,gates⟩ := physical installed
  unfold View.price at slots gates
  rw [←ChoiceRelation.size old,←ChoiceRelation.size actual,←plan] at slots gates
  exact ⟨t,placed,slots,gates,fun _ => (encode_iff installed).trans (ChoiceRelation.encode_iff old).symm⟩

#print axioms preserved
#print axioms physical
#print axioms encode_iff
#print axioms exact_iff
end No.LFSequencePlan.Encoding
