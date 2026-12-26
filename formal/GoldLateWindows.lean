import GoldLateParsed
import GoldOutsideRegistry

/- Exact ordered references for the public monitor. The outside
   counter group uses the pair binding, including in padded mode. -/
namespace No.GoldLateRoles
open NativeAddress Encoding
open NativeMerkle (pin)

variable {P : Record.Plan} {m : GoldProtocol.Mode} {fuel : Nat}

def outer (d : GoldOutsideRegistry.Descriptor m P) :=
  scope d.data.integer (GoldOutsideRegistry.head d) d.data.shift

theorem outside {d : GoldOutsideRegistry.Descriptor m P}
    (ok : GoldOutsideRegistry.Valid fuel d) {engine msg}
    (hit : (engine,msg) ∈ GoldOutsideRegistry.inputs d) :
    engine = .blake ∧
    (∃ i < 128, parse msg = some (.outside (outer d) i)) ∧
    references msg = [pin d.data.commitment,pin d.data.integer] := by
  obtain ⟨bs,member,h⟩ := List.mem_map.mp hit
  cases h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp member
  have bound : i < 128 := List.mem_range.mp hi
  have valid : (Role.outside (outer d) i).Valid := ⟨⟨ok.2.1.1,bound⟩,ok.2.2⟩
  have eq := parse_iff.mpr ⟨valid,rfl⟩
  refine ⟨rfl,⟨i,bound,eq⟩,?_⟩
  change references (Role.outside (outer d) i).bytes = _
  rw [references,eq]
  rfl

theorem canonical_refs {M : PrimeField.Modulus} {t : NativeFri.Transcript M}
    {integer msg : Bytes} {rot : Option Rotation} {a : Role}
    (parsed : parse msg = some a) (ok : Canonical integer t rot a) :
    references msg =
      match (generalizing := false) a with
      | .quotient .. => [pin t.header.table]
      | .extra .. => [pin ((rot.map Prod.fst).getD [])]
      | _ => [pin t.header.table,pin integer] := by
  rw [references,parsed]
  cases a with
  | outside => contradiction
  | quotient => rw [← ok.1]; rfl
  | weight => rw [ok.1]; rfl
  | fri => rw [ok.1]; rfl
  | extra => rw [ok.1]; rfl

-- The same exact list witnesses publication via a generic monitor
-- of all 32-byte windows or via the role-specific parser above.
theorem published {integer : Bytes} {M : PrimeField.Modulus} {t : NativeFri.Transcript M}
    {rot : Option Rotation} {st : LinkedRetry.Stage} {msg : Bytes}
    (ok : Parsed integer t rot st msg) :
    ∃ a, parse msg = some a ∧ a.stage = st ∧ Canonical integer t rot a ∧
      references msg ⊆ GoldPublication.windows msg ∧
      references msg =
        match (generalizing := false) a with
        | .quotient .. => [pin t.header.table]
        | .extra .. => [pin ((rot.map Prod.fst).getD [])]
        | _ => [pin t.header.table,pin integer] := by
  obtain ⟨a,parsed,staged,canonical⟩ := ok
  exact ⟨a,parsed,staged,canonical,subset msg,canonical_refs parsed canonical⟩

variable {hash : NativeFri.Suite} {source : String} {proof : Bytes} {v : GoldLink.View}

theorem outside_public (proper : NativeMerkle.Proper hash)
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.Decoded hash fuel m source proof v) {engine msg}
    (hit : (engine,msg) ∈ GoldOutsideRegistry.inputs (GoldOutsideRegistry.point parsed read)) :
    let t := v.run.late.transcript
    let sc := match m with
      | .plain => scope v.run.pin t.header t.shift
      | .padded => scope v.run.pin (GoldReplay.rotatedHead hash P source v) t.shift
    engine = .blake ∧ (∃ i < 128, parse msg = some (.outside sc i)) ∧
      references msg = [pin sc.table,pin v.run.pin] ∧
      references msg ⊆ GoldPublication.windows msg := by
  obtain ⟨blake,has,refs⟩ := outside (GoldOutsideRegistry.valid proper parsed read) hit
  cases m <;> exact ⟨blake,has,refs,subset msg⟩

#print axioms outside
#print axioms canonical_refs
#print axioms published
#print axioms outside_public
end No.GoldLateRoles
