import GoldReferences
import GoldOuterLinks

/- Every sampled input of a successful file names, directly or
   through earlier digest links, the selector pin and the three
   commitment roots. This includes first use by an observer. -/
namespace No.GoldPriorBytes
open GoldTyped GoldLink GoldReferences GoldWatch
open GoldProtocol (Mode)
open NativeMerkle (pin Proper digest)
open NativeWorld (Tape hashes xof)
open MerklePrefix (Event Pin History)
open Encoding (Bytes)
open GoldOuterReplay (base)
variable {m : Mode} {P : Record.Plan} {source : String}
  {v : View} {proof : Bytes} {fuel : Nat} {hash : NativeFri.Suite}
  {hist : History} {b : Bytes}

private theorem table_ref {M : PrimeField.Modulus} {t : NativeFri.Transcript M}
    {integer : Bytes} {rot : Option GoldLateRoles.Rotation} {stage : LinkedRetry.Stage}
    (parsed : GoldLateRoles.Parsed integer t rot stage b) :
    pin t.header.table ∈ watch b ∨ ∃ r, rot = some r ∧ pin r.1 ∈ watch b := by
  obtain ⟨a,name,_,ok⟩ := parsed
  have mem := covers_late b (GoldLateRoles.table_mem name)
  cases a with
  | outside => contradiction
  | weight | fri => rw [GoldLateRoles.Role.table,ok.1] at mem; exact .inl mem
  | quotient => rw [GoldLateRoles.Role.table,← ok.1] at *; exact .inl mem
  | extra => exact .inr ⟨_,ok.1,mem⟩

theorem late_ref (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    {d : GoldLateRegistry.Descriptor (params m P)}
    (requested : d ∈ GoldTyped.late hash fuel P source v m) :
    pin v.run.late.transcript.header.table ∈ watch d.msg ∨
      pin (base hash m P source v) ∈ watch d.msg := by
  have call := GoldReplay.routedGeneral parsed read
  cases m with
  | plain =>
    rcases table_ref (GoldLateRoles.plain (GoldProtocol.plain call).1 d requested) with
      seen | ⟨_,bad,_⟩
    · exact .inl seen
    · contradiction
  | padded =>
    obtain ⟨table,binding,_,all⟩ := GoldLateRoles.padded (p:=params .padded P)
      (GoldReplay.padded call)
    rcases table_ref (all d requested) with seen | ⟨r,eq,seen⟩
    · exact .inl seen
    · obtain rfl := Option.some.inj eq
      right
      rw [base,GoldReplay.rotatedHead,binding]
      exact seen

open GoldEarlyRole in
theorem early_ref (read : General hash fuel m source proof v)
    (published : Published hist hash v.run.late.context v.keys)
    {d : GoldEarlyRegistry.Descriptor (params m P)}
    (requested : d ∈ GoldEarlyRegistry.requests (params m P) hash v.keys v.packet
      v.run.late.context m.r v.spec) :
    ∃ origin ∈ watch (message d), Depends watch hist origin (pin v.run.late.context) := by
  have openOk := read.2.2.2.2
  obtain ⟨_,r,name,fromSeed,_⟩ := recovered openOk requested
  let s := seed v.run.late.context v.keys
  have prev : Depends watch hist (GoldEarlyRole.digest hash v.run.late.context v.keys)
      (pin v.run.late.context) := by
    have logged : Event.digest (bytes (.context s))
        (GoldEarlyRole.digest hash v.run.late.context v.keys) ∈ hist := by
      rw [bytes,show s.base = _ from seed_eq (sizes openOk).1 v.keys]
      exact published
    apply Depends.step Depends.root logged
    rw [early (roundtrip (r:=.context s) trivial)]
    exact List.mem_cons_self
  rw [early name]
  refine ⟨parent r,List.mem_cons_self,?_⟩
  cases r with
  | weights => rw [parent,fromSeed]; exact .root
  | context => contradiction
  | fold | paths => rw [parent,fromSeed.1]; exact prev

structure Logged (proper : Proper hash) (m : Mode) (P : Record.Plan) (source : String)
    (v : View) (hist : History) : Prop where
  external : GoldOuterReplay.events proper m P source v ⊆ hist
  context : GoldEarlyRole.Published hist hash v.run.late.context v.keys

def Reach (hist : History) (v : View) (b : Bytes) :=
  ∃ origin ∈ watch b,
    Depends watch hist origin (pin v.run.pin) ∧
    Depends watch hist origin (pin v.frame.early) ∧
    Depends watch hist origin (pin v.frame.late.trace) ∧
    Depends watch hist origin (pin v.frame.late.mask)

theorem reachable (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (logged : Logged proper m P source v hist)
    {id : Request m P} (request : id ∈ GoldZero.requests parsed read)
    (stream : (.blake,b) ∈ inputs id) :
    Reach hist v b := by
  have links : GoldOuterLinks.Linked proper m P source fuel proof v watch hist :=
    ⟨parsed,read,fun {_ _} h => by rw [outer h]; exact List.Subset.refl _,logged.external⟩
  have baseCase (h : pin (base hash m P source v) ∈ watch b) : Reach hist v b :=
    ⟨_,h,links.base .root⟩
  rw [GoldZero.requests,List.mem_append,List.mem_cons] at request
  rcases request with (rfl | late) | early
  · obtain ⟨_,_,eq,_⟩ := GoldLateRoles.outside_public proper parsed read stream
    apply baseCase
    apply covers_late
    rw [eq]
    cases m <;> exact List.mem_cons_self
  · obtain ⟨d,hit,rfl⟩ := List.mem_map.mp late
    have eq : b = d.msg := congrArg Prod.snd (List.mem_singleton.mp stream)
    rcases late_ref parsed read hit with header | h
    · rw [← eq] at header
      exact ⟨_,header,links.base (links.header .root)⟩
    · exact baseCase (eq.symm ▸ h)
  · obtain ⟨d,hit,rfl⟩ := List.mem_map.mp early
    rw [inputs,GoldEarlyRole.inputs_eq] at stream
    have eq : b = GoldEarlyRole.message d := congrArg Prod.snd (List.mem_singleton.mp stream)
    obtain ⟨origin,present,ctx⟩ := early_ref read logged.context hit
    obtain ⟨sel,bits,trace,mask,_⟩ := links.context ctx
    exact ⟨origin,eq.symm ▸ present,sel,bits,trace,mask⟩

variable {ω : Tape} {cmd : Plan m P} {z : List LinkedRetry.Stage}

-- The original group need not have been a typed call. The property
-- applies to any observer who opened this same serialized stream.
def Prior (cmd : Plan m P) (z : List LinkedRetry.Stage) (ω : Tape)
    (source : String) (v : View) (b : Bytes) :=
  ∀ group pre, (group,pre) ∈ issues watch ω cmd [] →
    (NativeJoint.Engine.blake,b) ∈ inputs group →
    GoldPublication.find pre (pin v.run.pin) =
      some (preimageFor (hashes ω) m P source v.frame) ∧
    ∀ root ∈ [pin v.frame.early,pin v.frame.late.trace,pin v.frame.late.mask],
      ∀ msg, Event.digest msg root ∈ history watch ω cmd z [] →
      GoldPublication.find pre root = some msg

theorem earlier (parsed : TextRecord.decodePlan source = some P)
    (read : General (hashes ω) fuel m source proof v)
    (logged : Logged (NativeJoint.proper xof ω) m P source v (history watch ω cmd z []))
    (ok : Available watch cmd ω z)
    {id : Request m P} (request : id ∈ GoldZero.requests parsed read)
    (stream : (.blake,b) ∈ inputs id) :
    Prior cmd z ω source v b := by
  intro group pre cut input
  let proper := NativeJoint.proper xof ω
  obtain ⟨origin,marked,selector,early,trace,mask⟩ := reachable proper parsed read logged request stream
  have recover := ok group pre cut b input origin marked
  constructor
  · apply recover _ selector
    obtain ⟨name,bound⟩ := GoldOuterReplay.selected proper parsed read
    rw [← name,← bound]
    exact logged.external (List.mem_map_of_mem (by simp [GoldOuterReplay.calls]))
  · intro root member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact recover _ early
    · exact recover _ trace
    · exact recover _ mask

#print axioms late_ref
#print axioms early_ref
#print axioms reachable
#print axioms earlier
end No.GoldPriorBytes
