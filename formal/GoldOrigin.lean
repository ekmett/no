import GoldPriorBytes

/- At the first exposure of an input, read its commitments using
   *only* the input bytes and the earlier public digest history. -/
namespace No.GoldOrigin
open GoldWatch GoldReferences GoldPriorBytes GoldLink
open NativeMerkle (pin Proper digest)
open MerklePrefix (Pin History Event)
open GoldProtocol (Mode)
open Encoding (Bytes)
open GoldOuterReplay

structure Frame where
  mode : Mode
  integer : Pin
  nonce : Pin
  early : Pin
  trace : Pin
  mask : Pin

def frame (m : Mode) (v : View) : Frame :=
  ⟨m,pin v.run.pin,pin v.frame.nonce,pin v.frame.early,pin v.frame.late.trace,pin v.frame.late.mask⟩

noncomputable def load (pre : History) (key : Pin) :=
  (GoldPublication.find pre key).bind GoldOuterRole.read

noncomputable def finish (pre : History) (i t m : Pin) : Option Frame := do
  let .selector mode _ _ nonce _ early ← load pre i | failure
  return ⟨mode,i,nonce,early,t,m⟩

noncomputable def fromPair (pre : History) (r : GoldOuterRole.Role) : Option Frame := do
  let .pair _ _ trace _ mask := r | failure
  let .trace integer _ root ← load pre trace | failure
  finish pre integer root mask

noncomputable def fromTable (pre : History) (key : Pin) : Option Frame := do
  let r ← load pre key
  match r with
  | .columns pair _ => fromPair pre (← load pre pair)
  | _ => fromPair pre r

noncomputable def fromContext (pre : History) (key : Pin) : Option Frame := do
  match ← load pre key with
  | .packet integer trace mask .. | .context integer _ trace mask .. =>
    finish pre integer trace mask
  | _ => failure

noncomputable def resolve (pre : History) (b : Bytes) : Option Frame := do
  match GoldLateRoles.parse b with
  | some r => fromTable pre (pin r.table)
  | none =>
    let role ← GoldEarlyRole.parse b
    let s ← GoldEarlyRole.seedBefore pre role
    fromContext pre s.late

variable {m : Mode} {P : Record.Plan} {source : String} {hash : NativeFri.Suite}
  {proof : Bytes} {fuel : Nat} {v : View} {proper : Proper hash}
  {hist pre : History} {origin : Pin} {b : Bytes}

def Access (hist pre : History) (origin : Pin) :=
  ∀ key, Depends watch hist origin key → ∀ msg,
    Event.digest msg key ∈ hist → GoldPublication.find pre key = some msg

private theorem loaded (linked : GoldOuterLinks.Linked proper m P source fuel proof v watch hist)
    (access : Access hist pre origin) {r : GoldOuterRole.Role}
    (used : r ∈ calls proper m P source v)
    (dep : Depends watch hist origin (digest proper r.bytes)) :
    load pre (digest proper r.bytes) = some r := by
  rw [load,access _ dep _ (linked.event used)]
  exact GoldOuterRole.read_iff.mpr ⟨GoldOuterReplay.valid proper linked.parsed linked.decoded _ used,rfl⟩

private theorem pinned {d : Pin} {b : Bytes} (eq : d.val = b) : d = pin b := by
  subst b
  exact Subtype.ext (by simp [pin,d.property])

section
variable (linked : GoldOuterLinks.Linked proper m P source fuel proof v watch hist)
  (access : Access hist pre origin)
include linked access

private theorem final_pin (dep : Depends watch hist origin (pin v.run.pin)) :
    finish pre (pin v.run.pin) (pin v.frame.late.trace) (pin v.frame.late.mask) = some (frame m v) := by
  have eq := (selected proper linked.parsed linked.decoded).2
  rw [← eq] at dep
  have name := loaded linked access (by simp [calls]) dep
  rw [eq] at name
  rw [finish,name]
  rfl

private theorem paired_ok (dep : Depends watch hist origin (pin (base hash m P source v))) :
    fromPair pre (pair proper m P source v) = some (frame m v) := by
  have prev := (linked.base dep).1
  rw [← pinned (paired proper linked.parsed linked.decoded)] at dep
  have step : Depends watch hist origin (digest proper (trace P v).bytes) :=
    linked.step (by simp [calls]) dep (by simp [pair,GoldOuterRole.Role.references])
  have known := loaded linked access (by simp [calls]) step
  simp only [fromPair,pair,known]
  exact final_pin linked access prev

private theorem base_ok (dep : Depends watch hist origin (pin (base hash m P source v))) :
    load pre (pin (base hash m P source v)) = some (pair proper m P source v) := by
  rw [← pinned (paired proper linked.parsed linked.decoded)] at dep ⊢
  exact loaded linked access (by simp [calls]) dep

theorem table_ok (table : Bytes)
    (ref : table = v.run.late.transcript.header.table ∨ table = base hash m P source v)
    (dep : Depends watch hist origin (pin table)) :
    fromTable pre (pin table) = some (frame m v) := by
  rcases ref with rfl|rfl
  · cases m with
    | plain =>
      change fromTable pre (pin (base hash .plain P source v)) = _
      rw [fromTable,base_ok linked access dep]
      exact paired_ok linked access dep
    | padded =>
      have before := linked.header dep
      have eq := pinned (rotated_columns proper linked.parsed linked.decoded).1
      rw [← eq] at dep ⊢
      have name := loaded linked access (by simp [calls]) dep
      rw [fromTable,name]
      change (load pre (pin (base hash .padded P source v))).bind (fromPair pre) = _
      rw [base_ok linked access before]
      exact paired_ok linked access before
  · rw [fromTable,base_ok linked access dep]
    exact paired_ok linked access dep

theorem context_ok (dep : Depends watch hist origin (pin v.run.late.context)) :
    fromContext pre (pin v.run.late.context) = some (frame m v) := by
  have prev := (linked.context dep).1
  have eq := pinned (late_context proper linked.parsed linked.decoded)
  rw [← eq] at dep ⊢
  rw [fromContext,loaded linked access (by simp [calls]) dep]
  cases m <;> exact final_pin linked access prev
end

private theorem parsed_table {M : PrimeField.Modulus} {t : NativeFri.Transcript M}
    {integer : Bytes} {rot : Option GoldLateRoles.Rotation} {stage : LinkedRetry.Stage}
    (parsed : GoldLateRoles.Parsed integer t rot stage b) :
    ∃ a, GoldLateRoles.parse b = some a ∧
      (a.table = t.header.table ∨ ∃ r, rot = some r ∧ a.table = r.1) := by
  obtain ⟨a,name,_,ok⟩ := parsed
  refine ⟨a,name,?_⟩
  cases a with
  | outside => contradiction
  | weight | fri => left; rw [GoldLateRoles.Role.table,ok.1]; rfl
  | quotient => exact .inl ok.1
  | extra => exact .inr ⟨_,ok.1,rfl⟩

theorem parsed_late (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    {d : GoldLateRegistry.Descriptor (params m P)}
    (requested : d ∈ GoldTyped.late hash fuel P source v m) :
    ∃ a, GoldLateRoles.parse d.msg = some a ∧
      (a.table = v.run.late.transcript.header.table ∨ a.table = base hash m P source v) := by
  have call := GoldReplay.routedGeneral parsed read
  cases m with
  | plain =>
    obtain ⟨a,name,ref⟩ := parsed_table (GoldLateRoles.plain (GoldProtocol.plain call).1 d requested)
    refine ⟨a,name,?_⟩
    exact ref.imp_right fun ⟨_,bad,_⟩ => by contradiction
  | padded =>
    obtain ⟨table,binding,_,all⟩ := GoldLateRoles.padded (p:=params .padded P)
      (GoldReplay.padded call)
    obtain ⟨a,name,ref⟩ := parsed_table (all d requested)
    refine ⟨a,name,ref.imp_right ?_⟩
    rintro ⟨r,eq,key⟩
    obtain rfl := Option.some.inj eq
    rw [base,GoldReplay.rotatedHead,binding]
    exact key

private theorem outside_name (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (stream : (.blake,b) ∈ GoldOutsideRegistry.inputs (GoldOutsideRegistry.point parsed read)) :
    ∃ a, GoldLateRoles.parse b = some a ∧ a.table = base hash m P source v := by
  obtain ⟨_,⟨_,_,name⟩,_⟩ := GoldLateRoles.outside_public proper parsed read stream
  refine ⟨_,name,?_⟩
  cases m <;> rfl

open GoldEarlyRole in
theorem early_name (read : General hash fuel m source proof v)
    (published : Published hist hash v.run.late.context v.keys)
    {d : GoldEarlyRegistry.Descriptor (params m P)}
    (requested : d ∈ GoldEarlyRegistry.requests (params m P) hash v.keys v.packet
      v.run.late.context m.r v.spec)
    (prior : ∀ key ∈ watch (message d), Access hist pre key) :
    ∃ r, parse (message d) = some r ∧
      seedBefore pre r = some (seed v.run.late.context v.keys) := by
  obtain ⟨_,r,name,fromSeed,_⟩ := recovered read.2.2.2.2 requested
  refine ⟨r,name,?_⟩
  have mark := prior (parent r) (by rw [GoldReferences.early name]; exact List.mem_cons_self)
  have known (eq : parent r = GoldEarlyRole.digest hash v.run.late.context v.keys) :
      GoldPublication.find pre (parent r) =
        some (bytes (.context (seed v.run.late.context v.keys))) := by
    apply mark _ .root
    rw [eq,bytes,seed_eq (sizes read.2.2.2.2).1]
    exact published
  have valid : Valid (.context (seed v.run.late.context v.keys)) := trivial
  cases r with
  | weights => exact congrArg some fromSeed
  | context => contradiction
  | fold | paths =>
    rw [seedBefore,known fromSeed.1]
    simp only [Option.bind_eq_bind,Option.bind_some,roundtrip valid]
    rfl

open GoldTyped in
theorem from_prefix (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (logged : Logged proper m P source v hist)
    {id : Request m P} (request : id ∈ GoldZero.requests parsed read)
    (stream : (.blake,b) ∈ inputs id)
    (prior : ∀ key ∈ watch b, Access hist pre key) : resolve pre b = some (frame m v) := by
  have links : GoldOuterLinks.Linked proper m P source fuel proof v watch hist :=
    ⟨parsed,read,fun {_ _} h => by rw [outer h]; exact List.Subset.refl _,logged.external⟩
  have useTable (r : GoldLateRoles.Role) (name : GoldLateRoles.parse b = some r)
      (ref : r.table = v.run.late.transcript.header.table ∨ r.table = base hash m P source v) :
      resolve pre b = some (frame m v) := by
    rw [resolve,name]
    exact table_ok links (prior _ (covers_late _ (GoldLateRoles.table_mem name))) _ ref .root
  rw [GoldZero.requests,List.mem_append,List.mem_cons] at request
  rcases request with (rfl | late) | early
  · obtain ⟨r,name,ref⟩ := outside_name proper parsed read stream
    exact useTable r name (.inr ref)
  · obtain ⟨d,hit,rfl⟩ := List.mem_map.mp late
    have eq : b = d.msg := congrArg Prod.snd (List.mem_singleton.mp stream)
    obtain ⟨r,name,ref⟩ := parsed_late parsed read hit
    exact useTable r (eq.symm ▸ name) ref
  · obtain ⟨d,hit,rfl⟩ := List.mem_map.mp early
    rw [inputs,GoldEarlyRole.inputs_eq] at stream
    have eq : b = GoldEarlyRole.message d := congrArg Prod.snd (List.mem_singleton.mp stream)
    subst b
    obtain ⟨r,name,fromSeed⟩ := early_name read logged.context hit prior
    obtain ⟨origin,mem,prev⟩ := early_ref read logged.context hit
    have none : GoldLateRoles.parse (GoldEarlyRole.message d) = none := by
      cases h : GoldLateRoles.parse (GoldEarlyRole.message d) with
      | none => rfl
      | some a =>
        have ne := GoldRoleSeparation.distinct (GoldEarlyRole.recovered_input read.2.2.2.2 hit)
          (GoldLateRoles.grouped (GoldLateRoles.parse_iff.mp h).1) (by decide)
        exact False.elim (ne (GoldLateRoles.parse_iff.mp h).2.symm)
    simp only [resolve,none,name,Option.bind_eq_bind,Option.bind_some,fromSeed]
    exact context_ok links (prior _ mem) prev

open GoldTyped NativeWorld
variable {cmd : Plan m P} {ω : Tape} {z : List LinkedRetry.Stage}
  {support : NativeRaw.Support} {horizon D R H : Nat}

-- Successful completions can be selected after all the replies.
-- The exposing group can be any observer, even an untyped one.
def Resolved (cmd : Plan m P) (z : List LinkedRetry.Stage) (ω : Tape) :=
  let final := history watch ω cmd z []
  ∀ (source : String) (fuel : Nat) (proof : Bytes) (v : View),
    ∀ parsed : TextRecord.decodePlan source = some P,
    ∀ read : General (hashes ω) fuel m source proof v,
    Logged (NativeJoint.proper xof ω) m P source v final →
    ∀ id ∈ GoldZero.requests parsed read, ∀ b, (.blake,b) ∈ inputs id →
    ∀ group pre, (group,pre) ∈ issues watch ω cmd [] → (.blake,b) ∈ inputs group →
    resolve pre b = some (frame m v)

theorem resolved (ok : Available watch cmd ω z) : Resolved cmd z ω := by
  intro src fuel proof v parsed read logged id hit b name group pre cut issued
  exact from_prefix _ parsed read logged hit name (ok group pre cut b issued)

theorem failure (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (raw : ∀ ω ∈ pool support horizon, Raw fuel support ω cmd [] D R z)
    (limit : ∀ ω ∈ pool support horizon, chargedRoots cmd z ω ≤ H) :
    let tapes := pool support horizon
    2^256 * Distance.count tapes (fun ω => ¬Resolved cmd z ω) ≤
      (D*(R+(H+5*D)) + 3*(D*(D-1)/2)) * tapes.length := by
  apply Nat.le_trans _ (unavailable watch fit room raw (G:=H+5*D) _)
  · apply Nat.mul_le_mul_left
    exact Distance.mono fun _ _ no avail => no (resolved avail)
  exact fun a h => Nat.le_trans (cost_bound watch (fun b => (reserved b).1) (raw a h))
    (Nat.add_le_add_right (limit a h) _)

#print axioms table_ok
#print axioms context_ok
#print axioms parsed_late
#print axioms early_name
#print axioms from_prefix
#print axioms resolved
#print axioms failure
end No.GoldOrigin
