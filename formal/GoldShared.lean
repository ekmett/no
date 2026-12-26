import GoldVerifierInput
import GoldClaim
import GoldPlainRate
import SimulationVerify

/- Uniform products are specified by a finite list of stream names
   and a common block horizon. Every theorem below is unchanged by
   adding names or increasing the horizon. -/
namespace No.GoldShared
open Encoding (Bytes)
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open GoldClaim (Query Agrees Satisfied verify FalseQuery)
open GoldFinish (Observer)
open GoldProtocol (Mode)
open GoldCorrect (completed)
open NativeCalls (Program Entry)
open Distance (count)
open SingleRelease (Source Space)
open SimulationVerify (after accepted)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {text : String} {A B : Type} {q : Query}
  {support : Support} {horizon : Nat}

def Eventually (law : Support → Nat → Prop) :=
  ∃ base blocks, ∀ {support horizon}, base ⊆ support → blocks ≤ horizon → law support horizon

namespace Eventually
variable {p r : Support → Nat → Prop}

theorem both (left : Eventually p) (right : Eventually r) :
    Eventually (fun support horizon => p support horizon ∧ r support horizon) := by
  obtain ⟨a,n,one⟩ := left
  obtain ⟨b,m,two⟩ := right
  refine ⟨a++b,max n m,?_⟩
  intro s h sub room
  exact ⟨one (fun _ hit => sub (List.mem_append_left _ hit)) ((Nat.max_le.mp room).1),
    two (fun _ hit => sub (List.mem_append_right _ hit)) ((Nat.max_le.mp room).2)⟩

theorem optional {I : Type} (only : ∀ i j : I, i = j) {law : I → Support → Nat → Prop}
    (enabled : ∀ i, Eventually (law i)) :
    Eventually (fun s h => ∀ i, law i s h) := by
  by_cases live : Nonempty I
  · obtain ⟨i⟩ := live
    obtain ⟨a,n,ready⟩ := enabled i
    exact ⟨a,n,fun sub room j => only i j ▸ ready sub room⟩
  exact ⟨[],0,fun _ _ i => False.elim (live ⟨i⟩)⟩
end Eventually

def SpaceFor (support : Support) (horizon : Nat) :=
  GoldLocal.Space support horizon ∧ ∀ m : Bytes, m.length ≤ 8192 → (.shake,m) ∈ support

theorem covered : Eventually SpaceFor := by
  refine ⟨PublicSupport.addresses 8192,256,?_⟩
  intro s h sub room
  exact ⟨⟨room,fun m le => sub (PublicSupport.mem _ m le)⟩,
    fun m le => sub (PublicSupport.mem _ m le)⟩

def Sound (P : Record.Plan) (text : String) (obs : Observer) (m : Mode)
    (support : Support) (horizon : Nat) :=
  let prog := completed P m 256 text obs
  let worlds := pool support horizon
  ∀ Q G, NativeIdeal.Budget prog Q →
    (∀ ω ∈ worlds, GoldRawWindows.charge (prog.run (hashes ω)).1 ≤ G) →
    2^256 * count worlds (FalseQuery text m 256 obs) ≤ GoldRawRate.error Q G * worlds.length

theorem sound (parsed : TextRecord.decodePlan text = some P) (obs : Observer) (m : Mode) :
    Eventually (Sound P text obs m) := by
  refine ⟨(NativeManifest.plan (completed P m 256 text obs)).support,256,?_⟩
  intro s h sub room Q G calls spent
  exact GoldRelation.transfer (GoldClaim.rejected parsed)
    (fun unsat => GoldCorrect.raw_on parsed unsat sub room room calls spent)

theorem automatic {obs : Observer} {m : Mode} (law : Sound P text obs m support horizon) :
    let prog := completed P m 256 text obs
    let Q := (NativeManifest.plan prog).queries
    let worlds := pool support horizon
    2^256 * count worlds (FalseQuery text m 256 obs) ≤
      GoldRawRate.error Q (Q*GoldRawRate.maxWindows prog) * worlds.length :=
  law _ _ (NativeIdeal.automatic _) (fun ω _ => GoldRawRate.windows _ (NativeIdeal.automatic _) ω)

theorem soundness (parsed : TextRecord.decodePlan text = some P) (obs : Observer) :
    Eventually (fun s h => ∀ m, Sound P text obs m s h) := by
  obtain ⟨a,n,ready⟩ := (sound parsed obs .plain).both (sound parsed obs .padded)
  exact ⟨a,n,fun sub room m => by
    cases m
    · exact (ready sub room).1
    · exact (ready sub room).2⟩

-- A specialized plan is checked directly. For a relation file the
-- source reader also certifies the link to that plan.
def Linked (query : Option Query) (text : String) (P : Record.Plan) :=
  match query with
  | none => TextRecord.decodePlan text = some P
  | some q => Agrees q text P

def Holds (query : Option Query) (text : String) (P : Record.Plan) :=
  match query with
  | none => ∃ inputs, Record.check P inputs = true
  | some q => Satisfied q text

theorem Linked.exact {query : Option Query} (ok : Linked query text P) :
    Holds query text P ↔ ∃ inputs, Record.check P inputs = true := by
  cases query with
  | none => rfl
  | some q => exact GoldClaim.Agrees.exact ok

theorem Linked.verdict_eq {query : Option Query} (ok : Linked query text P)
    {hash : NativeFri.Suite} {fuel : Nat} {m : Mode} {b : Bytes} :
    GoldVerifierInput.verdict hash fuel m text query b =
      GoldCRTReader.verify hash fuel m text b := by
  cases query with
  | none => rfl
  | some q => exact GoldClaim.Agrees.verify_eq ok

def PlainVerified (src : GoldPlain.Source P) (q : Option Query) (xs : List Nat) (z : List Bytes × Tape) :=
  ∃ b, GoldPlainWriter.file (hashes z.2) 256 src xs (GoldPlainRate.names z.1) = some b ∧
    GoldVerifierInput.verdict (hashes z.2) 256 .plain src.text q b = true

def Plain (src : GoldPlain.Source P) (support : Support) (horizon : Nat) :=
  let r := GoldTrial.cap P + 1
  let trials := GoldPlainRate.worlds r (pool support horizon)
  0 < trials.length ∧
  ∀ q, Linked q src.text P → ∀ xs, Record.check P xs = true →
    count trials (fun z => ¬ PlainVerified src q xs z) ≤
      r * GoldSelection.misses^NativeProjection.limit * trials.length /
        (2^256)^NativeProjection.limit +
          (GoldPlainRate.pairs r + GoldPlainRate.memberLoss r) * trials.length / 2^256

theorem plain (src : GoldPlain.Source P) : Eventually (Plain src) := by
  obtain ⟨a,n,ready⟩ := covered
  refine ⟨a ++ GoldPlainPins.manifest src,n,?_⟩
  intro s h sub room
  have space := (ready (fun _ hit => sub (List.mem_append_left _ hit)) room).1
  constructor
  · apply SaltedBatch.Schedule.positive_flat (BatchNonce.positive _)
    intro _
    rw [List.length_map]
    exact NativeWorld.live ..
  intro q agree xs valid
  simp only [PlainVerified,agree.verdict_eq]
  exact GoldPlainRate.honest space src valid (fun _ hit => sub (List.mem_append_right _ hit))

#print axioms automatic
#print axioms soundness
#print axioms Linked.exact
#print axioms Linked.verdict_eq
#print axioms plain
end
end No.GoldShared
