import GoldJournal
import GoldReplay

/- A file can be released when its deterministic replay reads back the
   same entries from the shared journal. Keys identify the actual hash
   engine, message and coordinate. Equality of a semantic draw includes
   its entire fixed interpretation, so this is an ideal check. -/
namespace No.GoldFiles
open Classical GoldAgenda GoldJournal
open NativeJoint (Xof proper)
open NativeRaw (Support)
open Encoding (Bytes)
open GoldProtocol (Mode)
open LinkedRetry (Stage)

variable {p : LinkedRetry.Parameters}

noncomputable def fetch (x : State p) (key : Key) :=
  x.cache.find? fun d => decide (d.key = key)

noncomputable def replay (x : State p) (req : GoldReplay.Requirements p) : Bool :=
  req.roots.all (fun event => decide (event ∈ x.tree)) &&
  req.draws.all (fun d => decide (fetch x d.key = some d))

theorem replayed {x : State p} {req : GoldReplay.Requirements p}
    (done : replay x req = true) :
    req.roots ⊆ x.tree ∧ Recorded (log x) req.draws := by
  obtain ⟨roots,draws⟩ := Bool.and_eq_true_iff.mp done
  refine ⟨fun _ mem => of_decide_eq_true (List.all_eq_true.mp roots _ mem),?_⟩
  intro d mem
  have hit : fetch x d.key = some d := of_decide_eq_true (List.all_eq_true.mp draws _ mem)
  exact recorded x.cache d (List.mem_of_find?_eq_some hit)

variable {Ω : Type} {hashes : Ω → NativeFri.Suite} {pool : List Ω}
  {P : Record.Plan} {m : Mode} {fuel : Nat} {source : String}
  {files : Ω → List Bytes} {final : Ω → State (GoldLink.params m P)}
  {law : ∀ ω, Xof (hashes ω)} {support : Support} {D R : Nat} {z : List Stage}

-- Terminal file lists may vary between tapes and contain any number
-- of attempts. The release check applies to every submitted file.
def submit (law : ∀ ω, Xof (hashes ω)) (fuel : Nat) (m : Mode) (P : Record.Plan)
    (source : String) (files : Ω → List Bytes) (ω : Ω) (x : State (GoldLink.params m P)) :=
  (files ω).all (fun proof => replay x
    (GoldReplay.required (proper law ω) fuel m P source proof x.tree)) = true

def Execution (law : ∀ ω, Xof (hashes ω)) (fuel : Nat) (m : Mode) (P : Record.Plan)
    (source : String) (files : Ω → List Bytes) (support : Support)
    (final : Ω → State (GoldLink.params m P)) (pool : List Ω) (D R : Nat) (z : List Stage) :=
  Run hashes support final (submit law fuel m P source files) pool
    (start (GoldLink.params m P)) D R z

theorem covered (parsed : TextRecord.decodePlan source = some P)
    (trace : Execution law fuel m P source files support final pool D R z)
    (ω : Ω) (mem : ω ∈ pool) (proof : Bytes) (submitted : proof ∈ files ω) :
    GoldLink.Covered (proper law ω) fuel source proof (final ω).tree (log (final ω)) := by
  have finish := (released trace (by simp [start]) mem).1
  have done := List.all_eq_true.mp finish proof submitted
  obtain ⟨roots,reads⟩ := replayed done
  exact GoldReplay.covered _ parsed roots reads

def Bound (hashes : Ω → NativeFri.Suite) (fuel : Nat) (m : Mode) (P : Record.Plan)
    (source : String) (files : Ω → List Bytes) (final : Ω → State (GoldLink.params m P))
    (pool : List Ω) (D R : Nat) (z : List Stage) :=
  let p := GoldLink.params m P
  let bad := fun ω => ∃ proof ∈ files ω, GoldVerifier.verify (hashes ω) fuel m source proof = true ∧
    ¬ GoldLink.Meaning (hashes ω) fuel source proof (final ω).tree (log (final ω))
  2^256 * p.den * Distance.count pool bad ≤
    (p.den * (D*R + 3*(D*(D-1)/2)) + 2^256 * LinkedRetry.total p z) * pool.length

-- Both projections concern the same population and the same suite
-- on each tape. A false acceptance in any submitted file suffices.
theorem sound (parsed : TextRecord.decodePlan source = some P)
    (uniform : PrefixLaw law pool support)
    (trace : Execution law fuel m P source files support final pool D R z) :
    Bound hashes fuel m P source files final pool D R z := by
  obtain ⟨roots,draws⟩ := histories uniform trace
  exact GoldLink.sound (proper law) parsed (covered parsed trace) roots draws

-- In the finite product experiment the digest law follows from the
-- stream schedule. The conditional sampler laws in Decode remain
-- obligations for each concrete decoder.
theorem finite {files : NativeWorld.Tape → List Bytes}
    {final : NativeWorld.Tape → State (GoldLink.params m P)} {horizon : Nat}
    (parsed : TextRecord.decodePlan source = some P)
    (trace : Execution NativeWorld.xof fuel m P source files support final
      (NativeWorld.pool support horizon) D R z) :
    Bound NativeWorld.hashes fuel m P source files final
      (NativeWorld.pool support horizon) D R z :=
  sound parsed (native support horizon) trace

#print axioms replayed
#print axioms covered
#print axioms sound
#print axioms finite
end No.GoldFiles
