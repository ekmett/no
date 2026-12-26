import GoldCharge
import GoldRawWindows
import GoldDeclarations

/- The first read of a stream group fixes the relevant challenge
   inputs. Only the strict prefix is used to resolve outer digests.
   The current message's own digest fields are reserved before any
   of its answers are exposed. -/
namespace No.GoldFreeze
open GoldWatch GoldPublication GoldTyped GoldLink
open GoldRawWindows (history)
open NativeWorld (Tape hashes xof)
open NativeCalls (Program Entry)
open GoldProtocol (Mode)
open MerklePrefix (Pin History Event Safe)
open Encoding (Bytes)
variable {A : Type} {prog : Program A} {ω : Tape} {i : Nat}
  {pre : List Entry} {group : NativeRaw.Support} {b : Bytes}
  {earlier later hist : History} {d root : Pin}

theorem monotone (dep : Depends GoldReferences.watch hist d root) :
    Depends windows hist d root := by
  induction dep with
  | root => exact .root
  | step _ seen name ih => exact .step ih seen ((GoldReferences.reserved _).2 name)

def reserved (b : Bytes) (earlier : History) :=
  (windows b).map Event.declare ++ earlier

theorem access (safe : Safe hist) (guarded : Guarded windows hist)
    (eq : hist = later ++ (windows b).map Event.declare ++ earlier)
    (marked : d ∈ GoldReferences.watch b) : GoldOrigin.Access hist earlier d :=
  fun _ dep _ event => GoldWatch.resolve windows safe guarded eq
    ((GoldReferences.reserved _).2 marked) (monotone dep) event

theorem declared (safe : Safe hist) (guarded : Guarded windows hist)
    (eq : hist = later ++ (windows b).map Event.declare ++ earlier)
    (marked : d ∈ windows b) (dep : Depends windows hist d root) :
    Event.declare root ∈ reserved b earlier := by
  cases dep with
  | root => exact List.mem_append_left _ (List.mem_map_of_mem marked)
  | step prev event ref =>
    have before := GoldWatch.prior windows safe guarded eq marked prev event
    have old := Guarded.prior windows (earlier:=earlier)
      (later:=later ++ (windows b).map Event.declare) (eq ▸ guarded)
    exact List.mem_append_right _ (Guarded.seen windows old before ref)

variable {m : Mode} {P : Record.Plan} {source : String} {fuel : Nat} {proof : Bytes}
  {v : View} {id : Request m P}

abbrev full (prog : Program A) (ω : Tape) := history ω (prog.run (hashes ω)).1

theorem stable (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded (hashes ω) fuel m source proof v)
    (logged : GoldPriorBytes.Logged (NativeJoint.proper xof ω) m P source v (full prog ω))
    (actual : id ∈ GoldZero.requests parsed read) (hit : (.blake,b) ∈ inputs id)
    (safe : Safe (full prog ω))
    (first : GoldCell.First prog ω i (.blake,b) (inputs id) pre) :
    GoldCharge.Exceptional id (full prog ω) ω =
      GoldCharge.Exceptional id (reserved b (history ω pre)) ω := by
  obtain ⟨later,eq⟩ := GoldRawWindows.first first hit
  have held (r) (mem : r ∈ roots id) : Event.declare r ∈ reserved b (history ω pre) := by
    obtain ⟨origin,marked,dep⟩ := GoldDeclarations.declared_before parsed read _
      logged actual hit r mem
    exact declared safe (GoldRawWindows.guarded ..) eq marked dep
  rw [List.append_assoc] at eq
  unfold GoldCharge.Exceptional full
  rw [eq]
  have s := (registry m P).stable id (reserved b (history ω pre))
    (GoldJournal.observe hashes (inputs id) ω) later held
  exact congrArg (fun ds => ∃ a ∈ ds, GoldAgenda.Draw.bad a) s

#print axioms monotone
#print axioms access
#print axioms declared
#print axioms stable
end No.GoldFreeze
