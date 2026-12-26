import GoldScript
import GoldFirstDecode
import GoldWeightDecode
import GoldLateDecode
import GoldPathDecode

/- Deterministic, byte-directed readers. Each constructor fixes the
   role, geometry and sampler for the next fresh group. No distribution
   on typed answers is supplied by the program or its authorization. -/
namespace No.GoldReaders
open GoldScript GoldJournal GoldAgenda LinkedRetry LinkedTrial
open NativeWorld (Tape hashes pool xof)
open GoldBlind (Scoped)
open NativeRaw (Support)
open NativeProjection (Selection)
open GoldCubic (E)
open Encoding (Bytes)
open NativeAddress (Address scope)
open PriorFixation (Pin Counter)
open Batch (Col)

def FreshKey {p : Parameters} (cache : Cache p) (key : Key) :=
  ∀ d ∈ cache, Draw.key d ≠ key

inductive Reader {p : Parameters} (fuel : Nat) (cache : Cache p) (z : List Stage) :
    Support → (Reply → Cache p) → (Reply → List Stage) → Prop where
  | observeOnly (keys : Support) : Reader fuel cache z keys (fun _ => cache) (fun _ => z)
  | candidate {rest} (pin : Pin) (i : Counter) (test : Experiment Unit)
      (new : FreshKey cache (GoldFirstDecode.key pin i)) (spent : z.Perm (.candidate::rest)) :
      Reader fuel cache z [(.shake,PriorFixation.projection pin i)]
        (fun r => GoldFirst.candidate p (GoldFirstDecode.suite r) test pin i :: cache)
        (fun _ => rest)
  | outside {rest} {test : Experiment Unit} {sel : Selection}
      (L : Late test p.late sel) (pin : Bytes) (head : NativeFri.Public)
      (shift : FieldOf sel) (rotation : Option (FieldOf sel))
      (cost : match rotation with
        | none => 5 ≤ p.exclusions
        | some scale => p.exclusions = 9 ∧ scale ≠ 0)
      (width : head.size = 4*p.late)
      (size : NativeOwnership.Admitted (.outside (scope pin head shift) 0))
      (aligned : NativeFri.cosetShift sel.field head.size = some shift)
      (new : FreshKey cache (GoldFirstDecode.outsideKey pin head shift))
      (spent : z.Perm (.outside::rest)) :
      Reader fuel cache z (GoldFirstDecode.group pin head shift)
        (fun r =>
          let value := GoldFirstDecode.sample fuel sel pin head shift rotation r
          if value.isSome then GoldFirst.point p L pin head shift (value.getD 0) :: cache else cache)
        (fun r =>
          if (GoldFirstDecode.sample fuel sel pin head shift rotation r).isSome then rest else z)
  | lateWeight {rest} (sel : Selection) (msg : Bytes) (xs : List (FieldOf sel))
      (u v : Col (FieldOf sel)) (cols : List (Col (FieldOf sel)))
      (dom : Extraction.Domain p.late xs)
      (new : FreshKey cache (GoldLateAgenda.key msg)) (spent : z.Perm (.weight .late::rest)) :
      Reader fuel cache z [(.blake,msg)]
        (GoldLateDecode.update fuel sel msg (.weight .late xs u v cols) cache)
        (fun r => if (GoldLateDecode.challenge fuel sel msg r).isSome then rest else z)
  | lateFold {rest} (sel : Selection) (msg : Bytes) (xs : List (FieldOf sel))
      (v : Col (FieldOf sel)) (d : Nat) (room : xs.length ≤ 2*p.late)
      (nz : ∀ x ∈ xs, x ≠ 0) (sep : (Sampling.square xs).Nodup)
      (fit : d+3*(xs.length/6) < xs.length)
      (new : FreshKey cache (GoldLateAgenda.key msg)) (spent : z.Perm (.fold .late::rest)) :
      Reader fuel cache z [(.blake,msg)]
        (GoldLateDecode.update fuel sel msg (.fold .late xs v d) cache)
        (fun r => if (GoldLateDecode.challenge fuel sel msg r).isSome then rest else z)
  | earlyWeights {rest} (msg : Bytes) (xs : List E) (base : Col E) (cols : List (Col E))
      (dom : Extraction.Domain p.early xs) (len : cols.length = 177)
      (new : GoldWeightDecode.FreshFrom cache msg 0)
      (spent : z.Perm (GoldWeightDecode.budget rest)) :
      Reader fuel cache z [(.blake,msg)] (GoldWeightDecode.output msg xs base cols cache)
        (GoldWeightDecode.left msg z rest)
  | earlyFold {rest} (msg : Bytes) (xs : List E) (v : Col E) (d : Nat)
      (room : xs.length ≤ 2*p.early) (nz : ∀ x ∈ xs, x ≠ 0)
      (sep : (Sampling.square xs).Nodup) (fit : d+3*(xs.length/6) < xs.length)
      (new : FreshKey cache (GoldPathDecode.key msg)) (spent : z.Perm (.fold .early::rest)) :
      Reader fuel cache z [(.blake,msg)] (GoldPathDecode.update msg xs v d cache)
        (fun r => if (GoldPathDecode.beta msg r).isSome then rest else z)
  | paths {rest} {F : Type} [Lean.Grind.Field F] (side : Side) (msg : Bytes)
      (d : Nat) (g shift : F) (t : Sampling.Transcript F) (v : Col F)
      (width : d ≤ 32) (sep : (Coset.points (2^d) g shift).Nodup)
      (new : FreshKey cache (GoldPathDecode.key msg)) (spent : z.Perm (.paths side::rest)) :
      Reader fuel cache z [(.blake,msg)]
        (fun r => .issued (GoldPathDecode.key msg) (.paths side (Coset.points (2^d) g shift) t v)
          (GoldPathDecode.paths msg d g shift r) :: cache) (fun _ => rest)

variable {p : Parameters} {fuel horizon D R : Nat} {cache : Cache p} {z : List Stage}
  {support used keys : Support} {write : Reply → Cache p} {left : Reply → List Stage}

theorem decode (reader : Reader fuel cache z keys write left)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon) (den : p.N = Goldilocks.p^3)
    (allowed : keys ⊆ support) (new : ∀ k ∈ keys, k ∉ used)
    (s : List Tape) (prior : Scoped hashes (pool support horizon) s used) :
    Decode (observe hashes keys) keys write left s cache z := by
  cases reader with
  | observeOnly => exact .done fun _ _ => ⟨rfl,rfl⟩
  | candidate pin i test fresh spent =>
    exact GoldFirstDecode.candidate_decode pin i test (NativeWorld.laws support horizon)
      prior List.mem_cons_self allowed new fresh spent
  | outside L pin head shift rotation cost width size aligned fresh spent =>
    exact GoldFirstDecode.outside_decode L rotation cost width size aligned
      (NativeWorld.laws_of_le support fit) prior allowed new fresh spent
  | lateWeight sel msg xs u v cols dom fresh spent =>
    exact GoldLateDecode.native_weight prior (allowed List.mem_cons_self)
      (new _ List.mem_cons_self) (Nat.le_trans fit (Nat.le_max_left ..)) fresh spent dom u v cols
  | lateFold sel msg xs v d len nz sep size fresh spent =>
    exact GoldLateDecode.native_fold prior (allowed List.mem_cons_self)
      (new _ List.mem_cons_self) (Nat.le_trans fit (Nat.le_max_left ..)) fresh spent v d len nz sep size
  | earlyWeights msg xs base cols dom len fresh spent =>
    exact GoldWeightDecode.native prior (allowed List.mem_cons_self) (new _ List.mem_cons_self)
      (by omega) List.mem_cons_self den dom base cols len fresh spent
  | earlyFold msg xs v d len nz sep size fresh spent =>
    exact GoldPathDecode.native_fold prior (allowed List.mem_cons_self) (new _ List.mem_cons_self)
      (by omega) List.mem_cons_self fresh spent den v d len nz sep size
  | paths side msg d g shift t v width sep fresh spent =>
    exact GoldPathDecode.native_paths prior (allowed List.mem_cons_self) (new _ List.mem_cons_self)
      (by omega) List.mem_cons_self fresh spent t v width rfl sep

-- This predicate checks only address ownership, budgets, reader
-- choice and the deterministic continuation on the indicated tape.
def Scheduled (fuel : Nat) (support : Support) (ω : Tape) :
    Program p → State p → Nat → Nat → List Stage → Prop
  | .send _,_,_,_,_ => True
  | .declare root next,x,D,R,z =>
    0 < R ∧ Scheduled fuel support ω next {x with tree := .declare root :: x.tree} D (R-1) z
  | .openGroup keys write left next,x,D,R,z =>
    let a := observe hashes keys ω
    keys ⊆ support ∧ (∀ k ∈ keys, k ∉ x.used) ∧ keys.Nodup ∧ prefixes keys ≤ D ∧
    Reader fuel x.cache z keys write left ∧
    Scheduled fuel support ω (next a) (advance x keys write a) (D-prefixes keys) R (left a)

theorem legal {ω : Tape} {x : State p} {code : Program p}
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon) (den : p.N = Goldilocks.p^3)
    (run : Scheduled fuel support ω code x D R z) : Legal support horizon ω code x D R z := by
  induction code generalizing x D R z with
  | send => trivial
  | declare _ _ ih => exact ⟨run.1,ih run.2⟩
  | openGroup _ _ _ _ ih =>
    obtain ⟨allow,new,distinct,budget,reader,later⟩ := run
    exact ⟨allow,new,distinct,budget,decode reader fit room den allow new,ih _ later⟩

variable {P : Record.Plan} {m : GoldProtocol.Mode} {source : String}

theorem execution (code : Program (GoldLink.params m P))
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (schedule : ∀ ω ∈ pool support horizon, Scheduled fuel support ω code (start _) D R z)
    (checked : ∀ ω ∈ pool support horizon,
      GoldFiles.submit xof fuel m P source (files code) ω (state code ω)) :
    GoldFiles.Execution xof fuel m P source (files code) support (state code)
      (pool support horizon) D R z :=
  GoldScript.execution code (fun ω mem => legal fit room rfl (schedule ω mem)) checked

-- No typed freshness, Merkle-history or coverage premise. The
-- submission guard checks the key, interpretation and answer at
-- every lookup in the actual replay of every released file.
theorem sound (code : Program (GoldLink.params m P))
    (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (schedule : ∀ ω ∈ pool support horizon, Scheduled fuel support ω code (start _) D R z)
    (checked : ∀ ω ∈ pool support horizon,
      GoldFiles.submit xof fuel m P source (files code) ω (state code ω)) :
    GoldFiles.Bound hashes fuel m P source (files code) (state code) (pool support horizon) D R z :=
  GoldFiles.finite parsed (execution code fit room schedule checked)

#print axioms decode
#print axioms legal
#print axioms execution
#print axioms sound
end No.GoldReaders
