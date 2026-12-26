import SimulationDemand
import SimulationCost
import ProtectedBytes

/- Random access to fixed-width words. A lookup copies at most one
   32-byte block and returns zero for any incomplete block. -/
namespace No.SimulationWords
open Encoding
open SaltedBatch (Salts Word)
open ProtectedSetup (Limits)
open SimulationStep (offset trees sites words)
open SimulationBackground (seeds)

def stream (b : ByteArray) (i : Nat) : Word :=
  let start := 32*i
  if start+32 ≤ b.size then
    Fin.ofNat _ (decode (b.extract start (start+32)).data.toList)
  else 0

@[macro_inline] def labels (P : Record.Plan) (b : ByteArray) : Salts :=
  let s := trees P
  -- Bind the producer outside the lookup closure. After macro inlining
  -- it may construct an entire table from a byte list.
  let data := b
  fun a => stream data (offset s.height a s.trees)

private theorem block (bytes : Bytes) (j : Nat) :
    ((ByteArray.mk bytes.toArray).extract j (j+32)).data.toList = (bytes.drop j).take 32 := by
  simp [ByteArray.extract,ByteArray.copySlice,ByteArray.empty,ByteArray.emptyWithCapacity,List.extract]

def value (xs : List Word) (i : Nat) : Word := xs[i]?.getD 0

theorem stream_eq (xs : List Word) :
    stream ⟨(ProtectedBytes.encode 32 xs).toArray⟩ = value xs := by
  funext i
  have size : (ProtectedBytes.encode 32 xs).length = 32*xs.length := by
    simp [ProtectedBytes.encode,List.length_flatMap,little_length,List.map_const',
      List.sum_replicate_nat,Nat.mul_comm]
  simp only [stream,ByteArray.size,List.size_toArray,size,block]
  split
  · exact ProtectedBytes.at_word xs i
  · rw [value,List.getElem?_eq_none (by omega)]
    rfl

variable {P : Record.Plan}

theorem table (lim : Limits P) :
    ((ProverBytes.tape (32*sites P)).map fun xs => labels P ⟨xs.toArray⟩).Perm
      ((words P).map (SimulationStep.table P)) := by
  rw [← SimulationStep.entries lim]
  apply List.Perm.trans ((ProtectedBytes.encoded 32 _).symm.map _)
  rw [List.map_map]
  apply List.Perm.of_eq
  change ((words P).map _) = _
  apply List.map_congr_left
  intro xs _
  funext a
  simp only [Function.comp_def,labels,stream_eq,value,SimulationStep.table,List.getElem?_toArray]

private theorem toSeeds (n : Nat) :
    ((Sampling.draws (List.finRange (2^256)) n).map value) = seeds n := by
  induction n with
  | zero =>
    rw [Sampling.draws,seeds,List.map_cons,List.map_nil]
    rfl
  | succ n ih =>
    rw [Sampling.draws,seeds,List.map_flatMap,← ih]
    refine congrArg (fun f : Word → List (Nat → Word) => (List.finRange (2^256)).flatMap f) ?_
    funext w
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro xs _
    funext i
    cases i <;> rfl

theorem background (n : Nat) :
    ((ProverBytes.tape (32*n)).map fun xs => stream ⟨xs.toArray⟩).Perm (seeds n) := by
  apply List.Perm.trans ((ProtectedBytes.encoded 32 n).symm.map _)
  rw [List.map_map,← toSeeds]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro xs _
  exact stream_eq xs

open ProtectedPrefix (Prefix height gold)
open SaltedBatch (Schedule)
open SaltedBatch.Schedule (Roots)
open Merkle.Batch (ordered mem_ordered)

-- Only the background bytes consumed by distinct keys can affect
-- either the value or the number of subsequent requests.
theorem prefix_eq {A : Type} {n : Nat} (q : Schedule.Reads A n) (a b : Bytes)
    (same : let k := 32*(SimulationBackground.measure q (stream ⟨a.toArray⟩)).draws
            a.take k = b.take k) :
    SimulationBackground.measure q (stream ⟨a.toArray⟩) =
      SimulationBackground.measure q (stream ⟨b.toArray⟩) := by
  apply SimulationBackground.prefix_eq
  intro j hj
  let k := 32*(SimulationBackground.measure q (stream ⟨a.toArray⟩)).draws
  have bound : 32*j+32 ≤ k := by unfold k; omega
  have prior := congrArg (List.take (32*j+32)) same
  rw [List.take_take,List.take_take,Nat.min_eq_left bound] at prior
  have sizes := congrArg List.length prior
  simp only [List.length_take] at sizes
  simp only [stream,ByteArray.size,List.size_toArray,block,List.take_drop,prior]
  simp only [show 32*j+32 ≤ a.length ↔ 32*j+32 ≤ b.length by omega]

-- Each branch fixes the set of relevant salt words before reading
-- them. A repeated path or a later adaptive request for the same
-- disclosed row cannot add another salt address.
theorem salts (p : Prefix) (nonce : p.nonce.length = 32) (lim : Limits P)
    {A : Type} {n : Nat} (observe : ProtectedPrivacy.Observer A n) (fixed : Salts)
    {sel : NativeProjection.Selection} {u : LinkedComplete.Field sel}
    (ok : ProtectedSetup.Chosen P sel u) (roots : Roots)
    (t : SimulationTape.Tape (ProtectedSetup.script lim ok)) :
    ∃ js : List Nat, js.length ≤ 7168 ∧ (∀ j ∈ js, j < sites P) ∧
      ∀ a b : ByteArray, (∀ j ∈ js, stream a j = stream b j) →
        SimulationBranch.requestsAt p nonce lim observe fixed ok roots (labels P a) t =
          SimulationBranch.requestsAt p nonce lim observe fixed ok roots (labels P b) t := by
  let pass := SimulationVector.drive p P sel u roots (SimulationMasks.prepare p lim ok t).2
  let batch := (trees P).select
    (ProtectedBatch.choice (height P) (gold P) pass.late.ids pass.early.ids)
  let addr := fun a => offset (trees P).height a (trees P).trees
  let js := batch.trees.flatMap fun k => (ordered (batch.ids k)).map fun i => addr (k,i)
  refine ⟨js,?_,?_,?_⟩
  · simp only [js,List.length_flatMap,List.length_map]
    exact SimulationStep.requests (l:=height P) (g:=gold P)
      pass.late.ids pass.early.ids pass.late.count pass.early.count
  · intro j hj
    obtain ⟨k,hk,seen⟩ := List.mem_flatMap.mp hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp seen
    have present : (k,i) ∈ (trees P).sites := List.mem_flatMap.mpr
      ⟨k,hk,List.mem_map.mpr ⟨i,List.mem_range.mpr (batch.bounded k hk i (mem_ordered.mp hi)),rfl⟩⟩
    rw [← SimulationStep.entries lim]
    unfold addr
    rw [SimulationStep.offset_eq]
    exact List.idxOf_lt_length_iff.mpr present
  · intro a b agree
    apply SimulationBranch.requestsAt_congr
    intro _ _ _ site live shown
    exact agree (addr site) (List.mem_flatMap.mpr
      ⟨site.1,live.1,List.mem_map.mpr ⟨site.2,mem_ordered.mpr shown,rfl⟩⟩)

#guard
  let b := ByteArray.mk ((little 32 511 ++ little 32 1024 ++ [1]).toArray)
  (stream b 0).val == 511 && (stream b 1).val == 1024 && stream b 2 == 0 && stream b 3 == 0

#print axioms prefix_eq
#print axioms salts
#print axioms stream_eq
#print axioms table
#print axioms background
end No.SimulationWords
