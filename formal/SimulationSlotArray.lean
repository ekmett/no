import SimulationSlotBytes

/- One packed byte array per attempted slot. Only the nonce is
   converted to a byte list. Table lookups read their requested word
   directly, and both field scans advance a cursor in the same array. -/
namespace No.SimulationSlotArray
set_option autoImplicit false
open Encoding (Bytes decode)
open SaltedBatch (Word Salts)
open ProverBytes (Draw)
open SimulationStep (sites trees offset nativeCount earlyCount)
open SimulationIndexed (Action)
open SingleRelease (Source)
open NativeFri (Suite)
open SimulationBatch (Slot)

variable {q : Nat} {P : Record.Plan} {A : Type}

-- Replay uses only 8-byte and 32-byte words. No per-word slice.
private def little (a : ByteArray) (i : Nat) : (n : Nat) → i+n ≤ a.size → Nat
  | 0,_ => 0
  | n+1,h => a[i].toNat + 256 * little a (i+1) n (by omega)

private theorem little_eq (a : ByteArray) (i n : Nat) (h : i+n ≤ a.size) :
    little a i n h = decode ((a.data.toList.drop i).take n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hi : i < a.data.toList.length := by
      rw [Array.length_toList]
      change i < a.size
      omega
    rw [List.drop_eq_getElem_cons hi,List.take_succ_cons,decode,little,ih]
    rw [Array.getElem_toList]
    rfl

private theorem slice (a : ByteArray) (i n : Nat) :
    (a.extract i (i+n)).data.toList = (a.data.toList.drop i).take n := by
  simp [ByteArray.extract,ByteArray.copySlice,ByteArray.empty,ByteArray.emptyWithCapacity,
    List.extract]

def window (a : ByteArray) (start count j : Nat) : Word :=
  let i := start + 32*j
  if h : j < count ∧ i+32 ≤ a.size then Fin.ofNat _ (little a i 32 h.2)
  else 0

theorem window_eq (a : ByteArray) (start count j : Nat) :
    window a start count j =
      SimulationWords.stream ⟨((a.data.toList.drop start).take (32*count)).toArray⟩ j := by
  dsimp only [window,SimulationWords.stream]
  simp only [ByteArray.size,List.size_toArray,List.length_take,List.length_drop,Array.length_toList]
  split
  · rename_i enough
    rw [if_pos (by omega),slice,little_eq]
    simp only [List.drop_take,List.take_take,List.drop_drop]
    rw [Nat.min_eq_left (by omega)]
  · rw [if_neg (by omega)]

#print axioms window_eq

-- The count also limits reads when another table follows in the array.
@[macro_inline] def labels (P : Record.Plan) (a : ByteArray) (start : Nat) : Salts :=
  let s := trees P
  let n := sites P
  let data := a
  let base := start
  fun x => window data base n (offset s.height x s.trees)

theorem labels_eq (P : Record.Plan) (a : ByteArray) (start : Nat) :
    labels P a start =
      SimulationWords.labels P ⟨((a.data.toList.drop start).take (32*sites P)).toArray⟩ := by
  funext x
  exact window_eq a start (sites P) (offset (trees P).height x (trees P).trees)

-- Both acceptance and rejection advance the same cursor. Only an
-- accepted word decrements the outstanding field demand.
private def loop (d : Draw q) (a : ByteArray) (i k : Nat) (acc : List (Fin q)) :
    Option (List (Fin q) × Nat) :=
  match k with
  | 0 => some (acc.reverse,i)
  | n+1 =>
    if h : 0 < d.width ∧ i + d.width ≤ a.size then
      match d.sample (little a i d.width h.2) with
      | none => loop d a (i+d.width) (n+1) acc
      | some x => loop d a (i+d.width) n (x::acc)
    else none
termination_by a.size - i
decreasing_by all_goals omega

def scan (d : Draw q) (a : ByteArray) (i k : Nat) := loop d a i k []

private theorem loop_eq (d : Draw q) (a : ByteArray) (i k : Nat) (acc : List (Fin q)) :
    (loop d a i k acc).map (fun z => (z.1,a.data.toList.drop z.2)) =
      GoldPaddedTape.loop d k (a.data.toList.drop i) acc := by
  cases k with
  | zero => rw [loop,GoldPaddedTape.loop]; rfl
  | succ n =>
    rw [loop,GoldPaddedTape.loop]
    dsimp only
    have iff : 0 < d.width ∧ ((a.data.toList.drop i).take d.width).length = d.width ↔
        0 < d.width ∧ i+d.width ≤ a.size := by
      simp only [List.length_take,List.length_drop,Array.length_toList,ByteArray.size]
      omega
    split
    · rename_i h
      rw [dif_pos (iff.mpr h),List.drop_drop,little_eq]
      cases d.sample (decode ((a.data.toList.drop i).take d.width)) with
      | none => exact loop_eq d a (i+d.width) (n+1) acc
      | some x => exact loop_eq d a (i+d.width) n (x::acc)
    · rename_i h
      rw [dif_neg (fun g => h (iff.mp g))]
      rfl
termination_by a.size-i
decreasing_by all_goals omega

theorem scan_eq (d : Draw q) (a : ByteArray) (i k : Nat) :
    (scan d a i k).map (fun z => (z.1,a.data.toList.drop z.2)) =
      GoldPaddedTape.scan d k (a.data.toList.drop i) :=
  loop_eq d a i k []

#print axioms labels_eq
#print axioms scan_eq
-- A truncated word and the first word of the next table both miss.
#guard window ⟨(Array.replicate 31 7)⟩ 0 1 0 == 0
#guard window ⟨(Array.replicate 64 7)⟩ 0 1 1 == 0
#guard (window ⟨#[9,1] ++ Array.replicate 31 0⟩ 1 1 0).val == 1

-- Reject one whole word, accept the next and leave the partial suffix.
#guard ((scan ProverBytes.gold ⟨Array.replicate 8 255 ++ Array.replicate 9 0⟩ 0 1).map
  Prod.snd) == some 16
#guard (scan ProverBytes.gold ⟨Array.replicate 8 255 ++ Array.replicate 7 0⟩ 0 1).isNone

private def stages (d : Draw q) (a : ByteArray) (i n m : Nat)
    (unpack : List (Fin q) → List Goldilocks.F → Option A) : Option A := do
  let (xs,j) ← scan d a i n
  let (ys,_) ← scan ProverBytes.gold a j m
  unpack xs ys

private theorem stages_eq (d : Draw q) (a : ByteArray) (i n m : Nat)
    (unpack : List (Fin q) → List Goldilocks.F → Option A) :
    stages d a i n m unpack =
      (do let (xs,bs) ← GoldPaddedTape.scan d n (a.data.toList.drop i)
          let (ys,_) ← GoldPaddedTape.scan ProverBytes.gold m bs
          unpack xs ys) := by
  rw [← scan_eq]
  unfold stages
  cases scan d a i n with
  | none => rfl
  | some pair =>
    obtain ⟨xs,j⟩ := pair
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [← scan_eq]
    cases scan ProverBytes.gold a j m <;> rfl

open ProtectedSetup (Limits Chosen script)

def fields {sel : NativeProjection.Selection} {u : LinkedComplete.Field sel}
    (lim : Limits P) (ok : Chosen P sel u) (a : ByteArray) (i : Nat) :
    Option (SimulationTape.Tape (script lim ok)) :=
  stages (ProtectedBytes.native sel) a i (nativeCount P) (earlyCount P)
    (SimulationFields.unpack lim ok)

theorem fields_eq {sel : NativeProjection.Selection} {u : LinkedComplete.Field sel}
    (lim : Limits P) (ok : Chosen P sel u) (a : ByteArray) (i : Nat) :
    fields lim ok a i = SimulationFields.run lim ok (a.data.toList.drop i) :=
  stages_eq (ProtectedBytes.native sel) a i (nativeCount P) (earlyCount P)
    (SimulationFields.unpack lim ok)

private def finish {c : Source P} (a : ByteArray) (i : Nat) (salt : Salts) :
    Action c A → A
  | .done result => result
  | .draw s fail send =>
    match fields c.limits s.2.property a i with
    | none => fail ()
    | some t => send salt t

private theorem finish_eq {c : Source P} (a : ByteArray) (i : Nat) (salt : Salts)
    (act : Action c A) : finish a i salt act =
      SimulationBytes.finish act salt (a.data.toList.drop i) := by
  cases act <;> simp only [finish,SimulationBytes.finish,fields_eq]
  rfl

#print axioms fields_eq

def replay (c : Source P) (h : Suite) (a : ByteArray) : Slot :=
  let width := 32*sites P
  let nonce := (a.extract 0 32).data.toList
  let action := SimulationSlot.run c h nonce (labels P a 32)
  finish a (32+width+width) (labels P a (32+width)) action

theorem replay_eq (c : Source P) (h : Suite) (a : ByteArray) :
    replay c h a = SimulationSlotBytes.replay c h a.data.toList := by
  have nonce : (a.extract 0 32).data.toList = a.data.toList.take 32 := slice a 0 32
  simp only [replay,SimulationSlotBytes.replay,SimulationSlotBytes.read,
    nonce,labels_eq,finish_eq,List.drop_drop]

#print axioms replay_eq
end No.SimulationSlotArray
