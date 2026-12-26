import GoldFinish
import GoldRouteCost
import GoldFinalCost

/- A conservative per-file budget. All repeated calls count, including
   the successful replay. Invalid files still pay for all reached work. -/
namespace No.GoldFinish
open GoldRouteCalls (cost step skip test cap)
open GoldLink (General View)
open GoldProtocol (Mode)
open Encoding (Bytes)
variable {hash : NativeFri.Suite} {m : Mode} {P : Record.Plan}
    {source : String} {fuel : Nat} {b : Bytes} {v : View}

theorem assembling (law : NativeJoint.Xof hash) (fuel : Nat) (m : Mode)
    (p : Record.Plan) (raw : Bytes) (frame : GoldProtocol.Frame) :
    cost hash (assemble fuel m p raw frame) ≤ cap fuel + 2 := by
  unfold assemble
  refine step (n:=1) (m:=cap fuel+1) (Nat.le_refl _) (by omega) ?_
  intro compiled _
  refine step (n:=1) (m:=cap fuel) (Nat.le_refl _) (by omega) ?_
  intro pin _
  exact step (GoldRouteCalls.budget fuel m p raw compiled pin frame.nonce frame.late hash law)
    (m:=0) (Nat.le_refl _) (fun _ _ => Nat.zero_le _)

private theorem before (law : NativeJoint.Xof hash) :
    cost hash (check fuel m source b) ≤ cap fuel + 3 := by
  unfold check
  apply skip
  intro p _
  refine step (n:=1) (m:=cap fuel+2) (Nat.le_refl _) (by omega) ?_
  intro raw _
  apply skip
  intro frame _
  apply test
  intro _
  apply test
  intro _
  exact assembling law ..

theorem reading (law : NativeJoint.Xof hash) :
    cost hash (replay fuel m source b) ≤ cap fuel + 4 + GoldEarlyCalls.limit := by
  unfold replay
  refine step (before law) (m:=GoldEarlyCalls.limit + 1) (by omega) ?_
  intro r _
  refine step (n:=1) (m:=GoldEarlyCalls.limit) (Nat.le_refl _) (by omega) ?_
  intro raw _
  apply skip
  intro frame _
  apply skip
  intro keys _
  apply skip
  intro st _
  exact step (GoldEarlyCalls.count law m.r st r.late.context keys r.opening)
    (m:=0) (Nat.le_refl _) (fun _ _ => Nat.zero_le _)

private theorem length_chain {p : PrimeField.Modulus} (state : Bytes)
    (ls : List (Bytes × PrimeField.Residue p)) :
    (GoldLateAgenda.chain p state ls).1.length = ls.length := by
  induction ls generalizing state with
  | nil => rfl
  | cons hd tail ih => cases hd; rw [GoldLateAgenda.chain,List.length_cons,List.length_cons,ih]

private theorem length_early (p : LinkedRetry.Parameters) (state : Bytes) (g z : GoldCubic.E)
    (ls : List GoldFri.Layer) :
    ((GoldEarlyRegistry.foldRequests p state g z ls).flatMap GoldEarlyRegistry.inputs).length =
      ls.length := by
  induction ls generalizing state g z with
  | nil => rfl
  | cons hd tail ih =>
    cases hd
    simp only [GoldEarlyRegistry.foldRequests,List.flatMap_cons,GoldEarlyRegistry.inputs,
      List.length_append,List.length_cons,List.length_nil,ih]
    omega

private theorem messages (proper : NativeMerkle.Proper hash)
    (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source b v) (base ctx : Bytes) :
    (GoldFinalAudit.messages m P v base ctx).length ≤ 76 := by
  have extra (msg : Bytes) : (GoldLateAgenda.extra msg).length = 9 := by
    simp [GoldLateAgenda.extra]
  have late := (GoldFinalMerkle.late_cost proper parsed read).2
  obtain ⟨small,_,early,_⟩ := GoldEarlyAgenda.inputs (hash:=hash) read.2.2.2.2
  cases m <;>
    simp only [GoldFinalAudit.messages,GoldFinalAudit.native,GoldFinalAudit.early,
      GoldLateAgenda.common,GoldLateAgenda.seeds,List.length_append,List.length_map,
      List.length_cons,List.length_nil,List.length_range,length_chain,extra,length_early] <;>
    omega

section Early
open MerklePrefix

private theorem receive_len {A : Type} (reader : BatchBytes.Reader A) (fmt : Schema A)
    (digest : Bytes → Pin) (root : Pin) (ids : List Nat) (bs : Bytes) :
    (MerkleCalls.receive reader fmt digest root ids bs).1.length ≤ 2^(fmt.height+1) := by
  unfold MerkleCalls.receive
  split
  · exact Nat.zero_le _
  · exact MerkleCalls.count ..

private theorem table_len {A : Type} {nonce t k root ids tail} {c : GoldMerkle.Code A}
    {r : GoldTables.Opening A}
    (read : GoldTables.table hash.b3 nonce t c k root ids b = some (r,tail)) :
    r.calls.length ≤ 2^(k+3) := by
  unfold GoldTables.table at read
  split at read <;> try contradiction
  obtain ⟨⟨rows,rest⟩,_,done⟩ := Option.bind_eq_some_iff.mp read
  cases done
  cases nonce with
  | none => exact receive_len ..
  | some n =>
    dsimp only [SaltedMerkle.receive]
    split
    · exact receive_len ..
    · exact Nat.zero_le _

private theorem layers_len {digest ids terminal ls} {r : GoldFri.Read}
    (ok : GoldFri.batches digest ids terminal ls b = some r) :
    r.calls.length ≤ 2^(ls.length+3) := by
  induction ls generalizing b r with
  | nil => cases ok; exact Nat.zero_le _
  | cons pair ls ih =>
    obtain ⟨root,beta⟩ := pair
    rw [GoldFri.batches] at ok
    split at ok <;> try contradiction
    obtain ⟨⟨rows,rest⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨part,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rw [List.length_cons,show ls.length+1+3 = ls.length+3+1 by omega,Nat.pow_succ,Nat.mul_two]
    dsimp only
    rw [List.length_append]
    refine Nat.add_le_add (ih read) ?_
    exact receive_len ..

private theorem early_traffic {reserve st ctx keys opening pkt}
    (read : GoldMix.readChecked hash.b3 reserve st ctx keys opening = some pkt) :
    (GoldTableHistory.calls pkt).length ≤ 5*2^21 := by
  obtain ⟨⟨_,_⟩,setup,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,ok,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp read
  cases done
  obtain ⟨⟨_,_⟩,fri,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,first,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,last,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨mask,_⟩,blind,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  obtain ⟨_,_,_,_,_,_,_,_,finished⟩ := GoldFri.queries fri
  obtain ⟨_,batches,depth,_⟩ := GoldFri.replayed finished
  have fold := layers_len batches
  have small := (GoldMix.prepared setup).1
  have cap : EarlyGeometry.depth (GoldMix.width reserve st) ≤ 18 := by
    rw [EarlyGeometry.depth,Nat.succ_le_iff,Nat.log2_lt (by omega)]
    omega
  have left := table_len (hash:=hash) first
  have right := table_len (hash:=hash) last
  have pad : mask.calls.length ≤ 2^((2^EarlyGeometry.depth (GoldMix.width reserve st)).log2+3) := by
    unfold GoldTables.blind at blind
    split at blind
    · cases blind; exact Nat.zero_le _
    · exact table_len (hash:=hash) blind
  have bound : 2^(EarlyGeometry.depth (GoldMix.width reserve st) + 3) ≤ 2^21 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  simp only [GoldTableHistory.calls,List.length_append]
  dsimp only at fold
  rw [depth,Nat.log2_two_pow,show ∀ k, k+1+3 = k+3+1 from fun _ => by omega,Nat.pow_succ] at fold
  rw [Nat.log2_two_pow] at left right pad
  omega
end Early

def extra := 10 + 76 + (2^20 + 5*2^21)
def perFile (fuel : Nat) := cap fuel + 4 + GoldEarlyCalls.limit + extra

theorem audit (proper : NativeMerkle.Proper hash)
    (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source b v) :
    (GoldFinalAudit.entries proper m P source v).length ≤ extra := by
  rw [GoldFinalAudit.count,GoldFinalMerkle.digest_calls,List.length_append]
  obtain ⟨late,_⟩ := GoldFinalMerkle.late_cost proper parsed read
  have early := early_traffic (hash:=hash) read.2.2.2.2
  have n := messages proper parsed read (GoldOuterReplay.base hash m P source v)
    (GoldMix.context hash.b3 v.run.late.context v.keys)
  have a := Nat.le_trans (List.length_filterMap_le NativeBatchCalls.convert _) late
  have c := Nat.le_trans (List.length_filterMap_le NativeBatchCalls.convert _) early
  unfold extra
  cases m <;> dsimp only <;> omega

theorem verify_budget (parsed : TextRecord.decodePlan source = some P)
    (fuel : Nat) (m : Mode) (b : Bytes) :
    NativeIdeal.Budget (verify fuel m P source b) (perFile fuel) := by
  intro hash law
  rw [verify,NativeCalls.Program.run_bind,List.length_append]
  apply Nat.add_le_add (reading law)
  have eq := replay_eq law fuel m source b
  unfold NativeCalls.Program.value at eq
  rw [eq]
  cases ok : GoldReplay.replay hash fuel m source b with
  | none => exact Nat.zero_le _
  | some v =>
    have read := GoldReplay.replay_iff.mp ok
    simp only [NativeCalls.Program.run_bind,
      show ∀ x : Bool, (pure x : NativeCalls.Program _).run hash = ([],x) from fun _ => rfl,
      List.append_nil,GoldFinalAudit.run (fun msg => law.size .blake msg 32) parsed read.general]
    exact audit _ parsed read.general

theorem counted {obs : Observer} {Q F : Nat}
    (parsed : TextRecord.decodePlan source = some P)
    (old : NativeIdeal.Budget obs Q)
    (count : ∀ h, NativeJoint.Xof h → (obs.value h).length ≤ F) :
    NativeIdeal.Budget (compile fuel m P source obs) (Q+F*perFile fuel) :=
  budget old count (verify_budget parsed fuel m)

theorem runtime : perFile 256 = 23212055 := by decide
#print axioms audit
#print axioms counted
end No.GoldFinish
