import GoldRouteCalls
import NativeIdeal

/- An upper bound for both late routes. Count every requested prefix,
   even on an unsuccessful opening or a rejected field sample. -/
namespace No.GoldRouteCalls
open Encoding PrimeField
open NativeFri (Suite Transcript)
open NativeCalls (Program)
open NativeProjection (Selection)
open GoldLate (Packet)
open PaddingMask (Column)

variable {A B : Type} {hash : Suite}

private def cost (hash : Suite) (p : Step A) := (p.run.run hash).1.length

private theorem step {p : Step A} {k : A → Step B} {n m b : Nat}
    (bound : cost hash p ≤ n) (sum : n+m ≤ b)
    (next : ∀ a, eval hash p = some a → cost hash (k a) ≤ m) :
    cost hash (p >>= k) ≤ b := by
  change ((p.run >>= _).run hash).1.length ≤ b
  rw [Program.run_bind,List.length_append]
  refine Nat.le_trans (Nat.add_le_add bound ?_) sum
  cases h : (p.run.run hash).2 with
  | none => exact Nat.zero_le _
  | some a => exact next a h

private theorem skip {o : Option A} {k : A → Step B} {m : Nat}
    (next : ∀ a, o = some a → cost hash (k a) ≤ m) :
    cost hash (load o >>= k) ≤ m :=
  step (n:=0) (m:=m) (Nat.le_refl _) (by omega) next

private theorem test {cond : Prop} [Decidable cond] {k : Unit → Step A} {m : Nat}
    (next : cond → cost hash (k ()) ≤ m) :
    cost hash (guard cond >>= k) ≤ m := by
  by_cases h : cond
  · rw [guard,if_pos h]
    exact next h
  · rw [guard,if_neg h]
    exact Nat.zero_le _

private theorem fromRead {r : NativeCalls.Read A} {m : Nat}
    (cap : (r.run.run hash).1.length ≤ m) : cost hash (read r) ≤ m := by
  change ((r.run >>= _).run hash).1.length ≤ m
  rw [Program.run_bind,List.length_append]
  exact cap

private theorem field (hash : Suite) (fuel : Nat) (p : Modulus) (m : Bytes) :
    cost hash (fieldDraw fuel p m) ≤ fuel :=
  fromRead (NativeCalls.blocks_count hash p m 0 fuel)

private theorem batch_cost (proper : NativeMerkle.Proper hash) (f : MerklePrefix.Schema A)
    (ids : List Nat) (b : BatchBytes.Batch A) (expected : Bytes) :
    cost hash (batch f ids b expected) ≤ 2^(f.height+1) := by
  rw [batch]
  refine step (n:=2^(f.height+1)) (m:=0) ?_ (by omega) ?_
  · change ((NativeBatchCalls.lift _).run hash).1.length ≤ _
    rw [NativeBatchCalls.simulation proper]
    exact Nat.le_trans (List.length_filterMap_le _ _)
      (MerkleCalls.count f (NativeMerkle.digest proper) .raw ids b)
  · intro a _
    unfold guard
    split <;> exact Nat.zero_le _

private theorem layers_cost (proper : NativeMerkle.Proper hash) (s : Selection) (ids : List Nat)
    (ls : BatchBytes.Layers (Residue s.field)) :
    cost hash (layers s ids ls) ≤ 2^(ls.rounds+3) := by
  induction ls with
  | last => exact Nat.zero_le _
  | step root beta cells tail ih =>
    rw [layers]
    refine step (batch_cost proper ..) ?_ (fun _ _ => ih)
    change 2^(tail.rounds+2+1) + 2^(tail.rounds+3) ≤ 2^(tail.rounds+1+3)
    rw [show tail.rounds+1+3 = tail.rounds+3+1 by omega,Nat.pow_succ 2 (tail.rounds+3),Nat.mul_two]
    exact Nat.le_refl _

private theorem checks {s : Selection} {ids : List Nat} {ls : BatchBytes.Layers (Residue s.field)}
    {f : MerklePrefix.Schema A} {g : MerklePrefix.Schema B} {is : List Nat}
    {a : BatchBytes.Batch A} {b : BatchBytes.Batch B} {u v : Bytes}
    (proper : NativeMerkle.Proper hash) (small : ls.rounds ≤ 16)
    (left : f.height ≤ 17) (right : g.height ≤ 17) :
    cost hash (do
      layers s ids ls
      batch f is a u
      batch g is b v) ≤ 2^20 := by
  refine step (layers_cost proper ..) (m:=2^19) ?_ (fun _ _ => ?_)
  · have : 2^(ls.rounds+3) ≤ 2^19 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · refine step (batch_cost proper ..) ?_ (fun _ _ => batch_cost proper ..)
    have l : 2^(f.height+1) ≤ 2^18 := Nat.pow_le_pow_right (by decide) (by omega)
    have r : 2^(g.height+1) ≤ 2^18 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private theorem plainValid_cost (proper : NativeMerkle.Proper hash) (fuel : Nat) (s : Selection)
    (h : Nat) (packet : Packet) (t : Transcript s.field) (small : t.betas.length ≤ 16) :
    cost hash (plainValid fuel s h packet t) ≤ fuel + 2^20 := by
  unfold plainValid
  refine step (field ..) (m:=2^20) (by omega) (fun _ _ => ?_)
  apply skip
  rintro ⟨opened,rest⟩ decoded
  apply skip
  intro blind _
  have low : opened.layers.rounds ≤ 16 := by
    obtain ⟨_,_,decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨⟨_,_⟩,_,decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨⟨_,_⟩,_,decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨⟨_,_⟩,_,decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨⟨ls,_⟩,read,decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp decoded
    cases done
    change ls.rounds ≤ _
    rw [← (NativeMerkle.sizes ls t.ids).1,(NativeMerkle.layers_read read).1,List.length_zip]
    exact Nat.le_trans (Nat.min_le_right ..) small
  refine step (n:=2^20) (m:=0) ?_ (by omega) ?_
  · exact checks proper low (Nat.succ_le_succ low) (Nat.succ_le_succ low)
  · intro _ _
    unfold guard
    split <;> exact Nat.zero_le _

private theorem rotatedValid_cost (proper : NativeMerkle.Proper hash) (fuel : Nat) (s : Selection)
    (nonce : Bytes) (h : Nat) (packet : Packet) (t : Transcript s.field)
    (r : Column → Residue s.field) (w : GoldRotatedLate.Weights s.field)
    (z : Residue s.field) (proof : Bytes) (small : t.roots.length ≤ 16) :
    cost hash (rotatedValid fuel s nonce h packet t r w z proof) ≤ fuel + 2^20 := by
  unfold rotatedValid
  refine step (field ..) (m:=2^20) (by omega) (fun _ _ => ?_)
  apply skip
  intro opened decoded
  have low : opened.layers.rounds ≤ 16 := by
    obtain ⟨⟨ls,_⟩,read,decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨⟨_,_⟩,_,decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp decoded
    cases done
    change ls.rounds ≤ _
    rw [← (NativeMerkle.sizes ls t.ids).1,(NativeMerkle.layers_read read).1,List.length_zip]
    exact Nat.le_trans (Nat.min_le_left ..) small
  refine step (n:=2^20) (m:=0) ?_ (by omega) ?_
  · exact checks proper low (Nat.succ_le_succ low) (Nat.succ_le_succ low)
  · intro _ _
    unfold guard
    split <;> exact Nat.zero_le _

private theorem digest_cost (hash : Suite) (m : Bytes) : cost hash (digest m) ≤ 1 := by
  unfold digest
  refine step (n:=1) (m:=0) (Nat.le_refl _) (by decide) ?_
  intro _ _
  apply test
  intro _
  exact Nat.zero_le _

private theorem binding_cost (hash : Suite) (v : String) (raw compiled pin : Bytes)
    (active h bytes : Nat) (packet : Packet) :
    cost hash (binding v raw compiled pin active h bytes packet) ≤ 3 := by
  unfold binding
  refine step (digest_cost ..) (m:=2) (by decide) (fun _ _ => ?_)
  exact step (digest_cost ..) (by decide : 1+1 ≤ 2) (fun _ _ => digest_cost ..)

private theorem context_cost (hash : Suite) (pin : Bytes) (active h bytes n : Nat)
    (packet : Packet) (P : Record.Plan) (s : Selection) (t : Transcript s.field)
    (values : Column → Residue s.field) :
    cost hash (rotatedContext pin active h bytes n packet P s t values) ≤ 2 := by
  unfold rotatedContext
  apply skip
  intro _ _
  exact step (digest_cost ..) (by decide : 1+1 ≤ 2) (fun _ _ => digest_cost ..)

private theorem extra_cost (hash : Suite) (fuel : Nat) (p : Modulus) (msg : Bytes) :
    cost hash (extra fuel p msg) ≤ 9*fuel := by
  let row := fun i : UInt8 => (do
    let a ← fieldDraw fuel p (msg ++ [i,0])
    let b ← fieldDraw fuel p (msg ++ [i,1])
    let c ← fieldDraw fuel p (msg ++ [i,2])
    return (a,b,c))
  have three (i) : cost hash (row i) ≤ 3*fuel := by
    unfold row
    refine step (field ..) (m:=2*fuel) (by omega) (fun _ _ => ?_)
    refine step (field ..) (m:=fuel) (by omega) (fun _ _ => ?_)
    exact step (field ..) (by omega : fuel+0 ≤ fuel) (fun _ _ => Nat.zero_le _)
  refine step (three 0) (m:=6*fuel) (by omega) (fun _ _ => ?_)
  refine step (three 1) (m:=3*fuel) (by omega) (fun _ _ => ?_)
  exact step (three 2) (by omega : 3*fuel+0 ≤ 3*fuel) (fun _ _ => Nat.zero_le _)

private theorem log_bound {n : Nat} (cap : n ≤ 2^17) : n.log2 ≤ 17 := by
  by_cases low : n = 0
  · simp [low]
  · exact Nat.le_of_not_gt fun big => by
      have := (Nat.le_log2 low).mp (show 18 ≤ n.log2 from big)
      omega

private theorem rotatedDerive_cost (proper : NativeMerkle.Proper hash) (fuel : Nat)
    (s : Selection) (pin nonce table : Bytes) (size h : Nat) (packet : Packet)
    (cap : size ≤ 2^17) :
    cost hash (rotatedDerive fuel s pin nonce table size h packet) ≤ 169*fuel + 2 + 2^20 := by
  unfold rotatedDerive
  apply skip
  intro shift _
  apply test
  intro _
  refine step (fromRead (NativeCalls.point_count hash ..)) (m:=41*fuel+2+2^20)
    (by rw [List.length_range']; omega) ?_
  intro u _
  apply test
  intro _
  apply skip
  rintro ⟨r,proof⟩ _
  apply skip
  rintro ⟨claim,rest⟩ _
  refine step (digest_cost ..) (m:=41*fuel+1+2^20) (by omega) (fun _ _ => ?_)
  refine step (fromRead (NativeCalls.weight_count hash ..)) (m:=26*fuel+1+2^20)
    (by rw [List.length_range]; omega) (fun _ _ => ?_)
  refine step (extra_cost ..) (m:=17*fuel+1+2^20) (by omega) (fun _ _ => ?_)
  apply skip
  rintro ⟨ds,rest⟩ read
  apply skip
  rintro ⟨terminal,tail⟩ _
  have small : (packet.initial::ds).length ≤ 16 := by
    rw [List.length_cons,NativeMerkle.many_length read]
    have := log_bound cap
    omega
  refine step (fromRead (NativeCalls.fold_count hash ..)) (m:=fuel+1+2^20)
    (by have := Nat.mul_le_mul_right fuel small; omega) ?_
  rintro ⟨betas,seed⟩ _
  refine step (n:=1) (m:=fuel+2^20) (Nat.le_refl _) (by omega) (fun _ _ => ?_)
  apply skip
  intro draws _
  refine step (n:=fuel+2^20) (m:=0) ?_ (by omega) (fun _ _ => Nat.zero_le _)
  exact rotatedValid_cost proper _ _ _ _ _ _ _ _ _ _ small

-- Both modes have the same 128 outside-point counters and at most
-- 16 folds. Plain draws 16 weights and padded draws 25.
def cap (fuel : Nat) := NativeProjection.limit + 169*fuel + 7 + 2^20

private theorem plain_cost (proper : NativeMerkle.Proper hash) (fuel : Nat)
    (raw compiled pin : Bytes) (active h bytes : Nat) (packet : Packet) :
    cost hash (plain fuel raw compiled pin active h bytes packet) ≤ cap fuel := by
  unfold plain cap
  apply test
  intro _
  apply test
  intro _
  refine step (n:=NativeProjection.limit) (m:=169*fuel+7+2^20)
    (NativeCalls.selector_count ..) (by omega) (fun s _ => ?_)
  refine step (binding_cost ..) (m:=160*fuel+2+2^20) (by omega) (fun table _ => ?_)
  refine step (fromRead (NativeCalls.transcript_count hash ..)) (m:=fuel+1+2^20)
    (by omega) ?_
  intro t read
  apply test
  intro _
  have small : t.betas.length ≤ 16 := by
    rw [eval_read,transcript_eq] at read
    have good {A B : Type} {x : Except A B} {y} (hit : x.toOption = some y) : x = .ok y := by
      cases x with
      | error => contradiction
      | ok a => exact congrArg Except.ok (Option.some.inj hit)
    have derived := good read
    obtain ⟨_,parsed,_⟩ := NativeFri.sources derived
    obtain ⟨len,depth⟩ := NativeMerkle.derived_lengths derived
    have := log_bound (NativeFri.parse_size parsed).2.1
    omega
  refine step (plainValid_cost proper _ _ _ _ _ small) (m:=1) (by omega) (fun _ _ => ?_)
  exact step (digest_cost ..) (by decide : 1+0 ≤ 1) (fun _ _ => Nat.zero_le _)

private theorem rotated_cost (proper : NativeMerkle.Proper hash) (fuel : Nat)
    (raw compiled pin nonce : Bytes) (active h bytes earlyRows : Nat) (packet : Packet)
    (plan : Record.Plan) :
    cost hash (rotated fuel raw compiled pin nonce active h bytes earlyRows packet plan) ≤ cap fuel := by
  unfold rotated cap
  apply test
  intro _
  apply test
  intro _
  apply test
  intro bounds
  refine step (n:=NativeProjection.limit) (m:=169*fuel+7+2^20)
    (NativeCalls.selector_count ..) (by omega) (fun s _ => ?_)
  refine step (binding_cost ..) (m:=169*fuel+4+2^20) (by omega) (fun _ _ => ?_)
  refine step (rotatedDerive_cost proper _ _ _ _ _ _ _ _ (by omega)) (m:=2) (by omega) ?_
  rintro ⟨t,r⟩ _
  exact step (context_cost ..) (by decide : 2+0 ≤ 2) (fun _ _ => Nat.zero_le _)

theorem budget (fuel : Nat) (m : GoldProtocol.Mode) (P : Record.Plan)
    (raw compiled pin nonce : Bytes) (packet : Packet) :
    NativeIdeal.Budget (program fuel m P raw compiled pin nonce packet) (cap fuel) := by
  intro hash law
  have proper : NativeMerkle.Proper hash := fun msg => law.size .blake msg 32
  change cost hash (run ..) ≤ _
  cases m with
  | plain =>
    exact step (plain_cost proper ..) (m:=0) (Nat.le_refl _) (fun _ _ => Nat.zero_le _)
  | padded =>
    apply test
    intro _
    exact step (rotated_cost proper ..) (m:=0) (Nat.le_refl _) (fun _ _ => Nat.zero_le _)

theorem runtime_cap : cap 256 = 1191847 := by decide
#print axioms budget
#print axioms runtime_cap
end No.GoldRouteCalls
