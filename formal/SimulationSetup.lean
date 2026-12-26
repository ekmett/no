import SimulationTraffic
import SimulationBytes

/- Public setup for the byte simulator. Meter the actual selector and
   outside-point calls on the chosen path before reading any arithmetic
   tape. A failed selection, binding, draw or guard still has a cost. -/
namespace No.SimulationSetup
open NativeCalls (Program Entry)
open SimulationTraffic
open NativeFri (Suite)
open NativeProjection (Selection)
open ProtectedPrefix (Prefix rows word)
open GoldRequest (ring active spares scalarBytes)
open GoldRouteCalls (Step eval ask select load read)
open SaltedBatch (Word Salts)
open SaltedBatch.Schedule (Roots)
open Encoding (Bytes)
open LinkedComplete (Field)
variable {P : Record.Plan}
set_option exponentiation.threshold 520

private def commit (P : Record.Plan) (source : String) (nonce : Bytes) (bits : Word) :
    Step Bytes := do
  let raw ← ask source.toUTF8.data.toList 32
  let compiled ← ask (Compare.render (ring P)).toUTF8.data.toList 32
  ask (GoldProtocol.preimage .padded P raw compiled nonce (word bits)) 32

private def pair (P : Record.Plan) (source : String) (pin : Bytes) (trace aux : Word) :
    Step Bytes := do
  let raw ← ask source.toUTF8.data.toList 32
  let compiled ← ask (Compare.render (ring P)).toUTF8.data.toList 32
  GoldRouteCalls.binding "v3" raw compiled pin (active P) (spares P) (scalarBytes P)
    ⟨word trace,word aux,[],[]⟩

private def sample (P : Record.Plan) (fuel : Nat) (s : Selection) (pin table : Bytes) :
    Step (Field s) := do
  let size := 4*rows P
  let shift ← load (NativeFri.cosetShift s.field size)
  guard (shift ≠ 0)
  let u ← read (NativeCalls.point fuel s.field pin ⟨none,size,table,[]⟩ shift (List.range' 0 128))
  let rot := GoldRotatedLate.rotation s size shift
  let rotated := (rot*shift)^size
  guard (rot ≠ 0 ∧ rotated ≠ 1 ∧ rotated ≠ shift^size ∧ (u/rot)^size ≠ shift^size)
  return u

abbrev Pick := Σ s : Selection, Field s

-- Match the two independent calls to ProtectedPrefix.pin and the
-- additional source and compiled digests in ProtectedPrefix.binding.
def program (P : Record.Plan) (source : String) (nonce : Bytes) (fuel : Nat) (rs : Roots) :
    Step Pick := do
  let bits := rs[0]?.getD 0
  let s ← select (← commit P source nonce bits)
  let root ← commit P source nonce bits
  let table ← pair P source root (rs[1]?.getD 0) (rs[2]?.getD 0)
  let u ← sample P fuel s root table
  return ⟨s,u⟩

def chosen (p : Prefix) (P : Record.Plan) (rs : Roots) : Option Pick := do
  let bits := rs[0]?.getD 0
  let s ← ProtectedPrefix.field p P bits
  let u ← ProtectedPrefix.outside p P s bits (rs[1]?.getD 0) (rs[2]?.getD 0)
  return ⟨s,u⟩

private theorem commit_eq (p : Prefix) (P : Record.Plan) (b : Word) :
    eval p.hash (commit P p.source p.nonce b) = some (ProtectedPrefix.pin p P (word b)) := by
  simp only [commit,GoldRouteCalls.eval_bind,GoldRouteCalls.eval_ask,Option.bind_eq_bind,Option.bind_some]
  rfl

private theorem pair_eq (p : Prefix) (P : Record.Plan) (pin : Bytes) (trace aux : Word) :
    eval p.hash (pair P p.source pin trace aux) =
      ProtectedPrefix.binding p P pin (word trace) (word aux) := by
  simp only [pair,GoldRouteCalls.eval_bind,GoldRouteCalls.eval_ask,GoldRouteCalls.padded_binding,
    Option.bind_eq_bind,Option.bind_some]
  rfl

private theorem sample_eq (h : Suite) (P : Record.Plan) (p : Prefix) (s : Selection)
    (pin table : Bytes) :
    eval h (sample P p.fuel s pin table) =
      ProtectedPrefix.draw {p with hash := h} P s pin table := by
  simp only [sample,ProtectedPrefix.draw,GoldRouteCalls.eval_bind,
    GoldRouteCalls.eval_guard,GoldRouteCalls.eval_read,GoldRouteCalls.eval_load,
    NativeCalls.point_eq,GoldRouteCalls.eval_pure]
  rfl

theorem program_eq (p : Prefix) (P : Record.Plan) (rs : Roots) :
    eval p.hash (program P p.source p.nonce p.fuel rs) = chosen p P rs := by
  simp only [program,chosen,ProtectedPrefix.field,ProtectedPrefix.outside,
    GoldRouteCalls.eval_bind,commit_eq,pair_eq,GoldRouteCalls.eval_select,sample_eq,
    Option.bind_eq_bind,Option.bind_some,Option.bind_assoc,GoldRouteCalls.eval_pure]
  rfl


section Cost
variable (w : Nat → Nat) (h : Suite)

private theorem guard_cost {A : Type} {c : Prop} [Decidable c]
    {k : Unit → Step A} {n : Nat}
    (go : c → fee w h (k ()) ≤ n) :
    fee w h (guard c >>= k) ≤ n := by
  by_cases live : c
  · rw [guard,if_pos live]
    exact go live
  · rw [guard,if_neg live]
    exact Nat.zero_le _

private theorem digest_cost (m : Bytes) :
    fee w h (GoldRouteCalls.digest m) ≤ w 32 := by
  unfold GoldRouteCalls.digest
  refine step w h (a:=w 32) (b:=0) (Nat.le_refl _) (Nat.le_refl _) ?_
  intro _ _
  exact guard_cost w h fun _ => Nat.le_refl _

private theorem commit_cost (P : Record.Plan) (src : String) (nonce : Bytes) (b : Word) :
    fee w h (commit P src nonce b) ≤ 3*w 32 := by
  unfold commit
  refine step w h (a:=w 32) (b:=2*w 32) (Nat.le_refl _) (by omega) ?_
  intro _ _
  exact step w h (a:=w 32) (b:=w 32) (Nat.le_refl _) (by omega)
    (fun _ _ => Nat.le_refl _)

private theorem pair_cost (P : Record.Plan) (src : String) (pin : Bytes) (trace aux : Word) :
    fee w h (pair P src pin trace aux) ≤ 5*w 32 := by
  unfold pair GoldRouteCalls.binding
  refine step w h (a:=w 32) (b:=4*w 32) (Nat.le_refl _) (by omega) ?_
  intro _ _
  refine step w h (a:=w 32) (b:=3*w 32) (Nat.le_refl _) (by omega) ?_
  intro _ _
  refine step w h (b:=2*w 32) (digest_cost ..) (by omega) ?_
  intro _ _
  exact step w h (b:=w 32) (digest_cost ..) (by omega) (fun _ _ => digest_cost ..)

private theorem sample_cost (P : Record.Plan) (fuel : Nat) (s : Selection) (pin table : Bytes) :
    fee w h (sample P fuel s pin table) ≤ 128 * prefixes w 0 fuel := by
  unfold sample
  dsimp only
  refine step w h (a:=0) (b:=128*prefixes w 0 fuel) (Nat.le_refl _) (by omega) ?_
  intro _ _
  apply guard_cost
  intro _
  refine step w h (points w h ..) (b:=0) (by simp) ?_
  intro _ _
  exact guard_cost w h fun _ => Nat.le_refl _

theorem budget (P : Record.Plan) (src : String) (nonce : Bytes) (fuel : Nat) (rs : Roots) :
    fee w h (program P src nonce fuel rs) ≤
      (NativeProjection.limit + 11)*w 32 + 128 * prefixes w 0 fuel := by
  unfold program
  dsimp only
  let n := 128 * prefixes w 0 fuel
  refine step w h (commit_cost ..) (b:=NativeProjection.limit*w 32+8*w 32+n)
    (by rw [Nat.add_mul]; omega) ?_
  intro _ _
  refine step w h (selector w h _) (b:=8*w 32+n) (by omega) ?_
  intro _ _
  refine step w h (commit_cost ..) (b:=5*w 32+n) (by omega) ?_
  intro _ _
  refine step w h (pair_cost ..) (b:=n) (by omega) ?_
  intro _ _
  exact step w h (sample_cost ..) (b:=0) (Nat.le_refl _) (fun _ _ => Nat.le_refl _)
end Cost

-- Include the parent calls which produced the five roots. Each one
-- requests 32 bytes. The counts are independent of the tree labels.
private def execute (p : Prefix) (P : Record.Plan) (rs : Roots) (parents : Nat) :=
  count p.hash (program P p.source p.nonce p.fuel rs).run ⟨parents,32*parents⟩

private theorem result (p : Prefix) (P : Record.Plan) (rs : Roots) (parents : Nat) :
    (execute p P rs parents).2 = chosen p P rs := by
  rw [execute,counted]
  exact program_eq p P rs

private theorem qualifies {p : Prefix} {rs : Roots} {parents : Nat}
    {s : Selection} {u : Field s} (ok : (execute p P rs parents).2 = some ⟨s,u⟩) :
    ProtectedSetup.Chosen P s u := by
  rw [result] at ok
  simp only [chosen,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨t,_,x,hit,eq⟩ := ok
  cases eq
  exact ProtectedSetup.accepted p hit

def callsBound (P : Record.Plan) (fuel : Nat) :=
  SimulationStep.sites P - 5 + (NativeProjection.limit + 11) + 128*fuel

def bytesBound (P : Record.Plan) (fuel : Nat) :=
  32*(SimulationStep.sites P - 5) + (NativeProjection.limit + 11)*32 +
    128*(16*fuel*(fuel+1))

private theorem bounds (p : Prefix) (P : Record.Plan) (rs : Roots) (parents : Nat)
    (size : parents+5 = SimulationStep.sites P) :
    let t := (execute p P rs parents).1
    t.calls ≤ callsBound P p.fuel ∧ t.bytes ≤ bytesBound P p.fuel := by
  have left := budget (fun _ => 1) p.hash P p.source p.nonce p.fuel rs
  have right := budget id p.hash P p.source p.nonce p.fuel rs
  rw [fee,calls,prefix_calls,Nat.mul_one] at left
  rw [fee,prefix_bytes,Nat.mul_zero,Nat.zero_add] at right
  rw [execute,counted]
  simp only [callsBound,bytesBound,← size,Nat.add_sub_cancel,Nat.add_assoc] at left ⊢
  exact ⟨Nat.add_le_add_left left _,Nat.add_le_add_left right _⟩

open SingleRelease (Source Observation)
open SimulationIndexed (Action setup)
open SimulationStep (reductions)
open ProtectedOracle (parents)

variable {A B : Type} (c : Source P) (h : Suite) (nonce : Bytes)
    (n : Nat) (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (ls : Salts) (bg : Nat → Word)

-- Expose precisely the successful continuation, without recomputing
-- any public state in order to observe its costs.
def withSetup {X : Type} (p : Prefix) (P : Record.Plan) (ls : Salts)
    (stop : Unit → X)
    (go : Roots → (s : Selection) → (u : Field s) → ProtectedSetup.Chosen P s u → X) :
    Usage × X :=
  let reduced := reductions (parents p) ls P
  let rs := reduced.map Prod.fst
  let out := execute p P rs (reduced.map Prod.snd).sum
  (out.1,match ok : out.2 with
    | none => stop ()
    | some ⟨s,u⟩ => go rs s u (qualifies ok))

theorem setup_bound {X : Type} (p : Prefix) (lim : ProtectedSetup.Limits P)
    (ls : Salts) (stop : Unit → X)
    (go : Roots → (s : Selection) → (u : Field s) → ProtectedSetup.Chosen P s u → X) :
    let t := (withSetup p P ls stop go).1
    t.calls ≤ callsBound P p.fuel ∧ t.bytes ≤ bytesBound P p.fuel :=
  bounds p P _ _ (SimulationStep.parents lim _ ls)

def action : Usage × Action c (Observation B A) :=
  let p := setup c h nonce
  let first := before.run h
  let observe := RawPrivacy.compile p P (after first) n
  let reply := fun reads => (first,SimulationBackground.run reads bg)
  let fallback := fun _ : Unit => reply (observe none)
  withSetup p P ls (fun _ => .done (fallback ())) fun rs s u valid =>
    .draw ⟨s,u,valid⟩ fallback fun salt t =>
      reply (SimulationBranch.requestsAt p (NativeMerkle.pin nonce).property c.limits
        observe ls valid rs salt t)

theorem action_bound :
    let t := (action c h nonce n before after ls bg).1
    t.calls ≤ callsBound P c.fuel ∧ t.bytes ≤ bytesBound P c.fuel :=
  bounds (setup c h nonce) P _ _ (SimulationStep.parents c.limits _ ls)

private theorem dispatch {X : Type} (p : Prefix) (P : Record.Plan) (rs : Roots) (k : Nat)
    (stop : X) (go : (s : Selection) → (u : Field s) → ProtectedSetup.Chosen P s u → X) :
    (match ok : (execute p P rs k).2 with
      | none => stop
      | some ⟨s,u⟩ => go s u (qualifies ok)) =
    (match ProtectedPrefix.field p P (rs[0]?.getD 0) with
      | none => stop
      | some s =>
        match hit : ProtectedPrefix.outside p P s (rs[0]?.getD 0)
            (rs[1]?.getD 0) (rs[2]?.getD 0) with
        | none => stop
        | some u => go s u (ProtectedSetup.accepted p hit)) := by
  have agree := result p P rs k
  simp only [chosen,Option.bind_eq_bind] at agree
  cases sel : ProtectedPrefix.field p P (rs[0]?.getD 0) with
  | none =>
    rw [sel] at agree
    split
    · rfl
    · rename_i s u ok
      exact Option.noConfusion (ok.symm.trans agree)
  | some a =>
    rw [sel,Option.bind_some] at agree
    dsimp only
    split <;> split
    · rfl
    · rename_i failed u ok
      rw [ok,Option.bind_some] at agree
      exact Option.noConfusion (failed.symm.trans agree)
    · rename_i s u ok failed
      rw [failed] at agree
      exact Option.noConfusion (ok.symm.trans agree)
    · rename_i s u hit v ok
      rw [ok,Option.bind_some] at agree
      cases Option.some.inj (hit.symm.trans agree)
      rfl

theorem action_eq :
    (action c h nonce n before after ls bg).2 =
      SimulationIndexed.run c h nonce n before after ls bg := by
  let p := setup c h nonce
  let first := before.run h
  let observe := RawPrivacy.compile p P (after first) n
  let reply := fun reads : SaltedBatch.Schedule.Reads (RawPrivacy.Result A) n =>
    (first,SimulationBackground.run reads bg)
  let fallback := fun _ : Unit => reply (observe none)
  let reduced := reductions (parents p) ls P
  let rs := reduced.map Prod.fst
  exact dispatch (X:=Action c (Observation B A)) p P rs (reduced.map Prod.snd).sum
    (.done (fallback ())) fun s u valid =>
      .draw ⟨s,u,valid⟩ fallback fun salt t =>
        reply (SimulationBranch.requestsAt p (NativeMerkle.pin nonce).property c.limits
          observe ls valid rs salt t)

-- The same setup action drives the existing arithmetic continuation.
-- Only simulator-owned calls up to this dispatch are charged here.
-- The before/after programs and calls inside the continuation have
-- separate budgets.
variable (prior back salt : ByteArray) (fields : Bytes)

def run : Usage × Observation B A :=
  let a := action c h nonce n before after
    (SimulationWords.labels P prior) (SimulationWords.stream back)
  (a.1,SimulationBytes.finish a.2 (SimulationWords.labels P salt) fields)

theorem run_eq :
    (run c h nonce n before after prior back salt fields).2 =
      SimulationBytes.run c h n before after nonce prior back salt fields := by
  simp only [run,action_eq,SimulationBytes.run]

theorem run_bound :
    let t := (run c h nonce n before after prior back salt fields).1
    t.calls ≤ callsBound P c.fuel ∧ t.bytes ≤ bytesBound P c.fuel :=
  action_bound c h nonce n before after (SimulationWords.labels P prior)
    (SimulationWords.stream back)

theorem production (fuel : c.fuel = 256) :
    let t := (run c h nonce n before after prior back salt fields).1
    t.calls ≤ 3540646 ∧ t.bytes ≤ 246994112 := by
  have ⟨left,right⟩ := run_bound c h nonce n before after prior back salt fields
  have room := (SimulationStep.limits c.limits).1
  rw [fuel] at left right
  refine ⟨Nat.le_trans left ?_,Nat.le_trans right ?_⟩
  · unfold callsBound NativeProjection.limit
    omega
  · unfold bytesBound NativeProjection.limit
    omega

#print axioms program_eq
#print axioms budget
#print axioms action_eq
#print axioms run_eq
#print axioms run_bound
#print axioms production
end No.SimulationSetup
