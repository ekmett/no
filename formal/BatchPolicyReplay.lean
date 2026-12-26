import BatchPolicy
import BatchPrefix

/- Remove one table while determining the choice at that position.
   The earlier transcript agrees unless an earlier request named
   its nonce. This test uses no draw from the omitted position. -/
namespace No.BatchPolicy
open Encoding (Bytes)
open NativeWorld (Tape hashes)
open NativeCalls (Program Entry)
open NativeFri (Suite)
open OrdinaryPrivacy (RecordInput)
open SingleRelease (Source Space Allocated nonces)
open BatchAdaptive (Strategy Output Event Prelude compile post)
open BatchRows (Slot)
open BatchSuite (Overlay oracleAt install)
open BatchHybrid (product)
open DependentMixture (mix)
open ProtectedNonce (Safe)
open ProtectedSelection.Protocol (cost)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {A B : Type} {c : Source P} {s : Space P}
  {x : Tape} {b : Bytes} {k : Strategy B A} {policy : Policy B P}
  {pre : Program B} {r : Nat} {a : NativeRaw.Support} {w : Nat}
  {l rest : List (Writer P)} {old : List Bytes}

private theorem skip (left right : List Overlay) (v : Overlay) {b : Bytes} (ne : b ≠ v.1) :
    oracleAt b (left ++ v::right) = oracleAt b (left ++ right) := by
  induction left with
  | nil => simp [oracleAt,Ne.symm ne]
  | cons u left ih =>
    by_cases hit : u.1 = b
    · simp [oracleAt,hit]
    simpa only [oracleAt,List.cons_append,List.find?_cons,decide_eq_false hit] using ih

private theorem replay {first : Prelude B} {base other : Suite} {os os' : List Overlay}
    {past : Frames} (preserve : ∀ v ∈ l, oracleAt v.nonce os' = oracleAt v.nonce os)
    (same : NativeCalls.Agrees other
      ((compile (k first) (past ++ produce k policy base first os past l)).run base).1) :
    produce k policy other first os' past l = produce k policy base first os past l := by
  induction l generalizing past with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp preserve
    have read := BatchAdaptive.prefix_replay base (k first) (List.prefix_append ..) same
    have eq : choose k policy other first past = choose k policy base first past := by
      rw [choose,choose,Program.value,Program.value,read]
    rw [produce,produce,eq,head]
    congr 1
    apply ih tail
    simpa only [produce,List.append_assoc,List.cons_append,List.nil_append] using same

def earlier (k : Strategy B A) (policy : Policy B P) (pre : Program B)
    (x : Tape) (l rest : List (Writer P)) : Frames :=
  let os := layers l ++ layers rest
  let h := install P (hashes x) os
  produce k policy h (pre.run h) os [] l

def calls (k : Strategy B A) (policy : Policy B P) (pre : Program B)
    (x : Tape) (l rest : List (Writer P)) : List Entry :=
  let h := install P (hashes x) (layers l ++ layers rest)
  let first := pre.run h
  first.1 ++ ((compile (k first) (earlier k policy pre x l rest)).run h).1

def names (old : List Bytes) (l rest : List (Writer P)) :=
  old ++ (layers l ++ layers rest).map Prod.fst

def response (first : Prelude B) (obs : RawPrivacy.Result (BatchAdaptive.Transcript A)) :
    Output B A := (first,obs.2.2)

theorem focus (c : Source P) (right : ∀ v ∈ rest, Sim v)
    (safe : Safe b (calls k policy pre x l rest) (names old l rest))
    (v : Writer P) (id : v.nonce = b) :
    let os := layers l ++ layers rest
    let h := install P (hashes x) os
    let first := pre.run h
    let fs := earlier k policy pre x l rest
    let obs := fun f => post k first (fs ++ f::rest.map Writer.simulated)
    interact k policy pre x (l ++ v::rest) =
      response first (BatchRows.observeAt c x b os obs
        (Writer.pick (choose k policy h first fs) v)) := by
  intro os h first fs obs
  let os' := layers l ++ v.layer::layers rest
  let h' := install P (hashes x) os'
  have untouched : ∀ u ∈ os, u.1 ≠ b := by
    intro u hu eq
    exact safe.unused (List.mem_append_right _ (eq ▸ List.mem_map_of_mem hu))
  have same : h' = ProtectedOverlay.install h b
      (ProtectedPrefix.height P) (ProtectedPrefix.gold P) v.table := by
    unfold h' os'
    rw [Writer.layer,id,BatchSuite.focus _ _ _ _ _ _ untouched]
  have law : NativeCalls.Agrees h' (calls k policy pre x l rest) := by
    intro e seen
    rw [same]
    apply Eq.trans (safe.preserve seen h _ _ _ _)
    have agrees : NativeCalls.Agrees h (calls k policy pre x l rest) :=
      List.forall_mem_append.mpr ⟨pre.agrees,(compile (k first) fs).agrees⟩
    exact agrees e seen
  have ok : NativeCalls.Agrees h' first.1 ∧
      NativeCalls.Agrees h' ((compile (k first) fs).run h).1 :=
    List.forall_mem_append.mp law
  have preEq : pre.run h' = first := pre.replay ok.1
  have step : produce k policy h' first os' [] l = fs := by
    apply replay
    · intro u mem
      apply skip
      have ne := untouched u.layer (List.mem_append_left _ (List.mem_map_of_mem mem))
      exact fun eq => ne (eq.trans id)
    · exact ok.2
  have choice : choose k policy h' first fs = choose k policy h first fs := by
    rw [choose,choose,Program.value,Program.value,(compile _ fs).replay ok.2]
  have active : oracleAt v.nonce os' = v.table := by
    unfold os'
    rw [Writer.layer,id,BatchSuite.focused _ _ _ _ untouched]
  have layer : layers (l ++ v::rest) = os' := by
    simp only [layers,os',List.map_append,List.map_cons]
  have bytes : (c.start (x,b)).nonce = b := by
    simp [SingleRelease.Source.start,NativeMerkle.pin,safe.1]
  unfold interact
  rw [layer]
  change (pre.run h', (compile (k (pre.run h'))
    (produce k policy h' (pre.run h') os' [] (l ++ v::rest))).value h') = _
  rw [preEq,append]
  dsimp only
  rw [step,List.nil_append,produce,simulated _ _ _ _ _ _ right,choice,active]
  simp only [response,BatchRows.observeAt,BatchRows.observeOn,ProtectedOracle.Instance.install,bytes,same]
  rfl

variable (f : BatchManifest.Profile r pre (post k))

theorem visible (left : ∀ v ∈ l, Real c s x v) (right : ∀ v ∈ rest, Sim v)
    (len : l.length + 1 + rest.length = r) :
    let fs := earlier k policy pre x l rest
    (fs ++ rest.map Writer.simulated).length + 1 = r ∧
      BatchManifest.Short (fs ++ rest.map Writer.simulated) := by
  intro fs
  have size : fs.length = l.length := length ..
  constructor
  · rw [List.length_append,List.length_map,size]
    omega
  · refine List.forall_mem_append.mpr ⟨short _ _ _ _ _ _ left,?_⟩
    intro v hv
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hv
    exact (right u mem).2 _ List.mem_cons_self

theorem counts (x : Tape) (pre : Program B) (k : Strategy B A) (policy : Policy B P)
    (f : BatchManifest.Profile r pre (post k)) (left : ∀ v ∈ l, Real c s x v)
    (right : ∀ v ∈ rest, Sim v) (len : l.length + 1 + rest.length = r) :
    (calls k policy pre x l rest).length ≤ f.Q + f.N := by
  let h := install P (hashes x) (layers l ++ layers rest)
  have law : NativeJoint.Xof h := BatchSuite.xof _ _ _ (NativeWorld.xof _)
  let fs := earlier k policy pre x l rest
  let ys := rest.map Writer.simulated
  obtain ⟨n,small⟩ := visible (pre:=pre) (k:=k) (policy:=policy) left right len
  have size : (fs ++ none::ys).length = r := by
    rw [List.length_append,List.length_cons]
    rw [List.length_append,Nat.add_assoc] at n
    exact n
  have width : BatchManifest.Short (fs ++ none::ys) := by
    obtain ⟨a,b⟩ := List.forall_mem_append.mp small
    exact List.forall_mem_append.mpr ⟨a,List.forall_mem_cons.mpr ⟨by simp,b⟩⟩
  have le := BatchAdaptive.prefix h (k (pre.run h)) (List.prefix_append fs (none::ys))
  rw [calls]
  rw [List.length_append]
  exact Nat.add_le_add (f.before.2 _ law).1
    (Nat.le_trans le.length_le ((f.after h law _ size width).2 _ law).1)

theorem single (ok : Allocated c s a w) (hx : x ∈ s.suites)
    (left : ∀ v ∈ l, Real c s x v) (right : ∀ v ∈ rest, Sim v)
    (len : l.length + 1 + rest.length = r) (hb : b ∈ nonces)
    (safe : Safe b (calls k policy pre x l rest) (names old l rest)) :
    let out := fun v => interact k policy pre x (l ++ v::rest)
    LateMask.Close 1 (cost f.N) ((actual c s x b).map out) ((model c s x b).map out) := by
  intro out
  let os := layers l ++ layers rest
  let h := install P (hashes x) os
  let p := { c.start (x,b) with hash := h }
  let first := pre.run h
  let fs := earlier k policy pre x l rest
  let obs := fun z => post k first (fs ++ z::rest.map Writer.simulated)
  let choice := choose k policy h first fs
  have xof : NativeJoint.Xof h := BatchSuite.xof _ _ _ (NativeWorld.xof _)
  obtain ⟨n,small⟩ := visible (pre:=pre) (k:=k) (policy:=policy) left right len
  have fits := f.bounded xof p P xof (l:=fs) (r':=rest.map Writer.simulated) n small
  have close := ((BatchRows.one (i:=(b,choice)) ok hx hb os obs fits).2.2).map (response first)
  rw [← actual_pick,← model_pick _ _ _ _ choice] at close
  simp only [List.map_map] at close
  rw [List.map_congr_left (l:=actual c s x b) (fun t ht => focus c right safe t (actual_nonce ht)),
      List.map_congr_left (l:=model c s x b) (fun t ht => focus c right safe t (model_nonce ht))]
  exact close

#print axioms focus
#print axioms counts
#print axioms single
end
end No.BatchPolicy
