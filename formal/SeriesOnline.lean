import SeriesPolicy
import SeriesAudit

/- Real views use the original linked byte writer and the public reader.
   Only a release consumes the head of the heterogeneous tape list. -/
namespace No.Series.Adaptive
set_option autoImplicit false
open Encoding (Bytes)
open BatchAdaptive (Event Prelude Observer)
open LinkedBatch (Link View Caller released accepts)
open GoldWriterBatch (play execute byteTapes)
open NativeCalls (Program)
open NativeFri (Suite)
open NativeWorld (pool hashes)
open NativeRaw (Support)
noncomputable section

variable {A B : Type} {cs : List Link} {pre : Program B} {caller : Caller B A}
    {h : Suite} {ts : List Bytes} {support : Support} {horizon : Nat}
    {choose : Choice B} {first : Prelude B} {past es : List Event}

def Needs (choose : Choice B) (first : Prelude B) :
    List Event → List Link → List Event → Prop
  | [],_,_ => True
  | .read e::es,cs,past => Needs choose first es cs (past ++ [.read e])
  | .release _::_,[],_ => False
  | .release f::es,c::cs,past =>
    c.ready (choose (first,past)) ∧ Needs choose first es cs (past ++ [.release f])

-- No readiness condition on hypothetical transcripts, an unused suffix
-- or the request that would exceed the cap.
def Allowed (cs : List Link) (pre : Program B) (caller : Caller B A)
    (support : Support) (horizon : Nat) (choose : Choice B) :=
  ∀ out ∈ publication cs pre caller support horizon choose,
    Needs choose out.1 out.2.1 cs []

theorem publication_positive (cs : List Link) (pre : Program B) (caller : Caller B A)
    (support : Support) (horizon : Nat) (choose : Choice B) :
    0 < (publication cs pre caller support horizon choose).length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [List.length_map]
  apply BatchHybrid.positive
  intro block member
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp member
  exact GoldWriterBatch.byte_pos c.P

theorem tapes_cons {c : Link} (hit : ts ∈ tapes (c::cs)) :
    ∃ t ∈ byteTapes c.P, ∃ tail ∈ tapes cs, ts = t::tail := by
  simpa only [tapes,List.map_cons,BatchHybrid.product,List.mem_flatMap,List.mem_map,eq_comm] using hit

theorem lengths (hit : ts ∈ tapes cs) :
    ts.map List.length = cs.map fun c => GoldPaddedStream.limit c.P := by
  induction cs generalizing ts with
  | nil =>
    have : ts = [] := by simpa [tapes,BatchHybrid.product] using hit
    rw [this]; rfl
  | cons c cs ih =>
    obtain ⟨t,ht,tail,rest,rfl⟩ := tapes_cons hit
    simp only [List.map_cons,LateMask.draw_length ht,ih rest]

theorem tape_bytes (hit : ts ∈ tapes cs) (n : Nat) :
    (ts.take n).flatten.length =
      ((cs.take n).map (fun c => GoldPaddedStream.limit c.P)).sum := by
  rw [List.length_flatten,List.map_take,lengths hit,List.map_take]

private theorem success {c : Link} {v : ByteArray} {t : Bytes}
    (law : NativeJoint.Xof h) (ready : c.ready v) (hit : t ∈ byteTapes c.P) :
    accepts c h (c.issue v h t) = (c.issue v h t).isSome := by
  obtain ⟨xs,_,_,write⟩ := LinkedBatch.written c ready
  rw [write h t (Nat.le_of_eq (LateMask.draw_length hit))]
  cases step : GoldWriterBatch.release c.src.val h xs t with
  | none => rfl
  | some b =>
    have ok := GoldWriterBatch.success law step
    rw [c.src.property.1,c.src.property.2] at ok
    simpa only [accepts,Option.map_some,Option.getD_some,c.reader,Option.isSome_some] using ok

-- The ordinal of a release counts refusals too. Reader queries and
-- answers occur in the history but never advance the tape index.
def Journal (h : Suite) (choose : Choice B) (first : Prelude B)
    (cs : List Link) (ts : List Bytes) (past es : List Event) :=
  ∀ left f right, es = left ++ .release f :: right →
    ∃ c : Link, ∃ t, cs[(released left).length]? = some c ∧ ts[(released left).length]? = some t ∧
      c.ready (choose (first,past ++ left)) ∧ t ∈ byteTapes c.P ∧
      f = c.issue (choose (first,past ++ left)) h t ∧ accepts c h f = f.isSome

private theorem quiet (h : Suite) (cs : List Link) :
    Verified h cs (List.replicate cs.length none) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons rfl ih

-- Complete a stopped prefix with dummy absent frames solely to use
-- the fixed caller replay theorem. These frames never enter the log.
theorem replay_verified (law : NativeJoint.Xof h) (p : Observer A) (hit : ts ∈ tapes cs)
    (ok : Needs choose first (play h first p past (actions cs choose h ts)).1 cs past) :
    Journal h choose first cs ts past (play h first p past (actions cs choose h ts)).1 ∧
    ∃ fs, Verified h cs fs ∧ play h first p past (actions cs choose h ts) =
      play h first p past (fs.map fun f _ => f) := by
  induction p generalizing cs ts past with
  | stop =>
    refine ⟨?_,_,quiet h cs,rfl⟩
    intro l f r eq
    cases l <;> contradiction
  | ask q next ih =>
    let e := Event.read ⟨q,q.answer h⟩
    obtain ⟨seen,fs,valid,eq⟩ := ih (q.answer h) (past:=past ++ [e]) hit ok
    refine ⟨?_,fs,valid,?_⟩
    · rintro (_|⟨x,l⟩) f r hs
      · cases hs
      obtain ⟨rfl,same⟩ := List.cons.inj hs
      simpa only [released,List.filterMap_cons,List.append_assoc,List.singleton_append,e] using
        seen l f r same
    · exact congrArg (GoldWriterBatch.prepend e) eq
  | attempt next ih =>
    cases cs with
    | nil =>
      refine ⟨?_,[],.nil,rfl⟩
      intro l f r eq
      cases l <;> contradiction
    | cons c cs =>
      obtain ⟨t,ht,tail,rest,rfl⟩ := tapes_cons hit
      let y := c.issue (choose (first,past)) h t
      have ready : c.ready (choose (first,past)) := ok.1
      have yes := success law ready ht
      obtain ⟨seen,fs,valid,eq⟩ := ih y (past:=past ++ [Event.release y]) rest ok.2
      refine ⟨?_,y::fs,.cons yes valid,congrArg (GoldWriterBatch.prepend (.release y)) eq⟩
      rintro (_|⟨x,l⟩) f r hs
      · have key := Event.release.inj (List.cons.inj hs).1
        subst f
        rw [List.append_nil]
        exact ⟨c,t,rfl,rfl,ready,ht,rfl,yes⟩
      obtain ⟨rfl,same⟩ := List.cons.inj hs
      simpa only [released,List.filterMap_cons,List.append_assoc,List.singleton_append,
        List.length_cons,List.getElem?_cons_succ] using seen l f r same

def Honest (cs : List Link) (pre : Program B) (caller : Caller B A)
    (support : Support) (horizon : Nat) (choose : Choice B) (out : View B A) :=
  ∃ x ∈ pool support horizon, ∃ ts ∈ tapes cs,
    let h := hashes x
    let seen := released out.2.1
    out = execute pre (strategy cs caller) h (actions cs choose h ts) ∧
    Journal h choose out.1 cs ts [] out.2.1 ∧
    seen.length ≤ cs.length ∧
    (ts.take seen.length).flatten.length =
      ((cs.take seen.length).map (fun c => GoldPaddedStream.limit c.P)).sum ∧
    ∃ result rest, out = present cs pre caller h (seen ++ rest) ∧
      out.2.2 = some (seen.map Option.isSome,result) ∧
      (result = none → seen.length = cs.length)

theorem physical {cs : List Link} {fs : List (Option Bytes)}
    (law : NativeJoint.Xof h) (pre : Program B) (caller : Caller B A) :
    execute pre (strategy cs caller) h (fs.map fun f _ => f) =
      present cs pre caller h fs := by
  have ok := Series.audit_eq law (caller (pre.run h)) cs fs []
  rw [GoldWriterBatch.replay h (pre.run h) _ []] at ok
  exact congrArg (pre.run h,·) ok

private theorem verified_length {fs : List (Option Bytes)} (ok : Verified h cs fs) :
    fs.length = cs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem recorded (ready : Allowed cs pre caller support horizon choose) {out : View B A}
    (hit : out ∈ publication cs pre caller support horizon choose) :
    Honest cs pre caller support horizon choose out := by
  have valid := ready out hit
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp hit
  obtain ⟨ts,tape,rfl⟩ := List.mem_map.mp inside
  let h := hashes x
  let first := pre.run h
  let act := actions cs choose h ts
  let out := execute pre (strategy cs caller) h act
  let seen := released out.2.1
  let client := caller first
  obtain ⟨journal,fs,verified,eq⟩ :=
    replay_verified (first:=first) (past:=[]) (choose:=choose)
      (NativeWorld.xof x) (strategy cs caller first) tape valid
  have same : out = present cs pre caller h fs :=
    (congrArg (first,·) eq).trans (physical (NativeWorld.xof x) pre caller)
  obtain ⟨result,rest,parts,decided,all⟩ := summary verified client []
  have trace : out.2 = online h client cs fs [] := congrArg Prod.snd same
  change fs = _ ++ rest at parts
  rw [← trace] at parts decided
  have len := verified_length verified
  have n : seen.length + rest.length = cs.length := by
    rw [parts,List.length_append] at len; exact len
  refine ⟨x,hx,ts,tape,rfl,journal,show seen.length ≤ cs.length by omega,
    tape_bytes tape seen.length,result,rest,?_,decided,?_⟩
  · exact same.trans (congrArg (present cs pre caller h) parts)
  · intro stop
    rw [all stop,List.length_nil,Nat.add_zero] at n
    exact n

#print axioms publication_positive
#print axioms lengths
#print axioms tape_bytes
#print axioms replay_verified
#print axioms recorded
end
end No.Series.Adaptive
