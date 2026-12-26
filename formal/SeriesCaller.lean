import SeriesBytes
import LinkedBatch

/- Each attempt takes the next public statement, including when its
   writer refused. The observer sees the reader log and may stop or
   change its continuation after any verdict or oracle response. -/
namespace No.Series
open Encoding (Bytes)
open NativeCalls (Program Entry)
open NativeFri (Suite)
open BatchAdaptive (Observer Prelude Transcript Event Strategy)
open LinkedBatch (Link Caller Client Result View Calls inspect accepts released)
set_option autoImplicit false

inductive Issued : List Link → List ByteArray → Prop where
  | nil : Issued [] []
  | cons {c : Link} {cs v vs} (ready : c.ready v) (tail : Issued cs vs) :
      Issued (c::cs) (v::vs)

variable {A B : Type}

def audit : Client A → List Link → List Bool → Observer (Result A)
  | .stop a, _, rev => .stop (rev.reverse,some a)
  | .ask q next, cs, rev => .ask q fun b => audit (next b) cs rev
  | .attempt _, [], rev => .stop (rev.reverse,none)
  | .attempt next, c::cs, rev => .attempt fun f =>
    inspect (fun ok => audit (next f ok) cs (ok::rev)) (SimulationVerify.check c.src.val f)

def strategy (cs : List Link) (caller : Caller B A) : Strategy B (Result A) :=
  fun first => audit (caller first) cs []

def online (h : Suite) : Client A → List Link → List (Option Bytes) → List Bool → Transcript (Result A)
  | .stop a, _, _, rev => ([],some (rev.reverse,some a))
  | .ask q next, cs, fs, rev =>
    let b := q.answer h
    GoldWriterBatch.prepend (.read ⟨q,b⟩) (online h (next b) cs fs rev)
  | .attempt _, [], _, rev => ([],some (rev.reverse,none))
  | .attempt _, _::_, [], _ => ([],none)
  | .attempt next, c::cs, f::fs, rev =>
    let ok := accepts c h f
    let reads := ((SimulationVerify.check c.src.val f).run h).1.map Event.read
    let out := online h (next f ok) cs fs (ok::rev)
    (.release f :: reads ++ out.1,out.2)

private theorem play {h : Suite} (law : NativeJoint.Xof h) (first : Prelude B)
    (client : Client A) (cs : List Link) (fs : List (Option Bytes)) (rev : List Bool)
    (past : List Event) :
    GoldWriterBatch.play h first (audit client cs rev) past (fs.map fun f _ => f) =
      online h client cs fs rev := by
  induction client generalizing cs fs rev past with
  | stop => rfl
  | ask q next ih => rw [audit,GoldWriterBatch.play,online,ih]
  | attempt next ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      cases fs with
      | nil => rfl
      | cons f fs =>
        simp only [List.map_cons,audit,GoldWriterBatch.play,LinkedBatch.inspect_eq,
          LinkedBatch.verdict c law,ih,online,List.cons_append,GoldWriterBatch.prepend]

theorem audit_eq {h : Suite} (law : NativeJoint.Xof h) (client : Client A)
    (cs : List Link) (fs : List (Option Bytes)) (rev : List Bool) :
    (BatchAdaptive.compile (audit client cs rev) fs).value h = online h client cs fs rev := by
  rw [GoldWriterBatch.replay h ([],()) _ [],play law]

inductive Verified (h : Suite) : List Link → List (Option Bytes) → Prop where
  | nil : Verified h [] []
  | cons {c cs f fs} (yes : accepts c h f = f.isSome) (tail : Verified h cs fs) :
      Verified h (c::cs) (f::fs)

def verdicts (h : Suite) (cs : List Link) (fs : List (Option Bytes)) :=
  List.zipWith (fun c f => accepts c h f) cs fs

-- No caller gets an unrequested file. A requested refusal contributes a
-- negative verdict. Asking beyond the schedule keeps the preceding audit.
theorem tally (h : Suite) {cs : List Link} {fs : List (Option Bytes)}
    (same : fs.length = cs.length) (client : Client A) (rev : List Bool) :
    let out := online h client cs fs rev
    let files := released out.1
    ∃ result rest, fs = files ++ rest ∧
      out.2 = some (rev.reverse ++ verdicts h cs files,result) ∧
      (result = none → rest = []) := by
  induction client generalizing cs fs rev with
  | stop a => exact ⟨some a,fs,rfl,by simp [online,released,verdicts],by simp⟩
  | ask q next ih =>
    rw [online]
    exact ih _ same rev
  | attempt next ih =>
    cases cs with
    | nil =>
      have eq : fs = [] := List.eq_nil_of_length_eq_zero same
      subst fs
      exact ⟨none,[],rfl,by simp [online,released,verdicts],fun _ => rfl⟩
    | cons c cs =>
      cases fs with
      | nil => simp at same
      | cons f fs =>
        let ok := accepts c h f
        let reads := ((SimulationVerify.check c.src.val f).run h).1.map Event.read
        let later := online h (next f ok) cs fs (ok::rev)
        obtain ⟨a,rest,eq,done,all⟩ := ih f ok (Nat.succ.inj same) (ok::rev)
        have only : released (.release f :: reads ++ later.1) = f :: released later.1 := by
          change f :: released (reads ++ later.1) = _
          have app (l r : List Event) : released (l ++ r) = released l ++ released r :=
            List.filterMap_append
          rw [app,show released reads = [] from LinkedBatch.read_only _]
          rfl
        rw [online]
        refine ⟨a,rest,?_,?_,all⟩
        · rw [only]
          exact congrArg (f :: ·) eq
        · rw [only,verdicts,List.zipWith_cons_cons]
          simpa only [verdicts,List.reverse_cons,List.append_assoc,List.singleton_append] using done

private theorem correct_prefix {h : Suite} {cs : List Link} {fs : List (Option Bytes)}
    (verified : Verified h cs fs) (seen rest : List (Option Bytes)) (eq : fs = seen ++ rest) :
    verdicts h cs seen = seen.map Option.isSome := by
  induction seen generalizing cs fs with
  | nil => simp [verdicts]
  | cons f seen ih =>
    subst fs
    cases verified with
    | cons head tail =>
      rw [verdicts,List.zipWith_cons_cons,List.map_cons,head]
      exact congrArg _ (ih tail rfl)

theorem summary {h : Suite} {cs : List Link} {fs : List (Option Bytes)}
    (verified : Verified h cs fs) (client : Client A) (rev : List Bool) :
    let out := online h client cs fs rev
    let files := released out.1
    ∃ result rest, fs = files ++ rest ∧
      out.2 = some (rev.reverse ++ files.map Option.isSome,result) ∧
      (result = none → rest = []) := by
  have len : fs.length = cs.length := by
    induction verified with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  obtain ⟨a,rest,eq,done,all⟩ := tally h len client rev
  rw [correct_prefix verified _ rest eq] at done
  exact ⟨a,rest,eq,done,all⟩

theorem counted {n : Nat} (client : Client A) (cs : List Link)
    (fs : List (Option Bytes)) (rev : List Bool) (size : fs.length = cs.length)
    (limit : Calls client cs.length n) :
    NativeIdeal.Budget (BatchAdaptive.compile (audit client cs rev) fs)
      (n + cs.length * GoldFinish.perFile 256) := by
  intro h xof
  induction client generalizing cs fs rev n with
  | stop => exact Nat.zero_le _
  | ask q k ih =>
    rw [audit,BatchAdaptive.compile,Program.run,Program.run_bind]
    simp only [List.length_cons,List.length_append,Program.run,List.length_nil,Nat.add_zero]
    obtain ⟨pos,more⟩ := limit
    have tail := ih (q.answer h) cs fs rev size (more _)
    omega
  | attempt next ih =>
    cases cs with
    | nil => exact Nat.zero_le _
    | cons c cs =>
      cases fs with
      | nil => simp at size
      | cons f fs =>
        rw [List.length_cons,Calls] at limit
        rw [List.length_cons,audit,BatchAdaptive.compile,Program.run_bind]
        simp only [List.length_append,Program.run,List.length_nil,Nat.add_zero]
        rw [LinkedBatch.inspect_count]
        let ok := (SimulationVerify.check c.src.val f).value h
        have tail := ih f ok cs fs (ok::rev) (Nat.succ.inj size) (limit _ _)
        have cost : ((SimulationVerify.check c.src.val f).run h).1.length ≤ GoldFinish.perFile 256 := by
          cases f with
          | none => exact Nat.zero_le _
          | some b =>
            have pay := GoldFinish.verify_budget c.src.val.parsed c.src.val.fuel .padded b h xof
            exact Nat.le_trans pay (Nat.le_of_eq (congrArg GoldFinish.perFile c.src.property.2))
        dsimp only [ok] at tail
        rw [Nat.succ_mul]
        omega

noncomputable def priced (cs : List Link) {pre : Program B} {caller : Caller B A}
    {Q N : Nat} (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) cs.length N) :
    BatchManifest.Profile cs.length pre (BatchAdaptive.post (strategy cs caller)) :=
  let f := BatchManifest.plan cs.length pre (BatchAdaptive.post (strategy cs caller))
  ⟨f.support,Q,f.W,N+cs.length*GoldFinish.perFile 256,
    ⟨f.before.1,fun h xof => ⟨early h xof,(f.before.2 h xof).2⟩⟩,by
      intro h xof fs len short
      have seen := f.after h xof fs len short
      exact ⟨seen.1,fun g law => ⟨counted _ cs fs [] len (later h xof) g law,(seen.2 g law).2⟩⟩⟩

open SingleRelease (Space Allocated)
open GoldWriterSpace (Supply)
open GoldWriterBatch (byteTapes)
open NativeRaw (Support)
noncomputable section

-- Each writer receives exactly its own tape length. Frames are
-- ordered, and equality of these populations retains multiplicity.
def emitted : List Link → List ByteArray → Suite → List (List (Option Bytes))
  | [], [], _ => [[]]
  | c::cs, v::vs, h =>
    (byteTapes c.P).flatMap fun t => (emitted cs vs h).map (c.issue v h t :: ·)
  | _, _, _ => []

variable {cs : List Link} {vs : List ByteArray} {fs : List (Option Bytes)}

theorem verified {h : Suite} (law : NativeJoint.Xof h) (ready : Issued cs vs)
    (hit : fs ∈ emitted cs vs h) : Verified h cs fs := by
  induction ready generalizing fs with
  | nil =>
    rw [emitted,List.mem_singleton] at hit
    exact hit.symm ▸ Verified.nil
  | @cons c cs v vs head _ ih =>
    rw [emitted] at hit
    obtain ⟨t,ht,inside⟩ := List.mem_flatMap.mp hit
    obtain ⟨tail,member,rfl⟩ := List.mem_map.mp inside
    refine .cons ?_ (ih member)
    obtain ⟨xs,_,_,write⟩ := LinkedBatch.written c head
    rw [write h t (Nat.le_of_eq (LateMask.draw_length ht))]
    cases step : GoldWriterBatch.release c.src.val h xs t with
    | none => rfl
    | some b =>
      have ok := GoldWriterBatch.success law step
      rw [c.src.property.1,c.src.property.2] at ok
      simpa only [accepts,Option.map_some,Option.getD_some,c.reader,Option.isSome_some] using ok

variable {pre : Program B} {post : BatchRows.After B A} {n : Nat}
    {support : Support} {horizon : Nat} {ss : List Station}

inductive Fitted (f : BatchManifest.Profile n pre post) (support : Support)
    (horizon : Nat) : List Link → List Station → Prop where
  | nil : Fitted f support horizon [] []
  | cons {c : Link} {cs ss} {s : Space c.P} {supply : Supply c.P}
    (names : s.support = support) (width : s.blocks = horizon)
    (alloc : Allocated c.src.val s f.support f.W)
    (logs : BatchRelease.Logs f s) (stable : BatchRelease.Stable c.src.val s)
    (fixed : s.tapes = GoldWriterSpace.population c.src.val.limits supply)
    (tail : Fitted f support horizon cs ss) :
    Fitted f support horizon (c::cs) (⟨c.P,c.src.val,s,supply⟩::ss)

theorem allocate (f : BatchManifest.Profile n pre post) (cs : List Link) :
    GoldShared.Eventually (fun support horizon =>
      f.support ⊆ support ∧ f.W ≤ horizon ∧ ∃ ss, Fitted f support horizon cs ss) := by
  induction cs with
  | nil => exact ⟨f.support,f.W,fun sub room => ⟨sub,room,[],.nil⟩⟩
  | cons c cs ih =>
    obtain ⟨names,width,all⟩ := (LinkedBatch.workspace c f).both ih
    refine ⟨names,width,?_⟩
    intro support horizon sub room
    obtain ⟨⟨s,supply,same,len,ok,logs,stable,fixed⟩,base,count,ss,rest⟩ := all sub room
    exact ⟨base,count,_,.cons same len ok logs stable fixed rest⟩

-- Only the checked assignments and their ordinary record expansions
-- change with the private list. This includes repeated public stations.
theorem rows {f : BatchManifest.Profile n pre post} (fixed : Fitted f support horizon cs ss)
    (ready : Issued cs vs) :
    ∃ rs : List Row, rs.map Row.toStation = ss ∧ rs.length = cs.length ∧
      (∀ r ∈ rs, Row.Ready support horizon r) ∧ ∀ h, emitted cs vs h = streams rs h := by
  induction fixed generalizing vs with
  | nil =>
    cases ready
    exact ⟨[],rfl,rfl,by simp,fun h => (streams_nil h).symm⟩
  | @cons c cs ss s supply same len ok _ _ tapes _ ih =>
    cases ready with
    | @cons _ _ v vs head tail =>
      obtain ⟨rs,stations,size,good,other⟩ := ih tail
      obtain ⟨xs,_,valid,write⟩ := LinkedBatch.written c head
      obtain ⟨w,orig⟩ := SingleRelease.checked c.src.val xs valid
      let r : Row := ⟨⟨c.P,c.src.val,s,supply⟩,w,xs,valid,orig⟩
      have simple : Allocated c.src.val s [] 0 :=
        ⟨by simp,Nat.zero_le _,ok.table,ok.balance,ok.included⟩
      refine ⟨r::rs,?_,congrArg Nat.succ size,List.forall_mem_cons.mpr
        ⟨⟨same,len,simple,tapes⟩,good⟩,?_⟩
      · rw [List.map_cons,stations]
      intro h
      rw [emitted,streams_cons,other]
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro t hit
      rw [write h t (Nat.le_of_eq (LateMask.draw_length hit))]

#print axioms audit_eq
#print axioms tally
#print axioms summary
#print axioms counted
#print axioms priced
#print axioms verified
#print axioms allocate
#print axioms rows
end
end No.Series
