import SeriesOnline

/- Represent the physical writer at each position by a total checked
   assignment function. Agreement is needed only when a writer is called.
   The input on other histories never reaches a writer in the experiment. -/
namespace No.Series.Adaptive
set_option autoImplicit false
open Encoding (Bytes)
open BatchAdaptive (Event Prelude Observer)
open NativeCalls (Program)
open NativeWorld (hashes)
open NativeFri (Suite)
open NativeRaw (Support)
open LinkedBatch (Link Caller released)
open GoldWriterBatch (play raw release byteTapes execute)
noncomputable section

variable {A B : Type} {cs : List Link} {pre : Program B} {caller : Caller B A}
    {choose : Choice B} {support : Support} {horizon : Nat}
    {rs : List (Writer B)} {vs : List ByteArray} {ts : List Bytes}

private inductive Matches (choose : Choice B) : List Link → List (Writer B) → Prop where
  | nil : Matches choose [] []
  | cons {c : Link} {r : Writer B} {cs rs}
    (plan : c.P = r.P)
    (agrees : ∀ past, c.ready (choose past) → ∀ h t, t ∈ byteTapes c.P →
      c.issue (choose past) h t = release r.src h (r.inputs past) t)
    (tail : Matches choose cs rs) : Matches choose (c::cs) (r::rs)

private theorem tapes_eq (ok : Matches choose cs rs) :
    tapes cs = BatchHybrid.product (rs.map fun r => byteTapes r.P) := by
  unfold tapes
  apply congrArg BatchHybrid.product
  induction ok with
  | nil => rfl
  | cons plan _ _ ih => simp [plan,ih]

private theorem agree (h : Suite) (first : Prelude B) (p : Observer A)
    {past : List Event} (ok : Matches choose cs rs) (room : ts ∈ tapes cs)
    (valid : Needs choose first (play h first p past (actions cs choose h ts)).1 cs past) :
    play h first p past (actions cs choose h ts) =
      play h first p past ((rs.zip ts).map fun x => GoldWriterBatch.raw x.1.src x.1.inputs h x.2) := by
  induction p generalizing cs rs ts past with
  | stop => rfl
  | ask q next ih =>
    exact congrArg (GoldWriterBatch.prepend (.read ⟨q,q.answer h⟩))
      (ih _ (past:=past ++ [Event.read ⟨q,q.answer h⟩]) ok room valid)
  | attempt next ih =>
    cases ok with
    | nil => rfl
    | @cons c r cs rs _ step tail =>
      obtain ⟨t,ht,us,rest,rfl⟩ := tapes_cons room
      have eq := step (first,past) valid.1 h t ht
      have after := ih (c.issue (choose (first,past)) h t)
        (past:=past ++ [Event.release (c.issue (choose (first,past)) h t)]) tail rest valid.2
      simp only [actions,List.zip_cons_cons,List.map_cons,play,LinkedBatch.attempt,GoldWriterBatch.raw] at after ⊢
      rw [after,eq]

private theorem complete {ss : List Station} {n : Nat} {C : Type} {post : BatchRows.After B C}
    {f : BatchManifest.Profile n pre post} (chosen : Fitted f support horizon cs ss)
    (issued : Issued cs vs) (choose : Choice B) :
    ∃ rs, Matches choose cs rs ∧ rs.map Writer.toStation = ss ∧
      rs.length = cs.length ∧ ∀ r ∈ rs, Writer.Ready support horizon r := by
  induction chosen generalizing vs with
  | nil => exact ⟨[],.nil,rfl,rfl,by simp⟩
  | @cons c cs ss s supply names size ok _ _ tapes tail ih =>
    cases issued with
    | @cons _ _ v vs valid later =>
      obtain ⟨rs,aligned,stations,len,ready⟩ := ih later
      have extend (past : BatchPolicy.History B) :
          ∃ xs, Record.check c.P xs = true ∧
            (c.ready (choose past) → ∀ h t, t ∈ byteTapes c.P →
              c.issue (choose past) h t = release c.src.val h xs t) := by
        by_cases active : c.ready (choose past)
        · obtain ⟨xs,_,checked,write⟩ := LinkedBatch.written c active
          exact ⟨xs,checked,fun _ h t ht => write h t (Nat.le_of_eq (LateMask.draw_length ht))⟩
        · obtain ⟨xs,_,checked,_⟩ := c.writer valid
          exact ⟨xs,checked,fun impossible => False.elim (active impossible)⟩
      obtain ⟨inputs,link⟩ := Classical.axiomOfChoice extend
      obtain ⟨policy,orig⟩ := BatchPolicy.checked c.src.val inputs (fun p => (link p).1)
      let r : Writer B := ⟨⟨c.P,c.src.val,s,supply⟩,inputs,policy,fun p => (link p).1,orig⟩
      have simple : SingleRelease.Allocated c.src.val s [] 0 :=
        ⟨by simp,Nat.zero_le _,ok.table,ok.balance,ok.included⟩
      exact ⟨r::rs,.cons rfl (fun p => (link p).2) aligned,by rw [List.map_cons,stations],
        congrArg Nat.succ len,List.forall_mem_cons.mpr ⟨⟨names,size,simple,tapes⟩,ready⟩⟩

theorem adapt {ss : List Station} {n : Nat} {C : Type} {post : BatchRows.After B C}
    {f : BatchManifest.Profile n pre post} (chosen : Fitted f support horizon cs ss)
    (issued : Issued cs vs) (valid : Allowed cs pre caller support horizon choose) :
    ∃ rs, rs.map Writer.toStation = ss ∧ rs.length = cs.length ∧
      (∀ r ∈ rs, Writer.Ready support horizon r) ∧
      publication cs pre caller support horizon choose =
        runs support horizon pre (strategy cs caller) rs := by
  obtain ⟨rs,aligned,stations,len,ready⟩ := complete chosen issued choose
  refine ⟨rs,stations,len,ready,?_⟩
  rw [publication,runs,← tapes_eq aligned]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  apply List.map_congr_left
  intro ts ht
  have mem := valid _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨ts,ht,rfl⟩⟩)
  exact congrArg (pre.run (hashes x),·)
    (agree (hashes x) (pre.run (hashes x)) _ (past:=[]) aligned ht mem)

-- A preselected vector is a policy, indexed by earlier releases.
-- No default value can be used by a scheduled attempt.
def fixed (vs : List ByteArray) : Choice B :=
  fun event => vs[(released event.2).length]?.getD ByteArray.empty

private def files (h : Suite) (cs : List Link) (vs : List ByteArray) (ts : List Bytes) :=
  (cs.zip (vs.zip ts)).map fun p => p.1.issue p.2.1 h p.2.2

private theorem fixed_play (h : Suite) (first : Prelude B) (p : Observer A)
    {past : List Event} {tail : List ByteArray}
    (issued : Issued cs tail) (room : ts ∈ tapes cs)
    (offset : vs.drop (released past).length = tail) :
    Needs (fixed vs) first (play h first p past (actions cs (fixed vs) h ts)).1 cs past ∧
      play h first p past (actions cs (fixed vs) h ts) =
        play h first p past ((files h cs tail ts).map fun f _ => f) := by
  induction p generalizing past tail cs ts with
  | stop => exact ⟨trivial,rfl⟩
  | ask q next ih =>
    let e := Event.read ⟨q,q.answer h⟩
    have skip : vs.drop (released (past ++ [e])).length = tail := by
      simpa [released,e] using offset
    have more := ih (q.answer h) issued room skip
    exact ⟨more.1,congrArg (GoldWriterBatch.prepend e) more.2⟩
  | attempt next ih =>
    cases issued with
    | nil => exact ⟨trivial,rfl⟩
    | @cons c cs v tail ready rest =>
      obtain ⟨t,_,us,suffix,rfl⟩ := tapes_cons room
      have choose : fixed vs (first,past) = v := by
        have hit := congrArg (fun xs : List ByteArray => xs[0]?) offset
        simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at hit
        simp [fixed,hit]
      let f := c.issue v h t
      have take : vs.drop (released (past ++ [.release f])).length = tail := by
        have n : (released (past ++ [.release f])).length = (released past).length + 1 := by
          simp [released]
        rw [n,← List.drop_drop,offset]
        rfl
      have more := ih f (past:=past ++ [Event.release f]) rest suffix take
      simp only [actions,files,List.zip_cons_cons,List.map_cons,play,LinkedBatch.attempt,choose,
        GoldWriterBatch.prepend,Needs] at more ⊢
      exact ⟨⟨ready,more.1⟩,congrArg (GoldWriterBatch.prepend (.release f)) more.2⟩

private theorem fixed_frames (h : Suite) (issued : Issued cs vs) :
    (tapes cs).map (files h cs vs) = emitted cs vs h := by
  induction issued with
  | nil => rfl
  | @cons c cs v vs _ _ ih =>
    rw [emitted,← ih]
    simp only [tapes,List.map_cons,BatchHybrid.product,List.map_flatMap,List.map_map]
    rfl

theorem fixed_allowed (pre : Program B) (caller : Caller B A)
    (support : Support) (horizon : Nat) (issued : Issued cs vs) :
    Allowed cs pre caller support horizon (fixed vs) := by
  intro out member
  obtain ⟨x,_,inside⟩ := List.mem_flatMap.mp member
  obtain ⟨ts,tape,rfl⟩ := List.mem_map.mp inside
  let first := pre.run (hashes x)
  exact (fixed_play (vs:=vs) (hashes x) first (strategy cs caller first)
    (past:=[]) issued tape rfl).1

-- Exact equality of the two populations keeps every refusing tape
-- and every multiplicity. No additional error is incurred here.
theorem fixed_eq (pre : Program B) (caller : Caller B A)
    (support : Support) (horizon : Nat) (issued : Issued cs vs) :
    publication cs pre caller support horizon (fixed vs) =
      Series.publication cs pre caller support horizon vs := by
  rw [publication,Series.publication]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x _
  rw [← fixed_frames _ issued,List.map_map]
  apply List.map_congr_left
  intro ts tape
  let first := pre.run (hashes x)
  have trace := (fixed_play (vs:=vs) (hashes x) first (strategy cs caller first)
    (past:=[]) issued tape rfl).2
  exact (congrArg (first,·) trace).trans (physical (NativeWorld.xof x) pre caller)


-- One way to supply a policy for two different links. The second
-- input can depend on every byte of the first file, or its refusal.
def following (initial : ByteArray) (later : Option Bytes → ByteArray) : Choice B :=
  fun past =>
    match released past.2 with
    | [] => initial
    | f::_ => later f

#guard
  let first := ([],())
  let pick : Choice Unit := following ⟨#[7]⟩ fun
    | none => ⟨#[9]⟩
    | some bs => ⟨bs.toArray⟩
  pick (first,[]) == ⟨#[7]⟩ &&
    pick (first,[.release none]) == ⟨#[9]⟩ &&
    pick (first,[.release (some [3])]) == ⟨#[3]⟩

private theorem follows (h : Suite) (first : Prelude B) (p : Observer A) {past : List Event}
    (safe : ∀ es c, cs[(released es).length]? = some c → c.ready (choose (first,past ++ es))) :
    Needs choose first (play h first p past (actions cs choose h ts)).1 cs past := by
  induction p generalizing cs ts past with
  | stop => trivial
  | ask q next ih =>
    let e := Event.read ⟨q,q.answer h⟩
    apply ih (q.answer h) (past:=past ++ [e])
    intro es c atSlot
    simpa only [List.append_assoc,List.singleton_append] using safe (e::es) c atSlot
  | attempt next ih =>
    cases cs with
    | nil => trivial
    | cons c cs =>
      cases ts with
      | nil => trivial
      | cons t ts =>
        let f := c.issue (choose (first,past)) h t
        have yes : c.ready (choose (first,past)) := by simpa using safe [] c rfl
        refine ⟨yes,ih f (cs:=cs) (ts:=ts) (past:=past ++ [Event.release f]) ?_⟩
        intro es d atSlot
        simpa only [List.append_assoc,List.singleton_append] using safe (.release f::es) d atSlot

theorem following_allowed {c d : Link} {initial : ByteArray} {later : Option Bytes → ByteArray}
    (ready : c.ready initial) (all : ∀ f, d.ready (later f)) :
    Allowed [c,d] pre caller support horizon (following initial later) := by
  intro out member
  obtain ⟨x,_,inside⟩ := List.mem_flatMap.mp member
  obtain ⟨ts,_,rfl⟩ := List.mem_map.mp inside
  let first := pre.run (hashes x)
  apply follows (ts:=ts) (past:=[]) (hashes x) first (strategy [c,d] caller first)
  intro es link atSlot
  simp only [following,List.nil_append]
  cases hs : released es with
  | nil =>
    rw [hs] at atSlot
    cases atSlot
    exact ready
  | cons f fs =>
    rw [hs,List.length_cons,List.getElem?_cons_succ] at atSlot
    cases fs with
    | nil => cases atSlot; exact all f
    | cons => simp at atSlot


-- A client that always stops on refusal needs a second choice only
-- for actual files. No condition is imposed on later none.
theorem on_issue {c d : Link} {initial : ByteArray} {later : Option Bytes → ByteArray}
    (request : ∀ first, ∃ next result, caller first = .attempt next ∧ next none false = .stop result)
    (ready : c.ready initial)
    (valid : ∀ h, NativeJoint.Xof h → ∀ t ∈ byteTapes c.P, ∀ b, c.issue initial h t = some b →
      d.ready (later (some b))) :
    Allowed [c,d] pre caller support horizon (following initial later) := by
  intro out member
  obtain ⟨x,_,inside⟩ := List.mem_flatMap.mp member
  obtain ⟨ts,tape,rfl⟩ := List.mem_map.mp inside
  obtain ⟨t,ht,us,_,rfl⟩ := tapes_cons tape
  let h := hashes x
  let first := pre.run h
  let policy : Choice B := following initial later
  obtain ⟨next,result,start,stop⟩ := request first
  change Needs policy first (play h first (audit (caller first) [c,d] []) []
    (actions [c,d] policy h (t::us))).1 [c,d] []
  rw [start]
  let f := c.issue initial h t
  change c.ready initial ∧ Needs policy first
    (play h first (LinkedBatch.inspect (fun ok => audit (next f ok) [d] [ok])
      (SimulationVerify.check c.src.val f)) [.release f] (actions [d] policy h us)).1 [d] [.release f]
  refine ⟨ready,?_⟩
  cases file : f with
  | none =>
    simp [SimulationVerify.check,LinkedBatch.inspect,stop,audit,play,Needs]
  | some b =>
    apply follows
    intro es link pos
    have eq : link = d := List.mem_singleton.mp (List.mem_of_getElem? pos)
    subst link
    exact valid h (NativeWorld.xof x) t ht b file

#print axioms on_issue
#print axioms following_allowed
#print axioms adapt
#print axioms fixed_allowed
#print axioms fixed_eq
end
end No.Series.Adaptive
