import SpineAcquire
import SeriesDispatch

/- Conditional on the finite input cursors. File opening, sibling
   discovery and output publication are outside these equations. -/
namespace No.SpineAcquire
set_option autoImplicit false
open Encoding (Bytes)
open NativeFri (Suite)
open BoundedRead (Pull Reliable)
open EventText
open GoldSpineDispatch (Route Claim choose)
open GoldLFAdmission (Source)
open GoldLFSearchPrivacy (Request)
open GoldWriterInput (Job planLimit)
open Series.Adaptive.Stream.Dispatch (Case)

variable {ε σ α β : Type} {i j : σ}

private theorem next {x : EStateM ε σ α} {a : α} (hit : x i = .ok a j) (f : α → EStateM ε σ β) :
    (x >>= f) i = f a j := by
  change EStateM.bind x f i = _
  simp only [EStateM.bind,hit]

private theorem fail {x : EStateM ε σ α} {err : ε} (hit : x i = .error err j) (f : α → EStateM ε σ β) :
    (x >>= f) i = .error err j := by
  change EStateM.bind x f i = _
  simp only [EStateM.bind,hit]

-- The spare byte is never treated as part of a shorter accepted file.
theorem limited_total {pull : Pull ε σ} {cursor : σ → Bytes → Prop} {bs : ByteArray}
    (ok : Reliable pull cursor) (start : cursor i bs.data.toList) (cap : Nat) (large : Unit → ε) :
    ∃ t, BoundedRead.limited pull cap large i =
      (if bs.size ≤ cap then .ok bs t else .error (large ()) t) ∧
      cursor t (bs.data.toList.drop (cap+1)) := by
  obtain ⟨t,hit,rest⟩ := BoundedRead.readUpTo_total ok start (cap+1)
  refine ⟨t,?_,rest⟩
  rw [BoundedRead.limited,next hit]
  have len : bs.data.toList.length = bs.size := by simp [ByteArray.size]
  by_cases fit : bs.size ≤ cap
  · rw [if_pos fit,List.take_of_length_le (by omega),Array.toArray_toList]
    simp only [if_neg (Nat.not_lt.mpr fit)]
    rfl
  · rw [if_neg fit]
    have more : cap < (ByteArray.mk (bs.data.toList.take (cap+1)).toArray).size := by
      simp [ByteArray.size,List.length_take] at *
      omega
    rw [if_pos more]
    rfl

theorem decode_iff {bs : ByteArray} {raw : String} :
    ModuleFiles.decode bs = some raw ↔ String.fromUTF8? bs = some raw ∧ raw.toUTF8 = bs := by
  rw [ModuleFiles.decode,Option.filter_eq_some_iff]
  change _ ∧ (raw.toUTF8.data == bs.data) = true ↔ _
  rw [beq_iff_eq,←ByteArray.ext_iff]

#print axioms limited_total

variable {pull : Pull IO.Error σ} {cursor : σ → Bytes → Prop} {bs : ByteArray}
  {path : String} {load : ModuleFiles.Loader σ}

theorem entry_total (ok : Reliable pull cursor) (start : cursor i bs.data.toList)
    (path : String) :
    ∃ t, cursor t (bs.data.toList.drop (ModuleSource.maxBytes+1)) ∧
      ∀ raw u, ModuleFiles.readText path ModuleSource.maxBytes pull i = .ok raw u ↔
        GoldSpine.Original bs raw ∧ t = u := by
  let large := fun (_ : Unit) => IO.userError s!"{System.FilePath.mk path} exceeds the remaining {ModuleSource.maxBytes} bytes"
  obtain ⟨t,read,rest⟩ := limited_total ok start ModuleSource.maxBytes large
  refine ⟨t,rest,?_⟩
  intro raw u
  rw [GoldSpine.Original,GoldVerifierInput.Bounded,ModuleFiles.readText]
  change _ ↔ ((bs.size ≤ ModuleSource.maxBytes ∧ _) ∧ _) ∧ _
  split at read
  · rename_i fit
    rw [next read]
    cases d : ModuleFiles.decode bs with
    | none =>
      simp only [fit,true_and,← decode_iff,d]
      exact ⟨fun h => by contradiction,fun h => by cases h.1⟩
    | some text =>
      simp only [fit,true_and,← decode_iff,d,Option.some.injEq]
      exact EStateM.Result.ok.injEq text t raw u |>.to_iff
  · rename_i over
    rw [fail read]
    simp [over]

#print axioms entry_total

-- No successful public decision can move to a different reader.
-- This includes a service that rejects a later assignment or graph.
theorem previous_route (ts : List String) (snap : ModuleSnapshot.Snapshot)
    (old : (OpenLawRoute.decide snap).isSome ∨
      (∃ t ∈ ts, ModuleFiles.otherDirective t) ∨
      ("%query" ∉ ts ∧ "%check" ∉ ts ∧ ts.count "%synth" ≤ 1)) :
    ModuleFiles.needsSnapshot ts snap = ts.contains "=" := by
  by_cases eq : "=" ∈ ts
  · rcases old with chosen|marked|⟨queries,checks,n⟩
    · simp [ModuleFiles.needsSnapshot,eq,chosen]
    · simp [ModuleFiles.needsSnapshot,eq,List.any_eq_true.mpr marked]
    · simp [ModuleFiles.needsSnapshot,eq,queries,checks,show ts.count "%synth" < 2 by omega]
  simp [ModuleFiles.needsSnapshot,eq]

#print axioms previous_route

-- A successful import walk contributes its exact list of sibling
-- files. No identifying assumption about path metadata is needed.
def Public (path : String) (bs : ByteArray) (load : ModuleFiles.Loader σ)
    (t u : σ) (s : Source) : Prop :=
  ∃ raw code, GoldSpine.Original bs raw ∧ Literate.source path raw = .ok code ∧
    if ModuleFiles.imported code then
      ∃ siblings main units, load raw code t = .ok (siblings,main,units) u ∧
        s = .modules (ModuleFiles.snapshot path raw siblings)
    else t = u ∧ s = if ModuleFiles.needsSnapshot (LFSyntax.tokens code) (ModuleFiles.snapshot path raw []) then
      .modules (ModuleFiles.snapshot path raw []) else .file path bs

def acquire (path : String) (pull : Pull IO.Error σ) (load : ModuleFiles.Loader σ) :=
  select path (ModuleFiles.spine path (ModuleFiles.readText path ModuleSource.maxBytes pull) load)

theorem selected (ok : Reliable pull cursor) (start : cursor i bs.data.toList)
    (path : String) (load : ModuleFiles.Loader σ) :
    ∃ t, cursor t (bs.data.toList.drop (ModuleSource.maxBytes+1)) ∧
      ∀ r u, acquire path pull load i = .ok r u ↔
        ∃ s, Public path bs load t u s ∧ r = choose s := by
  obtain ⟨t,post,read⟩ := entry_total ok start path
  refine ⟨t,post,?_⟩
  intro r u
  cases got : ModuleFiles.readText path ModuleSource.maxBytes pull i with
  | error e v =>
    have bad (raw : String) : ¬GoldSpine.Original bs raw := by
      intro h
      have impossible := (read raw t).mpr ⟨h,rfl⟩
      rw [got] at impossible; contradiction
    simp only [acquire,select,ModuleFiles.spine,ModuleFiles.route,Public,bind,EStateM.bind,got,bad]
    simp
  | ok raw v =>
    obtain ⟨literal,rfl⟩ := (read raw v).mp got
    have exactText (x : String) : GoldSpine.Original bs x ↔ x = raw := by
      rw [←GoldSpine.decode_iff,GoldSpine.decode_iff.mpr literal]
      simp [eq_comm]
    simp only [Public,exactText,acquire,select,ModuleFiles.spine,ModuleFiles.route,bind,
      EStateM.bind,pure,EStateM.pure,got]
    cases lit : Literate.source path raw with
    | error e =>
      simp [lit]
      intro h; contradiction
    | ok code =>
      by_cases imp : ModuleFiles.imported code
      · cases files : load raw code t with
        | error => simp [EStateM.bind,EStateM.pure,lit,imp,files]
        | ok tuple w =>
          obtain ⟨siblings,main,units⟩ := tuple
          simp [EStateM.bind,EStateM.pure,lit,imp,files,source]
          grind
      · by_cases defs : ModuleFiles.needsSnapshot (LFSyntax.tokens code) (ModuleFiles.snapshot path raw [])
        · simp [EStateM.bind,EStateM.pure,lit,imp,defs,source]; grind
        · simp [EStateM.bind,EStateM.pure,lit,imp,defs,source,literal.2]; grind

#print axioms selected

variable {h : Suite} {mode : GoldProtocol.Mode} {entry : EStateM IO.Error σ Route}
  {route : Route} {get : Graph σ} {s : Source} {job : Job} {q : Request}

-- In particular, even a failing graph action is not executed on
-- terminal public routes. The final state is exactly the entry state.
theorem stopped (selected : entry i = .ok route j) {reason : String}
    (stop : route.stop = some reason) (get : Graph σ) :
    writer h mode entry (some get) i = .ok (.error reason) j := by
  rw [writer,next selected]
  simp only [stop]
  rfl

theorem supplied (selected : entry i = .ok route j) (go : route.stop = none)
    {graph : ByteArray} {u : σ} (read : get () j = .ok graph u) :
    writer h mode entry (some get) i =
      .ok ((route.writer h mode (some graph)).map (route.notice mode, ·)) u := by
  rw [writer,next selected]
  simp [go,bind,EStateM.bind,pure,EStateM.pure,read]

theorem no_graph (selected : entry i = .ok route j) :
    writer h mode entry none i = .ok ((route.writer h mode none).map (route.notice mode, ·)) j := by
  rw [writer,next selected]; rfl

theorem graph_original {graph : ByteArray}
    (sent : route.writer h mode (some graph) = .ok job) :
    ∃ text, GoldSpine.Original graph text := by
  cases off : GoldSpine.decode graph with
  | some raw => exact ⟨raw,GoldSpine.decode_iff.mp off⟩
  | none =>
    cases route <;> simp [Route.writer,GoldSpineDispatch.sequenceAssignment,
      GoldSpineDispatch.Comparison.assignment,GoldSpineDispatch.PermutationPlan.assignment,
      GoldSpineDispatch.assignment,GoldOpenLaw.Plan.writer,GoldOpenLaw.Plan.assignment,off] at sent
    all_goals first | contradiction | split at sent <;> contradiction

#print axioms stopped
#print axioms supplied
#print axioms graph_original

theorem graph_error (selected : entry i = .ok route j) (go : route.stop = none)
    {err : IO.Error} {u : σ} (read : get () j = .error err u) :
    writer h mode entry (some get) i = .error err u := by
  rw [writer,next selected]
  simp [go,bind,EStateM.bind,pure,EStateM.pure,read]

theorem stop_error {reason : String} (stop : route.stop = some reason) :
    route.writer h mode q = .error reason := by
  cases route <;> simp [Route.stop] at stop <;> subst reason <;> rfl

-- Search is not a request with an empty graph. For a file, specify
-- the finite cursor at the instant the source action has returned.
inductive RequestAt (j : σ) : Option (Graph σ) → Request → Prop where
  | search : RequestAt j none none
  | graph {pull : Pull IO.Error σ} {cursor : σ → Bytes → Prop} {bs : ByteArray}
      {get : Graph σ} {begin_ : σ} (opened : get () j = input planLimit pull begin_)
      (ok : Reliable pull cursor) (start : cursor begin_ bs.data.toList) :
      RequestAt j (some get) (some bs)

variable {g : Option (Graph σ)} {msg : Option String}

theorem delivered (selected : entry i = .ok route j) (asked : RequestAt j g q) :
    (∃ u, writer h mode entry g i = .ok (.ok (msg,job)) u) ↔
      msg = route.notice mode ∧ route.writer h mode q = .ok job := by
  have mapped (q : Request) (u : σ) :
      (∃ z, (EStateM.Result.ok ((route.writer h mode q).map (route.notice mode, ·)) u :
        EStateM.Result IO.Error σ Prepared) = .ok (.ok (msg,job)) z) ↔
        msg = route.notice mode ∧ route.writer h mode q = .ok job := by
    cases route.writer h mode q <;> simp [Except.map,eq_comm]
  cases asked with
  | search => rw [no_graph selected]; exact mapped _ _
  | @graph read track graph get begin_ handle law opened =>
    cases stop : route.stop with
    | some reason => simp [stopped selected stop,stop_error stop]
    | none =>
      obtain ⟨u,got,_⟩ := limited_total law opened planLimit
        (fun _ => IO.userError s!"input exceeds {planLimit} bytes")
      change input planLimit read begin_ = _ at got
      rw [←handle] at got
      split at got
      · rw [supplied selected stop (get:=get) got]
        exact mapped _ _
      · rename_i large
        rw [graph_error selected stop (get:=get) got]
        constructor
        · rintro ⟨_,impossible⟩; contradiction
        · rintro ⟨_,sent⟩
          obtain ⟨_,exactGraph⟩ := graph_original sent
          exact False.elim (large exactGraph.1.1)

#print axioms delivered

theorem jobs_iff (ready : entry i = .ok (choose s) j) (asked : RequestAt j g q) :
    (∃ msg job u, writer h .padded entry g i = .ok (.ok (msg,job)) u) ↔
      ∃ c : Case, c.source = s ∧ c.Eligible q := by
  rw [← Case.jobs_iff s q h]
  constructor
  · rintro ⟨msg,job,u,prepared⟩
    exact ⟨job,((delivered ready asked).mp ⟨u,prepared⟩).2⟩
  · rintro ⟨job,ok⟩
    exact ⟨_,job,(delivered ready asked).mpr ⟨rfl,ok⟩⟩

theorem report (c : Case) (ready : entry i = .ok (choose c.source) j)
    (showClaim : Route → Claim → String) :
    reader h .padded showClaim entry i =
      .ok (.ok (showClaim (choose c.source) c.claim,
        GoldVerifierInput.reader h 256 .padded c.base.text)) j := by
  rw [reader,next ready,c.report h]; rfl


-- The CLI uses these same operations. The equalities assume a
-- successful open at the indicated path, not a law about the OS.
section
variable {a b : IO.RealWorld} {handle : IO.FS.Handle}

theorem source_open (opened : IO.FS.Handle.mk path .read a = .ok handle b) :
    spineSource path a = acquire path handle.read (ModuleFiles.collect path) b := by
  simp only [spineSource,acquire,select,ModuleFiles.readSpine,ModuleFiles.spine,
    ModuleFiles.route,ModuleFiles.bounded,IO.FS.withFile,bind,EStateM.bind,opened]

theorem graph_open (opened : IO.FS.Handle.mk path .read a = .ok handle b)
    {track : IO.RealWorld → Bytes → Prop} (ok : Reliable handle.read track)
    (start : track b bs.data.toList) :
    RequestAt a (some fun _ => readLimited path planLimit) (some bs) := by
  refine .graph ?_ ok start
  simp only [readLimited,IO.FS.withFile,bind,EStateM.bind,opened]

#print axioms source_open
#print axioms graph_open
end

-- The graph cursor only has to be present when source selection
-- succeeds and the route calls for it.
theorem dispatch {initial : σ} (ok : Reliable pull cursor) (start : cursor i bs.data.toList)
    (path : String) (load : ModuleFiles.Loader σ)
    (handle : entry initial = acquire path pull load i)
    (asked : ∀ r u, entry initial = .ok r u → r.stop = none → RequestAt u g q)
    (h : Suite) (showClaim : Route → Claim → String) :
    ∃ t, cursor t (bs.data.toList.drop (ModuleSource.maxBytes+1)) ∧
      ((∃ msg job u, writer h .padded entry g initial = .ok (.ok (msg,job)) u) ↔
        ∃ c : Case, (∃ u, Public path bs load t u c.source) ∧ c.Eligible q) ∧
      ∀ (c : Case) u, Public path bs load t u c.source →
        reader h .padded showClaim entry initial =
          .ok (.ok (showClaim (choose c.source) c.claim,
            GoldVerifierInput.reader h 256 .padded c.base.text)) u := by
  obtain ⟨t,post,selectEq⟩ := selected ok start path load
  simp only [← handle] at selectEq
  refine ⟨t,post,?_,fun c u owner => report c ((selectEq _ u).mpr ⟨_,owner,rfl⟩) showClaim⟩
  constructor
  · intro accepted
    cases loaded : entry initial with
    | error e u =>
      obtain ⟨_,_,_,prepared⟩ := accepted
      rw [writer,fail loaded] at prepared
      contradiction
    | ok route u =>
      obtain ⟨s,origin,rfl⟩ := (selectEq _ _).mp loaded
      have go : (choose s).stop = none := by
        obtain ⟨_,_,_,prepared⟩ := accepted
        cases stop : (choose s).stop with
        | none => rfl
        | some reason =>
          cases g with
          | none => rw [no_graph loaded,stop_error stop] at prepared; cases prepared
          | some get => rw [stopped loaded stop] at prepared; cases prepared
      obtain ⟨c,source,yes⟩ := (jobs_iff loaded (asked _ _ loaded go)).mp accepted
      exact ⟨c,⟨u,source.symm ▸ origin⟩,yes⟩
  · rintro ⟨c,⟨u,owner⟩,eligible⟩
    have ready := (selectEq (choose c.source) u).mpr ⟨_,owner,rfl⟩
    have go : (choose c.source).stop = none := by
      cases stop : (choose c.source).stop with
      | none => rfl
      | some reason =>
        obtain ⟨job,actual⟩ := (c.ready_iff h).mp eligible
        rw [GoldOpenLaw.writeSource,stop_error stop] at actual
        contradiction
    exact (jobs_iff ready (asked _ _ ready go)).mpr ⟨c,rfl,eligible⟩

#print axioms jobs_iff
#print axioms report
#print axioms dispatch
end No.SpineAcquire
