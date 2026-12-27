import BoundedRead

/- The entropy handle sees the prefix draws and at most two more
   scans. A commitment can affect field selection, and the native
   transcript can stop the writer before the remaining Gold draws.
   We characterize exactly which decisions suffice to replay the
   requests. This does not assert independence of those decisions or
   extend the privacy theorem to a joint view of reads and output. -/
namespace No.GoldWriterReads
open Encoding (Bytes)
open GoldPaddedStream (Program program limit)
open GoldPaddedTape (Prior whole saltCount)
open GoldPaddedWriter (start context native fold)
open BoundedRead (issue Pull)
open GoldWriterInput (Job)
open NativeProjection (Selection)
open ProverBytes (Draw)
open GoldPaddedChunks (State)
set_option exponentiation.threshold 520
variable {P : Record.Plan} {ε σ : Type} {read : Pull ε σ} {s t : σ} {n : Nat}

def initial (P : Record.Plan) (next : List LateMask.Coin → MerklePrefix.Pin →
    List SaltedBatch.Word → List Goldilocks.F → Program) : Program :=
  .draw (whole 64) (by decide) ⟨3,[]⟩ fun keys =>
  .nonce fun nonce =>
  .draw (whole 32) (by decide) ⟨saltCount P,[]⟩ fun salts =>
  .draw ProverBytes.gold (by decide) ⟨ProtectedBytes.firstCount P,[]⟩ fun bits =>
    next keys nonce salts bits

def middle (P : Record.Plan) (sel : Selection) (next : List (LinkedComplete.Field sel) → Program) :=
  Program.draw (ProtectedBytes.native sel) (by decide : 0 < 32 ∧ 32 ≤ 64)
    ⟨2*ProtectedPrefix.rows P + 3*GoldRequest.spares P,[]⟩ next

def finalDraw (P : Record.Plan) (next : List Goldilocks.F → Program) :=
  Program.draw ProverBytes.gold (by decide) ⟨ProtectedBytes.remaining P,[]⟩ next

def selected (h : NativeFri.Suite) (src : SingleRelease.Source P) (words : List Nat) (t : Prior) :=
  let p := context h src t
  ProtectedPrefix.field p P (start p P words t).root

def continued (h : NativeFri.Suite) (src : SingleRelease.Source P) (words : List Nat) (t : Prior)
    (sel : Selection) (cs : List (LinkedComplete.Field sel)) : Bool :=
  let p := context h src t
  let z := start p P words t
  let x := native p P t words sel cs
  match ProtectedPrefix.outside p P sel z.root x.trace x.aux with
  | none => false
  | some u =>
    let claim := x.table.claim u
    (fold p P z x u claim).ok && (GoldPaddedMix.spec P sel u claim).isSome

def stages (P : Record.Plan) (pick : Option Selection)
    (more : (sel : Selection) → List (LinkedComplete.Field sel) → Bool) (job : Program) : Prop :=
  match pick with
  | none => job = .done none
  | some sel => ∃ k, job = middle P sel k ∧ ∀ cs,
    if more sel cs then
      ∃ send : List Goldilocks.F → Option Bytes, k cs = finalDraw P (fun xs => .done (send xs))
    else k cs = .done none

theorem shape (h : NativeFri.Suite) (src : SingleRelease.Source P)
    {xs words : List Nat} (hit : GoldPaddedPrior.prepare P xs = some words) :
    ∃ k, program h src xs = initial P k ∧ ∀ keys nonce salts bits,
      let t : Prior := ⟨keys,nonce,SimulationStep.table P salts,bits⟩
      stages P (selected h src words t) (continued h src words t) (k keys nonce salts bits) := by
  conv => arg 1; ext k; lhs; lhs; whnf
  rw [hit]
  refine ⟨_,rfl,?_⟩
  intro keys nonce salts bits t
  simp only [stages,selected]
  split
  · rename_i pick; erw [pick]
  · rename_i sel pick
    erw [pick]
    refine ⟨_,rfl,?_⟩
    intro cs
    simp only [continued]
    let p := context h src t
    let z := start p P words t
    let x := native p P t words sel cs
    cases out : ProtectedPrefix.outside p P sel z.root x.trace x.aux with
    | none =>
      erw [out]
      simp
    | some u =>
      erw [out]
      simp only
      let claim := x.table.claim u
      by_cases ok : (fold p P z x u claim).ok = true
      · erw [ok]
        simp only [if_true,Bool.true_and]
        cases spec : GoldPaddedMix.spec P sel u claim with
        | none => erw [spec]; simp
        | some v =>
          erw [spec]
          exact ⟨_,rfl⟩
      · erw [if_neg ok]
        simp
        exact fun passed => (ok passed).elim

-- The same constructors, counts and samplers precede any
-- witness-dependent choice. No hypothesis on the tape is needed.
theorem prefix_draws (h : NativeFri.Suite) (src : SingleRelease.Source P)
    {xs : List Nat} (valid : Record.check P xs = true) :
    ∃ k, program h src xs = initial P k := by
  obtain ⟨_,hit⟩ := GoldPaddedPrior.ready src.parsed valid
  obtain ⟨k,eq,_⟩ := shape h src hit
  exact ⟨k,eq⟩

variable {cursor : σ → Bytes → Prop} {bs : Bytes}
open BoundedRead (Reliable readUpTo_total)

-- Keep short-input errors and the complete state of the handle.
-- Forget the optional proof, including whether it was emitted.
def effects (read : Pull ε σ) (s : σ) (j : Job) : EStateM.Result ε σ (Except Unit Unit) :=
  match issue read j s with
  | .ok result t => .ok (result.map fun _ => ()) t
  | .error err t => .error err t

private theorem bind_step {α β : Type} {x : EStateM ε σ α} (f : α → EStateM ε σ β)
    {a : α} (hit : x s = .ok a t) : (x >>= f) s = f a t := by
  change EStateM.bind x f s = _
  simp only [EStateM.bind,hit]

private theorem sameRead {p q : Program} {m : Nat} {size : 0 < m ∧ m ≤ 65536}
    {next other : Bytes → Program}
    (ok : Reliable read cursor) (here : cursor s bs)
    (left : p.step = .read m size next) (right : q.step = .read m size other)
    (rest : ∀ t, cursor t (bs.drop m) → m ≤ bs.length → m ≤ n →
      effects read t (.padded (n-m) (next (bs.take m))) =
      effects read t (.padded (n-m) (other (bs.take m)))) :
    effects read s (.padded n p) = effects read s (.padded n q) := by
  unfold effects
  rw [issue,issue.eq_def read (.padded n q),Job.step,Job.step,left,right]
  dsimp only
  by_cases fits : m ≤ n
  · obtain ⟨t,got,after⟩ := readUpTo_total ok here m
    rw [if_pos fits,if_pos fits]
    dsimp only
    rw [bind_step _ got,bind_step _ got]
    simp only [ByteArray.size,List.size_toArray,List.length_take]
    by_cases enough : m ≤ bs.length
    · simp only [Nat.min_eq_left enough,ne_eq,not_true_eq_false]
      exact rest t after enough fits
    · simp [show min m bs.length ≠ m by omega]
  · rw [if_neg fits,if_neg fits]

private theorem sameStep {p q : Program} (he : p.step = q.step) :
    effects read s (.padded n p) = effects read s (.padded n q) := by
  unfold effects
  rw [issue,issue.eq_def read (.padded n q),Job.step,Job.step,he]

-- Advance by real chunks. Rejected words leave more work for the
-- next iteration, including when a scan exceeds the remaining budget.
private theorem draw {bs : Bytes} {s : σ} {n q : Nat} {d : Draw q} {w : 0 < d.width ∧ d.width ≤ 64}
    {x : State q} {k l : List (Fin q) → Program}
    (ok : Reliable read cursor) (here : cursor s bs)
    (rest : ∀ vs tail, x.run d bs = some (vs,tail) → ∀ t, cursor t tail → ∀ m,
      effects read t (.padded m (k vs)) = effects read t (.padded m (l vs))) :
    effects read s (.padded n (.draw d w x k)) =
      effects read s (.padded n (.draw d w x l)) := by
  by_cases done : x.left = 0
  · rw [sameStep (p:=.draw d w x k) (q:=k x.rev.reverse)
          (by rw [Program.step,dif_pos done]),
        sameStep (p:=.draw d w x l) (q:=l x.rev.reverse)
          (by rw [Program.step,dif_pos done])]
    exact rest _ _ (GoldPaddedChunks.finished x d bs done) s here n
  · refine sameRead ok here (m:=x.need d) (by rw [Program.step,dif_neg done])
      (by rw [Program.step,dif_neg done]) ?_
    intro t after enough _
    apply draw ok after
    intro vs tail got
    have len : (bs.take (x.need d)).length = x.need d := by
      rw [List.length_take,Nat.min_eq_left enough]
    have eq := GoldPaddedChunks.more x d (bs.drop (x.need d)) len (by omega) w.1
    rw [List.take_append_drop] at eq
    exact rest _ _ (eq.trans got)
termination_by bs.length
decreasing_by
  have := (GoldPaddedChunks.bounded x d (by omega) w.1).1
  rw [List.length_drop]
  omega

private theorem header {k l : List LateMask.Coin → MerklePrefix.Pin →
    List SaltedBatch.Word → List Goldilocks.F → Program}
    (ok : Reliable read cursor) (here : cursor s bs)
    (rest : ∀ keys nonce salts bits tail,
      GoldPaddedTape.prior P bs = some (⟨keys,nonce,SimulationStep.table P salts,bits⟩,tail) →
      ∀ t, cursor t tail → ∀ m, effects read t (.padded m (k keys nonce salts bits)) =
        effects read t (.padded m (l keys nonce salts bits))) :
    effects read s (.padded n (initial P k)) = effects read s (.padded n (initial P l)) := by
  apply draw ok here
  intro keys more key u after m
  refine sameRead ok after (m:=32) (by rw [Program.step]) (by rw [Program.step]) ?_
  intro v tapped enough _
  have len : (more.take 32).length = 32 := by rw [List.length_take,Nat.min_eq_left enough]
  rw [dif_pos len,dif_pos len]
  apply draw ok tapped
  intro salts suffix salt z here' cap
  apply draw ok here'
  intro bits tail bit
  apply rest
  rw [GoldPaddedChunks.start] at key salt bit
  simp only [GoldPaddedTape.prior,key,Option.bind_eq_bind,Option.bind_some,dif_pos len,salt,bit]
  rfl

abbrev Schedule := Option (Selection × Bool)

-- Compute branch data on the supplied tape. The replay always
-- enforces the actual allowance, so any decision past a stop is
-- immaterial. An incomplete native scan defaults to false.
def decisions (h : NativeFri.Suite) (src : SingleRelease.Source P) (xs : List Nat)
    (tape : Bytes) : Schedule := do
  let words ← GoldPaddedPrior.prepare P xs
  let (prior,more) ← GoldPaddedTape.prior P tape
  let sel ← selected h src words prior
  let go := match GoldPaddedTape.native P sel more with
    | none => false
    | some (cs,_) => continued h src words prior sel cs
  return (sel,go)

def schedule (P : Record.Plan) (choice : Schedule) : Job :=
  .padded (limit P) (initial P fun _ _ _ _ =>
    match choice with
    | none => .done none
    | some (sel,go) => middle P sel fun _ =>
      if go then finalDraw P (fun _ => .done none) else .done none)

theorem replay (ok : Reliable read cursor) (here : cursor s bs)
    (h : NativeFri.Suite) (src : SingleRelease.Source P) {xs : List Nat}
    (valid : Record.check P xs = true) :
    effects read s (GoldWriterInput.paddedJob h src xs) =
      effects read s (schedule P (decisions h src xs bs)) := by
  obtain ⟨words,ready⟩ := GoldPaddedPrior.ready src.parsed valid
  obtain ⟨k,eq,branches⟩ := shape h src ready
  rw [GoldWriterInput.paddedJob,eq,schedule.eq_def]
  apply header ok here
  intro keys nonce salts bits tail got t after cap
  let prior : Prior := ⟨keys,nonce,SimulationStep.table P salts,bits⟩
  have shape' := branches keys nonce salts bits
  change stages P (selected h src words prior) (continued h src words prior) _ at shape'
  simp only [decisions,ready,got,Option.bind_eq_bind,Option.bind_some]
  cases pick : selected h src words prior with
  | none =>
    rw [stages.eq_def,pick] at shape'
    change k keys nonce salts bits = .done none at shape'
    rw [shape']
    rfl
  | some sel =>
    rw [stages.eq_def,pick] at shape'
    obtain ⟨next,hit,gate⟩ := shape'
    rw [hit]
    apply draw ok after
    intro cs suffix drawn u here' m
    change GoldPaddedTape.native P sel tail = some (cs,suffix) at drawn
    have stage := gate cs
    simp only [drawn]
    split at stage
    · rename_i go
      obtain ⟨send,emitted⟩ := stage
      erw [go,emitted]
      apply draw ok here'
      intro pads rest _ v _ n
      unfold effects
      rw [issue,issue.eq_def read (.padded n (.done none)),Job.step,Job.step,
        Program.step,Program.step]
      rfl
    · rename_i stop
      erw [if_neg stop,stage]

theorem same (ok : Reliable read cursor) (here : cursor s bs)
    (h : NativeFri.Suite) (src : SingleRelease.Source P) {xs ys : List Nat}
    (left : Record.check P xs = true) (right : Record.check P ys = true)
    (eq : decisions h src xs bs = decisions h src ys bs) :
    effects read s (GoldWriterInput.paddedJob h src xs) =
      effects read s (GoldWriterInput.paddedJob h src ys) := by
  rw [replay ok here h src left,replay ok here h src right,eq]

-- Log each primitive request, including reads to complete a short
-- fragment and the final zero-byte response on premature EOF.
def logged (read : Pull ε σ) : Pull ε (σ × List Nat) := fun n (s,log) =>
  match read n s with
  | .ok chunk t => .ok chunk (t,n.toNat::log)
  | .error e t => .error e (t,n.toNat::log)

theorem reliable (ok : Reliable read cursor) :
    Reliable (logged read) (fun st input => cursor st.1 input) := by
  constructor
  · intro st input n chunk t here lo hi hit
    obtain ⟨b,u,got⟩ := ok.total n here lo hi
    simp only [logged,got] at hit
    cases hit
    exact ok.law here lo hi got
  · intro st input n here lo hi
    obtain ⟨b,u,got⟩ := ok.total n here lo hi
    exact ⟨b,(u,n.toNat::st.2),by simp only [logged,got]⟩

def requests (read : Pull ε σ) (s : σ) (j : Job) : List Nat :=
  match effects (logged read) (s,[]) j with
  | .ok _ t | .error _ t => t.2.reverse

theorem trace (ok : Reliable read cursor) (here : cursor s bs)
    (h : NativeFri.Suite) (src : SingleRelease.Source P) {xs : List Nat}
    (valid : Record.check P xs = true) :
    requests read s (GoldWriterInput.paddedJob h src xs) =
      requests read s (schedule P (decisions h src xs bs)) := by
  unfold requests
  rw [replay (s:=(s,[])) (reliable ok) here h src valid]

theorem same_requests (ok : Reliable read cursor) (here : cursor s bs)
    (h : NativeFri.Suite) (src : SingleRelease.Source P) {xs ys : List Nat}
    (left : Record.check P xs = true) (right : Record.check P ys = true)
    (eq : decisions h src xs bs = decisions h src ys bs) :
    requests read s (GoldWriterInput.paddedJob h src xs) =
      requests read s (GoldWriterInput.paddedJob h src ys) := by
  rw [trace ok here h src left,trace ok here h src right,eq]

variable {h : NativeFri.Suite} {src : SingleRelease.Source P} {xs words : List Nat}
    {proof rest : Bytes} {sel : Selection}

-- Read back just the two frame fields that bind the native selector.
private theorem parsed_emit {p : ProtectedPrefix.Prefix} {rs : SaltedBatch.Schedule.Roots}
    {pass : SimulationVector.Pass P sel} {v : SaltedBatch.Schedule.View}
    (sent : pass.emit p P sel rs v = some proof) :
    ∃ f, GoldProtocol.parse .padded (ProtectedPrefix.raw p) proof = some f ∧
      f.nonce = p.nonce ∧ f.early = ProtectedPrefix.word (rs[0]?.getD 0) := by
  simp only [SimulationVector.Pass.emit,FriEnvelope.finish,Option.bind_eq_bind,Option.bind_eq_some_iff] at sent
  obtain ⟨_,_,_,_,parts,_,_,_,n,_,y,_,_,fit,eq⟩ := sent
  refine ⟨FriEnvelope.frame p sel rs parts n y, GoldProtocol.parse_iff.mpr ⟨?_,?_⟩,rfl,rfl⟩
  · exact (Option.some.inj eq).symm
  · simp [guard] at fit
    exact fit

private theorem reader_field {p : ProtectedPrefix.Prefix} {rs : SaltedBatch.Schedule.Roots}
    {pass : SimulationVector.Pass P sel} {v : SaltedBatch.Schedule.View}
    {r : GoldProtocol.Result}
    (parsed : TextRecord.decodePlan p.source = some P)
    (sent : pass.emit p P sel rs v = some proof)
    (read : GoldProtocol.readChecked p.hash p.fuel .padded p.source proof = some r)
    (picked : ProtectedPrefix.field p P (rs[0]?.getD 0) = some sel) :
    r.late.sel = sel := by
  obtain ⟨f,frame,nonce,early⟩ := parsed_emit sent
  obtain ⟨plan,_,_,_,_,_,g,seen,_,pin,route,_⟩ := GoldProtocol.linked read
  have samePlan : r.plan = P := Option.some.inj (plan.symm.trans parsed)
  have sameFrame : g = f := Option.some.inj (seen.symm.trans frame)
  have chosen := (GoldProtocol.pinned route).1
  rw [pin,samePlan,sameFrame,nonce,early] at chosen
  exact Option.some.inj (chosen.symm.trans picked)

private theorem issued {d : GoldPaddedWriter.Draws sel} {r : GoldProtocol.Result}
    (picked : GoldPaddedWriter.Selected h src words d)
    (sent : GoldPaddedWriter.render h src words d = some proof)
    (read : GoldProtocol.readChecked h src.fuel .padded src.text proof = some r) :
    r.late.sel = sel ∧ continued h src words d.prior sel d.native = true := by
  obtain ⟨_,passed,sent⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨spec,made,sent⟩ := Option.bind_eq_some_iff.mp sent
  constructor
  · unfold GoldPaddedWriter.send at sent
    dsimp only at sent
    exact reader_field src.parsed sent read picked.1
  · simp only [continued,picked.2]
    simp [guard] at passed
    simp [passed,made]

-- An actual emission forces entry into both remaining scans. Obtain
-- the field from the same public reader as verification, without any
-- assignment or entropy inputs to that reader.
theorem issued_schedule (xof : NativeJoint.Xof h)
    (law : BoundedRead.Law read cursor) (here : cursor s bs)
    (hit : issue read (GoldWriterInput.paddedJob h src xs) s = .ok (.ok (some proof)) t) :
    Record.check P xs = true ∧
      ∃ r, GoldProtocol.readChecked h src.fuel .padded src.text proof = some r ∧
        decisions h src xs bs = some (r.late.sel,true) := by
  obtain ⟨tail,_,_,file⟩ := BoundedRead.padded_cases law here hit
  rw [GoldPaddedWriter.prove_eq h src] at file
  obtain ⟨checked,verified,_⟩ := GoldPaddedWriter.file_ok xof file
  rw [GoldCRTReader.raw .padded (.inl rfl)] at verified
  obtain ⟨r,_,_,_,seen,_⟩ := GoldVerifier.verify_iff.mp verified
  obtain ⟨ws,sel,d,prepared,⟨a,b,prior,late,_⟩,picked,sent⟩ := GoldPaddedWriter.file_iff.mp file
  obtain ⟨field,go⟩ := issued picked sent seen
  refine ⟨checked,r,seen,?_⟩
  have choice : selected h src ws d.prior = some sel := picked.1
  simp only [decisions,prepared,prior,choice,late,go,field,Option.bind_eq_bind,Option.bind_some]
  rfl

-- This comparison reuses the tape and the initial handle state.
-- There is no corresponding file on refusal.
theorem issued_requests (xof : NativeJoint.Xof h)
    (ok : Reliable read cursor) (here : cursor s bs)
    (hit : issue read (GoldWriterInput.paddedJob h src xs) s = .ok (.ok (some proof)) t) :
    ∃ r, GoldProtocol.readChecked h src.fuel .padded src.text proof = some r ∧
      requests read s (GoldWriterInput.paddedJob h src xs) =
        requests read s (schedule P (some (r.late.sel,true))) := by
  obtain ⟨valid,r,seen,eq⟩ := issued_schedule xof ok.law here hit
  exact ⟨r,seen,by rw [trace ok here h src valid,eq]⟩

#print axioms shape
#print axioms prefix_draws
#print axioms replay
#print axioms same
#print axioms trace
#print axioms same_requests
#print axioms issued_schedule
#print axioms issued_requests
end No.GoldWriterReads
