import NativeMerkle
import NativeProjection
import Retry

/- False acceptance of the native linked file verifier. Relate its
   actual replies to the typed retry cache, and its opening lookups to
   the Merkle history on the very same tapes. -/
namespace No.NativeRetry
open NativeProjection NativeFri PrimeField Encoding Record
open ResidualSweep (Mode)

private theorem bind_ok {A B : Type} {x : Except Error A} {f : A → Except Error B} {b : B}
    (ok : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem invariant {β : Type} {init last : β} {iters : List Nat}
    {f : Nat → β → Except Error (ForInStep β)}
    (ok : forIn iters init f = .ok last) (P : β → Prop) (start : P init)
    (step : ∀ i x y, f i x = .ok y → match y with
      | .done z => P z
      | .yield z => P z) : P last := by
  induction iters generalizing init with
  | nil => cases ok; exact start
  | cons i is ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨a,ha,rest⟩ := bind_ok ok
    have good := step i init a ha
    cases a with
    | done z => cases rest; exact good
    | yield z => exact ih rest good

variable {hash : Suite} {fuel : Nat} {source opening statement : String} {nonce pin proof : Bytes}
  {m : Mode} {p : Plan} {s : Selection} {t : Transcript s.field}

theorem eligible {M : Modulus} {header : Public} {shift u : Residue M}
    (ok : outsidePoint hash fuel M pin header shift = .ok u) :
    u ≠ 0 ∧ u^(header.size/4) ≠ 1 ∧ u^header.size ≠ shift^header.size := by
  unfold outsidePoint at ok
  dsimp only at ok
  obtain ⟨⟨answer,_⟩,run,last⟩ := bind_ok ok
  rw [Std.Range.forIn_eq_forIn_range'] at run
  have good := invariant run (fun y => ∀ z, y.fst = some z →
      z ≠ 0 ∧ z^(header.size/4) ≠ 1 ∧ z^header.size ≠ shift^header.size)
    (by simp) (by
      intro i x y hit
      obtain ⟨v,_,endStep⟩ := bind_ok hit
      split at endStep
      · rename_i valid
        cases endStep
        simpa using valid
      · cases endStep; simp)
  cases answer with
  | none => contradiction
  | some z => cases last; exact good _ rfl

private theorem fits (bs : Bytes) : decode bs < 256^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [List.length_cons,Nat.pow_succ,decode]
    have := b.toNat_lt
    omega

def pair (bs : Bytes) : FreshDraw.Word × FreshDraw.Word :=
  (Fin.ofNat _ (decode (bs.take 16)),Fin.ofNat _ (decode (bs.drop 16)))

theorem pair_eq {bs : Bytes} (len : bs.length = 32) :
    Retry.decode (pair bs) =
      (CandidateMask.key (decode (bs.take 16)),decode (bs.drop 16)) := by
  have lo : decode (bs.take 16) < 2^128 := by
    have l := fits (bs.take 16)
    rw [List.length_take,len] at l
    exact l
  have hi : decode (bs.drop 16) < 2^128 := by
    have l := fits (bs.drop 16)
    rw [List.length_drop,len] at l
    exact l
  simp only [Retry.decode,pair,Fin.val_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]

theorem first_pair {root : PriorFixation.Pin} (h : First hash root.val s) :
    let bs := hash.shake (PriorFixation.projection root h.counter) 32
    Retry.decode (pair bs) = (s.k,s.a) := by
  intro bs
  obtain ⟨len,k,a⟩ := h.request
  change bs.length = 32 at len
  rw [pair_eq len,k,a]

private theorem many_length {A : Type} {read : BatchBytes.Reader A} {k b ys tail}
    (ok : BatchBytes.many read k b = some (ys,tail)) : ys.length = k := by
  induction k generalizing b ys with
  | zero => cases ok; rfl
  | succ k ih =>
    rw [BatchBytes.many] at ok
    obtain ⟨⟨x,b⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨xs,b⟩,hit,done⟩ := Option.bind_eq_some_iff.mp next
    cases done
    rw [List.length_cons,ih hit]

private theorem zipped {A B : Type} {xs : List A} {ys : List B} (same : xs.length = ys.length) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys => simp [ih (Nat.succ.inj same)]

abbrev rows (m : Mode) (p : Plan) := size (ForwardSweep.active m p).length
abbrev History (m : Mode) (p : Plan) := Retry.History (plan m p) (rows m p)
abbrev Oracle (m : Mode) (r : WireOpening.Bounded p) (s : Selection) :=
  Retry.Trace (plan m p) (rows m p) s.field.q r.words (Residue s.field)

variable {r : WireOpening.Bounded p}

def starts (t : Transcript s.field) := t.ids.map fun i => t.shift*t.g^i

-- Each fold request records just the layer, challenge, domain and tail
-- degree. Geometry and agreement of the openings are separate facts.
def LoggedFolds (h : History m p) (a : Oracle m r s) :
    Residue s.field → Residue s.field → Sampling.Transcript (Residue s.field) → Prop
  | _, _, .constant _ => True
  | g, z, .step v c f =>
    Retry.Seen h (.fold a (Coset.points (2*(Sampling.bound f+1)) g z) v (Sampling.bound f)) c ∧
    LoggedFolds h a (g*g) (z*z) f

private theorem folded {h : History m p} {a : Oracle m r s} {g z f}
    (logs : LoggedFolds h a g z f)
    (cert : g^(Sampling.bound f + 1) = -1) (nz : z ≠ 0) :
    Retry.Folded h a (Coset.points (Sampling.bound f+1) g z) f := by
  have odd := a.odd
  induction f generalizing g z with
  | constant => exact .last
  | step v c f ih =>
    rw [Sampling.bound, show 2*Sampling.bound f+1+1 = 2*(Sampling.bound f+1) by omega] at cert ⊢
    have next := Coset.squared_certificate cert
    apply Retry.Folded.step (ys:=Coset.points (Sampling.bound f+1) (g*g) (z*z))
    · intro x hx
      apply Coset.nonzero cert odd nz
      rw [Coset.opposite _ cert]
      exact List.mem_append_left _ hx
    · rw [Coset.square_half]
      obtain ⟨k,hk⟩ := Coset.arity f
      rw [hk] at next ⊢
      exact Coset.distinct next odd (by grind)
    · exact Coset.fold_order z cert
    · exact logs.1
    · exact ih logs.2 next (by grind)

-- The prescribed row function is chosen using only the linked integer
-- record, selected field and layout. In particular its values off the
-- roots do not depend on the opening claims or the eventual query draw.
def ordered (m : Mode) (r : WireOpening.Bounded p) (s : Selection)
    (w : Residue s.field → Air.Row (Residue s.field)) :=
  let used := (ForwardSweep.active m p).length
  (roots s used).map w = (ForwardSweep.active m p).map
    (Wiring.gather ((encoding s.field).cast ∘ values r.words)) ++
      List.replicate (size used - used) (Air.idle 0 0 0)

private theorem prescribed (ok : Linked m r s t) : ∃ w, ordered m r s w := by
  obtain ⟨w,order,_⟩ := ok.table.2
  exact ⟨w,order⟩

noncomputable def oracle
    (read : readChecked hash fuel s.passed pin statement proof = some t)
    (ok : Linked m r s t) (trace : Residue s.field → Air.Row (Residue s.field)) :
    Oracle m r s where
  e := encoding s.field
  odd := checked_odd s.passed
  f i := values r.words i % s.field.q
  linked := fun _ _ _ _ => rfl
  padding := List.replicate (rows m p - (ForwardSweep.active m p).length) (Air.idle 0 0 0)
  rs := roots s (ForwardSweep.active m p).length
  pairs := Coset.points (2*rows m p) t.g t.shift
  w := (prescribed ok).choose
  t := trace
  order := by
    have eq := (prescribed ok).choose_spec
    unfold ordered at eq
    dsimp only at eq
    have same : (encoding s.field).cast ∘ (fun i => values r.words i % s.field.q) =
        (encoding s.field).cast ∘ values r.words :=
      funext fun _ => ((encoding s.field).eq _ _).mpr (Nat.mod_mod _ _)
    rw [eq,same,ForwardSweep.active,Wiring.layout_agrees]; rfl
  idle := by
    intro row h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact ⟨rfl,rfl⟩
  roots := ok.table.1
  arity := Coset.length ..
  domain := by
    obtain ⟨a,_,pairs,_⟩ := NativeProjection.table read ok trace
    unfold rows
    rw [← pairs]
    exact a.domain
  depth := t.header.size.log2-1
  radix := by
    have pow := (NativeFri.domain read).2.2.1
    have width : t.header.size/4 = rows m p := by rw [ok.layout.2.1]; unfold rows; omega
    rw [Coset.length,pow,width]

private theorem expected_eq {F : Type} [Lean.Grind.Field F] {n : Nat} {u : F}
    {rs : List F} {w v : F → Air.Row F} (eq : rs.map w = rs.map v) :
    Extraction.expected n rs w u = Extraction.expected n rs v u := by
  funext j
  unfold Extraction.expected
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.cons.inj eq
    have same : Extraction.column w j x = Extraction.column v j x := by
      cases j <;> simp [Extraction.column,head]
    rw [Opening.barycentric,Opening.barycentric,same,ih tail]

theorem claims (read : readChecked hash fuel s.passed pin statement proof = some t)
    (ok : Linked m r s t) (trace : Residue s.field → Air.Row (Residue s.field)) :
    t.claimAt = Retry.claim (oracle read ok trace) t.outside := by
  obtain ⟨w,order,expected⟩ := ok.table.2
  rw [expected]
  exact expected_eq (order.trans (prescribed ok).choose_spec.symm)

def coefficients (t : Transcript s.field) (trace : Residue s.field → Air.Row (Residue s.field))
    (n : Nat) :=
  (Extraction.components n t.outside trace t.claimAt).zip t.weights

-- Only the answers at their fixed semantic requests are required here.
-- Authentication of the rows and layers is a distinct obligation.
structure Logged (h : History m p) {root : PriorFixation.Pin}
    (sel : First hash root.val s) (t : Transcript s.field) (a : Oracle m r s)
    (f : Sampling.Transcript (Residue s.field)) : Prop where
  candidate : ∀ i : PriorFixation.Counter, i.val ≤ sel.counter.val →
    Retry.Seen h (.candidate r.inputs r.words)
      (pair (hash.shake (PriorFixation.projection root i) 32))
  point : Retry.Seen h (.outside a) t.outside
  weights : Retry.Seen h (.weights a t.outside) (coefficients t a.t (rows m p))
  folds : LoggedFolds h a t.g t.shift f
  paths : Retry.Seen h (.paths a t.outside (coefficients t a.t (rows m p)) f) (starts t)

private theorem inside (read : readChecked hash fuel s.passed pin statement proof = some t)
    (ok : Linked m r s t) (trace : Residue s.field → Air.Row (Residue s.field)) :
    t.outside ≠ 0 ∧ ∀ x ∈ Combined.domain (oracle read ok trace).pairs, x ≠ t.outside := by
  obtain ⟨_,_,_,_,_,selected,_⟩ := sources (checked_iff.mp read).1
  obtain ⟨nz,_,away⟩ := eligible selected
  refine ⟨nz,?_⟩
  have quarter : t.header.size/4 = rows m p := by rw [ok.layout.2.1]; unfold rows; omega
  have cert := (NativeFri.domain read).2.2.2.1
  rw [quarter] at cert
  change ∀ x ∈ Combined.domain (Coset.points (2*rows m p) t.g t.shift), x ≠ t.outside
  rw [← Coset.opposite _ cert]
  intro x mem eq
  rw [← eq] at away
  have width : t.header.size = 2*(2*rows m p) := by rw [ok.layout.2.1]; unfold rows; omega
  rw [width] at away
  exact away (Coset.constant_power _ cert _ mem)

private theorem sampled {F : Type} {seq pairs : List F} {l : Nat}
    (len : seq.length = l) (sub : seq ⊆ pairs) : seq ∈ Sampling.draws pairs l := by
  subst l
  induction seq with
  | nil => simp [Sampling.draws]
  | cons x xs ih =>
    rw [List.length_cons,Sampling.draws]
    exact List.mem_flatMap.mpr ⟨x,sub List.mem_cons_self,
      List.mem_map.mpr ⟨xs,ih (fun _ h => sub (List.mem_cons_of_mem _ h)),rfl⟩⟩

set_option exponentiation.threshold 520 in
theorem from_observation {h : History m p} {root : PriorFixation.Pin}
    (sel : First hash root.val s)
    (read : readChecked hash fuel s.passed root.val statement proof = some t)
    (ok : Linked m r s t) (side : ∀ g ∈ p.gates, Air.side (values r.words) g)
    {trace : Residue s.field → Air.Row (Residue s.field)}
    {f : Sampling.Transcript (Residue s.field)}
    (logged : Logged h sel t (oracle read ok trace) f)
    (obs : CheckedPaths.Observed t.ids t.g t.shift f trace (t.header.size/4)
      t.outside t.claimAt t.weights true) :
    Retry.Accepted h r.inputs r.words := by
  let n := rows m p
  let a := oracle read ok trace
  let ws := coefficients t trace n
  have quarter : t.header.size/4 = n := by rw [ok.layout.2.1]; unfold n rows; omega
  rw [quarter] at obs
  obtain ⟨pack,cells,auth,matchesRows,eq⟩ := obs
  have good := eq.symm
  simp only [CheckedPaths.check,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨width,len⟩,_⟩,_⟩ := good
  have rate := auth.rate.trans width
  have cols : (Extraction.components n t.outside trace t.claimAt).length = t.weights.length :=
    len.symm
  have firstCol : ws.map Prod.fst = Extraction.components n t.outside trace t.claimAt :=
    (zipped cols).1
  have lastCol : ws.map Prod.snd = t.weights := (zipped cols).2
  obtain ⟨_,_,power,cert,nz,_⟩ := NativeFri.domain read
  rw [quarter] at power cert
  have masked : ∀ i ∈ t.ids, i < 2*n := by
    rw [← power]
    exact CheckedPaths.picked_lt _ _
  have verdict := CheckedPaths.verdict auth matchesRows rate cert masked firstCol
  rw [lastCol] at verdict
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,words⟩ := sources (checked_iff.mp read).1
  have draws := many_length (BatchBytes.exact_iff.mp words)
  have supported : starts t ∈ Sampling.draws a.pairs 512 := by
    apply sampled
    · simpa only [starts,Transcript.ids,CheckedPaths.picked,List.length_map] using draws
    · intro x mem
      obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr (masked i hit),rfl⟩
  obtain ⟨nonzero,off⟩ := inside read ok trace
  have folds := folded logged.folds (by rw [rate]; exact cert) nz
  rw [rate] at folds
  refine ⟨?_,s.field.q,Residue s.field,inferInstance,a,t.outside,ws,f,starts t,?_,
    logged.point,nonzero,ok.away,off,logged.weights,?_,folds,?_,logged.paths,
    supported,(eq.trans verdict).symm⟩
  · intro g hg
    cases m with
    | expanded => exact side g hg
    | residual => exact side g ((Residual.covers (Boundary.partition .affine p) g).mpr (.inr hg))
  · refine ⟨_,s.w,logged.candidate sel.counter (Nat.le_refl _),?_,?_⟩
    · rw [first_pair sel]; exact s.passed
    · have key := congrArg Prod.fst (first_pair sel)
      exact congrArg PrimeCheck.modulus key
  · rw [firstCol,claims read ok trace]; rfl
  · change Sampling.bound f = 2*n-1
    omega

structure Attempt where
  fuel : Nat
  opening : String
  nonce : Bytes
  pin : Bytes
  statement : String
  proof : Bytes

def FalseAccept (p : Plan) (source : String) (m : Mode) (hash : Suite) (files : List Attempt) :=
  ∃ file ∈ files, NativeProjection.verify hash file.fuel source file.opening file.nonce
      file.pin m file.statement file.proof = true ∧
    ∃ inputs, parseInput file.opening = some (.full inputs) ∧ check p inputs = false

-- The relevant verifier replies on the identified data must be present
-- in the two histories. The log fixes the rows at each root declaration.
-- Neither the path equations nor a successful verifier verdict are fields.
def Recorded (source : String) (file : Attempt) (valid : NativeMerkle.Proper hash)
    (log : MerklePrefix.History) (h : History m p) :=
  ∀ (r : WireOpening.Bounded p) (s : Selection) (t : Transcript s.field)
      (len : file.pin.length = 32)
      (sel : First hash file.pin s)
      (read : readChecked hash file.fuel s.passed file.pin file.statement file.proof = some t)
      (link : Linked m r s t),
    parseInput file.opening = some (.full r.inputs) →
    r.planHash = digest hash source → r.nonce = file.nonce →
    hash.b3 r.bytes 32 = file.pin → select hash file.pin = some s →
    NativeMerkle.Logged (passed:=s.passed) valid log t file.pin file.proof ∧
    Logged (root:=⟨file.pin,len⟩) h sel t
      (oracle read link (NativeMerkle.rows s.passed log t file.pin))
      (NativeMerkle.transcript s.passed log t)

theorem extracted {files : List Attempt} {h : History m p} {log : MerklePrefix.History}
    (parsed : TextRecord.decodePlan source = some p)
    (valid : NativeMerkle.Proper hash) (safe : MerklePrefix.Safe log)
    (recorded : ∀ file ∈ files, Recorded source file valid log h)
    (event : FalseAccept p source m hash files) :
    ∃ r : WireOpening.Bounded p, check p r.inputs = false ∧
      (PreparedProjection.Input.full r.inputs).Valid m r ∧ Retry.Accepted h r.inputs r.words := by
  obtain ⟨file,mem,ok,inputs,opened,wrong⟩ := event
  obtain ⟨p',input,r,s,t,decoded,read,planHash,nonce,ready,len,pinned,selected,sel,proof,_,link⟩ :=
    NativeProjection.accepted ok
  obtain rfl := Option.some.inj (decoded.symm.trans parsed)
  obtain rfl := Option.some.inj (read.symm.trans opened)
  have same : inputs = r.inputs := ready.1
  subst inputs
  obtain ⟨calls,logged⟩ :=
    recorded file mem r s t len sel proof link read planHash nonce pinned selected
  exact ⟨r,wrong,ready,from_observation sel proof link ready.2.1 logged
    (NativeMerkle.observed proof valid safe calls)⟩

-- The numeric side condition for the bound is publicly checkable.
-- If it fails, no file passes even the local layout checks.
theorem fits_layout (parsed : TextRecord.decodePlan source = some p)
    (ok : NativeProjection.verify hash fuel source opening nonce pin m statement proof = true) :
    0 < Retry.points (rows m p) := by
  obtain ⟨p',_,_,_,_,decoded,_,_,_,_,_,_,_,_,read,_,link⟩ := NativeProjection.accepted ok
  obtain rfl := Option.some.inj (decoded.symm.trans parsed)
  obtain ⟨_,header,_⟩ := sources (checked_iff.mp read).1
  have hi := (parse_size header).2.1
  rw [link.layout.2.1] at hi
  unfold Retry.points Retry.L rows
  omega

variable {Ω : Type} {tapes : List Ω} {hashes : Ω → Suite}
  {proofs : Ω → List Attempt} {log : Ω → MerklePrefix.History}
  {limits : Retry.Limits} {history : Ω → History m p}

-- First isolate the contribution from safe Merkle histories. The same
-- histories can cover many files, including any chosen after retries.
theorem on_safe_logs (room : 0 < Retry.points (rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (valid : ∀ ω, NativeMerkle.Proper (hashes ω))
    (search : Retry.Search limits tapes history)
    (logged : ∀ ω ∈ tapes, MerklePrefix.Safe (log ω) → ∀ file ∈ proofs ω,
      Recorded source file (valid ω) (log ω) (history ω)) :
    let n := rows m p
    let b := SingleRun.standard (plan m p) n room
    b.N * Distance.count tapes (fun ω =>
      FalseAccept p source m (hashes ω) (proofs ω) ∧ MerklePrefix.Safe (log ω)) ≤
      limits.total b n * tapes.length := by
  cases m with
  | expanded =>
    apply Nat.le_trans _ (Retry.sound room search)
    apply Nat.mul_le_mul_left
    apply Distance.mono
    rintro ω mem ⟨event,safe⟩
    obtain ⟨r,bad,_,seen⟩ := extracted parsed (valid ω) safe (logged ω mem safe) event
    exact ⟨r.inputs,r.words,r.ready,bad,seen⟩
  | residual =>
    apply Nat.le_trans _ (Retry.residual (p:=p) room search)
    apply Nat.mul_le_mul_left
    apply Distance.mono
    rintro ω mem ⟨event,safe⟩
    obtain ⟨r,bad,ready,seen⟩ := extracted parsed (valid ω) safe (logged ω mem safe) event
    exact ⟨⟨r,ready.2.2 rfl,ready.2.1⟩,bad,seen⟩

/-- False full-record acceptance by the executable verifier in either
    layout. Both ideal logs concern the same tapes and hash suites.
    The proof does not assume independent failure events. -/
theorem sound {D R : Nat} (room : 0 < Retry.points (rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (valid : ∀ ω, NativeMerkle.Proper (hashes ω))
    (search : Retry.Search limits tapes history)
    (merkle : MerklePrefix.Run (fun msg ω => NativeMerkle.digest (valid ω) msg)
      log tapes [] D R)
    (logged : ∀ ω ∈ tapes, MerklePrefix.Safe (log ω) → ∀ file ∈ proofs ω,
      Recorded source file (valid ω) (log ω) (history ω)) :
    let n := rows m p
    let b := SingleRun.standard (plan m p) n room
    (2^256 * b.N) * Distance.count tapes (fun ω =>
      FalseAccept p source m (hashes ω) (proofs ω)) ≤
      (2^256 * limits.total b n + b.N * (D*R + 3*(D*(D-1)/2))) * tapes.length := by
  intro n b
  have safe := on_safe_logs room parsed valid search logged
  have unsafeLog := MerklePrefix.bound merkle
  let event := fun ω => FalseAccept p source m (hashes ω) (proofs ω)
  have cover : Distance.count tapes event ≤
      Distance.count tapes (fun ω => event ω ∧ MerklePrefix.Safe (log ω)) +
      Distance.count tapes (fun ω => ¬MerklePrefix.Safe (log ω)) := by
    apply Nat.le_trans _ (Distance.union tapes)
    apply Distance.mono
    intro ω _ yes
    exact (Classical.em (MerklePrefix.Safe (log ω))).imp_left (fun h => ⟨yes,h⟩)
  apply Nat.le_trans (Nat.mul_le_mul_left _ cover)
  rw [Nat.mul_add,Nat.add_mul]
  apply Nat.add_le_add
  · rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ safe
  · rw [Nat.mul_comm (2^256) b.N,Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ unsafeLog

#print axioms eligible
#print axioms pair_eq
#print axioms first_pair
#print axioms claims
#print axioms from_observation
#print axioms extracted
#print axioms fits_layout
#print axioms on_safe_logs
#print axioms sound
end No.NativeRetry
