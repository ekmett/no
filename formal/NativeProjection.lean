import NativeFri
import ResidualRun
import PriorFixation

/- Local linked verification. Pin exactly the expanded opening before
   requesting a candidate in this call. This does not constrain prior
   oracle queries made elsewhere. -/
namespace No.NativeProjection
open Encoding PrimeField NativeFri
open ResidualSweep (Mode)
open PreparedProjection (Input)

def parseInput (text : String) : Option Input := do
  match Boundary.compactFields text with
  | some tokens =>
    let data ← tokens.mapM TextRecord.number
    guard (tokens = data.map toString)
    return .compact data
  | none =>
    let [line] := TextRecord.lines text | failure
    return .full (← TextRecord.decodeValues line)

structure Selection where
  counter : Nat
  k : Nat
  a : Nat
  w : Nat
  passed : PrimeCheck.test k a = some w

abbrev limit : Nat := 100000

def candidate (hash : Suite) (pin : Bytes) (i : Nat) : Option (Nat × Nat) := do
  let digest := hash.shake ("No/projection/254/v1".toUTF8.data.toList ++ (pin ++ little 4 i)) 32
  guard (digest.length = 32)
  return (CandidateMask.key (decode (digest.take 16)),decode (digest.drop 16))

private def search (draw : Nat → Option (Nat × Nat)) : Nat → Nat → Option Selection
  | 0,_ => none
  | fuel+1,i =>
    match draw i with
    | none => none
    | some (k,a) =>
      match h : PrimeCheck.test k a with
      | some w => some ⟨i,k,a,w,h⟩
      | none => search draw fuel (i+1)

def select (hash : Suite) (pin : Bytes) := search (candidate hash pin) limit 0

def First (hash : Suite) (pin : Bytes) (s : Selection) :=
  s.counter < limit ∧ candidate hash pin s.counter = some (s.k,s.a) ∧
  ∀ j < s.counter, ∃ k a, candidate hash pin j = some (k,a) ∧ PrimeCheck.test k a = none

private theorem searched {draw fuel i s} (ok : search draw fuel i = some s) :
    i ≤ s.counter ∧ s.counter < i+fuel ∧ draw s.counter = some (s.k,s.a) ∧
    ∀ j, i ≤ j → j < s.counter → ∃ k a, draw j = some (k,a) ∧ PrimeCheck.test k a = none := by
  induction fuel generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [search] at ok
    split at ok
    · contradiction
    rename_i k a hit
    split at ok
    · cases ok
      exact ⟨Nat.le_refl i,by simp,hit,fun _ _ _ => by simp_all; omega⟩
    · rename_i failed
      obtain ⟨lo,hi,eq,prior⟩ := ih ok
      refine ⟨by omega,by omega,eq,fun j hj lt => ?_⟩
      by_cases same : j = i
      · exact ⟨k,a,same.symm ▸ hit,failed⟩
      · exact prior j (by omega) lt

theorem first {hash pin s} (ok : select hash pin = some s) : First hash pin s := by
  obtain ⟨_,hi,eq,prior⟩ := searched ok
  exact ⟨hi,eq,fun j lt => prior j (Nat.zero_le j) lt⟩

-- A successful scan reads exactly the prefix through its winning
-- counter. Changing the unqueried suffix cannot change the result.
private theorem search_eq {draw other fuel i s}
    (ok : search draw fuel i = some s)
    (same : ∀ j, i ≤ j → j ≤ s.counter → draw j = other j) :
    search other fuel i = some s := by
  induction fuel generalizing i with
  | zero => contradiction
  | succ n ih =>
    have here := same i (Nat.le_refl _) (searched ok).1
    rw [search] at ok ⊢
    rw [← here]
    split at ok
    · contradiction
    split at ok
    · exact ok
    · exact ih ok (fun j lo => same j (by omega))

theorem select_eq {hash alt : Suite} {pin : Bytes} {s : Selection}
    (ok : select hash pin = some s)
    (same : ∀ j ≤ s.counter, candidate hash pin j = candidate alt pin j) :
    select alt pin = some s :=
  search_eq ok fun j _ => same j

def tag (m : Mode) (used : Nat) : Option Nat :=
  match m with
  | .expanded => none
  | .residual => some used

def size (used : Nat) := max 2 used.nextPowerOfTwo

def depth (used : Nat) := (size used).log2 - 1

def Layout (m : Mode) (used : Nat) (h : Public) :=
  h.active = tag m used ∧ h.size = 4*size used ∧ used ≤ size used ∧
    depth used ≤ 127 ∧ size used = 2*2^(depth used)

instance (m used h) : Decidable (Layout m used h) := by unfold Layout; infer_instance

abbrev Selection.field (s : Selection) := checked s.passed

def roots (s : Selection) (used : Nat) :=
  Coset.points (size used) (radix s.passed (depth used)) 1

def link (s : Selection) (m : Mode) (p : Record.Plan) (bytes : Bytes)
    (t : Transcript s.field) : Bool :=
  let used := (ForwardSweep.active m p).length
  decide (Layout m used t.header) && decide (t.outside ^ size used ≠ 1) &&
    let rows := (PreparedProjection.pack m p (encoding s.field).cast bytes).read
    match ForwardSweep.evaluate rows (size used) t.outside ((roots s used).take used) with
    | none => false
    | some f => Extraction.slots.all fun j => decide (f j = t.claimAt j)

def digest (hash : Suite) (source : String) := hash.b3 source.toUTF8.data.toList 32

def pinned (hash : Suite) (pin bytes : Bytes) := decide (hash.b3 bytes 32 = pin)

def run (hash : Suite) (fuel : Nat) (source opening : String) (nonce pin : Bytes)
    (m : Mode) (statement : String) (proof : Bytes) : Option Unit := do
  let p ← TextRecord.decodePlan source
  let input ← parseInput opening
  let d := digest hash source
  guard (d.length = 32 ∧ nonce.length = 32 ∧ pin.length = 32)
  let bytes ← PreparedProjection.preimage m p d nonce (pinned hash pin) input
  let s ← select hash pin
  let t ← readChecked hash fuel s.passed pin statement proof
  guard (link s m p bytes t)

def verify (hash : Suite) (fuel : Nat) (source opening : String) (nonce pin : Bytes)
    (m : Mode) (statement : String) (proof : Bytes) : Bool :=
  (run hash fuel source opening nonce pin m statement proof).isSome

variable {hash : Suite} {fuel : Nat} {source opening statement : String} {nonce pin proof : Bytes}
  {m : Mode} {p : Record.Plan} {s : Selection} {t : Transcript s.field}

structure Linked (m : Mode) (r : WireOpening.Bounded p) (s : Selection)
    (t : Transcript s.field) : Prop where
  layout : Layout m (ForwardSweep.active m p).length t.header
  away : t.outside ^ size (ForwardSweep.active m p).length ≠ 1
  table :
    let used := (ForwardSweep.active m p).length
    let rs := roots s used
    let cast := (encoding s.field).cast
    Extraction.Roots (size used) rs ∧
      ∃ w : Residue s.field → Air.Row (Residue s.field),
        rs.map w = (ForwardSweep.active m p).map (Wiring.gather (cast ∘ Record.values r.words)) ++
          List.replicate (size used - used) (Air.idle 0 0 0) ∧
        t.claimAt = Extraction.expected (size used) rs w t.outside

theorem linked {r : WireOpening.Bounded p} (ok : link s m p r.bytes t = true) :
    Linked m r s t := by
  let used := (ForwardSweep.active m p).length
  let rs := roots s used
  let cast := (encoding s.field).cast
  let rows := (PreparedProjection.pack m p cast r.bytes).read
  simp only [link,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨layout,away⟩,all⟩ := ok
  refine ⟨layout,away,?_⟩
  obtain ⟨_,_,fits,small,width⟩ := layout
  have cert : Extraction.Roots (size used) rs := by
    change Extraction.Roots (size used)
      (Coset.points (size used) (radix s.passed (depth used)) 1)
    rw [width]
    exact Coset.trace_roots (checked_odd s.passed) (checked_radix s.passed small)
  have len : rs.length = size used := cert.length
  have read : rows = (ForwardSweep.active m p).map (Wiring.gather (cast ∘ Record.values r.words)) :=
    PreparedProjection.readback ..
  have count : (rs.take used).length = rows.length := by
    rw [read,List.length_map,List.length_take,len,Nat.min_eq_left fits]
  have splitRoots : Extraction.Roots (size used) (rs.take used ++ rs.drop used) := by
    rwa [List.take_append_drop]
  obtain ⟨w,order⟩ := ForwardSweep.prescribe
    (rows := rows ++ List.replicate (rs.drop used).length (Air.idle 0 0 0))
    splitRoots.distinct (by simp only [List.length_append,List.length_replicate,count])
  have eval := (ForwardSweep.evaluate_eq count splitRoots away w order).1
  rw [List.take_append_drop] at eval order
  refine ⟨cert,w,?_,?_⟩
  · rwa [read,List.length_drop,len] at order
  · change (match ForwardSweep.evaluate rows (size used) t.outside (rs.take used) with
      | none => false
      | some f => Extraction.slots.all fun j => decide (f j = t.claimAt j)) = true at all
    rw [eval] at all
    simp only [List.all_eq_true,decide_eq_true_eq] at all
    exact funext fun j => (all j (by cases j <;> simp [Extraction.slots])).symm

theorem accepted (ok : verify hash fuel source opening nonce pin m statement proof = true) :
    ∃ (p : Record.Plan) (input : Input) (r : WireOpening.Bounded p)
        (s : Selection) (t : Transcript s.field),
      TextRecord.decodePlan source = some p ∧ parseInput opening = some input ∧
      r.planHash = digest hash source ∧ r.nonce = nonce ∧ input.Valid m r ∧
      pin.length = 32 ∧ hash.b3 r.bytes 32 = pin ∧
      select hash pin = some s ∧ First hash pin s ∧
      readChecked hash fuel s.passed pin statement proof = some t ∧
      PreparedProjection.prepare m p r.planHash nonce (pinned hash pin)
        (encoding s.field).cast input =
          some (PreparedProjection.pack m p (encoding s.field).cast r.bytes) ∧
      Linked m r s t := by
  simp [verify,run,Option.isSome_iff_exists,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨p,parsed,input,read,⟨hd,hn,hp⟩,bytes,ready,s,selected,t,checked,matchRows⟩ := ok
  obtain ⟨_,r,planHash,salt,valid,committed,rfl⟩ :=
    (PreparedProjection.preimage_iff parsed hd hn).mp ready
  refine ⟨p,input,r,s,t,parsed,read,planHash,salt,valid,hp,of_decide_eq_true committed,
    selected,first selected,checked,?_,linked matchRows⟩
  rw [planHash,PreparedProjection.prepare,ready]
  rfl

def First.counter {root : PriorFixation.Pin} (h : First hash root.val s) :
    PriorFixation.Counter := ⟨s.counter,Nat.lt_trans h.1 (by decide)⟩

theorem First.request {root : PriorFixation.Pin} (h : First hash root.val s) :
    let bs := hash.shake (PriorFixation.projection root h.counter) 32
    bs.length = 32 ∧ s.k = CandidateMask.key (decode (bs.take 16)) ∧
      s.a = decode (bs.drop 16) := by
  have yes := h.2.1
  simp [candidate,guard,Option.bind_eq_some_iff] at yes
  exact ⟨yes.1,yes.2.1.symm,yes.2.2.symm⟩

-- A transcript of this local check alone cannot rule out earlier requests.
-- The coverage and fixation premises refer to the entire oracle history.
theorem prior {Ω : Type} {oracle : PriorFixation.Query → Ω → PriorFixation.Pin}
    {log tape d c} (game : PriorFixation.Run oracle log tape [] d c)
    {ω} (mem : ω ∈ tape) (fixed : PriorFixation.Fixed (log ω))
    {publicHash root : PriorFixation.Pin} (r : WireOpening.Bounded p)
    (declared : r.planHash = publicHash.val)
    (committed : hash.b3 r.bytes 32 = root.val)
    (same : (oracle (.digest r.bytes) ω).val = hash.b3 r.bytes 32)
    (read : ∃ a, (PriorFixation.Query.digest r.bytes,a) ∈ log ω)
    (choice : First hash root.val s)
    (asked : ∃ a, (PriorFixation.Query.candidate root choice.counter,a) ∈ log ω) :
    ∃ before, PriorFixation.First (log ω) root before ∧
      PriorFixation.recover p publicHash root before = some r :=
  game.disclosed mem fixed r declared read (Subtype.ext (same.trans committed)) ⟨_,asked⟩

def plan (m : Mode) (p : Record.Plan) : Record.Plan :=
  { p with gates := ForwardSweep.chosen m p }

-- The one-run bound still requires the ideal game on this same record.
theorem bound {Ω : Type} {out : Ω → Bool} {tape : List Ω} {r : WireOpening.Bounded p}
    {input : Input} (valid : input.Valid m r) (bad : Record.check p r.inputs = false)
    (read : readChecked hash fuel s.passed pin statement proof = some t)
    (ok : Linked m r s t)
    (game : SingleRun.Run (size (ForwardSweep.active m p).length)
      (ForwardSweep.chosen m p) (Record.values r.words) out limit tape) :
    SingleRun.Bound (size (ForwardSweep.active m p).length) limit
      (SingleRun.divisorCap (plan m p)) out tape := by
  obtain ⟨_,parsed,_⟩ := NativeFri.sources (NativeFri.checked_iff.mp read).1
  have hi := (NativeFri.parse_size parsed).2.1
  rw [ok.layout.2.1] at hi
  have room : 0 < 2^253 - 1 - 5*size (ForwardSweep.active m p).length := by omega
  cases m with
  | expanded => exact SingleRun.uniform r.ready bad room game
  | residual =>
    obtain ⟨a,rfl⟩ : ∃ a : WireOpening.Fixed p, a.toBounded = r := by
      cases input with
      | compact data => exact ⟨r.fixed valid.2,rfl⟩
      | full ys => exact ⟨⟨r,valid.2.2 rfl,valid.2.1⟩,rfl⟩
    exact ResidualRun.fixed a bad room game

theorem table {r : WireOpening.Bounded p}
    (read : readChecked hash fuel s.passed pin statement proof = some t)
    (ok : Linked m r s t) (trace : Residue s.field → Air.Row (Residue s.field)) :
    let used := (ForwardSweep.active m p).length
    let n := size used
    ∃ a : SingleRun.Table (Residue s.field) n s.field.q
        (ForwardSweep.chosen m p) (Record.values r.words),
      a.rs = roots s used ∧ a.pairs = Coset.points (2*n) t.g t.shift ∧ a.t = trace ∧
      t.claimAt = Extraction.expected n a.rs a.w t.outside := by
  intro used n
  obtain ⟨_,length,_,_,width⟩ := ok.layout
  obtain ⟨_,_,rad,cert,nz,away⟩ := NativeFri.domain read
  have count : t.header.size/4 = n := by rw [length]; unfold n used; omega
  rw [count] at rad cert away
  have sizeEq : 2*n = 2^(depth used+2) := by
    unfold n used
    rw [width,Nat.pow_succ,Nat.pow_succ]
    omega
  have domain : Extraction.Domain n
      (Combined.domain (Coset.points (2*n) t.g t.shift)) := by
    have h := Coset.extension (checked_odd s.passed) (k:=depth used)
      (by rw [← sizeEq]; exact cert : t.g^(2^(depth used+2)) = -1) nz
      (by rw [← sizeEq,show 2*(2*n) = 4*n by omega]; exact away)
    rw [← width,← sizeEq] at h
    exact h
  obtain ⟨rs,w,order,claims⟩ := ok.table
  let e := encoding s.field
  let f := fun i => Record.values r.words i % s.field.q
  have same : e.cast ∘ f = e.cast ∘ Record.values r.words :=
    funext fun _ => (e.eq _ _).mpr (Nat.mod_mod _ _)
  refine ⟨⟨e,checked_odd s.passed,f,fun _ _ _ _ => rfl,
    List.replicate (n-used) (Air.idle 0 0 0),roots s used,
    Coset.points (2*n) t.g t.shift,w,trace,?_,?_,rs,Coset.length ..,domain,
    t.header.size.log2-1,?_⟩,rfl,rfl,rfl,claims⟩
  · rw [same,order,ForwardSweep.active,Wiring.layout_agrees]; rfl
  · intro row h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact ⟨rfl,rfl⟩
  · rw [Coset.length,rad]

#print axioms first
#print axioms select_eq
#print axioms accepted
#print axioms First.request
#print axioms prior
#print axioms table
#print axioms bound
end No.NativeProjection
