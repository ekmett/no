import RevisionTape
import RevisionWarm

/- Stage private words by declaration ID. The slot numbers of the
   immutable prior and of the sparse proposal are independent. -/
namespace No.TapeRevision
open Record RecordLimbs

abbrev Snapshot := Option Edits

def packed (p : Plan) (h : Snapshot) := Index.build p.slots.length (h.getD [])

def history (p : Plan) (h : Snapshot) : Prior :=
  h.map fun xs => (Index.build p.slots.length xs).read

-- Empty tokens are computed outputs. Preserve the supplied spelling
-- of a previous value if recomputation leaves its digits unchanged.
def pending (old : Bank) (xs : Edits) :=
  xs.filter fun e => changed old e || !e.2.token.isEmpty

def proposal (p : Plan) (h : Snapshot) (xs : Edits) :=
  stage p (history p h) (pending (packed p h).read xs)

inductive Source where
  | literal
  | retained (slot : Nat)
  | replacement (slot : Nat)
  deriving DecidableEq, Repr

def sourceAt (p : Plan) (prior sparse : Nat → Nat) (i : Nat) : Option Source :=
  match p.slots[i]? with
  | some (some _) => some .literal
  | some none =>
    if sparse i ≠ 65535 then some (.replacement (sparse i))
    else if prior i ≠ 65535 then some (.retained (prior i))
    else none
  | none => none

def location (p : Plan) (prior sparse : Index Word) := sourceAt p prior.slot sparse.slot

def physical (n : Nat) (prior sparse : Index Word) : Data :=
  fun i => (block n sparse i).orElse (fun _ => block n prior i)

def written (p : Plan) (h : Snapshot) (xs : Edits) :=
  match h with
  | none => xs
  | some prior => refreshed p.slots.length prior (pending (packed p h).read xs)

def advance (p : Plan) (n : Nat) (h : Snapshot) (xs : Edits)
    (verify : Encoding.Bytes → Values → Bool) :=
  let batch := pending (packed p h).read xs
  let data := physical n (packed p h) (proposal p h xs)
  if recheck p n (history p h) batch && verify (body p n data) (view p n data)
  then some (written p h xs) else h

-- Numerical words and optional spellings describe different lanes.
-- Keep the prior word (including any earlier spelling) precisely
-- when a generated result was already present with those digits.
def requested (old : Bank) (xs : Edits) : Bank := fun i =>
  match xs.lookup i with
  | none => old i
  | some w =>
    if contents old i = some w.digits ∧ w.token.isEmpty then old i else some w

def fetchAt (p : Plan) (n i : Nat) (prior sparse : Array UInt64) : Source → Option Words
  | .literal => p.slots[i]?.join.bind (digits n)
  | .retained j => some (Scratch.slice n prior j)
  | .replacement j => some (Scratch.slice n sparse j)

def fetch (p : Plan) (n i : Nat) (prior sparse : Index Word) :=
  fetchAt p n i (arena prior) (arena sparse)

-- The address observed by the differential driver is the very
-- address supplying the declaration bytes and both tape sweeps.
theorem located (p n i prior sparse) :
    (location p prior sparse i).bind (fetch p n i prior sparse) =
      word p n (physical n prior sparse) i := by
  simp only [location,sourceAt,word,physical,block]
  cases h : p.slots[i]? with
  | none => rfl
  | some item =>
    cases item with
    | some c => simp [fetch,fetchAt,h]
    | none =>
      by_cases new : sparse.slot i = 65535 <;> by_cases old : prior.slot i = 65535 <;>
        simp [fetch,fetchAt,new,old]

structure Prepared (p : Plan) (n : Nat) (h : Snapshot) (xs : Edits) : Prop where
  valid : Valid p.slots.length xs
  sized : Uniform n xs
  prior : ∀ old, h = some old →
    Valid p.slots.length old ∧ Uniform n old ∧ xs.map Prod.fst ⊆ old.map Prod.fst

private theorem subset {width n} {xs : Edits} (ok : Valid width xs)
    (sizes : Uniform n xs) (keep : Nat × Word → Bool) :
    Valid width (xs.filter keep) ∧ Uniform n (xs.filter keep) ∧
      (xs.filter keep).map Prod.fst ⊆ xs.map Prod.fst := by
  have sub : ((xs.filter keep).map Prod.fst).Sublist (xs.map Prod.fst) :=
    List.filter_sublist.map _
  exact ⟨⟨ok.fits,fun _ h => ok.inside _ (sub.subset h),ok.unique.sublist sub⟩,
    fun _ h => sizes _ (List.mem_filter.mp h).1,sub.subset⟩

variable {p : Plan} {n : Nat} {h : Snapshot} {xs : Edits}

private theorem original (p h) : baseOf (history p h) = (packed p h).read := by
  cases h with
  | none =>
    funext i
    simp [baseOf,history,packed,Index.build,Index.read]
  | some => rfl

theorem effective {width old} (ok : Valid width xs) :
    next old (pending old xs) = requested old xs := by
  funext i
  rw [next,pending,filtered ok.unique,requested]
  cases entry : xs.lookup i with
  | none => rfl
  | some w =>
    by_cases same : contents old i = some w.digits <;> cases spell : w.token.isEmpty <;>
      simp [changed,same,spell,Option.filter]

theorem numeric (p h xs) :
    proposal p h xs = edits p.slots.length (packed p h).read xs := by
  rw [proposal,stage,original,edits,edits,pending,List.filter_filter]
  apply congrArg _
  apply List.filter_congr
  intro e _
  cases changed (packed p h).read e <;> simp

theorem Prepared.proposed (ok : Prepared p n h xs) :
    physical n (packed p h) (proposal p h xs) =
      TapeRevision.proposed p (history p h) (pending (packed p h).read xs) := by
  have prior : Valid p.slots.length (h.getD []) ∧ Uniform n (h.getD []) := by
    cases h with
    | none => exact ⟨⟨ok.valid.fits,by simp,by simp⟩,by simp [Uniform]⟩
    | some old => exact ⟨(ok.prior old rfl).1,(ok.prior old rfl).2.1⟩
  obtain ⟨live,fit,_⟩ := subset ok.valid ok.sized (changed (packed p h).read)
  funext i
  rw [physical,TapeRevision.proposed,borrow,← proposal,original,numeric]
  rw [edits,live.block fit]
  exact congrArg (fun z => (contents _ i).orElse (fun _ => z))
    (prior.1.block prior.2 i)

-- Gate reads index the sparse word directly. Flattening it after
-- every append would repeatedly copy the growing limb array.
theorem Prepared.read_overlay (ok : Prepared p n h xs) :
    borrow (packed p h).read (proposal p h xs) =
      physical n (packed p h) (proposal p h xs) := by
  rw [ok.proposed,TapeRevision.proposed,← proposal,original]

-- Cold publication adopts the staging order. Warm publication scatters
-- back to the prior slots, even if the proposal order is unrelated.
theorem Prepared.installed (ok : Prepared p n h xs) :
    let dst := Index.build p.slots.length (written p h xs)
    dst.slots = (if h.isSome then packed p h else proposal p h xs).slots ∧
      dst.read = requested (packed p h).read xs ∧
      ∀ i, block n dst i = physical n (packed p h) (proposal p h xs) i := by
  intro dst
  rw [← effective ok.valid]
  cases h with
  | some old =>
    obtain ⟨prior,fit,all⟩ := ok.prior old rfl
    obtain ⟨valid,sized,sub⟩ := subset ok.valid ok.sized
      (fun e => changed (packed p (some old)).read e || !e.2.token.isEmpty)
    exact warm prior valid fit sized (List.Subset.trans sub all)
  | none =>
    have empty : (packed p none).read = fun _ => none := (original p none).symm
    have yes (a) : changed (packed p none).read a = true := by simp [changed,empty,contents]
    have keep : pending (packed p none).read xs = xs := by
      apply List.filter_eq_self.mpr
      intro e _
      simp [yes]
    have stage : proposal p none xs = dst := by
      rw [numeric,edits,List.filter_eq_self.mpr (fun e _ => yes e)]
      rfl
    rw [stage,keep]
    refine ⟨rfl,?_,?_⟩
    · funext i
      change (Index.build p.slots.length xs).read i = _
      rw [Index.read_build ok.valid.fits ok.valid.inside ok.valid.unique,next,empty]
      simp
    · intro i
      have missing : block n (packed p none) i = none := by
        simp [block,packed,Index.build,Index.slot]; rfl
      simp [physical,missing]

theorem Prepared.batch (ok : Prepared p n h xs) :
    Valid p.slots.length (pending (packed p h).read xs) ∧
    Uniform n (pending (packed p h).read xs) := by
  obtain ⟨a,b,_⟩ := subset ok.valid ok.sized
    (fun e => changed (packed p h).read e || !e.2.token.isEmpty)
  exact ⟨a,b⟩

theorem Prepared.data (ok : Prepared p n h xs) :
    physical n (packed p h) (proposal p h xs) = contents (requested (packed p h).read xs) := by
  rw [ok.proposed,TapeRevision.proposed,stage,original,← effective ok.valid]
  exact ok.batch.1.borrow _

theorem Prepared.unmodified (ok : Prepared p n h xs) (i : Nat) :
    (proposal p h xs).slot i = 65535 ↔
      contents (packed p h).read i = contents (requested (packed p h).read xs) i := by
  rw [proposal,stage,original,← effective ok.valid]
  obtain ⟨fresh,_,_⟩ := subset ok.batch.1 ok.batch.2 (changed (packed p h).read)
  exact (Index.absent_iff fresh.fits fresh.inside fresh.unique i).trans
    (ok.batch.1.overlay (packed p h).read i).2.2

def accepted (p : Plan) (n : Nat) (data : Data) (verify : Encoding.Bytes → Values → Bool) :=
  let xs := declarations p n data
  check p (full p n data) && verify (Encoding.cells n xs) (values xs)

-- Only this branch publishes. Returning the prior snapshot preserves
-- its slots, numeric words and spellings together on either failure.
theorem Prepared.atomic (ok : Prepared p n h xs)
    (old : ∀ b, history p h = some b → Accept p.gates (view p n (contents b)))
    (ready : Ready p n (physical n (packed p h) (proposal p h xs)))
    (verify : Encoding.Bytes → Values → Bool) :
    let data := contents (requested (packed p h).read xs)
    let post := advance p n h xs verify
    post = (if accepted p n data verify then some (written p h xs) else h) ∧
    history p post = commit p n (history p h) (pending (packed p h).read xs) verify := by
  rw [ok.proposed] at ready
  have gate := Bool.eq_iff_iff.mpr (recheck_iff old ready)
  have agree := ok.proposed.symm.trans ok.data
  have publish : advance p n h xs verify = if accepted p n (contents (requested
      (packed p h).read xs)) verify then some (written p h xs) else h := by
    simp only [advance,accepted,ok.proposed,gate,ready.body,reads,← agree]
  refine ⟨publish,?_⟩
  dsimp only
  rw [commit_eq old ok.batch.1 ready,original,effective ok.valid,publish]
  unfold accepted
  dsimp only
  split
  · exact congrArg some ok.installed.2.1
  · rfl

open AffineTape Wiring ResidualSweep SlotSweep

theorem bridge {F : Type} [Lean.Grind.Field F] (ok : Prepared p n h xs)
    (old : ∀ b, history p h = some b → Accept p.gates (view p n (contents b)))
    (ready : Ready p n (physical n (packed p h) (proposal p h xs)))
    (verify : Encoding.Bytes → Values → Bool) :
    let prior := packed p h
    let sparse := proposal p h xs
    let staged := physical n prior sparse
    let target := requested prior.read xs
    let data := contents target
    let words := declarations p n data
    let post := advance p n h xs verify
    (∀ i, (location p prior sparse i).bind (fetch p n i prior sparse) = word p n data i ∧
      (sparse.slot i = 65535 ↔ contents prior.read i = data i)) ∧
    body p n staged = Encoding.cells n words ∧
    (∃ table, Inputs.build .affine n p (Inputs.buffer .affine p words) = some table ∧
      ∀ (cast : Words → F) c mode j,
        let a := cast ∘ load p n staged
        let b := cast ∘ table.read
        forward p c mode j a = forward p c mode j b ∧
        ∀ ws, reverse p c mode j ws a = reverse p c mode j ws b) ∧
    (if accepted p n data verify then
      (packed p post).slots = (if h.isSome then prior else sparse).slots ∧
      (packed p post).read = target ∧
      ∀ i, block n (packed p post) i = data i
    else post = h) := by
  intro prior sparse staged target data words post
  have same : staged = data := ok.data
  refine ⟨?_,?_,?_,?_⟩
  · exact fun i => ⟨(located ..).trans (congrArg (fun r => word p n r i) same),ok.unmodified i⟩
  · exact ready.body.trans (congrArg (fun r => Encoding.cells n (declarations p n r)) same)
  · have law := borrowed (F:=F) ready
    change Ready p n staged at ready
    unfold words
    rw [← same]
    exact law
  · have publish := (ok.atomic old ready verify).1
    change post = (if accepted p n data verify then some (written p h xs) else h) at publish
    rw [publish]
    split
    · obtain ⟨slots,bank,each⟩ := ok.installed
      exact ⟨slots,bank,fun i => (each i).trans (congrFun same i)⟩
    · rfl

#print axioms located
#print axioms effective
#print axioms numeric
#print axioms Prepared.proposed
#print axioms Prepared.installed
#print axioms Prepared.atomic
#print axioms bridge
end No.TapeRevision
