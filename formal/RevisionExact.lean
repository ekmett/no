import RevisionWords

/- Check exactly the gates that observe a proposed numeric replacement.
   The same reader supplies the integer message in declaration order,
   including declarations with no consumer. -/
namespace No.TapeRevision
open Record RecordLimbs

def word (p : Plan) (n : Nat) (data : Data) (i : Nat) : Option Words :=
  match p.slots[i]? with
  | some (some k) => digits n k
  | some none => data i
  | none => none

def view (p : Plan) (n : Nat) (data : Data) : Values :=
  fun i => ((word p n data i).map value).getD 0

def load (p : Plan) (n : Nat) (data : Data) (i : Nat) :=
  (word p n data i).getD (List.replicate n 0)

def declarations (p : Plan) (n : Nat) (data : Data) :=
  (List.range p.slots.length).map (view p n data)

def full (p : Plan) (n : Nat) (data : Data) :=
  Boundary.collect p.slots (declarations p n data)

-- Supplied and reconstructed words have passed the upstream width
-- check. No gate, hash or proof acceptance is assumed for the proposal.
structure Ready (p : Plan) (n : Nat) (data : Data) : Prop where
  width : p.width = 16*n
  bound : n ≤ 32
  scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length
  resident : ∀ i, i < p.slots.length → ∃ w, word p n data i = some w ∧ Fits n w

variable {p : Plan} {n i : Nat} {data : Data}

theorem reads (p : Plan) (n : Nat) (data : Data) : values (declarations p n data) = view p n data := by
  funext i
  by_cases live : i < p.slots.length
  · simp [values,declarations,List.getElem?_range live]
  · simp [values,declarations,view,word,live]

private theorem bind_collect {ws : Slots} {xs : List Nat} (size : xs.length = ws.length)
    (fixed : ∀ (i k : Nat), ws[i]? = some (some k) → xs[i]? = some k) :
    Binds ws (Boundary.collect ws xs) xs := by
  induction ws generalizing xs with
  | nil => cases xs <;> first | exact .nil | contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have tail := ih (Nat.succ.inj size) (fun i k hit => fixed (i+1) k hit)
      cases w with
      | none => exact .variableSlot tail
      | some k =>
        have same : x = k := Option.some.inj (fixed 0 k rfl)
        subst x
        exact .constant tail

theorem Ready.digits_at (ok : Ready p n data) (inside : i < p.slots.length) :
    digits n (view p n data i) = word p n data i := by
  obtain ⟨w,hit,fit⟩ := ok.resident i inside
  simp only [view,hit,Option.map_some,Option.getD_some]
  exact digits_iff.mpr ⟨fit,rfl⟩

theorem Ready.loaded (ok : Ready p n data) (i) :
    digits n (view p n data i) = some (load p n data i) := by
  by_cases inside : i < p.slots.length
  · obtain ⟨w,hit,_⟩ := ok.resident i inside
    rw [ok.digits_at inside,load,hit]
    rfl
  · have absent := List.getElem?_eq_none (Nat.le_of_not_gt inside)
    simp [view,word,load,absent,digits_zero]

theorem Ready.gate (ok : Ready p n data) (g : Gate) :
    checkGate (load p n data) g = test (view p n data) g := by
  rw [gate_eq ok.bound (fun j => (digits_iff.mp (ok.loaded j)).1)]
  exact congrArg (fun v => test v g) (funext fun j => (digits_iff.mp (ok.loaded j)).2)

theorem Ready.prepare (ok : Ready p n data) :
    Record.prepare p (full p n data) = some (declarations p n data) := by
  have size : (declarations p n data).length = p.slots.length := by simp [declarations]
  refine prepare_iff.mpr ⟨bind_collect size ?_,?_,by rw [size]; exact ok.scope⟩
  · intro i k fixed
    have inside := (List.getElem?_eq_some_iff.mp fixed).choose
    obtain ⟨w,hit,_⟩ := ok.resident i inside
    have digit : digits n k = some w := by simpa [word,fixed] using hit
    simp [declarations,List.getElem?_range inside,view,hit,(digits_iff.mp digit).2]
  · intro x hx
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,hit,_⟩ := ok.resident i (List.mem_range.mp mem)
    rw [ok.width,Nat.pow_mul]
    exact digits_some.mp (Option.isSome_iff_exists.mpr ⟨w,(ok.digits_at (List.mem_range.mp mem)).trans hit⟩)

def body (p : Plan) (n : Nat) (data : Data) : Encoding.Bytes :=
  (List.range p.slots.length).flatMap fun i => emit ((word p n data i).getD [])

theorem Ready.body (ok : Ready p n data) :
    TapeRevision.body p n data = Encoding.cells n (declarations p n data) := by
  simp only [TapeRevision.body,Encoding.cells,declarations,List.flatMap_map]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  obtain ⟨w,hit,fit⟩ := ok.resident i (List.mem_range.mp hi)
  simp [view,hit,emit_eq fit]

-- Even a declaration omitted from every gate is included in this
-- byte equality. No injectivity of a digest is needed.
theorem body_iff {x y : Data} (left : Ready p n x) (right : Ready p n y) :
    body p n x = body p n y ↔ ∀ i < p.slots.length, word p n x i = word p n y i := by
  constructor
  · intro equal i inside
    rw [left.body,right.body] at equal
    have same := Encoding.cells_injective (by simp [declarations])
      (by rw [←left.width]; exact (prepare_iff.mp left.prepare).2.1)
      (by rw [←right.width]; exact (prepare_iff.mp right.prepare).2.1) equal
    rw [←left.digits_at inside,←right.digits_at inside,←reads,←reads,same]
  · intro same
    unfold body
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    rw [same i (List.mem_range.mp hi)]

abbrev Prior := Option Bank

def baseOf (prior : Prior) : Bank := prior.getD (fun _ => none)

def stage (p : Plan) (prior : Prior) (xs : Edits) :=
  edits p.slots.length (baseOf prior) xs

def proposed (p : Plan) (prior : Prior) (xs : Edits) :=
  borrow (baseOf prior) (stage p prior xs)

def skips (p : Plan) (prior : Prior) (xs : Edits) (g : Gate) :=
  (prior.isSome && p.slots.contains none) && g.reads.all fun i => ((stage p prior xs).read i).isNone

def recheck (p : Plan) (n : Nat) (prior : Prior) (xs : Edits) :=
  p.gates.all fun g => skips p prior xs g || checkGate (load p n (proposed p prior xs)) g

variable {prior : Prior} {xs : Edits}

-- Compact replay may stage further writes after a gate was checked.
-- The opening scheduler only permits fresh destinations, so neither
-- a read nor the decision to reuse this gate can change afterwards.
theorem prefix_reads {later : Edits} {seen : Std.HashSet Nat} {rest : List Gate} {g : Gate}
    (ok : Valid p.slots.length (later ++ xs))
    (past : ∀ j ∈ g.reads, j ∈ seen)
    (future : ∀ a ∈ later, a.1 ∈
      (Boundary.scan .opening p.slots.toArray rest seen).map AffineTape.Def.z) :
    skips p prior (later ++ xs) g = skips p prior xs g ∧
    ∀ j ∈ g.reads, word p n (proposed p prior (later ++ xs)) j =
      word p n (proposed p prior xs) j := by
  have small : Valid p.slots.length xs :=
    ⟨ok.fits,fun _ h => ok.inside _ (by rw [List.map_append]; exact List.mem_append_right _ h),
      (List.nodup_append.mp (List.map_append ▸ ok.unique)).2.1⟩
  have same (j) (read : j ∈ g.reads) :
      (stage p prior (later ++ xs)).read j = (stage p prior xs).read j := by
    have miss : later.lookup j = none := by
      apply List.lookup_eq_none_iff.mpr
      intro a mem
      obtain ⟨d,chosen,key⟩ := List.mem_map.mp (future a mem)
      apply bne_iff_ne.mpr
      intro eq
      exact Boundary.fresh chosen ((key.trans eq.symm).symm ▸ past j read)
    rw [stage,stage,ok.lookup,small.lookup,List.lookup_append,miss]
    rfl
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [skips,Bool.and_eq_true,List.all_eq_true]
    exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun h => by rw [same j h]
  · intro j read
    simp only [word,proposed,borrow,same j read]

theorem stable {g : Gate} (same : skips p prior xs g) :
    ∀ j ∈ g.reads, view p n (contents (baseOf prior)) j = view p n (proposed p prior xs) j := by
  intro j read
  have miss := List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).2 j read
  have untouched : proposed p prior xs j = contents (baseOf prior) j := by
    simp [proposed,borrow,Option.isNone_iff_eq_none.mp miss]
  simp only [view,word,untouched]

theorem recheck_iff (old : ∀ b, prior = some b → Accept p.gates (view p n (contents b)))
    (ready : Ready p n (proposed p prior xs)) :
    recheck p n prior xs = true ↔ check p (full p n (proposed p prior xs)) = true := by
  simp only [recheck,ready.gate,check,ready.prepare,reads,List.all_eq_true,Bool.or_eq_true,test_iff]
  refine ⟨?_,fun ok g mem => .inr (ok g mem)⟩
  intro verified
  cases prior with
  | none => exact fun g mem => (verified g mem).resolve_left (by simp [skips])
  | some b =>
    apply incremental (old b rfl) (fun g => skips p (some b) xs g)
    · exact fun _ _ same => stable (n:=n) same
    · exact fun g mem miss => (verified g mem).resolve_left miss

-- The final check can inspect every byte and the exact values in
-- a fresh field. No pending edit survives either failure.
def commit (p : Plan) (n : Nat) (prior : Prior) (xs : Edits)
    (verify : Encoding.Bytes → Values → Bool) : Prior :=
  let data := proposed p prior xs
  if recheck p n prior xs && verify (body p n data) (view p n data)
  then some (publish p.slots.length (baseOf prior) xs)
  else prior

theorem commit_eq (old : ∀ b, prior = some b → Accept p.gates (view p n (contents b)))
    (ok : Valid p.slots.length xs) (ready : Ready p n (proposed p prior xs))
    (verify : Encoding.Bytes → Values → Bool) :
    let nextBank := next (baseOf prior) xs
    let data := contents nextBank
    let words := declarations p n data
    commit p n prior xs verify =
      if check p (full p n data) && verify (Encoding.cells n words) (values words)
      then some nextBank else prior := by
  have exactCheck := Bool.eq_iff_iff.mpr (recheck_iff old ready)
  have read : proposed p prior xs = contents (next (baseOf prior) xs) := ok.borrow _
  simp only [commit,exactCheck,ready.body,ok.publish,reads]
  rw [read]

#print axioms Ready.prepare
#print axioms Ready.body
#print axioms body_iff
#print axioms prefix_reads
#print axioms stable
#print axioms recheck_iff
#print axioms commit_eq
end No.TapeRevision
