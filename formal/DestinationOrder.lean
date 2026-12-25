import DestinationPeak
import RecordBytes
import SignedText

/- Permute the existing omitted destination IDs among themselves. Neither
   source input order nor the positions of any literal or supplied value
   move. The inverse is produced alongside the forward map. -/
namespace No.DestinationOrder
open Relabel Record Boundary
open AffineTape (Def)

private def assign : List Nat → List Nat → Array Nat → Array Nat
  | i::is, j::js, a => assign is js (a.setIfInBounds i j)
  | _, _, a => a

private theorem size (xs ys a) : (assign xs ys a).size = a.size := by
  induction xs generalizing ys a with
  | nil => rfl
  | cons i is ih => cases ys <;> simp [assign,ih]

private theorem miss {i xs} (h : i ∉ xs) (ys a) :
    index (assign xs ys a) i = index a i := by
  induction xs generalizing ys a with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at h
    obtain ⟨ne,absent⟩ := h
    cases ys with
    | nil => rfl
    | cons k ks =>
      rw [assign,ih absent]
      simp [index,Ne.symm ne]

private theorem targets {xs ys : List Nat} {a : Array Nat} (different : xs.Nodup)
    (len : xs.length = ys.length) (inside : ∀ i ∈ xs, i < a.size) :
    xs.map (index (assign xs ys a)) = ys := by
  induction xs generalizing ys a with
  | nil => cases ys <;> simp_all
  | cons i is ih =>
    cases ys with
    | nil => contradiction
    | cons j js =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp different
      obtain ⟨here,tail⟩ := List.forall_mem_cons.mp inside
      rw [assign,List.map_cons,miss fresh,ih rest (by simpa using len) (by simpa using tail)]
      simp [index,here]

def vector (n : Nat) (xs ys : List Nat) := assign xs ys (List.range n).toArray

private theorem outside {i xs} (absent : i ∉ xs) (n ys) : index (vector n xs ys) i = i := by
  rw [vector,miss absent]
  by_cases bound : i < n
  · simp [index,bound]
  · simp [index,Nat.le_of_not_gt bound]

private theorem addresses {xs ys : List Nat} {n} (different : xs.Nodup)
    (len : xs.length = ys.length) (inside : ∀ i ∈ xs, i < n) :
    xs.map (index (vector n xs ys)) = ys :=
  targets different len (by simpa using inside)

private theorem undo {xs ys n} (perm : ys.Perm xs) (different : xs.Nodup)
    (inside : ∀ i ∈ xs, i < n) (i : Nat) :
    index (vector n ys xs) (index (vector n xs ys) i) = i := by
  by_cases active : i ∈ xs
  · have eq : xs.map (index (vector n ys xs) ∘ index (vector n xs ys)) = xs.map id := by
      rw [← List.map_map,addresses different perm.length_eq.symm inside,
        addresses (perm.nodup_iff.mpr different) perm.length_eq (fun j h => inside j (perm.subset h))]
      simp
    exact List.map_eq_map_iff.mp eq i active
  rw [outside active,outside (fun h => active (perm.subset h))]

private def op (f : Nat → Nat) (d : Def) : Def := ⟨d.op,f d.x,f d.y,f d.z⟩

private theorem select_eq {f : Nat → Nat} {slots : Array (Option Nat)} {seen next}
    (distinct : ∀ i j, f i = f j → i = j)
    (literal : ∀ i, slots[f i]? = slots[i]?)
    (prior : ∀ i, f i ∈ next ↔ i ∈ seen) (m g) :
    select m slots next (gate f g) = (select m slots seen g).map (op f) := by
  have program : candidate m slots (gate f g) = (candidate m slots g).map (op f) := by
    cases g <;> simp [gate,candidate,fixed,literal,op]
    split <;> simp [op]
  have eq (a b) : f a = f b ↔ a = b := ⟨distinct a b,congrArg f⟩
  unfold select
  rw [program]
  cases candidate m slots g with
  | none => rfl
  | some d =>
    simp [op,guard,literal,prior,eq]
    split <;> rfl

private theorem schedules {f : Nat → Nat} {slots : Array (Option Nat)}
    (distinct : ∀ i j, f i = f j → i = j)
    (literal : ∀ i, slots[f i]? = slots[i]?) (gs : List Gate)
    {seen next : Std.HashSet Nat} (prior : ∀ i, f i ∈ next ↔ i ∈ seen) :
    scan .opening slots (gs.map (gate f)) next = (scan .opening slots gs seen).map (op f) ∧
    keep .affine slots (gs.map (gate f)) next = (keep .affine slots gs seen).map (gate f) := by
  induction gs generalizing seen next with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    have later : ∀ i, f i ∈ next.insertMany (gate f g).reads ↔ i ∈ seen.insertMany g.reads := by
      intro i
      simp [Relabel.reads,prior]
      constructor
      · rintro (h|⟨k,hk,e⟩)
        · exact .inl h
        · exact .inr (distinct k i e ▸ hk)
      · rintro (h|h)
        · exact .inl h
        · exact .inr ⟨i,h,rfl⟩
    obtain ⟨omitted,left⟩ := ih later
    unfold scan at omitted
    unfold keep at left
    constructor
    · simp only [List.map_cons,scan,collectGates,select_eq distinct literal prior]
      cases select .opening slots seen g <;> simp [omitted]
    · simp only [List.map_cons,keep,collectGates,select_eq distinct literal prior]
      cases select .affine slots seen g <;> simp [left]

structure Result where
  plan : Plan
  forward : Array Nat
  inverse : Array Nat

def permute (p : Plan) (ys : List Nat) : Result :=
  let xs := hidden p
  let r := vector p.slots.length xs ys
  let s := vector p.slots.length ys xs
  ⟨{ p with gates := p.gates.map (gate (index r)) },r,s⟩

def order (p : Plan) := permute p (hidden p).mergeSort

private theorem bounded {p : Plan} {i} (mem : i ∈ hidden p) : i < p.slots.length :=
  (List.getElem?_eq_some_iff.mp (private_slot .opening p i mem)).choose

private theorem unmap {f g : Nat → Nat} (left : ∀ i, g (f i) = i) (gs : List Gate) :
    (gs.map (gate f)).map (gate g) = gs := by
  rw [List.map_map]
  refine (List.map_eq_map_iff.mpr ?_).trans (List.map_id _)
  intro h _
  cases h <;> simp [gate,left]

-- Construction is total for any permutation of the destination list.
theorem permuted {p : Plan} {ys} (perm : ys.Perm (hidden p)) :
    let t := permute p ys
    hidden t.plan = ys ∧ valid p t.plan t.forward t.inverse ∧
      valid t.plan p t.inverse t.forward := by
  let t := permute p ys
  let f := index t.forward
  let g := index t.inverse
  have unique : (hidden p).Nodup := (ordered .opening p).nodup
  have inside : ∀ i ∈ hidden p, i < p.slots.length := fun _ h => bounded h
  have placed : (hidden p).map f = ys := addresses unique perm.length_eq.symm inside
  have left : ∀ i, g (f i) = i := undo perm unique inside
  have right : ∀ i, f (g i) = i :=
    undo perm.symm (perm.nodup_iff.mpr unique) (fun _ h => bounded (perm.subset h))
  have free (i) (h : i ∉ hidden p) : f i = i := outside h _ _
  have hit (i) (h : i ∈ hidden p) : f i ∈ hidden p := by
    apply perm.subset
    rw [← placed]
    exact List.mem_map_of_mem h
  have one (i j) (eq : f i = f j) : i = j := by rw [← left i,eq,left]
  have lit (i) : p.slots.toArray[f i]? = p.slots.toArray[i]? := by
    by_cases m : i ∈ hidden p
    · simp [private_slot .opening p _ m,private_slot .opening p _ (hit _ m)]
    · rw [free _ m]
  obtain ⟨defs,keep⟩ := schedules one lit p.gates (seen:=∅) (next:=∅) (by simp)
  have generated : hidden t.plan = ys := by
    change (scan .opening p.slots.toArray (p.gates.map (gate f)) ∅).map Def.z = _
    rw [defs,List.map_map]
    rw [← placed,hidden,List.map_map]
    rfl
  have same : mask p.slots (definitions .opening p) =
      mask t.plan.slots (definitions .opening t.plan) := by
    have mem (i) : i ∈ hidden p ↔ i ∈ hidden t.plan := by rw [generated]; exact perm.mem_iff.symm
    unfold mask
    dsimp only
    change p.slots.mapIdx _ = p.slots.mapIdx _
    congr 1
    funext i a
    simp only [Std.HashSet.contains_ofList,List.contains_iff_mem]
    by_cases h : i ∈ hidden p
    · exact (if_pos h).trans (if_pos ((mem i).mp h)).symm
    · exact (if_neg h).trans (if_neg (fun a => h ((mem i).mpr a))).symm
  have large (i) : f i < p.slots.length ↔ i < p.slots.length := by
    by_cases m : i ∈ hidden p
    · exact iff_of_true (bounded (hit _ m)) (bounded m)
    · rw [free _ m]
  have r : t.forward.size = p.slots.length := by simp [t,permute,vector,size]
  have s : t.inverse.size = p.slots.length := by simp [t,permute,vector,size]
  have mapped : residuals t.plan = (residuals p).map (gate f) := keep
  refine ⟨generated, valid_iff.mpr ⟨⟨rfl,rfl,rfl,mapped,same,r,s⟩,?_⟩,
    valid_iff.mpr ⟨⟨rfl,rfl,(unmap left p.gates).symm,?_,same.symm,s,r⟩,?_⟩⟩
  · intro i hi
    refine ⟨(large i).mpr hi,left i,fun miss => ?_⟩
    rw [generated] at miss
    exact ⟨fun h => miss (perm.symm.subset h),outside miss _ _⟩
  · change residuals p = (residuals t.plan).map (gate g)
    rw [mapped,unmap left]
  · intro i hi
    refine ⟨(large (g i)).mp (by rw [right]; exact hi),right i,fun miss => ?_⟩
    exact ⟨by change i ∉ hidden t.plan; rw [generated]; exact fun h => miss (perm.subset h),
      free i miss⟩

theorem correct (p : Plan) :
    let t := order p
    hidden t.plan = (hidden p).mergeSort ∧ valid p t.plan t.forward t.inverse ∧
      valid t.plan p t.inverse t.forward := permuted (List.mergeSort_perm _ _)

theorem equivalent (p : Plan) (data : List Nat) :
    (∃ xs, accepted p data xs) ↔ ∃ ys, accepted (order p).plan data ys :=
  Relabel.equivalent (Bool.and_eq_true_iff.mpr (correct p).2) data

-- Only generated destinations are permuted. Every original occurrence
-- (including both operands of a square) uses the same address map.
theorem increasing (p : Plan) : (hidden (order p).plan).Pairwise (· < ·) := by
  have unique : (hidden (order p).plan).Nodup := (ordered .opening _).nodup
  have weak : (hidden (order p).plan).Pairwise (· ≤ ·) := by
    rw [(correct p).1]
    simpa using List.sorted_mergeSort (le:=fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) (hidden p)
  exact (weak.and (List.nodup_iff_pairwise_ne.mp unique)).imp
    (fun h => Nat.lt_of_le_of_ne h.1 h.2)

private theorem renamed_scope {p q r s} (ok : valid p q r s = true)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    ∀ g ∈ q.gates, ∀ i ∈ g.reads, i < q.slots.length := by
  obtain ⟨⟨_,slots,gates,_⟩,within⟩ := valid_iff.mp ok
  rw [gates,← slots]
  intro g hit i read
  obtain ⟨g,mem,rfl⟩ := List.mem_map.mp hit
  rw [Relabel.reads] at read
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp read
  exact (within _ (scope g mem j hj)).1

theorem checked {source p} (parsed : TextRecord.decodePlan source = some p) :
    ExactSweep.validate (order p).plan (ExactAllocation.allocate (order p).plan) = true :=
  ExactAllocation.checked_scope (renamed_scope (correct p).2.1 (TextRecord.decoded_scope parsed))

-- The competitor may choose both its naming and its coloring. Read its
-- colors via ordered → original → competing addresses. The resulting
-- placement covers every gate and emission in the ordered schedule.
theorem covers {p q r s c} (rename : valid p q r s = true)
    (safe : ExactSweep.validate q c = true) :
    let t := order p
    FreeList.Spans ExactSweep.Event.writes ExactSweep.Event.reads [] (ExactSweep.events t.plan)
      (c.slot ∘ index r ∘ index t.inverse) c.peak :=
  DestinationPeak.no_wait (increasing p) fun k =>
    DestinationPeak.pull (correct p).2.2
      (DestinationPeak.pull rename (DestinationPeak.fits safe k))

theorem minimum {source p} (parsed : TextRecord.decodePlan source = some p) :
    let t := order p
    let best := ExactAllocation.allocate t.plan
    ExactSweep.validate t.plan best = true ∧
    best.peak ≤ (ExactAllocation.allocate p).peak ∧
    ∀ q r s c, valid p q r s = true → ExactSweep.validate q c = true → best.peak ≤ c.peak := by
  refine ⟨checked parsed,?_,?_⟩
  · exact DestinationPeak.attained (increasing p) (fun k =>
      DestinationPeak.pull (correct p).2.2 (DestinationPeak.fits (ExactAllocation.checked parsed) k))
  · intro q r s c rename safe
    rw [ExactAllocation.peak]
    apply FreeList.lower (covers rename safe)
    rw [List.nil_append,ExactSweep.writes_eq,(ExactSweep.traversal _).1]
    exact (ordered .opening _).nodup

-- Every permutation of the generated IDs is eligible, with all
-- declaration bounds discharged by the original decoded plan.
theorem least_permutation {source p} (parsed : TextRecord.decodePlan source = some p)
    {ys : List Nat} (perm : ys.Perm (hidden p)) :
    let q := (permute p ys).plan
    ExactSweep.validate q (ExactAllocation.allocate q) = true ∧
      (ExactAllocation.allocate (order p).plan).peak ≤ (ExactAllocation.allocate q).peak := by
  have ok := (permuted perm).2.1
  have safe := ExactAllocation.checked_scope (renamed_scope ok (TextRecord.decoded_scope parsed))
  exact ⟨safe,(minimum parsed).2.2 _ _ _ _ ok safe⟩

def restoreCells (p : Plan) (r : Array Nat) (ys : List Nat) :=
  (List.range p.slots.length).map (fun i => values ys (index r i))

private theorem old_addresses {p q r s data ys} (forward : valid p q r s)
    (backward : valid q p s r) (yes : accepted q data ys) :
    accepted p data (restoreCells p r ys) := by
  obtain ⟨xs,ok,same,_⟩ := Relabel.transport backward yes
  have spec := (valid_iff.mp forward).2
  have bind := (prepare_iff.mp ok.choose_spec.2.1).1
  have restored : restoreCells p r ys = xs := by
    apply List.ext_getElem
    · simp [restoreCells,bind.width]
    intro i h hx
    have hi : i < p.slots.length := by simpa [bind.width] using hx
    have eq := same (index r i)
    rw [(spec i hi).2.1] at eq
    simpa [restoreCells,values,hx] using eq.symm
  rwa [restored]

-- The reordered execution consumes the same compact numbers. Read
-- back the original full assignment, preserving rejection as well.
theorem replay {source p} (parsed : TextRecord.decodePlan source = some p) (data) :
    let t := order p
    (ExactSweep.replayExact t.plan (ExactAllocation.allocate t.plan) data).map
      (restoreCells p t.forward) =
      ExactSweep.replayExact p (ExactAllocation.allocate p) data := by
  let t := order p
  have left (ys) : ExactSweep.replayExact t.plan (ExactAllocation.allocate t.plan) data = some ys ↔
      accepted t.plan data ys := ExactSweep.replay_iff (checked parsed)
  have right (xs) : ExactSweep.replayExact p (ExactAllocation.allocate p) data = some xs ↔
      accepted p data xs := ExactSweep.replay_iff (ExactAllocation.checked parsed)
  apply Option.ext
  intro xs
  rw [Option.map_eq_some_iff,right]
  constructor
  · rintro ⟨ys,got,rfl⟩
    exact old_addresses (correct p).2.1 (correct p).2.2 ((left ys).mp got)
  · intro accepted
    obtain ⟨ys,ok,_⟩ := Relabel.transport (correct p).2.1 accepted
    have restored := old_addresses (correct p).2.1 (correct p).2.2 ok
    exact ⟨ys,(left ys).mpr ok,Option.some.inj (((right _).mpr restored).symm.trans
      ((right xs).mpr accepted))⟩

-- The wire format bounds bytes as well as gate counts. Renumbering
-- changes the lengths of decimal IDs, so the new statement must pass
-- its own decoder before relating compact files.
private theorem compact_iff {source p} (parsed : TextRecord.decodePlan source = some p)
    (raw : ByteArray) :
    (RecordLimbs.compactBytes source raw).isSome = true ↔
      ∃ text tokens data, String.fromUTF8? raw = some text ∧ compactFields text = some tokens ∧
        tokens.mapM TextRecord.number = some data ∧ tokens = data.map toString ∧
        ∃ xs, accepted p data xs := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨bytes,got⟩
    obtain ⟨q,text,full,xs,plan,read,tag,decoded,ready,ok,_⟩ :=
      RecordLimbs.compactBytes_iff.mp got
    obtain rfl := Option.some.inj (plan.symm.trans parsed)
    obtain ⟨tokens,fields⟩ := Option.isSome_iff_exists.mp tag
    simp [record,fields,guard,Option.bind_eq_some_iff] at decoded
    obtain ⟨data,values,spell,recovered⟩ := decoded
    exact ⟨text,tokens,data,read,fields,values,spell,xs,full,recovered,ready,ok⟩
  · rintro ⟨text,tokens,data,read,fields,values,spell,xs,full,recovered,ready,ok⟩
    refine ⟨_,RecordLimbs.compactBytes_iff.mpr
      ⟨p,text,full,xs,parsed,read,Option.isSome_iff_exists.mpr ⟨_,fields⟩,?_,ready,ok,rfl⟩⟩
    simp [record,fields,guard,Option.bind_eq_some_iff]
    exact ⟨data,values,spell,recovered⟩

theorem same_opening {source candidate p}
    (parsed : TextRecord.decodePlan source = some p)
    (eligible : TextRecord.decodePlan candidate = some (order p).plan) (raw : ByteArray) :
    (RecordLimbs.compactBytes source raw).isSome =
      (RecordLimbs.compactBytes candidate raw).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [compact_iff parsed,compact_iff eligible]
  simp only [equivalent p]

-- Read the candidate in original address order. Its full vector
-- contains all slots, while the source record omits literal positions.
def unorder (p : Plan) (r : Array Nat) (ys : List Nat) : List Nat :=
  collect p.slots (restoreCells p r ys)

private theorem collected {ws payload xs} (h : Binds ws payload xs) :
    collect ws xs = payload := by induction h <;> simp_all [collect]

theorem restore {p q r s data ys} (forward : valid p q r s)
    (backward : valid q p s r) (yes : accepted q data ys) :
    let full := unorder p r ys
    reconstruct p data = some full ∧ check p full = true := by
  obtain ⟨full,decoded,ready,valid⟩ := old_addresses forward backward yes
  rw [unorder,collected (prepare_iff.mp ready).1]
  exact ⟨decoded,valid⟩

theorem source {d : SignedText.Problem} {data ys}
    (yes : accepted (order d.ring).plan data ys) :
    let full := unorder d.ring (order d.ring).forward ys
    reconstruct d.ring data = some full ∧
      ∃ a, SignedText.recover d full = some a ∧ SignedText.build d a = some full ∧
        SignedText.Statement d.query a := by
  obtain ⟨decoded,checked⟩ := restore (correct d.ring).2.1 (correct d.ring).2.2 yes
  obtain ⟨a,read,made⟩ := SignedText.roundtrip checked
  exact ⟨decoded,a,read,made,(SignedText.build_ok made).1⟩

#print axioms increasing
#print axioms checked
#print axioms covers
#print axioms minimum
#print axioms least_permutation
#print axioms replay
#print axioms same_opening
#print axioms source
#print axioms restore
#print axioms permuted
#print axioms correct
#print axioms equivalent
end No.DestinationOrder
