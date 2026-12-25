import RevisionState
import RevisionText

/- Read every supplied private declaration once, in declaration order.
   Each omitted destination is added later at its defining gate. The
   edit list is newest first, as in Index.build. -/
namespace No.TapeRevision
open Record RecordLimbs AffineTape

def supplied (slots : Slots) :=
  (slots.zipIdx.filter fun pair => pair.1.isNone).map Prod.snd

private def token (n : Nat) (entry : Nat × String) : Option (Nat × Word) := do
  return (entry.1, ⟨entry.2, ← RecordLimbs.parse n entry.2⟩)

private def collectWords (p : Plan) (ds : List Def) (fields : List String)
    (readToken : Nat × String → Option (Nat × Word)) : Option Edits := do
  let ids := supplied (Boundary.mask p.slots ds)
  guard (fields.length = ids.length)
  return (← (ids.zip fields).mapM readToken).reverse

def beginBatch (p : Plan) (n : Nat) (ds : List Def) (fields : List String) :=
  collectWords p ds fields (token n)

-- A token hit supplies the word from this declaration, including
-- its original spelling. Generated words have no reusable spelling.
def matchingToken (old : Option Word) (t : String) :=
  old.filter fun w => t != "" && t == w.token

def cachedToken (before : Bank) (e : Nat × String) := matchingToken (before e.1) e.2

def decodeAt (old : Option Word) (n : Nat) (e : Nat × String) :=
  match matchingToken old e.2 with
  | none => token n e
  | some w => some (e.1,w)

def decodeToken (before : Bank) (n : Nat) (e : Nat × String) := decodeAt (before e.1) n e

theorem decodeToken_id {before n i t word} (read : decodeToken before n (i,t) = some word) :
    word.1 = i := by
  unfold decodeToken decodeAt at read
  split at read
  · obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp read
    cases same
    rfl
  · cases read
    rfl

def cachedBatch (p : Plan) (n : Nat) (before : Bank) (ds : List Def) (fields : List String) :=
  collectWords p ds fields (decodeToken before n)

private theorem Session.decode_eq {p n h} (prior : Session p n h) :
    decodeToken (packed p h).read n = token n := by
  funext e
  unfold decodeToken decodeAt
  split
  · rfl
  · next w hit =>
    obtain ⟨seen,agree⟩ := Option.filter_eq_some_iff.mp hit
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at agree
    have got := (prior.retained seen).2 (agree.2 ▸ agree.1)
    simp [token,agree.2,got]

theorem Session.cached_eq {p n h} (prior : Session p n h) (ds fields) :
    cachedBatch p n (packed p h).read ds fields = beginBatch p n ds fields := by
  rw [cachedBatch,prior.decode_eq]
  rfl

-- The unbuilt destinations are exactly the absent private words.
structure Building (p : Plan) (n : Nat) (ds : List Def) (xs : Edits) : Prop where
  valid : Valid p.slots.length xs
  coverage : ∀ i, i ∈ xs.map Prod.fst ↔ p.slots[i]? = some none ∧ i ∉ ds.map Def.z
  checked : ∀ e ∈ xs, Checked n e.2

variable {p : Plan} {n i : Nat} {ds : List Def} {xs : Edits}

private theorem supplied_once (slots : Slots) : (supplied slots).Nodup := by
  have nd : (slots.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  exact nd.sublist (List.filter_sublist.map _)

private theorem supplied_iff {ws : Slots} :
    i ∈ supplied ws ↔ ws[i]? = some none := by
  simp only [supplied,List.mem_map,List.mem_filter,List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨s,j⟩,⟨slot,no⟩,rfl⟩
    exact slot.trans (congrArg some (Option.isNone_iff_eq_none.mp no))
  · intro h
    exact ⟨(none,i),⟨h,rfl⟩,rfl⟩

-- Count every private declaration, including slots that a compact
-- record leaves to defining gates. Public literals have a separate bank.
def privateCount (p : Plan) := p.slots.length - (p.slots.filterMap id).length

theorem Valid.private_count (ok : Valid p.slots.length xs)
    (only : ∀ i ∈ xs.map Prod.fst, p.slots[i]? = some none) : xs.length ≤ privateCount p := by
  let ids := xs.map Prod.fst
  let all := supplied p.slots
  let used := all.filter (fun i => ids.contains i)
  have same : ids.Perm used := by
    apply List.perm_iff_count.mpr
    have unique : used.Nodup := (supplied_once p.slots).filter _
    intro i
    have distinct : ids.Nodup := ok.unique
    rw [distinct.count,unique.count]
    by_cases hit : i ∈ ids
    · have mem : i ∈ all := supplied_iff.mpr (only i hit)
      simp [used,hit,mem]
    · simp [used,hit]
  have split (ws : Slots) (atId : Nat) :
      ((ws.zipIdx atId).filter fun pair => pair.1.isNone).length +
        (ws.filterMap id).length = ws.length := by
    induction ws generalizing atId with
    | nil => simp
    | cons w ws ih =>
      specialize ih (atId + 1)
      cases w <;> simp [List.zipIdx_cons] <;> omega
  have len : all.length = privateCount p := by
    simp only [all,supplied,List.length_map,privateCount]
    have total := split p.slots 0
    omega
  rw [← len, ← List.length_map (as:=xs) Prod.fst, same.length_eq]
  exact List.length_filter_le ..

private theorem mask_iff {ws : Slots} :
    (Boundary.mask ws ds)[i]? = some none ↔ ws[i]? = some none ∧ i ∉ ds.map Def.z := by
  rw [Boundary.mask,List.getElem?_mapIdx]
  cases h : ws[i]? <;>
    by_cases mem : i ∈ ds.map Def.z <;> simp [mem]

def origin (e : Nat × Word) := (e.1,e.2.token)

private theorem parsed {entries : List (Nat × String)}
    (ok : entries.mapM (token n) = some xs) :
    xs.map origin = entries ∧ ∀ e ∈ xs, Checked n e.2 ∧ e.2.token ≠ "" := by
  induction entries generalizing xs with
  | nil => simp at ok; subst xs; simp
  | cons pair entries ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨head,read,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,found,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨v,got,eq⟩ := Option.bind_eq_some_iff.mp read
    cases eq
    obtain ⟨keys,checked⟩ := ih found
    have fit : Fits n v := by
      rw [parse_eq] at got
      obtain ⟨_,_,encoded⟩ := Option.bind_eq_some_iff.mp got
      exact (digits_iff.mp encoded).1
    have sent : pair.2 ≠ "" := by
      intro bad
      rw [bad] at got
      contradiction
    exact ⟨by rw [List.map_cons,keys]; rfl,List.forall_mem_cons.mpr
      ⟨⟨⟨fit,fun _ => got⟩,sent⟩,checked⟩⟩

theorem Session.decoded_labels {h : Snapshot} {entries : List (Nat × String)}
    (prior : Session p n h) (read : entries.mapM (decodeToken (packed p h).read n) = some xs) :
    xs.map origin = entries := by
  rw [prior.decode_eq] at read
  exact (parsed read).1

-- The streaming reader can have supplied a proper prefix when a
-- later token is malformed or absent. Clip at the end of either list.
def suppliedPrefix (p : Plan) (n : Nat) (before : Bank) (ds : List Def)
    (fields : List String) (k : Nat) := do
  let ids := supplied (Boundary.mask p.slots ds)
  return (← ((ids.zip fields).take k).mapM (decodeToken before n)).reverse

theorem supplied_complete (p n before ds fields xs)
    (read : cachedBatch p n before ds fields = some xs) :
    suppliedPrefix p n before ds fields fields.length = some xs := by
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp read
  unfold suppliedPrefix
  dsimp only
  rw [List.take_of_length_le (by simp [Nat.min_le_right])]
  exact done

private theorem zip_ids (ids : List Nat) (fields : List String) :
    ((ids.zip fields).map Prod.fst).Sublist ids := by
  induction ids generalizing fields with
  | nil => simp
  | cons i ids ih =>
    cases fields with
    | nil => simp
    | cons f fields => exact (ih fields).cons₂ i

theorem Session.supplied_prefix {h : Snapshot} {fields : List String} {k : Nat}
    (prior : Session p n h) (width : p.slots.length < 65535)
    (read : suppliedPrefix p n (packed p h).read ds fields k = some xs) :
    Valid p.slots.length xs ∧ (∀ e ∈ xs, Checked n e.2) ∧
      (∀ i ∈ xs.map Prod.fst, p.slots[i]? = some none) := by
  rw [suppliedPrefix,prior.decode_eq] at read
  obtain ⟨es,decoded,done⟩ := Option.bind_eq_some_iff.mp read
  cases done
  obtain ⟨labels,typed⟩ := parsed decoded
  have keys := congrArg (List.map Prod.fst) labels
  rw [List.map_map,List.map_take] at keys
  let ids := supplied (Boundary.mask p.slots ds)
  have sub : (es.map Prod.fst).Sublist ids :=
    keys.symm ▸ (List.take_sublist k _).trans (zip_ids ids fields)
  have only (i) (hit : i ∈ es.reverse.map Prod.fst) : p.slots[i]? = some none := by
    rw [List.map_reverse,List.mem_reverse] at hit
    exact (mask_iff.mp (supplied_iff.mp (sub.subset hit))).1
  refine ⟨⟨width,?_,?_⟩,fun e hit => (typed e (List.mem_reverse.mp hit)).1,only⟩
  · exact fun i hit => (List.getElem?_eq_some_iff.mp (only i hit)).choose
  · rw [List.map_reverse]
    exact ((supplied_once _).sublist sub).perm (List.reverse_perm _).symm

theorem initial {fields : List String} (width : p.slots.length < 65535)
    (ok : beginBatch p n ds fields = some xs) : Building p n ds xs := by
  obtain ⟨_,len,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨es,read,done⟩ := Option.bind_eq_some_iff.mp tail
  cases done
  obtain ⟨labels,checked⟩ := parsed read
  have keys := congrArg (List.map Prod.fst) labels
  rw [List.map_map] at keys
  change es.map Prod.fst = _ at keys
  simp [guard] at len
  have shape : (es.reverse.map Prod.fst) = (supplied (Boundary.mask p.slots ds)).reverse := by
    rw [List.map_reverse,keys,List.map_fst_zip (by omega)]
  have coverage (j) : j ∈ es.reverse.map Prod.fst ↔
      p.slots[j]? = some none ∧ j ∉ ds.map Def.z := by
    rw [shape,List.mem_reverse,supplied_iff,mask_iff]
  refine ⟨⟨width,?_,?_⟩,coverage,fun e h => (checked e (List.mem_reverse.mp h)).1⟩
  · exact fun j h => (List.getElem?_eq_some_iff.mp ((coverage j).mp h).1).1
  · rw [shape]
    exact (supplied_once _).perm (List.reverse_perm _).symm


variable {h : Snapshot} {d : Def}

theorem Building.prepared (batch : Building p n ds xs) (prior : Session p n h) :
    Prepared p n h xs :=
  prior.prepares batch.valid (fun e member => (batch.checked e member).1.1)
    (fun i hit => ((batch.coverage i).mp hit).1)

theorem Building.available (batch : Building p n ds xs) (prior : Session p n h)
    (layout : Layout p n) (bound : i < p.slots.length) (known : i ∉ ds.map Def.z) :
    ∃ w, readAt p.slots.toArray n (Index.build p.slots.length xs) i = some w ∧
      word p n (physical n (packed p h) (proposal p h xs)) i = some w ∧ Fits n w :=
  (batch.prepared prior).resident batch.checked layout bound
    (fun slot => (batch.coverage i).mpr ⟨slot,known⟩)

def compute (slots : Array (Option Nat)) (n : Nat) (t : Index Word) (d : Def) :
    Option Words := do
  let x ← readAt slots n t d.x
  let y ← readAt slots n t d.y
  arithmetic (d.op != .add) x y

-- A fresh definition has two available inputs. Failure to produce
-- its output is exactly arithmetic overflow.
theorem Building.compute_eq (batch : Building p n (d::ds) xs) (prior : Session p n h)
    (layout : Layout p n) (gate : d.gate ∈ p.gates) (order : Ordered (d::ds)) :
    compute p.slots.toArray n (Index.build p.slots.length xs) d =
      digits n (d.result (view p n (physical n (packed p h) (proposal p h xs)))) := by
  have ports : d.x ∈ d.gate.reads ∧ d.y ∈ d.gate.reads := by
    cases op : d.op <;> simp [Def.gate,op,Gate.reads]
  obtain ⟨x,getX,realX,okX⟩ := batch.available prior layout
    (layout.scope _ gate _ ports.1) order.2.1
  obtain ⟨y,getY,realY,okY⟩ := batch.available prior layout
    (layout.scope _ gate _ ports.2) order.2.2.1
  simp [compute,getX,getY]
  rw [RecordLimbs.exact _ layout.bound okX okY]
  cases op : d.op <;> simp [Def.result,op,view,realX,realY,RecordLimbs.result]


theorem Building.fits_iff (batch : Building p n (d::ds) xs) (prior : Session p n h)
    (layout : Layout p n) (gate : d.gate ∈ p.gates) (order : Ordered (d::ds)) :
    (compute p.slots.toArray n (Index.build p.slots.length xs) d).isSome = true ↔
      d.result (view p n (physical n (packed p h) (proposal p h xs))) < 2^p.width := by
  rw [batch.compute_eq prior layout gate order,digits_some,layout.width,Nat.pow_mul]

-- The slot map grows with the edit stream. The proof below relates it
-- to every sparse overlay, including a first proposal with no prior.
def emit (slots : Array (Option Nat)) (n : Nat) :
    List Def → Edits → Index Word → Option Edits
  | [], xs, _ => some xs
  | d::ds, xs, index => do
    let digits ← compute slots n index d
    let w : Word := ⟨"",digits⟩
    emit slots n ds ((d.z,w)::xs) (index.put slots.size d.z w)

theorem Building.push {out : Words}
    (batch : Building p n (d::ds) xs) (slot : p.slots[d.z]? = some none)
    (order : Ordered (d::ds)) (fit : Fits n out) :
    Building p n ds ((d.z,⟨"",out⟩)::xs) := by
  have fresh : d.z ∉ xs.map Prod.fst := by
    rw [batch.coverage]
    simp
  have after : d.z ∉ ds.map Def.z := order.1
  refine ⟨⟨batch.valid.fits,?_,?_⟩,?_,?_⟩
  · exact List.forall_mem_cons.mpr
      ⟨(List.getElem?_eq_some_iff.mp slot).1,batch.valid.inside⟩
  · exact List.nodup_cons.mpr ⟨fresh,batch.valid.unique⟩
  · intro i
    by_cases eq : i = d.z
    · subst i; simp [slot,after]
    · simp [batch.coverage,eq]
  · exact List.forall_mem_cons.mpr ⟨⟨fit,by simp⟩,batch.checked⟩

theorem emitted {ys : Edits} (layout : Layout p n)
    (order : Ordered ds) (vars : ∀ i ∈ ds.map Def.z, p.slots[i]? = some none)
    (gates : ∀ g ∈ ds.map Def.gate, g ∈ p.gates)
    (batch : Building p n ds xs)
    (ok : emit p.slots.toArray n ds xs (Index.build p.slots.length xs) = some ys) :
    Complete p n ys := by
  induction ds generalizing xs with
  | nil =>
    cases ok
    exact ⟨batch.valid,fun e h => (batch.checked _ h).1.1,by simpa using batch.coverage,
      batch.checked⟩
  | cons d ds ih =>
    obtain ⟨slot,more⟩ := List.forall_mem_cons.mp vars
    obtain ⟨gate,rest⟩ := List.forall_mem_cons.mp gates
    rw [emit] at ok
    obtain ⟨out,computed,next⟩ := Option.bind_eq_some_iff.mp ok
    rw [batch.compute_eq (empty p n) layout gate order] at computed
    have advanced := batch.push slot order (digits_iff.mp computed).1
    simp only [List.size_toArray] at next
    exact ih order.2.2.2 more rest advanced next

def assemble (p : Plan) (compact : Bool) (tokens : List String) : Option Edits := do
  let n := p.width / 16
  guard (!compact || tokens.all RecordLimbs.shortest)
  let defs := if compact then Boundary.definitions .opening p else []
  let xs ← beginBatch p n defs tokens
  emit p.slots.toArray n defs xs (Index.build p.slots.length xs)

theorem assemble_complete {source : String} {compact tokens}
    (plan : TextRecord.decodePlan source = some p)
    (got : assemble p compact tokens = some xs) : Complete p (p.width / 16) xs := by
  obtain ⟨_,_,_,_,width,_⟩ := TextRecord.decoded_layout plan
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨es,start,finish⟩ := Option.bind_eq_some_iff.mp tail
  refine emitted (layout_of_plan plan) ?_ ?_ ?_ (initial (by omega) start) finish
  · split
    · exact Boundary.ordered .opening p
    · trivial
  · split
    · exact Boundary.private_slot .opening p
    · simp
  · split
    · exact Boundary.included .opening p
    · simp

-- Both the complete and incremental readers use the same lexical pass.
def fromLine {α} (construct : Bool → List String → Option α) (text : String) : Option α :=
  (RecordText.tokens (RecordText.compact text) text).bind (construct (RecordText.compact text))

theorem fromLine_inv {α} {f : Bool → List String → Option α} {text x}
    (ok : fromLine f text = some x) : ∃ compact tokens, f compact tokens = some x := by
  obtain ⟨tokens,_,made⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨_,tokens,made⟩

def editsFor (p : Plan) := fromLine (assemble p)

variable {source text : String}

theorem edits_complete (plan : TextRecord.decodePlan source = some p)
    (got : editsFor p text = some xs) : Complete p (p.width / 16) xs := by
  obtain ⟨_,_,rest⟩ := fromLine_inv got
  exact assemble_complete plan rest

theorem Session.conditions (prior : Session p (p.width / 16) h)
    (plan : TextRecord.decodePlan source = some p) (got : editsFor p text = some xs) :
    Prepared p (p.width / 16) h xs ∧
      Ready p (p.width / 16) (physical (p.width / 16) (packed p h) (proposal p h xs)) := by
  have ok := edits_complete plan got
  exact ⟨prior.prepared ok,prior.ready (layout_of_plan plan) ok⟩

-- No partial input is published. A proposed batch is installed only
-- if the fresh exact check and the final consumer both succeed.
theorem Session.trial (prior : Session p (p.width / 16) h)
    (plan : TextRecord.decodePlan source = some p) (text : String) (verify : Verify) :
    TapeRevision.step p (p.width / 16) h (editsFor p text) verify =
    match editsFor p text with
    | none => h
    | some xs =>
      if TapeRevision.accepted p (p.width / 16) (contents (requested (packed p h).read xs)) verify
      then some (written p h xs) else h := by
  cases got : editsFor p text with
  | none => rfl
  | some xs =>
    obtain ⟨ok,ready⟩ := prior.conditions plan got
    exact (ok.atomic prior.accepted ready verify).1

theorem checked_history (plan : TextRecord.decodePlan source = some p)
    (trials : List (String × Verify)) :
    Session p (p.width / 16) (run p (p.width / 16) (editsFor p) none trials) :=
  (empty p _).stream (layout_of_plan plan) (editsFor p)
    (fun _ _ hit => edits_complete plan hit) trials

-- The runtime checks a gate before the rest of the compact outputs
-- have been produced. Those later edits are exactly the destinations
-- of the remaining gates, in reverse order of insertion.
private theorem emitted_labels {slots : Array (Option Nat)} {table : Index Word} {ys}
    (built : emit slots n ds xs table = some ys) :
    ∃ later : Edits, ys = later ++ xs ∧
      later.map origin = (ds.map (fun d => (d.z,""))).reverse := by
  induction ds generalizing xs table with
  | nil => cases built; exact ⟨[],rfl,rfl⟩
  | cons d ds ih =>
    rw [emit] at built
    obtain ⟨out,_,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨later,eq,ids⟩ := ih rest
    refine ⟨later ++ [(d.z,⟨"",out⟩)],?_,?_⟩
    · simpa using eq
    · simp [ids,origin]

theorem supplied_tokens {compact fields} (ok : assemble p compact fields = some xs) :
    let defs := if compact then Boundary.definitions .opening p else []
    ∀ e ∈ (supplied (Boundary.mask p.slots defs)).zip fields, e.2 ≠ "" := by
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,start,_⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,init⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp init
  obtain ⟨labels,valid⟩ := parsed read
  intro defs e hit
  rw [← labels] at hit
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hit
  exact (valid a mem).2

-- Keep each supplied spelling paired with its declaration. Only
-- computed entries lack a token.
theorem origins {compact fields} (ok : assemble p compact fields = some xs) :
    let defs := if compact then Boundary.definitions .opening p else []
    fields.length = (supplied (Boundary.mask p.slots defs)).length ∧
    xs.reverse.map origin = (supplied (Boundary.mask p.slots defs)).zip fields ++
      defs.map (fun d => (d.z,"")) := by
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨es,start,finish⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨later,rfl,produced⟩ := emitted_labels finish
  obtain ⟨_,len,init⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨tokens,read,done⟩ := Option.bind_eq_some_iff.mp init
  cases done
  refine ⟨by simpa [guard] using len,?_⟩
  simp only [List.reverse_append,List.reverse_reverse,List.map_append,
    List.map_reverse,produced,(parsed read).1]

theorem wire_tokens (ok : editsFor p text = some xs) :
    let defs := if RecordText.compact text then Boundary.definitions .opening p else []
    ∃ fields, RecordText.Spelling (RecordText.compact text) text fields ∧
      fields.length = (supplied (Boundary.mask p.slots defs)).length ∧
      xs.reverse.map origin = (supplied (Boundary.mask p.slots defs)).zip fields ++
        defs.map (fun d => (d.z,"")) := by
  unfold editsFor fromLine at ok
  obtain ⟨fields,read,accepted⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨fields,RecordText.spelling read,origins accepted⟩

theorem gate_reads {g : Gate} {seen : Std.HashSet Nat} {rest : List Gate} {ys}
    (prior : Session p n h) (layout : Layout p n) (gate : g ∈ p.gates)
    (batch : Building p n (Boundary.scan .opening p.slots.toArray rest
      (seen.insertMany g.reads)) xs)
    (built : emit p.slots.toArray n (Boundary.scan .opening p.slots.toArray rest
      (seen.insertMany g.reads)) xs (Index.build p.slots.length xs) = some ys)
    (complete : Complete p n ys) :
    skips p (history p h) (pending (packed p h).read ys) g =
      skips p (history p h) (pending (packed p h).read xs) g ∧
    ∀ i ∈ g.reads, ∃ w, Fits n w ∧
      word p n (physical n (packed p h) (proposal p h xs)) i = some w ∧
      word p n (physical n (packed p h) (proposal p h ys)) i = some w := by
  obtain ⟨later,rfl,labels⟩ := emitted_labels built
  have ids := congrArg (List.map Prod.fst) labels
  rw [List.map_map,List.map_reverse,List.map_map] at ids
  change later.map Prod.fst =
    ((Boundary.scan .opening p.slots.toArray rest (seen.insertMany g.reads)).map Def.z).reverse at ids
  let old := (packed p h).read
  have past : ∀ i ∈ g.reads, i ∈ seen.insertMany g.reads := by
    intro i hit
    simp [hit]
  have future : ∀ e ∈ pending old later, e.1 ∈ (Boundary.scan .opening
      p.slots.toArray rest (seen.insertMany g.reads)).map Def.z := by
    intro e mem
    apply List.mem_reverse.mp
    rw [← ids]
    exact List.mem_map_of_mem (List.mem_filter.mp mem).1
  have parts : pending old (later ++ xs) = pending old later ++ pending old xs :=
    List.filter_append later xs
  have valid := (prior.prepared complete).batch.1
  rw [parts] at valid
  obtain ⟨skipped,same⟩ := prefix_reads (prior:=history p h) (n:=n) valid past future
  constructor
  · rw [parts]
    exact skipped
  intro j read
  have visible : j ∉ (Boundary.scan .opening p.slots.toArray rest
      (seen.insertMany g.reads)).map Def.z := by
    intro missing
    obtain ⟨_,later,hit⟩ := List.mem_map.mp missing
    exact Boundary.fresh later (hit.symm ▸ past j read)
  obtain ⟨w,_,present,ok⟩ := batch.available prior layout (layout.scope g gate j read) visible
  refine ⟨w,ok,present,?_⟩
  rw [(prior.prepared complete).proposed,parts,same j read,← (batch.prepared prior).proposed]
  exact present

#print axioms Valid.private_count
#print axioms Session.cached_eq
#print axioms origins
#print axioms wire_tokens
#print axioms gate_reads
#print axioms Building.available
#print axioms Building.compute_eq
#print axioms Building.fits_iff
#print axioms assemble_complete
#print axioms edits_complete
#print axioms Session.conditions
#print axioms Session.trial
#print axioms checked_history
end No.TapeRevision
