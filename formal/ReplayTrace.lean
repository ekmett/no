import SignEnvelope

/- Restricted signed-scalar replay. An observation records its lexical
   address and the LF phase in which a numeral is used. Tick sites on
   primitive visits are parameters fixed by the reader and the site.
   Only the elaborated literal shape may vary with a legal assignment. -/
namespace No.ReplayTrace
open SignedText SignEnvelope AffineCover
open AnswerShuffle (Key)

inductive Phase where
  | parse | claimElab | claimCheck | inputs | matching
  | proofElab | proofCheck | trailing | key
  deriving DecidableEq, Repr

structure Ref where
  depth : Nat
  index : Nat
  deriving DecidableEq, Repr

-- The newest argument has de Bruijn index zero. Reject crossing the
-- binder boundary before using natural subtraction.
def Ref.slot (r : Ref) := r.depth - 1 - r.index

def Ref.read (q : Query) (r : Ref) : Option Arg := do
  guard (r.index < r.depth ∧ r.depth ≤ q.args.size)
  q.args[r.slot]?

theorem read_scope {q r a} (hit : Ref.read q r = some a) :
    r.index < r.depth ∧ r.depth ≤ q.args.size ∧
    q.args[r.slot]? = some a ∧ (q.args.toList.take r.depth).reverse[r.index]? = some a := by
  simp [Ref.read,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨lo,hi⟩,value⟩ := hit
  refine ⟨lo,hi,value,?_⟩
  have len : (q.args.toList.take r.depth).length = r.depth := by simp [hi]
  rw [List.getElem?_reverse (by omega),len,List.getElem?_take]
  simpa [Ref.slot,show r.depth-1-r.index < r.depth by omega] using value

theorem weaken (q : Query) (r : Ref) (extra : Nat) (room : r.depth+extra ≤ q.args.size) :
    Ref.read q ⟨r.depth+extra,r.index+extra⟩ = Ref.read q r := by
  have old : r.depth ≤ q.args.size := by omega
  have same : r.depth + extra - 1 - (r.index + extra) = r.slot := by unfold Ref.slot; omega
  simp [Ref.read,room,old,same,Ref.slot]

-- A repeated source variable may be observed in different scopes.
-- Matching integer payloads are insufficient to authorize an alias.
def join (q : Query) (l r : Ref) : Option (Arg × Arg) := do
  let a ← l.read q
  let b ← r.read q
  guard (a.origin = b.origin ∧ a.natural = b.natural)
  return (a,b)

private theorem binding {q r a vs} (read : Ref.read q r = some a)
    (valid : Statement q vs) :
    ∃ v, vs[r.slot]? = some v ∧ vs[a.origin]? = some v ∧ (a.natural = true → 0 ≤ v) := by
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp (read_scope read).2.2.1
  have enough : r.slot < vs.size := valid.1 ▸ bound
  have hit : (q.args[r.slot],vs[r.slot]) ∈ q.args.zip vs :=
    Array.mem_of_getElem (i:=r.slot) (h:=by simp; omega) Array.getElem_zip
  obtain ⟨sort,same,_⟩ := valid.2.1 _ hit
  exact ⟨_,Array.getElem?_eq_getElem enough,same,sort⟩

theorem joined {q l r a b vs} (ok : join q l r = some (a,b))
    (valid : Statement q vs) :
    a.origin = b.origin ∧ a.natural = b.natural ∧
      ∃ v, vs[l.slot]? = some v ∧ vs[r.slot]? = some v ∧ vs[a.origin]? = some v := by
  simp [join,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,left,_,right,⟨identity,sort⟩,rfl,rfl⟩ := ok
  obtain ⟨x,ls,lv,_⟩ := binding left valid
  obtain ⟨y,rs,rv,_⟩ := binding right valid
  rw [← identity] at rv
  obtain rfl := Option.some.inj (rv.symm.trans lv)
  exact ⟨identity,sort,_,ls,rs,lv⟩

inductive Access where
  | fixed
  | field (r : Ref)
  | repeated (l r : Ref)

structure Instruction where
  site : Nat
  access : Access

structure Step where
  phase : Phase
  site : Nat
  reads : List (Ref × Bool)

-- Parsing contributes fixed visits. The fragment has no input list.
-- Compare a repeated name in the matching phase only, with its two
-- separate occurrences, even when their arithmetic values coincide.
def resolve (q : Query) (phase : Phase) (op : Instruction) : Option Step := do
  guard (phase ≠ .inputs ∧ phase ≠ .trailing)
  let fields ← match op.access with
  | .fixed => some []
  | .field r => do
    guard (phase ≠ .parse)
    pure [(r,(← r.read q).natural)]
  | .repeated l r => do
    guard (phase = .matching)
    let (a,b) ← join q l r
    pure [(l,a.natural),(r,b.natural)]
  return ⟨phase,op.site,fields⟩

inductive Literal where
  | nat (z : Nat)
  | int (z : Int)
  | ofNat (arg : Literal)

def elaborate (natural : Bool) (z : Int) :=
  if natural then Literal.nat z.toNat
  else if z < 0 then Literal.int z else Literal.ofNat (.nat z.toNat)

def Literal.value : Literal → Int
  | .nat z => z
  | .int z => z
  | .ofNat a => a.value

theorem literal_value {q r a vs} (read : Ref.read q r = some a) (valid : Statement q vs) :
    let z := (vs[r.slot]?).getD 0
    (elaborate a.natural z).value = z := by
  obtain ⟨z,slot,_,natural⟩ := binding read valid
  simp only [slot,Option.getD_some,elaborate]
  split
  · have := natural (by assumption)
    simp [Literal.value]
    omega
  split <;> simp [Literal.value] <;> omega

-- Each visit expands to a fixed word of tick sites. Different
-- occurrences and phases can have different words, including empty
-- ones. The expansion has no access to the numeric assignment.
inductive Visit where
  | fixed
  | numeral (r : Ref)
  | application (r : Ref)
  | ofNat (r : Ref)
  | finish (r : Ref)
  deriving DecidableEq, Repr

abbrev Sites := Phase → Nat → Visit → List Nat
abbrev Tick := Phase × Nat

structure Model where
  code : Phase → List Instruction
  sites : Sites

def phases : List Phase :=
  [.parse,.claimElab,.claimCheck,.inputs,.matching,.proofElab,.proofCheck,.trailing,.key]

def compile (q : Query) (m : Model) : Option (List Step) :=
  (phases.flatMap fun phase => (m.code phase).map fun op => (phase,op)).mapM
    (fun (phase,op) => resolve q phase op)

def walk (site : Visit → List Nat) (r : Ref) : Literal → List Nat
  | .nat _ | .int _ => site (.numeral r)
  | .ofNat arg => site (.application r) ++ site (.ofNat r) ++ walk site r arg ++ site (.finish r)

private def field (site : Visit → List Nat) (vs : Array Int) (binding : Ref × Bool) :=
  walk site binding.1 (elaborate binding.2 (vs[binding.1.slot]?.getD 0))

private def emit (sites : Sites) (vs : Array Int) (step : Step) : List Tick :=
  let localSites := sites step.phase step.site
  let word := localSites .fixed ++ step.reads.flatMap (field localSites vs)
  word.map (step.phase,·)

def trace (sites : Sites) (code : List Step) (vs : Array Int) :=
  code.flatMap (emit sites vs)

theorem trace_field (sites : Sites) (p : Phase) (i : Nat) (r : Ref) (n : Bool) (vs : Array Int) :
    trace sites [⟨p,i,[(r,n)]⟩] vs =
      (sites p i .fixed ++ walk (sites p i) r (elaborate n (vs[r.slot]?.getD 0))).map (p,·) := by
  simp [trace,emit,field]

theorem trace_pair (sites : Sites) (p : Phase) (i : Nat) (l r : Ref)
    (m n : Bool) (vs : Array Int) :
    trace sites [⟨p,i,[(l,m),(r,n)]⟩] vs =
      (sites p i .fixed ++ walk (sites p i) l (elaborate m (vs[l.slot]?.getD 0)) ++
        walk (sites p i) r (elaborate n (vs[r.slot]?.getD 0))).map (p,·) := by
  simp [trace,emit,field]

private theorem embeds {u v : Int} (sign : 0 ≤ u → 0 ≤ v)
    (site : Visit → List Nat) (r : Ref) (nat : Bool) :
    (walk site r (elaborate nat u)).Sublist (walk site r (elaborate nat v)) := by
  cases nat
  · by_cases negative : u < 0
    · by_cases other : v < 0
      · simp [elaborate,negative,other,walk]
      · simp only [elaborate,negative,other,if_true,if_false,Bool.false_eq_true,walk]
        exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    · have also : ¬v < 0 := by omega
      simp [elaborate,negative,also,walk]
  · simp [elaborate,walk]

theorem subtrace {fs x y} (dom : dominates fs x y) (sites : Sites) (code : List Step) :
    (trace sites code (SpanRows.values fs x)).Sublist (trace sites code (SpanRows.values fs y)) := by
  have sign (i : Nat) : 0 ≤ (SpanRows.values fs x)[i]?.getD 0 →
      0 ≤ (SpanRows.values fs y)[i]?.getD 0 := by
    simp only [SpanRows.values,Array.getElem?_map]
    cases h : fs[i]? with
    | none => exact id
    | some p => exact dom p (Array.mem_of_getElem? h)
  have one (site : Visit → List Nat) (rs : List (Ref × Bool)) :
      (rs.flatMap (field site (SpanRows.values fs x))).Sublist
        (rs.flatMap (field site (SpanRows.values fs y))) := by
    induction rs with
    | nil => exact .refl _
    | cons r rs ih =>
      rw [List.flatMap_cons,List.flatMap_cons]
      exact (embeds (sign r.1.slot) site r.1 r.2).append ih
  unfold trace
  induction code with
  | nil => exact .refl _
  | cons step rest ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (((List.Sublist.refl _).append (one _ step.reads)).map _).append ih

theorem phase_trace {fs x y} (dom : dominates fs x y)
    (sites : Sites) (code : List Step) (phase : Phase) :
    let selectPhase := fun t : Tick => t.1 == phase
    ((trace sites code (SpanRows.values fs x)).filter selectPhase).Sublist
      ((trace sites code (SpanRows.values fs y)).filter selectPhase) :=
  (subtrace dom sites code).filter _

theorem same_signs {fs : SpanRows.Row} {x y}
    (same : ∀ p ∈ fs, 0 ≤ SpanCheck.eval p x ↔ 0 ≤ SpanCheck.eval p y)
    (sites : Sites) (code : List Step) :
    trace sites code (SpanRows.values fs x) = trace sites code (SpanRows.values fs y) := by
  have forward : dominates fs x y := fun p hp => (same p hp).mp
  have backward : dominates fs y x := fun p hp => (same p hp).mpr
  exact (subtrace forward sites code).eq_of_length_le (subtrace backward sites code).length_le

-- Compare untruncated traces. A trial consuming exactly its limit
-- also exhausts. A failed trial never yields a partial key.
inductive Report where
  | invalid
  | exhausted (paid : List Tick)
  | accepted (key : Key) (paid : List Tick)
  deriving DecidableEq, Repr

def Report.result : Report → Option (Key × Nat)
  | .accepted k paid => some (k,paid.length)
  | _ => none

def meter (limit : Nat) (key : Key) (ticks : List Tick) : Report :=
  if ticks.length < limit then .accepted key ticks else .exhausted (ticks.take limit)

theorem exhausted {ticks limit k} (short : limit ≤ List.length ticks) :
    meter limit k ticks = .exhausted (ticks.take limit) ∧
    (ticks.take limit).length = limit ∧ (meter limit k ticks).result = none := by
  simp [meter,Nat.not_lt.mpr short,Report.result,short]

def trial (limit : Nat) (src : Input) (m : Model) (vs : Key) : Report :=
  match compile src.query m with
  | none => .invalid
  | some code =>
    if Statement src.query vs.toArray ∧ src.allow vs.toArray = true then
      meter limit (AnswerSupport.select src.mask vs) (trace m.sites code vs.toArray)
    else .invalid

structure Reader where
  extraInputs : Nat
  limit : Nat
  ready : Input → Bool
  layout : Input → Model
  observe : Input → Key → Report

def Reader.checker (r : Reader) : Checker :=
  ⟨r.extraInputs,fun src => r.ready src && (compile src.query (r.layout src)).isSome,
    fun src vs => (r.observe src vs).result⟩

-- The implementation obligation concerns one legal row at a time,
-- including typed key extraction and the exact exhausted prefix.
def Corresponds (r : Reader) :=
  r.extraInputs = 0 → ∀ src, r.checker.eligible src = true →
    ∀ k vs, src.holds k vs → r.observe src vs = trial r.limit src (r.layout src) vs

private theorem observed {r : Reader} {src mcode k vs}
    (law : Corresponds r) (plain : r.extraInputs = 0)
    (eligible : r.checker.eligible src = true)
    (compiled : compile src.query (r.layout src) = some mcode) (valid : src.holds k vs) :
    r.checker.replay src vs =
      (meter r.limit k (trace (r.layout src).sites mcode vs.toArray)).result := by
  change (r.observe src vs).result = _
  rw [law plain _ eligible k _ valid,trial,compiled]
  obtain ⟨stmt,allow,shown⟩ := valid
  simp [stmt,allow,shown]

theorem monotone {n as s rs} {r : Reader}
    (cert : Dense.analyze n as = some (s,.direct rs))
    (law : Corresponds r) (plain : r.extraInputs = 0) : Monotone r.checker rs := by
  intro area mem eligible x y hx hy dom cost success
  obtain ⟨_,_,checked⟩ := Dense.region_ok cert mem
  have ready := (Bool.and_eq_true_iff.mp eligible).2
  obtain ⟨code,compiled⟩ := Option.isSome_iff_exists.mp ready
  have tracked (z) (inside : area.branch.root.has z) :
      r.checker.replay area.piece.source (row area z) =
        (meter r.limit (key area z)
          (trace (r.layout area.piece.source).sites code (SpanRows.values area.row z))).result := by
    simpa [row,key] using observed law plain eligible compiled (checked z inside).2.2.2.2
  rw [tracked y hy,meter] at success
  split at success
  · next fits =>
    have le := (subtrace dom (r.layout area.piece.source).sites code).length_le
    rw [tracked x hx,meter,if_pos (Nat.lt_of_le_of_lt le fits)]
    obtain rfl := (Prod.mk.inj (Option.some.inj success)).2
    exact ⟨_,le,rfl⟩
  · contradiction

theorem first_rank {n as s rs cap} {r : Reader}
    (ok : prepare r.checker cap r.limit n as = some (s,rs))
    (law : Corresponds r) (draw : Nat → Nat) (bounded : ∀ count, 0 < count → draw count < count) :
    (answers s).length = s.candidates.size ∧
      first r.checker r.limit s rs draw = (answers s)[draw (answers s).length]? := by
  obtain ⟨plain,_,cert,_⟩ := prepared ok
  exact SignEnvelope.first_rank ok (monotone cert law plain) draw bounded

-- A repeated name appears under two different lexical depths. A
-- coincident hidden numeral cannot replace that name. Check the last
-- paid tick in the key phase and both sides of the strict boundary.
#guard Id.run do
  let some q := SignedText.parse (
    "p : int -> int -> int -> type = x y h => lt -5 x & lt x 5 & lt h 6. %query p X X _.")
    | return false
  let src : Input := ⟨q,[true,true,false],fun _ => true⟩
  let x : Ref := ⟨1,0⟩
  let y : Ref := ⟨3,1⟩
  let h : Ref := ⟨3,0⟩
  unless (join q x y).isSome && (join q x ⟨3,2⟩).isSome &&
      (join q x h).isNone && (Ref.read q ⟨1,1⟩).isNone &&
      (Ref.read q ⟨4,0⟩).isNone do return false
  let mixed := {q with args := #[⟨false,none,0⟩,⟨true,none,0⟩,⟨false,none,2⟩]}
  unless (join mixed x y).isNone do return false
  let model : Model := {
    code := fun phase => match phase with
      | .parse => [⟨0,.fixed⟩]
      | .claimElab | .claimCheck | .key => [⟨1,.field x⟩,⟨2,.field y⟩]
      | .matching => [⟨3,.repeated x y⟩]
      | .proofElab | .proofCheck => [⟨4,.field h⟩]
      | .inputs | .trailing => []
    sites := fun _ site _ => [site]
  }
  let bad := {model with code := fun
    | .matching => [⟨3,.repeated x h⟩]
    | phase => model.code phase}
  let zero : Key := [0,0,0]
  let .accepted _ paid := trial 1000 src model zero | return false
  let .accepted _ less := trial paid.length src model [-1,-1,-1] | return false
  let .accepted _ privateOnly := trial paid.length src model [0,0,-1] | return false
  let .accepted _ same := trial (paid.length+1) src model [4,4,5] | return false
  return less.length < privateOnly.length && privateOnly.length < paid.length &&
    same == paid && paid.getLast?.map Prod.fst == some .key &&
    trial paid.length src model zero == .exhausted paid &&
    trial (paid.length-1) src model zero == .exhausted (paid.take (paid.length-1)) &&
    trial 1000 src model [0,1,0] == .invalid && trial 1000 src bad zero == .invalid

#print axioms read_scope
#print axioms weaken
#print axioms joined
#print axioms literal_value
#print axioms subtrace
#print axioms phase_trace
#print axioms same_signs
#print axioms exhausted
#print axioms monotone
#print axioms first_rank
end No.ReplayTrace
