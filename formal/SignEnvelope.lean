import DenseLanes

/- A conditional replay bound for certified affine rows. The checker
   and its structural eligibility test are parameters. In particular
   the arithmetic certificate cannot establish LF cost monotonicity. -/
namespace No.SignEnvelope
open AffineCover SpanRows SpanCheck
open AnswerShuffle (Key)
open RankedRuns (Span)
variable {n : Nat}

def dominates (row : Row) (x y : Int) :=
  ∀ p ∈ row, 0 ≤ eval p x → 0 ≤ eval p y

private def crossing (s : Span) (p : Poly) : Option Int := do
  guard (0 < p.x)
  let point := -(p.bias / p.x)
  guard (s.low < point ∧ point ≤ s.high)
  return point

-- Repeated occurrences need only one replay at the same position.
-- Include private slots even when no public coordinate changes sign.
def probes (s : Span) (row : Row) :=
  (Std.HashSet.ofList (s.low :: row.toList.filterMap (crossing s))).toList

theorem count (s : Span) (row : Row) : (probes s row).length ≤ row.size + 1 := by
  rw [probes,Std.HashSet.length_toList]
  apply Nat.le_trans Std.HashSet.size_ofList_le
  simpa using Nat.succ_le_succ (List.length_filterMap_le (crossing s) row.toList)

private theorem seen {s row x} :
    x ∈ probes s row ↔ x = s.low ∨ ∃ p ∈ row, crossing s p = some x := by
  simp [probes,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.mem_filterMap]

private theorem rising {p : Poly} (linear : p.y = 0) (pos : 0 < p.x) (x : Int) :
    0 ≤ eval p x ↔ -(p.bias / p.x) ≤ x := by
  have h := Int.le_ediv_iff_mul_le (a:=-x) (b:=p.bias) pos
  rw [Int.neg_mul,Int.mul_comm x] at h
  simp only [eval,QuadraticBounds.term,linear,Int.zero_mul]
  omega

theorem in_range {s row y} (nonempty : s.low ≤ s.high) (mem : y ∈ probes s row) :
    s.has y := by
  rcases seen.mp mem with rfl | ⟨p,_,created⟩
  · exact ⟨Int.le_refl _,nonempty⟩
  simp [crossing,guard,Option.bind_eq_some_iff] at created
  unfold Span.has
  omega

private theorem latest {v : Int} {xs : List Int} (mem : v ∈ xs) :
    ∃ y ∈ xs, ∀ z ∈ xs, z ≤ y := by
  induction xs generalizing v with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : ∀ z ∈ xs, z ≤ x
    · exact ⟨x,List.mem_cons_self,List.forall_mem_cons.mpr ⟨Int.le_refl _,h⟩⟩
    have longer : ∃ z ∈ xs, x < z := by simpa using h
    obtain ⟨z,hit,more⟩ := longer
    obtain ⟨y,member,last⟩ := ih hit
    exact ⟨y,List.mem_cons_of_mem x member,
      List.forall_mem_cons.mpr ⟨Int.le_trans (Int.le_of_lt more) (last _ hit),last⟩⟩

-- Pick the latest probe at or before x. A falling slot already
-- dominates its value at x. For a rising slot we have passed its
-- first nonnegative position whenever the value at x is nonnegative.
theorem cover {points : List Int} {row : Row} {x : Int}
    (linear : ∀ p ∈ row, p.y = 0)
    (first : ∃ y ∈ points, y ≤ x)
    (rise : ∀ p ∈ row, 0 < p.x → -(p.bias / p.x) ≤ x →
      ∃ y ∈ points, -(p.bias / p.x) ≤ y ∧ y ≤ x) :
    ∃ y ∈ points, y ≤ x ∧ dominates row x y := by
  let earlier := points.filter fun z => decide (z ≤ x)
  obtain ⟨start,mem,le⟩ := first
  have low : start ∈ earlier := List.mem_filter.mpr ⟨mem,decide_eq_true le⟩
  obtain ⟨y,member,last⟩ := latest low
  obtain ⟨chosen,bound⟩ := List.mem_filter.mp member
  have before := of_decide_eq_true bound
  refine ⟨y,chosen,before,?_⟩
  intro p hp positive
  by_cases pos : 0 < p.x
  · rw [rising (linear p hp) pos] at positive ⊢
    obtain ⟨z,checked,high,fits⟩ := rise p hp pos positive
    exact Int.le_trans high (last z (List.mem_filter.mpr ⟨checked,decide_eq_true fits⟩))
  · have := Int.mul_le_mul_of_nonpos_left (Int.not_lt.mp pos) before
    simp only [eval,QuadraticBounds.term,linear p hp,Int.zero_mul] at positive ⊢
    omega

theorem envelope {s : Span} {row : Row} (linear : ∀ p ∈ row, p.y = 0)
    {x} (inside : s.has x) :
    ∃ y ∈ probes s row, y ≤ x ∧ dominates row x y := by
  have low : s.low ∈ probes s row := seen.mpr (.inl rfl)
  apply cover linear ⟨s.low,low,inside.1⟩
  intro p hp pos positive
  by_cases edge : s.low < -(p.bias / p.x)
  · refine ⟨_,seen.mpr (.inr ⟨p,hp,?_⟩),Int.le_refl _,positive⟩
    simp [crossing,guard,pos,edge,Int.le_trans positive inside.2]
  · exact ⟨_,low,Int.not_lt.mp edge,inside.1⟩

-- The enclosing implementation supplies query metadata, a decidable
-- evidence-shape check, and an isolated logical-framework replay that
-- returns the actual typed key and the ticks through key extraction.
structure Checker where
  extraInputs : Nat
  eligible : Input → Bool
  replay : Input → Key → Option (Key × Nat)

def key (r : Dense.Region n) (x : Int) := tuple (r.branch.read x)
def row (r : Dense.Region n) (x : Int) := (values r.row x).toList

-- External assumption, per original clause. For a fixed legal shape,
-- removing widenings must preserve a successful checked claim at its
-- own key and cannot increase its charge.
def Monotone (c : Checker) (rs : List (Dense.Region n)) :=
  ∀ r ∈ rs, c.eligible r.piece.source = true →
    ∀ x y, r.branch.root.has x → r.branch.root.has y → dominates r.row x y →
      ∀ cost, c.replay r.piece.source (row r y) = some (key r y,cost) →
        ∃ lower ≤ cost, c.replay r.piece.source (row r x) = some (key r x,lower)

-- read_answer rejects exhaustion even when the last operation
-- returned a key. The key must agree with the candidate being tested.
def run (c : Checker) (limit : Nat) (src : Input) (expected full : Key) : Option Key := do
  let (actual,cost) ← c.replay src full
  guard (actual = expected ∧ cost < limit)
  return actual

private theorem ran {c limit src expected full} :
    (run c limit src expected full).isSome = true ↔
      ∃ cost < limit, c.replay src full = some (expected,cost) := by
  simp [run,Option.isSome_iff_exists,guard,Option.bind_eq_some_iff]
  grind

def checks (c : Checker) (limit : Nat) (rs : List (Dense.Region n)) :=
  rs.all fun r => (probes r.branch.root r.row).all fun x =>
    (run c limit r.piece.source (key r x) (row r x)).isSome

theorem checks_iff {as s rs c limit} (cert : Dense.analyze n as = some (s,.direct rs))
    (allowed : ∀ a ∈ as, c.eligible a.source = true) (stable : Monotone c rs) :
    checks c limit rs = true ↔
      ∀ r ∈ rs, ∀ x, r.branch.root.has x →
        ∃ cost < limit, c.replay r.piece.source (row r x) = some (key r x,cost) := by
  simp only [checks,List.all_eq_true,ran]
  constructor
  · intro pass r mem x inside
    obtain ⟨nonempty,linear,valid⟩ := Dense.region_ok cert mem
    obtain ⟨y,test,_,dom⟩ := envelope linear inside
    obtain ⟨spent,room,hit⟩ := pass r mem y test
    have owner := (valid x inside).2.2.2.1
    obtain ⟨a,source,eq⟩ := List.mem_map.mp owner
    have proper := eq ▸ allowed a source
    obtain ⟨cost,le,done⟩ :=
      stable r mem proper x y inside (in_range nonempty test) dom spent hit
    exact ⟨cost,Nat.lt_of_le_of_lt le room,done⟩
  · intro all r mem x test
    exact all r mem x (in_range (Dense.region_ok cert mem).1 test)

-- Refuse unsupported metadata before any draw. In particular each
-- serialized %inputs digit has its own charge, outside this sign model.
def prepare (c : Checker) (cap limit n : Nat) (as : List Dense.Alternative) :
    Option (Sampler n × List (Dense.Region n)) := do
  guard (c.extraInputs = 0 ∧ as.all (fun a => c.eligible a.source))
  let (s,.direct rs) ← Dense.analyze n as | failure
  guard (0 < s.candidates.size ∧ s.candidates.size ≤ cap ∧ checks c limit rs)
  return (s,rs)

theorem unsupported {c : Checker} (computed : c.extraInputs ≠ 0) (cap limit n as) :
    prepare c cap limit n as = none := by simp [prepare,guard,computed]

theorem prepared {c cap limit as s rs} (ok : prepare c cap limit n as = some (s,rs)) :
    c.extraInputs = 0 ∧ (∀ a ∈ as, c.eligible a.source = true) ∧
    Dense.analyze n as = some (s,.direct rs) ∧ 0 < s.candidates.size ∧
      s.candidates.size ≤ cap ∧ checks c limit rs = true := by
  unfold prepare at ok
  obtain ⟨_,shape,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,List.all_eq_true] at shape
  obtain ⟨⟨sampler,mode⟩,built,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases mode <;> try contradiction
  simp [guard,Option.bind_eq_some_iff] at rest
  grind

-- A failed admission has no selected rank. Once prepared, check the
-- actual selected row again before returning its typed public key.
def first (c : Checker) (limit : Nat) (s : Sampler n) (rs : List (Dense.Region n))
    (draw : Nat → Nat) : Option Key := do
  let (src,expected,full) ← Dense.lookup s rs (draw s.candidates.size)
  run c limit src expected full

-- Specification only, evaluated neither by admission nor by lookup.
def answers (s : Sampler n) :=
  (s.projection.keys.filter s.projection.accepts).mergeSort (fun a b => decide (a ≤ b))

theorem first_rank {c cap limit as s rs} (ok : prepare c cap limit n as = some (s,rs))
    (stable : Monotone c rs) (draw : Nat → Nat)
    (bounded : ∀ count, 0 < count → draw count < count) :
    (answers s).length = s.candidates.size ∧
      first c limit s rs draw = (answers s)[draw (answers s).length]? := by
  obtain ⟨_,eligible,cert,pos,_,pass⟩ := prepared ok
  have same : s.numeric.keys = answers s :=
    List.ext_getElem? fun i => (s.numeric.key_eq i).symm.trans (Dense.ordered cert i)
  have len : (answers s).length = s.candidates.size := by
    rw [← same]
    simp [AnswerSupport.Projection.keys,Sampler.numeric]
  obtain ⟨r,mem,x,valid,chosen,atRank⟩ := Dense.issued cert (bounded _ pos)
  obtain ⟨cost,room,read⟩ :=
    (checks_iff cert eligible stable).mp pass r mem x valid.2.2.1
  refine ⟨len,?_⟩
  rw [len,answers,atRank]
  unfold key row at read
  simp [first,chosen,run,read,guard,room]

-- A fixed base cost plus a nonnegative charge for each widened
-- occurrence is one sufficient shape model. Rates may include repeated uses and
-- private fields. They are supplied by the evidence-shape argument.
def charges : List Nat → Key → Nat
  | w::ws,v::vs => (if 0 ≤ v then w else 0) + charges ws vs
  | _,_ => 0

theorem charges_le {fs x y} (dom : dominates fs x y) (rates) :
    charges rates (values fs x).toList ≤ charges rates (values fs y).toList := by
  have aux (ps : List Poly) (ok : ∀ p ∈ ps, 0 ≤ eval p x → 0 ≤ eval p y) :
      charges rates (ps.map (eval · x)) ≤ charges rates (ps.map (eval · y)) := by
    induction ps generalizing rates with
    | nil => cases rates <;> simp [charges]
    | cons p ps ih =>
      cases rates with
      | nil => simp [charges]
      | cons w ws =>
        obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
        rw [List.map_cons,List.map_cons,charges,charges]
        exact Nat.add_le_add (by split <;> split <;> omega) (ih ws tail)
  rw [values,values,Array.toList_map,Array.toList_map]
  exact aux _ (by simpa [dominates] using dom)

theorem additive {c : Checker} {rs : List (Dense.Region n)}
    (shape : ∀ r ∈ rs, c.eligible r.piece.source = true → ∃ base rates,
      ∀ x, r.branch.root.has x → c.replay r.piece.source (row r x) =
        some (key r x,base + charges rates (row r x))) :
    Monotone c rs := by
  intro r mem eligible x y hx hy dom cost result
  obtain ⟨base,rates,bill⟩ := shape r mem eligible
  have eq := (Prod.mk.inj (Option.some.inj (result.symm.trans (bill y hy)))).2
  rw [eq]
  exact ⟨_,Nat.add_le_add_left (charges_le dom rates) base,bill x hx⟩

-- Public (x,2-x) and private x-1. Both endpoints are affordable with
-- a limit of 17, but the private crossing at x=1 makes the charge 17.
-- These sample weights illustrate the conditional theorem.
#guard Id.run do
  let some q := SignedText.parse (
    "p : int -> int -> int -> type = x y h => lt -6 x & lt x 6 & " ++
    "not (ne y (sub 2 x)) & not (ne h (sub x 1)). %query p _ _ _.")
    | return false
  let clauses := [Dense.Alternative.mk q [true,true,false]]
  let c : Checker := ⟨0,fun _ => true,fun src vs =>
    some (AnswerSupport.select src.mask vs,7 + charges [2,3,5] vs)⟩
  let stale := {c with replay := fun _ _ => some ([],0)}
  let some (s,regions) := prepare c 11 18 1 clauses | return false
  unless (prepare c 11 17 1 clauses).isNone && (prepare c 10 18 1 clauses).isNone &&
      (prepare {c with extraInputs := 1} 11 18 1 clauses).isNone &&
      (prepare {c with eligible := fun _ => false} 11 18 1 clauses).isNone &&
      (prepare stale 11 18 1 clauses).isNone &&
      (first stale 18 s regions (fun _ => 0)).isNone do return false
  for i in [:11] do
    let x := (i : Int)-5
    unless first c 18 s regions (fun _ => i) == some [x,2-x] do return false
  return true

#print axioms count
#print axioms in_range
#print axioms cover
#print axioms envelope
#print axioms checks_iff
#print axioms unsupported
#print axioms prepared
#print axioms first_rank
#print axioms charges_le
#print axioms additive
end No.SignEnvelope
