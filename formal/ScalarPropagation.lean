import ScalarBounds

/- Bound discovery for the exact integer census. Each step preserves
   every satisfying assignment. Missing bounds remain a reason for the
   caller to decline enumeration, never evidence of an empty support. -/
namespace No.ScalarBounds
open AffineView SignedText

private def top : Domain := ⟨none,none,[]⟩
private def combine (f : Int → Int → Int) : Option Int → Option Int → Option Int
  | some x, some y => some (f x y)
  | some x, none => some x
  | none, y => y

def meet (l r : Domain) : Domain :=
  ⟨combine max l.low r.low,combine min l.high r.high,
    if 0 ∈ l.excluded ∨ 0 ∈ r.excluded then [0] else []⟩

theorem meet_ok {l r : Domain} {x} (a : l.allows x) (b : r.allows x) :
    (meet l r).allows x := by
  obtain ⟨_,_,nl⟩ := a
  obtain ⟨_,_,nr⟩ := b
  refine ⟨?_,?_,?_⟩
  · cases hl : l.low <;> cases hr : r.low <;> simp [meet,combine,hl,hr] at * <;> omega
  · cases hl : l.high <;> cases hr : r.high <;> simp [meet,combine,hl,hr] at * <;> omega

  · simp only [meet]
    split <;> simp <;> grind

abbrev Table := Std.HashMap Nat Domain

def atSlot (s : Table) (i : Nat) := s[i]?.getD top
private def Good (s : Table) (a : Array Int) :=
  ∀ i, (atSlot s i).allows (a[i]?.getD 0)

private def narrow (s : Table) (i : Nat) (d : Domain) := s.insert i (meet (atSlot s i) d)

private theorem narrow_ok {s a i d} (good : Good s a) (ok : d.allows (a[i]?.getD 0)) :
    Good (narrow s i d) a := by
  intro j
  unfold atSlot narrow
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i eq
    obtain rfl := beq_iff_eq.mp eq
    exact meet_ok (good _) ok
  · exact good _

-- A repeated variable has one cell, even if one use is hidden in
-- arithmetic and one is exposed directly in the displayed tuple.
private def slot (q : Query) (i : Nat) := (q.args[i]?.map Arg.origin).getD i

private theorem slot_ok {q a} (stmt : Statement q a) (i : Nat) :
    a[slot q i]?.getD 0 = a[i]?.getD 0 := by
  unfold slot
  cases h : q.args[i]? with
  | none => rfl
  | some arg =>
    obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
    have hi : i < a.size := stmt.1 ▸ lt
    have mem : (q.args[i],a[i]) ∈ q.args.zip a :=
      Array.mem_of_getElem (i := i) (h := by simp; omega) Array.getElem_zip
    have eq : a[q.args[i].origin]? = some a[i] := (stmt.2.1 _ mem).2.1
    simp [eq,hi]

-- A chain of squares can double the bit length at each new variable.
-- Retain image endpoints up to the product of two source literals.
-- Larger inferences are forgotten. Actual statement evaluation and
-- the original affine endpoints remain exact at every magnitude.
private def small (z : Int) := decide (z.natAbs < 10^(2 * integerDigits))

private def limit (d : Domain) :=
  {d with low := d.low.filter small, high := d.high.filter small}

private theorem limit_ok {d : Domain} {x : Int} (h : d.allows x) : (limit d).allows x := by
  refine ⟨fun i h' => h.1 i ?_,fun i h' => h.2.1 i ?_,h.2.2⟩
  · exact (Option.filter_eq_some_iff.mp h').1
  · exact (Option.filter_eq_some_iff.mp h').1

private def range (q : Query) (s : Table) : Expr → Domain
  | .arg i => atSlot s (slot q i)
  | .lit z => ⟨some z,some z,[]⟩
  | .bin op x y => limit (image op (decide (x = y)) (range q s x) (range q s y))

private theorem range_ok {q a s} (stmt : Statement q a) (good : Good s a) (e : Expr) :
    (range q s e).allows (e.eval a) := by
  induction e with
  | arg i => simpa only [slot_ok stmt] using good (slot q i)
  | lit z => simp [range,Expr.eval,Domain.allows]
  | bin op x y hx hy =>
    exact limit_ok (image_ok op _ hx hy (fun h => congrArg (Expr.eval a) (of_decide_eq_true h)))

private def constrain (q : Query) : Expr → Domain → Table → Table
  | .arg i,d,s => narrow s (slot q i) d
  | .lit _,_,s => s
  | .bin op x y,d,s =>
    let (l,r) := inverse op (decide (x = y)) d (range q s x) (range q s y)
    constrain q y r (constrain q x l s)

private theorem constrain_ok {q a s d} (stmt : Statement q a) (good : Good s a) {e : Expr}
    (valid : Domain.allows d (e.eval a)) : Good (constrain q e d s) a := by
  induction e generalizing s d with
  | arg i => exact narrow_ok good (by rw [slot_ok stmt]; exact valid)
  | lit z => exact good
  | bin op x y l r =>
    obtain ⟨u,v⟩ := inverse_ok op (decide (x = y)) (range_ok stmt good x) (range_ok stmt good y)
      (fun h => congrArg (Expr.eval a) (of_decide_eq_true h)) valid
    exact r (l good u) v

-- Track a zero hole because an unknown integral factor is bounded
-- by a bounded product precisely when its sibling cannot absorb it.
private def avoids (d : Domain) : Domain :=
  if d.low = some 0 ∧ d.high = some 0 then ⟨none,none,[0]⟩ else top

private theorem avoids_ok {d : Domain} {x y} (h : d.allows x) (ne : x ≠ y) :
    (avoids d).allows y := by
  unfold avoids
  split
  · next hz =>
    have a := h.1 _ hz.1
    have b := h.2.1 _ hz.2
    simp [Domain.allows]
    omega
  · simp [top,Domain.allows]

-- Exchange only the endpoints justified by the comparison.
private def exchange (less neg : Bool) (l r : Domain) : Domain × Domain :=
  if less then
    if neg then (⟨r.low,none,[]⟩,⟨none,l.high,[]⟩)
    else (⟨none,r.high.map (· - 1),[]⟩,⟨l.low.map (· + 1),none,[]⟩)
  else if neg then (r,l) else (avoids r,avoids l)

private theorem exchange_ok {x y : Int} {l r : Domain} {less neg : Bool}
    (a : l.allows x) (b : r.allows y)
    (cmp : (if less then x < y else x ≠ y) ↔ neg = false) :
    (exchange less neg l r).1.allows x ∧ (exchange less neg l r).2.allows y := by
  cases less <;> cases neg <;> simp [exchange] at cmp ⊢
  · exact ⟨avoids_ok b (Ne.symm cmp),avoids_ok a cmp⟩
  · subst y
    exact ⟨b,a⟩
  · obtain ⟨lo,_,_⟩ := a
    obtain ⟨_,hi,_⟩ := b
    cases hl : l.low <;> cases hr : r.high <;>
      simp [Domain.allows,hl,hr] at * <;> omega
  · obtain ⟨_,hi,_⟩ := a
    obtain ⟨lo,_,_⟩ := b
    cases hl : r.low <;> cases hr : l.high <;>
      simp [Domain.allows,hl,hr] at * <;> omega

-- An affine projection of a single coordinate can also supply the
-- opposite side of a normalized comparison.
def leftBound (less neg : Bool) (rhs : Domain) := (exchange less neg top rhs).1

theorem leftBound_ok {less neg : Bool} {d : Domain} {x y : Int} (known : d.allows y)
    (truth : (if less then x < y else x ≠ y) ↔ neg = false) :
    (leftBound less neg d).allows x :=
  (exchange_ok (l:=top) (by simp [top,Domain.allows]) known truth).1

private def visit (q : Query) (s : Table) (t : Atom) :=
  let x := t.left
  let y := t.right
  let (l,r) := exchange t.less t.negated (range q s x) (range q s y)
  constrain q y r (constrain q x l s)

private theorem visit_ok {q a s t} (stmt : Statement q a) (good : Good s a)
    (hit : t ∈ q.atoms) : Good (visit q s t) a := by
  obtain ⟨x,y⟩ := exchange_ok (range_ok stmt good t.left) (range_ok stmt good t.right)
    (stmt.2.2 t hit)
  exact constrain_ok stmt (constrain_ok stmt good x) y

private theorem sweep {α} {xs : List α} {a : Array Int} {f : Table → α → Table} {s : Table}
    (init : Good s a) (step : ∀ t ∈ xs, ∀ old, Good old a → Good (f old t) a) :
    Good (xs.foldl f s) a := by
  induction xs generalizing s with
  | nil => exact init
  | cons h xs ih =>
    exact ih (step h (by simp) _ init) (fun x m => step x (List.mem_cons_of_mem _ m))

-- A new endpoint, a sign test, or the exclusion of zero can unlock
-- an inverse. Waking on every numerical improvement would chase cycles
-- like x < y < x for as many rounds as the initial interval is wide.
private def missing : Option Int → Nat
  | none => 3
  | some x => if x < 0 then 2 else if x = 0 then 1 else 0

private def gaps (d : Domain) :=
  missing d.low + missing (d.high.map (-·)) + if 0 ∈ d.excluded then 0 else 1

private theorem meet_gaps (l r : Domain) : gaps (meet l r) ≤ gaps l := by
  have lo : missing (meet l r).low ≤ missing l.low := by
    cases h : l.low <;> cases k : r.low <;> simp [meet,combine,h,k,missing] <;> grind
  have hi : missing ((meet l r).high.map (-·)) ≤ missing (l.high.map (-·)) := by
    cases h : l.high <;> cases k : r.high <;> simp [meet,combine,h,k,missing] <;> grind
  unfold gaps
  by_cases h : 0 ∈ l.excluded <;> simp [meet,h] at * <;> grind

private def Refines (s t : Table) := ∀ i, gaps (atSlot t i) ≤ gaps (atSlot s i)

private theorem constrain_refines (q : Query) (e : Expr) (d : Domain) (s : Table) :
    Refines s (constrain q e d s) := by
  induction e generalizing s d with
  | lit => exact fun _ => Nat.le_refl _
  | arg i =>
    intro j
    simp only [constrain,narrow,atSlot,Std.HashMap.getElem?_insert]
    split
    · rename_i hit
      rw [← beq_iff_eq.mp hit]
      exact meet_gaps _ _
    · exact Nat.le_refl _
  | bin _ _ _ ih ik =>
    intro i
    rw [constrain]
    exact Nat.le_trans (ik _ _ i) (ih _ _ i)

private theorem visit_refines (q s t) : Refines s (visit q s t) := by
  intro i
  unfold visit
  exact Nat.le_trans (constrain_refines _ _ _ _ i) (constrain_refines _ _ _ _ i)

-- Incidence is keyed by original variables. Repeated or shared arguments
-- within the same atom must subscribe only once.
private def collect (q : Query) : Expr → List Nat → List Nat
  | .arg i, acc => slot q i :: acc
  | .lit _, acc => acc
  | .bin _ x y, acc => collect q x (collect q y acc)

private def ports (q : Query) (t : Atom) :=
  (collect q t.left (collect q t.right [])).eraseDups

private abbrev Job (q : Query) := { t // t ∈ q.atoms.toList }
private abbrev Listeners (q : Query) := Std.HashMap Nat (List (Job q))

private def listen (q : Query) : Listeners q :=
  q.atoms.toList.attach.foldl (fun index (t : Job q) =>
    (ports q t).foldl (fun m i => m.insert i (t :: m.getD i [])) index) ∅

-- The total number of information gaps on incident variables is a
-- termination measure only. Execution consults the current atom's ports.
private def potential (s : Table) (xs : List Nat) :=
  (xs.map (fun i => gaps (atSlot s i))).sum

private theorem progress {s t} (fit : Refines s t) (xs) :
    potential t xs ≤ potential s xs ∧
    ∀ i ∈ xs, gaps (atSlot t i) < gaps (atSlot s i) → potential t xs < potential s xs := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons i xs ih =>
    simp only [potential,List.map_cons,List.sum_cons]
    refine ⟨Nat.add_le_add (fit i) ih.1,?_⟩
    intro j hj less
    rcases List.mem_cons.mp hj with rfl | hit
    · exact Nat.add_lt_add_of_lt_of_le less ih.1
    · exact Nat.add_lt_add_of_le_of_lt (fit _) (ih.2 j hit less)

private def snapshot (q : Query) (e : Atom) (s : Table) :=
  (ports q e).map fun i => (i,gaps (atSlot s i))

private def changes (before : List (Nat × Nat)) (t : Table) :=
  before.filter fun p => decide (gaps (atSlot t p.1) < p.2)

private def run (q : Query) (listeners : Listeners q) : List (Job q) → Table → Table
  | [],s => s
  | job::todo,s =>
    let before := snapshot q job s
    let t := visit q s job
    match _fired : changes before t with
    | [] => run q listeners todo t
    | i::is => run q listeners ((i::is).foldl (fun jobs i => listeners.getD i.1 [] ++ jobs) todo) t
termination_by todo s => (potential s (q.atoms.toList.flatMap (ports q)),todo.length)
decreasing_by
  · exact Prod.Lex.right' _ (progress (visit_refines _ _ _) _).1 (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have first := List.mem_filter.mp (show i ∈ changes before t by rw [_fired]; simp)
    obtain ⟨j,port,eq⟩ := List.mem_map.mp first.1
    rw [← eq] at first
    exact (progress (visit_refines _ _ _) _).2 j
      (List.mem_flatMap.mpr ⟨_,job.property,port⟩) (of_decide_eq_true first.2)

private theorem run_ok {q a s} (stmt : Statement q a) (good : Good s a)
    (listeners : Listeners q) (jobs) : Good (run q listeners jobs s) a := by
  induction jobs,s using run.induct q listeners with
  | case1 => rwa [run]
  | case2 job _ _ _ _ fired ih | case3 job _ _ _ _ _ _ fired ih =>
    rw [run]
    rw [fired]
    exact ih (visit_ok stmt good (Array.mem_toList_iff.mp job.property))

def infer (q : Query) (seed : Arg → Domain) : Table :=
  let s := q.args.toList.foldl (fun acc arg => narrow acc arg.origin (seed arg)) ∅
  if s.toList.all (fun (_,d) => d.low.isSome && d.high.isSome) then s
  else run q (listen q) q.atoms.toList.attach s

private theorem infer_good {q a seed} (stmt : Statement q a)
    (initial : ∀ {arg x}, (arg,x) ∈ q.args.zip a → Domain.allows (seed arg) x) :
    Good (infer q seed) a := by
  have empty : Good ∅ a := by simp [Good,atSlot,top,Domain.allows]
  have seeded : Good (q.args.toList.foldl
      (fun acc arg => narrow acc arg.origin (seed arg)) (∅ : Table)) a := by
    apply sweep empty
    intro t ht s good
    have member : t ∈ (q.args.zip a).toList.map Prod.fst := by
      simpa [List.map_fst_zip,stmt.1] using ht
    obtain ⟨⟨v,z⟩,hit,eq⟩ := List.mem_map.mp member
    obtain rfl : v = t := eq
    have pair := Array.mem_toList_iff.mp hit
    have val : a[v.origin]? = some z := (stmt.2.1 _ pair).2.1
    exact narrow_ok good (by rw [val]; exact initial pair)
  simp only [infer]
  split
  · exact seeded
  · exact run_ok stmt seeded _ _

theorem infer_slot {q a seed} (stmt : Statement q a)
    (initial : ∀ {arg x}, (arg,x) ∈ q.args.zip a → Domain.allows (seed arg) x) (i : Nat) :
    (atSlot (infer q seed) i).allows (a[i]?.getD 0) :=
  infer_good stmt initial i

theorem infer_ok {q a seed} (stmt : Statement q a)
    (initial : ∀ {arg x}, (arg,x) ∈ q.args.zip a → Domain.allows (seed arg) x)
    {arg x} (mem : (arg,x) ∈ q.args.zip a) : (atSlot (infer q seed) arg.origin).allows x := by
  have val : a[arg.origin]? = some x := (stmt.2.1 _ mem).2.1
  simpa only [val,Option.getD_some] using infer_good stmt initial arg.origin

-- Read the consequences for either endpoint of a relation, including
-- expressions whose value has no dedicated column in the census.
def targets (q : Query) (s : Table) (t : Atom) :=
  exchange t.less t.negated (range q s t.left) (range q s t.right)

theorem targets_ok {q a seed} (stmt : Statement q a)
    (initial : ∀ {arg x}, (arg,x) ∈ q.args.zip a → Domain.allows (seed arg) x)
    {t} (mem : t ∈ q.atoms) :
    let ab := targets q (infer q seed) t
    ab.1.allows (t.left.eval a) ∧ ab.2.allows (t.right.eval a) := by
  have good := infer_good stmt initial
  exact exchange_ok (range_ok stmt good t.left) (range_ok stmt good t.right) (stmt.2.2 t mem)

#print axioms infer_slot
#print axioms leftBound_ok
#print axioms targets_ok
#print axioms infer_ok
end No.ScalarBounds
