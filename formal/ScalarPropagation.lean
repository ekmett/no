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

private def meet (l r : Domain) : Domain :=
  ⟨combine max l.low r.low,combine min l.high r.high,
    if 0 ∈ l.excluded ∨ 0 ∈ r.excluded then [0] else []⟩

private theorem meet_ok {l r : Domain} {x} (a : l.allows x) (b : r.allows x) :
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

-- Run a forward and a reverse sweep for query dependencies in either
-- order. The affine forest still transports the resulting intervals.
def infer (q : Query) (seed : Arg → Domain) : Table :=
  let s := q.args.toList.foldl (fun acc arg => narrow acc arg.origin (seed arg)) ∅
  if s.toList.all (fun (_,d) => d.low.isSome && d.high.isSome) then s
  else q.atoms.toList.reverse.foldl (visit q) (q.atoms.toList.foldl (visit q) s)

theorem infer_ok {q a seed} (stmt : Statement q a)
    (initial : ∀ {arg x}, (arg,x) ∈ q.args.zip a → Domain.allows (seed arg) x)
    {arg x} (mem : (arg,x) ∈ q.args.zip a) : (atSlot (infer q seed) arg.origin).allows x := by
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
  have valid : Good (infer q seed) a := by
    simp only [infer]
    split
    · exact seeded
    · exact sweep (sweep seeded (fun _ h _ g => visit_ok stmt g (by simpa using h)))
        (fun _ h _ g => visit_ok stmt g (by simpa using h))
  have val : a[arg.origin]? = some x := (stmt.2.1 _ mem).2.1
  simpa only [val,Option.getD_some] using valid arg.origin

#print axioms infer_ok
end No.ScalarBounds
