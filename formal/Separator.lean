import Record

/- Cutting the incidence graph fixes one original wire and all literals.
   Ownership assigns every other wire, including hidden choices, to exactly
   one component. A component can also contain only pinned obligations. -/
namespace No.Separator
open Record

-- Canonical off-plan values agree with Record.values. This prevents
-- padding or another component's private coordinates adding multiplicity.
def Fits (p : Plan) (v : Values) : Prop :=
  ∀ i, v i < 2^p.width ∧
    (p.slots[i]? ≠ some none → v i = p.slots[i]?.join.getD 0)

def Scoped (p : Plan) := ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length

private theorem fixed {ws data xs} (b : Binds ws data xs) (i : Nat)
    (h : ws[i]? ≠ some none) : values xs i = ws[i]?.join.getD 0 := by
  induction b generalizing i with
  | nil => simp [values]
  | constant _ ih | variableSlot _ ih =>
    cases i with
    | zero => simp_all [values]
    | succ i => simpa [values] using ih i (by simpa using h)

private theorem fill_exists {ws : Slots} {xs : List Nat}
    (len : xs.length = ws.length)
    (ok : ∀ (i k : Nat), ws[i]? = some (some k) → xs[i]? = some k) :
    ∃ data, Binds ws data xs := by
  induction ws generalizing xs with
  | nil => exact ⟨[], by simp at len; subst xs; exact .nil⟩
  | cons w ws ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨rest,b⟩ := ih (xs := xs) (by simpa using len)
        (fun i k h => ok (i+1) k (by simpa using h))
      cases w with
      | none => exact ⟨x :: rest, .variableSlot b⟩
      | some k =>
        have eq : x = k := by simpa using ok 0 k rfl
        subst x
        exact ⟨rest, .constant b⟩

theorem checked_iff {p : Plan} (scope : Scoped p) (v : Values) :
    (∃ data xs, prepare p data = some xs ∧ check p data = true ∧ v = values xs) ↔
    Fits p v ∧ Accept p.gates v := by
  constructor
  · rintro ⟨data,xs,ready,ok,rfl⟩
    obtain ⟨b,ranges⟩ := prepare_iff.mp ready
    rw [check, ready, List.all_eq_true] at ok
    refine ⟨fun i => ⟨?_,fixed b i⟩, fun g hg => (test_iff _ g).mp (ok g hg)⟩
    by_cases h : i < xs.length
    · simpa [values,h] using ranges.1 _ (List.getElem_mem h)
    · simpa [values,List.getElem?_eq_none (Nat.le_of_not_lt h)] using
        Nat.pow_pos (n := p.width) (show 0 < 2 by decide)
  · rintro ⟨fits,ok⟩
    let xs := List.ofFn (fun i : Fin p.slots.length => v i)
    have len : xs.length = p.slots.length := by simp [xs]
    have eq : v = values xs := by
      funext i
      by_cases h : i < p.slots.length
      · simp [values,xs,h]
      · have miss := List.getElem?_eq_none (l := p.slots) (Nat.le_of_not_lt h)
        simpa [values,xs,h,miss] using (fits i).2 (by simp [miss])
    obtain ⟨data,b⟩ := fill_exists len (by
      intro i k h
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
      have same := (fits i).2 (by simp [h])
      rw [h] at same
      simpa [xs,lt] using same)
    have range : InRange p xs := by
      refine ⟨?_, by rw [len]; exact scope⟩
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (fits i).1
    exact ⟨data,xs,prepare_iff.mpr ⟨b,range⟩,check_iff.mpr ⟨xs,b,range,eq ▸ ok⟩,eq⟩

-- The permutation counts gate occurrences even when two gates are equal.
-- A factor may read each of its ports repeatedly and in arbitrary order.
structure Cut (p : Plan) (n : Nat) where
  wire : Nat
  owner : Nat → Fin n
  part : Fin n → List Gate
  cover : ((List.finRange n).flatMap part).Perm p.gates
  ports : ∀ j, ∀ g ∈ part j, ∀ i ∈ g.reads,
    owner i = j ∨ i = wire ∨ p.slots[i]? ≠ some none

variable {p : Plan} {n : Nat} (d : Cut p n)

def restrict (v : Values) (j : Fin n) : Values := fun i =>
  if d.owner i = j ∨ i = d.wire ∨ p.slots[i]? ≠ some none then v i else 0

def join (w : Fin n → Values) : Values := fun i => w (d.owner i) i

def Part (s : Nat) (j : Fin n) (w : Values) :=
  Fits p w ∧ w d.wire = s ∧ Accept (d.part j) w ∧ restrict d w j = w

-- The local product at a fixed separator has one row per global
-- assignment. Hidden coordinates need not be determined by the separator.
theorem join_restrict (v : Values) : join d (restrict d v) = v := by
  funext i
  simp [join,restrict]

private theorem shared {s} {w : Fin n → Values} (ok : ∀ j, Part d s j (w j))
    (j : Fin n) (i : Nat)
    (h : d.owner i = j ∨ i = d.wire ∨ p.slots[i]? ≠ some none) :
    w j i = join d w i := by
  rcases h with rfl | rfl | fixedSlot
  · rfl
  · exact (ok j).2.1.trans (ok (d.owner d.wire)).2.1.symm
  · exact ((ok j).1 i).2 fixedSlot |>.trans (((ok (d.owner i)).1 i).2 fixedSlot).symm

theorem restrict_join {s} {w : Fin n → Values} (ok : ∀ j, Part d s j (w j)) :
    restrict d (join d w) = w := by
  funext j i
  by_cases h : d.owner i = j ∨ i = d.wire ∨ p.slots[i]? ≠ some none
  · exact (if_pos h).trans (shared d ok j i h).symm
  · exact (if_neg h).trans ((if_neg h).symm.trans (congrFun (ok j).2.2.2 i))

theorem split {v : Values} (fits : Fits p v) (ok : Accept p.gates v) :
    ∀ j, Part d (v d.wire) j (restrict d v j) := by
  intro j
  refine ⟨fun i => ⟨?_,?_⟩,by simp [restrict],?_,?_⟩
  · unfold restrict
    split
    · exact (fits i).1
    · exact Nat.pow_pos (by decide)
  · intro fixedSlot
    simpa [restrict, fixedSlot] using (fits i).2 fixedSlot
  · intro g hg
    have mem : j ∈ List.finRange n := List.mem_iff_getElem.mpr ⟨j.val,by simp, by simp⟩
    apply (congr_gate (v := v) g ?_).mp (ok g (d.cover.mem_iff.mp
      (List.mem_flatMap.mpr ⟨j,mem,hg⟩)))
    intro i hi
    simp [restrict,d.ports j g hg i hi]
  · funext i
    unfold restrict
    split <;> rfl

theorem assemble {s} {w : Fin n → Values} (ok : ∀ j, Part d s j (w j)) :
    Fits p (join d w) ∧ join d w d.wire = s ∧ Accept p.gates (join d w) := by
  refine ⟨fun i => (ok (d.owner i)).1 i,(ok (d.owner d.wire)).2.1,?_⟩
  intro g hg
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp (d.cover.mem_iff.mpr hg)
  exact (congr_gate g (fun i hi => shared d ok j i (d.ports j g mem i hi))).mp ((ok j).2.2.1 g mem)

theorem check_join (scope : Scoped p) {s} {w : Fin n → Values} (ok : ∀ j, Part d s j (w j)) :
    ∃ data xs, prepare p data = some xs ∧ check p data = true ∧ join d w = values xs :=
  (checked_iff scope _).mpr ⟨(assemble d ok).1,(assemble d ok).2.2⟩

theorem no_loss (scope : Scoped p) (s : Nat) :
    (∃ data xs, prepare p data = some xs ∧ check p data = true ∧ values xs d.wire = s) ↔
      ∃ w : Fin n → Values, ∀ j, Part d s j (w j) := by
  constructor
  · rintro ⟨data,xs,ready,ok,rfl⟩
    obtain ⟨fits,valid⟩ := (checked_iff scope _).mp ⟨data,xs,ready,ok,rfl⟩
    exact ⟨_,split d fits valid⟩
  · rintro ⟨w,h⟩
    obtain ⟨data,xs,ready,ok,eq⟩ := check_join d scope h
    exact ⟨data,xs,ready,ok,eq ▸ (assemble d h).2.1⟩


-- A projected condition may be necessary without being sufficient.
-- Keep every original obligation and use the outer support for refutation.
def Supports (p : Plan) (gs : List Gate) (i : Nat) (a : Nat → Prop) :=
  ∀ v, Fits p v → Accept gs v → a (v i)

theorem Supports.meet {gs i a b} (ha : Supports p gs i a) (hb : Supports p gs i b) :
    Supports p gs i (fun x => a x ∧ b x) :=
  fun v fits ok => ⟨ha v fits ok, hb v fits ok⟩

theorem Supports.alias {gs i j a} (h : Supports p gs i a) (g : .eq i j ∈ gs) :
    Supports p gs j a := by
  intro v fits ok
  have eq : v i = v j := ok _ g
  exact eq ▸ h v fits ok

theorem Supports.omit {gs i j k} (h : Supports p gs j (· = k)) (g : .ne i j ∈ gs) :
    Supports p gs i (· ≠ k) := by
  intro v fits ok
  have ne : v i ≠ v j := ok _ g
  exact h v fits ok ▸ ne

theorem project_exclusion (scope : Scoped p)
    {s j test} (safe : Supports p (d.part j) d.wire test) (excluded : ¬test s) :
    ¬ ∃ data xs, prepare p data = some xs ∧ check p data = true ∧ values xs d.wire = s := by
  intro h
  obtain ⟨w,valid⟩ := (no_loss d scope s).mp h
  obtain ⟨fits,eq,ok,_⟩ := valid j
  exact excluded (eq ▸ safe _ fits ok)

-- A conditional projection records only the gate occurrences and the
-- original wire assignments used in its replay. Other assignments can
-- be added, removed or changed when this inference is reused.
abbrev Pins := List (Nat × Nat)

def Pinned (pins : Pins) (v : Values) :=
  ∀ q ∈ pins, v q.1 = q.2

def Conditional (p : Plan) (gs : List Gate) (pins : Pins) (i : Nat) (a : Nat → Prop) :=
  ∀ v, Fits p v → Accept gs v → Pinned pins v → a (v i)

theorem Supports.unconditional {gs i a} (h : Supports p gs i a) :
    Conditional p gs [] i a := fun v fits ok _ => h v fits ok

theorem Conditional.pin (p : Plan) (i x : Nat) :
    Conditional p [] [(i,x)] i (· = x) :=
  fun _ _ _ fixed => fixed (i,x) (by simp)

theorem Conditional.weaken {gs pins i a b} (h : Conditional p gs pins i a)
    (sound : ∀ x, a x → b x) : Conditional p gs pins i b :=
  fun v fits ok fixed => sound _ (h v fits ok fixed)

theorem Conditional.reuse {gs hs old now i a} (h : Conditional p gs old i a)
    (gates : gs ⊆ hs) (pins : old ⊆ now) : Conditional p hs now i a :=
  fun v fits ok fixed => h v fits (fun g hg => ok g (gates hg))
    (fun q hq => fixed q (pins hq))

theorem Conditional.meet {gs hs left right i a b}
    (ha : Conditional p gs left i a) (hb : Conditional p hs right i b) :
    Conditional p (gs ++ hs) (left ++ right) i (fun x => a x ∧ b x) := by
  intro v fits ok fixed
  exact ⟨ha.reuse (by simp) (by simp) v fits ok fixed,
    hb.reuse (by simp) (by simp) v fits ok fixed⟩

-- The current case need only extend the pins read by this component.
-- Excluding a cut value then rules out every checked record in that
-- case, including all completions of unobserved private coordinates.
theorem pinned_exclusion (scope : Scoped p) {j : Fin n} {used required now test s}
    (reason : Conditional p used required d.wire test)
    (gates : used ⊆ d.part j) (pins : required ⊆ now)
    (excluded : ¬test s) :
    ¬ ∃ data xs, prepare p data = some xs ∧ check p data = true ∧
        Pinned now (values xs) ∧ values xs d.wire = s := by
  rintro ⟨data,xs,ready,ok,fixed,rfl⟩
  have included : d.part j ⊆ p.gates := by
    intro g hg
    have mem : j ∈ List.finRange n := List.mem_iff_getElem.mpr ⟨j.val, by simp, by simp⟩
    exact d.cover.mem_iff.mp (List.mem_flatMap.mpr ⟨j,mem,hg⟩)
  obtain ⟨fits,valid⟩ := (checked_iff scope _).mp ⟨data,xs,ready,ok,rfl⟩
  exact excluded (reason.reuse (fun _ h => included (gates h)) pins _ fits valid fixed)

namespace Difference

-- The wire still names an original natural slot. Its signed view and
-- the offsets on edges are mathematical integers.
inductive View where
  | pos (wire : Nat)
  | neg (wire : Nat)

def View.eval (v : Values) : View → Int
  | .pos x => v x
  | .neg x => -(v x : Int)

def View.flip : View → View
  | .pos x => .neg x
  | .neg x => .pos x

private theorem flip_eval (v : Values) (a : View) : a.flip.eval v = -a.eval v := by
  cases a <;> simp [View.eval, View.flip]

-- Reversing a bounded subtraction gives an addition gate. Either
-- summand can supply the conditional bound for the same occurrence.
def SumAt (gs : List Gate) (i x y z : Nat) :=
  gs[i]? = some (.add x y z) ∨ gs[i]? = some (.add y x z)

-- An edge i a b k asserts b ≤ a + k using gate number i and the
-- recorded bounds. The two bounds in a between guard lower to two le gates.
inductive Edge (p : Plan) (gs : List Gate) (pins : Pins) :
    Nat → View → View → Int → Prop where
  | le {i x y} : gs[i]? = some (.le x y) → Edge p gs pins i (.pos y) (.pos x) 0
  | lt {i x y} : gs[i]? = some (.lt x y) → Edge p gs pins i (.pos y) (.pos x) (-1)
  | eq {i x y} : (gs[i]? = some (.eq x y) ∨ gs[i]? = some (.eq y x)) →
      Edge p gs pins i (.pos y) (.pos x) 0
  | addHi {i x y z k} : SumAt gs i x y z → Conditional p gs pins y (· ≤ k) →
      Edge p gs pins i (.pos x) (.pos z) k
  | addLo {i x y z k} : SumAt gs i x y z → Conditional p gs pins y (k ≤ ·) →
      Edge p gs pins i (.pos z) (.pos x) (-(k : Int))
  | sumHi {i x y z k} : SumAt gs i x y z → Conditional p gs pins z (· ≤ k) →
      Edge p gs pins i (.neg y) (.pos x) k
  | sumLo {i x y z k} : SumAt gs i x y z → Conditional p gs pins z (k ≤ ·) →
      Edge p gs pins i (.pos y) (.neg x) (-(k : Int))
  | reflect {i a b k} : Edge p gs pins i a b k → Edge p gs pins i b.flip a.flip k

theorem Edge.bound {gs pins i a b k v} (edge : Edge p gs pins i a b k)
    (fits : Fits p v) (ok : Accept gs v) (fixed : Pinned pins v) :
    b.eval v ≤ a.eval v + k := by
  have read : ∀ {j : Nat} {g : Gate}, gs[j]? = some g → g.holds v := by
    intro j g found
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp found
    exact ok g (eq ▸ List.getElem_mem lt)
  have add : ∀ {j x y z}, SumAt gs j x y z → v x + v y = v z := by
    intro j x y z h
    rcases h with h | h
    · exact read h
    · exact (Nat.add_comm _ _).trans (read h)
  induction edge with
  | le h | lt h =>
    have := read h
    simp only [Gate.holds, View.eval] at *
    omega
  | eq h =>
    rcases h with h | h <;> have := read h <;>
      simp only [Gate.holds, View.eval] at * <;> omega
  | addHi h bound | addLo h bound | sumHi h bound | sumLo h bound =>
    have sum := add h
    have := bound v fits ok fixed
    simp only [View.eval]
    omega
  | reflect _ ih =>
    rw [flip_eval, flip_eval]
    omega

-- The path records gate occurrences in traversal order. Each step
-- starts at exactly the previous signed endpoint.
inductive Path (p : Plan) (gs : List Gate) (pins : Pins) :
    List Nat → View → View → Int → Prop where
  | nil {a} : Path p gs pins [] a a 0
  | cons {i a b c k l rest} : Edge p gs pins i a b k → Path p gs pins rest b c l →
      Path p gs pins (i :: rest) a c (k + l)

theorem Path.bound {gs pins ids a b k v} (path : Path p gs pins ids a b k)
    (fits : Fits p v) (ok : Accept gs v) (fixed : Pinned pins v) :
    b.eval v ≤ a.eval v + k := by
  induction path with
  | nil => omega
  | cons step _ ih =>
    have := step.bound fits ok fixed
    omega

theorem Path.reject (scope : Scoped p) {required now ids a k}
    (loop : Path p p.gates required ids a a k) (negative : k < 0)
    (retained : required ⊆ now) :
    ¬ ∃ data xs, prepare p data = some xs ∧ check p data = true ∧ Pinned now (values xs) := by
  rintro ⟨data,xs,ready,ok,fixed⟩
  obtain ⟨fits,valid⟩ := (checked_iff scope _).mp ⟨data,xs,ready,ok,rfl⟩
  have := loop.bound fits valid (fun q h => fixed q (retained h))
  omega

end Difference

structure Interval where
  lo : Nat
  hi : Nat

def Interval.has (a : Interval) (x : Nat) := a.lo ≤ x ∧ x ≤ a.hi

-- A parameter used only in comparisons observes its order relative to
-- the independent interval of the other operands.
def Interval.observe (a : Interval) (n : Nat) :=
  if n < a.lo then a.lo - 1 else if a.hi < n then a.hi + 1 else n

theorem Interval.observe_order {a : Interval} {z} (hz : a.has z) (n : Nat) :
    (a.observe n < z ↔ n < z) ∧ (z < a.observe n ↔ z < n) := by
  unfold Interval.has at hz
  unfold observe
  split
  · omega
  · split <;> omega

theorem Interval.observe_fits {a : Interval} {n width}
    (lo : a.lo < 2^width) (bound : n < 2^width) : a.observe n < 2^width := by
  unfold observe
  split
  · omega
  · split <;> omega

theorem Interval.observe_idem {a : Interval} (valid : a.lo ≤ a.hi) (n : Nat) :
    a.observe (a.observe n) = a.observe n := by
  unfold observe
  grind

def Guarded (p : Plan) (gs : List Gate) (pins : Pins) (i : Nat) (a : Interval) :=
  ∀ g ∈ gs, i ∈ g.reads → ∃ j, j ≠ i ∧ Conditional p gs pins j a.has ∧
    (g = .lt i j ∨ g = .lt j i ∨ g = .le i j ∨ g = .le j i ∨
     g = .ne i j ∨ g = .ne j i)

-- Transport the full row, changing exactly the parameter column. The
-- bounds must be justified without assuming the old parameter value.
theorem Guarded.transport {gs pins i a v w}
    (guards : Guarded p gs pins i a) (slot : p.slots[i]? = some none)
    (bound : w i < 2^p.width) (agree : ∀ j, j ≠ i → w j = v j)
    (same : Reads gs i → a.observe (v i) = a.observe (w i))
    (fits : Fits p v) (ok : Accept gs v) (fixed : Pinned pins v) :
    Fits p w ∧ Accept gs w := by
  constructor
  · intro j
    by_cases e : j = i
    · subst j
      exact ⟨bound, fun h => (h slot).elim⟩
    · rw [agree j e]
      exact fits j
  intro g hg
  have old := ok g hg
  by_cases read : i ∈ g.reads
  · obtain ⟨j,ne,support,kind⟩ := guards g hg read
    have mem := support v fits ok fixed
    have left := Interval.observe_order mem (v i)
    have right := Interval.observe_order mem (w i)
    rw [same ⟨g,hg,read⟩] at left
    have peer := agree j ne
    rcases kind with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Gate.holds] at old ⊢ <;> omega
  exact (congr_gate g (fun j hj => agree j (by rintro rfl; exact read hj))).mpr old

def replace (v : Values) (i x : Nat) : Values := fun j => if j = i then x else v j

theorem Pinned.cons {i x pins v} :
    Pinned ((i,x) :: pins) v ↔ v i = x ∧ Pinned pins v := by
  simp [Pinned]

-- Every coordinate except the live pin stays fixed. Replacing its
-- observed value with the original value is invertible on pinned rows.
theorem Guarded.repin {gs pins i a x y v}
    (guards : Guarded p gs pins i a) (slot : p.slots[i]? = some none)
    (fresh : ∀ q ∈ pins, q.1 ≠ i) (bound : y < 2^p.width)
    (same : Reads gs i → a.observe x = a.observe y)
    (fits : Fits p v) (ok : Accept gs v) (fixed : Pinned ((i,x) :: pins) v) :
    let w := replace v i y
    Fits p w ∧ Accept gs w ∧ Pinned ((i,y) :: pins) w ∧ replace w i x = v := by
  obtain ⟨raw,kept⟩ := Pinned.cons.mp fixed
  have agree : ∀ j, j ≠ i → replace v i y j = v j := fun j ne => by simp [replace,ne]
  obtain ⟨fit,valid⟩ := guards.transport slot (w := replace v i y) (by simpa [replace])
    agree (fun h => by simpa [replace,raw] using same h) fits ok kept
  refine ⟨fit,valid,Pinned.cons.mpr ⟨by simp [replace],?_⟩,?_⟩
  · exact fun q h => (agree _ (fresh q h)).trans (kept q h)
  · funext j
    by_cases eq : j = i <;> simp [replace,eq,raw]

-- In particular, a completely exhausted empty table yields the constant
-- False conclusion. An unfinished search supplies no such premise.
theorem Conditional.reobserve {gs pins i a x y cut test}
    (reason : Conditional p gs ((i,x) :: pins) cut test)
    (guards : Guarded p gs pins i a) (slot : p.slots[i]? = some none)
    (fresh : ∀ q ∈ pins, q.1 ≠ i) (other : cut ≠ i)
    (bound : x < 2^p.width) (same : a.observe y = a.observe x) :
    Conditional p gs ((i,y) :: pins) cut test := by
  intro v fits ok fixed
  obtain ⟨fit,valid,updated,_⟩ := guards.repin slot fresh bound (fun _ => same) fits ok fixed
  simpa [replace,other] using reason _ fit valid updated

-- Absence on just the observed binding transfers to every supplied
-- value in its class. In particular this does not permit removing a pin.
theorem Guarded.empty {gs pins i a n cut} (other : cut ≠ i)
    (guards : Guarded p gs pins i a) (slot : p.slots[i]? = some none)
    (fresh : ∀ q ∈ pins, q.1 ≠ i)
    (valid : a.lo ≤ a.hi) (low : a.lo < 2^p.width) (bound : n < 2^p.width)
    (absent : ¬ ∃ v, Fits p v ∧ Accept gs v ∧ Pinned ((i,a.observe n) :: pins) v) :
    ¬ ∃ v, Fits p v ∧ Accept gs v ∧ Pinned ((i,n) :: pins) v := by
  have reason : Conditional p gs ((i,a.observe n) :: pins) cut (fun _ => False) :=
    fun v fits ok fixed => absent ⟨v,fits,ok,fixed⟩
  rintro ⟨v,fits,ok,fixed⟩
  exact reason.reobserve guards slot fresh other (a.observe_fits low bound)
    (a.observe_idem valid n).symm v fits ok fixed

-- Ordered nonempty intervals with consecutive endpoints. The final
-- endpoint is the checked upper bound, including at a width boundary.
def Partition : List Interval → Nat → Nat → Prop
  | [], lo, hi => lo = hi + 1
  | a :: tail, lo, hi => a.lo = lo ∧ a.lo ≤ a.hi ∧ Partition tail (a.hi + 1) hi

private theorem Partition.lower {cells lo hi} (ok : Partition cells lo hi) :
    ∀ c ∈ cells, lo ≤ c.lo := by
  induction cells generalizing lo with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨first, valid, rest⟩ := ok
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · omega
    · have := ih rest c h
      omega

-- Exactly one branch covers a given private value. Images at another
-- wire may overlap even when private choices are disjoint.
theorem Partition.unique {cells lo hi x} (ok : Partition cells lo hi)
    (hx : lo ≤ x ∧ x ≤ hi) :
    ∃ a ∈ cells, a.has x ∧ ∀ b ∈ cells, b.has x → b = a := by
  induction cells generalizing lo with
  | nil => simp [Partition] at ok; omega
  | cons a tail ih =>
    obtain ⟨first, valid, rest⟩ := ok
    by_cases left : x ≤ a.hi
    · refine ⟨a, by simp, ⟨by omega, left⟩, ?_⟩
      intro b hb inside
      rcases List.mem_cons.mp hb with rfl | h
      · rfl
      · have := rest.lower b h
        unfold Interval.has at inside
        omega
    · obtain ⟨b, member, inside, unique⟩ := ih rest (by omega)
      refine ⟨b, by simp [member], inside, ?_⟩
      intro c hc here
      rcases List.mem_cons.mp hc with rfl | h
      · exact (left here.2).elim
      · exact unique c h here

-- Every branch is checked under just the original pins and the private
-- interval assumption. Removing that assumption requires the whole union.
theorem Conditional.discharge {gs pins x y cells} {a : Interval} {image : Interval → Nat → Prop}
    (bound : Conditional p gs pins x a.has)
    (cover : Partition cells a.lo a.hi)
    (branches : ∀ c ∈ cells, ∀ z, c.has z →
      Conditional p gs ((x,z) :: pins) y (image c)) :
    Conditional p gs pins y (fun t => ∃ c ∈ cells, image c t) := by
  intro v fits ok fixed
  obtain ⟨c, hc, inside, _⟩ := cover.unique (bound v fits ok fixed)
  refine ⟨c, hc, branches c hc (v x) inside v fits ok ?_⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · rfl
  · exact fixed q h

def covered (xs : List Interval) (x : Nat) := ∃ a ∈ xs, a.has x

structure Summary where
  hull : Interval
  spans : List Interval
  residues : Nat → Prop

def Summary.has (a : Summary) (m x : Nat) :=
  a.hull.has x ∧ covered a.spans x ∧ a.residues (x % m)

inductive Op where
  | add | sub | mul

-- Bounded subtraction has an exact, reversed addition gate.
def Op.gate (x y z : Nat) : Op → Gate
  | .add => .add x y z
  | .sub => .add z y x
  | .mul => .mul x y z

-- Operands have already been intersected with the natural range.
-- Preserve a negative upper endpoint for subtraction until intersection.
def Op.image (a b : Interval) : Op → Nat → Prop
  | .add => Interval.has ⟨a.lo + b.lo, a.hi + b.hi⟩
  | .sub => fun x => (a.lo : Int) - b.hi ≤ x ∧ (x : Int) ≤ (a.hi : Int) - b.lo
  | .mul => Interval.has ⟨a.lo * b.lo, a.hi * b.hi⟩

example : ¬Op.sub.image ⟨1,2⟩ ⟨4,4⟩ 0 := by simp [Op.image]

def Op.compatible (m a b c : Nat) : Op → Prop
  | .add => (a+b)%m = c
  | .sub => (c+b)%m = a
  | .mul => (a*b)%m = c

theorem image_sound {v x y z a b} {op : Op}
    (ok : (op.gate x y z).holds v) (left : Interval.has a (v x))
    (right : Interval.has b (v y)) : op.image a b (v z) := by
  cases op <;> simp [Op.gate,Gate.holds,Op.image,Interval.has] at *
  · omega
  · omega
  · rw [← ok]
    exact ⟨Nat.mul_le_mul left.1 right.1,Nat.mul_le_mul left.2 right.2⟩

theorem residue_sound {v x y z} {op : Op}
    (ok : (op.gate x y z).holds v) (m : Nat) :
    op.compatible m (v x % m) (v y % m) (v z % m) := by
  cases op <;> simp only [Op.gate,Gate.holds,Op.compatible] at ok ⊢
  · rw [← Nat.add_mod, ok]
  · rw [← Nat.add_mod, ok]
  · rw [← Nat.mul_mod, ok]

-- Keep the two one-sided images separately. Neither a Cartesian product
-- of spans nor independence of the operands is needed to justify a cut.
def Op.project (m : Nat) (a b : Summary) (op : Op) (z : Nat) :=
  op.image a.hull b.hull z ∧
  (∃ l r, a.residues l ∧ b.residues r ∧ op.compatible m l r (z%m)) ∧
  (∃ i ∈ a.spans, op.image i b.hull z) ∧
  (∃ j ∈ b.spans, op.image a.hull j z)

private theorem project_at {v m x y z} {op : Op} {a b : Summary}
    (h : (op.gate x y z).holds v) (left : a.has m (v x)) (right : b.has m (v y)) :
    op.project m a b (v z) := by
  obtain ⟨hx,⟨i,im,hi⟩,lx⟩ := left
  obtain ⟨hy,⟨j,jm,hj⟩,ly⟩ := right
  exact ⟨image_sound h hx hy, ⟨_,_,lx,ly,residue_sound h m⟩,
    ⟨i,im,image_sound h hi hy⟩, ⟨j,jm,image_sound h hx hj⟩⟩

-- Scan the hull once and keep exactly those points that pass both
-- the disjoint runs and the residue filter. Each survivor is its own run.
open scoped Classical in
noncomputable def Summary.points (a : Summary) (m : Nat) : Summary :=
  let xs := List.range' a.hull.lo (a.hull.hi + 1 - a.hull.lo)
  { a with spans := (xs.filter (fun x => decide (a.has m x))).map (fun x => ⟨x,x⟩) }

private theorem Summary.point {a : Summary} {m i} :
    i ∈ (a.points m).spans ↔ ∃ x, a.has m x ∧ i = ⟨x,x⟩ := by
  simp only [points,List.mem_map,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨_,ok⟩,rfl⟩
    exact ⟨x,ok,rfl⟩
  · rintro ⟨x,ok,rfl⟩
    obtain ⟨lo,hi⟩ := ok.1
    exact ⟨x,⟨⟨lo,by omega⟩,ok⟩,rfl⟩

theorem Summary.points_iff (a : Summary) (m x : Nat) :
    (a.points m).has m x ↔ a.has m x := by
  constructor
  · rintro ⟨_,⟨i,member,inside⟩,_⟩
    obtain ⟨y,ok,rfl⟩ := point.mp member
    have eq : y = x := Nat.le_antisymm inside.1 inside.2
    exact eq ▸ ok
  · intro ok
    exact ⟨ok.1,⟨_,point.mpr ⟨x,ok,rfl⟩,Nat.le_refl _,Nat.le_refl _⟩,ok.2.2⟩

-- Once one operand is fixed, projection of singleton runs is exact
-- relative to the other operand's summary. No independence is assumed.
theorem Summary.fixed_image {a b : Summary} {k m z} (op : Op)
    (fixed : a.hull = ⟨k,k⟩) (hit : a.has m k) :
    op.project m a (b.points m) z ↔
      ∃ x, b.has m x ∧ op.image ⟨k,k⟩ ⟨x,x⟩ z := by
  constructor
  · rintro ⟨_,_,_,i,member,image⟩
    obtain ⟨x,ok,rfl⟩ := point.mp member
    exact ⟨x,ok,fixed ▸ image⟩
  · rintro ⟨x,ok,image⟩
    have hold : (op.gate 0 1 2).holds (values [k,x,z]) := by
      cases op <;> simp [Op.gate,Gate.holds,values,Op.image,Interval.has] at * <;> omega
    exact project_at hold hit ((b.points_iff m x).mpr ok)

theorem Summary.fixed_product {a b : Summary} {k m z}
    (fixed : a.hull = ⟨k,k⟩) (hit : a.has m k) :
    Op.mul.project m a (b.points m) z ↔ ∃ x, b.has m x ∧ k*x = z := by
  rw [fixed_image .mul fixed hit]
  simp [Op.image,Interval.has,Nat.le_antisymm_iff.symm]

theorem project_sound {p gs m x y z} {op : Op} {a b : Summary}
    (gate : ∀ v, Accept gs v → (op.gate x y z).holds v)
    (left : Supports p gs x (a.has m)) (right : Supports p gs y (b.has m)) :
    Supports p gs z (op.project m a b) :=
  fun v fits ok => project_at (gate v ok) (left v fits ok) (right v fits ok)

-- The same transfer composes reasons. This also covers reversed addition
-- for subtraction, retaining just the premises of the two operand bounds.
theorem Conditional.project {gs hs xs ys m x y z} (op : Op) {a b : Summary}
    (left : Conditional p gs xs x (a.has m)) (right : Conditional p hs ys y (b.has m)) :
    Conditional p (op.gate x y z :: (gs ++ hs)) (xs ++ ys) z (op.project m a b) := by
  intro v fits ok fixed
  apply project_at (v := v) (x := x) (y := y) (ok _ (by simp))
  · exact left v fits (fun g hg => ok g (by simp [hg]))
      (fun q hq => fixed q (by simp [hq]))
  · exact right v fits (fun g hg => ok g (by simp [hg]))
      (fun q hq => fixed q (by simp [hq]))

-- One addition supports propagation toward any port, including through
-- an inverse subtraction. No subtraction is silently truncated.
theorem project_add {gs m x y z} {a b c : Summary} (g : .add x y z ∈ gs)
    (hx : Supports p gs x (a.has m)) (hy : Supports p gs y (b.has m))
    (hz : Supports p gs z (c.has m)) :
    Supports p gs z (Op.add.project m a b) ∧
    Supports p gs x (Op.sub.project m c b) ∧
    Supports p gs y (Op.sub.project m c a) := by
  refine ⟨project_sound (fun _ ok => ok _ g) hx hy,
          project_sound (fun _ ok => ok _ g) hz hy, project_sound ?_ hz hx⟩
  intro v ok
  have sum : v x + v y = v z := ok _ g
  exact (Nat.add_comm _ _).trans sum

-- A missing tile excludes its entire translated stride, for any radix
-- and lane count. Two components can use different bases and strides.
theorem skipped_tile {stride lane tile base hole : Nat}
    (width : lane < stride) :
    tile ≠ hole ↔
    ¬(base + stride*hole ≤ base + stride*tile + lane ∧
      base + stride*tile + lane < base + stride*(hole+1)) := by
  rw [Nat.mul_succ]
  constructor
  · intro diff
    rcases Nat.lt_or_gt_of_ne diff with h | h
    · have low := Nat.mul_le_mul_left stride h
      rw [Nat.mul_succ] at low
      omega
    · have high := Nat.mul_le_mul_left stride h
      rw [Nat.mul_succ] at high
      omega
  · rintro skip rfl
    omega

#print axioms checked_iff
#print axioms join_restrict
#print axioms restrict_join
#print axioms split
#print axioms assemble
#print axioms check_join
#print axioms no_loss
#print axioms Supports.meet
#print axioms Supports.alias
#print axioms Supports.omit
#print axioms project_exclusion
#print axioms Supports.unconditional
#print axioms Conditional.pin
#print axioms Conditional.weaken
#print axioms Conditional.reuse
#print axioms Conditional.meet
#print axioms pinned_exclusion
#print axioms Difference.Edge.bound
#print axioms Difference.Path.bound
#print axioms Difference.Path.reject
#print axioms Interval.observe_order
#print axioms Interval.observe_fits
#print axioms Interval.observe_idem
#print axioms Guarded.transport
#print axioms Guarded.repin
#print axioms Guarded.empty
#print axioms Conditional.reobserve
#print axioms Partition.unique
#print axioms Conditional.discharge
#print axioms image_sound
#print axioms residue_sound
#print axioms Summary.points_iff
#print axioms Summary.fixed_image
#print axioms Summary.fixed_product
#print axioms project_sound
#print axioms Conditional.project
#print axioms project_add
#print axioms skipped_tile
end No.Separator
