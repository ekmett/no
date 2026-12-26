import Record
import Wiring

/- Ordered definitions reconstruct natural-number plans, including
   products of two private inputs. Moving a linear form back through
   the definitions additionally requires an affine region with public
   multipliers. -/
namespace No.AffineTape

inductive Op where
  | add | scaleLeft | mul
  deriving DecidableEq

-- A product keeps its written order, except when the affine sweep
-- moves a public left factor to y. Address x may equal y.
structure Def where
  op : Op
  x : Nat
  y : Nat
  z : Nat

def Def.gate (d : Def) : Gate :=
  match d.op with
  | .add => .add d.x d.y d.z
  | .scaleLeft => .mul d.y d.x d.z
  | .mul => .mul d.x d.y d.z

def Def.result {R : Type} [Add R] [Mul R] (d : Def) (w : Nat → R) : R :=
  match d.op with
  | .add => w d.x + w d.y
  | _ => w d.x * w d.y

theorem Def.holds (d : Def) (w : Values) : d.gate.holds w ↔ w d.z = d.result w := by
  cases d with
  | mk op x y z => cases op <;> simp [gate, Gate.holds, result, Nat.mul_comm, eq_comm]

-- A step can read the boundary and any earlier definitions, never itself
-- or a later definition. No condition on physical address order is needed.
def Ordered : List Def → Prop
  | [] => True
  | d :: ds => d.z ∉ ds.map Def.z ∧ d.x ∉ (d :: ds).map Def.z ∧
      d.y ∉ (d :: ds).map Def.z ∧ Ordered ds

theorem Ordered.nodup {ds} (h : Ordered ds) : (ds.map Def.z).Nodup := by
  induction ds with
  | nil => exact .nil
  | cons _ _ ih => exact List.nodup_cons.mpr ⟨h.1,ih h.2.2.2⟩

-- The producer tests that destinations are distinct from the inputs and
-- unseen in any earlier event. Here only earlier definitions matter.
theorem ordered_of_first_use {ds : List Def}
    (distinct : ∀ d ∈ ds, d.x ≠ d.z ∧ d.y ≠ d.z)
    (fresh : ds.Pairwise (fun a b => b.z ∉ a.gate.reads)) : Ordered ds := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨⟨hx,hy⟩, tail⟩ := List.forall_mem_cons.mp distinct
    obtain ⟨unused, rest⟩ := List.pairwise_cons.mp fresh
    have disjoint (i : Nat) (hi : i ∈ d.gate.reads) : i ∉ ds.map Def.z := by
      intro mem
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
      exact unused b hb hi
    have reads : d.x ∈ d.gate.reads ∧ d.y ∈ d.gate.reads ∧ d.z ∈ d.gate.reads := by
      cases h : d.op <;> simp [Def.gate, h, Gate.reads]
    refine ⟨disjoint _ reads.2.2, ?_, ?_, ih tail rest⟩
    · simpa [hx] using disjoint _ reads.1
    · simpa [hy] using disjoint _ reads.2.1

def Boundary (ds : List Def) (b w : Values) := ∀ i, i ∉ ds.map Def.z → w i = b i

def write {R : Type} [Add R] [Mul R] (d : Def) (b : Nat → R) : Nat → R :=
  fun i => if i = d.z then d.result b else b i

def replay {R : Type} [Add R] [Mul R] (ds : List Def) (b : Nat → R) : Nat → R :=
  ds.foldl (fun w d => write d w) b

private theorem advance {d : Def} {ds : List Def} (ord : Ordered (d :: ds)) (b w : Values) :
    Boundary (d :: ds) b w ∧ d.gate.holds w ↔ Boundary ds (write d b) w := by
  obtain ⟨fresh, hx, hy, _⟩ := ord
  have same (h : Boundary (d :: ds) b w) : d.result w = d.result b := by
    simp [Def.result, h d.x hx, h d.y hy]
  rw [Def.holds]
  constructor
  · rintro ⟨agree, holds⟩ i hi
    by_cases eq : i = d.z
    · rw [eq, holds, same agree, write, if_pos rfl]
    · rw [write, if_neg eq, agree i (by simpa [eq] using hi)]
  · intro h
    have agree : Boundary (d :: ds) b w := by
      intro i hi
      simp only [List.map_cons, List.mem_cons, not_or] at hi
      rw [h i hi.2, write, if_neg hi.1]
    exact ⟨agree, by rw [h d.z fresh, write, if_pos rfl, same agree]⟩

theorem replay_iff {ds : List Def} (ord : Ordered ds) (b w : Values) :
    Boundary ds b w ∧ Accept (ds.map Def.gate) w ↔ w = replay ds b := by
  induction ds generalizing b with
  | nil =>
    simp [Boundary, Accept, replay, funext_iff]
  | cons d ds ih =>
    rw [List.map_cons, show Accept (d.gate :: ds.map Def.gate) w ↔
        d.gate.holds w ∧ Accept (ds.map Def.gate) w from List.forall_mem_cons,
        ← and_assoc, advance ord, ih ord.2.2.2]
    rfl

-- The bounds still range over *all* original reads, including every
-- definition's destination. Residual gates may include nonlinear products.
def Covers (ds : List Def) (rest gs : List Gate) :=
  ∀ g, g ∈ gs ↔ g ∈ ds.map Def.gate ∨ g ∈ rest

def Checked (gs : List Gate) (bits : Nat) (w : Values) :=
  Bridge.RangeOK gs w bits ∧ Accept gs w

theorem reconstruction {ds rest gs} (ord : Ordered ds) (cover : Covers ds rest gs)
    (b w : Values) (bits : Nat) :
    Boundary ds b w ∧ Checked gs bits w ↔ w = replay ds b ∧
      Bridge.RangeOK gs (replay ds b) bits ∧ Accept rest (replay ds b) := by
  constructor
  · rintro ⟨agree, bounds, ok⟩
    have eq := (replay_iff ord b w).mp
      ⟨agree, fun g hg => ok g ((cover g).mpr (.inl hg))⟩
    subst w
    exact ⟨rfl, bounds, fun g hg => ok g ((cover g).mpr (.inr hg))⟩
  · rintro ⟨rfl, bounds, ok⟩
    obtain ⟨agree, defs⟩ := (replay_iff ord b _).mpr rfl
    refine ⟨agree, bounds, fun g hg => ?_⟩
    exact ((cover g).mp hg).elim (defs g) (ok g)

theorem eliminate {ds rest gs} (ord : Ordered ds) (cover : Covers ds rest gs)
    (b : Values) (bits : Nat) :
    (∃ w, Boundary ds b w ∧ Checked gs bits w) ↔
      Bridge.RangeOK gs (replay ds b) bits ∧ Accept rest (replay ds b) := by
  simp only [reconstruction ord cover, exists_eq_left]

-- For a supplied full record, compaction must compare each omitted value
-- with its reconstruction. Preparing the record checks every slot's bound.
theorem record_iff {p : Record.Plan} {inputs xs ds rest b}
    (ready : Record.prepare p inputs = some xs)
    (ord : Ordered ds) (cover : Covers ds rest p.gates)
    (agree : Boundary ds b (Record.values xs)) :
    Record.check p inputs = true ↔
      Record.values xs = replay ds b ∧ Accept rest (replay ds b) := by
  obtain ⟨bound, ranges⟩ := Record.prepare_iff.mp ready
  have iff := reconstruction ord cover b (Record.values xs) p.width
  constructor
  · intro ok
    obtain ⟨ys, other, _, valid⟩ := Record.check_iff.mp ok
    rw [← bound.unique other] at valid
    obtain ⟨same, _, residual⟩ := iff.mp ⟨agree, Record.range_ok ranges, valid⟩
    exact ⟨same, residual⟩
  · rintro ⟨same, residual⟩
    have fits := Record.range_ok ranges
    rw [same] at fits
    exact Record.check_iff.mpr ⟨xs, bound, ranges, (iff.mpr ⟨same, fits, residual⟩).2.2⟩

open Wiring
variable {F : Type} [Lean.Grind.Field F]

-- Encoding commutes with every forward step, regardless of schedule.
-- Exact replay checks and the integer bounds still apply before projection.
theorem cast_replay {q : Nat} (e : Air.Encoding F q) (ds : List Def) (b : Values) :
    e.cast ∘ replay ds b = replay ds (e.cast ∘ b) := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
    have step : e.cast ∘ write d b = write d (e.cast ∘ b) := by
      funext i
      by_cases h : i = d.z
      · cases op : d.op <;> simp [write, h, Def.result, op, e.add, e.mul]
      · simp [write, h]
    change e.cast ∘ replay ds (write d b) = replay ds (write d (e.cast ∘ b))
    rw [ih, step]

theorem forward_trace {q : Nat} (e : Air.Encoding F q) {ds : List Def} (ord : Ordered ds)
    {b w : Values} (agree : Boundary ds b w) (ok : Accept (ds.map Def.gate) w)
    (gs : List Gate) :
    (gs.filterMap layout).map (gather (replay ds (e.cast ∘ b))) =
      gs.filterMap (Air.lower (e.cast ∘ w)) := by
  rw [← cast_replay, layout_agrees, (replay_iff ord b w).mp ⟨agree, ok⟩]

-- Emit a row immediately after the last definition it reads. The
-- remaining instructions cannot affect that row, regardless of order.
theorem early_row (g : Gate) (done later : List Def) (b : Nat → F)
    (ready : ∀ i ∈ g.reads, i ∉ later.map Def.z) :
    Air.lower (replay done b) g = Air.lower (replay (done ++ later) b) g := by
  have same (i : Nat) (hi : i ∈ g.reads) :
      replay (done ++ later) b i = replay done b i := by
    have fresh := ready i hi
    clear ready
    rw [show replay (done ++ later) b = replay later (replay done b) by
      simp [replay]]
    generalize replay done b = w
    induction later generalizing w with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at fresh
      exact (ih fresh.2 (write d w)).trans (if_neg fresh.1)
  cases g <;> simp [Gate.reads, Air.lower] at same ⊢ <;> grind

-- The same accumulation works on residual weights or the wire weights of
-- a gathered column. Clearing z means that its slot can be absent later.
def back (params : Nat → F) (d : Def) (a : Form F) : Form F :=
  let k := a.coeff d.z
  let cleared := step a (.wire d.z) (-k)
  match d.op with
  | .add => step (step cleared (.wire d.x) k) (.wire d.y) k
  | _ => step cleared (.wire d.x) (k * params d.y)

def reversePass (params : Nat → F) (ds : List Def) (a : Form F) :=
  ds.foldr (back params) a

theorem cleared (params : Nat → F) (a : Form F) (d : Def)
    (hx : d.x ≠ d.z) (hy : d.y ≠ d.z) : (back params d a).coeff d.z = 0 := by
  cases d with
  | mk op x y z =>
    change x ≠ z at hx
    change y ≠ z at hy
    cases op <;> simp [back, step, bump, Ne.symm hx, Ne.symm hy] <;> grind

theorem unchanged (params : Nat → F) (a : Form F) (d : Def) (i : Nat)
    (hx : d.x ≠ i) (hy : d.y ≠ i) (hz : d.z ≠ i) :
    (back params d a).coeff i = a.coeff i := by
  cases d with
  | mk op x y z =>
    change x ≠ i at hx
    change y ≠ i at hy
    change z ≠ i at hz
    cases op <;> simp [back, step, bump, Ne.symm hx, Ne.symm hy, Ne.symm hz]

theorem removed {ds : List Def} (ord : Ordered ds) (params : Nat → F) (a : Form F)
    {i : Nat} (hi : i ∈ ds.map Def.z) : (reversePass params ds a).coeff i = 0 := by
  induction ds with
  | nil => simp at hi
  | cons d ds ih =>
    change (back params d (reversePass params ds a)).coeff i = 0
    obtain ⟨fresh, hx, hy, tail⟩ := ord
    simp only [List.map_cons, List.mem_cons, not_or] at hx hy hi
    rcases hi with rfl | mem
    · exact cleared _ _ _ hx.1 hy.1
    · rw [unchanged _ _ _ _ (by grind) (by grind) (by grind), ih tail mem]

theorem back_eval {q width : Nat} (e : Air.Encoding F q) (w : Values) (params : Nat → F)
    (d : Def) (a : Form F) (scope : ∀ i ∈ d.gate.reads, i < width)
    (constant : d.op ≠ .add → e.cast (w d.y) = params d.y) (ok : d.gate.holds w) :
    eval width (e.cast ∘ w) (back params d a) = eval width (e.cast ∘ w) a := by
  have holds := (d.holds w).mp ok
  rcases d with ⟨op, x, y, z⟩
  have bounds : x < width ∧ y < width ∧ z < width := by
    cases op <;> simp [Def.gate, Gate.reads] at scope <;> grind
  have sx : inScope width (.wire x) := bounds.1
  have sy : inScope width (.wire y) := bounds.2.1
  have sz : inScope width (.wire z) := bounds.2.2
  cases op <;>
    simp [back, eval_step _ _ _ sx, eval_step _ _ _ sy, eval_step _ _ _ sz,
      Wiring.read, Def.result] at constant holds ⊢ <;>
    simp [holds, e.add, e.mul, constant] <;> grind

private theorem reverse_eval {q width : Nat} (e : Air.Encoding F q) (w : Values) (params : Nat → F)
    (ds : List Def) (a : Form F) (scope : ∀ d ∈ ds, ∀ i ∈ d.gate.reads, i < width)
    (constant : ∀ d ∈ ds, d.op ≠ .add → e.cast (w d.y) = params d.y) (ok : Accept (ds.map Def.gate) w) :
    eval width (e.cast ∘ w) (reversePass params ds a) = eval width (e.cast ∘ w) a := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp (List.map_cons ▸ ok :
      Accept (d.gate :: ds.map Def.gate) w)
    simp only [List.forall_mem_cons] at scope constant
    rw [reversePass, List.foldr_cons, back_eval e w params d _ scope.1 constant.1 head]
    exact ih scope.2 constant.2 tail

-- Move contributions from literal slots into a public bias. This leaves
-- only the boundary variables to read from the witness.
def specialize (width : Nat) (fixed : Nat → Bool) (params : Nat → F) (a : Form F) : Form F :=
  ⟨a.bias + dot params (fun i => if fixed i then a.coeff i else 0) width,
   fun i => if fixed i then 0 else a.coeff i⟩

theorem specialize_eval (width : Nat) (fixed : Nat → Bool)
    (params b w : Nat → F) (a : Form F)
    (literals : ∀ i, fixed i → b i = params i)
    (agree : ∀ i, a.coeff i ≠ 0 → w i = b i) :
    eval width b (specialize width fixed params a) = eval width w a := by
  unfold specialize eval
  dsimp
  induction width with
  | zero => simp [dot] <;> grind
  | succ n ih =>
    simp only [dot]
    by_cases zero : a.coeff n = 0
    · simp [zero] <;> grind
    · rw [agree n zero]
      cases h : fixed n
      · simp <;> grind
      · rw [literals n h]
        simp <;> grind

structure Region (ds : List Def) (width : Nat) (fixed : Nat → Bool) : Prop where
  order : Ordered ds
  scope : ∀ d ∈ ds, ∀ i ∈ d.gate.reads, i < width
  retained : ∀ i, fixed i → i ∉ ds.map Def.z
  scales : ∀ d ∈ ds, d.op ≠ .add → fixed d.y

def pullback (width : Nat) (fixed : Nat → Bool) (params : Nat → F)
    (ds : List Def) (a : Form F) : Form F :=
  specialize width fixed params (reversePass params ds a)

-- A definition can read its own destination or use an input twice.
-- Apply the updates in order, keeping the old destination weight.
private def accumulate (params : Nat → F) (d : Def) (state : Option (Array F)) :
    Option (Array F) := do
  let xs ← state
  if h : d.x < xs.size ∧ d.y < xs.size ∧ d.z < xs.size then
    let k := xs[d.z]
    let cleared := xs.set d.z 0
    return match d.op with
    | .add => (cleared.modify d.x (· + k)).modify d.y (· + k)
    | _ => cleared.modify d.x (· + k * params d.y)
  else none

-- Retain the incoming form outside the table. Equality thus covers
-- every natural address, including queries outside the slot range.
private def restore (a : Form F) (xs : Array F) : Form F :=
  ⟨a.bias,fun i => match xs[i]? with
    | some x => x
    | none => a.coeff i⟩

private theorem modify (a : Form F) (xs : Array F) (k : F) {i : Nat} (hi : i < xs.size) :
    restore a (xs.modify i (· + k)) = step (restore a xs) (.wire i) k := by
  unfold restore step
  congr 1
  funext j
  by_cases eq : i = j
  · subst j
    simp [Array.getElem_modify,hi,bump]
  · simp [Array.getElem?_modify,eq,Ne.symm eq,bump]

private theorem accumulate_eq (a : Form F) (params : Nat → F) (d : Def) {xs ys : Array F}
    (ok : accumulate params d (some xs) = some ys) :
    restore a ys = back params d (restore a xs) := by
  simp only [accumulate,Option.bind_eq_bind,Option.bind_some] at ok
  split at ok
  · rename_i h
    have clear : restore a (xs.set d.z 0) =
        step (restore a xs) (.wire d.z) (-(restore a xs).coeff d.z) := by
      unfold restore step
      congr 1
      funext j
      by_cases eq : d.z = j
      · subst j
        simp [h.2.2,bump]; grind
      · simp [eq,Ne.symm eq,bump]
    have old : (restore a xs).coeff d.z = xs[d.z] := by simp [restore,h.2.2]
    cases op : d.op <;> simp only [op,Option.pure_def,Option.some.injEq] at ok <;> subst ys <;>
      simp (disch := simp [h]) only [modify,clear,back,op,old]
  · contradiction

private def collect (width : Nat) (params : Nat → F) (ds : List Def) (a : Form F) :=
  ds.foldr (accumulate params) (some (Array.ofFn fun i : Fin width => a.coeff i))

private theorem collect_eq (width : Nat) (params : Nat → F) (a : Form F) (ds : List Def)
    {ys : Array F} (ok : collect width params ds a = some ys) :
    restore a ys = reversePass params ds a := by
  induction ds generalizing ys with
  | nil =>
    cases ok
    change restore a (Array.ofFn fun i : Fin width => a.coeff i) = a
    cases a
    unfold restore
    congr 1
    funext j
    simp only [Array.getElem?_ofFn]
    by_cases h : j < width <;> simp [h]
  | cons d ds ih =>
    change accumulate params d (collect width params ds a) = some ys at ok
    cases tail : collect width params ds a with
    | none => rw [tail] at ok; contradiction
    | some xs =>
      rw [tail] at ok
      rw [accumulate_eq a params d ok,ih tail]
      rfl

-- The public tape reader admits at most 4096 slots. Bound the array
-- by that size and fall back to the original fold on an invalid address.
def indexed (width : Nat) (fixed : Nat → Bool) (params : Nat → F)
    (ds : List Def) (a : Form F) : Form F :=
  let table := if width ≤ 4096 && !ds.isEmpty then collect width params ds a else none
  specialize width fixed params (match table with
    | some xs => restore a xs
    | none => reversePass params ds a)

@[csimp] theorem pullback_eq : @pullback = @indexed := by
  funext F inst width fixed params ds a
  unfold pullback indexed
  dsimp only
  split
  · rename_i xs hit
    split at hit
    · rw [collect_eq width params a ds hit]
    · contradiction
  · rfl

-- In-scope definitions never trigger the fallback in the table fold.
-- The proof needs no ordering, fixed multiplier or distinctness premise.
private theorem collect_scoped (width : Nat) (params : Nat → F) (a : Form F) (ds : List Def)
    (room : ∀ d ∈ ds, ∀ j ∈ d.gate.reads, j < width) :
    ∃ xs, collect width params ds a = some xs ∧ xs.size = width := by
  induction ds with
  | nil => exact ⟨_,rfl,Array.size_ofFn ..⟩
  | cons d ds ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp room
    obtain ⟨xs,done,size⟩ := ih tail
    have ok : d.x < xs.size ∧ d.y < xs.size ∧ d.z < xs.size := by
      cases op : d.op <;> simp [Def.gate,op,Gate.reads,size] at one ⊢ <;> omega
    change ∃ ys, accumulate params d (collect width params ds a) = some ys ∧ ys.size = width
    rw [done]
    simp only [accumulate,Option.bind_eq_bind,Option.bind_some,dif_pos ok]
    exact ⟨_,rfl,by cases op : d.op <;> simp [size]⟩

private theorem indexed_scoped (width : Nat) (fixed : Nat → Bool) (params : Nat → F)
    (ds : List Def) (a : Form F) (fits : width ≤ 4096) (live : ds ≠ [])
    (room : ∀ d ∈ ds, ∀ j ∈ d.gate.reads, j < width) :
    ∃ xs, collect width params ds a = some xs ∧ xs.size = width ∧
      indexed width fixed params ds a = specialize width fixed params (restore a xs) := by
  obtain ⟨xs,hit,size⟩ := collect_scoped width params a ds room
  exact ⟨xs,hit,size,by simp [indexed,fits,live,hit]⟩

-- Compare the bias and both in-range and external coefficients to
-- the original fold, including aliased updates and fallback cases.
#guard Id.run do
  let a : Form Rat := ⟨7,fun i => (i : Rat) + 2⟩
  let fixed := fun i => i % 3 == 1
  let params := fun i : Nat => (i : Rat) + 5
  let agrees := fun n ds =>
    let ref := specialize n fixed params (reversePass params ds a)
    let got := indexed n fixed params ds a
    got.bias == ref.bias &&
      [0,1,2,3,n-1,n,n+1,2^128+1].all fun i => got.coeff i == ref.coeff i
  let ds := [⟨.add,0,0,1⟩,⟨.scaleLeft,1,3,2⟩,⟨.mul,2,1,2⟩,⟨.add,3,3,3⟩]
  return agrees 0 [] && agrees 4 ds && agrees 4096 ds && agrees 4097 ds &&
    agrees 3 ds && agrees 4 (⟨.add,2^128+1,0,2⟩ :: ds)

#print axioms indexed_scoped
#print axioms pullback_eq

theorem pullback_eval {q width ds fixed} (e : Air.Encoding F q)
    (region : Region ds width fixed) (params : Nat → F) (b : Values)
    (literals : ∀ i, fixed i → e.cast (b i) = params i) (a : Form F) :
    eval width (e.cast ∘ b) (pullback width fixed params ds a) =
      eval width (e.cast ∘ replay ds b) a := by
  obtain ⟨agree, ok⟩ := (replay_iff region.order b _).mpr rfl
  unfold pullback
  rw [specialize_eval _ _ _ (e.cast ∘ b) (e.cast ∘ replay ds b) _ literals]
  · apply reverse_eval e _ _ _ _ region.scope _ ok
    intro d hd mul
    have hy := region.scales d hd mul
    rw [agree d.y (region.retained _ hy), literals _ hy]
  · intro i nz
    exact congrArg e.cast (agree i fun hi => nz (removed region.order _ _ hi))

/-- Compose the reverse pass with the ordered scatter. Interpolation is
    still on the original domain. This evaluates a column opening, not a
    product of off-domain openings or a randomized constraint check. -/
theorem tape_opening {q width ds fixed n} (e : Air.Encoding F q)
    (region : Region ds width fixed) (params : Nat → F) (b : Values)
    (literals : ∀ i, fixed i → e.cast (b i) = params i)
    {s : F → Source} {xs : List F} {z : F} {p : F → F}
    (ok : ∀ x ∈ xs, inScope width (s x))
    (positive : 0 < n) (nonzero : (Opening.count n : F) ≠ 0)
    (sep : xs.Nodup) (length : xs.length = n) (roots : ∀ x ∈ xs, x^n = 1)
    (away : z^n ≠ 1) (small : Polynomial.Degree (n-1) p)
    (rows : ∀ x ∈ xs, p x = Wiring.read (e.cast ∘ replay ds b) (s x)) :
    eval width (e.cast ∘ b) (pullback width fixed params ds
      (pull s (weight n z) xs ⟨0, fun _ => 0⟩)) = p z := by
  rw [pullback_eval e region params b literals]
  exact pull_opening ok positive nonzero sep length roots away small rows

#print axioms ordered_of_first_use
#print axioms reconstruction
#print axioms eliminate
#print axioms record_iff
#print axioms cast_replay
#print axioms forward_trace
#print axioms early_row
#print axioms removed
#print axioms pullback_eval
#print axioms tape_opening
end No.AffineTape
