import ComponentRows
import Incidence

/- Replay the unary two-wire recognizer on original natural factors.
   The caller nominates two original IDs. Neither the intervals nor the
   private components are supplied by the caller. -/
namespace No.Separator.PairCompile
open Record Incidence PairSupport

private structure Flags where
  lower : Bool := false
  upper : Bool := false
  different : Bool := false
  deriving DecidableEq

private def Flags.holds (r : Flags) (a x : Nat) : Prop :=
  (r.lower → a ≤ x) ∧ (r.upper → x ≤ a) ∧ (r.different → x ≠ a)

private def Flags.merge (r q : Flags) : Flags :=
  ⟨r.lower || q.lower, r.upper || q.upper, r.different || q.different⟩

private theorem Flags.merge_iff (r q : Flags) (a x : Nat) :
    (r.merge q).holds a x ↔ r.holds a x ∧ q.holds a x := by
  simp only [merge, holds, Bool.or_eq_true]
  grind

private def Flags.flip (r : Flags) : Flags := ⟨r.upper, r.lower, r.different⟩

private theorem Flags.flip_iff (r : Flags) (a x : Nat) :
    r.flip.holds x a ↔ r.holds a x := by
  simp only [flip, holds]
  grind

private def Flags.link : Flags → Option Link
  | ⟨true,false,d⟩ => some (.lower d)
  | ⟨false,true,d⟩ => some (.upper d)
  | ⟨false,false,true⟩ => some .different
  | _ => none

private theorem Flags.link_iff {r : Flags} {l : Link} (ok : r.link = some l) (a x : Nat) :
    l.holds a x ↔ r.holds a x := by
  obtain ⟨lo,hi,d⟩ := r
  cases lo <;> cases hi <;> cases d <;> simp [link] at ok <;>
    subst l <;> simp [Link.holds, holds]

private structure Cell where
  span : Option Span := none
  left : Flags := {}
  right : Flags := {}
  pin : Option Nat := none

private def Cell.holds (c : Cell) (a b x : Nat) :=
  (∀ w ∈ c.span, w.contains x) ∧ (∀ n ∈ c.pin, x = n) ∧
  c.left.holds a x ∧ c.right.holds b x

private def Cell.bound (c : Cell) (l h : Nat) : Cell :=
  let w := c.span.getD ⟨l,h⟩
  {c with span := some ⟨max w.lo l, min w.hi h⟩}

private theorem Cell.bound_iff (c : Cell) (l h a b x : Nat) :
    (c.bound l h).holds a b x ↔ c.holds a b x ∧ l ≤ x ∧ x ≤ h := by
  cases e : c.span <;> simp [bound, holds, e, Span.contains] <;> grind

private abbrev Table := Array Cell

private structure Input where
  plan : Plan
  s : Nat
  t : Nat

private def cell (cs : Table) (i : Nat) := cs[i]?.getD {}

private def Input.meets (g : Input) (cs : Table) (v : Values) :=
  ∀ i, g.plan.slots[i]? = some none → (cell cs i).holds (v g.s) (v g.t) (v i)

private def Input.write (g : Input) (cs : Table) (i : Nat) (c : Cell) : Option Table :=
  if g.plan.slots[i]? = some none ∧ i < cs.size then some (cs.setIfInBounds i c) else none

variable {g : Input} {cs out : Table} {v : Values} {i : Nat}

-- A successful update changes only the obligation at its original wire.
private theorem write_iff {c : Cell} {P : Prop} (ok : g.write cs i c = some out)
    (step : c.holds (v g.s) (v g.t) (v i) ↔
      (cell cs i).holds (v g.s) (v g.t) (v i) ∧ P) :
    g.meets out v ↔ g.meets cs v ∧ P := by
  unfold Input.write at ok
  split at ok <;> try contradiction
  next h =>
    cases ok
    have same (j : Nat) (ne : i ≠ j) : cell (cs.setIfInBounds i c) j = cell cs j := by
      simp [cell, ne]
    have hit : cell (cs.setIfInBounds i c) i = c := by
      simp [cell, h.2]
    constructor
    · intro all
      have fact := all i h.1
      rw [hit, step] at fact
      refine ⟨fun j live => ?_,fact.2⟩
      by_cases eq : i = j
      · subst j; exact fact.1
      · rw [← same j eq]; exact all j live
    · rintro ⟨all,extra⟩ j live
      by_cases eq : i = j
      · subst j; rw [hit,step]; exact ⟨all i live,extra⟩
      · rw [same j eq]; exact all j live

-- Normalize the order relative to the boundary, even if it occupies the
-- second port. Reject boundary-to-boundary and private-to-private edges.
private def Input.attach (g : Input) (cs : Table) (i : Nat) (first : Bool)
    (r : Flags) : Option Table :=
  let c := cell cs i
  if i = g.s ∨ i = g.t then none else
    g.write cs i (if first then {c with left := c.left.merge r}
                  else {c with right := c.right.merge r})

private theorem attach_iff {first : Bool} {r : Flags}
    (ok : g.attach cs i first r = some out) (v : Values) :
    g.meets out v ↔ g.meets cs v ∧ r.holds (if first then v g.s else v g.t) (v i) := by
  simp only [Input.attach] at ok
  split at ok <;> try contradiction
  apply write_iff ok
  cases first <;> simp [Cell.holds, Flags.merge_iff, and_assoc, and_comm, and_left_comm]

private def Input.edge (g : Input) (cs : Table) (x y : Nat) (r : Flags) :=
  if x = g.s then g.attach cs y true r
  else if x = g.t then g.attach cs y false r
  else if y = g.s then g.attach cs x true r.flip
  else if y = g.t then g.attach cs x false r.flip
  else none

private theorem edge_iff {x y : Nat} {r : Flags} (ok : g.edge cs x y r = some out) (v : Values) :
    g.meets out v ↔ g.meets cs v ∧ r.holds (v x) (v y) := by
  unfold Input.edge at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | simpa only [*, if_true, Bool.false_eq_true, if_false, Flags.flip_iff] using attach_iff ok v

private def Input.post (g : Input) (cs : Table) : Factor → Option Table
  | .domain _ => some cs
  | .between l h x => do
    let lo ← g.plan.slots[l]?.join
    let hi ← g.plan.slots[h]?.join
    g.write cs x ((cell cs x).bound lo hi)
  | .equal x y => if x = y then some cs else none
  | .atMost x y => if x = y then some cs else g.edge cs x y {lower := true}
  | .less x y => g.edge cs x y {lower := true, different := true}
  | .different x y => g.edge cs x y {different := true}
  | .define .. => none

private theorem post_iff {f : Factor} (ok : g.post cs f = some out) (fits : Fits g.plan v) :
    g.meets out v ↔ g.meets cs v ∧ f.holds v := by
  cases f with
  | domain => cases ok; simp [Factor.holds]
  | define => contradiction
  | equal x y =>
    simp [Input.post] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [Factor.holds]
  | atMost x y =>
    by_cases eq : x = y
    · subst y; simp [Input.post] at ok; subst out; simp [Factor.holds]
    · simp [Input.post,eq] at ok
      simpa [Flags.holds, Factor.holds] using edge_iff ok v
  | less x y =>
    rw [edge_iff (r:={lower := true, different := true}) (x:=x) (y:=y) ok v]
    simp [Flags.holds, Factor.holds]
    omega
  | different x y =>
    simpa [Flags.holds, Factor.holds, ne_comm] using
      edge_iff (r:={different := true}) (x:=x) (y:=y) ok v
  | between l h x =>
    have literal (i n : Nat) (known : g.plan.slots[i]?.join = some n) : v i = n := by
      have fixed : g.plan.slots[i]? ≠ some none := by intro h; simp [h] at known
      simpa [known] using (fits i).2 fixed
    simp [Input.post, Option.bind_eq_some_iff] at ok
    obtain ⟨a,left,b,right,ok⟩ := ok
    apply write_iff ok
    simp [Cell.bound_iff, Factor.holds, literal l a left, literal h b right]

private def Input.bindPin (g : Input) (cs : Table) (q : Nat × Nat) : Option Table :=
  let c := cell cs q.1
  if q.1 = g.s ∨ q.1 = g.t ∨ c.pin ≠ none ∨ 2^g.plan.width ≤ q.2 then none
  else g.write cs q.1 {c with pin := some q.2}

private theorem bindPin_iff {q : Nat × Nat} (ok : g.bindPin cs q = some out) (v : Values) :
    g.meets out v ↔ g.meets cs v ∧ v q.1 = q.2 := by
  simp only [Input.bindPin] at ok
  split at ok <;> try contradiction
  next h =>
    have miss : (cell cs q.1).pin = none := by grind
    apply write_iff ok
    simp [Cell.holds, miss, and_assoc, and_comm]

private theorem fold_iff {α} {step : Table → α → Option Table} {P : α → Prop}
    (law : ∀ {before a after}, step before a = some after →
      (g.meets after v ↔ g.meets before v ∧ P a))
    {items : List α} (ok : items.foldlM step cs = some out) :
    g.meets out v ↔ g.meets cs v ∧ ∀ a ∈ items, P a := by
  induction items generalizing cs with
  | nil => cases ok; simp
  | cons a rest ih =>
    obtain ⟨mid,first,last⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih last,law first]
    simp [and_assoc]

-- Every free ID must have its own direct nonsingleton window. Match
-- the ordinary integer domain's maximum offset, before using a pin.
private def Cell.window (c : Cell) : Option Span := do
  let w ← c.span
  guard (w.lo < w.hi ∧ w.hi - w.lo ≤ 100000)
  return w

private def Cell.axis (c : Cell) : Option Span := do
  guard (c.left = {} ∧ c.right = {} ∧ c.pin = none)
  c.window

private def Cell.arm (c : Cell) : Option Unary := do
  return ⟨← c.window, c.pin, ← c.left.link, ← c.right.link⟩

private theorem window_span {c : Cell} {w : Span} (ok : c.window = some w) :
    c.span = some w := by
  simp [Cell.window, guard, Option.bind_eq_some_iff] at ok
  grind

private theorem axis_iff {c : Cell} {w : Span} (ok : c.axis = some w) (a b x : Nat) :
    w.contains x ↔ c.holds a b x := by
  simp [Cell.axis, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨l,r,pin⟩,wok⟩ := ok
  simp [Cell.holds, window_span wok, l,r,pin,Flags.holds]

private theorem exact_mem {α ι} {P : α → Prop} {row : ι → α}
    (table : Exact P row) (x : α) : P x ↔ ∃ i, row i = x :=
  ⟨table.complete x,fun ⟨i,h⟩ => h ▸ table.sound i⟩

private theorem support_mem (u : Unary) (a b x : Nat) :
    x ∈ u.support a b ↔ u.legal a b x := by
  rw [List.mem_iff_get, exact_mem (support_exact u a b)]

private theorem arm_iff {c : Cell} {u : Unary} (ok : c.arm = some u) (a b x : Nat) :
    x ∈ u.support a b ↔ c.holds a b x := by
  rw [support_mem]
  simp [Cell.arm, Option.bind_eq_some_iff] at ok
  obtain ⟨w,hit,l,left,r,right,rfl⟩ := ok
  simp [Unary.legal,Cell.holds,window_span hit,Flags.link_iff left,Flags.link_iff right]

private def Input.ids (g : Input) :=
  (List.range g.plan.slots.length).filter fun i =>
    decide (g.plan.slots[i]? = some none ∧ i ≠ g.s ∧ i ≠ g.t)

private theorem ids_iff : i ∈ g.ids ↔ g.plan.slots[i]? = some none ∧ i ≠ g.s ∧ i ≠ g.t := by
  simp only [Input.ids, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨(List.getElem?_eq_some_iff.mp h.1).choose,h⟩⟩

structure Compiled where
  s : Nat
  t : Nat
  left : Span
  right : Span
  arms : List (Nat × Unary)

private def column (cs : Table) (i : Nat) := ((cell cs i).arm).map (i,·)

private def Input.finish (g : Input) (cs : Table) : Option Compiled := do
  guard (g.s ≠ g.t ∧ g.plan.slots[g.s]? = some none ∧ g.plan.slots[g.t]? = some none)
  let ids := g.ids
  guard (2 ≤ ids.length)
  return ⟨g.s,g.t,← (cell cs g.s).axis,← (cell cs g.t).axis,← ids.mapM (column cs)⟩

def compile (p : Plan) (fs : Graph) (s t : Nat) (pins : Pins) : Option Compiled := do
  guard (p.slots.all fun w => w.all fun n => n < 2^p.width)
  guard (fs.all fun f => f.ports.all fun i => i < p.slots.length)
  let g := Input.mk p s t
  let cs ← fs.foldlM g.post (Array.replicate p.slots.length {})
  let bound ← pins.foldlM g.bindPin cs
  g.finish bound

private def inside (w : Span) (x : Nat) := decide (w.lo ≤ x ∧ x ≤ w.hi)

def Compiled.accepts (c : Compiled) (v : Values) : Bool :=
  inside c.left (v c.s) && inside c.right (v c.t) &&
    c.arms.all fun (i,u) => (u.support (v c.s) (v c.t)).contains (v i)

private theorem columns_iff {ids : List Nat} {arms : List (Nat × Unary)}
    (ok : ids.mapM (column cs) = some arms) (a b : Nat) (v : Values) :
    (∀ q ∈ arms, v q.1 ∈ q.2.support a b) ↔
      ∀ i ∈ ids, (cell cs i).holds a b (v i) := by
  induction ids generalizing arms with
  | nil => simp at ok; subst arms; simp
  | cons i ids ih =>
    simp [column,Option.bind_eq_some_iff] at ok
    obtain ⟨_,u,⟨hit,rfl⟩,rest,tail,rfl⟩ := ok
    simp only [List.forall_mem_cons,arm_iff hit,ih tail]

private theorem finish_iff {c : Compiled} (ok : g.finish cs = some c) (v : Values) :
    c.accepts v = true ↔ g.meets cs v := by
  simp [Input.finish,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,s,t⟩,_,l,left,r,right,arms,allCols,rfl⟩ := ok
  simp only [Compiled.accepts, inside, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem]
  rw [columns_iff allCols]
  change ((l.contains (v g.s) ∧ r.contains (v g.t)) ∧ _) ↔ _
  rw [axis_iff left (v g.s) (v g.t),axis_iff right (v g.s) (v g.t)]
  simp only [Input.meets, ids_iff]
  grind

/-- Every successfully compiled graph tests precisely its original
    occurrences and pins on the supplied physical assignment. -/
theorem factors_iff {p : Plan} {fs : Graph} {s t : Nat} {pins : Pins} {c : Compiled}
    (ok : compile p fs s t pins = some c) (fits : Fits p v) :
    c.accepts v = true ↔ (∀ f ∈ fs, f.holds v) ∧ Pinned pins v := by
  simp [compile,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,cs,posts,bound,binds,last⟩ := ok
  let g := Input.mk p s t
  have initial : g.meets (Array.replicate p.slots.length {}) v := by
    intro i live
    have lt : i < p.slots.length := (List.getElem?_eq_some_iff.mp live).choose
    simp [cell, lt, Cell.holds, Flags.holds]
  rw [finish_iff last,
      fold_iff (g:=g) (P:=fun q => v q.1 = q.2) (fun h => bindPin_iff h v) binds,
      fold_iff (g:=g) (P:=fun f => f.holds v) (fun h => post_iff h fits) posts]
  exact and_congr (and_iff_right initial) Iff.rfl

-- A physical record is prepared independently of the truth of the
-- gates. Apply the slot half of the existing characterization.
private theorem prepared {p : Plan} {data xs} (ready : prepare p data = some xs) :
    Fits p (values xs) := by
  let slots := {p with gates := []}
  obtain ⟨layout,range,_⟩ := prepare_iff.mp ready
  have physical : prepare slots data = some xs :=
    prepare_iff.mpr ⟨layout,range,by simp [slots]⟩
  have scope : Scoped slots := by simp [Scoped,slots]
  have valid : check slots data = true := by rw [check,physical]; rfl
  exact ((checked_iff scope _).mp ⟨data,xs,physical,valid,rfl⟩).1

private theorem emitted {p : Plan} {fs : Graph} (lowered : (fs.flatMap Factor.emit).Perm p.gates)
    (v : Values) : (∀ f ∈ fs, f.holds v) ↔ Accept p.gates v := by
  constructor
  · intro holds gate member
    obtain ⟨f,hit,emit⟩ := List.mem_flatMap.mp (lowered.mem_iff.mpr member)
    exact (f.emit_iff v).mpr (holds f hit) gate emit
  · intro ok f hit
    apply (f.emit_iff v).mp
    intro gate emit
    exact ok gate (lowered.mem_iff.mp (List.mem_flatMap.mpr ⟨f,hit,emit⟩))

/-- The same supplied record passes exactly when it is checked by the
    original plan and respects all original-ID pins. -/
theorem record_iff {p : Plan} {fs : Graph} {s t : Nat} {pins : Pins} {c : Compiled} {data xs}
    (ok : compile p fs s t pins = some c) (lowered : (fs.flatMap Factor.emit).Perm p.gates)
    (ready : prepare p data = some xs) :
    c.accepts (values xs) = true ↔ check p data = true ∧ Pinned pins (values xs) := by
  rw [factors_iff ok (prepared ready), emitted lowered, check, ready]
  simp [List.all_eq_true, test_iff, Accept]

private theorem column_ids {ids : List Nat} {arms : List (Nat × Unary)}
    (ok : ids.mapM (column cs) = some arms) : arms.map Prod.fst = ids := by
  induction ids generalizing arms with
  | nil => simp at ok; subst arms; rfl
  | cons i ids ih =>
    simp [column,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,⟨_,rfl⟩,rest,tail,rfl⟩ := ok
    simp [ih tail]

/-- The arm layout comes from the original slot order, including hidden
    and pinned choices. Aliases and repeated occurrences cannot duplicate it. -/
theorem layout {p : Plan} {fs : Graph} {s t : Nat} {pins : Pins} {c : Compiled}
    (ok : compile p fs s t pins = some c) :
    c.s = s ∧ c.t = t ∧ s ≠ t ∧ p.slots[s]? = some none ∧ p.slots[t]? = some none ∧
    c.arms.map Prod.fst = (List.range p.slots.length).filter
      (fun i => decide (p.slots[i]? = some none ∧ i ≠ s ∧ i ≠ t)) ∧
    (c.arms.map Prod.fst).Nodup ∧
    ∀ i, i ∈ c.arms.map Prod.fst ↔ p.slots[i]? = some none ∧ i ≠ s ∧ i ≠ t := by
  simp [compile,Input.finish,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,⟨ne,a,b⟩,_,_,_,_,_,cols,hit,rfl⟩ := ok
  refine ⟨rfl,rfl,ne,a,b,column_ids hit,?_,?_⟩
  · rw [column_ids hit]
    exact List.Pairwise.filter _ List.nodup_range
  · rw [column_ids hit]; exact fun _ => ids_iff

-- The actual boundary decoder and the independent support cursor must
-- both reproduce the original assignment, at the original wire IDs.
def Compiled.represented (c : Compiled) (v : Values) :=
  let a := v c.s
  let b := v c.t
  let arm := fun i : Fin c.arms.length => (c.arms.get i).2
  (∃ k : Fin (c.left.width * c.right.width),
     (c.left.lo + k.val / c.right.width, c.right.lo + k.val % c.right.width) = (a,b)) ∧
    ∃ row : Cursor (fun i => ((arm i).support a b).length),
      (fun i => ((arm i).support a b).get (row i)) = fun i => v (c.arms.get i).1

theorem represented_iff (c : Compiled) (v : Values) :
    c.represented v ↔ c.accepts v = true := by
  let arm := fun i : Fin c.arms.length => (c.arms.get i).2
  let a := v c.s
  let b := v c.t
  have pair := exact_mem (lifts_exact c.left c.right) (a,b)
  have tuple := exact_mem (product_exact arm a b) (fun i => v (c.arms.get i).1)
  unfold Compiled.represented
  dsimp only
  rw [← pair,← tuple]
  simp only [Compiled.accepts,inside,Bool.and_eq_true,decide_eq_true_eq,
    Span.contains,List.all_eq_true,List.contains_iff_mem]
  apply and_congr Iff.rfl
  constructor
  · intro good q h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact (support_mem _ a b _).mpr (good i)
  · intro good i
    exact (support_mem _ a b _).mp (good _ (c.arms.get_mem i))

/-- At any original solution the planner's private minima are lower
    bounds on actual column counts, even with repeated or swapped tests. -/
theorem estimates {p : Plan} {fs : Graph} {s t : Nat} {pins : Pins} {c : Compiled}
    (ok : compile p fs s t pins = some c) (fits : Fits p v)
    (holds : ∀ f ∈ fs, f.holds v) (fixed : Pinned pins v) :
    ∀ q ∈ c.arms, q.2.estimate c.left c.right ≤ (q.2.support (v s) (v t)).length := by
  have pass := (factors_iff ok fits).mpr ⟨holds,fixed⟩
  have ids := layout ok
  simp only [Compiled.accepts,inside,ids.1,ids.2.1,Bool.and_eq_true,decide_eq_true_eq] at pass
  exact fun _ _ => lower_bound _ pass.1.1 pass.1.2

#print axioms estimates
#print axioms layout
#print axioms factors_iff
#print axioms record_iff
#print axioms represented_iff
end No.Separator.PairCompile
