import FusedSweep

/- A certificate gives the peak number of slots and each logical wire's
   physical address. Verify it independently of the free list policy.
   Owners are needed only for validation. The physical sweep has a single
   peak-sized coefficient array per column, with no owner tags. -/
namespace No.SlotSweep
open Wiring ResidualSweep AffineTape
variable {F : Type} [Lean.Grind.Field F]

structure Colors where
  peak : Nat
  slots : Array Nat

def Colors.slot (c : Colors) (i : Nat) := c.slots[i]?.getD c.peak

structure Access where
  reads : List Nat
  close : Nat → Bool

-- The output of an omitted affine definition is cleared by the
-- pullback itself. Other first uses are retired after the pullback.
def access (e : Event) : Access :=
  ⟨e.reads, fun i => e.action.retire i || e.action.defn.map Def.z == some i⟩

abbrev Owners := Array (Option Nat)

private def write (c : Colors) (reads : List Nat) (value : Nat → α) (a : Array α) :=
  reads.foldl (fun acc i => acc.setIfInBounds (c.slot i) (value i)) a

private def Allowed (c : Colors) (o : Owners) (xs : List Nat) :=
  ∀ i ∈ xs, (o[c.slot i]? = some none ∨ o[c.slot i]? = some (some i)) ∧
    ∀ j ∈ xs, c.slot i = c.slot j → i = j

-- All reads, including the output, must fit together before *any*
-- address is freed. Aliased operands of a square refer to one wire.
def reserve (c : Colors) (x : Access) (o : Owners) : Option Owners := do
  guard (x.reads.all fun i =>
    (o[c.slot i]? == some none || o[c.slot i]? == some (some i)) &&
    x.reads.all fun j => c.slot i != c.slot j || i == j)
  return write c x.reads (fun i => if x.close i then none else some i) o

def validate (c : Colors) (xs : List Access) :=
  xs.foldrM (reserve c) (Array.replicate c.peak none)

private theorem allowed {c x o o'} (ok : reserve c x o = some o') :
    Allowed c o x.reads ∧ o' = write c x.reads (fun i => if x.close i then none else some i) o := by
  simp [reserve,guard,List.all_eq_true,Option.bind_eq_some_iff] at ok
  unfold Allowed
  grind

private theorem size (c : Colors) (xs : List Nat) (value : Nat → α) (a : Array α) :
    (write c xs value a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    rw [show write c (i::xs) value a = write c xs value (a.setIfInBounds (c.slot i) (value i))
      from rfl,ih,Array.size_setIfInBounds]

private theorem miss {c : Colors} {xs : List Nat} (value : Nat → α) (a : Array α)
    {k} (h : ∀ i ∈ xs, c.slot i ≠ k) : (write c xs value a)[k]? = a[k]? := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨ne,rest⟩ := List.forall_mem_cons.mp h
    rw [show write c (i::xs) value a = write c xs value (a.setIfInBounds (c.slot i) (value i))
      from rfl,ih _ rest,Array.getElem?_setIfInBounds,if_neg ne]

private theorem hit {c : Colors} {o xs} (ok : Allowed c o xs) (value : Nat → α) (a : Array α)
    (sz : a.size = o.size) {i} (hi : i ∈ xs) :
    (write c xs value a)[c.slot i]? = some (value i) := by
  have bound : c.slot i < a.size := by
    rw [sz]
    rcases (ok i hi).1 with h | h <;> exact (Array.getElem?_eq_some_iff.mp h).choose
  induction xs generalizing a with
  | nil => contradiction
  | cons j xs ih =>
    rw [show write c (j::xs) value a = write c xs value (a.setIfInBounds (c.slot j) (value j))
      from rfl]
    by_cases later : i ∈ xs
    · have next : Allowed c o xs := by
        intro x hx
        obtain ⟨here,uniq⟩ := ok x (List.mem_cons_of_mem _ hx)
        exact ⟨here, fun y hy => uniq y (List.mem_cons_of_mem _ hy)⟩
      exact ih next _ (by simpa using sz) later (by simpa using bound)
    · have eq := (List.mem_cons.mp hi).resolve_right later
      subst j
      have alone : ∀ j ∈ xs, c.slot j ≠ c.slot i := by
        intro j hj collision
        exact later ((ok j (List.mem_cons_of_mem _ hj)).2 i hi collision ▸ hj)
      rw [miss _ _ alone,Array.getElem?_setIfInBounds,if_pos rfl,if_pos bound]

-- Viewed in forward order, an input that remains live after this
-- operation cannot have its slot overwritten by a different operand.
-- The two scans use the same closed intervals.
theorem forward {c : Colors} {x before after} (ok : reserve c x after = some before) :
    before.size = after.size ∧
    (∀ i ∈ x.reads, c.slot i < after.size ∧
      ∀ j, j ∈ x.reads ∨ after[c.slot j]? = some (some j) → c.slot i = c.slot j → i = j) ∧
    ∀ i, x.close i = false → i ∈ x.reads ∨ after[c.slot i]? = some (some i) →
      before[c.slot i]? = some (some i) := by
  obtain ⟨safe,rfl⟩ := allowed ok
  refine ⟨size ..,?_,?_⟩
  · intro i hi
    obtain ⟨claim,unique⟩ := safe i hi
    constructor
    · rcases claim with h|h <;> exact (Array.getElem?_eq_some_iff.mp h).choose
    intro j kept eq
    rcases kept with hj|owner
    · exact unique j hj eq
    · rw [eq] at claim
      simp [owner] at claim
      exact claim.symm
  · intro i active kept
    by_cases here : i ∈ x.reads
    · rw [hit safe _ _ rfl here]
      simp [active]
    · have owner := kept.resolve_left here
      have apart (j) (hj : j ∈ x.reads) : c.slot j ≠ c.slot i := by
        intro eq
        have h := (safe j hj).1
        rw [eq] at h
        simp [owner] at h
        exact here (h ▸ hj)
      rw [miss _ _ apart,owner]

-- A repeated address starts just once within a row. Keep the first
-- occurrence, as in the allocator's forward traversal.
def starts (fresh : Nat → Bool) : List Nat → List Nat → List Nat
  | _, [] => []
  | seen, i::is =>
    let tail := starts fresh (i::seen) is
    if fresh i && i ∉ seen then i::tail else tail

theorem first_read {i : Nat} {fresh seen xs} :
    i ∈ starts fresh seen xs ↔ i ∈ xs ∧ fresh i ∧ i ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [starts]
  | cons j xs ih =>
    rw [starts]
    split <;> simp_all <;> grind

theorem distinct_starts (fresh : Nat → Bool) (seen xs : List Nat) :
    (starts fresh seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => exact .nil
  | cons i is ih =>
    rw [starts]
    split
    · exact List.nodup_cons.mpr ⟨by simp [first_read],ih _⟩
    · exact ih _

def prefill (c : Colors) (x : Access) (fresh : Nat → Bool) (v : Nat → α) (a : Array α) :=
  write c (starts fresh [] x.reads) v a

theorem prefill_eq {c x before after} (ok : reserve c x after = some before)
    {a : Array α} (sz : a.size = before.size) (fresh : Nat → Bool) (v : Nat → α) :
    let b := prefill c x fresh v a
    b.size = after.size ∧
    ∀ i, i ∈ x.reads ∨ after[c.slot i]? = some (some i) →
      b[c.slot i]? = if i ∈ x.reads ∧ fresh i then some (v i) else a[c.slot i]? := by
  have width := sz.trans (forward ok).1
  have sub {i} (h : i ∈ starts fresh [] x.reads) := (first_read.mp h).1
  refine ⟨(size ..).trans width,?_⟩
  intro i hi
  split
  · rename_i used
    have small : Allowed c after (starts fresh [] x.reads) := by
      intro j hj
      obtain ⟨fit,uniq⟩ := (allowed ok).1 j (sub hj)
      exact ⟨fit,fun k hk => uniq k (sub hk)⟩
    exact hit small v a width (first_read.mpr ⟨used.1,used.2,by simp⟩)
  · rename_i skip
    apply miss
    intro j hj eq
    have same := ((forward ok).2.1 j (sub hj)).2 i hi eq
    subst j
    exact skip ⟨sub hj,(first_read.mp hj).2.1⟩

theorem owner_size {c accesses o}
    (safe : validate c accesses = some o) : o.size = c.peak := by
  induction accesses generalizing o with
  | nil =>
    simp [validate] at safe
    subst o
    simp
  | cons x xs ih =>
    rw [validate,List.foldrM_cons] at safe
    obtain ⟨_,tail,act⟩ := Option.bind_eq_some_iff.mp safe
    exact (SlotSweep.forward act).1.trans (ih tail)

structure State (F : Type) where
  bias : F
  data : Array F

def view (c : Colors) (m : State F) : Form F :=
  ⟨m.bias,fun i => m.data[c.slot i]?.getD 0⟩

-- Evaluate a local transfer on the old slots. Write only the addresses
-- of this event. Every load within that transfer sees the pre-step state.
def place (c : Colors) (x : Access) (f : Form F → Form F) (m : State F) : State F :=
  let a := f (view c m)
  ⟨a.bias,write c x.reads a.coeff m.data⟩

private structure Agree (xs : List Nat) (a b : Form F) : Prop where
  bias : a.bias = b.bias
  read : ∀ i ∈ xs, a.coeff i = b.coeff i

private structure Local (x : Access) (f : Form F → Form F) : Prop where
  depends : ∀ a b, Agree x.reads a b → Agree x.reads (f a) (f b)
  outside : ∀ a i, i ∉ x.reads → (f a).coeff i = a.coeff i
  clears : ∀ a i, i ∈ x.reads → x.close i → (f a).coeff i = 0

private structure Represents (c : Colors) (o : Owners) (m : State F) (a : Form F) : Prop where
  peak : m.data.size = c.peak
  width : m.data.size = o.size
  bias : m.bias = a.bias
  logical : ∀ i, a.coeff i =
    if o[c.slot i]? = some (some i) then m.data[c.slot i]?.getD 0 else 0
  clean : ∀ k : Nat, o[k]? = some none → m.data[k]? = some (0:F)

private theorem preserve {x c o o' m a} {f : Form F → Form F}
    (valid : Local x f) (ok : reserve c x o = some o') (rep : Represents c o m a) :
    Represents c o' (place c x f m) (f a) := by
  obtain ⟨safe,rfl⟩ := allowed ok
  have localRead : Agree x.reads (view c m) a := by
    refine ⟨rep.bias,?_⟩
    intro i hi
    rw [rep.logical]
    rcases (safe i hi).1 with h | h
    · simp [view,h,rep.clean _ h]
    · simp [view,h]
  have same := valid.depends _ _ localRead
  refine ⟨by simp [place,size,rep.peak], by simp [place,size,rep.width],same.bias,?_,?_⟩
  · intro i
    dsimp only [place]
    by_cases hi : i ∈ x.reads
    · rw [hit safe _ _ rfl hi,hit safe _ _ rep.width hi,same.read i hi]
      cases h : x.close i <;> simp
      exact valid.clears _ i hi h
    rw [valid.outside _ _ hi,rep.logical]
    by_cases collision : ∃ j ∈ x.reads, c.slot j = c.slot i
    · obtain ⟨j,hj,eq⟩ := collision
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      rw [← eq,hit safe _ _ rfl hj]
      rcases (safe j hj).1 with h | h <;> cases cl : x.close j <;> simp [h,ne]
    · have apart : ∀ j ∈ x.reads, c.slot j ≠ c.slot i := fun j h e => collision ⟨j,h,e⟩
      rw [miss _ _ apart,miss _ _ apart]
  · intro k free
    dsimp only [place]
    by_cases existsSlot : ∃ j ∈ x.reads, c.slot j = k
    · obtain ⟨j,hj,rfl⟩ := existsSlot
      rw [hit safe _ _ rfl hj] at free
      rw [hit safe _ _ rep.width hj,same.read j hj]
      cases h : x.close j <;> simp [h] at free
      exact congrArg some (valid.clears _ j hj h)
    · have apart : ∀ j ∈ x.reads, c.slot j ≠ k := fun j h e => existsSlot ⟨j,h,e⟩
      rw [miss _ _ apart] at free ⊢
      exact rep.clean k free

-- Agreement on the event's own operands suffices even though a color
-- aliases unrelated wires outside the interval where those wires live.
private theorem Agree.seed {xs} {a b : Form F} (h : Agree xs a b) (s k) :
    Agree xs (step a s k) (step b s k) := by
  cases s <;> constructor
  all_goals try simp [step,h.bias]
  all_goals intro i hi; simp [h.read i hi,bump]

private theorem Agree.retire {xs} {a b : Form F} (h : Agree xs a b)
    (mask : Nat → Bool) (sub : ∀ i, mask i → i ∈ xs) (width : Nat) (w : Nat → F) :
    Agree xs (specialize width mask w a) (specialize width mask w b) := by
  have same : (fun i => if mask i then a.coeff i else 0) =
      (fun i => if mask i then b.coeff i else 0) := by
    funext i
    split
    · exact h.read _ (sub _ ‹_›)
    · rfl
  exact ⟨by simp [specialize,h.bias,same], fun i hi => by simp [specialize,h.read i hi]⟩

private theorem Agree.shift {xs} {a b : Form F} (h : Agree xs a b)
    (u : Nat → F) (d : Def) (hz : d.z ∈ xs) :
    Agree xs (back u d a) (back u d b) := by
  cases op : d.op <;> simp only [back,op,h.read d.z hz] <;>
    repeat' apply Agree.seed
  all_goals exact h

private theorem Agree.product {xs} {a b : Form F} (h : Agree xs a b)
    (u v : Nat → F) (d : Def) (hz : d.z ∈ xs) :
    Agree xs ⟨a.bias, DeltaTape.back u v d a.coeff⟩
      ⟨b.bias, DeltaTape.back u v d b.coeff⟩ := by
  refine ⟨h.bias,?_⟩
  intro i hi
  cases op : d.op <;> simp [DeltaTape.back,op,bump,h.read i hi,h.read d.z hz]

theorem operands {d : Def} {g : Gate} (h : d.gate = g) :
    d.x ∈ g.reads ∧ d.y ∈ g.reads ∧ d.z ∈ g.reads := by
  rw [← h]
  cases op : d.op <;> simp [Def.gate,op,Gate.reads]

private theorem remote {i : Nat} {s : Source} (off : s ≠ .wire i) (a : Form F) (k : F) :
    (step a s k).coeff i = a.coeff i := by
  cases s <;> simp [step,bump] at * <;> grind

private theorem localStep {g : Gate} {j row slots seen live fresh}
    (extra : ∀ d : Def, fresh = some d → d.gate = g)
    (s : Source) (input : ∀ i, s = .wire i → i ∈ g.reads)
    (width : Nat) (w u v : Nat → F) (k : F) :
    let e := event j g row (Boundary.select .affine slots seen g) fresh live
    Local (access e) (fun a =>
      specialize width e.action.retire w (DeltaSweep.cross u v e (step a s k))) := by
  let e := event j g row (Boundary.select .affine slots seen g) fresh live
  constructor
  · intro a b h
    have seeded := h.seed s k
    apply Agree.retire _ _ (by simp [event,access]; grind)
    cases defn : Boundary.select .affine slots seen g with
    | some d => exact seeded.shift u d (operands (Boundary.selected defn).1).2.2
    | none =>
      cases product : fresh with
      | none => exact seeded
      | some d => exact seeded.product u v d (operands (extra _ product)).2.2
  · intro a i absent
    change i ∉ g.reads at absent
    have unchanged := remote (s:=s) (i:=i) (fun h => absent (input i h)) a k
    simp only [specialize]
    rw [if_neg (by simp [event,absent])]
    cases defn : Boundary.select .affine slots seen g with
    | some d =>
      obtain ⟨x,y,z⟩ := operands (Boundary.selected defn).1
      exact (AffineTape.unchanged u _ d i (by grind) (by grind) (by grind)).trans unchanged
    | none =>
      cases product : fresh with
      | none => exact unchanged
      | some d =>
        obtain ⟨x,y,z⟩ := operands (extra _ product)
        have hx : i ≠ d.x := by grind
        have hy : i ≠ d.y := by grind
        have hz : i ≠ d.z := by grind
        change DeltaTape.back u v d (step a s k).coeff i = _
        cases op : d.op <;> simp [DeltaTape.back,op,bump,hx,hy,hz,unchanged]
  · intro a i _ close
    simp only [specialize]
    split
    · rfl
    · rename_i notRetired
      simp only [access,Bool.or_eq_true,beq_iff_eq] at close
      have dest := close.resolve_left notRetired
      cases h : Boundary.select .affine slots seen g <;> simp [event,h] at dest
      rename_i d
      subst i
      have ne : d.x ≠ d.z ∧ d.y ≠ d.z := by
        simp [Boundary.select,guard,Option.bind_eq_some_iff] at h
        exact h.2.2.2
      exact cleared u _ d ne.1 ne.2

-- A correction uses the accumulated coefficient of z. It reads no
-- other slot except to add to the existing operand contributions.
private theorem Agree.insert {t : Event} {a b : Form F}
    (known : Agree t.reads a b) (hit : ∀ d : Def, t.product = some d → d.z ∈ t.reads)
    (notes : Def → Option (FusedSweep.Line F)) :
    Agree t.reads (FusedSweep.insert notes t a) (FusedSweep.insert notes t b) := by
  unfold FusedSweep.insert
  split
  · exact known
  · rename_i d found
    split
    · exact known
    · simp only [FusedSweep.move, known.read _ (hit d found)]
      exact (((known.seed _ _).seed _ _).seed _ _).seed _ _

-- Ordinary, two-pass and fused updates use the same physical schedule.
inductive Pass (F : Type)
  | ordinary (u : Nat → F)
  | delta (u v : Nat → F)
  | fused (mode : Mode) (v : Nat → F) (notes : Def → Option (FusedSweep.Line F))

def Pass.apply (p : Pass F) (width : Nat) (t : Event × F) (a : Form F) : Form F :=
  match p with
  | .ordinary u => (action t).apply width u (step a (source t) t.2)
  | .fused mode v notes => FusedSweep.apply mode width v notes t a
  | .delta u v =>
    let seed := step a (DeltaSweep.varying (source t)) t.2
    specialize width t.1.action.retire (DeltaTape.change u v) (DeltaSweep.cross u v t.1 seed)

private theorem localEvent {g : Gate} {j row slots seen live} (h : layout g = some row)
    (p : Pass F) (width : Nat) (k : F) :
    let t := event j g row (Boundary.select .affine slots seen g) (Boundary.select .opening slots seen g) live
    Local (access t) (p.apply width (t,k)) := by
  let t := event j g row (Boundary.select .affine slots seen g) (Boundary.select .opening slots seen g) live
  have wire (i : Nat) (hit : source (t,k) = .wire i) : i ∈ g.reads := by
    cases hd : Boundary.select .affine slots seen g <;> simp [source,t,event,hd] at hit
    exact operand j h hit
  have plain (v : Nat → F) (s : Source) (weight : F) (read : ∀ i, s = .wire i → i ∈ g.reads) :
      Local (access t) (fun a => t.action.apply width v (step a s weight)) := by
    have ok := localStep (j := j) (row := row) (slots := slots) (seen := seen) (live := live)
      (fresh := none) (by simp) s read width v v v weight
    cases hd : Boundary.select .affine slots seen g <;>
      simpa [LiveTape.Action.apply,LiveTape.Action.transfer,t,event,hd,access,DeltaSweep.cross] using ok
  cases p with
  | ordinary u => exact plain u _ k wire
  | fused mode v notes =>
    have scope (i) (eq : FusedSweep.seed mode (t,k) = .wire i) : i ∈ g.reads := by
      cases mode with
      | residual => exact wire i eq
      | expanded => exact operand j h eq
    have retire : Local (access t) (t.action.apply width v) :=
      plain v .zero 0 (by simp)
    have fromRow : ∀ d, t.product = some d → d.gate = g := fun _ hit => FusedSweep.origin hit
    constructor
    · intro a b same
      apply retire.depends
      exact Agree.insert (t:=t) (same.seed (FusedSweep.seed mode (t,k)) k)
        (fun d found => (operands (fromRow d found)).2.2) notes
    · intro a i absent
      let seed := step a (FusedSweep.seed mode (t,k)) k
      change (t.action.apply width v (FusedSweep.insert notes t seed)).coeff i = a.coeff i
      rw [retire.outside _ _ absent]
      have quiet : seed.coeff i = a.coeff i :=
        remote (fun eq => absent (scope i eq)) a k
      unfold FusedSweep.insert
      split
      · exact quiet
      · rename_i d hit
        split
        · exact quiet
        · exact (FusedSweep.outside d _ seed (by rw [fromRow d hit]; exact absent)).trans quiet
    · intro a i hi ended
      exact retire.clears _ i hi ended
  | delta u v =>
    apply localStep (fun _ hd => (Boundary.selected hd).1) _ _ width (DeltaTape.change u v) u v k
    intro i hit
    apply wire
    change DeltaSweep.varying (source (t,k)) = .wire i at hit
    cases hs : source (t,k) <;> simp [DeltaSweep.varying,hs] at hit ⊢
    exact hit

def logical (p : Pass F) (width : Nat) (ts : List (Event × F)) :=
  ts.foldr (p.apply width) ⟨0,fun _ => 0⟩

def physical (c : Colors) (p : Pass F) (width : Nat) (ts : List (Event × F)) :=
  ts.foldr (fun t => place c (access t.1) (p.apply width t))
    ⟨0, Array.replicate c.peak 0⟩

private theorem simulate {c : Colors} {p : Pass F} {width ts o}
    (ok : validate c (ts.map (access ∘ Prod.fst)) = some o)
    (valid : ∀ t ∈ ts, Local (access t.1) (p.apply width t)) :
    Represents c o (physical c p width ts) (logical p width ts) := by
  induction ts generalizing o with
  | nil =>
    simp [validate] at ok
    subst o
    constructor <;> simp [physical,logical,Array.getElem?_replicate] <;> grind
  | cons t ts ih =>
    simp [validate,Option.bind_eq_some_iff] at ok
    obtain ⟨tail,h,act⟩ := ok
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp valid
    exact preserve first act (ih h rest)

private theorem localEvents (p : Pass F) (width : Nat) {slots gs j seen live}
    {ts : List (Event × F)} (order : ts.map Prod.fst = timeline slots j gs seen live) :
    ∀ t ∈ ts, Local (access t.1) (p.apply width t) := by
  induction gs generalizing seen live ts with
  | nil => simp [timeline] at order; simp [order]
  | cons g gs ih =>
    rw [timeline] at order
    cases h : layout g with
    | none => rw [h] at order; exact ih order
    | some r =>
      rw [h] at order
      obtain ⟨⟨t,k⟩,tail,rfl,rfl,link⟩ := List.map_eq_cons_iff.mp order
      exact List.forall_mem_cons.mpr ⟨localEvent h p width k,ih link⟩

theorem uniform (slots gs seen live j) :
    (timeline slots j gs seen live).map access = (timeline slots .x gs seen live).map access := by
  induction gs generalizing seen live with
  | nil => rfl
  | cons g gs ih =>
    rw [timeline,timeline]
    cases layout g <;> simp [ih,event,access]

def check (plan : Record.Plan) (c : Colors) :=
  c.peak ≤ plan.slots.length && c.slots.size == plan.slots.length &&
    (validate c ((timeline plan.slots.toArray .x plan.gates ∅ []).map access)).any
      (fun o => o.all Option.isNone)

theorem refine_order {plan c j} {ts : List (Event × F)} (p : Pass F)
    (safe : check plan c = true)
    (order : ts.map Prod.fst = timeline plan.slots.toArray j plan.gates ∅ []) :
    (physical c p plan.slots.length ts).data = Array.replicate c.peak 0 ∧
    (physical c p plan.slots.length ts).bias = (logical p plan.slots.length ts).bias := by
  obtain ⟨o,ok,empty⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp safe).2
  rw [← uniform _ _ _ _ j,← order,List.map_map] at ok
  have rep := simulate ok (localEvents p plan.slots.length order)
  refine ⟨Array.ext_getElem? ?_,rep.bias⟩
  intro i
  rw [Array.getElem?_replicate]
  split
  · rename_i h
    have hi : i < o.size := by rwa [← rep.width,rep.peak]
    have none := Option.isNone_iff_eq_none.mp (Array.all_eq_true.mp empty i hi)
    exact rep.clean i (by rw [Array.getElem?_eq_getElem hi,none])
  · exact Array.getElem?_eq_none (by rw [rep.peak]; omega)

theorem refinement {plan c j ws} {ts : List (Event × F)} (p : Pass F)
    (safe : check plan c = true)
    (attached : attach (timeline plan.slots.toArray j plan.gates ∅ []) ws = some ts) :
    (physical c p plan.slots.length ts).data = Array.replicate c.peak 0 ∧
    (physical c p plan.slots.length ts).bias = (logical p plan.slots.length ts).bias := by
  exact refine_order p safe (DeltaSweep.attached_order attached)

theorem ordinary (w : Nat → F) (width ts) :
    logical (.ordinary w) width ts = DeltaSweep.base width w ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold logical DeltaSweep.base at *
    rw [List.foldr_cons,ih,LiveTape.sweep]
    rfl

private theorem delta (u v : Nat → F) (width ts) :
    logical (.delta u v) width ts = DeltaSweep.sweep width u v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold logical at *
    rw [List.foldr_cons,ih,DeltaSweep.sweep]
    rfl

def stream (c : Colors) (p : Record.Plan) (u : Nat → F)
    (j : Extraction.Slot) (n : Nat) (z : F) (active pad : List F) : Option F := do
  let ts ← weighted p j n z active pad
  return (physical c (.ordinary u) p.slots.length ts).bias

def update (c : Colors) (width : Nat) (u v : Nat → F)
    (j : Extraction.Slot) (ts : List (Event × F)) : F :=
  let prior := (physical c (.ordinary u) width ts).bias
  match j with
  | .add | .mul => prior
  | _ => prior + (physical c (.delta u v) width ts).bias

def streamFrom (c : Colors) (p : Record.Plan) (u v : Nat → F)
    (j : Extraction.Slot) (n : Nat) (z : F) (active pad : List F) : Option F := do
  let ts ← weighted p j n z active pad
  return update c p.slots.length u v j ts

theorem residual {p c} (safe : check p c = true) (u : Nat → F)
    (j : Extraction.Slot) (n : Nat) (z : F) (active pad : List F) :
    stream c p u j n z active pad = ResidualSweep.stream p u j n z active pad := by
  unfold stream ResidualSweep.stream
  cases h : weighted p j n z active pad with
  | none => rfl
  | some ts =>
    unfold weighted at h
    have eq := (refinement (.ordinary u) safe h).2
    rw [ordinary] at eq
    exact congrArg some eq

theorem changes {p c} (safe : check p c = true) (u v : Nat → F)
    (j : Extraction.Slot) (n : Nat) (z : F) (active pad : List F) :
    streamFrom c p u v j n z active pad = DeltaSweep.stream p u v j n z active pad := by
  unfold streamFrom DeltaSweep.stream
  cases h : weighted p j n z active pad with
  | none => rfl
  | some ts =>
    unfold weighted at h
    have a := (refinement (.ordinary u) safe h).2
    have b := (refinement (.delta u v) safe h).2
    rw [ordinary] at a
    rw [delta] at b
    cases j <;> simp [update,DeltaSweep.update,a,b]

-- With the same physical coloring, both layouts return their direct
-- weighted column and leave every adjoint slot free.
theorem corrected {q p c right ys j ws ts notes}
    (mode : Mode) (e : Air.Encoding F q) (safe : check p c = true)
    (new : Record.prepare p right = some ys) (ok₁ : Record.check p right = true)
    (valid : ∀ t ∈ timeline p.slots.toArray j p.gates ∅ [],
      FusedSweep.Agrees (e.cast ∘ Record.values ys) notes t)
    (pairs : FusedSweep.pair mode (timeline p.slots.toArray j p.gates ∅ []) ws = some ts) :
    let v := e.cast ∘ Record.values ys
    let done := physical c (.fused mode v notes) p.slots.length ts
    done.data = Array.replicate c.peak 0 ∧ done.bias = FusedSweep.direct mode p j v ws := by
  obtain ⟨clear,result⟩ := refine_order
    (.fused mode (e.cast ∘ Record.values ys) notes) safe (FusedSweep.paired pairs)
  exact ⟨clear,result.trans ((FusedSweep.current_value mode e new ok₁ valid pairs).2.trans
    (FusedSweep.total_eq _ pairs))⟩

theorem fused_value [DecidableEq F] {q p c left right xs ys j ws ts}
    (mode : Mode) (e : Air.Encoding F q) (safe : check p c = true)
    (old : Record.prepare p left = some xs) (new : Record.prepare p right = some ys)
    (ok₀ : Record.check p left = true) (ok₁ : Record.check p right = true)
    (pairs : FusedSweep.pair mode (timeline p.slots.toArray j p.gates ∅ []) ws = some ts) :
    let u := e.cast ∘ Record.values xs
    let v := e.cast ∘ Record.values ys
    let done := physical c (.fused mode v (FusedSweep.record u v)) p.slots.length ts
    done.data = Array.replicate c.peak 0 ∧ done.bias = FusedSweep.direct mode p j v ws := by
  exact corrected mode e safe new ok₁ (FusedSweep.generated e old new ok₀ ok₁ j) pairs

-- A single adjoint array and bias per column suffice. The optimizer
-- may drop any record whose field output is unchanged.
def fusedStream [DecidableEq F] (c : Colors) (p : Record.Plan) (u v : Nat → F)
    (j : Extraction.Slot) (n : Nat) (z : F) (active pad : List F) : Option F := do
  let ts ← weighted p j n z active pad
  return (physical c (.fused .residual v (FusedSweep.record u v)) p.slots.length ts).bias

theorem fused_eq [DecidableEq F] {q p c left right xs ys} (e : Air.Encoding F q)
    (safe : check p c = true)
    (old : Record.prepare p left = some xs) (new : Record.prepare p right = some ys)
    (ok₀ : Record.check p left = true) (ok₁ : Record.check p right = true)
    (j : Extraction.Slot) (n) (z : F) (active pad : List F) :
    let u := e.cast ∘ Record.values xs
    let v := e.cast ∘ Record.values ys
    fusedStream c p u v j n z active pad = streamFrom c p u v j n z active pad := by
  dsimp only
  rw [changes safe, ← FusedSweep.same e old new ok₀ ok₁]
  unfold fusedStream FusedSweep.stream
  cases hit : weighted p j n z active pad with
  | none => rfl
  | some ts =>
    unfold weighted at hit
    exact congrArg some (refinement (.fused .residual _ _) safe hit).2

theorem streamed_opening {q plan left right xs ys n c} (e : Air.Encoding F q)
    (safe : check plan c = true)
    (old : Record.prepare plan left = some xs) (new : Record.prepare plan right = some ys)
    (ok₀ : Record.check plan left = true) (ok₁ : Record.check plan right = true)
    {active pad : List F} {z : F} {table : F → Air.Row F}
    (count : active.length = (Residual.active (Boundary.residuals plan)).length)
    (positive : 0 < n) (roots : Extraction.Roots n (active ++ pad)) (away : z^n ≠ 1)
    (rows : (active ++ pad).map table = Residual.table plan (e.cast ∘ Record.values ys) n)
    (j : Extraction.Slot) :
    streamFrom c plan (e.cast ∘ Record.values xs) (e.cast ∘ Record.values ys) j n z active pad =
      some (Extraction.expected n (active ++ pad) table z j) := by
  rw [changes safe]
  exact DeltaSweep.streamed_opening e old new ok₀ ok₁ count positive roots away rows j

#print axioms forward
#print axioms prefill_eq
#print axioms refinement
#print axioms residual
#print axioms changes
#print axioms corrected
#print axioms fused_value
#print axioms fused_eq
#print axioms streamed_opening
end No.SlotSweep
