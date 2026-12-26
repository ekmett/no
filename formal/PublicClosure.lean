import WireSplit
import WireReads

/- Public closure for the original wire IDs in tape/disclosure.rs.
   The disclosure pairs already contain decoded naturals. Width,
   eligibility and duplicate checks precede the forward pass. -/
namespace No.PublicClosure
open Record AffineTape WireSplit

def Valid (p : Plan) (shown : Disclosure) :=
  (shown.map Prod.fst).Nodup ∧
  ∀ pair ∈ shown, eligible p pair.1 ∧ pair.2 < 2^p.width

instance (p shown) : Decidable (Valid p shown) := by unfold Valid; infer_instance

def initial (p : Plan) (shown : Disclosure) : Known :=
  fun i => p.slots[i]?.join.orElse fun _ => shown.lookup i

def read (m : Known) : Values := fun i => (m i).getD 0

def put {A : Type} (m : Nat → A) (i : Nat) (x : A) : Nat → A :=
  fun j => if j = i then x else m j

-- No equality or comparison propagates a value. The opening scan
-- already excludes aliased destinations and subsequent writers.
def propagate : List Def → (Nat → Bool) → Nat → Bool
  | [], m => m
  | d::ds, m => propagate ds (put m d.z (m d.x && m d.y))

def visible (p : Plan) (ids : List Nat) :=
  propagate (Boundary.definitions .opening p)
    (fun i => (p.slots[i]?.join).isSome || ids.contains i)

def closed (m : Nat → Bool) (g : Gate) := g.reads.all m

def run (width : Nat) : List Def → Known → Option Known
  | [], m => some m
  | d::ds, m =>
    if (m d.x).isSome && (m d.y).isSome then
      if d.result (read m) < 2^width then
        run width ds (put m d.z (some (d.result (read m)))) else none
    else run width ds (put m d.z none)

def evaluate (p : Plan) (shown : Disclosure) : Option Known := do
  guard (Valid p shown)
  let m ← run p.width (Boundary.definitions .opening p) (initial p shown)
  guard (p.gates.all fun g => !closed (visible p (shown.map Prod.fst)) g || test (read m) g)
  return m

-- Only the remaining obligations change. The trace layout stays fixed.
def rest (p : Plan) (shown : Disclosure) :=
  (Boundary.residuals p).filter fun g => !closed (visible p (shown.map Prod.fst)) g

variable {p : Plan} {shown : Disclosure} {m out : Known} {ds : List Def}
    {d : Def} {w i n : Nat} {inputs xs : List Nat}

private theorem untouched {m : Nat → Bool} (free : i ∉ ds.map Def.z) :
    propagate ds m i = m i := by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨ne,absent⟩ := not_or.mp (by simpa only [List.map_cons,List.mem_cons] using free)
    rw [propagate,ih absent,put,if_neg ne]

private theorem operands {mark : Nat → Bool} (ord : Ordered ds) (hit : d ∈ ds) :
    propagate ds mark d.z = (propagate ds mark d.x && propagate ds mark d.y) := by
  induction ds generalizing mark with
  | nil => contradiction
  | cons h ds ih =>
    obtain ⟨fresh,x,y,tail⟩ := ord
    rcases List.mem_cons.mp hit with rfl|later
    · rw [untouched x,untouched y,propagate,untouched fresh,put,if_pos rfl]
    · exact ih tail later

theorem product {ids : List Nat} (hit : d ∈ Boundary.definitions .opening p) :
    visible p ids d.z = (visible p ids d.x && visible p ids d.y) :=
  operands (Boundary.ordered .opening p) hit

private theorem result_shape (ok : run w ds m = some out) :
    (fun i => (out i).isSome) = propagate ds (fun i => (m i).isSome) := by
  induction ds generalizing m with
  | nil => cases ok; rfl
  | cons d ds ih =>
    rw [run] at ok
    rw [propagate]
    split at ok
    · rename_i yes
      split at ok
      · rw [ih ok]
        congr 1
        funext i
        by_cases h : i = d.z <;> simp [put,yes,h]
      · contradiction
    · rename_i no
      rw [ih ok]
      congr 1
      funext i
      by_cases h : i = d.z <;> simp [put,no,h]

theorem evaluate_iff :
    evaluate p shown = some out ↔ Valid p shown ∧
      run p.width (Boundary.definitions .opening p) (initial p shown) = some out ∧
      ∀ g ∈ p.gates, closed (visible p (shown.map Prod.fst)) g → g.holds (read out) := by
  simp [evaluate,guard,Option.bind_eq_some_iff,List.all_eq_true,test_iff]

private theorem lookup (i : Nat) (shown : Disclosure) :
    (shown.lookup i).isSome = decide (i ∈ shown.map Prod.fst) := by
  induction shown with
  | nil => simp
  | cons pair xs ih =>
    obtain ⟨k,x⟩ := pair
    by_cases h : i = k
    · simp [List.lookup,h]
    · simp [List.lookup,show (i == k) = false from beq_eq_false_iff_ne.mpr h,ih,h]

private theorem matches_shape (ran : run p.width (Boundary.definitions .opening p)
    (initial p shown) = some out) (i : Nat) :
    (out i).isSome = visible p (shown.map Prod.fst) i := by
  have eq := result_shape ran
  have same (i : Nat) : ((initial p shown) i).isSome =
      ((p.slots[i]?.join).isSome || (shown.map Prod.fst).contains i) := by
    unfold initial
    cases p.slots[i]?.join <;> simp [Option.orElse,lookup]
  simp only [same] at eq
  exact congrFun eq i

theorem shape (ok : evaluate p shown = some out) (i : Nat) :
    (out i).isSome = visible p (shown.map Prod.fst) i :=
  matches_shape (evaluate_iff.mp ok).2.1 i

def Bound (v : Values) (m : Known) := ∀ i x, m i = some x → v i = x
def Pins (shown : Disclosure) (v : Values) := ∀ i x, (i,x) ∈ shown → v i = x
def Cuts (p : Plan) (m : Known) (v : Values) :=
  ∀ i ∈ Boundary.cutOrder p, ∀ x, m i = some x → v i = x

private theorem seed (ready : prepare p inputs = some xs) (pins : Pins shown (values xs)) :
    Bound (values xs) (initial p shown) := by
  intro i x hit
  unfold initial at hit
  cases e : p.slots[i]?.join with
  | some a =>
    simp [e] at hit
    subst x
    exact Scalar.constant (prepare_iff.mp ready).1 (Option.join_eq_some_iff.mp e)
  | none =>
    simp [e] at hit
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    exact pins i x (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self)

private theorem preserve (ok : run w ds m = some out) (free : i ∉ ds.map Def.z) :
    out i = m i := by
  induction ds generalizing m with
  | nil => cases ok; rfl
  | cons d ds ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at free
    rw [run] at ok
    split at ok
    · split at ok
      · exact (ih ok free.2).trans (if_neg free.1)
      · contradiction
    · exact (ih ok free.2).trans (if_neg free.1)

variable {v : Values}

private theorem insert (base : Bound v m) {x : Option Nat} (hit : ∀ a, x = some a → v i = a) :
    Bound v (put m i x) := by
  intro j y ok
  by_cases same : j = i
  · subst j; exact hit y (by simpa [put] using ok)
  · exact base j y (by simpa [put,same] using ok)

private theorem result (base : Bound v m) (known : ((m d.x).isSome && (m d.y).isSome) = true)
    (holds : d.gate.holds v) : v d.z = d.result (read m) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp known
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp a
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp b
  rw [(Def.holds d v).mp holds]
  simp [Def.result,read,hx,hy,base _ _ hx,base _ _ hy]

private theorem destination {a b : Def} (eq : a.gate = b.gate) : a.z = b.z := by
  cases h : a.op <;> cases k : b.op <;> simp [Def.gate,h,k] at eq <;> exact eq.2.2

private theorem unique {a b : Def} (ord : Ordered ds) (h : a ∈ ds) (k : b ∈ ds)
    (eq : a.z = b.z) : a = b := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    rcases List.mem_cons.mp h with rfl|ha <;> rcases List.mem_cons.mp k with rfl|hb
    · rfl
    · exact False.elim (ord.1 (eq.symm ▸ List.mem_map_of_mem hb))
    · exact False.elim (ord.1 (eq ▸ List.mem_map_of_mem ha))
    · exact ih ord.2.2.2 ha hb

private theorem classified (hit : d ∈ Boundary.definitions .opening p) :
    d.gate ∈ (Boundary.definitions .affine p).map Def.gate ∨ d.z ∈ Boundary.cutOrder p := by
  by_cases aff : d.z ∈ (Boundary.definitions .affine p).map Def.z
  · obtain ⟨a,ha,e⟩ := List.mem_map.mp aff
    have other := (Boundary.affine_sublist p).subset (List.mem_map_of_mem ha)
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp other
    obtain rfl := unique (Boundary.ordered .opening p) hb hit ((destination eq).trans e)
    exact Or.inl (List.mem_map.mpr ⟨a,ha,eq.symm⟩)
  · exact Or.inr ((Boundary.mem_cutOrder p _).mpr ⟨List.mem_map_of_mem hit,aff⟩)

-- Closure is valid for a possibly false record. An affine result is
-- justified by its exact omitted equation. Every publicly computed
-- product retained by the residual layout must be compared separately.
private theorem replay_bound (base : Bound v m) (ord : Ordered ds)
    (picked : ds ⊆ Boundary.definitions .opening p)
    (affine : Accept ((Boundary.definitions .affine p).map Def.gate) v)
    (cuts : Cuts p out v) (ok : run w ds m = some out) : Bound v out := by
  induction ds generalizing m with
  | nil => cases ok; exact base
  | cons d ds ih =>
    have rest {u : Known} (start : Bound v u) := ih start ord.2.2.2
      (fun _ h => picked (List.mem_cons_of_mem _ h))
    rw [run] at ok
    split at ok
    · rename_i known
      split at ok
      · apply rest _ ok
        apply insert base
        intro x eq
        obtain rfl := Option.some.inj eq
        rcases classified (picked List.mem_cons_self) with a|cut
        · exact result base known (affine _ a)
        · exact cuts _ cut _ ((preserve ok ord.1).trans (if_pos rfl))
      · contradiction
    · exact rest (insert base (by simp)) ok

private theorem replay_complete (base : Bound v m)
    (honest : ∀ d ∈ ds, d.gate.holds v ∧ v d.z < 2^w) :
    ∃ out, run w ds m = some out ∧ Bound v out := by
  induction ds generalizing m with
  | nil => exact ⟨m,rfl,base⟩
  | cons d ds ih =>
    obtain ⟨⟨holds,small⟩,tail⟩ := List.forall_mem_cons.mp honest
    rw [run]
    split
    · rename_i known
      have eq := result base known holds
      rw [if_pos (by rwa [← eq])]
      exact ih (insert base (by simpa using eq)) tail
    · exact ih (insert base (by simp)) tail

theorem bound (ready : prepare p inputs = some xs) (pins : Pins shown (values xs))
    (ok : evaluate p shown = some out)
    (affine : Accept ((Boundary.definitions .affine p).map Def.gate) (values xs))
    (cuts : Cuts p out (values xs)) : Bound (values xs) out :=
  replay_bound (seed ready pins) (Boundary.ordered .opening p) (fun _ h => h)
    affine cuts (evaluate_iff.mp ok).2.1

private theorem held {g : Gate} (same : Bound v out)
    (known : ∀ i ∈ g.reads, (out i).isSome) : g.holds v ↔ g.holds (read out) := by
  apply congr_gate
  intro i hi
  obtain ⟨x,yes⟩ := Option.isSome_iff_exists.mp (known i hi)
  simp [read,yes,same i x yes]

theorem honest (ready : prepare p inputs = some xs) (valid : Valid p shown)
    (pins : Pins shown (values xs)) (yes : Record.check p inputs = true) :
    ∃ out, evaluate p shown = some out ∧ Bound (values xs) out := by
  have all : Accept p.gates (values xs) := by
    simpa [Record.check,ready,List.all_eq_true,test_iff,Accept] using yes
  have ok : ∀ d ∈ Boundary.definitions .opening p,
      d.gate.holds (values xs) ∧ values xs d.z < 2^p.width := by
    intro d hd
    have hit := Boundary.included .opening p _ (List.mem_map_of_mem hd)
    exact ⟨all _ hit,range_ok (prepare_iff.mp ready).2 _ hit _
      (by cases h : d.op <;> simp [Def.gate,h,Gate.reads])⟩
  obtain ⟨out,ran,same⟩ := replay_complete (seed ready pins) ok
  refine ⟨out,evaluate_iff.mpr ⟨valid,ran,?_⟩,same⟩
  intro g hg known
  exact (held same (fun i hi => by rw [matches_shape ran]; exact List.all_eq_true.mp known i hi)).mp
    (all _ hg)

/-- The split is exact on the original prepared words. Neither the
    supplied pins alone nor public success suffices. Every remaining
    comparison, disequality, alias and repeated writer stays in rest. -/
theorem split (ready : prepare p inputs = some xs) (pins : Pins shown (values xs)) :
    Valid p shown ∧ Record.check p inputs = true ↔
    ∃ out, evaluate p shown = some out ∧ Cuts p out (values xs) ∧
      Accept ((Boundary.definitions .affine p).map Def.gate) (values xs) ∧
      Accept (rest p shown) (values xs) := by
  constructor
  · rintro ⟨valid,yes⟩
    obtain ⟨out,ok,same⟩ := honest ready valid pins yes
    obtain ⟨omitted,gates⟩ := (Residual.check_iff .affine ready).mp yes
    exact ⟨out,ok,fun i _ => same i,omitted,fun g h => gates g (List.mem_filter.mp h).1⟩
  · rintro ⟨out,ok,cuts,affine,privateGates⟩
    have same := bound ready pins ok affine cuts
    obtain ⟨valid,ran,checked⟩ := evaluate_iff.mp ok
    refine ⟨valid,(Residual.check_iff .affine ready).mpr ⟨affine,?_⟩⟩
    intro g hg
    by_cases known : closed (visible p (shown.map Prod.fst)) g
    · have mem := (Residual.covers (Boundary.partition .affine p) g).mpr (.inr hg)
      apply (held same ?_).mpr (checked g mem known)
      intro i hi
      rw [matches_shape ran]
      exact List.all_eq_true.mp known i hi
    · exact privateGates g (List.mem_filter.mpr ⟨hg,by simp [known]⟩)

-- Even a nonlinear product is public exactly when both inputs are.
-- This computes the word from public data, before binding the result.
theorem public_result (ok : evaluate p shown = some out)
    (hit : d ∈ Boundary.definitions .opening p)
    (left : (out d.x).isSome) (right : (out d.y).isSome) :
    out d.z = some (d.result (read out)) := by
  have z : (out d.z).isSome := by
    rw [shape ok,product hit,← shape ok,← shape ok,left,right]; rfl
  have mem := Boundary.included .opening p _ (List.mem_map_of_mem hit)
  have visibleGate : closed (visible p (shown.map Prod.fst)) d.gate := by
    cases h : d.op <;>
      simp [Def.gate,h,closed,Gate.reads,← shape ok,left,right,z]
  have eq := (d.holds (read out)).mp ((evaluate_iff.mp ok).2.2 _ mem visibleGate)
  obtain ⟨x,val⟩ := Option.isSome_iff_exists.mp z
  rw [← eq,read,val]
  rfl

section Fixed
open WireOpening
variable {r t : Fixed p}

theorem agrees (ok : evaluate p shown = some out)
    (supplied : Matches r shown) (cuts : Cuts p out (values r.words)) : Agrees r out :=
  bound r.ready (fun i x h => (supplied i x h).2) ok r.omitted cuts

theorem cuts_iff (ok : evaluate p shown = some out) (a : Matches r shown) :
    Cuts p out (values r.words) ↔ Agrees r out :=
  ⟨agrees ok a,fun yes i _ => yes i⟩

-- A Fixed record has already passed the exact affine omissions and
-- side comparisons. What remains is agreement at the publicly derived
-- cuts and the nonpublic arithmetic rows, including equality rows.
theorem fixed_iff (ok : evaluate p shown = some out) (a : Matches r shown) :
    Record.check p r.inputs = true ↔ Cuts p out (values r.words) ∧
      Accept ((rest p shown).filter fun g => (Wiring.layout g).isSome) (values r.words) := by
  have pins : Pins shown (values r.words) := fun i x h => (a i x h).2
  constructor
  · intro yes
    obtain ⟨other,hit,cuts,_,accepted⟩ :=
      (split r.ready pins).mp ⟨(evaluate_iff.mp ok).1,yes⟩
    obtain rfl := Option.some.inj (ok.symm.trans hit)
    exact ⟨cuts,fun g hg => accepted g (List.mem_filter.mp hg).1⟩
  · rintro ⟨cuts,rows⟩
    apply And.right ((split r.ready pins).mpr ?_)
    refine ⟨out,ok,cuts,r.omitted,?_⟩
    intro g hg
    cases h : Wiring.layout g with
    | some row => exact rows g (List.mem_filter.mpr ⟨hg,by simp [h]⟩)
    | none =>
      have mem := (Residual.covers (Boundary.partition .affine p) g).mpr
        (.inr (List.mem_filter.mp hg).1)
      have side := r.comparisons g mem
      cases g <;> simp [Wiring.layout] at h <;> exact side

-- No hypothesis about the private residual equations of either record.
theorem independent (ok : evaluate p shown = some out)
    (a : Matches r shown) (b : Matches t shown)
    (left : Cuts p out (values r.words)) (right : Cuts p out (values t.words))
    (publicWire : visible p (shown.map Prod.fst) i) :
    values r.words i = values t.words i := by
  rw [← shape ok] at publicWire
  obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp publicWire
  exact (agrees ok a left i x eq).trans (agrees ok b right i x eq).symm

theorem reuse {F : Type} [Lean.Grind.Field F] {q : Nat} (e : Air.Encoding F q)
    (ok : evaluate p shown = some out) (a : Matches r shown)
    (cuts : Cuts p out (values r.words)) (f : Wiring.Form F) :
    let part := splitForm p e.cast out f
    linear e.cast (coefficients e.cast p f) r.bytes =
      part.bias + linear e.cast (coefficients e.cast p part) r.bytes :=
  splitKnown e r (agrees ok a cuts) f

end Fixed

-- A false record can still pass a modular projection. Exact public
-- checks remove only the public occurrences from its residual obligations.
theorem projected {q : Nat} {f : Values} (ready : prepare p inputs = some xs)
    (pins : Pins shown (values xs)) (ok : evaluate p shown = some out)
    (affine : Accept ((Boundary.definitions .affine p).map Def.gate) (values xs))
    (cuts : Cuts p out (values xs)) (link : Bridge.Linked p.gates (values xs) f q) :
    Bridge.Pass p.gates (values xs) f q ↔ Bridge.Pass (rest p shown) (values xs) f q := by
  have same := bound ready pins ok affine cuts
  have sub : ∀ g ∈ Boundary.residuals p, g ∈ p.gates :=
    fun g h => (Residual.covers (Boundary.partition .affine p) g).mpr (.inr h)
  rw [Residual.pass_iff affine link]
  constructor
  · intro pass
    exact ⟨fun g h => pass.1 g (List.mem_filter.mp h).1,
      fun g h => pass.2 g (List.mem_filter.mp h).1⟩
  · intro pass
    refine ⟨fun g h => link g (sub g h),?_⟩
    intro g hg
    by_cases known : closed (visible p (shown.map Prod.fst)) g
    · have exactGate := (held (g:=g) same (fun i hi =>
        by rw [shape ok]; exact List.all_eq_true.mp known i hi)).mpr
          ((evaluate_iff.mp ok).2.2 g (sub g hg) known)
      have verified : Bridge.Pass [g] (values xs) f q := Bridge.complete
        (by simpa [Accept] using exactGate)
        (fun a ha => by obtain rfl := List.mem_singleton.mp ha; exact link _ (sub _ hg))
      exact verified.2 _ List.mem_cons_self
    · exact pass.2 g (List.mem_filter.mpr ⟨hg,by simp [known]⟩)

theorem rejected_count {qs : List Nat} (ready : prepare p inputs = some xs)
    (pins : Pins shown (values xs)) (ok : evaluate p shown = some out)
    (affine : Accept ((Boundary.definitions .affine p).map Def.gate) (values xs))
    (cuts : Cuts p out (values xs)) (bad : Record.check p inputs = false)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, ∃ f, Bridge.Pass (rest p shown) (values xs) f q) :
    qs.length ≤ (Bridge.bits p.width (rest p shown) - 1) / 253 := by
  apply Bridge.accepted_count _ _ sep large passes
  · intro g h
    have sub := (Residual.covers (Boundary.partition .affine p) g).mpr
      (.inr (List.mem_filter.mp h).1)
    exact range_ok (prepare_iff.mp ready).2 _ sub
  · intro accepted
    have yes := ((split ready pins).mpr ⟨out,ok,cuts,affine,accepted⟩).2
    rw [bad] at yes
    contradiction

-- Filter the original callback order, never the physical row order.
-- Even a retained word with zero weight can occur in this stream.
def callbacks (p : Plan) (ids : List Nat) : List Nat :=
  (WireReads.wires p).filter fun i => !visible p ids i

theorem callbacks_iff (ok : evaluate p shown = some out) (spec : WireReads.Footprint p) :
    i ∈ callbacks p (shown.map Prod.fst) ↔ WireReads.needed p i ∧ out i = none := by
  simp [callbacks,spec.exactly,← shape ok]

section Response
open WireOpening Wiring
variable {r : Fixed p} {F : Type} [Lean.Grind.Field F] {q : Nat}

private theorem absent {log : List (Nat × F)} (miss : i ∉ log.map Prod.fst) :
    WireStream.vector log i = 0 := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,v⟩ := x
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    simp [WireStream.vector,bump,miss.1,ih miss.2]

theorem response (ok : evaluate p shown = some out)
    (a : Matches r shown) (cuts : Cuts p out (values r.words))
    (e : Air.Encoding F q) (large : 1 < q) {c} (safe : SlotSweep.check p c = true)
    (n : Nat) {rs : List F} (u : F) (j : Extraction.Slot)
    (rows : rs.length = (Residual.active (Boundary.residuals p)).length)
    (get : Nat → F)
    (privateWords : ∀ i ∈ callbacks p (shown.map Prod.fst), get i = e.cast (values r.words i)) :
    let f := query e.cast p n rs u j
    let part := splitForm p e.cast out f
    linear e.cast (coefficients e.cast p f) r.bytes =
      part.bias + dot get part.coeff p.slots.length := by
  intro f part
  have scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length := by
    obtain ⟨binding,range⟩ := prepare_iff.mp r.ready
    rw [← binding.width]
    exact range.2
  obtain ⟨data,ran,_,eq⟩ := WireStream.coefficients (n:=n) (z:=u) (j:=j) e large scope safe rows
  have emitted := (WireReads.footprint scope ran).1
  have off (i : Nat) (lt : i < p.slots.length)
      (miss : i ∉ callbacks p (shown.map Prod.fst)) : part.coeff i = 0 := by
    rw [show part = splitForm p e.cast out f from rfl,coordinate]
    split
    · rfl
    · rename_i hidden
      rw [shape ok] at hidden
      rw [show f.coeff i = WireStream.vector data.reversed i from (eq.2 i lt).symm]
      apply absent
      intro mem
      apply miss
      rw [callbacks,List.mem_filter,← emitted,List.map_reverse,List.mem_reverse]
      exact ⟨mem,by simp [hidden]⟩
  rw [reuse e ok a cuts,bytes_dot r.toBounded e]
  suffices ∀ k ≤ p.slots.length, dot (e.cast ∘ values r.words) part.coeff k =
      dot get part.coeff k by exact congrArg (part.bias + ·) (this _ (Nat.le_refl _))
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro le
    rw [dot,dot,ih (by omega),Function.comp_apply]
    by_cases hit : k ∈ callbacks p (shown.map Prod.fst)
    · rw [privateWords k hit]
    · rw [off k le hit]; grind
end Response

section Controls

-- Original slots 3 and 4 are literals. Slot 5 is a public product
-- cut. The two private squares and their affine sum stay private.
private def triangle : Plan :=
  ⟨16,[none,none,none,some 1,some 24,none,none,none,none],
    [.le 3 0,.le 0 4,.le 3 1,.le 1 4,.lt 0 1,.mul 2 2 5,.mul 0 0 6,
      .mul 1 1 7,.add 6 7 8,.eq 8 5]⟩
private def publicPin : Disclosure := [(2,25)]

#guard Record.check triangle [7,24,25,625,49,576,625]
#guard Record.check triangle [15,20,25,625,225,400,625]
#guard (List.range 9).filter (visible triangle [2]) == [2,3,4,5]
#guard (Boundary.cutOrder triangle).contains 5
#guard ((callbacks triangle [2]).mergeSort) == [0,1,6,7]
#guard (Residual.active (Boundary.residuals triangle)).length == 4
#guard (evaluate triangle publicPin).bind (· 5) == some 625
#guard (evaluate triangle [(2,25),(2,25)]).isNone
#guard (evaluate triangle [(3,1)]).isNone
#guard (evaluate triangle [(5,625)]).isNone
#guard (evaluate triangle [(2,256)]).isNone
#guard (evaluate triangle [(2,65536)]).isNone
#guard (evaluate triangle [(0,24),(1,7)]).isNone

-- A false candidate can pass all nonpublic gates and match the pin.
-- The public evaluator computes 625 but the candidate stores 25.
#guard
  let bad := [3,4,25,25,9,16,25]
  match prepare triangle bad, evaluate triangle publicPin with
  | some xs, some known =>
    let v := values xs
    v 2 == 25 && (rest triangle publicPin).all (test v) &&
    ((Boundary.definitions .affine triangle).map Def.gate).all (test v) &&
    known 5 != some (v 5) && !(Record.check triangle bad)
  | _,_ => false

-- No propagation through equality, aliased or already-seen results.
#guard
  let p : Plan := ⟨16,[none,none,none,none],
    [.eq 0 1,.add 0 0 1,.mul 2 0 2,.ne 1 3]⟩
  (List.range 4).filter (visible p [0]) == [0] && (rest p [(0,2)]).length == 4
#guard
  let p : Plan := ⟨16,[none,none],[.mul 0 0 1,.add 0 0 1]⟩
  (evaluate p [(0,3)]).isNone
#guard
  let p : Plan := ⟨16,[none,none],[.ne 0 1]⟩
  (evaluate p [(0,3),(1,3)]).isNone

end Controls

#print axioms shape
#print axioms honest
#print axioms split
#print axioms public_result
#print axioms agrees
#print axioms fixed_iff
#print axioms independent
#print axioms reuse
#print axioms projected
#print axioms rejected_count
#print axioms callbacks_iff
#print axioms response
end No.PublicClosure
