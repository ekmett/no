import ComponentTraversal

/- The defining port belongs to the source graph. In particular the
   wire for x−y is the first input of the emitted addition gate. -/
namespace No.Separator
open Record

inductive Operation where
  | add | sub | mul
  deriving DecidableEq

structure Producer where
  op : Operation
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

namespace Producer

def gate (e : Producer) : Gate :=
  match e.op with
  | .add => .add e.x e.y e.z
  | .sub => .add e.z e.y e.x
  | .mul => .mul e.x e.y e.z

def toDef (e : Producer) : AffineTape.Def :=
  ⟨if e.op = .mul then .mul else .add, e.x, e.y, e.z⟩

-- A variable is an input only if no original producer writes it.
def choices (p : Plan) (ds : List Producer) : List Nat :=
  (List.range p.slots.length).filter fun i =>
    decide (p.slots[i]? = some none ∧ i ∉ ds.map Producer.z)

theorem choice_iff {p ds i} :
    i ∈ choices p ds ↔ p.slots[i]? = some none ∧ i ∉ ds.map Producer.z := by
  simp only [choices,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨(List.getElem?_eq_some_iff.mp h.1).choose,h⟩⟩

abbrev Known (p : Plan) (ids : List Nat) (i : Nat) :=
  i ∈ ids ∨ p.slots[i]? ≠ some none

abbrev Ready (p : Plan) (ids : List Nat) (e : Producer) :=
  e.gate ∈ p.gates ∧ ¬Known p ids e.z ∧ Known p ids e.x ∧ Known p ids e.y

inductive Chain (p : Plan) : List Nat → List Producer → Prop where
  | nil : Chain p ids []
  | cons : Ready p ids e → Chain p (e.z::ids) es → Chain p ids (e::es)

-- Choose any enabled producer. Permuting the input list changes the
-- tie break. Exhaustion of the supplied fuel cannot complete a suffix.
def drain (p : Plan) (ids : List Nat) : List Producer → Nat → Option (List Producer)
  | [], _ => some []
  | _::_, 0 => none
  | e::es, fuel+1 => do
      let next ← (e::es).find? fun d => decide (Ready p ids d)
      return next :: (← drain p (next.z::ids) ((e::es).erase next) fuel)

variable {p : Plan} {ids more : List Nat} {ds qs es : List Producer} {fuel : Nat}

theorem drain_ok (ok : drain p ids ds fuel = some qs) :
    Chain p ids qs ∧ qs.Perm ds := by
  induction fuel generalizing ids ds qs with
  | zero =>
    cases ds <;> simp [drain] at ok
    subst qs; exact ⟨.nil,.refl _⟩
  | succ n ih =>
    cases ds with
    | nil => cases ok; exact ⟨.nil,.refl _⟩
    | cons e es =>
      rw [drain] at ok
      obtain ⟨d,found,next⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rest,tail,done⟩ := Option.bind_eq_some_iff.mp next
      cases done
      have selected := List.find?_some found
      have ready := of_decide_eq_true selected
      obtain ⟨chain,perm⟩ := ih tail
      exact ⟨.cons ready chain,(perm.cons d).trans
        (List.perm_cons_erase (List.mem_of_find?_eq_some found)).symm⟩

private theorem Chain.fresh (ok : Chain p ids ds) :
    ∀ d ∈ ds, ¬Known p ids d.z := by
  induction ok with
  | nil => simp
  | cons ready _ ih =>
    intro d h
    rcases List.mem_cons.mp h with rfl | later
    · exact ready.2.1
    · exact fun hit => ih _ later (hit.imp (List.mem_cons_of_mem _) id)

private theorem Chain.permute (ok : Chain p ids ds) (perm : ids.Perm more) :
    Chain p more ds := by
  induction ok generalizing more with
  | nil => exact .nil
  | @cons ids e ds ready _ ih =>
    apply Chain.cons _ (ih (perm.cons _))
    simpa only [Ready,Known,← perm.mem_iff] using ready

-- A different ready choice can be moved first. No later producer
-- may overwrite it, and all earlier available operands remain known.
private theorem Chain.retire {d : Producer} (ok : Chain p ids ds) (hit : d ∈ ds) :
    Chain p (d.z::ids) (ds.erase d) := by
  induction ok with
  | nil => contradiction
  | @cons ids e ds ready tail ih =>
    by_cases same : e = d
    · subst d; rw [List.erase_cons_head]; exact tail
    · rw [List.erase_cons_tail (by simpa using same)]
      have mem := (List.mem_cons.mp hit).resolve_left (Ne.symm same)
      have diff : e.z ≠ d.z := by
        intro eq
        exact tail.fresh _ mem (.inl (by simp [eq]))
      apply Chain.cons _ ((ih mem).permute (.swap _ _ _))
      simp only [Ready,Known,List.mem_cons] at ready ⊢
      grind

theorem drain_complete (ok : Chain p ids ds) (perm : es.Perm ds) (enough : ds.length ≤ fuel) :
    ∃ qs, drain p ids es fuel = some qs := by
  induction fuel generalizing ids es ds with
  | zero =>
    have : es = [] := List.eq_nil_of_length_eq_zero (by rw [perm.length_eq]; omega)
    subst es; exact ⟨[],rfl⟩
  | succ n ih =>
    cases es with
    | nil => exact ⟨[],rfl⟩
    | cons x xs =>
      rw [drain]
      cases hit : (x::xs).find? (fun d => decide (Ready p ids d)) with
      | none =>
        cases ok with
        | nil => simp at perm
        | cons h _ =>
          exact False.elim ((List.find?_eq_none.mp hit) _
            (perm.mem_iff.mpr List.mem_cons_self) (decide_eq_true h))
      | some d =>
        have mem := perm.mem_iff.mp (List.mem_of_find?_eq_some hit)
        obtain ⟨tail,run⟩ := ih (ok.retire mem) (perm.erase d)
          (by rw [List.length_erase_of_mem mem]; omega)
        exact ⟨d::tail, by simp [run]⟩

-- Once a single order completes, any permutation of the work list
-- can be drained. The order of physical destinations is irrelevant.
def schedule (p : Plan) (ds : List Producer) :=
  drain p (choices p ds) ds ds.length

theorem Chain.accepts (ok : Chain p ids ds) :
    drain p ids ds ds.length = some ds := by
  induction ok with
  | nil => rfl
  | @cons ids e ds yes _ ih =>
    have head : (e::ds).find? (fun d => decide (Ready p ids d)) = some e := by
      rw [List.find?_cons,decide_eq_true yes]
    rw [List.length_cons,drain,head]
    simp [ih]

theorem choices_perm (p : Plan) (perm : es.Perm ds) : choices p es = choices p ds := by
  unfold choices
  congr 1
  funext i
  simp only [(perm.map Producer.z).mem_iff]

theorem reorder (ok : schedule p ds = some qs) (perm : es.Perm ds) :
    ∃ trace, schedule p es = some trace := by
  obtain ⟨ordered,all⟩ := drain_ok ok
  unfold schedule
  rw [choices_perm p perm]
  exact drain_complete ordered (perm.trans all.symm)
    (Nat.le_of_eq (all.length_eq.trans perm.length_eq.symm))

private theorem Chain.ordered (ok : Chain p ids ds) :
    AffineTape.Ordered (ds.map toDef) := by
  induction ok with
  | nil => trivial
  | @cons ids d ds ready tail ih =>
    have notWritten {j} (given : Known p (d.z::ids) j) :
        j ∉ (ds.map toDef).map AffineTape.Def.z := by
      simp only [List.map_map]
      intro mem
      obtain ⟨e,hit,rfl⟩ := List.mem_map.mp mem
      exact tail.fresh e hit given
    obtain ⟨_,fresh,x,y⟩ := ready
    rw [List.map_cons,AffineTape.Ordered]
    refine ⟨notWritten (j:=d.z) (.inl List.mem_cons_self),?_,?_,ih⟩
    · rw [List.map_cons,List.mem_cons]
      exact fun h => h.elim (fun eq => fresh ((show d.x = d.z from eq) ▸ x))
        (notWritten (j:=d.x) (x.imp (List.mem_cons_of_mem _) id))
    · rw [List.map_cons,List.mem_cons]
      exact fun h => h.elim (fun eq => fresh ((show d.y = d.z from eq) ▸ y))
        (notWritten (j:=d.y) (y.imp (List.mem_cons_of_mem _) id))

private theorem Chain.gates (ok : Chain p ids ds) : ∀ e ∈ ds, e.gate ∈ p.gates := by
  induction ok with
  | nil => simp
  | cons ready _ ih => exact List.forall_mem_cons.mpr ⟨ready.1,ih⟩

theorem layout (ok : schedule p ds = some qs) : Reconstructible p (choices p ds) := by
  obtain ⟨chain,perm⟩ := drain_ok ok
  refine ⟨_,chain.ordered,?_,?_⟩
  · intro d mem
    obtain ⟨e,hit,rfl⟩ := List.mem_map.mp mem
    have gate := chain.gates e hit
    cases e with
    | mk op x y z =>
      cases op
      · exact .inl gate
      · exact .inr ⟨rfl,gate⟩
      · exact .inl gate
  · intro i slot free
    apply choice_iff.mpr
    refine ⟨slot,?_⟩
    rw [← (perm.map Producer.z).mem_iff]
    simpa only [List.map_map,Function.comp_def,toDef] using free

-- A subtraction must be nonnegative before conversion to a natural.
def compute (v : Values) (e : Producer) : Option Nat :=
  match e.op with
  | .add => some (v e.x + v e.y)
  | .sub => if v e.y ≤ v e.x then some (v e.x - v e.y) else none
  | .mul => some (v e.x * v e.y)

def replay (width : Nat) : List Producer → Values → Option Values
  | [], v => some v
  | e::es, v => do
      let x ← e.compute v
      guard (x < 2^width)
      replay width es (replace v e.z x)

private theorem compute_ok {d : Producer} {v w : Values} (checked : d.gate.holds v)
    (x : w d.x = v d.x) (y : w d.y = v d.y) : d.compute w = some (v d.z) := by
  cases d with
  | mk op i j k =>
    cases op <;> simp [gate,compute,Gate.holds,x,y] at * <;> grind

-- No queued write can change a supplied choice or a fixed slot.
theorem Chain.keeps {start result} (ok : Chain p ids ds)
    (done : replay p.width ds start = some result) {i} (known : Known p ids i) :
    result i = start i := by
  induction ok generalizing start with
  | nil => cases done; rfl
  | @cons ids e es ready _ ih =>
    rw [replay] at done
    obtain ⟨x,_,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp rest
    have ne : i ≠ e.z := fun eq => ready.2.1 (eq ▸ known)
    rw [ih next (known.imp (List.mem_cons_of_mem _) id),replace,if_neg ne]

private theorem Chain.replay_ok (chain : Chain p ids qs)
    (cover : ∀ i, Known p ids i ∨ i ∈ qs.map Producer.z) {v w : Values}
    (fits : Fits p v) (checked : Accept p.gates v)
    (seeded : ∀ i, Known p ids i → w i = v i) : replay p.width qs w = some v := by
  induction chain generalizing w with
  | nil =>
    have eq : w = v := funext fun i => seeded i ((cover i).resolve_right (by simp))
    rw [replay,eq]
  | @cons ids d ds ready tail ih =>
    obtain ⟨g,_,x,y⟩ := ready
    rw [replay,compute_ok (checked _ g) (seeded _ x) (seeded _ y)]
    simp [guard,(fits d.z).1]
    apply ih
    · intro i
      specialize cover i
      simp only [Known,List.map_cons,List.mem_cons] at *
      grind
    · intro i known
      by_cases h : i = d.z
      · simp [replace,h]
      · rw [replace,if_neg h]
        apply seeded
        simpa [Known,h] using known

theorem replay_ok (done : schedule p ds = some qs) {v w : Values}
    (valid : Checked p pins v) (scope : Scoped p)
    (seeded : ∀ i, Known p (choices p ds) i → w i = v i) :
    replay p.width qs w = some v := by
  obtain ⟨chain,perm⟩ := drain_ok done
  obtain ⟨fits,gates⟩ := (checked_iff scope v).mp valid.1
  refine chain.replay_ok ?_ fits gates seeded
  intro i
  rw [(perm.map Producer.z).mem_iff]
  simp only [Known,choice_iff]
  grind

-- A pending producer whose operands are assigned must still have
-- an incident wire waiting to notify it. One ticket suffices for x*x.
structure Live (p : Plan) (ids todo : List Nat) (pending : List Producer) : Prop where
  possible : ∃ order, pending.Perm order ∧ Chain p ids order
  covered : ∀ d ∈ pending, Ready p ids d → d.x ∈ todo ∨ d.y ∈ todo

def initial (p : Plan) (ids : List Nat) :=
  (List.range p.slots.length).filter fun i => decide (Known p ids i)

theorem start (scope : Scoped p) (ok : schedule p ds = some qs) :
    Live p (choices p ds) (initial p (choices p ds)) ds := by
  obtain ⟨chain,perm⟩ := drain_ok ok
  refine ⟨⟨qs,perm.symm,chain⟩,?_⟩
  intro e _ ready
  have reads : e.x ∈ e.gate.reads := by cases h : e.op <;> simp [gate,h,Gate.reads]
  exact .inl (List.mem_filter.mpr ⟨List.mem_range.mpr (scope _ ready.1 _ reads),
    decide_eq_true ready.2.2.1⟩)

private theorem residual {writes : List Producer} (ok : Chain p ids qs)
    (perm : (writes ++ ds).Perm qs) :
    ∃ order, ds.Perm order ∧ Chain p ((writes.map Producer.z).reverse ++ ids) order := by
  induction writes generalizing qs ids with
  | nil => exact ⟨qs,perm,ok⟩
  | cons e es ih =>
    rw [List.cons_append] at perm
    have seen := perm.mem_iff.mp List.mem_cons_self
    have rest := perm.erase e
    rw [List.erase_cons_head] at rest
    simpa [List.append_assoc] using ih (ok.retire seen) rest

-- An incident scan removes every producer that was already enabled
-- at its start. If an earlier reader became enabled later in the scan,
-- the newly written operand still has its own ticket on the stack.
theorem Live.poll {id todo rest writes} (live : Live p ids (id::todo) ds)
    (split : ds.Perm (writes ++ rest))
    (scanned : ∀ e ∈ rest, e.x = id ∨ e.y = id → ¬Ready p ids e) :
    let new := (writes.map Producer.z).reverse
    Live p (new ++ ids) (new ++ todo) rest := by
  intro new
  obtain ⟨order,perm,chain⟩ := live.possible
  refine ⟨residual chain (split.symm.trans perm),?_⟩
  intro e mem ready
  have retained := split.mem_iff.mpr (List.mem_append_right writes mem)
  by_cases recent : e.x ∈ new ∨ e.y ∈ new
  · simp only [List.mem_append]; grind
  have old : Ready p ids e := by
    simp only [Ready,Known,List.mem_append] at ready ⊢
    grind
  have hit := live.covered e retained old
  have miss := scanned e mem
  simp only [List.mem_cons] at hit
  simp only [List.mem_append]
  grind

theorem Live.finished (ok : Live p ids [] ds) : ds = [] := by
  obtain ⟨order,perm,chain⟩ := ok.possible
  cases chain with
  | nil => simpa using perm
  | cons ready _ =>
    have := ok.covered _ (perm.mem_iff.mpr List.mem_cons_self) ready
    simp at this

#print axioms start
#print axioms Live.poll
#print axioms Live.finished

-- An omitted destination, even when it is the separator itself,
-- cannot enter the choice list instead of its defining equation.
theorem omitted {e : Producer} (p : Plan) (mem : e ∈ ds) :
    e.z ∉ choices p ds := fun h => (choice_iff.mp h).2 (List.mem_map_of_mem mem)

#guard
  let p : Plan := ⟨3,[none,none,none,some 2],[.mul 2 2 0,.add 2 3 1]⟩
  let square : Producer := ⟨.mul,2,2,0⟩
  let diff : Producer := ⟨.sub,1,3,2⟩
  let seed := fun x => values [7,x,7,2]
  let read := fun x => (replay p.width [diff,square] (seed x)).map (· 0)
  let loop : Plan := ⟨3,[none,none],[.add 0 1 0]⟩
  (schedule loop [⟨.add,0,1,0⟩]).isNone &&
  schedule p [square,diff] == some [diff,square] &&
    choices p [square,diff] == [1] && (drain p [1] [square,diff] 1).isNone &&
    (schedule p [diff,diff]).isNone && read 4 == some 4 &&
    (read 1).isNone && (read 5).isNone

#print axioms Chain.keeps
#print axioms Chain.accepts
#print axioms drain_ok
#print axioms drain_complete
#print axioms reorder
#print axioms layout
#print axioms replay_ok
end Producer
end No.Separator
