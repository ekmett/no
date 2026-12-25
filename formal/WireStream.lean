import WireOpening

/- Observe an ordinary physical pullback just before each input
   retirement. The word coefficients use original logical addresses.
   The stream is specified for one column. Its order depends on the
   plan alone, so x, y and z share a single traversal. -/
namespace No.WireStream
open Wiring AffineTape ResidualSweep SlotSweep Record
variable {F : Type} [Lean.Grind.Field F]

def literals (p : Plan) (i : Nat) := p.slots[i]?.join.getD 0

-- All occurrences seed and accumulate before a repeated address is
-- released once. A reconstructed nonlinear cut is a private input.
def retire (p : Plan) (e : Event) :=
  starts (fun i => e.action.retire i && !WireOpening.fixed p i) [] e.reads

def before (params : Nat → F) (t : Event × F) (a : Form F) :=
  t.1.action.transfer params (step a (source t) t.2)

structure Output (F : Type) where
  state : State F
  reversed : List (Nat × F)

-- The list records callbacks for comparison with Rust. It is in
-- reverse emission order so each event prepends just its own entries.
def emit (p : Plan) (c : Colors) (params : Nat → F) (t : Event × F) (out : Output F) :=
  let a := before params t (view c out.state)
  let next := place c (access t.1)
    (fun _ => specialize p.slots.length t.1.action.retire params a) out.state
  let packet := (retire p t.1).reverse.map fun i => (i,a.coeff i)
  Output.mk next (packet ++ out.reversed)

def collect (p : Plan) (c : Colors) (cast : Nat → F) (ts : List (Event × F)) :=
  ts.foldr (emit p c (cast ∘ literals p)) ⟨⟨0, Array.replicate c.peak 0⟩,[]⟩

def run (p : Plan) (c : Colors) (cast : Nat → F) (n : Nat) (rs : List F) (u : F)
    (j : Extraction.Slot) : Option (Output F) :=
  let es := timeline p.slots.toArray j p.gates ∅ []
  (attach es (rs.map (weight n u))).map (collect p c cast)

def vector : List (Nat × F) → Nat → F
  | [] => fun _ => 0
  | (i,x)::rest => bump (vector rest) i x

def form (out : Output F) : Form F := ⟨out.state.bias,vector out.reversed⟩

theorem ordinary (p : Plan) (c : Colors) (cast : Nat → F) (ts : List (Event × F)) :
    (collect p c cast ts).state = physical c (.ordinary (cast ∘ literals p)) p.slots.length ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold collect physical at *
    rw [List.foldr_cons,List.foldr_cons,← ih]
    rfl

private theorem released (p : Plan) (t : Event) {i} :
    i ∈ retire p t ↔ i ∈ t.reads ∧ t.action.retire i ∧ WireOpening.fixed p i = false := by
  simp [retire,first_read]

private theorem packet {xs : List Nat} (fresh : xs.Nodup) (f : Nat → F) (rest : List (Nat × F)) (i) :
    vector ((xs.map (fun j => (j,f j))) ++ rest) i =
      vector rest i + if i ∈ xs then f i else 0 := by
  induction xs with
  | nil => simp; grind
  | cons j xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp fresh
    by_cases h : i = j
    · subst i; simp [vector,bump,ih tail,absent]; grind
    · simp [vector,bump,h,ih tail]

private theorem recorded (p : Plan) (c : Colors) (params : Nat → F) (t : Event × F)
    (out : Output F) (i : Nat) :
    vector (emit p c params t out).reversed i =
      vector out.reversed i + if i ∈ retire p t.1 then
        (before params t (view c out.state)).coeff i else 0 := by
  have nd : (retire p t.1).reverse.Nodup := (List.reverse_perm _).nodup_iff.mpr (distinct_starts ..)
  simp only [emit,packet nd,List.mem_reverse]

-- Compare two runs by adding an arbitrary linear functional of the
-- already retired variables to the public bias. Coefficients in live
-- slots are independent of those variables.
private def liftForm (a : Form F) (d : F) : Form F := ⟨a.bias+d,a.coeff⟩
private def shift (a : State F) (d : F) : State F := ⟨a.bias+d,a.data⟩

private theorem seed_add (a : Form F) (s : Source) (k d : F) :
    step (liftForm a d) s k = liftForm (step a s k) d := by
  cases s <;> simp [liftForm,step] <;> grind

private structure Row (p : Plan) (t : Event) : Prop where
  retires : ∀ i, t.action.retire i → i ∈ t.reads
  scope : ∀ i ∈ t.reads, i < p.slots.length
  publicScale : ∀ d, t.action.defn = some d → d.op ≠ .add → WireOpening.fixed p d.y

private theorem rows {p j} (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    ∀ t ∈ timeline p.slots.toArray j p.gates ∅ [], Row p t := by
  intro t mem
  have good := valid_action scope mem
  obtain ⟨g,hg,_,_,_,_,rfl⟩ := occurrence mem
  exact ⟨by simp [event]; grind,scope g hg,fun d h =>
    (Boundary.region p scope).scales d (good.1 d h)⟩

private theorem before_add {p : Plan} {v params : Nat → F} {t : Event × F}
    (lit : ∀ i, WireOpening.fixed p i → v i = params i)
    (row : Row p t.1) (a : Form F) (d : F) :
    before v t (liftForm a d) = liftForm (before params t a) d := by
  simp only [before,LiveTape.Action.transfer,seed_add]
  cases h : t.1.action.defn with
  | none => rfl
  | some op =>
    cases tag : op.op with
    | add => simp [back,tag,liftForm,step]
    | mul | scaleLeft =>
      have eq := lit op.y (row.publicScale op h (by simp [tag]))
      simp [back,tag,eq,liftForm,step]

private theorem balance {p : Plan} {t : Event × F} (c : Colors) {v params : Nat → F}
    (lit : ∀ i, WireOpening.fixed p i → v i = params i)
    (zero : ∀ i, WireOpening.fixed p i = false → params i = 0)
    (row : Row p t.1) (out : Output F) (n : Nat) :
    let a := before params t (view c out.state)
    let coeff := fun i => if t.1.action.retire i then a.coeff i else 0
    dot v (vector out.reversed) n + dot v coeff n =
      dot v (vector (emit p c params t out).reversed) n + dot params coeff n := by
  dsimp only
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot,recorded,released]
    by_cases fresh : t.1.action.retire n
    · have read := row.retires _ fresh
      cases h : WireOpening.fixed p n with
      | true => simp [read,fresh,lit n h]; grind
      | false => simp [read,fresh,zero n h]; grind
    · simp [fresh]; grind

private theorem advance {p : Plan} {t : Event × F} (c : Colors) {v params : Nat → F}
    (lit : ∀ i, WireOpening.fixed p i → v i = params i)
    (zero : ∀ i, WireOpening.fixed p i = false → params i = 0)
    (row : Row p t.1) (out : Output F) :
    let next := emit p c params t out
    place c (access t.1) ((Pass.ordinary v).apply p.slots.length t)
      (shift out.state (dot v (vector out.reversed) p.slots.length)) =
    shift next.state (dot v (vector next.reversed) p.slots.length) := by
  let n := p.slots.length
  let delta := dot v (vector out.reversed) n
  change place _ _ (fun a => specialize n t.1.action.retire v (before v t a))
    (shift out.state delta) = _
  have eq : view c (shift out.state delta) = liftForm (view c out.state) delta := rfl
  have h := balance c lit zero row out n
  simp only [place,eq,before_add lit row]
  simp only [specialize,liftForm,shift,State.mk.injEq]
  refine ⟨?_,rfl⟩
  dsimp only at h
  simp only [emit,place,specialize] at h ⊢
  unfold n delta at *
  grind

private theorem clear (v : Nat → F) (n) : dot v (fun _ => 0) n = 0 := by
  induction n <;> simp_all [dot] <;> grind

-- The live state differs from a concrete opening only by the part
-- already sent to the consumer. Retired weights never need to be
-- recovered from scratch after a slot has been reassigned.
private theorem simulation {p : Plan} {v cast : Nat → F}
    (c : Colors) (ts : List (Event × F))
    (lit : ∀ i, WireOpening.fixed p i → v i = cast (literals p i))
    (zero : cast 0 = 0) (valid : ∀ t ∈ ts, Row p t.1) :
    let out := collect p c cast ts
    physical c (.ordinary v) p.slots.length ts =
      shift out.state (dot v (vector out.reversed) p.slots.length) := by
  have no (i) (absent : WireOpening.fixed p i = false) : (cast ∘ literals p) i = 0 := by
    have none : p.slots[i]?.join = Option.none := by simpa [WireOpening.fixed] using absent
    simp [literals,none,zero]
  induction ts with
  | nil =>
    simp only [physical,collect,List.foldr_nil,vector,clear,shift,State.mk.injEq]
    grind
  | cons t ts ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp valid
    specialize ih rest
    dsimp only at ih ⊢
    unfold physical at ih ⊢
    rw [List.foldr_cons,ih]
    exact advance c lit no first (collect p c cast ts)

theorem no_literals (p : Plan) (c : Colors) (cast : Nat → F) (ts : List (Event × F)) :
    ∀ i, WireOpening.fixed p i → (form (collect p c cast ts)).coeff i = 0 := by
  intro i fixed
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change vector (emit p c (cast ∘ literals p) t (collect p c cast ts)).reversed i = _
    rw [recorded]
    change vector _ i = _ at ih
    simp [released,fixed,ih]; grind

private theorem attached_rows {p : Plan} {ws j} {ts : List (Event × F)}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (hit : attach (timeline p.slots.toArray j p.gates ∅ []) ws = some ts) :
    ∀ t ∈ ts, Row p t.1 := by
  intro t ht
  apply rows (j:=j) scope
  rw [← DeltaSweep.attached_order hit]
  exact List.mem_map_of_mem ht

private theorem meaning {p : Plan} {q ts j n xs z} (e : Air.Encoding F q)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    {c} (safe : SlotSweep.check p c = true)
    (count : List.length xs = (Residual.active (Boundary.residuals p)).length)
    (hit : attach (timeline p.slots.toArray j p.gates ∅ []) (xs.map (weight n z)) = some ts)
    (b : Values) (lit : ∀ i, WireOpening.fixed p i → b i = literals p i) :
    eval p.slots.length (e.cast ∘ b) (form (collect p c e.cast ts)) =
      eval p.slots.length (e.cast ∘ b) (WireOpening.query e.cast p n xs z j) := by
  obtain ⟨us,found,fit,valid,done,scatter⟩ := align j scope (n:=n) (z:=z) count
  obtain rfl := Option.some.inj (hit.symm.trans found)
  have same : ∀ i, WireOpening.fixed p i → e.cast (b i) = e.cast (literals p i) :=
    fun i hi => congrArg e.cast (lit i hi)
  have phys := (refinement (.ordinary (e.cast ∘ b)) safe hit).2
  rw [simulation (v:=e.cast ∘ b) c _ same (WireOpening.zero_cast e) (attached_rows scope hit),SlotSweep.ordinary,DeltaSweep.base,
    LiveTape.transpose e (Boundary.region p scope) b Prod.snd fit valid done,scatter] at phys
  exact phys.trans (pullback_eval e (Boundary.region p scope) _ b same _).symm

def unit (p : Plan) (k : Nat) : Values :=
  fun i => if WireOpening.fixed p i then literals p i else if i = k then 1 else 0

private theorem evaluate_unit {p : Plan} {q} (e : Air.Encoding F q)
    (one : e.cast 1 = 1) (f : Form F)
    (constant : ∀ i, WireOpening.fixed p i → f.coeff i = 0) (k width : Nat) :
    eval width (e.cast ∘ unit p k) f = f.bias + if k < width then f.coeff k else 0 := by
  unfold eval
  have coeff (n : Nat) : dot (e.cast ∘ unit p k) f.coeff n =
      if k < n then f.coeff k else 0 := by
    induction n with
    | zero => simp [dot]
    | succ n ih =>
      rw [dot,ih,Function.comp_apply]
      by_cases eq : n = k
      · subst n
        cases h : WireOpening.fixed p k
        · simp [unit,h,one]; grind
        · simp [unit,h,constant k h]; grind
      have same : k < n+1 ↔ k < n := by omega
      cases h : WireOpening.fixed p n
      · simp [unit,h,eq,same,WireOpening.zero_cast e]; grind
      · simp [unit,h,constant n h,same]; grind
  rw [coeff]

private theorem cast_one {q} (e : Air.Encoding F q) (large : 1 < q) : e.cast 1 = 1 := by
  have nonzero : e.cast 1 ≠ 0 := by
    rw [← WireOpening.zero_cast e,Ne,e.eq,Nat.mod_eq_of_lt large,Nat.zero_mod]
    decide
  have mul := e.mul 1 1
  simp at mul
  grind

-- The independent basis oracle is the zero-input pass plus the
-- emitted coefficient, even when this wire is a nonlinear product.
theorem basis {p : Plan} {q j ws ts} (e : Air.Encoding F q) (large : 1 < q)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (c : Colors) (i : Nat) (hi : i < p.slots.length)
    (hit : attach (timeline p.slots.toArray j p.gates ∅ []) ws = some ts) :
    let value := fun b => (physical c (.ordinary (e.cast ∘ b)) p.slots.length ts).bias
    value (unit p i) = value (literals p) + (form (collect p c e.cast ts)).coeff i := by
  have literal : ∀ k, WireOpening.fixed p k → (e.cast ∘ unit p i) k = e.cast (literals p k) :=
    fun k h => by simp [unit,h]
  have eval := evaluate_unit e (cast_one e large) _ (no_literals p c e.cast ts) i p.slots.length
  dsimp only
  rw [simulation c _ literal (WireOpening.zero_cast e) (attached_rows scope hit),← ordinary]
  rw [if_pos hi] at eval
  exact eval

def Equal (width : Nat) (a b : Form F) :=
  a.bias = b.bias ∧ ∀ i < width, a.coeff i = b.coeff i

theorem coefficients {p : Plan} {q j n xs z} (e : Air.Encoding F q) (large : 1 < q)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    {c} (safe : SlotSweep.check p c = true)
    (count : List.length xs = (Residual.active (Boundary.residuals p)).length) :
    ∃ out, run p c e.cast n xs z j = some out ∧
      out.state.data = Array.replicate c.peak 0 ∧
      Equal p.slots.length (form out) (WireOpening.query e.cast p n xs z j) := by
  have one := cast_one e large
  obtain ⟨ts,hit,_⟩ := align j scope (n:=n) (z:=z) count
  refine ⟨collect p c e.cast ts, by simp [run,hit],?_,?_⟩
  · rw [ordinary]
    exact (refinement _ safe hit).1
  let a := form (collect p c e.cast ts)
  let b := WireOpening.query e.cast p n xs z j
  have point (i) : a.bias + (if i < p.slots.length then a.coeff i else 0) =
      b.bias + (if i < p.slots.length then b.coeff i else 0) := by
    have lhs := evaluate_unit e one a (no_literals p c e.cast ts) i p.slots.length
    have rhs := evaluate_unit (p:=p) e one b
      (fun i h => WireOpening.support _ _ _ _ _ _ _ (.inl h)) i p.slots.length
    rw [← lhs,← rhs]
    exact meaning e scope safe count hit _ (by intro k h; simp [unit,h])
  have bias : a.bias = b.bias := by
    have h := point p.slots.length
    simp at h
    grind
  change Equal _ a b
  refine ⟨bias,?_⟩
  intro i hi
  have h := point i
  rw [if_pos hi,if_pos hi,bias] at h
  grind

-- Callbacks are keyed by original wire number, in reverse row order
-- and left to right within each row. The trace stores the reverse of
-- this order, so the first occurrence within a row is unique as well.
def ids (p : Plan) (es : List Event) := es.flatMap (fun t => (retire p t).reverse)

private theorem traces (p : Plan) (c : Colors) (cast : Nat → F) (ts : List (Event × F)) :
    (collect p c cast ts).reversed.map Prod.fst = ids p (ts.map Prod.fst) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold collect ids at *
    simp only [List.foldr_cons,emit,List.map_append,ih,List.map_map,List.map_cons,List.flatMap_cons]
    simp [Function.comp_def]

private theorem common (p : Plan) (j slots gs seen live) :
    ids p (timeline slots j gs seen live) = ids p (timeline slots .x gs seen live) := by
  induction gs generalizing seen live with
  | nil => rfl
  | cons g gs ih =>
    rw [timeline,timeline]
    cases layout g with
    | none => exact ih ..
    | some row =>
      unfold ids at ih ⊢
      simp only [List.flatMap_cons,ih]
      rfl

private theorem support {p : Plan} {slots j gs seen live}
    (ok : ∀ t ∈ timeline slots j gs seen live, t.action.Valid (Boundary.definitions .affine p)) :
    let order := ids p (timeline slots j gs seen live)
    order.Nodup ∧ ∀ i, i ∈ order ↔ i ∉ live ∧ WireOpening.fixed p i = false ∧
      i ∉ (Boundary.definitions .affine p).map Def.z ∧ ExactSweep.used gs i := by
  induction gs generalizing seen live with
  | nil => simp [timeline,ids,ExactSweep.used]
  | cons g gs ih =>
    rw [timeline] at ok ⊢
    cases h : layout g with
    | none =>
      rw [h] at ok
      simpa [h,ExactSweep.used] using ih ok
    | some row =>
      rw [h] at ok
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
      obtain ⟨nd,tail⟩ := ih rest
      let t := event j g row (Boundary.select .affine slots seen g)
        (Boundary.select .opening slots seen g) live
      have head (i) : i ∈ (retire p t).reverse ↔ i ∉ live ∧ WireOpening.fixed p i = false ∧
          i ∉ (Boundary.definitions .affine p).map Def.z ∧ i ∈ g.reads := by
        rw [List.mem_reverse,released]
        constructor
        · rintro ⟨mem,hit,priv⟩
          have free := first.2 _ hit
          simp only [t,event,decide_eq_true_eq] at hit
          exact ⟨hit.2.1,priv,free,mem⟩
        · rintro ⟨new,priv,free,hg⟩
          refine ⟨hg,?_,priv⟩
          simp only [t,event,decide_eq_true_eq]
          refine ⟨hg,new,?_⟩
          intro eq
          obtain ⟨d,selected,eq⟩ := Option.map_eq_some_iff.mp eq
          exact free (List.mem_map.mpr ⟨d,first.1 d selected,eq⟩)
      change ((retire p t).reverse ++ ids p _).Nodup ∧ ∀ i, i ∈ (retire p t).reverse ++ ids p _ ↔ _
      constructor
      · refine List.nodup_append.mpr ⟨(List.reverse_perm _).nodup_iff.mpr (distinct_starts ..),nd,?_⟩
        rintro i hi _ later rfl
        exact ((tail _).mp later).1 (List.mem_append_left _ ((head i).mp hi).2.2.2)
      intro i
      rw [List.mem_append,head,tail]
      simp only [ExactSweep.used,h,List.any_cons,Option.isSome_some,Bool.true_and,
        Bool.or_eq_true,List.contains_iff_mem,List.mem_append]
      grind

theorem provenance {p c cast n xs z j} {out : Output F}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (hit : run p c cast n xs z j = some out) :
    let order := out.reversed.map Prod.fst
    order = ids p (timeline p.slots.toArray .x p.gates ∅ []) ∧ order.Nodup ∧
      ∀ i, i ∈ order ↔ WireOpening.fixed p i = false ∧
        i ∉ (Boundary.definitions .affine p).map Def.z ∧ ExactSweep.used p.gates i := by
  obtain ⟨ts,attached,rfl⟩ := Option.map_eq_some_iff.mp hit
  dsimp only
  rw [traces,DeltaSweep.attached_order attached,common]
  exact ⟨rfl,by simpa using support (p:=p) (j:=.x) (fun _ mem => valid_action scope mem)⟩

open Encoding

-- Each emitted block starts at an offset in the original dense
-- commitment message, independent of both the slot and compact order.
def offset (p : Plan) (i : Nat) := WireOpening.headerSize + i * (p.width / 8)

def charge (cast : Nat → F) (p : Plan) (bytes : Bytes) (i : Nat) (k : F) :=
  WireOpening.linear cast (WireOpening.block cast (p.width / 8) k)
    ((bytes.drop (offset p i)).take (p.width / 8))

def respond (cast : Nat → F) (p : Plan) (bytes : Bytes) : List (Nat × F) → F
  | [] => 0
  | (i,k)::rest => respond cast p bytes rest + charge cast p bytes i k

private theorem chunk (n : Nat) (xs : List Nat) {i} (valid : i < xs.length) :
    ((cells n xs).drop (i * (2*n))).take (2*n) = little (2*n) (values xs i) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    rw [cells,List.flatMap_cons,two_bytes]
    cases i with
    | zero =>
      simp only [Nat.zero_mul,List.drop_zero]
      simp [values]
      have h := List.take_left (l₁:=little (2*n) x) (l₂:=cells n xs)
      rw [little_length] at h
      exact h
    | succ i =>
      rw [Nat.succ_mul i (2*n),Nat.add_comm (i*(2*n)),← List.drop_drop]
      have tail : (little (2*n) x ++ cells n xs).drop (2*n) = cells n xs := by
        have h := List.drop_left (l₁:=little (2*n) x) (l₂:=cells n xs)
        rw [little_length] at h
        exact h
      change (((little (2*n) x ++ cells n xs).drop (2*n)).drop _).take _ = _
      rw [tail]
      simpa [values] using ih (i:=i) (by simpa using valid)

theorem displacement {p} (r : WireOpening.Bounded p) {i}
    (bound : i < p.slots.length) :
    (r.bytes.drop (offset p i)).take (p.width / 8) =
      little (2*r.limbs) (values r.words i) := by
  obtain ⟨len,frame⟩ := WireOpening.framed r
  have width : p.width / 8 = 2*r.limbs := by have h := r.width; omega
  rw [offset,← List.drop_drop,frame,← len,List.drop_left,width]
  apply chunk
  rwa [(prepare_iff.mp r.ready).1.width]

theorem byte_bound {p} (r : WireOpening.Bounded p) {i} (bound : i < p.slots.length) :
    values r.words i < 256^(2*r.limbs) := by
  obtain ⟨bind,fit⟩ := prepare_iff.mp r.ready
  have inside : i < r.words.length := by rwa [bind.width]
  rw [Nat.pow_mul,show (256:Nat)^2 = 2^16 from rfl,← Nat.pow_mul,← r.width]
  simpa [values,inside] using fit.1 _ (List.getElem_mem inside)

private theorem term {p q} (r : WireOpening.Fixed p) (e : Air.Encoding F q)
    {i} (bound : i < p.slots.length) (k : F) :
    charge e.cast p r.bytes i k = k * e.cast (values r.words i) := by
  have cap := byte_bound r.toBounded bound
  have width : p.width / 8 = 2*r.limbs := by have h := r.width; omega
  have h := WireOpening.block_eval e k (little (2*r.limbs) (values r.words i)) [] []
  rw [charge,displacement r.toBounded bound,width]
  simp only [List.append_nil,little_length,roundtrip cap,WireOpening.linear] at h
  grind

private theorem accumulator {p q} (r : WireOpening.Fixed p) (e : Air.Encoding F q)
    {log : List (Nat × F)} (inside : ∀ a ∈ log, a.1 < p.slots.length) :
    respond e.cast p r.bytes log =
      dot (e.cast ∘ values r.words) (vector log) p.slots.length := by
  induction log with
  | nil => simp [respond,vector,clear]
  | cons a log ih =>
    obtain ⟨i,k⟩ := a
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp inside
    rw [respond,term r e here,ih rest,vector,Wiring.scatter _ _ _ here]
    rfl

theorem bytes {p : Plan} {q j n xs z} (r : WireOpening.Fixed p)
    (e : Air.Encoding F q) (large : 1 < q) {c} (safe : SlotSweep.check p c = true)
    (count : List.length xs = (Residual.active (Boundary.residuals p)).length) :
    ∃ out, run p c e.cast n xs z j = some out ∧
      out.state.bias = (WireOpening.query e.cast p n xs z j).bias ∧
      WireOpening.coefficients e.cast p (form out) = WireOpening.request e.cast p n xs z j ∧
      respond e.cast p r.bytes out.reversed =
        WireOpening.linear e.cast (WireOpening.request e.cast p n xs z j) r.bytes := by
  have scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length := by
    obtain ⟨words,fit⟩ := prepare_iff.mp r.ready
    rw [← words.width]
    exact fit.2
  obtain ⟨out,hit,_,bias,weight⟩ := coefficients (n:=n) (z:=z) (j:=j) e large scope safe count
  have equality : WireOpening.coefficients e.cast p (form out) =
      WireOpening.request e.cast p n xs z j := by
    unfold WireOpening.coefficients WireOpening.request
    simp only [WireOpening.coefficients,WireOpening.weights,List.flatMap_def]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [weight i (List.mem_range.mp hi)]
  have inside : ∀ a ∈ out.reversed, a.1 < p.slots.length := by
    intro a ha
    have active := (((provenance scope hit).2.2 a.1).mp (List.mem_map_of_mem ha)).2.2
    simp [ExactSweep.used,List.any_eq_true] at active
    obtain ⟨g,mem,_,read⟩ := active
    exact scope g mem _ read
  refine ⟨out,hit,bias,equality,?_⟩
  rw [← equality,WireOpening.bytes_dot,accumulator r e inside]
  rfl

#print axioms basis
#print axioms coefficients
#print axioms provenance
#print axioms displacement
#print axioms bytes
end No.WireStream
