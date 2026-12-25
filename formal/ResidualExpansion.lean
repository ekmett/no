import ResidualBuffer
import Incidence

/- The two signed residuals are attached to original wire positions.
   A quotient label is used only when an endpoint is opaque. -/
namespace No.Separator.Forms
open Incidence Record WordPool Centered

inductive Source
  | literal (w : Word)
  | result (writer : Nat)
  | choice

structure Input where
  pool : Store
  graph : Graph
  source : Nat → Source
  reserve : Reserve

def Input.priority (g : Input) (i : Nat) : Option Nat :=
  match g.source i with
  | .result writer => some writer
  | _ => none

def signed (v : Values) (i : Nat) : Int := v i

-- Original factors supply their own arithmetic obligations, including
-- repeated ports. Only the immutable literal table and completed
-- quotient coordinates come from the caller.
structure Valid (h : Hash) (g : Input) (v : Values) : Prop where
  live : History h g.pool
  exact : ∀ f ∈ g.graph, f.holds v
  literal : ∀ i w, g.source i = .literal w → Live g.pool w (signed v i)

structure State where
  pending : Buffer
  constant : Pair
  columns : Buffer

def State.empty : State := ⟨.empty,(0,0),.empty⟩

def State.rows (s : State) : Rows := ⟨s.constant,s.columns.entries⟩

def State.value (s : State) (v : Nat → Int) :=
  plus (total s.pending.entries v) (s.rows.eval v)

private def push (g : Input) (s : State) (i : Nat) (a : Pair) (n : Nat) : Attempt State :=
  chain (addTerm g.reserve s.pending i a n) fun terms left =>
    .ok ({s with pending := terms},left)

variable {g : Input} {h : Hash} {s : State} {v : Values}
  {a : Pair} {i j n : Nat}

private theorem pushed (g : Input) (s : State) (i : Nat) (a : Pair) (n : Nat) (x : Nat → Int) :
    Paid n (push g s i a n)
      (fun t => t.value x = plus (s.value x) (scaled a (x i))) := by
  refine (addTerm_ok x).thenDo ?_
  intro terms added left _
  apply delivered
  simp [State.value,added,State.rows,plus]
  omega

private def constant (s : State) (a : Pair) (k : Int) (n : Nat) : Attempt State :=
  let term := scaled a k
  let next := plus s.constant term
  if fitsPair term && fitsPair next then .ok ({s with constant := next},n)
  else .error n

private theorem shift_ok (s : State) (a : Pair) (k : Int) (n : Nat) (x : Nat → Int) :
    Paid n (constant s a k n) (fun t => t.value x = plus (s.value x) (scaled a k)) := by
  rw [constant]
  split
  · apply delivered
    simp [State.value,State.rows,Rows.eval,plus]
    omega
  · exact declined ..

private def flip (a : Pair) (reflected : Bool) :=
  if reflected then scaled a (-1) else a

private def terminal (g : Input) (s : State) (a : Pair) (root : Nat) (view : AffineView.View)
    (n : Nat) : Attempt State :=
  chain (constant s a view.offset n) fun t rest =>
    if fitsPair (flip a view.reflected) then
      chain (addTerm g.reserve t.columns root (flip a view.reflected) rest) fun cols budget =>
        .ok ({t with columns := cols},budget)
    else .error rest

private theorem terminal_ok (s : State) (a : Pair) (n root : Nat) (view : AffineView.View)
    (relation : signed v i = view.eval (signed v root)) :
    Paid n (terminal g s a root view n)
      (fun t => t.value (signed v) = plus (s.value (signed v)) (scaled a (signed v i))) := by
  refine (shift_ok _ _ _ _ (signed v)).thenDo ?_
  intro t changed rest _
  split
  · refine (addTerm_ok (signed v)).thenDo ?_
    intro cols updated budget _
    apply delivered
    rw [relation]
    cases sign : view.reflected <;>
      simp [State.value,State.rows,Rows.eval,updated,flip,sign,AffineView.View.eval,plus,
        scaled,Int.mul_sub,Int.mul_add,Int.neg_mul] at changed ⊢ <;> omega
  · exact declined ..

-- Each gate consumes the weight on its original output. Add the
-- left demand first, including when both inputs have the same ID.
private def binary (g : Input) (s : State) (x y : Nat) (minus : Bool) (a : Pair)
    (n : Nat) : Attempt State :=
  chain (push g s x a n) fun t left =>
    if fitsPair (flip a minus) then push g t y (flip a minus) left else .error left

private theorem binary_ok (g : Input) (s : State) (x y : Nat) (minus : Bool) (a : Pair)
    (n : Nat) (v : Nat → Int) :
    Paid n (binary g s x y minus a n)
      (fun t => t.value v = plus (s.value v) (scaled a (if minus then v x-v y else v x+v y))) := by
  refine (pushed _ _ _ _ _ v).thenDo ?_
  intro t done left _
  split
  · apply (pushed _ _ _ _ _ v).relax (Nat.le_refl _)
    intro u moved
    rw [moved,done]
    cases minus <;> simp [plus,flip,scaled,Int.mul_add,Int.mul_sub,Int.neg_mul] <;> omega
  · exact declined ..

private theorem literal_ok (ok : Valid h g v) {w} (known : g.source i = .literal w) (n) :
    Paid n (integer g.pool w n) (· = signed v i) :=
  ⟨integer_le ..,integer_ok ok.live (ok.literal _ _ known)⟩

private def product (g : Input) (s : State) (k : Word) (other : Nat) (a : Pair)
    (n : Nat) : Attempt State :=
  chain (integer g.pool k n) fun factor left =>
    let next := scaled a factor
    if fitsPair next then push g s other next left else .error left

private theorem product_ok (ok : Valid h g v) {k} (known : g.source i = .literal k)
    (s : State) (other : Nat) (a : Pair) (n : Nat) :
    Paid n (product g s k other a n) (fun t =>
      t.value (signed v) = plus (s.value (signed v)) (scaled a (signed v i*signed v other))) := by
  refine (literal_ok ok known n).thenDo ?_
  intro factor value left _
  dsimp only
  split
  · apply (pushed _ _ _ _ _ (signed v)).relax (Nat.le_refl _)
    intro t moved
    simpa [scaled,value,Int.mul_assoc] using moved
  · exact declined ..

abbrev Input.rank (g : Input) := level g.priority

-- Structural input conditions are independent of satisfying assignments.
structure Ordered (g : Input) : Prop where
  writer : ∀ {i k}, g.source i = .result k →
    ∃ e b, g.graph[k]? = some (.define e b) ∧ e.z = i ∧ g.rank e.x ≤ k ∧ g.rank e.y ≤ k

abbrev Safe (g : Input) (limit : Nat) (s : State) := UniqueBelow g.rank limit s.pending

-- Result metadata points at a definition using a fresh destination.
-- The first incident occurrence is expressed in original factor order.
-- The inputs may alias each other. A pre-bound definition adds no writer.
def FirstUse (g : Input) : Prop :=
  ∀ {i k}, g.source i = .result k →
    (incident g.graph i).head? = some k ∧
    ∃ e, g.graph[k]? = some (.define e true) ∧ e.z = i ∧ e.x ≠ i ∧ e.y ≠ i

theorem ordered_of_first_use (fresh : FirstUse g) : Ordered g := by
  constructor
  intro i k src
  obtain ⟨_,e,hit,z,l,r⟩ := fresh src
  have prior {j} (read : j ∈ (Factor.define e true).ports) (ne : j ≠ i) : g.rank j ≤ k := by
    cases h : g.source j with
    | result index =>
      obtain ⟨head,f,writer,target,_⟩ := fresh h
      have member : k ∈ incident g.graph j := mem_incident.mpr ⟨_,hit,read⟩
      have sorted : (incident g.graph j).Pairwise (· < ·) := List.pairwise_lt_range.filter _
      obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp head
      rw [eq] at member sorted
      have earlier : index < k := by
        rcases List.mem_cons.mp member with same|inside
        · subst index
          rw [hit] at writer
          cases writer
          exact (ne (target.symm.trans z)).elim
        · exact (List.pairwise_cons.mp sorted).1 k inside
      simpa [Input.rank,level,Input.priority,h] using earlier
    | _ => simp [Input.rank,level,Input.priority,h]
  exact ⟨e,true,hit,z,prior (by simp [Factor.ports]) l,prior (by simp [Factor.ports]) r⟩

theorem Ordered.bound (ord : Ordered g) (i : Nat) : g.rank i ≤ g.graph.length := by
  cases h : g.source i with
  | result k =>
    obtain ⟨_,_,hit,_⟩ := ord.writer h
    simpa [Input.rank,level,Input.priority,h] using (List.getElem?_eq_some_iff.mp hit).choose
  | _ => simp [Input.rank,level,Input.priority,h]

private theorem Ordered.unique (ord : Ordered g) {i j k}
    (a : g.source i = .result k) (b : g.source j = .result k) : i = j := by
  obtain ⟨_,_,hit,rfl,_⟩ := ord.writer a
  obtain ⟨_,_,same,rfl,_⟩ := ord.writer b
  rw [hit] at same
  cases same
  rfl

def dropTerm (s : State) (rest : List (Nat × Pair)) : State :=
  {s with pending := {s.pending with entries := rest}}

private theorem afterPick {cap rest} (ord : Ordered g) (old : Safe g cap s)
    (got : pick g.priority s.pending.entries = some ((i,a),rest)) :
    g.rank i ≤ cap ∧ Safe g cap (dropTerm s rest) ∧
    ∀ k, g.source i = .result k → k < cap ∧ Safe g k (dropTerm s rest) := by
  obtain ⟨perm,pre,post,eq,weak,strict⟩ := transferred got
  have nd := (perm.map Prod.fst).nodup_iff.mp old.1
  obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
  have high : g.rank i ≤ cap := old.2 i (by rw [(perm.map Prod.fst).mem_iff];simp)
  refine ⟨high,⟨nd,fun j mem => old.2 j ((perm.map Prod.fst).mem_iff.mpr
    (List.mem_cons_of_mem _ mem))⟩,?_⟩
  intro k wrote
  have top : g.rank i = k+1 := by simp [Input.rank,level,Input.priority,wrote]
  refine ⟨by omega,nd,?_⟩
  intro j mem
  have ne : i ≠ j := fun eq => miss (eq ▸ mem)
  obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
  have origin := perm.mem_iff.mpr (List.mem_cons_of_mem _ inside)
  rw [eq,List.mem_append,List.mem_cons] at origin
  have le : g.rank p.1 ≤ g.rank i := by
    rcases origin with m|rfl|m
    · exact weak p m
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (strict p m)
  cases src : g.source p.1 with
  | result l =>
    have val : g.rank p.1 = l+1 := by simp [Input.rank,level,Input.priority,src]
    have diff : k ≠ l := fun eq => ne (ord.unique wrote (eq.symm ▸ src))
    omega
  | _ => simp [Input.rank,level,Input.priority,src]

private theorem push_safe {cap t left} (old : Safe g cap s) (low : g.rank i ≤ cap)
    (hit : push g s i a n = .ok (t,left)) : Safe g cap t := by
  unfold push chain at hit
  split at hit <;> try contradiction
  next out l h =>
    cases hit
    exact old.includeTerm low h

private theorem binary_safe {cap t x y minus left} (old : Safe g cap s)
    (lo : g.rank x ≤ cap) (hi : g.rank y ≤ cap)
    (hit : binary g s x y minus a n = .ok (t,left)) : Safe g cap t := by
  unfold binary chain at hit
  split at hit <;> try contradiction
  next out l h =>
    split at hit <;> try contradiction
    exact push_safe (push_safe old lo h) hi hit

private theorem product_safe {cap t w y left} (old : Safe g cap s) (lo : g.rank y ≤ cap)
    (hit : product g s w y a n = .ok (t,left)) : Safe g cap t := by
  unfold product chain at hit
  split at hit <;> try contradiction
  dsimp only at hit
  split at hit <;> try contradiction
  exact push_safe old lo hit

private theorem terminal_safe {cap t root view left} (old : Safe g cap s)
    (hit : terminal g s a root view n = .ok (t,left)) : Safe g cap t := by
  unfold terminal chain constant at hit
  dsimp only at hit
  split at hit <;> try contradiction
  next _ _ step =>
    split at step <;> try contradiction
    cases step
    repeat' first | contradiction | split at hit
    cases hit;exact old

-- A local computation preserves the selected observations for every
-- original witness. No witness is needed for the cost or ordering laws.
def Replaces (g : Input) (s t : State) (i : Nat) (a : Pair) :=
  ∀ {h v}, Valid h g v →
    t.value (signed v) = plus (s.value (signed v)) (scaled a (signed v i))

private def seed (g : Input) (s : State) (idx : Nat) (a : Pair) (n : Nat) : Attempt State :=
  debit n 3 fun left =>
    match g.graph[idx]? with
    | some (.equal x y) => binary g s x y true a left
    | _ => .error left

def seeded (g : Input) (x y n : Nat) : Attempt State :=
  chain (seed g .empty x (1,0) n) fun s left => seed g s y (0,1) left

def Correct (g : Input) (cap : Nat) (s : State) : Prop :=
  Safe g cap s ∧ ∀ {h v}, Valid h g v → s.value (signed v) = (0,0)

private theorem seed_ok (ord : Ordered g) (ok : Correct g g.graph.length s) :
    Paid n (seed g s i a n) (Correct g g.graph.length) := by
  apply debit_ok
  intro left _
  split
  · next x y hit =>
    refine ⟨(binary_ok _ _ _ _ _ _ _ Int.ofNat).limit,?_⟩
    intro t l call
    refine ⟨binary_safe ok.1 (ord.bound _) (ord.bound _) call,?_⟩
    intro h v val
    have same : signed v x = signed v y := congrArg Int.ofNat
      (show v x = v y from val.exact _ (List.mem_of_getElem? hit))
    rw [(binary_ok _ _ _ _ _ _ _ (signed v)).done call,ok.2 val,same]
    simp [scaled]
  · exact declined ..

theorem seeded_ok (ord : Ordered g) (x y n : Nat) :
    Paid n (seeded g x y n) (Correct g g.graph.length) := by
  have base : Correct g g.graph.length .empty := by
    simp [Correct,Safe,UniqueBelow,State.empty,Buffer.empty,State.value,State.rows,Rows.eval,total]
  exact (seed_ok ord base).thenDo (fun _ ok _ _ => seed_ok ord ok)

private def literalStep (g : Input) (s : State) (a : Pair) (w : Word) (n : Nat) : Attempt State :=
  chain (integer g.pool w n) fun k left => constant s a k left

def Good (g : Input) (cap : Nat) (s : State) (i : Nat) (a : Pair) (t : State) :=
  Safe g cap t ∧ Replaces g s t i a

theorem literalStep_ok {cap w} (old : Safe g cap s) (src : g.source i = .literal w) :
    Paid n (literalStep g s a w n) (Good g cap s i a) := by
  have read : Paid n (integer g.pool w n)
      (fun k => ∀ {h v}, Valid h g v → k = signed v i) :=
    ⟨integer_le ..,fun hit _ _ ok => (literal_ok ok src n).done hit⟩
  refine read.thenDo ?_
  intro k value left _
  refine ⟨(shift_ok _ _ _ _ Int.ofNat).limit,?_⟩
  intro t l hit
  refine ⟨?_,fun {_ v} ok => ?_⟩
  · unfold constant at hit
    dsimp only at hit
    split at hit <;> try contradiction
    cases hit;exact old
  · rw [(shift_ok _ _ _ _ (signed v)).done hit,value ok]

theorem terminal_good {cap root view} (old : Safe g cap s)
    (relation : ∀ {h v}, Valid h g v → signed v i = view.eval (signed v root)) :
    Paid n (terminal g s a root view n) (Good g cap s i a) := by
  refine ⟨?_,fun hit => ⟨terminal_safe old hit,fun ok => (terminal_ok _ _ _ _ _ (relation ok)).done hit⟩⟩
  refine ((shift_ok _ _ _ _ Int.ofNat).thenDo (Q:=fun _ => True) ?_).limit
  intro t _ left _
  split
  · exact (addTerm_ok Int.ofNat).thenDo (fun _ _ _ _ => delivered _ trivial)
  · exact declined ..

private def known (r : Attempt State) : Attempt (Option State) :=
  chain r (fun t left => .ok (some t,left))

-- A non-literal times a non-literal needs a coordinate. A failed
-- expansion is a decline and cannot silently become an opaque product.
private def defineStep (g : Input) (s : State) (i k : Nat) (a : Pair) (n : Nat) :
    Attempt (Option State) :=
  debit n 5 fun left =>
    match g.graph[k]? with
    | some (.define e _) =>
      if e.z = i then
        match e.op with
        | .add => known (binary g s e.x e.y false a left)
        | .sub => known (binary g s e.x e.y true a left)
        | .mul =>
          match g.source e.x with
          | .literal w => known (product g s w e.y a left)
          | _ => match g.source e.y with
            | .literal w => known (product g s w e.x a left)
            | _ => .ok (none,left)
      else .error left
    | _ => .error left

private theorem known_ok {r : Attempt State} {P : State → Prop} (p : Paid n r P) :
    Paid n (known r) (fun x => ∀ t, x = some t → P t) :=
  p.thenDo fun _ good _ _ => delivered _ (by rintro t eq;cases eq;exact good)

private theorem mul_ok {k w x y} (old : Safe g k s) (lo : g.rank y ≤ k)
    (src : g.source x = .literal w)
    (eq : ∀ {h v}, Valid h g v → signed v i = signed v x * signed v y) :
    Paid n (product g s w y a n) (Good g k s i a) := by
  refine ⟨?_,fun hit => ⟨product_safe old lo hit,fun {_ v} ok => ?_⟩⟩
  · have read : Paid n (integer g.pool w n) (fun _ => True) :=
      ⟨integer_le ..,fun _ => trivial⟩
    refine (read.thenDo (Q:=fun _ => True) ?_).limit
    intro factor _ left _
    dsimp only
    split
    · exact (pushed _ _ _ _ _ Int.ofNat).relax (Nat.le_refl _) (fun _ _ => trivial)
    · exact declined ..
  · rw [eq ok];exact (product_ok ok src _ _ _ _).done hit

theorem defineStep_ok {k} (ord : Ordered g) (old : Safe g k s) (src : g.source i = .result k) :
    Paid n (defineStep g s i k a n) (fun x => ∀ t, x = some t → Good g k s i a t) := by
  obtain ⟨e,b,hit,z,lo,hi⟩ := ord.writer src
  apply debit_ok
  intro left _
  rw [hit]
  simp only [z,if_true]
  have law {h v} (ok : Valid h g v) := ok.exact _ (List.mem_of_getElem? hit)
  cases op : e.op with
  | add | sub =>
    apply known_ok
    refine ⟨(binary_ok _ _ _ _ _ _ _ Int.ofNat).limit,?_⟩
    intro t l call
    refine ⟨binary_safe old lo hi call,?_⟩
    intro h v ok
    have exact := law ok
    simp only [Factor.holds,op,z] at exact
    rw [(binary_ok _ _ _ _ _ _ _ (signed v)).done call]
    simp [signed,exact] <;> congr 2 <;> omega
  | mul =>
    have eq {h v} (ok : Valid h g v) : signed v i = signed v e.x * signed v e.y := by
      have exact := law ok
      simp only [Factor.holds,op,z] at exact
      simp [signed,← exact]
    dsimp only
    split
    · next w literal => exact known_ok (mul_ok old hi literal eq)
    · split
      · next w literal =>
        exact known_ok (mul_ok old lo literal (fun ok => by rw [eq ok,Int.mul_comm]))
      · exact delivered _ (by simp)

private def compact (r : Rows) : Rows :=
  {r with columns := r.columns.filter (fun p => p.2 != (0,0))}

private theorem compact_value (r : Rows) (v : Nat → Int) : (compact r).eval v = r.eval v := by
  unfold compact Rows.eval
  dsimp only
  congr 1
  induction r.columns with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    by_cases h : a = (0,0)
    · simp [h,total_cons,ih]
    · simp [h,total_cons,ih]

#print axioms ordered_of_first_use
#print axioms afterPick
#print axioms defineStep_ok
end No.Separator.Forms

/- The quotient can change its own sparse index on demand. Its only
   authority here is an exact signed view of an original wire. -/
namespace No.Separator.Forms

structure Label where
  root : Nat
  view : AffineView.View

variable {Q : Type}

structure Walk (Q : Type) where
  visit : Q → Nat → Nat → Attempt (Label × Q)
  ready : Q → Prop

def Reliable (g : Input) (q : Walk Q) : Prop :=
  ∀ state, q.ready state → ∀ i n, Paid n (q.visit state i n)
    (fun result => q.ready result.2 ∧ ∀ {h v}, Valid h g v →
      signed v i = result.1.view.eval (signed v result.1.root))

variable {g : Input} {q : Walk Q} {c : Credit} {s : State} {cache : Q}
  {n i k : Nat} {a : Pair}

private def opaqueStep (g : Input) (q : Walk Q) (cache : Q) (c : Credit) (s : State) (i : Nat)
    (a : Pair) : Outcome (State × Q) :=
  onUnit c (q.visit cache i c.remaining) fun (label,out) d =>
    onRow d (terminal g s a label.root label.view d.phase) fun t e =>
      ⟨e,some (t,out)⟩

private def Progress (g : Input) (q : Walk Q) (limit : Nat) (d : Credit) (out : State × Q) :=
  d.remaining < limit ∧ Correct g d.cap out.1 ∧ q.ready out.2

private def Due (g : Input) (s : State) (i : Nat) (a : Pair) :=
  ∀ {h v}, Valid h g v → plus (s.value (signed v)) (scaled a (signed v i)) = (0,0)

private theorem resolved {cap t} (due : Due g s i a) (good : Good g cap s i a t) :
    Correct g cap t := ⟨good.1,fun ok => (good.2 ok).trans (due ok)⟩

private theorem opaque_ok (walk : Reliable g q) (ready : q.ready cache)
    (fund : Funded n c) (safe : Safe g c.cap s) (due : Due g s i a) {limit}
    (lt : c.remaining < limit) :
    Checked n (opaqueStep g q cache c s i a) (Progress g q limit) := by
  refine onUnit_ok fund (walk _ ready i _) ?_
  rintro ⟨label,out⟩ ⟨valid,relation⟩ left le paid
  refine onRow_ok paid (terminal_good safe relation) ?_
  intro t good rest _ done
  exact finishChecked done ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.lt_of_le_of_lt le lt),
    resolved due good,valid⟩

private def dispatch (g : Input) (q : Walk Q) (cache : Q) (c : Credit) (s : State) (i : Nat)
    (a : Pair) : Outcome (State × Q) :=
  if a = (0,0) then ⟨c,some (s,cache)⟩ else
  match g.source i with
  | .choice => opaqueStep g q cache c s i a
  | .literal w => onRow c (literalStep g s a w c.phase) fun t d => ⟨d,some (t,cache)⟩
  | .result k =>
    let more := c.write k
    onRow more (defineStep g s i k a more.phase) fun step d =>
      match step with
      | some t => ⟨d,some (t,cache)⟩
      | none => opaqueStep g q cache d s i a

private theorem dispatch_ok (ord : Ordered g) (walk : Reliable g q) (ready : q.ready cache)
    (fund : Funded n c) (safe : Safe g c.cap s) (due : Due g s i a)
    (newest : ∀ k, g.source i = .result k → k < c.cap ∧ Safe g k s)
    {limit} (lt : c.remaining < limit) :
    Checked n (dispatch g q cache c s i a) (Progress g q limit) := by
  rw [dispatch]
  split
  · next zero =>
    subst a
    exact finishChecked fund ⟨lt,⟨safe,fun ok => by simpa using due ok⟩,ready⟩
  cases src : g.source i with
  | choice => exact opaque_ok walk ready fund safe due lt
  | literal w =>
    refine onRow_ok fund (literalStep_ok safe src) ?_
    intro t good left _ paid
    exact finishChecked paid ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) lt,resolved due good,ready⟩
  | result k =>
    obtain ⟨older,low⟩ := newest k src
    refine onRow_ok (fund.write older) (defineStep_ok ord low src) ?_
    intro step good left _ paid
    cases step with
    | some t =>
      exact finishChecked paid ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) lt,resolved due (good t rfl),ready⟩
    | none => exact opaque_ok walk ready paid low due (Nat.lt_of_le_of_lt (Nat.sub_le ..) lt)

private def advance (g : Input) (q : Walk Q) (cache : Q) (c : Credit) (s : State) : Outcome (State × Q) :=
  match pay c.phase (s.pending.entries.length + 2) with
  | .error left => ⟨c.localLeft left,none⟩
  | .ok left =>
    let d := c.localLeft left
    match pick g.priority s.pending.entries with
    | none => ⟨d,none⟩
    | some ((i,a),rest) => dispatch g q cache d (dropTerm s rest) i a

theorem advance_ok (ord : Ordered g) (walk : Reliable g q) (ready : q.ready cache)
    (fund : Funded n c) (ok : Correct g c.cap s) :
    Checked n (advance g q cache c s) (Progress g q c.remaining) := by
  rw [advance]
  cases hit : pay c.phase (s.pending.entries.length + 2) with
  | error left => exact stopChecked (fund.localLeft (by have := pay_failed hit;omega)) _
  | ok left =>
    have exact := pay_ok hit
    have paid : Funded n (c.localLeft left) := fund.localLeft (by omega)
    have lt : (c.localLeft left).remaining < c.remaining := by
      have := fund.clipped
      unfold Credit.localLeft
      dsimp only
      omega
    cases got : pick g.priority s.pending.entries with
    | none => exact stopChecked paid _
    | some result =>
      obtain ⟨⟨j,a⟩,rest⟩ := result
      obtain ⟨_,safe,newest⟩ := afterPick ord ok.1 got
      refine dispatch_ok ord walk ready paid safe ?_ newest lt
      intro h v valid
      have base := ok.2 valid
      rw [State.value,pick_total got] at base
      simp only [dropTerm,State.value,State.rows,plus,Prod.mk.injEq] at base ⊢
      omega

private def close (c : Credit) (s : State) (cache : Q) : Outcome (Rows × Q) :=
  match pay c.phase s.columns.entries.length with
  | .error left => ⟨c.localLeft left,none⟩
  | .ok left => ⟨c.localLeft left,some (compact s.rows,cache)⟩

def Observed (g : Input) (q : Walk Q) (_ : Credit) (out : Rows × Q) :=
  q.ready out.2 ∧ (∀ p ∈ out.1.columns, p.2 ≠ (0,0)) ∧
    ∀ {h v}, Valid h g v → out.1.Holds (signed v)

private theorem close_ok (ready : q.ready cache) (fund : Funded n c)
    (ok : Correct g c.cap s) (empty : s.pending.entries = []) :
    Checked n (close c s cache) (Observed g q) := by
  rw [close]
  cases hit : pay c.phase s.columns.entries.length with
  | error left => exact stopChecked (fund.localLeft (by have := pay_failed hit;omega)) _
  | ok left =>
    have paid := fund.localLeft (left:=left) (by have := pay_ok hit;omega)
    refine finishChecked paid ⟨ready,?_,?_⟩
    · intro p mem
      exact bne_iff_ne.mp (List.mem_filter.mp mem).2
    · intro h v valid
      change (compact s.rows).eval (signed v) = (0,0)
      rw [compact_value]
      simpa [State.value,empty,total] using ok.2 valid

-- The structural recursion index is a proof device. A completed
-- advance always spent strictly positive component credit.
private def expandLoop (g : Input) (q : Walk Q) : Nat → Q → Credit → State → Outcome (Rows × Q)
  | 0,_,c,_ => ⟨c,none⟩
  | fuel+1,cache,c,s =>
    if s.pending.entries = [] then close c s cache else
    let step := advance g q cache c s
    match step.answer with
    | none => ⟨step.credit,none⟩
    | some (t,out) => expandLoop g q fuel out step.credit t

private theorem expandLoop_ok (ord : Ordered g) (walk : Reliable g q) (ready : q.ready cache)
    (fund : Funded n c) (ok : Correct g c.cap s) {fuel : Nat} (enough : c.remaining < fuel) :
    Checked n (expandLoop g q fuel cache c s) (Observed g q) := by
  induction fuel generalizing c s cache with
  | zero => omega
  | succ fuel ih =>
    rw [expandLoop]
    split
    · next empty => exact close_ok ready fund ok empty
    · have step := advance_ok ord walk ready fund ok
      dsimp only
      cases hit : (advance g q cache c s).answer with
      | none => exact stopChecked step.cost _
      | some result =>
        obtain ⟨t,out⟩ := result
        obtain ⟨lt,correct,valid⟩ := step.success hit
        exact ih valid step.cost correct (by omega)

def expand (g : Input) (q : Walk Q) (cache : Q) (first last limit : Nat) : Outcome (Rows × Q) :=
  let c := Credit.start limit g.graph.length
  onRow c (seeded g first last c.phase) fun s d => expandLoop g q (limit+1) cache d s

theorem expand_ok (ord : Ordered g) (walk : Reliable g q) (ready : q.ready cache)
    (first last limit : Nat) :
    Checked limit (expand g q cache first last limit) (Observed g q) := by
  unfold expand
  dsimp only
  refine onRow_ok (start_funded limit g.graph.length) (seeded_ok ord first last _) ?_
  intro state correct left _ paid
  exact expandLoop_ok ord walk ready paid correct (by have := paid.global;omega)

-- Repeated inputs cancel below the selected equalities. The product
-- gets no grant and never needs a coordinate, even when every lookup
-- would decline.
#guard Id.run do
  let g : Input := ⟨.empty,[.define ⟨.mul,0,1,2⟩ true,.define ⟨.sub,2,2,3⟩ true,
    .define ⟨.sub,3,3,4⟩ true,.define ⟨.sub,4,4,5⟩ true,.equal 3 4,.equal 4 5],
    (fun i => if i < 2 then .choice else .result (i-2)),fun len => some (len+1)⟩
  let walk : Walk Unit := ⟨fun _ _ n => .error n,fun _ => True⟩
  let result := expand g walk () 4 5 160
  let some (rows,_) := result.answer | return false
  return result.credit.writers == [1,2,3] && rows.columns.isEmpty && rows.constant == (0,0)

#print axioms advance_ok
#print axioms expand_ok
end No.Separator.Forms
