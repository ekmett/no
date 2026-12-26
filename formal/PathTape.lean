import UnitFlowBound
import UnitFlow
import PermutationTape

/- A bounded, nonempty path through a deterministic labelled graph.
   States 0 .. n-1 are real. State n is reserved for padding and is
   reachable only by stopping at the target. -/
namespace No.PathTape
set_option autoImplicit false
open UnitFlow (Edge Hot)
open Record (Binds Slots)
open PermutationTape (payload)

inductive Path (rows : List Edge) : Nat → List Nat → Nat → Prop where
  | nil {s} : Path rows s [] s
  | cons {e : Edge} {actions t} : e ∈ rows → Path rows e.dst actions t →
      Path rows e.src (e.label :: actions) t

structure Block where
  slots : Slots
  gates : List Gate
  choices : Values → List Nat
  inputs : List Nat → Option (List Nat)

private def stop (n s : Nat) : Edge := ⟨0,s,n⟩

private def tailStages (n t : Nat) (rows : List Edge) (k : Nat) :=
  let padding := [stop n t, stop n n]
  List.replicate k (rows ++ padding) ++ [padding]

-- The first layer has only real edges, the last only stops. A padded
-- trace has exactly horizon+1 edges. No method label is reserved for padding.
private def stages (n target : Nat) (rows : List Edge) (horizon : Nat) :=
  rows :: tailStages n target rows (horizon-1)

private def labels (n : Nat) (es : List Edge) :=
  es.filterMap fun e => if e.dst = n then none else some e.label

private abbrev Table := Std.HashMap (Nat × Nat) Nat

private def follow (next : Table) (target s : Nat) : List Nat → Option (List Edge)
  | [] => if s = target then some [] else none
  | x :: xs => do
    let dst ← next[(s,x)]?
    return ⟨x,s,dst⟩ :: (← follow next target dst xs)

private def words (width : Nat) : List (List Edge) → List Edge → List Nat
  | row :: rows,e :: es => UnitFlow.encode width row e ++ words width rows es
  | _,_ => []

private def input (next : Table) (n start target : Nat) (rows : List Edge)
    (horizon : Nat) (xs : List Nat) : Option (List Nat) := do
  guard (xs ≠ [] ∧ xs.length ≤ horizon)
  let es ← follow next target start xs
  let padded := es ++ stop n target :: List.replicate (horizon-xs.length) (stop n n)
  return words (n+1) (stages n target rows horizon) padded

private structure Chain where
  slots : Slots
  gates : List Gate
  trace : Values → List Edge
  next : Nat  -- First cell of the second layer, when present.
  bases : List Nat  -- First edge indicator of each layer.

private def chain (width input i : Nat) : List (List Edge) → Option Chain
  | [] => some ⟨[],[],fun _ => [],i,[]⟩
  | row :: rows => do
    let b ← UnitFlow.build width row input i
    let tail ← chain width i (i+b.slots.length) rows
    return ⟨b.slots ++ tail.slots,b.gates ++ tail.gates,
      fun v => UnitFlow.decode width row v i :: tail.trace v,i+b.slots.length,
      (i+width) :: tail.bases⟩

private def initial (n start : Nat) :=
  (List.range (n+1)).map fun k => if k = start then 1 else 0

private def table (rows : List Edge) : Table :=
  Std.HashMap.ofList (rows.map fun e => ((e.src,e.label),e.dst))

private def Valid (n : Nat) (rows : List Edge) (next : Table) : Prop :=
  ∀ e ∈ rows, e.src < n ∧ e.dst < n ∧ next[(e.src,e.label)]? = some e.dst

-- Real edges retain their positions in every layer allowing a call.
-- Stopping adds a suffix of edges outside this common prefix.
structure Lane extends Block where
  bank : Nat → Nat → List Nat
  sink : Nat

private def indicators (rows : List Edge) (H : Nat) (bases : List Nat) : Nat → Nat → List Nat :=
  let offsets := bases.toArray
  let groups := (rows.map Edge.label).zipIdx.groupByKey Prod.fst
  fun k label =>
    if k < H then
      match offsets[k]? with
      | none => []
      | some start => ((groups[label]?).getD []).map fun pair => start + pair.2
    else []

-- The initial vector and one output per layer need (H+2)*(n+1)
-- slots. Before allocating any layer, also count one indicator per
-- real edge and the two stop indicators at each optional or final step.
def buildLane (n start target H : Nat) (rows : List Edge) (i : Nat) : Option Lane := do
  guard (0 < H ∧ start < n ∧ target < n ∧ rows ≠ [])
  guard (i + (H+2)*(n+1) + H*rows.length + 2*H ≤ 4096)
  let next := table rows
  guard (rows.all fun e =>
    decide (e.src < n ∧ e.dst < n ∧ next[(e.src,e.label)]? = some e.dst))
  let pins := initial n start
  let c ← chain (n+1) i (i+pins.length) (stages n target rows H)
  guard (i+pins.length+c.slots.length ≤ 4096 ∧ c.gates.length ≤ 16384)
  return ⟨⟨pins.map some ++ c.slots,c.gates,fun v => labels n (c.trace v),
    input next n start target rows H⟩,indicators rows H c.bases,c.next+n⟩

private def compile (n start target : Nat) (rows : List Edge) (i : Nat) : Option (Block × Nat) :=
  (buildLane n start target n rows i).map fun lane => (lane.toBlock,lane.sink)

-- The original API discards the internal address of the sink wire.
def build (n start target : Nat) (rows : List Edge) (i : Nat) : Option Block :=
  (compile n start target rows i).map Prod.fst

structure FormBlock extends Block where
  short : Values → Bool
  formInputs : Bool → List Nat → Option (List Nat)

def rank (short : Bool) (xs : List Nat) :=
  [if short then 1 else 0, if xs.length = 1 && !short then 1 else 0]

def form (b : Block) (base sink : Nat) : FormBlock :=
  let encode (short : Bool) (xs : List Nat) := do
    guard (short = true → xs.length = 1)
    return (← b.inputs xs) ++ rank short xs
  ⟨⟨b.slots ++ [none,none],b.gates ++ [.add base (base+1) sink],
    b.choices,encode false⟩,fun v => v base == 1,encode⟩

-- The second layer enters the sink exactly after a single action.
-- Its existing bit bounds the choice of form with one addition.
def buildForm (n start target : Nat) (rows : List Edge) (i : Nat) : Option FormBlock := do
  let (b,sink) ← compile n start target rows i
  let base := i+b.slots.length
  guard (i ≤ sink ∧ sink < base ∧ base+2 ≤ 4096 ∧ b.gates.length+1 ≤ 16384)
  return form b base sink

variable {n s t i k H : Nat} {l : Lane} {rows : List Edge} {next : Table}
  {v : Values} {xs : List Nat} {es : List Edge} {e : Edge}

private inductive Trace : List (List Edge) → Nat → List Edge → Prop where
  | nil {s} : Trace [] s []
  | cons {row rows e es} : e ∈ row → Trace rows e.dst es → Trace (row :: rows) e.src (e :: es)

private def Run (n t : Nat) (rows : List Edge) (next : Table) (s k : Nat) (es : List Edge) :=
  ∃ xs real, Path rows s xs t ∧ xs.length ≤ k ∧ follow next t s xs = some real ∧
    es = real ++ stop n t :: List.replicate (k-xs.length) (stop n n) ∧ labels n es = xs

private theorem done (n t : Nat) (rows : List Edge) (next : Table) (k : Nat) :
    Run n t rows next t k (stop n t :: List.replicate k (stop n n)) := by
  refine ⟨[],[],.nil,Nat.zero_le _,by simp [follow],rfl,?_⟩
  simp [labels,stop]

private theorem extend (valid : Valid n rows next) (mem : e ∈ rows)
    (tail : Run n t rows next e.dst k es) :
    Run n t rows next e.src (k+1) (e::es) := by
  obtain ⟨xs,real,path,len,followed,pad,read⟩ := tail
  obtain ⟨_,dst,edge⟩ := valid e mem
  refine ⟨e.label::xs,e::real,.cons mem path,Nat.succ_le_succ len,?_,?_,?_⟩
  · simp [follow,edge,followed]
  · simp [pad]
  · simp [labels,Nat.ne_of_lt dst] at read ⊢
    exact read

-- Once padding begins, there is only one possible suffix.
private theorem suffix (valid : Valid n rows next) (target : t < n)
    (trace : Trace (tailStages n t rows k) s es) :
    (s = n ∧ es = List.replicate (k+1) (stop n n)) ∨
    (s < n ∧ Run n t rows next s k es) := by
  induction k generalizing s es with
  | zero =>
    rw [tailStages,List.replicate_zero,List.nil_append] at trace
    cases trace with
    | cons mem tail =>
      cases tail
      rcases List.mem_cons.mp mem with rfl|last
      · exact .inr ⟨target,done ..⟩
      · cases List.mem_singleton.mp last
        exact .inl ⟨rfl,rfl⟩
  | succ k ih =>
    rw [tailStages,List.replicate_succ,List.cons_append] at trace
    cases trace with
    | @cons _ _ e es mem tail =>
      rcases List.mem_append.mp mem with real|pad
      · obtain ⟨src,dst,_⟩ := valid e real
        obtain ⟨_,run⟩ := (ih tail).resolve_left (fun h => Nat.ne_of_lt dst h.1)
        exact .inr ⟨src,extend valid real run⟩
      · rcases List.mem_cons.mp pad with rfl|last
        · obtain ⟨_,rfl⟩ := (ih tail).resolve_right fun h => (Nat.lt_irrefl n) h.1
          exact .inr ⟨target,done ..⟩
        · obtain rfl := List.mem_singleton.mp last
          obtain ⟨_,rfl⟩ := (ih tail).resolve_right fun h => (Nat.lt_irrefl n) h.1
          exact .inl ⟨rfl,List.replicate_succ.symm⟩

variable {b : Block}

private theorem second_inside {w base i : Nat} {a b rows} {c : Chain}
    (ok : chain (w+1) base i (a::b::rows) = some c) :
    i ≤ c.next+w ∧ c.next+w < i+c.slots.length := by
  simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,_,⟨_,second,_,_,rfl⟩,rfl⟩ := ok
  have bound := UnitFlow.minimum second
  simp only [List.length_append]
  omega

private theorem lane_ok (built : buildLane n s t H rows i = some l) :
    0 < H ∧ s < n ∧ t < n ∧ Valid n rows (table rows) ∧
    ∃ c, chain (n+1) i (i+(initial n s).length) (stages n t rows H) = some c ∧
      l = ⟨⟨(initial n s).map some ++ c.slots,c.gates,fun v => labels n (c.trace v),
        input (table rows) n s t rows H⟩,indicators rows H c.bases,c.next+n⟩ ∧
      (i+l.slots.length ≤ 4096 ∧ l.gates.length ≤ 16384) ∧
      i ≤ l.sink ∧ l.sink < i+l.slots.length := by
  simp [buildLane,guard,Option.bind_eq_some_iff,List.all_eq_true] at built
  obtain ⟨⟨pos,hs,ht,_⟩,_,valid,_,compiled,⟨width,cost⟩,rfl⟩ := built
  refine ⟨pos,hs,ht,valid,_,compiled,rfl,?_,?_⟩
  · simpa [Nat.add_assoc] using And.intro width cost
  · obtain ⟨row,rest,eq⟩ : ∃ row rest, stages n t rows H = rows :: row :: rest := by
      unfold stages tailStages
      cases H-1 <;> simp [List.replicate_succ]
    rw [eq] at compiled
    have bounds := second_inside compiled
    simp only [List.length_append,List.length_map]
    omega

private theorem compiled {sink} (built : compile n s t rows i = some (b,sink)) :
    s < n ∧ t < n ∧ Valid n rows (table rows) ∧
    ∃ c, chain (n+1) i (i+(initial n s).length) (stages n t rows n) = some c ∧
      b = ⟨(initial n s).map some ++ c.slots,c.gates,fun v => labels n (c.trace v),
        input (table rows) n s t rows n⟩ ∧
      i+b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 ∧ sink = c.next+n := by
  obtain ⟨l,hit,eq⟩ := Option.map_eq_some_iff.mp built
  obtain ⟨_,hs,ht,valid,c,hc,rfl,lim,_⟩ := lane_ok hit
  cases eq
  exact ⟨hs,ht,valid,c,hc,rfl,lim.1,lim.2,rfl⟩

private theorem built_ok (built : build n s t rows i = some b) :
    s < n ∧ t < n ∧ Valid n rows (table rows) ∧
    ∃ c, chain (n+1) i (i+(initial n s).length) (stages n t rows n) = some c ∧
      b = ⟨(initial n s).map some ++ c.slots,c.gates,fun v => labels n (c.trace v),
        input (table rows) n s t rows n⟩ ∧
      i+b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 := by
  obtain ⟨⟨base,sink⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp built
  obtain ⟨hs,ht,val,c,chain,eq,size,count,_⟩ := compiled ok
  exact ⟨hs,ht,val,c,chain,eq,size,count⟩

theorem built_bounds (built : build n s t rows i = some b) : ∀ e ∈ rows, e.dst < n :=
  fun e mem => ((built_ok built).2.2.1 e mem).2.1

-- The first step has no stop edge. Induction on the remaining
-- layers recovers both the path and the entire deterministic encoding.
private theorem trace_read (positive : 0 < H) (valid : Valid n rows next) (target : t < n)
    (trace : Trace (stages n t rows H) s es) :
    Path rows s (labels n es) t ∧ labels n es ≠ [] ∧ (labels n es).length ≤ H ∧
    input next n s t rows H (labels n es) = some (words (n+1) (stages n t rows H) es) := by
  change Trace (rows :: tailStages n t rows (H-1)) s es at trace
  cases trace with
  | @cons _ _ e es mem tail =>
    have dst := (valid e mem).2.1
    obtain ⟨_,rest⟩ := (suffix valid target tail).resolve_left (fun h => Nat.ne_of_lt dst h.1)
    have run := extend valid mem rest
    rw [Nat.sub_add_cancel (by omega : 1 ≤ H)] at run
    obtain ⟨_,real,path,len,read,pad,rfl⟩ := run
    have ne : labels n (e::es) ≠ [] := by simp [labels,Nat.ne_of_lt dst]
    refine ⟨path,ne,len,?_⟩
    simp [input,guard,ne,len,read,← pad]

private theorem padding (n t : Nat) (rows : List Edge) (k : Nat) (ok : s = t ∨ s = n) :
    Trace (tailStages n t rows k) s (stop n s :: List.replicate k (stop n n)) := by
  have present (j : Nat) (h : j = t ∨ j = n) : stop n j ∈ [stop n t,stop n n] := by
    rcases h with rfl|rfl <;> simp
  induction k generalizing s with
  | zero => exact .cons (present s ok) .nil
  | succ k ih =>
    rw [tailStages,List.replicate_succ,List.cons_append,List.replicate_succ]
    exact .cons (List.mem_append_right _ (present s ok)) (ih (.inr rfl))

private theorem tail_exists (valid : Valid n rows next)
    (path : Path rows s xs t) (len : xs.length ≤ k) :
    ∃ es, Trace (tailStages n t rows k) s es ∧ labels n es = xs := by
  induction path generalizing k with
  | nil => exact ⟨_,padding _ _ _ _ (.inl rfl),by simp [labels,stop]⟩
  | @cons e xs t mem _ ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      obtain ⟨es,trace,rfl⟩ := ih (Nat.le_of_succ_le_succ len)
      rw [tailStages,List.replicate_succ,List.cons_append]
      exact ⟨_,.cons (List.mem_append_left _ mem) trace,by
        simp [labels,Nat.ne_of_lt (valid e mem).2.1]⟩

private theorem trace_exists (valid : Valid n rows next)
    (path : Path rows s xs t) (nonempty : xs ≠ []) (len : xs.length ≤ H) :
    ∃ es, Trace (stages n t rows H) s es ∧ labels n es = xs := by
  cases path with
  | nil => contradiction
  | @cons e xs t mem path =>
    obtain ⟨es,trace,rfl⟩ := tail_exists valid path (by simp at len; omega : xs.length ≤ H-1)
    exact ⟨_,.cons mem trace,by simp [labels,Nat.ne_of_lt (valid e mem).2.1]⟩

variable {w base : Nat} {c : Chain} {layers : List (List Edge)}

-- The one-hot output of one layer is the input of the next.
-- Every step also supplies the exact private words at its offset.
private theorem chain_read (built : chain w base i layers = some c)
    (prior : Hot v base w s) (pass : Accept c.gates v) :
    Trace layers s (c.trace v) ∧
      payload v i c.slots = words w layers (c.trace v) := by
  induction layers generalizing base i s c with
  | nil => cases built; exact ⟨.nil,rfl⟩
  | cons row layers ih =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at built
    obtain ⟨b,first,tail,more,rfl⟩ := built
    obtain ⟨front,last⟩ := (independent v).mp pass
    obtain ⟨e,mem,rfl,hot,stored⟩ := UnitFlow.sound first prior front
    have found := UnitFlow.decoded first mem stored
    have payloadEq := PermutationTape.bound_words (v := v) (start := i)
      (UnitFlow.bound first mem).1 (by
        intro j x hit
        obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hit
        exact (Compare.stores_values ..).mp stored j h)
    obtain ⟨trace,rest⟩ := ih more hot last
    simp only [found,PermutationTape.payload_append,payloadEq,words,rest]
    exact ⟨.cons mem trace,trivial⟩

private theorem chain_write (built : chain w base i layers = some c)
    (trace : Trace layers s es) :
    let data := words w layers es
    Binds c.slots data data ∧ (∀ x ∈ data, x ≤ 1) ∧
    ∀ v, Hot v base w s → Compare.Stores v i data → Accept c.gates v ∧ c.trace v = es := by
  induction trace generalizing base i c with
  | nil =>
    cases built
    exact ⟨.nil,by simp [words],fun _ _ _ => ⟨by simp [Accept],rfl⟩⟩
  | @cons row layers e es mem trace ih =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at built
    obtain ⟨b,first,tail,more,rfl⟩ := built
    have bound := (UnitFlow.bound first mem).1
    have small := UnitFlow.bits first mem
    obtain ⟨later,range,run⟩ := ih more
    refine ⟨PermutationTape.bind_append bound later,List.forall_mem_append.mpr ⟨small,range⟩,?_⟩
    intro v hot store
    obtain ⟨here,rest⟩ := (Compare.stores_append ..).mp store
    rw [bound.width] at rest
    obtain ⟨pass,fresh⟩ := UnitFlow.complete first mem hot here
    obtain ⟨last,remaining⟩ := run v fresh rest
    exact ⟨(independent v).mpr ⟨pass,last⟩,by simp [UnitFlow.decoded first mem here,remaining]⟩

private theorem initial_hot (start : s < n)
    (pin : ∀ j k, ((initial n s).map some)[j]? = some (some k) → v (i+j) = k) :
    Hot v i (n+1) s := by
  refine ⟨by omega,fun j bound => pin j _ ?_⟩
  simp [initial,bound]

theorem soundLane (built : buildLane n s t H rows i = some l)
    (fixed : ∀ j k, l.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept l.gates v) :
    Path rows s (l.choices v) t ∧ l.choices v ≠ [] ∧ (l.choices v).length ≤ H ∧
    l.inputs (l.choices v) = some (payload v i l.slots) := by
  obtain ⟨pos,start,target,valid,c,compiled,rfl,_⟩ := lane_ok built
  have hot := initial_hot start (PermutationTape.split_fixed fixed).1
  obtain ⟨trace,read⟩ := chain_read compiled hot ok
  obtain ⟨path,ne,len,encoded⟩ := trace_read pos valid target trace
  exact ⟨path,ne,len,by
    simp only [PermutationTape.payload_append,PermutationTape.public_payload,
      List.length_map,List.nil_append,read]
    exact encoded⟩

theorem completeLane_bits (built : buildLane n s t H rows i = some l)
    (path : Path rows s xs t) (nonempty : xs ≠ []) (len : xs.length ≤ H) :
    ∃ full cells, l.inputs xs = some full ∧ Binds l.slots full cells ∧
      (∀ x ∈ cells, x ≤ 1) ∧
      ∀ v, Compare.Stores v i cells → Accept l.gates v ∧ l.choices v = xs := by
  obtain ⟨pos,start,target,valid,c,compiled,rfl,_⟩ := lane_ok built
  obtain ⟨es,trace,rfl⟩ := trace_exists valid path nonempty len
  obtain ⟨_,_,_,encoded⟩ := trace_read pos valid target trace
  obtain ⟨bound,small,run⟩ := chain_write compiled trace
  have size : ∀ x ∈ initial n s, x ≤ 1 := by
    intro x mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    split <;> decide
  refine ⟨_,_,encoded,PermutationTape.bind_append (PermutationTape.public_bind _) bound,
    List.forall_mem_append.mpr ⟨size,small⟩,?_⟩
  intro v stored
  obtain ⟨here,rest⟩ := (Compare.stores_append ..).mp stored
  have hot : Hot v i (n+1) s := by
    refine ⟨by omega,?_⟩
    intro j lt
    have known := (Compare.stores_values ..).mp here j (by simpa [initial] using lt)
    simpa [initial] using known
  obtain ⟨accepted,same⟩ := run v hot rest
  exact ⟨accepted,congrArg (labels n) same⟩

private theorem as_lane (built : build n s t rows i = some b) :
    ∃ lane, buildLane n s t n rows i = some lane ∧ lane.toBlock = b := by
  simpa [build,compile,Option.map_map,Function.comp_def,Option.map_eq_some_iff] using built

theorem sound (built : build n s t rows i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept b.gates v) :
    Path rows s (b.choices v) t ∧ b.choices v ≠ [] ∧ (b.choices v).length ≤ n ∧
    b.inputs (b.choices v) = some (payload v i b.slots) := by
  obtain ⟨lane,hit,rfl⟩ := as_lane built
  exact soundLane hit fixed ok

theorem complete_bits (built : build n s t rows i = some b)
    (path : Path rows s xs t) (nonempty : xs ≠ []) (len : xs.length ≤ n) :
    ∃ full cells, b.inputs xs = some full ∧ Binds b.slots full cells ∧
      (∀ x ∈ cells, x ≤ 1) ∧
      ∀ v, Compare.Stores v i cells → Accept b.gates v ∧ b.choices v = xs := by
  obtain ⟨lane,hit,rfl⟩ := as_lane built
  exact completeLane_bits hit path nonempty len

theorem complete (built : build n s t rows i = some b)
    (path : Path rows s xs t) (nonempty : xs ≠ []) (len : xs.length ≤ n) :
    ∃ full cells, b.inputs xs = some full ∧ Binds b.slots full cells ∧
      (∀ x ∈ cells, x < 2^256) ∧
      ∀ v, Compare.Stores v i cells → Accept b.gates v ∧ b.choices v = xs := by
  obtain ⟨_,_,encoded,bound,small,run⟩ := complete_bits built path nonempty len
  exact ⟨_,_,encoded,bound,fun x mem => Nat.lt_of_le_of_lt (small x mem) (by decide),run⟩

private theorem chain_addresses (built : chain w base i layers = some c) (le : base ≤ i) :
    ∀ g ∈ c.gates, ∀ j ∈ g.reads, base ≤ j ∧ j < i+c.slots.length := by
  induction layers generalizing base i c with
  | nil => cases built; simp
  | cons row layers ih =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at built
    obtain ⟨b,first,tail,more,rfl⟩ := built
    intro g mem j read
    simp only [List.length_append]
    rcases List.mem_append.mp mem with here|later
    · have lt := UnitFlow.local_addresses first g here j read
      omega
    · have lt := ih more (Nat.le_add_right ..) g later j read
      omega

theorem local_addresses (built : build n s t rows i = some b) :
    ∀ g ∈ b.gates, ∀ j ∈ g.reads, i ≤ j ∧ j < i+b.slots.length := by
  obtain ⟨_,_,_,c,compiled,rfl,_⟩ := built_ok built
  simpa [Nat.add_assoc] using chain_addresses compiled (Nat.le_add_right ..)

theorem addresses (built : build n s t rows i = some b) :
    ∀ g ∈ b.gates, ∀ j ∈ g.reads, j < i+b.slots.length :=
  fun g mem j hit => (local_addresses built g mem j hit).2

theorem limits (built : build n s t rows i = some b) :
    i + b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 := by
  obtain ⟨_,_,_,_,_,_,size⟩ := built_ok built
  exact size

-- The action list determines every private word, including the forced
-- suffix. Conversely, the same private words cannot encode two walks.
theorem unique {v' : Values} (built : build n s t rows i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (fixed' : ∀ j k, b.slots[j]? = some (some k) → v' (i+j) = k)
    (left : Accept b.gates v) (right : Accept b.gates v') :
    b.choices v = b.choices v' ↔ payload v i b.slots = payload v' i b.slots := by
  obtain ⟨p,ne,len,enc⟩ := sound built fixed left
  obtain ⟨q,ne',len',enc'⟩ := sound built fixed' right
  constructor
  · intro eq
    rw [eq] at enc
    exact Option.some.inj (enc.symm.trans enc')
  · intro eq
    obtain ⟨_,cells,read,bind,_,forward⟩ := complete_bits built p ne len
    obtain ⟨_,_,read',bind',_,forward'⟩ := complete_bits built q ne' len'
    rw [enc] at read
    rw [enc',← eq] at read'
    cases read
    cases read'
    cases bind.unique bind'
    let placed := fun j => Record.values cells (j-i)
    have stored : Compare.Stores placed i cells := by
      rw [Compare.stores_values]
      intro j h
      simp [placed,Record.values,List.getElem?_eq_getElem h]
    exact (forward placed stored).2.symm.trans (forward' placed stored).2

-- A stop after one transition and a full cycle back to the start have
-- different encodings. The real label 0 remains a valid action.
#guard Id.run do
  let rows : List Edge := [⟨0,0,1⟩,⟨0,1,0⟩,⟨7,0,0⟩]
  let some b := build 2 0 0 rows 0 | return false
  let p : Record.Plan := ⟨1,b.slots,b.gates⟩
  let some one := b.inputs [7] | return false
  let some two := b.inputs [0,0] | return false
  let some first := Record.prepare p one | return false
  let some second := Record.prepare p two | return false
  return one != two && Record.check p one && Record.check p two &&
    b.choices (Record.values first) == [7] && b.choices (Record.values second) == [0,0] &&
    (b.inputs []).isNone && (b.inputs [0]).isNone && (b.inputs [7,7,7]).isNone &&
    (build 2 0 0 (⟨0,0,0⟩ :: rows) 0).isNone

#print axioms built_bounds
#print axioms unique
#print axioms sound
#print axioms complete_bits
#print axioms complete
#print axioms limits
#print axioms local_addresses
#print axioms addresses

private theorem second {r₁ r₂ : List Edge}
    (ok : chain w base i (r₁::r₂::layers) = some c)
    (prior : Hot v base w s) (pass : Accept c.gates v) :
    ∃ x y es, c.trace v = x::y::es ∧ Hot v c.next w y.dst := by
  simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,first,_,⟨_,second,rest,_,rfl⟩,rfl⟩ := ok
  simp only [independent] at pass
  obtain ⟨x,mem,_,hot,stored⟩ := UnitFlow.sound first prior pass.1
  obtain ⟨y,hit,_,out,placed⟩ := UnitFlow.sound second hot pass.2.1
  exact ⟨x,y,rest.trace v,by simp [UnitFlow.decoded first mem stored,UnitFlow.decoded second hit placed],out⟩

private theorem singleton {x y : Edge} (valid : Valid n rows next) (target : t < n)
    (tr : Trace (stages n t rows H) s (x::y::es)) :
    (labels n (x::y::es)).length = 1 ↔ y.dst = n := by
  change Trace (rows :: tailStages n t rows (H-1)) s _ at tr
  cases tr with
  | cons mem tail =>
    have real := Nat.ne_of_lt (valid x mem).2.1
    by_cases last : y.dst = n
    · suffices empty : labels n es = [] by
        simp [labels,real,last] at empty ⊢
        exact empty
      generalize x.dst = src, H-1 = k at tail
      cases k with
      | zero =>
        rw [tailStages,List.replicate_zero,List.nil_append] at tail
        cases tail with
        | cons _ rest => generalize y.dst = out at rest; cases rest; rfl
      | succ k =>
        rw [tailStages,List.replicate_succ,List.cons_append] at tail
        cases tail with
        | cons _ rest =>
          rw [last] at rest
          obtain ⟨_,rfl⟩ := (suffix valid target rest).resolve_right fun h => Nat.lt_irrefl n h.1
          simp [labels,stop]
    · simp [labels,real,last]

theorem markerLane (compileOK : buildLane n s t H rows i = some l)
    (fixed : ∀ j k, l.slots[j]? = some (some k) → v (i+j) = k)
    (pass : Accept l.gates v) :
    v l.sink = if (l.choices v).length = 1 then 1 else 0 := by
  obtain ⟨_,start,target,valid,c,ok,rfl,_⟩ := lane_ok compileOK
  have hot := initial_hot start (PermutationTape.split_fixed fixed).1
  have tr := (chain_read ok hot pass).1
  obtain ⟨row,rest,eq⟩ : ∃ row rest, stages n t rows H = rows :: row :: rest := by
    unfold stages tailStages
    cases H-1 <;> simp [List.replicate_succ]
  rw [eq] at ok
  obtain ⟨x,y,es,trace,fresh⟩ := second ok hot pass
  rw [trace] at tr
  simp only [trace,singleton valid target tr]
  simpa [eq_comm] using fresh.2 n (Nat.lt_succ_self _)

private theorem marker {sink} (compileOK : compile n s t rows i = some (b,sink))
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (pass : Accept b.gates v) :
    v sink = if (b.choices v).length = 1 then 1 else 0 := by
  obtain ⟨l,hit,eq⟩ := Option.map_eq_some_iff.mp compileOK
  cases eq
  exact markerLane hit fixed pass

variable {f : FormBlock}

private theorem builtForm (ok : buildForm n s t rows i = some f) :
    ∃ b sink, compile n s t rows i = some (b,sink) ∧
      build n s t rows i = some b ∧ f = form b (i+b.slots.length) sink ∧
      i ≤ sink ∧ sink < i+b.slots.length ∧ i+b.slots.length+2 ≤ 4096 ∧
      b.gates.length+1 ≤ 16384 := by
  simp [buildForm,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨b,sink,hit,bounds,rfl⟩ := ok
  exact ⟨b,sink,hit,by simp [build,hit],rfl,by simpa using bounds⟩

theorem built_boundsForm (ok : buildForm n s t rows i = some f) : ∀ e ∈ rows, e.dst < n := by
  obtain ⟨_,_,_,built,_⟩ := builtForm ok
  exact built_bounds built

theorem limitsForm (ok : buildForm n s t rows i = some f) :
    i + f.slots.length ≤ 4096 ∧ f.gates.length ≤ 16384 := by
  obtain ⟨_,_,_,_,rfl,_,_,size,count⟩ := builtForm ok
  simpa [form,Nat.add_assoc] using And.intro size count

theorem local_addressesForm (ok : buildForm n s t rows i = some f) :
    ∀ g ∈ f.gates, ∀ j ∈ g.reads, i ≤ j ∧ j < i+f.slots.length := by
  obtain ⟨_,_,_,built,rfl,lo,hi,_⟩ := builtForm ok
  intro g mem j read
  simp only [form,List.length_append,List.length_cons,List.length_nil]
  rcases List.mem_append.mp mem with here|last
  · have bound := local_addresses built g here j read
    omega
  · obtain rfl := List.mem_singleton.mp last
    simp [Gate.reads] at read
    omega

theorem addressesForm (ok : buildForm n s t rows i = some f) :
    ∀ g ∈ f.gates, ∀ j ∈ g.reads, j < i+f.slots.length :=
  fun g mem j hit => (local_addressesForm ok g mem j hit).2

theorem rank_read {x y : Nat}
    (sum : x + y = if xs.length = 1 then 1 else 0) :
    ((x == 1) = true → xs.length = 1) ∧ rank (x == 1) xs = [x,y] := by
  by_cases len : xs.length = 1
  · have le : x ≤ 1 := by simp [len] at sum; omega
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> simp [rank,len] at * <;> omega
  · simp [len] at sum
    simp [rank,sum.1,sum.2,len]

theorem soundForm (built : buildForm n s t rows i = some f)
    (fixed : ∀ j k, f.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept f.gates v) :
    Path rows s (f.choices v) t ∧ f.choices v ≠ [] ∧ (f.choices v).length ≤ n ∧
    (f.short v = true → (f.choices v).length = 1) ∧
    f.formInputs (f.short v) (f.choices v) = some (payload v i f.slots) := by
  obtain ⟨b,sink,compileOK,base,rfl,_⟩ := builtForm built
  obtain ⟨pass,gate⟩ := (independent v).mp ok
  have pins := (PermutationTape.split_fixed fixed).1
  obtain ⟨path,ne,len,encoded⟩ := sound base pins pass
  have add : v (i+b.slots.length) + v (i+b.slots.length+1) = v sink :=
    gate _ List.mem_cons_self
  obtain ⟨allowed,eq⟩ := rank_read (add.trans (marker compileOK pins pass))
  refine ⟨path,ne,len,allowed,?_⟩
  simp only [form,guard,if_pos allowed]
  simp [encoded,eq,PermutationTape.payload_append,payload]

private theorem pinned {slots data cells} (bound : Binds slots data cells)
    (placed : Compare.Stores v i cells) :
    ∀ j k, slots[j]? = some (some k) → v (i+j) = k := by
  intro j k hit
  have h : j < cells.length := by rw [bound.width]; exact (List.getElem?_eq_some_iff.mp hit).choose
  rw [(Compare.stores_values ..).mp placed j h]
  simpa [Record.values,List.getElem?_eq_getElem h] using bound.literal hit

theorem rank_write {short : Bool} {sink}
    (allowed : short = true → xs.length = 1)
    (value : v sink = if xs.length = 1 then 1 else 0)
    (placed : Compare.Stores v i (rank short xs)) :
    Accept [.add i (i+1) sink] v ∧ (v i == 1) = short := by
  cases short <;> by_cases len : xs.length = 1 <;>
    simp [rank,len,Compare.Stores] at placed value allowed <;>
    simp [Accept,Gate.holds,value,placed]

theorem completeForm_bits (built : buildForm n s t rows i = some f)
    (path : Path rows s xs t) (nonempty : xs ≠ []) (len : xs.length ≤ n)
    (short : Bool) (allowed : short = true → xs.length = 1) :
    ∃ full cells, f.formInputs short xs = some full ∧ Binds f.slots full cells ∧
      (∀ x ∈ cells, x ≤ 1) ∧
      ∀ v, Compare.Stores v i cells → Accept f.gates v ∧ f.choices v = xs ∧ f.short v = short := by
  obtain ⟨b,sink,compileOK,base,rfl,_⟩ := builtForm built
  obtain ⟨data,cells,encoded,bound,small,run⟩ := complete_bits base path nonempty len
  have rankBind : Binds [none,none] (rank short xs) (rank short xs) :=
    .variableSlot (.variableSlot .nil)
  have rankBits : ∀ x ∈ rank short xs, x ≤ 1 := by
    cases short <;> by_cases h : xs.length = 1 <;> simp [rank,h]
  refine ⟨_,_,?_,PermutationTape.bind_append bound rankBind,
    List.forall_mem_append.mpr ⟨small,rankBits⟩,?_⟩
  · simp only [form,guard,if_pos allowed]
    simp [encoded]
  intro v store
  obtain ⟨main,extra⟩ := (Compare.stores_append ..).mp store
  rw [bound.width] at extra
  obtain ⟨pass,act⟩ := run v main
  have value := marker compileOK (pinned bound main) pass
  rw [act] at value
  obtain ⟨add,eq⟩ := rank_write allowed value extra
  exact ⟨(independent v).mpr ⟨pass,add⟩,act,eq⟩

-- Reuse the base tape exactly. The rank gate reads a cell already
-- forced by the path, with no additional path lookup or state vector.
theorem form_layout (ok : buildForm n s t rows i = some f) :
    ∃ b sink, build n s t rows i = some b ∧
      f.slots = b.slots ++ [none,none] ∧
      f.gates = b.gates ++ [.add (i+b.slots.length) (i+b.slots.length+1) sink] ∧
      f.choices = b.choices ∧ i ≤ sink ∧ sink < i+b.slots.length ∧
      ∀ v, (∀ j k, b.slots[j]? = some (some k) → v (i+j) = k) → Accept b.gates v →
        v sink = if (b.choices v).length = 1 then 1 else 0 := by
  obtain ⟨b,sink,compiled,base,rfl,lo,hi,_⟩ := builtForm ok
  exact ⟨b,sink,base,rfl,rfl,rfl,lo,hi,fun _ => marker compiled⟩

-- The two forms of a singleton are distinct. A longer path has one
-- encoding only, and it forces both appended private cells to zero.
#guard Id.run do
  let rows : List Edge := [⟨0,0,1⟩,⟨0,1,0⟩,⟨7,0,0⟩]
  let some f := buildForm 2 0 0 rows 0 | return false
  let p : Record.Plan := ⟨1,f.slots,f.gates⟩
  let roundtrip (short : Bool) (xs : List Nat) : Bool := Id.run do
    let some data := f.formInputs short xs | return false
    let some cells := Record.prepare p data | return false
    let v := Record.values cells
    return Record.check p data && f.short v == short && f.choices v == xs
  return roundtrip true [7] && roundtrip false [7] && roundtrip false [0,0] &&
    (f.formInputs true [0,0]).isNone && (f.formInputs true []).isNone

#print axioms form_layout
#print axioms soundForm
#print axioms completeForm_bits
#print axioms local_addressesForm
#print axioms addressesForm
#print axioms limitsForm
#print axioms built_boundsForm

theorem cost_counts (n : Nat) (keys : List Nat) :
    UnitFlow.cost (UnitFlow.rows n keys) =
      ((List.range n).map fun k => keys.count k - 2).sum := by
  have eq : UnitFlow.rows n keys =
      (List.range n).map fun k => (k,UnitFlow.indices keys k) := by
    simp [UnitFlow.rows,Grouped.lookup,UnitFlow.indices]
  simp [eq,UnitFlow.cost,List.map_map,Function.comp_def,UnitFlow.indices_length]

-- A new indicator contributes one internal sum exactly when it joins
-- at least two indicators at the same key.
private theorem cost_single {w j : Nat} (inside : j < w) (xs : List Nat) :
    UnitFlow.cost (UnitFlow.rows w (xs ++ [j])) =
      UnitFlow.cost (UnitFlow.rows w xs) + (if 2 ≤ xs.count j then 1 else 0) := by
  rw [cost_counts,cost_counts]
  suffices ∀ ks : List Nat, ks.Nodup →
      (ks.map fun k => (xs ++ [j]).count k - 2).sum =
        (ks.map fun k => xs.count k - 2).sum +
          (if j ∈ ks ∧ 2 ≤ xs.count j then 1 else 0) by
    simpa [inside] using this (List.range w) List.nodup_range
  intro ks nd
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih rest,List.count_append]
    by_cases eq : k = j
    · subst k
      simp [miss]
      split <;> omega
    · simp [Ne.symm eq,Nat.add_assoc]

-- Both stops lead to the fresh sink. Only the first, from the
-- real target, can increase a bank's scratch cost.
private theorem cost_stops {j : Nat} (inside : j ≤ n) {xs : List Nat} (absent : n ∉ xs) :
    UnitFlow.cost (UnitFlow.rows (n+1) (xs ++ [j,n])) =
      UnitFlow.cost (UnitFlow.rows (n+1) xs) + (if 2 ≤ xs.count j then 1 else 0) := by
  rw [show xs ++ [j,n] = (xs ++ [j]) ++ [n] by simp,
    cost_single (Nat.lt_succ_self n),cost_single (Nat.lt_succ_of_le inside)]
  have few : (xs ++ [j]).count n < 2 := by
    rw [List.count_append,List.count_eq_zero_of_not_mem absent]
    have := List.count_le_length (l:=[j]) (a:=n)
    simpa using Nat.lt_succ_of_le this
  rw [if_neg (Nat.not_le_of_lt few),Nat.add_zero]

private theorem chain_length (ok : chain w base i layers = some c) :
    c.slots.length = (layers.map fun row => w + row.length +
      UnitFlow.cost (UnitFlow.rows w (row.map Edge.src)) +
      UnitFlow.cost (UnitFlow.rows w (row.map Edge.dst))).sum := by
  induction layers generalizing base i c with
  | nil => cases ok; rfl
  | cons row layers ih =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨b,first,tail,more,rfl⟩ := ok
    have total := (UnitFlow.banks first).2.1
    rw [List.length_append,ih more,List.map_cons,List.sum_cons]
    omega

theorem exactLane (ok : buildLane n s t H rows i = some l) :
    l.slots.length = (H+2)*(n+1) + H*(rows.length+2+
      UnitFlow.cost (UnitFlow.rows (n+1) (rows.map Edge.src)) +
      UnitFlow.cost (UnitFlow.rows (n+1) (rows.map Edge.dst))) +
      (if 2 ≤ (rows.map Edge.src).count t then H-1 else 0) := by
  obtain ⟨pos,_,target,valid,c,tape,rfl,_⟩ := lane_ok ok
  have fresh (key : Edge → Nat) (which : key = Edge.src ∨ key = Edge.dst) :
      n ∉ rows.map key := by
    intro hit
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp hit
    rcases which with rfl|rfl
    · exact Nat.ne_of_lt (valid e mem).1 eq
    · exact Nat.ne_of_lt (valid e mem).2.1 eq
  have src := cost_stops (Nat.le_of_lt target) (fresh _ (.inl rfl))
  have dst := cost_stops (Nat.le_refl n) (fresh _ (.inr rfl))
  rw [List.count_eq_zero_of_not_mem (fresh _ (.inr rfl)),if_neg (by decide),Nat.add_zero] at dst
  have terminal (j) (le : j ≤ n) : UnitFlow.cost (UnitFlow.rows (n+1) [j,n]) = 0 := by
    have empty : UnitFlow.cost (UnitFlow.rows (n+1) []) = 0 := by
      simp [cost_counts,List.map_const',List.sum_replicate_nat]
    simpa [empty] using cost_stops le (xs:=[]) (by simp)
  cases H with
  | zero => contradiction
  | succ H =>
    rw [List.length_append,chain_length tape]
    simp only [initial,List.length_map,List.length_range,stages,tailStages,Nat.add_sub_cancel,
      List.map_cons,List.map_append,List.map_replicate,List.sum_cons,List.sum_append_nat,
      List.sum_replicate_nat,List.map_nil,List.sum_nil,List.length_append,List.length_cons,
      List.length_nil,stop,src,dst,terminal _ (Nat.le_of_lt target),terminal n (Nat.le_refl _)]
    split <;> simp only [Nat.succ_mul,Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega

theorem exactForm (ok : buildForm n s t rows 0 = some f) :
    f.slots.length = (n+2)*(n+1) + n*(rows.length+2+
      UnitFlow.cost (UnitFlow.rows (n+1) (rows.map Edge.src)) +
      UnitFlow.cost (UnitFlow.rows (n+1) (rows.map Edge.dst))) +
      (if 2 ≤ (rows.map Edge.src).count t then n-1 else 0) + 2 := by
  obtain ⟨_,_,_,built,rfl,_⟩ := builtForm ok
  obtain ⟨l,hit,rfl⟩ := as_lane built
  simp [form,exactLane hit]

#print axioms exactLane
#print axioms exactForm

theorem lowerLane {n start target H : Nat} {rows : List Edge} {i : Nat} {l : Lane}
    (ok : buildLane n start target H rows i = some l) :
    (H+2)*(n+1) + H*(rows.length + 2 + UnitFlow.cost (UnitFlow.rows (n+1) (rows.map Edge.src)))
      ≤ l.slots.length := by
  simp only [exactLane ok,Nat.mul_add]
  omega

theorem lowerForm {n start target : Nat} {rows : List Edge} {f : FormBlock}
    (ok : buildForm n start target rows 0 = some f) :
    (n+2)*(n+1) + n*(rows.length + 2 + UnitFlow.cost (UnitFlow.rows (n+1) (rows.map Edge.src)))
      + 2 ≤ f.slots.length := by
  simp only [exactForm ok,Nat.mul_add]
  omega

-- Repeating one high-degree row repeats the cost of its internal additions.
theorem form_cost (ok : buildForm n s t rows 0 = some f) (side : Edge → Nat)
    (which : side = Edge.src ∨ side = Edge.dst) (k : Nat) (inside : k < n) :
    (n+2)*(n+1) + n*rows.length + 2*n + n*((rows.map side).count k-2) ≤ 4096 := by
  have bound : (rows.map side).count k - 2 ≤
      UnitFlow.cost (UnitFlow.rows (n+1) (rows.map side)) := by
    rw [cost_counts]
    obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp
      (List.mem_range.mpr (Nat.lt_succ_of_lt inside))
    rw [eq,List.map_append,List.sum_append_nat,List.map_cons,List.sum_cons]
    omega
  have total := (limitsForm ok).1
  rw [exactForm ok] at total
  simp only [Nat.mul_add] at total ⊢
  rw [Nat.mul_comm 2 n]
  have := Nat.mul_le_mul_left n bound
  rcases which with rfl|rfl <;> omega

#print axioms lowerLane
#print axioms lowerForm
#print axioms form_cost

open FlowBound

private theorem chain_slots (ok : chain w base i layers = some c) :
    ∀ x ∈ c.slots, x = none := by
  induction layers generalizing base i c with
  | nil => cases ok; simp
  | cons row layers ih =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨b,first,tail,more,rfl⟩ := ok
    refine List.forall_mem_append.mpr ⟨?_,ih more⟩
    rw [UnitFlow.slots first]
    simp

theorem pinsForm (ok : buildForm n s t rows 0 = some f) :
    ∀ (j k : Nat), f.slots[j]? = some (some k) → k ≤ 1 := by
  obtain ⟨b,sink,hit,_,rfl,_⟩ := builtForm ok
  obtain ⟨_,_,_,c,built,rfl,_⟩ := compiled hit
  intro j k entry
  have mem := List.mem_of_getElem? entry
  simp [form,initial] at mem
  rcases mem with ⟨_,_,eq⟩|slot
  · split at eq <;> omega
  have := chain_slots built _ slot
  contradiction

private theorem chain_simple (ok : chain w base i layers = some c) : Simple c.gates := by
  induction layers generalizing base i c with
  | nil => cases ok; simp [Simple]
  | cons row layers ih =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨b,first,tail,more,rfl⟩ := ok
    exact List.forall_mem_append.mpr ⟨UnitFlow.shape first,ih more⟩

theorem simpleForm (ok : buildForm n s t rows 0 = some f) : Simple f.gates := by
  obtain ⟨b,sink,hit,_,rfl,_⟩ := builtForm ok
  obtain ⟨_,_,_,c,built,rfl,_⟩ := compiled hit
  exact List.forall_mem_append.mpr ⟨chain_simple built,by simp [simple]⟩

variable {h r : Nat → Nat} {free : Nat → Prop} {D B : Nat}

-- Every optional layer can append at most two new indicator cells to
-- any one row. Include the terminal layer even on very short paths.
private theorem stage_degree (side : Edge → Nat) (fan : ∀ k, (rows.map side).count k + 2 ≤ 2^D) :
    ∀ layer ∈ stages n t rows H, ∀ k, (layer.map side).count k ≤ 2^D := by
  intro layer mem k
  let padding := [stop n t,stop n n]
  have bound : (padding.map side).count k ≤ 2 := by
    have small := List.count_le_length (a:=k) (l:=padding.map side)
    simpa [padding] using small
  unfold padding at bound
  have room := fan k
  simp only [stages,tailStages,List.mem_cons,List.mem_append,List.mem_replicate,
    List.not_mem_nil,or_false] at mem
  rcases mem with rfl|⟨_,rfl⟩|rfl
  · omega
  · rw [List.map_append,List.count_append]
    omega
  · omega

-- The next state starts at the beginning of this layer. Its remaining
-- private cells need the same bound but are not inputs to the next one.
private theorem chain_span (built : chain w base i layers = some c)
    (closed : Closed c.gates h free)
    (prior : Span h base (base+w) B)
    (room : ∀ j, i ≤ j → j < i+c.slots.length → free j)
    (degree : ∀ layer ∈ layers, ∀ k, (layer.map Edge.dst).count k ≤ 2^D) :
    Span h i (i+c.slots.length) (B+layers.length*D) := by
  induction layers generalizing base i c B with
  | nil => cases built; simp [Span]; omega
  | cons row layers ih =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at built
    obtain ⟨b,first,tail,more,rfl⟩ := built
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp degree
    simp only [List.length_append] at room ⊢
    have short := UnitFlow.minimum first
    have front := UnitFlow.honest first (closed.mono (List.subset_append_left _ _)) prior
      (fun j lo hi => room j lo (by omega)) here
    have next : Span h i (i+w) (B+D) := fun j lo hi => front j lo (by omega)
    have last := ih more (closed.mono (List.subset_append_right _ _)) next
      (fun j lo hi => room j (by omega) (by omega)) later
    intro j lo hi
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    by_cases early : j < i+b.slots.length
    · have := front j lo early
      omega
    · have := last j (by omega) (by omega)
      omega

-- After each state vector there is a private region containing edge
-- indicators and sums. The next layer never touches that region.
private theorem chain_gap (built : chain w base i layers = some c) :
    ∀ g ∈ c.gates, ∀ j ∈ g.reads, j < base+w ∨ i ≤ j := by
  cases layers with
  | nil => cases built; simp
  | cons row layers =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at built
    obtain ⟨b,first,tail,more,rfl⟩ := built
    intro g mem j read
    rcases List.mem_append.mp mem with here|later
    · exact (UnitFlow.regions first g here j read).imp And.right And.left
    exact .inr (chain_addresses more (Nat.le_add_right ..) g later j read).1

private theorem split_origin {row : List Edge} {b : Record.Plan} {tail : Chain}
    {x y sink : Nat} (first : UnitFlow.build w row base i = some b)
    (more : chain w i (i+b.slots.length) layers = some tail)
    (marker : sink < i+w ∨ i+b.slots.length ≤ sink ∧ sink < i+b.slots.length+w)
    (source : Origin (b.gates ++ tail.gates ++ [.add x y sink]) h r
      (i+w) (i+(b.slots.length+tail.slots.length))) :
    Origin b.gates h r (i+w) (i+b.slots.length) ∧
    Origin (tail.gates ++ [.add x y sink]) h r (i+b.slots.length+w)
      (i+b.slots.length+tail.slots.length) := by
  have front : Origin b.gates h r (i+w) (i+b.slots.length) := by
    intro j lo hi
    apply (source j lo (by omega)).imp_right
    rintro ⟨u,v,mem,hu,hv,ok⟩
    refine ⟨u,v,?_,hu,hv,ok⟩
    rcases List.mem_append.mp mem with both|shape
    · rcases List.mem_append.mp both with here|later
      · exact here
      have gap := chain_gap more _ later j (by simp [Gate.reads])
      omega
    have eq := List.mem_singleton.mp shape
    cases eq
    omega
  have rest : Origin (tail.gates ++ [.add x y sink]) h r
      (i+b.slots.length+w) (i+b.slots.length+tail.slots.length) := by
    intro j lo hi
    apply (source j (by omega) (by omega)).imp_right
    rintro ⟨u,v,mem,hu,hv,ok⟩
    refine ⟨u,v,?_,hu,hv,ok⟩
    rcases List.mem_append.mp mem with both|shape
    · rcases List.mem_append.mp both with here|later
      · have := UnitFlow.local_addresses first _ here j (by simp [Gate.reads])
        omega
      exact List.mem_append_left _ later
    exact List.mem_append_right _ shape
  exact ⟨front,rest⟩

-- A per-layer depth lets the terminal layer pay just for its two stops.
-- The replay estimate uses the same inductive input as the honest bound.
private theorem chain_joint (built : chain w base i layers = some c)
    (closed : Closed c.gates h free) (prior : Span h base (base+w) B)
    (room : ∀ j, i ≤ j → j < i+c.slots.length → free j)
    (depth : List Edge → Nat)
    (degree : ∀ layer ∈ layers, ∀ k,
      (layer.map Edge.src).count k ≤ 2^(depth layer) ∧
      (layer.map Edge.dst).count k ≤ 2^(depth layer)) :
    let cap := B + (layers.map depth).sum
    Span h i (i+c.slots.length) cap ∧
      ∀ {x y sink r}, (sink < i+w ∨ (c.next ≤ sink ∧ sink < c.next+w)) →
        Origin (c.gates ++ [.add x y sink]) h r (i+w) (i+c.slots.length) →
        Driven c.gates r (cap+7) := by
  induction layers generalizing base i c B with
  | nil =>
    cases built
    exact ⟨by simp [Span]; omega,by simp [Driven]⟩
  | cons row layers ih =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at built
    obtain ⟨b,first,tail,more,rfl⟩ := built
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp degree
    simp only [List.length_append,List.map_cons,List.sum_cons] at room ⊢
    have short := UnitFlow.minimum first
    have left := closed.mono (List.subset_append_left b.gates tail.gates)
    have fresh : ∀ j, i ≤ j → j < i+b.slots.length → free j :=
      fun j lo hi => room j lo (by omega)
    have front := UnitFlow.honest first left prior fresh (fun k => (here k).2)
    have next : Span h i (i+w) (B+depth row) := fun j lo hi => front j lo (by omega)
    obtain ⟨span,drive⟩ := ih more (closed.mono (List.subset_append_right ..)) next
      (fun j lo hi => room j (by omega) (by omega)) later
    constructor
    · intro j lo hi
      by_cases early : j < i+b.slots.length
      · have := front j lo early; omega
      · have := span j (by omega) (by omega); omega
    · intro x y sink r marker source
      obtain ⟨head,rest⟩ := split_origin first more marker source
      have ready := UnitFlow.joint first left prior fresh head
        (fun k => (here k).1) (fun k => (here k).2)
      have after := drive (.inl (by omega)) rest
      intro u v z hit ne neq
      rcases List.mem_append.mp hit with l|r
      · exact Nat.le_trans (ready u v z l ne neq) (by omega)
      · exact Nat.le_trans (after u v z r ne neq) (by omega)

private theorem chain_driven (built : chain w base i layers = some c)
    {x y sink : Nat} (marker : sink < i+w ∨ (c.next ≤ sink ∧ sink < c.next+w))
    (small : Span h i (i+c.slots.length) B)
    (source : Origin (c.gates ++ [.add x y sink]) h r (i+w) (i+c.slots.length))
    (outgoing : ∀ layer ∈ layers, ∀ k, (layer.map Edge.src).count k ≤ 2^D)
    (incoming : ∀ layer ∈ layers, ∀ k, (layer.map Edge.dst).count k ≤ 2^D) :
    Driven c.gates r (B+7+D) := by
  induction layers generalizing base i c with
  | nil => cases built; simp [Driven]
  | cons row layers ih =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at built
    obtain ⟨b,first,tail,more,rfl⟩ := built
    obtain ⟨src,left⟩ := List.forall_mem_cons.mp outgoing
    obtain ⟨dst,right⟩ := List.forall_mem_cons.mp incoming
    simp only [List.length_append] at small source
    change sink < i+w ∨ i+b.slots.length ≤ sink ∧ sink < i+b.slots.length+w at marker
    obtain ⟨front,rest⟩ := split_origin first more marker source
    have firstBound := UnitFlow.driven first (fun j lo hi => small j lo (by omega))
      front src dst
    have next := ih more (.inl (by omega)) (fun j lo hi => small j (by omega) (by omega))
      rest left right
    intro u v z mem
    exact (List.mem_append.mp mem).elim (firstBound u v z) (next u v z)

-- The final addition targets the second state vector, never an edge
-- indicator or internal sum. Its two inputs have no defining gate.
private theorem form_drive {sink : Nat} (base : build n s t rows 0 = some b)
    (inside : sink < 0+b.slots.length) (depth : 1 ≤ D)
    (small : Span h 0 (form b (0+b.slots.length) sink).slots.length B)
    (source : Origin (form b (0+b.slots.length) sink).gates h r 0
      (form b (0+b.slots.length) sink).slots.length)
    (core : Driven b.gates r (B+7+D)) :
    Driven (form b (0+b.slots.length) sink).gates r (B+7+D) := by
  have fresh : ∀ j, b.slots.length ≤ j → j < b.slots.length+2 → r j ≤ B+7 := by
    intro j lo hi
    have room : j < (b.slots ++ [none,none]).length := by simpa using hi
    rcases source j (by omega) room with short|⟨x,y,gate,_⟩
    · exact Nat.le_trans short (Nat.add_le_add_right (small j (by omega) room) 7)
    rcases List.mem_append.mp gate with prior|last
    · have := (local_addresses base _ prior j (by simp [Gate.reads])).2
      omega
    have eq := List.mem_singleton.mp last
    cases eq
    omega
  intro x y z gate
  rcases List.mem_append.mp gate with prior|last
  · exact core x y z prior
  · have eq := List.mem_singleton.mp last
    cases eq
    intro _ _
    have left := fresh b.slots.length (by omega) (by omega)
    have right := fresh (b.slots.length+1) (by omega) (by omega)
    simp only [Nat.zero_add]
    omega

theorem drivenForm (built : buildForm n s t rows 0 = some f)
    (depth : 1 ≤ D)
    (outgoing : ∀ k, (rows.map Edge.src).count k + 2 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k + 2 ≤ 2^D)
    (small : Span h 0 f.slots.length B)
    (source : Origin f.gates h r 0 f.slots.length) :
    Driven f.gates r (B+7+D) := by
  obtain ⟨b,sink,hit,base,rfl,_,inside,_⟩ := builtForm built
  apply form_drive base inside depth small source
  obtain ⟨_,_,_,c,tape,rfl,_,_,eq⟩ := compiled hit
  simp only [form,List.length_append,List.length_map,List.length_cons,List.length_nil,
    Nat.zero_add] at small source
  have ready := chain_driven tape (x:=(initial n s).length+c.slots.length)
    (y:=(initial n s).length+c.slots.length+1) (sink:=sink) (B:=B) (h:=h) (r:=r)
    (.inr ⟨by omega,by omega⟩)
    (fun j _ hi => small j (by omega) (by omega))
    (fun j _ hi => source j (by omega) (by omega))
    (stage_degree Edge.src outgoing) (stage_degree Edge.dst incoming)
  exact ready

#print axioms pinsForm
#print axioms simpleForm
#print axioms drivenForm

theorem addressesLane (built : buildLane n s t H rows i = some l) :
    ∀ g ∈ l.gates, ∀ j ∈ g.reads, i ≤ j ∧ j < i+l.slots.length := by
  obtain ⟨_,_,_,_,_,compiled,rfl,_⟩ := lane_ok built
  simpa [Nat.add_assoc] using chain_addresses compiled (Nat.le_add_right ..)

theorem boundsLane (built : buildLane n s t H rows i = some l) :
    i ≤ l.sink ∧ l.sink < i+l.slots.length := by
  obtain ⟨_,_,_,_,_,_,_,_,bounds⟩ := lane_ok built
  exact bounds

theorem limitsLane (built : buildLane n s t H rows i = some l) :
    i+l.slots.length ≤ 4096 ∧ l.gates.length ≤ 16384 := by
  obtain ⟨_,_,_,_,_,_,_,lim,_⟩ := lane_ok built
  exact lim

theorem Path.mem (p : Path rows s xs t) (j : Nat) (mem : j ∈ xs) :
    ∃ e ∈ rows, e.label = j := by
  induction p with
  | nil => contradiction
  | cons hit _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,hit,rfl⟩
    exact ih later

theorem labels_valid (built : buildLane n s t H rows i = some l)
    (fixed : ∀ j k, l.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept l.gates v) (j : Nat) (mem : j ∈ l.choices v) :
    ∃ e ∈ rows, e.label = j :=
  (soundLane built fixed ok).1.mem j mem

-- Keep the occurrence index even for repeated action names. Only the
-- real edge prefix of the layer is indexed, so zero remains a legal label.
private theorem indicators_eq (real : k < H) {starts : List Nat} {offset : Nat}
    (atK : starts[k]? = some offset) (rows : List Edge) (label : Nat) :
    indicators rows H starts k label =
      (UnitFlow.indices (rows.map Edge.label) label).map (offset + ·) := by
  simp [indicators,real,atK,Grouped.lookup,UnitFlow.indices,Function.comp_def]

private theorem stage_at (t n : Nat) (rows : List Edge) (real : k < H) :
    ∃ rest, (stages n t rows H)[k]? = some (rows ++ rest) ∧ ∀ e ∈ rest, e.dst = n := by
  cases k with
  | zero => exact ⟨[],by simp [stages],by simp⟩
  | succ k =>
    refine ⟨[stop n t,stop n n],?_,by simp [stop]⟩
    simp only [stages,tailStages,List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_replicate,if_pos (by omega)]

private theorem index_hit (mem : e ∈ es) : es[es.idxOf e]? = some e := by
  induction es with
  | nil => contradiction
  | cons a es step =>
    by_cases same : a = e
    · simp [same]
    · simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr same,
        step ((List.mem_cons.mp mem).resolve_left (Ne.symm same))]

-- Every offset points to the full one-hot vector for that layer.
private theorem chain_at {row : List Edge}
    (built : chain w base i layers = some c) (atK : layers[k]? = some row) :
    ∃ offset, c.bases[k]? = some offset ∧ i ≤ offset ∧ offset+row.length ≤ i+c.slots.length ∧
      ∀ v s, Hot v base w s → Accept c.gates v →
        ∃ j e, (c.trace v)[k]? = some e ∧ row[j]? = some e ∧ Hot v offset row.length j := by
  induction layers generalizing k base i c with
  | nil => simp at atK
  | cons head layers ih =>
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at built
    obtain ⟨b,first,tail,more,rfl⟩ := built
    cases k with
    | zero =>
      cases Option.some.inj atK
      refine ⟨i+w,rfl,Nat.le_add_right ..,?_,?_⟩
      · have width := (UnitFlow.banks first).2.1
        simp only [List.length_append]
        omega
      intro v s prior pass
      obtain ⟨mem,_,_,set,_⟩ := UnitFlow.canonical first prior ((independent v).mp pass).1
      exact ⟨_,_,rfl,index_hit mem,set⟩
    | succ k =>
      obtain ⟨offset,hit,lo,hi,act⟩ := ih more (by simpa using atK : layers[k]? = some row)
      refine ⟨offset,hit,by omega,by simp only [List.length_append]; omega,?_⟩
      intro v s prior pass
      obtain ⟨front,last⟩ := (independent v).mp pass
      exact act v _ (UnitFlow.canonical first prior front).2.2.1 last

theorem bank_length_eq (built : buildLane n s t H rows i = some l) (hit : k < H) (label : Nat) :
    (l.bank k label).length = (rows.map Edge.label).count label := by
  obtain ⟨_,_,_,_,c,compiled,rfl,_⟩ := lane_ok built
  obtain ⟨_,atK,_⟩ := stage_at t n rows hit
  obtain ⟨_,offset,_⟩ := chain_at compiled atK
  simp [indicators_eq hit offset,UnitFlow.indices_length]

theorem bank_length (built : buildLane n s t H rows i = some l) (k label : Nat) :
    (l.bank k label).length ≤ (rows.map Edge.label).count label := by
  by_cases hit : k < H
  · exact Nat.le_of_eq (bank_length_eq built hit label)
  obtain ⟨_,_,_,_,c,compiled,rfl,_⟩ := lane_ok built
  simp [indicators,hit]

theorem regionsLane (built : buildLane n s t H rows i = some l) (k label : Nat) :
    ∀ j ∈ l.bank k label, i ≤ j ∧ j < i+l.slots.length := by
  obtain ⟨_,_,_,_,c,compiled,rfl,_⟩ := lane_ok built
  by_cases hit : k < H
  · obtain ⟨_,atK,_⟩ := stage_at t n rows hit
    obtain ⟨_,offset,lo,hi,_⟩ := chain_at compiled atK
    simp only [indicators_eq hit offset,List.forall_mem_map,List.length_append,List.length_map]
    intro j mem
    have pos := (List.getElem?_eq_some_iff.mp (UnitFlow.member.mp mem)).choose
    rw [List.length_map] at pos
    rw [List.length_append] at hi
    omega
  simp [indicators,hit]

-- Removing the padding suffix does not renumber real actions.
private theorem trace_position (tr : Trace layers s es)
    (absorbs : ∀ row ∈ layers, ∀ x ∈ row, x.src = n → x.dst = n) :
    (s = n → labels n es = []) ∧ ∀ (k : Nat) (e : Edge), es[k]? = some e →
      (labels n es)[k]? = if e.dst = n then none else some e.label := by
  induction tr with
  | nil => simp [labels]
  | @cons row layers e es mem _ ih =>
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp absorbs
    obtain ⟨empty,positions⟩ := ih later
    constructor
    · intro start
      have stop := here e mem start
      have done := empty stop
      simpa [labels,stop] using done
    intro k x hit
    by_cases stop : e.dst = n
    · have none : labels n (e :: es) = [] := by
        simpa [labels,stop] using empty stop
      rw [none]
      cases k with
      | zero => cases Option.some.inj hit; simp [stop]
      | succ k => simpa [empty stop] using positions k x hit
    · have first : labels n (e :: es) = e.label :: labels n es := by simp [labels,stop]
      rw [first]
      cases k with
      | zero => cases Option.some.inj hit; simp [stop]
      | succ k => exact positions k x hit

private theorem stage_absorbs (valid : Valid n rows next) :
    ∀ row ∈ stages n t rows H, ∀ x ∈ row, x.src = n → x.dst = n := by
  have real (x : Edge) (mem : x ∈ rows) (atSink : x.src = n) : x.dst = n :=
    False.elim (Nat.ne_of_lt (valid x mem).1 atSink)
  simp only [stages,tailStages,List.mem_cons,List.mem_append,List.mem_replicate,
    List.not_mem_nil,or_false]
  rintro _ (rfl|⟨_,rfl⟩|rfl)
  · exact real
  · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (hx|rfl|rfl) <;> first | exact real x hx | simp [stop]
  · simp [stop]

private theorem select_real {rest : List Edge} {j offset : Nat}
    (valid : Valid n rows next) (pads : ∀ x ∈ rest, x.dst = n)
    (atJ : (rows ++ rest)[j]? = some e)
    (hot : Hot v offset (rows ++ rest).length j) (label : Nat) :
    (((UnitFlow.indices (rows.map Edge.label) label).map (offset + ·)).map v).sum =
      if (if e.dst = n then none else some e.label) = some label then 1 else 0 := by
  let ids := UnitFlow.indices (rows.map Edge.label) label
  have bits : (ids.map (offset + ·)).map v = ids.map (UnitFlow.bit j) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a mem
    have pos := (List.getElem?_eq_some_iff.mp (UnitFlow.member.mp mem)).choose
    rw [List.length_map] at pos
    exact hot.2 a (by simp; omega)
  rw [bits,UnitFlow.bit_sum _ (UnitFlow.distinct ..)]
  simp only [UnitFlow.member,List.getElem?_map]
  by_cases inside : j < rows.length
  · rw [List.getElem?_append_left inside] at atJ
    have real := Nat.ne_of_lt (valid e (List.mem_of_getElem? atJ)).2.1
    simp [atJ,real]
  · rw [List.getElem?_append_right (by omega)] at atJ
    have stop := pads e (List.mem_of_getElem? atJ)
    simp [stop,List.getElem?_eq_none (by omega : rows.length ≤ j)]

-- Summing indicators by action reads the choice independently of
-- the current state. After stopping all these sums are zero.
theorem bank_sum (built : buildLane n s t H rows i = some l)
    (fixed : ∀ j k, l.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept l.gates v) (k : Nat) (hit : k < H) (label : Nat) :
    ((l.bank k label).map v).sum = if (l.choices v)[k]? = some label then 1 else 0 := by
  obtain ⟨_,start,_,valid,c,compiled,rfl,_⟩ := lane_ok built
  have hot := initial_hot start (PermutationTape.split_fixed fixed).1
  obtain ⟨rest,atK,pads⟩ := stage_at t n rows hit
  obtain ⟨_,offset,_,_,pick⟩ := chain_at compiled atK
  obtain ⟨j,e,chosen,atJ,one⟩ := pick v _ hot ok
  have atEdge := (trace_position (chain_read compiled hot ok).1
    (stage_absorbs valid)).2 k e chosen
  simp only [indicators_eq hit offset,atEdge]
  exact select_real valid pads atJ one label

#print axioms soundLane
#print axioms completeLane_bits
#print axioms markerLane
#print axioms addressesLane
#print axioms regionsLane
#print axioms bank_length
#print axioms bank_sum
#print axioms labels_valid

theorem pinsLane (built : buildLane n s t H rows i = some l) :
    ∀ (j k : Nat), l.slots[j]? = some (some k) → k ≤ 1 := by
  obtain ⟨_,_,_,_,_,tape,rfl,_⟩ := lane_ok built
  intro j k entry
  have mem := List.mem_of_getElem? entry
  simp [initial] at mem
  rcases mem with ⟨_,_,eq⟩|slot
  · split at eq <;> omega
  have := chain_slots tape _ slot
  contradiction

theorem simpleLane (built : buildLane n s t H rows i = some l) : Simple l.gates := by
  obtain ⟨_,_,_,_,_,tape,rfl,_⟩ := lane_ok built
  exact chain_simple tape

-- The two padding edges have different sources and the same destination.
-- Their destination is absent from the real edges.
private theorem outgoing_degree (target : t < n)
    (fan : ∀ k, (rows.map Edge.src).count k + 1 ≤ 2^D) :
    ∀ layer ∈ stages n t rows H, ∀ k, (layer.map Edge.src).count k ≤ 2^D := by
  intro layer mem k
  have pad : ([stop n t,stop n n].map Edge.src).count k ≤ 1 := by
    simp [stop,List.count_cons,beq_iff_eq]
    split <;> split <;> omega
  have room := fan k
  simp only [stages,tailStages,List.mem_cons,List.mem_append,List.mem_replicate,
    List.not_mem_nil,or_false] at mem
  rcases mem with rfl|⟨_,rfl⟩|rfl
  · omega
  · rw [List.map_append,List.count_append]; omega
  · omega

private theorem incoming_degree (valid : Valid n rows next) (depth : 1 ≤ D)
    (fan : ∀ k, (rows.map Edge.dst).count k ≤ 2^D) :
    ∀ layer ∈ stages n t rows H, ∀ k, (layer.map Edge.dst).count k ≤ 2^D := by
  intro layer mem k
  have fresh : (rows.map Edge.dst).count n = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro hit
    obtain ⟨e,h,eq⟩ := List.mem_map.mp hit
    exact Nat.ne_of_lt (valid e h).2.1 eq
  have two : 2 ≤ 2^D := Nat.pow_le_pow_right (by decide : 2 > 0) depth
  have pad : ([stop n t,stop n n].map Edge.dst).count k = if n = k then 2 else 0 := by
    by_cases eq : n = k <;> simp [stop,eq]
  have room := fan k
  simp only [stages,tailStages,List.mem_cons,List.mem_append,List.mem_replicate,
    List.not_mem_nil,or_false] at mem
  rcases mem with rfl|⟨_,rfl⟩|rfl
  · exact room
  · rw [List.map_append,List.count_append,pad]
    split
    · subst k; omega
    · omega
  · rw [pad]; split <;> omega

theorem form_rows (ok : buildForm n s t rows 0 = some f) :
    0 < n ∧ 0 < rows.length ∧ ∀ e ∈ rows, e.src < n ∧ e.dst < n := by
  obtain ⟨_,_,_,built,_⟩ := builtForm ok
  obtain ⟨pos,_,valid,_⟩ := built_ok built
  refine ⟨by omega,List.length_pos_iff.mpr ?_,fun e mem =>
    ⟨(valid e mem).1,(valid e mem).2.1⟩⟩
  obtain ⟨_,hit,_⟩ := as_lane built
  rintro rfl
  simp [buildLane,guard,Option.bind_eq_some_iff] at hit

#print axioms form_rows

theorem jointForm (built : buildForm n s t rows 0 = some f)
    (depth : 1 ≤ D)
    (outgoing : ∀ k, (rows.map Edge.src).count k + 1 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k ≤ 2^D)
    (closed : Closed f.gates h free)
    (fixed : ∀ (j k : Nat), f.slots[j]? = some (some k) → h j ≤ 1)
    (room : ∀ (j : Nat), f.slots[j]? = some none → free j) :
    Span h 0 f.slots.length (1+n*D+1) ∧
      ∀ r, Origin f.gates h r 0 f.slots.length → Driven f.gates r (1+n*D+1+7+1) := by
  obtain ⟨b,sink,hit,base,rfl,_,inside,_⟩ := builtForm built
  obtain ⟨start,target,valid,c,tape,rfl,_,_,sinkEq⟩ := compiled hit
  let init := (initial n s).map some
  have len : init.length = n+1 := by simp [init,initial]
  have input : Span h 0 (0+(n+1)) 1 := by
    intro j _ small
    have bound : j < (initial n s).length := by simp [initial]; omega
    apply fixed j ((initial n s)[j])
    change (init ++ c.slots ++ [none,none])[j]? = _
    rw [List.append_assoc,List.getElem?_append_left (by omega)]
    unfold init
    rw [List.getElem?_map,List.getElem?_eq_getElem bound]
    rfl
  have width : (initial n s).length = n+1 := by simp [initial]
  have fresh : ∀ j, n+1 ≤ j → j < n+1+c.slots.length+2 → free j := by
    intro j lo hi
    apply room
    change (init ++ c.slots ++ [none,none])[j]? = _
    rw [List.append_assoc,List.getElem?_append_right (by omega),len]
    by_cases sub : j-(n+1) < c.slots.length
    · rw [List.getElem?_append_left sub,List.getElem?_eq_getElem sub]
      exact congrArg some (chain_slots tape _ (List.getElem_mem sub))
    rw [List.getElem?_append_right (by omega)]
    have : j-(n+1)-c.slots.length = 0 ∨ j-(n+1)-c.slots.length = 1 := by omega
    rcases this with a|a <;> rw [a] <;> rfl
  rw [width] at tape
  let charge (layer : List Edge) := if layer.length ≤ 2 then 1 else D
  have cost : ((stages n t rows n).map charge).sum ≤ n*D+1 := by
    have le (layer) : charge layer ≤ D := by unfold charge; split <;> omega
    let pad := [stop n t,stop n n]
    have last : charge pad = 1 := by simp [charge,pad]
    have tail := Nat.mul_le_mul_left (n-1) (le (rows ++ pad))
    have total := Nat.succ_mul (n-1) D
    rw [show (n-1).succ = n by omega] at total
    change ((rows :: (List.replicate (n-1) (rows ++ pad) ++ [pad])).map charge).sum ≤ _
    simp only [List.map_cons,List.map_append,List.map_replicate,List.sum_cons,
      List.sum_append_nat,List.sum_replicate_nat,List.map_nil,List.sum_nil,last]
    have := le rows
    omega
  have degree : ∀ layer ∈ stages n t rows n, ∀ k,
      (layer.map Edge.src).count k ≤ 2^(charge layer) ∧
      (layer.map Edge.dst).count k ≤ 2^(charge layer) := by
    intro layer mem k
    unfold charge
    split
    · constructor <;> exact Nat.le_trans List.count_le_length (by rw [List.length_map]; omega)
    exact ⟨outgoing_degree target outgoing layer mem k,incoming_degree valid depth incoming layer mem k⟩
  obtain ⟨cells,drive⟩ := chain_joint tape (closed.mono (List.subset_append_left ..)) input
    (fun j lo hi => fresh j (by omega) (by omega)) charge degree
  simp only [List.length_append,List.length_map,width,Nat.zero_add] at inside
  have prior : ∀ j, j < n+1+c.slots.length → h j ≤ 1+n*D+1 := by
    intro j small
    by_cases initial : j < n+1
    · exact Nat.le_trans (input j (by omega) (by omega)) (by omega)
    exact Nat.le_trans (cells j (by omega) (by omega)) (by omega)
  have gate : Gate.add (n+1+c.slots.length) (n+1+c.slots.length+1) sink ∈
      c.gates ++ [.add (n+1+c.slots.length) (n+1+c.slots.length+1) sink] := by simp
  have span : Span h 0 (n+1+c.slots.length+2) (1+n*D+1) := by
    simp only [form,List.length_append,List.length_map,width,Nat.zero_add] at closed
    intro j _ hi
    have marker := prior sink inside
    rcases Nat.lt_or_ge j (n+1+c.slots.length) with low|high
    · exact prior j low
    have left := closed.addL _ _ _ gate (fresh _ (by omega) (by omega))
    have right := closed.addR _ _ _ gate (fresh _ (by omega) (by omega))
    rcases (show j = n+1+c.slots.length ∨ j = n+1+c.slots.length+1 by omega) with rfl|rfl <;> omega
  have finish : ∀ {b : Block}, b.slots.length = n+1+c.slots.length →
      Span h 0 (form b (0+b.slots.length) sink).slots.length (1+n*D+1) := by
    intro b len
    simpa [form,len] using span
  have lengthEq : (init ++ c.slots).length = n+1+c.slots.length := by simp [len]
  refine ⟨finish lengthEq,fun r origin => ?_⟩
  apply form_drive base (by simpa [width] using inside) (Nat.le_refl 1) (finish lengthEq) origin
  simp only [form,List.length_append,List.length_map,width,Nat.zero_add,List.length_cons,
    List.length_nil] at origin
  have replay := drive (x:=n+1+c.slots.length) (y:=n+1+c.slots.length+1)
    (sink:=sink) (r:=r) (.inr ⟨by omega,by omega⟩)
    (fun j lo hi => origin j (by omega) (by omega))
  intro x y z hit ne neq
  exact Nat.le_trans (replay x y z hit ne neq) (by omega)

theorem spanForm (built : buildForm n s t rows 0 = some f)
    (_depth : 1 ≤ D)
    (_outgoing : ∀ k, (rows.map Edge.src).count k + 2 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k + 2 ≤ 2^D)
    (closed : Closed f.gates h free)
    (fixed : ∀ (j k : Nat), f.slots[j]? = some (some k) → h j ≤ 1)
    (room : ∀ (j : Nat), f.slots[j]? = some none → free j) :
    Span h 0 f.slots.length (1+(n+1)*D) := by
  have span := (jointForm built _depth
    (fun k => by have := _outgoing k; omega)
    (fun k => by have := incoming k; omega) closed fixed room).1
  intro j lo hi
  have := span j lo hi
  rw [Nat.succ_mul]
  omega

#print axioms jointForm
#print axioms spanForm

theorem spanLane (built : buildLane n s t H rows i = some l)
    (depth : 1 ≤ D)
    (_outgoing : ∀ k, (rows.map Edge.src).count k + 1 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k ≤ 2^D)
    (closed : Closed l.gates h free)
    (fixed : ∀ j k, l.slots[j]? = some (some k) → h (i+j) ≤ 1)
    (room : ∀ j, l.slots[j]? = some none → free (i+j)) :
    Span h i (i+l.slots.length) (1+(H+1)*D) := by
  obtain ⟨pos,_,_,valid,c,tape,rfl,_⟩ := lane_ok built
  let init := (initial n s).map some
  have len : init.length = n+1 := by simp [init,initial]
  have width : (initial n s).length = n+1 := by simp [initial]
  have prior : Span h i (i+(n+1)) 1 := by
    intro j lo hi
    rw [← Nat.add_sub_of_le lo]
    apply fixed (j-i) ((initial n s)[j-i])
    change (init ++ c.slots)[j-i]? = _
    rw [List.getElem?_append_left (by omega)]
    unfold init
    rw [List.getElem?_map,List.getElem?_eq_getElem (by omega : j-i < (initial n s).length)]
    rfl
  have fresh : ∀ j, i+(n+1) ≤ j → j < i+(n+1)+c.slots.length → free j := by
    intro j lo hi
    rw [← Nat.add_sub_of_le (by omega : i ≤ j)]
    apply room
    change (init ++ c.slots)[j-i]? = _
    rw [List.getElem?_append_right (by omega),len,
      List.getElem?_eq_getElem (by omega : j-i-(n+1) < c.slots.length)]
    exact congrArg some (chain_slots tape _ (List.getElem_mem _))
  rw [width] at tape
  have small := chain_span tape closed prior fresh (incoming_degree valid depth incoming)
  rw [show (stages n t rows H).length = H+1 by simp [stages,tailStages]; omega] at small
  simp only [List.length_append,List.length_map,width]
  intro j lo hi
  by_cases early : j < i+(n+1)
  · exact Nat.le_trans (prior j lo early) (Nat.le_add_right ..)
  exact small j (by omega) (by omega)

theorem drivenLaneWith {x y : Nat} (built : buildLane n s t H rows i = some l)
    (depth : 1 ≤ D)
    (outgoing : ∀ k, (rows.map Edge.src).count k + 1 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k ≤ 2^D)
    (small : Span h i (i+l.slots.length) B)
    (source : Origin (l.gates ++ [.add x y l.sink]) h r i (i+l.slots.length)) :
    Driven l.gates r (B+7+D) := by
  obtain ⟨_,_,target,valid,c,tape,rfl,_⟩ := lane_ok built
  simp only [List.length_append,List.length_map,← Nat.add_assoc] at small source
  exact chain_driven tape (.inr ⟨by omega,by omega⟩)
    (fun j lo hi => small j (by omega) hi)
    (fun j lo hi => source j (by omega) hi)
    (outgoing_degree target outgoing) (incoming_degree valid depth incoming)

theorem drivenLane (built : buildLane n s t H rows i = some l)
    (depth : 1 ≤ D)
    (outgoing : ∀ k, (rows.map Edge.src).count k + 1 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k ≤ 2^D)
    (small : Span h i (i+l.slots.length) B)
    (source : Origin l.gates h r i (i+l.slots.length)) :
    Driven l.gates r (B+7+D) := by
  refine drivenLaneWith (x:=0) (y:=0) built depth outgoing incoming small ?_
  intro j lo hi
  apply (source j lo hi).imp_right
  rintro ⟨u,v,mem,rest⟩
  exact ⟨u,v,List.mem_append_left _ mem,rest⟩

#print axioms simpleLane
#print axioms pinsLane
#print axioms spanLane
#print axioms drivenLaneWith
#print axioms drivenLane

-- Three moves labeled zero on two states need a horizon
-- independent of the state count. The forced stop has no label mass.
#guard Id.run do
  let rows : List Edge := [⟨0,0,1⟩,⟨0,1,0⟩,⟨1,1,1⟩]
  let some lane := buildLane 2 0 1 4 rows 0 | return false
  let p : Record.Plan := ⟨1,lane.slots,lane.gates⟩
  let some data := lane.inputs [0,0,0] | return false
  let some cells := Record.prepare p data | return false
  let v := Record.values cells
  let values := fun label => (List.range 4).map fun k => ((lane.bank k label).map v).sum
  return Record.check p data && lane.choices v == [0,0,0] && v lane.sink == 0 &&
    values 0 == [1,1,1,0] && values 1 == [0,0,0,0] &&
    (lane.inputs [0,0,0,0,0]).isNone && (buildLane 2 0 1 0 rows 0).isNone

#print axioms limitsLane
#print axioms boundsLane
#print axioms rank_read
#print axioms rank_write
end No.PathTape
