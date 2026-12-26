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
-- trace has exactly n+1 edges. No method label is reserved for padding.
private def stages (n target : Nat) (rows : List Edge) :=
  rows :: tailStages n target rows (n-1)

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
    (xs : List Nat) : Option (List Nat) := do
  guard (xs ≠ [] ∧ xs.length ≤ n)
  let es ← follow next target start xs
  let padded := es ++ stop n target :: List.replicate (n-xs.length) (stop n n)
  return words (n+1) (stages n target rows) padded

private structure Chain where
  slots : Slots
  gates : List Gate
  trace : Values → List Edge
  next : Nat  -- First cell of the second layer, when present.

private def chain (width input i : Nat) : List (List Edge) → Option Chain
  | [] => some ⟨[],[],fun _ => [],i⟩
  | row :: rows => do
    let b ← UnitFlow.build width row input i
    let tail ← chain width i (i+b.slots.length) rows
    return ⟨b.slots ++ tail.slots,b.gates ++ tail.gates,
      fun v => UnitFlow.decode width row v i :: tail.trace v,i+b.slots.length⟩

private def initial (n start : Nat) :=
  (List.range (n+1)).map fun k => if k = start then 1 else 0

private def table (rows : List Edge) : Table :=
  Std.HashMap.ofList (rows.map fun e => ((e.src,e.label),e.dst))

private def Valid (n : Nat) (rows : List Edge) (next : Table) : Prop :=
  ∀ e ∈ rows, e.src < n ∧ e.dst < n ∧ next[(e.src,e.label)]? = some e.dst

-- The initial vector and one output per layer need (n+2)*(n+1)
-- slots. Before allocating any layer, also count one indicator per
-- real edge and the two stop indicators at each optional or final step.
-- UnitFlow adds and checks any cells required for partial sums.
private def compile (n start target : Nat) (rows : List Edge) (i : Nat) : Option (Block × Nat) := do
  guard (start < n ∧ target < n ∧ rows ≠ [])
  guard (i + (n+2)*(n+1) + n*rows.length + 2*n ≤ 4096)
  let next := table rows
  guard (rows.all fun e =>
    decide (e.src < n ∧ e.dst < n ∧ next[(e.src,e.label)]? = some e.dst))
  let pins := initial n start
  let c ← chain (n+1) i (i+pins.length) (stages n target rows)
  guard (i+pins.length+c.slots.length ≤ 4096 ∧ c.gates.length ≤ 16384)
  return (⟨pins.map some ++ c.slots,c.gates,fun v => labels n (c.trace v),
    input next n start target rows⟩,c.next+n)

-- The original API discards the internal address of the sink wire.
def build (n start target : Nat) (rows : List Edge) (i : Nat) : Option Block :=
  (compile n start target rows i).map Prod.fst

structure FormBlock extends Block where
  short : Values → Bool
  formInputs : Bool → List Nat → Option (List Nat)

private def rank (short : Bool) (xs : List Nat) :=
  [if short then 1 else 0, if xs.length = 1 && !short then 1 else 0]

private def form (b : Block) (base sink : Nat) : FormBlock :=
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

variable {n s t i k : Nat} {rows : List Edge} {next : Table}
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

private theorem compiled {sink} (built : compile n s t rows i = some (b,sink)) :
    s < n ∧ t < n ∧ Valid n rows (table rows) ∧
    ∃ c, chain (n+1) i (i+(initial n s).length) (stages n t rows) = some c ∧
      b = ⟨(initial n s).map some ++ c.slots,c.gates,fun v => labels n (c.trace v),
        input (table rows) n s t rows⟩ ∧
      i+b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 ∧ sink = c.next+n := by
  simp [compile,guard,Option.bind_eq_some_iff,List.all_eq_true] at built
  obtain ⟨⟨hs,ht,_⟩,_,valid,_,compiled,⟨width,cost⟩,rfl,rfl⟩ := built
  exact ⟨hs,ht,valid,_,compiled,rfl,by simpa [Nat.add_assoc] using width,cost,rfl⟩

private theorem built_ok (built : build n s t rows i = some b) :
    s < n ∧ t < n ∧ Valid n rows (table rows) ∧
    ∃ c, chain (n+1) i (i+(initial n s).length) (stages n t rows) = some c ∧
      b = ⟨(initial n s).map some ++ c.slots,c.gates,fun v => labels n (c.trace v),
        input (table rows) n s t rows⟩ ∧
      i+b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 := by
  obtain ⟨⟨base,sink⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp built
  obtain ⟨hs,ht,val,c,chain,eq,size,count,_⟩ := compiled ok
  exact ⟨hs,ht,val,c,chain,eq,size,count⟩

theorem built_bounds (built : build n s t rows i = some b) : ∀ e ∈ rows, e.dst < n :=
  fun e mem => ((built_ok built).2.2.1 e mem).2.1

-- The first step has no stop edge. Induction on the remaining
-- layers recovers both the path and the entire deterministic encoding.
private theorem trace_read (valid : Valid n rows next) (target : t < n)
    (trace : Trace (stages n t rows) s es) :
    Path rows s (labels n es) t ∧ labels n es ≠ [] ∧ (labels n es).length ≤ n ∧
    input next n s t rows (labels n es) = some (words (n+1) (stages n t rows) es) := by
  change Trace (rows :: tailStages n t rows (n-1)) s es at trace
  cases trace with
  | @cons _ _ e es mem tail =>
    have dst := (valid e mem).2.1
    obtain ⟨_,rest⟩ := (suffix valid target tail).resolve_left (fun h => Nat.ne_of_lt dst h.1)
    have run := extend valid mem rest
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at run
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
    (path : Path rows s xs t) (nonempty : xs ≠ []) (len : xs.length ≤ n) :
    ∃ es, Trace (stages n t rows) s es ∧ labels n es = xs := by
  cases path with
  | nil => contradiction
  | @cons e xs t mem path =>
    obtain ⟨es,trace,rfl⟩ := tail_exists valid path (by simp at len; omega : xs.length ≤ n-1)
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

theorem sound (built : build n s t rows i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept b.gates v) :
    Path rows s (b.choices v) t ∧ b.choices v ≠ [] ∧ (b.choices v).length ≤ n ∧
    b.inputs (b.choices v) = some (payload v i b.slots) := by
  obtain ⟨start,target,valid,c,compiled,rfl,_⟩ := built_ok built
  have hot := initial_hot start (PermutationTape.split_fixed fixed).1
  obtain ⟨trace,read⟩ := chain_read compiled hot ok
  obtain ⟨path,ne,len,encoded⟩ := trace_read valid target trace
  exact ⟨path,ne,len,by
    simp only [PermutationTape.payload_append,PermutationTape.public_payload,
      List.length_map,List.nil_append,read]
    exact encoded⟩

theorem complete_bits (built : build n s t rows i = some b)
    (path : Path rows s xs t) (nonempty : xs ≠ []) (len : xs.length ≤ n) :
    ∃ full cells, b.inputs xs = some full ∧ Binds b.slots full cells ∧
      (∀ x ∈ cells, x ≤ 1) ∧
      ∀ v, Compare.Stores v i cells → Accept b.gates v ∧ b.choices v = xs := by
  obtain ⟨start,target,valid,c,compiled,rfl,_⟩ := built_ok built
  obtain ⟨es,trace,rfl⟩ := trace_exists valid path nonempty len
  obtain ⟨_,_,_,encoded⟩ := trace_read valid target trace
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
    (tr : Trace (stages n t rows) s (x::y::es)) :
    (labels n (x::y::es)).length = 1 ↔ y.dst = n := by
  change Trace (rows :: tailStages n t rows (n-1)) s _ at tr
  cases tr with
  | cons mem tail =>
    have real := Nat.ne_of_lt (valid x mem).2.1
    by_cases last : y.dst = n
    · suffices empty : labels n es = [] by
        simp [labels,real,last] at empty ⊢
        exact empty
      generalize x.dst = src, n-1 = k at tail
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

private theorem marker {sink} (compileOK : compile n s t rows i = some (b,sink))
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (pass : Accept b.gates v) :
    v sink = if (b.choices v).length = 1 then 1 else 0 := by
  obtain ⟨start,target,valid,c,ok,rfl,_,_,rfl⟩ := compiled compileOK
  have hot := initial_hot start (PermutationTape.split_fixed fixed).1
  have tr := (chain_read ok hot pass).1
  obtain ⟨row,rest,eq⟩ : ∃ row rest, stages n t rows = rows :: row :: rest := by
    unfold stages tailStages
    cases n-1 <;> simp [List.replicate_succ]
  rw [eq] at ok
  obtain ⟨x,y,es,trace,fresh⟩ := second ok hot pass
  rw [trace] at tr
  simp only [trace,singleton valid target tr]
  simpa [eq_comm] using fresh.2 n (Nat.lt_succ_self _)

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

private theorem rank_read {x y : Nat}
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

private theorem rank_write {short : Bool} {sink}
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

-- Every optional step carries all real edges, plus two stops. Repeating
-- one high-degree row also repeats the cost of its internal additions.
private theorem tail_minimum_degree {r : Nat}
    (built : chain (n+1) base i (tailStages n t rows r) = some c)
    (side : Edge → Nat) (which : side = Edge.src ∨ side = Edge.dst) (inside : k < n) :
    (r+1)*(n+1+2) + r*(rows.length + ((rows.map side).count k-2)) ≤ c.slots.length := by
  induction r generalizing base i c with
  | zero =>
    simp only [tailStages,List.replicate_zero,List.nil_append,chain,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at built
    obtain ⟨b,first,_,rfl,rfl⟩ := built
    have bound := UnitFlow.minimum_degree first side which k (Nat.lt_succ_of_lt inside)
    simp only [List.length_cons,List.length_nil] at bound
    simpa using Nat.le_trans (Nat.le_add_right _ _) bound
  | succ r ih =>
    rw [show tailStages n t rows (r+1) =
        (rows ++ [stop n t,stop n n]) :: tailStages n t rows r by
          simp [tailStages,List.replicate_succ]] at built
    simp only [chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at built
    obtain ⟨b,first,tail,more,rfl⟩ := built
    have bound := UnitFlow.minimum_degree first side which k (Nat.lt_succ_of_lt inside)
    have rest := ih more
    simp only [List.length_append,List.length_cons,List.length_nil,List.map_append,
      List.count_append] at bound
    rw [List.length_append,Nat.succ_mul (r+1),Nat.succ_mul r (rows.length + ((rows.map side).count k-2))]
    omega

theorem form_cost (ok : buildForm n s t rows 0 = some f) (side : Edge → Nat)
    (which : side = Edge.src ∨ side = Edge.dst) (k : Nat) (inside : k < n) :
    (n+2)*(n+1) + n*rows.length + 2*n + n*((rows.map side).count k-2) ≤ 4096 := by
  obtain ⟨_,_,_,base,_⟩ := builtForm ok
  obtain ⟨_,_,_,c,compiled,rfl,limit,_⟩ := built_ok base
  simp only [stages,chain,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at compiled
  obtain ⟨b,first,tail,more,rfl⟩ := compiled
  have head := UnitFlow.minimum_degree first side which k (Nat.lt_succ_of_lt inside)
  have rest := tail_minimum_degree more side which inside
  simp only [List.length_append,List.length_map,initial,List.length_range] at limit
  have eq : n-1+1 = n := by omega
  rw [eq] at rest
  have total := Nat.succ_mul (n-1) (rows.length + ((rows.map side).count k-2))
  rw [Nat.succ_eq_add_one,eq,Nat.mul_add n] at total
  rw [Nat.mul_add n (n+1) 2] at rest
  rw [Nat.add_mul]
  omega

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
    ∀ layer ∈ stages n t rows, ∀ k, (layer.map side).count k ≤ 2^D := by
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

private theorem stage_count (start : s < n) : (stages n t rows).length = n+1 := by
  simp [stages,tailStages]
  omega

theorem spanForm (built : buildForm n s t rows 0 = some f)
    (_depth : 1 ≤ D)
    (_outgoing : ∀ k, (rows.map Edge.src).count k + 2 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k + 2 ≤ 2^D)
    (closed : Closed f.gates h free)
    (fixed : ∀ (j k : Nat), f.slots[j]? = some (some k) → h j ≤ 1)
    (room : ∀ (j : Nat), f.slots[j]? = some none → free j) :
    Span h 0 f.slots.length (1+(n+1)*D) := by
  obtain ⟨b,sink,hit,_,rfl,_,inside,_⟩ := builtForm built
  obtain ⟨start,_,_,c,tape,rfl,_⟩ := compiled hit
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
  have cells := chain_span tape (closed.mono (List.subset_append_left _ _)) input
    (fun j lo hi => fresh j (by omega) (by omega)) (stage_degree Edge.dst incoming)
  rw [stage_count start] at cells
  simp only [form,List.length_append,List.length_map,List.length_cons,List.length_nil,
    width,Nat.zero_add] at inside ⊢
  have prior : ∀ j, j < n+1+c.slots.length → h j ≤ 1+(n+1)*D := by
    intro j small
    by_cases initial : j < n+1
    · exact Nat.le_trans (input j (by omega) (by omega)) (Nat.le_add_right ..)
    exact cells j (by omega) (by omega)
  have gate : Gate.add (n+1+c.slots.length) (n+1+c.slots.length+1) sink ∈
      c.gates ++ [.add (n+1+c.slots.length) (n+1+c.slots.length+1) sink] := by simp
  simp only [form,List.length_append,List.length_map,width,Nat.zero_add] at closed
  intro j _ hi
  have marker := prior sink inside
  rcases Nat.lt_or_ge j (n+1+c.slots.length) with low|high
  · exact prior j low
  have left := closed.addL _ _ _ gate (fresh _ (by omega) (by omega))
  have right := closed.addR _ _ _ gate (fresh _ (by omega) (by omega))
  rcases (show j = n+1+c.slots.length ∨ j = n+1+c.slots.length+1 by omega) with rfl|rfl <;> omega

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
    have firstBound := UnitFlow.driven first (fun j lo hi => small j lo (by omega))
      front src dst
    have next := ih more (.inl (by omega)) (fun j lo hi => small j (by omega) (by omega))
      rest left right
    intro u v z mem
    exact (List.mem_append.mp mem).elim (firstBound u v z) (next u v z)

-- The final addition targets the second state vector, never an edge
-- indicator or internal sum. Its two inputs have no defining gate.
theorem drivenForm (built : buildForm n s t rows 0 = some f)
    (depth : 1 ≤ D)
    (outgoing : ∀ k, (rows.map Edge.src).count k + 2 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k + 2 ≤ 2^D)
    (small : Span h 0 f.slots.length B)
    (source : Origin f.gates h r 0 f.slots.length) :
    Driven f.gates r (B+7+D) := by
  obtain ⟨b,sink,hit,base,rfl,_,inside,_⟩ := builtForm built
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
  · obtain ⟨_,_,_,c,tape,rfl,_,_,eq⟩ := compiled hit
    simp only [form,List.length_append,List.length_map,List.length_cons,List.length_nil,
      Nat.zero_add] at small source
    have ready := chain_driven tape (x:=(initial n s).length+c.slots.length)
      (y:=(initial n s).length+c.slots.length+1) (sink:=sink) (B:=B) (h:=h) (r:=r)
      (.inr ⟨by omega,by omega⟩)
      (fun j _ hi => small j (by omega) (by omega))
      (fun j _ hi => source j (by omega) (by omega))
      (stage_degree Edge.src outgoing) (stage_degree Edge.dst incoming)
    exact ready x y z prior
  · have eq := List.mem_singleton.mp last
    cases eq
    intro _ _
    have left := fresh b.slots.length (by omega) (by omega)
    have right := fresh (b.slots.length+1) (by omega) (by omega)
    simp only [Nat.zero_add]
    omega

#print axioms pinsForm
#print axioms simpleForm
#print axioms spanForm
#print axioms drivenForm
end No.PathTape
