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
end No.PathTape
