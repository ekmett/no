import PathTape
import Marginal

/- One path per observation, all reading the same sequence of actions.
   The shared sums concern real transitions only. Their absence at a
   layer therefore records the same stop in every lane. -/
namespace No.SyncPath
set_option autoImplicit false
open UnitFlow (Edge)
open PathTape (Lane Block FormBlock Path buildLane)
open Record (Slots Binds)
open PermutationTape (payload)
open Compare (Stores)

abbrev Points := List (Nat × Nat)

-- Share only identical resolved endpoints, in first-appearance order.
-- A conflicting pair with the same input still gets a separate lane.
private def collect (seen : Std.HashSet (Nat × Nat)) (out : Points) : Points → Points
  | [] => out.reverse
  | p::ps => if seen.contains p then collect seen out ps
             else collect (seen.insert p) (p::out) ps

theorem collect_eq (ps : Points) : collect ∅ [] ps = ps.eraseDups := by
  suffices ∀ seen out, (∀ p, p ∈ seen ↔ p ∈ out) →
      collect seen out ps = List.eraseDupsBy.loop (· == ·) ps out from
    this ∅ [] (by simp)
  induction ps with
  | nil => intro _ _ _; rfl
  | cons p ps ih =>
    intro seen out same
    have hit : out.any (p == ·) = seen.contains p := by
      apply Bool.eq_iff_iff.mpr
      rw [← Std.HashSet.mem_iff_contains,same]
      simp
    rw [collect,List.eraseDupsBy.loop,hit]
    cases seen.contains p with
    | true => exact ih seen out same
    | false =>
      apply ih
      intro x
      rw [Std.HashSet.mem_insert,List.mem_cons,beq_iff_eq,same,eq_comm (a:=p)]

def buildLanes (n H : Nat) (rows : List Edge) : Points → Nat → Option (List Lane)
  | [],_ => some []
  | p::ps,i => do
    let l ← buildLane n p.1 p.2 H rows i
    return l :: (← buildLanes n H rows ps (i+l.slots.length))

def slots (ls : List Lane) := ls.flatMap (·.slots)
def gates (ls : List Lane) := ls.flatMap (·.gates)

def banks (H : Nat) (labels : List Nat) (ls : List Lane) : Marginal.Banks :=
  (List.range H).flatMap fun k => labels.map fun x => ls.map fun l => l.bank k x

def capacity (n H p e m : Nat) :=
  p*((H+2)*(n+1)+H*e+2*H) + H*m*(1+p*(n-2)) + 2

-- Each optional layer adds one outgoing edge at the target. It needs
-- a new internal sum when at least two real edges already leave there.
-- Count each degree once, including when several pairs share a target.
def exactSlots (n H : Nat) (pairs : Points) (rows : List Edge) (labels : List Nat) : Nat :=
  let ps := collect ∅ [] pairs
  let counts := fun (xs : List Nat) => (xs.groupByKey id).map fun _ ys => ys.length
  let outgoing := counts (rows.map Edge.src)
  let degree := fun k => outgoing[k]?.getD 0
  let src := ((List.range (n+1)).map fun k => degree k - 2).sum
  let dst := UnitFlow.cost (UnitFlow.rows (n+1) (rows.map Edge.dst))
  let base := (H+2)*(n+1) + H*(rows.length + 2 + src + dst)
  let lanes := (ps.map fun p => base + (if 2 ≤ degree p.2 then H-1 else 0)).sum
  let shared := if ps.length ≤ 1 then 0 else
    let groups := counts (rows.map Edge.label)
    let sums := (labels.map fun j => (groups[j]?.getD 0) - 2).sum
    H * (labels.length + ps.length * sums)
  lanes + shared + 2

private def inputs (xs : List Nat) : List Lane → Option (List Nat)
  | [] => some []
  | l::ls => return (← l.inputs xs) ++ (← inputs xs ls)

-- Recover the marginal inputs from the local assignment. Nothing is
-- read from the public frame or the two form cells that follow it.
def bundle (l : Lane) (ls : List Lane) (b : Marginal.Block) : Block :=
  let ss := slots (l::ls)
  ⟨ss ++ b.slots,gates (l::ls) ++ b.gates,l.choices,fun xs => do
    let full ← inputs xs (l::ls)
    let cells ← Record.fill ss full
    return full ++ b.inputs (Record.values cells)⟩

def finish (l : Lane) (ls : List Lane) (b : Marginal.Block) : FormBlock :=
  let main := bundle l ls b
  PathTape.form main main.slots.length l.sink

def buildForm (n H : Nat) (pairs : Points) (rows : List Edge) (labels : List Nat)
    (i : Nat) : Option FormBlock := do
  guard (i = 0 ∧ 0 < H)
  let points := collect ∅ [] pairs
  match points with
  | [] => failure
  | [p] =>
    guard (H = n)
    PathTape.buildForm n p.1 p.2 rows 0
  | _::_::_ =>
    guard (capacity n H points.length rows.length labels.length ≤ 4096)
    let known := Std.HashSet.ofList labels
    guard (rows.all (fun e => known.contains e.label))
    let l::ls ← buildLanes n H rows points 0 | failure
    let b ← Marginal.build (banks H labels (l::ls)) (slots (l::ls)).length
    let f := finish l ls b
    guard (f.slots.length ≤ 4096 ∧ f.gates.length ≤ 16384)
    return f

variable {n H i : Nat} {pairs : Points} {rows : List Edge} {labels : List Nat}
  {f : FormBlock} {v : Values} {l : Lane} {ls : List Lane} {b : Marginal.Block}
  {xs : List Nat}

def Multi (n H : Nat) (pairs : Points) (rows : List Edge) (labels : List Nat)
    (f : FormBlock) :=
  2 ≤ pairs.length ∧ capacity n H pairs.length rows.length labels.length ≤ 4096 ∧
    (∀ e ∈ rows, e.label ∈ labels) ∧
    ∃ l ls b, buildLanes n H rows pairs 0 = some (l::ls) ∧
      Marginal.build (banks H labels (l::ls)) (slots (l::ls)).length = some b ∧
      f = finish l ls b ∧ f.slots.length ≤ 4096 ∧ f.gates.length ≤ 16384

private theorem layout (ok : buildForm n H pairs rows labels 0 = some f) :
    0 < H ∧ ((∃ p, pairs.eraseDups = [p] ∧ H = n ∧ PathTape.buildForm n p.1 p.2 rows 0 = some f) ∨
      Multi n H pairs.eraseDups rows labels f) := by
  unfold buildForm at ok
  obtain ⟨_,bound,rest⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨Nat.pos_of_ne_zero (by simpa [guard] using bound),?_⟩
  rw [collect_eq] at rest
  generalize pairs.eraseDups = ps at rest ⊢
  dsimp only at rest
  split at rest <;> try contradiction
  · rename_i p
    exact .inl ⟨p,rfl,by simpa [guard,Option.bind_eq_some_iff] using rest⟩
  right
  simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at rest
  obtain ⟨_,cost,_,known,lanes,placed,rest⟩ := rest
  cases lanes with
  | nil => contradiction
  | cons l ls =>
    obtain ⟨b,built,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,size,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    refine ⟨by simp,by simpa using cost,?_,l,ls,b,placed,built,rfl,by simpa using size⟩
    simpa [List.all_eq_true,Std.HashSet.contains_ofList] using known

theorem positive (ok : buildForm n H pairs rows labels 0 = some f) : 0 < H :=
  (layout ok).1

theorem built (ok : buildForm n H pairs rows labels 0 = some f) :
    (∃ p, pairs.eraseDups = [p] ∧ H = n ∧ PathTape.buildForm n p.1 p.2 rows 0 = some f) ∨
      Multi n H pairs.eraseDups rows labels f := (layout ok).2

theorem limitsForm (ok : buildForm n H pairs rows labels 0 = some f) :
    f.slots.length ≤ 4096 ∧ f.gates.length ≤ 16384 := by
  rcases built ok with ⟨_,_,_,single⟩|⟨_,_,_,_,_,_,_,_,_,lim⟩
  · simpa using PathTape.limitsForm single
  exact lim

#print axioms built
#print axioms limitsForm

private abbrev Fixed (v : Values) (i : Nat) (ss : Slots) :=
  ∀ (j k : Nat), ss[j]? = some (some k) → v (i+j) = k

theorem cons_lanes (ok : buildLanes n H rows pairs i = some (l::ls)) :
    ∃ p ps, pairs = p::ps ∧ buildLane n p.1 p.2 H rows i = some l ∧
      buildLanes n H rows ps (i+l.slots.length) = some ls := by
  cases pairs with
  | nil => simp [buildLanes] at ok
  | cons p ps =>
    simp [buildLanes,Option.bind_eq_some_iff] at ok
    exact ⟨p,ps,rfl,ok⟩

theorem lane_addresses (ok : buildLanes n H rows pairs i = some ls) :
    ∀ g ∈ gates ls, ∀ j ∈ g.reads, i ≤ j ∧ j < i+(slots ls).length := by
  induction pairs generalizing i ls with
  | nil => cases ok; simp [gates]
  | cons p ps ih =>
    simp [buildLanes,Option.bind_eq_some_iff] at ok
    obtain ⟨l,head,ls,tail,rfl⟩ := ok
    intro g mem j read
    simp only [slots,List.flatMap_cons,List.length_append]
    rcases List.mem_append.mp mem with front|more
    · have := PathTape.addressesLane head g front j read
      omega
    have := ih tail g more j read
    unfold slots at this
    omega

theorem addressesForm (ok : buildForm n H pairs rows labels 0 = some f) :
    ∀ g ∈ f.gates, ∀ j ∈ g.reads, j < f.slots.length := by
  rcases built ok with ⟨_,_,_,single⟩|⟨_,_,_,l,ls,b,lanes,bank,rfl,_⟩
  · simpa using PathTape.addressesForm single
  obtain ⟨_,_,_,head,_⟩ := cons_lanes lanes
  have sink := (PathTape.boundsLane head).2
  have lb : l.slots.length ≤ (slots (l::ls)).length := by simp [slots]
  intro g mem j read
  simp only [finish,PathTape.form,bundle,List.length_append,List.length_cons,List.length_nil]
  rcases List.mem_append.mp mem with both|last
  · rcases List.mem_append.mp both with lane|margin
    · have := lane_addresses lanes g lane j read
      omega
    have := (Marginal.limits bank).2.2 g margin j read
    omega
  obtain rfl := List.mem_singleton.mp last
  simp only [Gate.reads,bundle,List.length_append,List.mem_cons,List.not_mem_nil,or_false] at read
  omega

private def Seen (n H : Nat) (rows : List Edge) (v : Values) (l : Lane) :=
  ∃ s t i, buildLane n s t H rows i = some l ∧ Fixed v i l.slots ∧ Accept l.gates v

private theorem seen (ok : buildLanes n H rows pairs i = some ls)
    (pins : Fixed v i (slots ls)) (pass : Accept (gates ls) v) : ∀ l ∈ ls, Seen n H rows v l := by
  induction pairs generalizing i ls with
  | nil => cases ok; simp
  | cons p ps ih =>
    simp [buildLanes,Option.bind_eq_some_iff] at ok
    obtain ⟨l,head,ls,tail,rfl⟩ := ok
    obtain ⟨front,rest⟩ := PermutationTape.split_fixed pins
    obtain ⟨left,right⟩ := (independent v).mp pass
    exact List.forall_mem_cons.mpr ⟨⟨_,_,_,head,front,left⟩,ih tail rest right⟩

private theorem read_lanes (ok : buildLanes n H rows pairs i = some ls)
    (pins : Fixed v i (slots ls)) (pass : Accept (gates ls) v)
    (same : ∀ l ∈ ls, l.choices v = xs) :
    (∀ p ∈ pairs, Path rows p.1 xs p.2) ∧ inputs xs ls = some (payload v i (slots ls)) := by
  induction pairs generalizing i ls with
  | nil => cases ok; simp [inputs,slots,payload]
  | cons p ps ih =>
    simp [buildLanes,Option.bind_eq_some_iff] at ok
    obtain ⟨l,head,ls,tail,rfl⟩ := ok
    obtain ⟨front,rest⟩ := PermutationTape.split_fixed pins
    obtain ⟨left,right⟩ := (independent v).mp pass
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp same
    obtain ⟨path,_,_,read⟩ := PathTape.soundLane head front left
    rw [first] at path read
    obtain ⟨paths,encoded⟩ := ih tail rest right later
    refine ⟨List.forall_mem_cons.mpr ⟨path,paths⟩,?_⟩
    simp [inputs,read,encoded,slots,PermutationTape.payload_append]

private theorem write_lanes (ok : buildLanes n H rows pairs i = some ls)
    (paths : ∀ p ∈ pairs, Path rows p.1 xs p.2) (ne : xs ≠ []) (len : xs.length ≤ H) :
    ∃ words cells, inputs xs ls = some words ∧ Binds (slots ls) words cells ∧
      (∀ x ∈ cells, x ≤ 1) ∧
      ∀ v, Stores v i cells → Accept (gates ls) v ∧ ∀ l ∈ ls, l.choices v = xs := by
  induction pairs generalizing i ls with
  | nil =>
    cases ok
    exact ⟨[],[],rfl,.nil,by simp,by simp [gates,Accept]⟩
  | cons p ps ih =>
    simp [buildLanes,Option.bind_eq_some_iff] at ok
    obtain ⟨l,head,ls,tail,rfl⟩ := ok
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp paths
    obtain ⟨u,x,hu,bx,sx,front⟩ := PathTape.completeLane_bits head first ne len
    obtain ⟨w,y,hw,by',sy,back⟩ := ih tail later
    refine ⟨u ++ w,x ++ y,by simp [inputs,hu,hw],PermutationTape.bind_append bx by',
      List.forall_mem_append.mpr ⟨sx,sy⟩,?_⟩
    intro v stored
    obtain ⟨here,rest⟩ := (Compare.stores_append ..).mp stored
    rw [bx.width] at rest
    obtain ⟨left,a⟩ := front v here
    obtain ⟨right,b⟩ := back v rest
    exact ⟨(independent v).mpr ⟨left,right⟩,List.forall_mem_cons.mpr ⟨a,b⟩⟩

-- A real action at time k selects exactly one edge in its label bank.
-- Equality of its marginal forces the same action in every other lane.
-- Applying this in both directions also forces equal stopping times.
private theorem agreement (facts : ∀ l ∈ ls, Seen n H rows v l)
    (cover : ∀ e ∈ rows, e.label ∈ labels)
    (aligned : Marginal.Aligned (banks H labels ls) v) :
    ∀ a ∈ ls, ∀ b ∈ ls, a.choices v = b.choices v := by
  have forward (a : Lane) (ha : a ∈ ls) (b : Lane) (hb : b ∈ ls) (k x : Nat)
      (hit : (a.choices v)[k]? = some x) : (b.choices v)[k]? = some x := by
    obtain ⟨_,_,_,pa,fa,va⟩ := facts a ha
    obtain ⟨_,_,_,pb,fb,vb⟩ := facts b hb
    obtain ⟨e,mem,rfl⟩ := PathTape.labels_valid pa fa va x (List.mem_of_getElem? hit)
    have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).choose
      (PathTape.soundLane pa fa va).2.2.1
    have group : ls.map (fun l => l.bank k e.label) ∈ banks H labels ls :=
      List.mem_flatMap.mpr ⟨k,List.mem_range.mpr lt,List.mem_map_of_mem (cover e mem)⟩
    have same := aligned _ group _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
    rw [PathTape.bank_sum pa fa va k lt,PathTape.bank_sum pb fb vb k lt] at same
    simpa [hit] using same
  intro a ha b hb
  apply List.ext_getElem?
  intro k
  cases slot : (a.choices v)[k]? with
  | some x => exact (forward a ha b hb k x slot).symm
  | none =>
    cases other : (b.choices v)[k]? with
    | none => rfl
    | some x => rw [forward b hb a ha k x other] at slot; contradiction

private theorem aligned (facts : ∀ l ∈ ls, Seen n H rows v l)
    (same : ∀ l ∈ ls, l.choices v = xs) :
    Marginal.Aligned (banks H labels ls) v ∧ Marginal.Small (banks H labels ls) v := by
  have read (group : List (List Nat)) (hg : group ∈ banks H labels ls) :
      ∃ n ≤ 1, ∀ a ∈ group, (a.map v).sum = n := by
    obtain ⟨k,lt,chosen⟩ := List.mem_flatMap.mp hg
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp chosen
    refine ⟨if xs[k]? = some x then 1 else 0,by split <;> decide,?_⟩
    intro a mem
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,_,p,f,ok⟩ := facts l hl
    rw [PathTape.bank_sum p f ok k (List.mem_range.mp lt),same _ hl]
  constructor
  · intro group mem a ha b hb
    obtain ⟨_,_,all⟩ := read _ mem
    exact (all a ha).trans (all b hb).symm
  · intro group mem a ha
    obtain ⟨_,small,all⟩ := read _ mem
    rwa [all a ha]

private theorem recover {ss : Slots} (pins : Fixed v i ss) :
    ∃ cells, Binds ss (payload v i ss) cells ∧ Stores v i cells := by
  induction ss generalizing i with
  | nil => exact ⟨[],.nil,trivial⟩
  | cons x ss ih =>
    have next : Fixed v (i+1) ss := by
      intro j k hit
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact pins (j+1) _ hit
    obtain ⟨cells,bind,stored⟩ := ih next
    cases x with
    | none => exact ⟨_,.variableSlot bind,rfl,stored⟩
    | some x => exact ⟨_,.constant bind,pins 0 x rfl,stored⟩

private theorem stored_input {ss : Slots} {words cells : List Nat}
    (bound : Binds ss words cells) (stored : Stores v 0 cells) :
    ∀ j, j < ss.length → v j = Record.values cells j := by
  intro j h
  rw [← bound.width] at h
  simpa [Record.values,List.getElem?_eq_getElem h] using (Compare.stores_values ..).mp stored j h

private theorem pinned {ss : Slots} {words cells : List Nat}
    (bound : Binds ss words cells) (stored : Stores v 0 cells) : Fixed v 0 ss := by
  intro j k hit
  rw [Nat.zero_add,stored_input bound stored j (List.getElem?_eq_some_iff.mp hit).choose]
  exact bound.literal hit

private theorem marker (lanes : buildLanes n H rows pairs 0 = some (l::ls))
    (pins : Fixed v 0 (slots (l::ls))) (pass : Accept (gates (l::ls)) v) :
    v l.sink = if (l.choices v).length = 1 then 1 else 0 := by
  obtain ⟨_,_,_,head,_⟩ := cons_lanes lanes
  exact PathTape.markerLane head (PermutationTape.split_fixed pins).1 ((independent v).mp pass).1

private theorem read_bundle (lanes : buildLanes n H rows pairs 0 = some (l::ls))
    (bank : Marginal.build (banks H labels (l::ls)) (slots (l::ls)).length = some b)
    (cover : ∀ e ∈ rows, e.label ∈ labels)
    (pins : Fixed v 0 (bundle l ls b).slots) (pass : Accept (bundle l ls b).gates v) :
    (∀ p ∈ pairs, Path rows p.1 (l.choices v) p.2) ∧
      l.choices v ≠ [] ∧ (l.choices v).length ≤ H ∧
      v l.sink = (if (l.choices v).length = 1 then 1 else 0) ∧
      (bundle l ls b).inputs (l.choices v) = some (payload v 0 (bundle l ls b).slots) := by
  have fixed := (PermutationTape.split_fixed pins).1
  obtain ⟨localOK,sums⟩ := (independent v).mp pass
  have facts := seen lanes fixed localOK
  obtain ⟨_,_,_,head,first,valid⟩ := facts l List.mem_cons_self
  obtain ⟨_,ne,len,_⟩ := PathTape.soundLane head first valid
  obtain ⟨equal,stored⟩ := Marginal.sound bank sums
  have shared := agreement facts cover equal
  obtain ⟨paths,words⟩ := read_lanes lanes fixed localOK
    (fun x mem => shared x mem l List.mem_cons_self)
  refine ⟨paths,ne,len,marker lanes fixed localOK,?_⟩
  obtain ⟨cells,binding,placed⟩ := recover fixed
  have same : b.inputs v = b.inputs (Record.values cells) :=
    Marginal.congr bank fun x read => stored_input binding placed x (Marginal.before bank x read)
  have exactWords : payload v (slots (l::ls)).length b.slots = b.inputs v := by
    apply PermutationTape.bound_words (Marginal.binding bank v)
    intro j x hit
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    exact (Compare.stores_values ..).mp stored j lt
  simp [bundle,words,PermutationTape.payload_append,Record.fill_iff.mpr binding,exactWords,same]

private theorem write_bundle (lanes : buildLanes n H rows pairs 0 = some (l::ls))
    (bank : Marginal.build (banks H labels (l::ls)) (slots (l::ls)).length = some b)
    (paths : ∀ p ∈ pairs, Path rows p.1 xs p.2) (ne : xs ≠ []) (len : xs.length ≤ H) :
    ∃ full cells, (bundle l ls b).inputs xs = some full ∧
      Binds (bundle l ls b).slots full cells ∧ (∀ x ∈ cells, x ≤ 1) ∧
      ∀ v, Stores v 0 cells → Accept (bundle l ls b).gates v ∧ l.choices v = xs ∧
        v l.sink = if xs.length = 1 then 1 else 0 := by
  obtain ⟨data,cells,written,bind,bits,run⟩ := write_lanes lanes paths ne len
  have localStore : Stores (Record.values cells) 0 cells := by
    rw [Compare.stores_values]
    intro j h
    simp [Record.values,h]
  obtain ⟨valid,picks⟩ := run _ localStore
  have small := (aligned (labels:=labels) (seen lanes (pinned bind localStore) valid) picks).2
  obtain ⟨marginal,more⟩ := Marginal.bound bank small
  refine ⟨_,_,?_,PermutationTape.bind_append bind marginal,
    List.forall_mem_append.mpr ⟨bits,more⟩,?_⟩
  · simp [bundle,written,Record.fill_iff.mpr bind]
  intro v store
  obtain ⟨localCells,sums⟩ := (Compare.stores_append ..).mp store
  rw [Nat.zero_add,bind.width] at sums
  obtain ⟨localOK,selected⟩ := run _ localCells
  have fixed := pinned bind localCells
  have agree := (aligned (labels:=labels) (seen lanes fixed localOK) selected).1
  have same : b.inputs v = b.inputs (Record.values cells) :=
    Marginal.congr bank fun x read => stored_input bind localCells x (Marginal.before bank x read)
  rw [← same] at sums
  have chosen := selected l List.mem_cons_self
  refine ⟨(independent v).mpr ⟨localOK,Marginal.complete bank agree sums⟩,chosen,?_⟩
  rw [marker lanes fixed localOK,chosen]

private theorem all_points :
    (∀ p ∈ pairs.eraseDups, Path rows p.1 xs p.2) ↔ ∀ p ∈ pairs, Path rows p.1 xs p.2 := by
  simp only [Permutation.mem_eraseDups]

theorem soundForm (ok : buildForm n H pairs rows labels 0 = some f)
    (fixed : ∀ (j k : Nat), f.slots[j]? = some (some k) → v (0+j) = k)
    (pass : Accept f.gates v) :
    (∀ p ∈ pairs, Path rows p.1 (f.choices v) p.2) ∧
    f.choices v ≠ [] ∧ (f.choices v).length ≤ H ∧
    (f.short v = true → (f.choices v).length = 1) ∧
    f.formInputs (f.short v) (f.choices v) = some (payload v 0 f.slots) := by
  rw [← all_points]
  rcases built ok with ⟨p,single,rfl,base⟩|⟨_,_,cover,l,ls,b,lanes,bank,rfl,_⟩
  · simpa [single] using PathTape.soundForm base fixed pass
  obtain ⟨accepted,gate⟩ := (independent v).mp pass
  have pins := (PermutationTape.split_fixed fixed).1
  obtain ⟨paths,ne,len,marked,encoded⟩ := read_bundle lanes bank cover pins accepted
  let z := (bundle l ls b).slots.length
  have add : v z + v (z+1) = v l.sink := gate _ List.mem_cons_self
  obtain ⟨allowed,eq⟩ := PathTape.rank_read (add.trans marked)
  refine ⟨paths,ne,len,allowed,?_⟩
  dsimp [z] at allowed
  simp only [finish,PathTape.form,guard,show (bundle l ls b).choices = l.choices from rfl,
    if_pos allowed]
  simp [encoded,eq,PermutationTape.payload_append,payload,z]

theorem completeForm_bits (ok : buildForm n H pairs rows labels 0 = some f)
    (paths : ∀ p ∈ pairs, Path rows p.1 xs p.2) (ne : xs ≠ []) (len : xs.length ≤ H)
    (short : Bool) (allowed : short = true → xs.length = 1) :
    ∃ full cells, f.formInputs short xs = some full ∧ Binds f.slots full cells ∧
      (∀ x ∈ cells, x ≤ 1) ∧
      ∀ v, Stores v 0 cells → Accept f.gates v ∧ f.choices v = xs ∧ f.short v = short := by
  have physical := all_points.mpr paths
  rcases built ok with ⟨p,single,rfl,base⟩|⟨_,_,_,l,ls,b,lanes,bank,rfl,_⟩
  · exact PathTape.completeForm_bits base (physical _ (by simp [single])) ne len short allowed
  obtain ⟨data,cells,encoded,bind,small,run⟩ := write_bundle lanes bank physical ne len
  have rankBind : Binds [none,none] (PathTape.rank short xs) (PathTape.rank short xs) :=
    .variableSlot (.variableSlot .nil)
  have rankBits : ∀ x ∈ PathTape.rank short xs, x ≤ 1 := by
    cases short <;> by_cases h : xs.length = 1 <;> simp [PathTape.rank,h]
  refine ⟨_,_,?_,PermutationTape.bind_append bind rankBind,
    List.forall_mem_append.mpr ⟨small,rankBits⟩,?_⟩
  · simp only [finish,PathTape.form,guard,if_pos allowed]
    simp [encoded]
  intro v store
  obtain ⟨main,extra⟩ := (Compare.stores_append ..).mp store
  rw [Nat.zero_add,bind.width] at extra
  obtain ⟨pass,chosen,marked⟩ := run v main
  obtain ⟨add,eq⟩ := PathTape.rank_write allowed marked extra
  exact ⟨(independent v).mpr ⟨pass,add⟩,chosen,eq⟩

#print axioms addressesForm
#print axioms soundForm
#print axioms completeForm_bits

-- Method zero resets both states to zero, and method one resets both
-- to one. Each independent trace stops after one action and satisfies
-- its own endpoint. Even recomputing every marginal word must fail.
#guard Id.run do
  let es : List Edge := [⟨0,0,0⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,1⟩]
  let points := [(0,0),(1,1)]
  let some [l,r] := buildLanes 2 4 es points 0 | return false
  let some a := l.inputs [0] | return false
  let some b := r.inputs [1] | return false
  let prefixPlan : Record.Plan := ⟨256,slots [l,r],gates [l,r]⟩
  let some cells := Record.prepare prefixPlan (a ++ b) | return false
  unless Record.check prefixPlan (a ++ b) do return false
  let some sums := Marginal.build (banks 4 [0,1] [l,r]) cells.length | return false
  let some joined := buildForm 2 4 points es [0,1] 0 | return false
  let mixed := a ++ b ++ sums.inputs (Record.values cells) ++ [1,0]
  let plan : Record.Plan := ⟨256,joined.slots,joined.gates⟩
  return (Record.prepare plan mixed).isSome && !Record.check plan mixed

-- A single observation takes the original compiler path, even if
-- its equation occurs more than once in the source predicate.
theorem single (pos : 0 < n) {x y : Nat} (one : pairs.eraseDups = [(x,y)]) :
    buildForm n n pairs rows labels 0 = PathTape.buildForm n x y rows 0 := by
  simp [buildForm,collect_eq,one,guard,pos]

theorem singleton (pos : 0 < n) {x y : Nat} :
    buildForm n n [(x,y)] rows labels 0 = PathTape.buildForm n x y rows 0 :=
  single pos rfl

#print axioms single
end No.SyncPath
