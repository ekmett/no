import BalancedSum
import Grouped

/- Conservation of one unit over a finite labeled transition graph.
   Slots are contiguous in this order: the next state, edge indicators,
   and the internal sums of outgoing and incoming rows. -/
namespace No.UnitFlow
open Record PermutationTape
open BalancedSum (equation sums equation_iff sums_length)

structure Edge where
  label : Nat
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

def Hot (v : Values) (base n state : Nat) :=
  state < n ∧ ∀ k < n, v (base+k) = if k = state then 1 else 0

abbrev Row := Nat × List Nat

def rows (n : Nat) (keys : List Nat) : List Row :=
  let table := keys.zipIdx.groupByKey Prod.fst
  (List.range n).map fun k => (k,(table[k]?.getD []).map Prod.snd)

def cost (rs : List Row) := (rs.map fun r => r.2.length - 2).sum

def emit (target base : Nat) : Nat → List Row → List Gate
  | _, [] => []
  | aux, (k,ids)::rs =>
    equation (target+k) aux (ids.map (base+·)) ++
      emit target base (aux+(ids.length-2)) rs

-- A marginal block can reach the full gate limit with very few cells.
-- Traverse the same rows in order without retaining one stack frame per
-- row in the interpreter.
private def costTR (rs : List Row) :=
  rs.foldl (fun n r => n + (r.2.length - 2)) 0

@[csimp] private theorem cost_eq : @cost = @costTR := by
  funext rs
  have go (xs : List Row) (n : Nat) :
      xs.foldl (fun v r => v + (r.2.length - 2)) n = n + cost xs := by
    induction xs generalizing n with
    | nil => rfl
    | cons x xs ih => simp [cost,ih,Nat.add_assoc]
  simpa [costTR] using (go rs 0).symm

private def emitTR (target base aux : Nat) (rs : List Row) :=
  go aux rs #[] where
  go (a : Nat) (xs : List Row) (acc : Array Gate) : List Gate :=
    match xs with
    | [] => acc.toList
    | (k,ids)::rest =>
      let gs := equation (target+k) a (ids.map (base+·))
      go (a+(ids.length-2)) rest (acc ++ gs.toArray)

@[csimp] private theorem emit_eq : @emit = @emitTR := by
  funext target base aux rs
  have go (xs : List Row) (a : Nat) (acc : Array Gate) :
      emitTR.go target base a xs acc = acc.toList ++ emit target base a xs := by
    induction xs generalizing a acc with
    | nil => simp [emitTR.go,emit]
    | cons x xs ih =>
      obtain ⟨k,ids⟩ := x
      simp [emitTR.go,emit,ih]
  simpa [emitTR] using (go rs aux #[]).symm

def scratch (f : Nat → Nat) (rs : List Row) :=
  rs.flatMap fun r => sums (r.2.map f)

def bit (j k : Nat) := if k = j then 1 else 0
private def vector (n j : Nat) := (List.range n).map (bit j)

def encode (n : Nat) (edges : List Edge) (e : Edge) : List Nat :=
  let j := edges.idxOf e
  vector n e.dst ++ vector edges.length j ++
    scratch (bit j) (rows n (edges.map Edge.src)) ++
    scratch (bit j) (rows n (edges.map Edge.dst))

def decode (n : Nat) (edges : List Edge) (v : Values) (i : Nat) : Edge :=
  ((edges.zipIdx.find? fun x => v (i+n+x.2) == 1).map Prod.fst).getD default

private def layout (n m input i : Nat) (src dst : List Row) : Plan :=
  let aux := i+n+m
  ⟨1,List.replicate (n + m + cost src + cost dst) none,
    emit input (i+n) aux src ++ emit i (i+n) (aux+cost src) dst⟩

private def plan (n : Nat) (edges : List Edge) (input i : Nat) : Plan :=
  layout n edges.length input i (rows n (edges.map Edge.src)) (rows n (edges.map Edge.dst))

private def fresh (seen : Std.HashSet Edge) : List Edge → Bool
  | [] => true
  | e::es => !seen.contains e && fresh (seen.insert e) es

private theorem fresh_iff (seen : Std.HashSet Edge) (es : List Edge) :
    fresh seen es ↔ es.Nodup ∧ ∀ e ∈ es, e ∉ seen := by
  induction es generalizing seen with
  | nil => simp [fresh]
  | cons e es ih =>
    simp [fresh,ih,List.nodup_cons]
    grind

-- Check the minimum size before indexing the edges. Once the bins are
-- known, check the exact number of private cells before emitting gates.
def build (n : Nat) (edges : List Edge) (input i : Nat) : Option Plan := do
  guard (input+n ≤ i ∧ i+n+edges.length ≤ 4096)
  guard (edges.all (fun e => decide (e.src < n ∧ e.dst < n)) ∧ fresh ∅ edges)
  let src := rows n (edges.map Edge.src)
  let dst := rows n (edges.map Edge.dst)
  guard (i+(n+edges.length+cost src+cost dst) ≤ 4096)
  let b := layout n edges.length input i src dst
  guard (b.gates.length ≤ 16384)
  return b

variable {n input i j : Nat} {edges : List Edge} {b : Plan} {e : Edge} {v : Values}

private theorem built (ok : build n edges input i = some b) :
    input+n ≤ i ∧ (∀ e ∈ edges, e.src < n ∧ e.dst < n) ∧ edges.Nodup ∧
    i + b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 ∧ b = plan n edges input i := by
  simp [build,guard,fresh_iff,Option.bind_eq_some_iff,List.all_eq_true] at ok
  obtain ⟨⟨le,_⟩,⟨valid,nd⟩,size,count,rfl⟩ := ok
  exact ⟨le,valid,nd,by simpa [layout] using size,count,rfl⟩

def indices (keys : List Nat) (k : Nat) :=
  (keys.zipIdx.filter fun p => p.1 == k).map Prod.snd

private theorem rows_eq (n keys) :
    rows n keys = (List.range n).map fun k => (k,indices keys k) := by
  simp [rows,Grouped.lookup,indices]

theorem member {keys k j} : j ∈ indices keys k ↔ keys[j]? = some k := by
  simp [indices,List.mem_map,List.mem_filter,List.mk_mem_zipIdx_iff_getElem?]

theorem distinct (keys k) : (indices keys k).Nodup := by
  apply List.Nodup.sublist (List.Sublist.map _ List.filter_sublist)
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

private theorem locate (nd : edges.Nodup) :
    edges[j]? = some e ↔ e ∈ edges ∧ edges.idxOf e = j := by
  induction edges generalizing j with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    by_cases same : x = e
    · subst x
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.getElem?_cons_succ]
        have miss : xs[j]? ≠ some e := fun h => fresh (List.mem_of_getElem? h)
        simp [miss]
    · cases j <;> simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr same,same,Ne.symm same,ih rest]

theorem scratch_length (f rs) : (scratch f rs).length = cost rs := by
  simp [scratch,cost,List.length_flatMap,sums_length]

theorem emit_iff (v : Values) (t base aux rs) :
    Accept (emit t base aux rs) v ↔
      (∀ r ∈ rs, (r.2.map fun k => v (base+k)).sum = v (t+r.1)) ∧
      Compare.Stores v aux (scratch (fun k => v (base+k)) rs) := by
  induction rs generalizing aux with
  | nil => simp [emit,Accept,scratch,Compare.Stores]
  | cons r rs ih =>
    obtain ⟨k,ids⟩ := r
    rw [emit,independent,equation_iff,ih,List.forall_mem_cons]
    simp only [scratch,List.flatMap_cons,Compare.stores_append,sums_length,List.length_map,
      List.map_map,Function.comp_def]
    exact and_and_and_comm

theorem bit_sum (xs : List Nat) (nd : xs.Nodup) :
    (xs.map (bit j)).sum = if j ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih rest]
    by_cases eq : x = j
    · subst x; simp [bit,fresh]
    · simp [bit,eq,Ne.symm eq]

private theorem zero {xs : List Nat} {f : Nat → Nat} (z : (xs.map f).sum = 0) :
    ∀ k ∈ xs, f k = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_eq_zero] at z
    exact List.forall_mem_cons.mpr ⟨z.1,ih z.2⟩

private theorem one {xs : List Nat} {f : Nat → Nat} (nd : xs.Nodup)
    (z : (xs.map f).sum = 1) : ∃ j ∈ xs, ∀ k ∈ xs, f k = bit j k := by
  induction xs with
  | nil => simp at z
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons] at z
    by_cases used : f x = 1
    · refine ⟨x,List.mem_cons_self,List.forall_mem_cons.mpr ⟨by simp [bit,used],?_⟩⟩
      intro k hk
      have ne : k ≠ x := fun e => fresh (e ▸ hk)
      simp [bit,ne,zero (xs:=xs) (f:=f) (by omega) k hk]
    obtain ⟨j,hj,row⟩ := ih rest (by omega)
    have ne : x ≠ j := fun e => fresh (e.symm ▸ hj)
    exact ⟨j,List.mem_cons_of_mem _ hj,
      List.forall_mem_cons.mpr ⟨by simp [bit,ne]; omega,row⟩⟩

theorem at_index {keys k m} (h : (k,m) ∈ rows n keys) :
    k < n ∧ m = indices keys k := by
  simp [rows_eq] at h
  grind

theorem row_at (keys : List Nat) {k} (h : k < n) :
    (k,indices keys k) ∈ rows n keys :=
  by rw [rows_eq]; exact List.mem_map_of_mem (List.mem_range.mpr h)

private theorem selected {keys : List Nat} {base aux} (prior : Hot v input n j)
    (ok : Accept (emit input base aux (rows n keys)) v) (valid : ∀ x ∈ keys, x < n) :
    ∃ k, keys[k]? = some j ∧ Hot v base keys.length k := by
  have sum := ((emit_iff ..).mp ok).1
  have unit : v (input+j) = 1 := by simpa using prior.2 j prior.1
  obtain ⟨k,hk,row⟩ := one (distinct keys j) ((sum _ (row_at keys prior.1)).trans unit)
  have key := member.mp hk
  refine ⟨k,key,(List.getElem?_eq_some_iff.mp key).choose,?_⟩
  intro l hl
  have atL := List.getElem?_eq_getElem hl
  by_cases active : keys[l] = j
  · rw [active] at atL
    exact row l (member.mpr atL)
  have ne : l ≠ k := by rintro rfl; exact active (Option.some.inj (atL.symm.trans key))
  have off := prior.2 _ (valid _ (List.getElem_mem hl))
  rw [if_neg active] at off
  rw [if_neg ne]
  exact zero ((sum _ (row_at keys (valid _ (List.getElem_mem hl)))).trans off) l (member.mpr atL)

private theorem through {keys : List Nat} {base k aux} (key : keys[j]? = some k)
    (inside : k < n) (set : Hot v base keys.length j) :
    Accept (emit input base aux (rows n keys)) v ↔
      Hot v input n k ∧ Compare.Stores v aux (scratch (bit j) (rows n keys)) := by
  have values : ∀ r ∈ rows n keys, (r.2.map fun x => v (base+x)) = r.2.map (bit j) := by
    rintro ⟨l,xs⟩ hit
    obtain ⟨_,rfl⟩ := at_index hit
    exact List.map_congr_left fun x hx => set.2 x (List.getElem?_eq_some_iff.mp (member.mp hx)).choose
  have same : scratch (fun x => v (base+x)) (rows n keys) = scratch (bit j) (rows n keys) := by
    rw [scratch,scratch,List.flatMap_def,List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left fun r hr => congrArg sums (values r hr))
  rw [emit_iff,same]
  apply and_congr_left'
  have row (r : Row) (hr : r ∈ rows n keys) :
      (r.2.map fun x => v (base+x)).sum = bit k r.1 := by
    rw [values r hr]
    obtain ⟨l,xs⟩ := r
    obtain ⟨_,rfl⟩ := at_index hr
    simp [bit_sum _ (distinct ..),member,key,bit,eq_comm]
  constructor
  · intro pass
    exact ⟨inside,fun l h => (pass _ (row_at keys h)).symm.trans (row _ (row_at keys h))⟩
  · rintro hot ⟨l,xs⟩ hr
    exact (row _ hr).trans (hot.2 _ (at_index hr).1).symm

private theorem vector_hot {base : Nat} (valid : j < n) :
    Compare.Stores v base (vector n j) ↔ Hot v base n j := by
  rw [Compare.stores_values,Hot,and_iff_right valid]
  simp [vector,bit]

private theorem encode_iff (hit : edges[edges.idxOf e]? = some e) (dst : e.dst < n) :
    Compare.Stores v i (encode n edges e) ↔
      Hot v i n e.dst ∧ Hot v (i+n) edges.length (edges.idxOf e) ∧
      Compare.Stores v (i+n+edges.length) (scratch (bit (edges.idxOf e)) (rows n (edges.map Edge.src))) ∧
      Compare.Stores v (i+n+edges.length+cost (rows n (edges.map Edge.src)))
        (scratch (bit (edges.idxOf e)) (rows n (edges.map Edge.dst))) := by
  have len (m k : Nat) : (vector m k).length = m := by simp [vector]
  simp only [encode,Compare.stores_append,vector_hot dst,
    vector_hot (List.getElem?_eq_some_iff.mp hit).choose,List.length_append,len,scratch_length,
    Nat.add_assoc,and_assoc]

private theorem flow (pass : build n edges input i = some b) (mem : e ∈ edges)
    (prior : Hot v input n e.src) (set : Hot v (i+n) edges.length (edges.idxOf e)) :
    Accept b.gates v ↔ Compare.Stores v i (encode n edges e) := by
  obtain ⟨_,valid,nd,_,_,rfl⟩ := built pass
  have hit := (locate (j:=edges.idxOf e) nd).mpr ⟨mem,rfl⟩
  have passFor (f : Edge → Nat) (lt : f e < n) (t aux : Nat) :=
    through (input:=t) (aux:=aux) (v:=v)
      (show (edges.map f)[edges.idxOf e]? = some (f e) by simp [hit]) lt
      (show Hot v (i+n) (edges.map f).length (edges.idxOf e) by simpa using set)
  obtain ⟨src,dst⟩ := valid e mem
  simp only [plan,layout,independent,passFor Edge.src src,passFor Edge.dst dst,
    encode_iff hit dst,prior,set,true_and]
  exact and_left_comm

-- The unit in the active source row names one edge. Every other
-- source row sums to zero, so no second choice can be hidden there.
theorem sound (pass : build n edges input i = some b) (prior : Hot v input n j)
    (ok : Accept b.gates v) :
    ∃ e ∈ edges, e.src = j ∧ Hot v i n e.dst ∧ Compare.Stores v i (encode n edges e) := by
  obtain ⟨_,valid,nd,_,_,rfl⟩ := built pass
  have rows := ok
  simp only [plan,layout,independent] at rows
  obtain ⟨k,key,set⟩ := selected prior rows.1
    (by simpa using fun e h => (valid e h).1)
  rw [List.getElem?_map] at key
  obtain ⟨e,hit,rfl⟩ := Option.map_eq_some_iff.mp key
  obtain ⟨mem,rfl⟩ := (locate nd).mp hit
  rw [List.length_map] at set
  have placed := (flow pass mem prior set).mp ok
  exact ⟨e,mem,rfl,((encode_iff hit (valid e mem).2).mp placed).1,placed⟩

theorem complete (pass : build n edges input i = some b) (mem : e ∈ edges)
    (prior : Hot v input n e.src) (store : Compare.Stores v i (encode n edges e)) :
    Accept b.gates v ∧ Hot v i n e.dst := by
  obtain ⟨_,valid,nd,_⟩ := built pass
  have hit := (locate (j:=edges.idxOf e) nd).mpr ⟨mem,rfl⟩
  obtain ⟨dst,set,_⟩ := (encode_iff hit (valid e mem).2).mp store
  exact ⟨(flow pass mem prior set).mpr store,dst⟩

theorem decoded (pass : build n edges input i = some b) (mem : e ∈ edges)
    (store : Compare.Stores v i (encode n edges e)) :
    decode n edges v i = e := by
  obtain ⟨_,valid,nd,_⟩ := built pass
  have hit := (locate (j:=edges.idxOf e) nd).mpr ⟨mem,rfl⟩
  have set := ((encode_iff hit (valid e mem).2).mp store).2.1
  unfold decode
  cases found : edges.zipIdx.find? _ with
  | none =>
    have miss := List.find?_eq_none.mp found (e,edges.idxOf e) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
    exact False.elim (miss (by simp [set.2 _ set.1]))
  | some x =>
    obtain ⟨a,k⟩ := x
    have atK := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    have high := List.find?_some found
    have within := (List.getElem?_eq_some_iff.mp atK).choose
    simp [set.2 k within] at high
    subst k
    cases Option.some.inj (atK.symm.trans hit)
    rfl

private theorem scratch_bits (keys : List Nat) :
    ∀ x ∈ scratch (bit j) (rows n keys), x ≤ 1 := by
  rw [scratch,List.forall_mem_flatMap]
  rintro ⟨k,is⟩ hr
  obtain ⟨_,rfl⟩ := at_index hr
  have total : ((indices keys k).map (bit j)).sum ≤ 1 := by
    rw [bit_sum _ (distinct keys k)]
    split <;> decide
  exact fun y hy => Nat.le_trans (BalancedSum.sums_bound _ y hy) total

theorem bits (_pass : build n edges input i = some b) (_mem : e ∈ edges) :
    ∀ x ∈ encode n edges e, x ≤ 1 := by
  have small (m k) : ∀ x ∈ vector m k, x ≤ 1 := by
    simp [vector,bit]; intros; split <;> decide
  simp only [encode,List.forall_mem_append]
  exact ⟨⟨⟨small _ _,small _ _⟩,scratch_bits _⟩,scratch_bits _⟩

theorem bound (pass : build n edges input i = some b) (mem : e ∈ edges) :
    Binds b.slots (encode n edges e) (encode n edges e) ∧
    ∀ x ∈ encode n edges e, x < 2^256 := by
  refine ⟨?_,fun x hx => Nat.lt_of_le_of_lt (bits pass mem x hx) (by decide)⟩
  obtain ⟨_,_,_,_,_,rfl⟩ := built pass
  have h := variableCells (encode n edges e)
  have len (m k : Nat) : (vector m k).length = m := by simp [vector]
  simpa only [plan,layout,encode,List.length_append,len,scratch_length] using h

theorem minimum (pass : build n edges input i = some b) : n ≤ b.slots.length := by
  obtain ⟨_,_,_,_,_,rfl⟩ := built pass
  simp [plan,layout]; omega

theorem prior_bound (pass : build n edges input i = some b) : input+n ≤ i :=
  (built pass).1

theorem slots (pass : build n edges input i = some b) :
    b.slots = List.replicate b.slots.length none := by
  obtain ⟨_,_,_,_,_,rfl⟩ := built pass
  simp [plan,layout]

theorem indices_length (keys : List Nat) (k : Nat) :
    (indices keys k).length = keys.count k := by
  rw [indices,List.length_map,List.count_eq_length_filter]
  conv => rhs; rw [← List.zipIdx_map_fst 0 keys,List.filter_map,List.length_map]
  rfl

theorem minimum_degree (pass : build n edges input i = some b)
    (side : Edge → Nat) (which : side = Edge.src ∨ side = Edge.dst) (k : Nat) (inside : k < n) :
    n + edges.length + ((edges.map side).count k - 2) ≤ b.slots.length := by
  have mem := row_at (edges.map side) inside
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp mem
  have le : (edges.map side).count k - 2 ≤ cost (rows n (edges.map side)) := by
    rw [eq,cost,List.map_append,List.sum_append_nat,List.map_cons,List.sum_cons]
    simp only [indices_length]; omega
  obtain ⟨_,_,_,_,_,rfl⟩ := built pass
  simp only [plan,layout,List.length_replicate]
  rcases which with rfl | rfl <;> omega

-- Both banks read the same contiguous edge cells. Their scratch slices
-- are disjoint and together occupy the entire remaining slot interval.
theorem banks (pass : build n edges input i = some b) :
    let src := rows n (edges.map Edge.src)
    let dst := rows n (edges.map Edge.dst)
    let aux := i+n+edges.length
    (∀ e ∈ edges, e.src < n ∧ e.dst < n) ∧
    i+b.slots.length = aux + cost src + cost dst ∧
    b.gates = emit input (i+n) aux src ++ emit i (i+n) (aux+cost src) dst := by
  obtain ⟨_,valid,_,_,_,rfl⟩ := built pass
  exact ⟨valid,by simp [plan,layout,Nat.add_assoc],rfl⟩

#print axioms prior_bound
#print axioms slots
#print axioms minimum_degree
#print axioms banks

theorem emit_inside {rs : List Row} {base t aux lo hi : Nat}
    (start : lo ≤ aux) (room : aux + cost rs ≤ hi)
    (targets : ∀ r ∈ rs, lo ≤ t+r.1 ∧ t+r.1 < hi)
    (cells : ∀ r ∈ rs, ∀ j ∈ r.2, lo ≤ base+j ∧ base+j < hi) :
    Inside lo hi (emit t base aux rs) := by
  induction rs generalizing aux with
  | nil => simp [Inside,emit]
  | cons r rs ih =>
    obtain ⟨k,is⟩ := r
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp targets
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp cells
    simp only [cost,List.map_cons,List.sum_cons] at room
    rw [emit,Inside,List.forall_mem_append]
    refine ⟨?_,ih (by omega) (by unfold cost; omega) later tail⟩
    have all : ∀ a ∈ is.map (base+·), lo ≤ a ∧ a < hi := by simpa using head
    exact BalancedSum.inside first ⟨start,by rw [List.length_map]; omega⟩ all

theorem local_addresses (pass : build n edges input i = some b) :
    ∀ g ∈ b.gates, ∀ a ∈ g.reads, input ≤ a ∧ a < i+b.slots.length := by
  obtain ⟨prev,_,_,size,count,rfl⟩ := built pass
  let hi := i + (plan n edges input i).slots.length
  have room : i+n+edges.length ≤ hi := by simp [hi,plan,layout]; omega
  have each (f : Edge → Nat) (t aux) (le : input ≤ t ∧ t ≤ i) (after : input ≤ aux)
      (space : aux + cost (rows n (edges.map f)) ≤ hi) :
      Inside input hi (emit t (i+n) aux (rows n (edges.map f))) := by
    apply emit_inside after space
    · rintro ⟨k,is⟩ hr
      have := (at_index hr).1
      dsimp; omega
    · rintro ⟨k,is⟩ hr j h
      obtain ⟨_,rfl⟩ := at_index hr
      have bound := (List.getElem?_eq_some_iff.mp (member.mp h)).choose
      rw [List.length_map] at bound
      omega
  have safe : Inside input hi (plan n edges input i).gates := by
    rw [Inside,plan,layout,List.forall_mem_append]
    exact ⟨each _ _ _ (by omega) (by omega) (by simp [hi,plan,layout]; omega),
      each _ _ _ (by omega) (by omega) (by simp [hi,plan,layout]; omega)⟩
  exact safe

theorem lower (pass : build n edges input i = some b) :
    ∀ g ∈ b.gates, ∀ a ∈ g.reads, input ≤ a :=
  fun g hg a ha => (local_addresses pass g hg a ha).1

theorem limits (pass : build n edges input i = some b) :
    i+b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 ∧
      ∀ g ∈ b.gates, ∀ a ∈ g.reads, a < i+b.slots.length := by
  obtain ⟨_,_,_,size,count,_⟩ := built pass
  exact ⟨size,count,fun g hg a ha => (local_addresses pass g hg a ha).2⟩

-- Decoding selects the unique active edge position. The same edge fixes
-- every private cell, including all partial sums in both directions.
theorem canonical (pass : build n edges input i = some b) (prior : Hot v input n j)
    (ok : Accept b.gates v) :
    let e := decode n edges v i
    e ∈ edges ∧ e.src = j ∧ Hot v i n e.dst ∧
      Hot v (i+n) edges.length (edges.idxOf e) ∧ payload v i b.slots = encode n edges e := by
  obtain ⟨e,mem,src,dst,store⟩ := sound pass prior ok
  obtain ⟨_,valid,nd,_⟩ := built pass
  have hit := (locate (j:=edges.idxOf e) nd).mpr ⟨mem,rfl⟩
  rw [decoded pass mem store]
  refine ⟨mem,src,dst,((encode_iff hit (valid e mem).2).mp store).2.1,?_⟩
  apply bound_words (bound pass mem).1
  intro k x hk
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp hk
  exact (Compare.stores_values ..).mp store k inside

private theorem counted (keys : List Nat) (valid : ∀ k ∈ keys, k < n) :
    ((rows n keys).map fun row => row.2.length).sum = keys.length := by
  have cover : ∀ p ∈ keys.zipIdx, p.1 ∈ List.range n :=
    fun p hp => List.mem_range.mpr (valid _ (List.fst_mem_of_mem_zipIdx hp))
  have len := (Grouped.gather Prod.fst _ List.nodup_range _ cover).length_eq
  simpa [rows_eq,List.length_flatMap,indices,Function.comp_def] using len

private theorem row_cost (rs : List Row) (target base aux) :
    let count := (rs.map fun r => r.2.length).sum
    cost rs ≤ count ∧ (emit target base aux rs).length ≤ rs.length + count := by
  induction rs generalizing aux with
  | nil => simp [emit,cost]
  | cons r rs ih =>
    obtain ⟨k,is⟩ := r
    have small : (equation (target+k) aux (is.map (base+·))).length ≤ 1 + is.length := by
      rw [BalancedSum.equation_length,List.length_map]
      omega
    have step := ih (aux+(is.length-2))
    simp only [cost,emit,List.map_cons,List.length_append,List.length_cons,List.sum_cons] at step ⊢
    omega

theorem size (pass : build n edges input i = some b) :
    b.slots.length ≤ n + 3*edges.length ∧ b.gates.length ≤ 2*(n+edges.length) := by
  obtain ⟨_,valid,_,_,_,rfl⟩ := built pass
  have side (f : Edge → Nat) (t aux) := row_cost (rows n (edges.map f)) t (i+n) aux
  have left := side Edge.src input (i+n+edges.length)
  have right := side Edge.dst i (i+n+edges.length+cost (rows n (edges.map Edge.src)))
  have len (xs) : (rows n xs).length = n := by simp [rows_eq]
  have out := counted (n:=n) (edges.map Edge.src) (by simpa using fun e h => (valid e h).1)
  have inc := counted (n:=n) (edges.map Edge.dst) (by simpa using fun e h => (valid e h).2)
  simp only [plan,layout,List.length_replicate,List.length_append,out,inc,List.length_map,len] at left right ⊢
  omega

#print axioms canonical
#print axioms local_addresses
#print axioms size
#print axioms sound
#print axioms complete
#print axioms decoded
#print axioms bound
#print axioms bits
#print axioms minimum
#print axioms limits

-- Parallel transitions carry different labels. The last state has no
-- incident edges. Exhaust the private bits, including both partial sums.
#guard Id.run do
  let edges : List Edge := [⟨0,0,1⟩,⟨1,0,1⟩,⟨2,0,1⟩,⟨3,1,0⟩]
  let some b := build 3 edges 0 3 | return false
  unless b.slots.length == 9 do return false
  for j in [:3] do
    let p : Plan := ⟨256,(vector 3 j).map some ++ b.slots,b.gates⟩
    let expected := (edges.filter fun e => e.src == j).map (encode 3 edges)
    for m in [:512] do
      let words := (List.range 9).map fun k => (m.testBit k).toNat
      if Record.check p words != expected.contains words then return false
    for e in edges do
      let xs := encode 3 edges e
      if decode 3 edges (values (vector 3 j ++ xs)) 3 != e then return false
      if Record.check p (xs.map (2*·)) then return false
  return (build 3 (edges ++ edges) 0 3).isNone &&
    (build 3 [⟨0,0,3⟩] 0 3).isNone && (build 3 edges 1 3).isNone &&
    (build 3 edges 0 4088).isNone && (build (2^30) [] 0 0).isNone

end No.UnitFlow
