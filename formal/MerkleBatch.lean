import Merkle

/- The field tree keeps complete upper levels. A missing sibling below
   that cut is recomputed from the committed rows. The leaf payload
   includes its absolute index. The digest functions may depend on the
   fixed domain, row width and field, and need no injectivity assumption. -/
namespace No.Merkle.Batch

variable {A H : Type}

abbrev Digests (A H : Type) := Hash (Nat × A) H

def segment (row : Nat → A) (start : Nat) : Nat → Tree (Nat × A)
  | 0 => .leaf (start,row start)
  | level+1 => .branch (segment row start level) (segment row (start+2^level) level)

def atNode (h : Digests A H) (row : Nat → A) (level i : Nat) :=
  root h (segment row (i <<< level) level)

theorem children (h : Digests A H) (row : Nat → A) (level i : Nat) :
    atNode h row (level+1) i =
      h.node (atNode h row level (2*i)) (atNode h row level (2*i+1)) := by
  simp only [atNode,Nat.shiftLeft_eq,segment,root,Nat.pow_succ]
  rw [show i * (2^level*2) = 2*i*2^level by grind, Nat.add_mul, Nat.one_mul]

-- Pair adjacent entries, in order, as in chunks_exact(2).
def parents (combine : H → H → H) : List H → List H
  | x :: y :: rest => combine x y :: parents combine rest
  | _ => []

def levels (combine : H → H → H) : Nat → List H → List (List H)
  | 0, hashes => [hashes]
  | n+1, hashes => hashes :: levels combine n (parents combine hashes)

private theorem pairs (combine : H → H → H) (f : Nat → H) (start len : Nat) :
    parents combine ((List.range' (2*start) (2*len)).map f) =
      (List.range' start len).map fun i => combine (f (2*i)) (f (2*i+1)) := by
  induction len generalizing start with
  | zero => simp [parents]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,List.range'_succ,List.range'_succ,List.range'_succ,
      List.map_cons,List.map_cons,parents,List.map_cons,
      show 2*start+1+1 = 2*(start+1) by omega,ih]

def layer (h : Digests A H) (row : Nat → A) (level remaining : Nat) :=
  (List.range (2^remaining)).map (atNode h row level)

theorem parent_layer (h : Digests A H) (row : Nat → A) (level remaining : Nat) :
    parents h.node (layer h row level (remaining+1)) = layer h row (level+1) remaining := by
  simp only [layer,Nat.pow_succ',List.range_eq_range']
  rw [pairs h.node _ 0]
  exact List.map_congr_left fun i _ => (children h row level i).symm

def full (h : Digests A H) (row : Nat → A) (height : Nat) :=
  levels h.node height (layer h row 0 height)

def retained (h : Digests A H) (row : Nat → A) (height skip : Nat) :=
  let cut := min skip height
  levels h.node (height-cut) (layer h row cut (height-cut))

private theorem suffix (h : Digests A H) (row : Nat → A) {n skip : Nat} (fits : skip ≤ n)
    (level : Nat) :
    (levels h.node n (layer h row level n)).drop skip =
      levels h.node (n-skip) (layer h row (level+skip) (n-skip)) := by
  induction skip generalizing n level with
  | zero => rfl
  | succ skip ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [levels, List.drop_succ_cons, parent_layer, ih (by omega)]
      rw [show level+1+skip = level+(skip+1) by omega,Nat.succ_sub_succ_eq_sub]

theorem retained_eq (h : Digests A H) (row : Nat → A) (height skip : Nat) :
    retained h row height skip = (full h row height).drop (min skip height) := by
  simp [retained,full,suffix h row (Nat.min_le_right skip height) 0]

def storedRoot (layers : List (List H)) := layers.getLast?.bind List.head?

private theorem last (h : Digests A H) (row : Nat → A) (level n : Nat) :
    storedRoot (levels h.node n (layer h row level n)) = some (atNode h row (level+n) 0) := by
  induction n generalizing level with
  | zero => simp [storedRoot,levels,layer]
  | succ n ih =>
    rw [levels,parent_layer]
    have next := ih (level+1)
    rw [show level+1+n = level+(n+1) by omega] at next
    cases n <;> simpa only [storedRoot,levels,List.getLast?_cons_cons] using next

theorem root_eq (h : Digests A H) (row : Nat → A) (height skip : Nat) :
    storedRoot (retained h row height skip) = some (root h (segment row 0 height)) := by
  simp only [retained,last,Nat.add_sub_of_le (Nat.min_le_right skip height),atNode,Nat.shiftLeft_eq,
    Nat.zero_mul]

private theorem full_get (h : Digests A H) (row : Nat → A) {height level i : Nat}
    (depth : level ≤ height) (inside : i < 2^(height-level)) :
    ((full h row height)[level]?).bind (fun xs => xs[i]?) = some (atNode h row level i) := by
  have drop := List.getElem?_drop (i := level) (j := 0) (xs := full h row height)
  simp only [Nat.add_zero] at drop
  rw [← drop]
  unfold full
  rw [suffix h row depth, Nat.zero_add]
  have head (k : Nat) (hs : List H) : (levels h.node k hs)[0]? = some hs := by cases k <;> rfl
  rw [head]
  simp [layer,List.getElem?_range inside]

-- Use the unclipped cutoff for the path lookup. When it exceeds the
-- tree's height, every sibling needed along the path is recomputed.
def readNode (h : Digests A H) (row : Nat → A) (skip : Nat)
    (saved : List (List H)) (level i : Nat) : Option H :=
  if level < skip then some (atNode h row level i)
  else saved[level-skip]?.bind fun xs => xs[i]?

theorem read_eq (h : Digests A H) (row : Nat → A) (skip : Nat) {height level i : Nat}
    (depth : level ≤ height) (inside : i < 2^(height-level)) :
    readNode h row skip (retained h row height skip) level i = some (atNode h row level i) := by
  unfold readNode
  split
  · rfl
  rw [retained_eq,List.getElem?_drop,show min skip height + (level-skip) = level by omega]
  exact full_get h row depth inside

-- Sets are ordered by row index. Different addresses can hold equal rows.
def ordered (ids : List Nat) := (Std.TreeSet.ofList ids).toList

@[simp] theorem mem_ordered {i ids} : i ∈ ordered ids ↔ i ∈ ids := by simp [ordered]

theorem increasing (ids : List Nat) : (ordered ids).Pairwise (· < ·) := by
  exact (Std.TreeSet.ordered_toList (t := Std.TreeSet.ofList ids)).imp
    (fun lt => Nat.compare_eq_lt.mp lt)

theorem aliases {xs ys} (same : ∀ i : Nat, i ∈ xs ↔ i ∈ ys) : ordered xs = ordered ys := by
  apply Std.TreeSet.Equiv.toList_eq
  apply Std.TreeSet.Equiv.of_forall_mem_iff
  simpa using same

def up (ids : List Nat) := ordered (ids.map (· / 2))

-- Visit the requests in index order, appending only absent siblings.
-- Adjacent queries share their parent in the following level.
def missing (known ids : List Nat) :=
  ids.filterMap fun i => if (i ^^^ 1) ∈ known then none else some (i ^^^ 1)

def route : Nat → Nat → List Nat → List (Nat × Nat)
  | _, 0, _ => []
  | level, n+1, ids =>
    ((missing ids ids).map fun i => (level,i)) ++ route (level+1) n (up ids)

def InRange (n : Nat) (ids : List Nat) := ∀ i ∈ ids, i < 2^n

private theorem up_range {n ids} (bounded : InRange (n+1) ids) : InRange n (up ids) := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (mem_ordered.mp hi)
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using bounded x hx)

theorem route_range {n ids} (bounded : InRange n ids) (level : Nat) :
    ∀ p ∈ route level n ids, p.1 < level+n ∧ p.2 < 2^(level+n-p.1) := by
  induction n generalizing ids level with
  | zero => simp [route]
  | succ n ih =>
    rw [route,List.forall_mem_append]
    constructor
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      obtain ⟨k,hk,eq⟩ := List.mem_filterMap.mp hi
      split at eq
      · contradiction
      obtain rfl := Option.some.inj eq
      simp only [Nat.add_sub_cancel_left]
      have one : 1 < 2^(n+1) := Nat.one_lt_two_pow (by omega)
      exact ⟨by omega,Nat.xor_lt_two_pow (bounded k hk) one⟩
    · rw [show level+(n+1) = level+1+n by omega]
      exact ih (up_range bounded) _

private theorem collect_eq {α β : Type} {xs : List α} {read : α → Option β} {f : α → β}
    (ok : ∀ x ∈ xs, read x = some (f x)) : xs.mapM read = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    simp [List.mapM_cons,head,ih tail]

structure Packet (A H : Type) where
  commitment : H
  rows : List A
  path : List H
  deriving DecidableEq

def produce (h : Digests A H) (row : Nat → A) (height skip : Nat) (ids : List Nat) :
    Option (Packet A H) := do
  let saved := retained h row height skip
  let requests := ordered ids
  let digest ← storedRoot saved
  let path ← (route 0 height requests).mapM fun p => readNode h row skip saved p.1 p.2
  return ⟨digest,requests.map row,path⟩

theorem packet (h : Digests A H) (row : Nat → A) (height skip : Nat)
    {ids} (bounded : InRange height ids) :
    produce h row height skip ids = some ⟨root h (segment row 0 height), (ordered ids).map row,
      (route 0 height (ordered ids)).map fun p => atNode h row p.1 p.2⟩ := by
  have valid : InRange height (ordered ids) := fun i hi => bounded i (mem_ordered.mp hi)
  have path (p) (hp : p ∈ route 0 height (ordered ids)) :
      readNode h row skip (retained h row height skip) p.1 p.2 =
        some (atNode h row p.1 p.2) := by
    obtain ⟨d,b⟩ := route_range valid 0 p hp
    rw [Nat.zero_add] at d b
    exact read_eq h row skip (Nat.le_of_lt d) b
  have eq := collect_eq (α := Nat × Nat) (read := fun p => readNode h row skip
    (retained h row height skip) p.1 p.2) (f := fun p => atNode h row p.1 p.2) path
  simp [produce,root_eq,eq]

theorem same (h : Digests A H) (row : Nat → A) (height skip : Nat)
    {ids} (bounded : InRange height ids) :
    produce h row height skip ids = produce h row height 0 ids := by
  rw [packet h row _ _ bounded, packet h row _ _ bounded]

-- The on-wire batch consists of row encodings followed by path digests.
-- Row encodings may have any fixed column width. The initial root is
-- already public. Only later nonterminal roots are sent separately.
def encode (cells : A → List UInt8) (hash : H → List UInt8) (p : Packet A H) :=
  p.rows.flatMap cells ++ p.path.flatMap hash

theorem serialized (h : Digests A H) (row : Nat → A) (height skip : Nat)
    (cells : A → List UInt8) (hash : H → List UInt8) {ids} (bounded : InRange height ids) :
    (produce h row height skip ids).map (encode cells hash) =
      (produce h row height 0 ids).map (encode cells hash) :=
  congrArg (Option.map (encode cells hash)) (same h row height skip bounded)

-- A sorted batch may contain both siblings. The odd one then contributes
-- neither an input digest nor a second parent write.
private def issued (known : List Nat) (i : Nat) : Bool :=
  !(i % 2 == 1 && known.contains (i ^^^ 1))

private def frontier (ks : List Nat) (f : Nat → H) (i : Nat) :=
  if i ∈ ks then some (f i) else none

private theorem sibling (i : Nat) :
    (i ^^^ 1) / 2 = i/2 ∧ ((i ^^^ 1) % 2 = 1 ↔ i % 2 ≠ 1) := by
  simp [Nat.xor_div_two]

private theorem issued_keys (ids : List Nat) (k : Nat) :
    k ∈ (ids.filter (issued ids)).map (· / 2) ↔ k ∈ up ids := by
  simp only [up,mem_ordered,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨i,⟨h,_⟩,rfl⟩
    exact ⟨i,h,rfl⟩
  · rintro ⟨i,h,rfl⟩
    by_cases ok : issued ids i
    · exact ⟨i,⟨h,ok⟩,rfl⟩
    simp [issued] at ok
    exact ⟨i ^^^ 1,⟨ok.2,by simp [issued,ok.1]⟩,(sibling i).1⟩

private def combine (h : Digests A H) (i : Nat) (x y : H) :=
  if i % 2 = 0 then h.node x y else h.node y x

private theorem combine_eq (h : Digests A H) (row : Nat → A) (level i : Nat) :
    combine h i (atNode h row level i) (atNode h row level (i ^^^ 1)) =
      atNode h row (level+1) (i/2) := by
  rw [children,combine]
  obtain ⟨parent,parity⟩ := sibling i
  split <;> congr 2 <;> omega

private def other (s : Option H) (bytes : List H) : Option (H × List H) :=
  match s, bytes with
  | some x, _ => some (x,bytes)
  | none, y::ys => some (y,ys)
  | none, [] => none

-- Reproduce recover_root on one level with an immutable map of nodes.
private def recoverLevel (h : Digests A H) (current : Nat → Option H) :
    List Nat → List H → Option ((Nat → Option H) × List H)
  | [], bytes => some (fun _ => none,bytes)
  | i::is, bytes => do
    let x ← current i
    let s := current (i ^^^ 1)
    if i % 2 = 1 ∧ s.isSome then recoverLevel h current is bytes
    else
      let (y,rest) ← other s bytes
      let (upper,tail) ← recoverLevel h current is rest
      return (fun k => if k = i/2 then some (combine h i x y) else upper k,tail)

private theorem recover_subset (h : Digests A H) (row : Nat → A) (level : Nat)
    (known ids : List Nat) (suffixBytes : List H) (present : ∀ i ∈ ids, i ∈ known) :
    let f := atNode h row level
    recoverLevel h (frontier known f) ids ((missing known ids).map f ++ suffixBytes) =
      some (frontier ((ids.filter (issued known)).map (· / 2)) (atNode h row (level+1)),suffixBytes) := by
  induction ids with
  | nil => simp [recoverLevel,missing]; funext; simp [frontier]
  | cons i is ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp present
    dsimp only at ih ⊢
    rw [recoverLevel]
    by_cases sib : i ^^^ 1 ∈ known
    · by_cases odd : i % 2 = 1
      · simp [frontier,here,missing,sib,odd,issued] at ih ⊢
        exact ih rest
      · simp [frontier,here,missing,sib,odd,issued,other,combine_eq] at ih ⊢
        rw [ih rest]
        simp
        funext k
        simp only [frontier]
        grind only [List.mem_cons]
    · simp [frontier,here,missing,sib,issued,other] at ih ⊢
      rw [ih rest]
      simp [combine_eq]
      funext k
      simp only [frontier]
      grind only [List.mem_cons]

private theorem recover_step (h : Digests A H) (row : Nat → A) (level : Nat)
    (ids : List Nat) (tail : List H) :
    recoverLevel h (frontier ids (atNode h row level)) ids
        ((missing ids ids).map (atNode h row level) ++ tail) =
      some (frontier (up ids) (atNode h row (level+1)),tail) := by
  have keys (f : Nat → H) :
      frontier ((ids.filter (issued ids)).map (· / 2)) f = frontier (up ids) f := by
    funext k
    simp only [frontier,issued_keys]
  exact (recover_subset h row level ids ids tail (fun _ h => h)).trans (by rw [keys])

private def recoverPath (h : Digests A H) :
    Nat → List Nat → (Nat → Option H) → List H → Option (H × List H)
  | 0, _, values, bytes => (values 0).map fun digest => (digest,bytes)
  | n+1, ids, values, bytes => do
    let (next,tail) ← recoverLevel h values ids bytes
    recoverPath h n (up ids) next tail

private theorem recover_path (h : Digests A H) (row : Nat → A)
    {n ids} (bounded : InRange n ids) (nonempty : ∃ i, i ∈ ids) (level : Nat) (tail : List H) :
    recoverPath h n ids (frontier ids (atNode h row level))
      ((route level n ids).map (fun p => atNode h row p.1 p.2) ++ tail) =
        some (atNode h row (level+n) 0,tail) := by
  induction n generalizing level ids with
  | zero =>
    obtain ⟨i,hit⟩ := nonempty
    have eq : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (bounded i hit))
    subst i
    simp [recoverPath,frontier,hit,route]
  | succ n ih =>
    obtain ⟨i,hit⟩ := nonempty
    have upHit : i / 2 ∈ up ids := mem_ordered.mpr (List.mem_map.mpr ⟨i,hit,rfl⟩)
    rw [recoverPath,route,List.map_append,List.append_assoc,List.map_map]
    simp only [Function.comp_def]
    rw [recover_step]
    simpa [show level+1+n = level+(n+1) by omega] using
      ih (up_range bounded) ⟨i/2,upHit⟩ (level+1)

-- The receiver pairs the supplied cells with the sorted addresses it
-- derived independently, and consumes exactly this batch's path prefix.
def recover (h : Digests A H) (height : Nat) (ids : List Nat)
    (rows : List A) (path : List H) : Option (H × List H) := do
  let ks := ordered ids
  guard (ks.length = rows.length)
  guard (ks.all fun i => decide (i < 2^height))
  let values := fun i => ((ks.zip rows).lookup i).map fun x => h.leaf (i,x)
  recoverPath h height ks values path

private theorem lookup (h : Digests A H) (row : Nat → A) (ids : List Nat) :
    (fun i => ((ids.zip (ids.map row)).lookup i).map fun x => h.leaf (i,x)) =
      frontier ids (atNode h row 0) := by
  funext i
  induction ids with
  | nil => simp [frontier]
  | cons k ks ih =>
    by_cases eq : k = i
    · subst k
      simp [frontier,atNode,segment,root]
    · have ne : (i == k) = false := by simp [Ne.symm eq]
      simpa [List.lookup,frontier,ne,Ne.symm eq] using ih

theorem recover_prefix (h : Digests A H) (row : Nat → A)
    {height skip ids p} (bounded : InRange height ids) (nonempty : ∃ i, i ∈ ids)
    (sent : produce h row height skip ids = some p) (tail : List H) :
    recover h height ids p.rows (p.path ++ tail) = some (p.commitment,tail) := by
  obtain rfl := Option.some.inj ((packet h row _ _ bounded).symm.trans sent)
  obtain ⟨i,hit⟩ := nonempty
  have valid : InRange height (ordered ids) := fun _ m => bounded _ (mem_ordered.mp m)
  have limits : (ordered ids).all (fun j => decide (j < 2^height)) = true := by
    exact List.all_eq_true.mpr fun j hj => decide_eq_true (valid j hj)
  simpa only [recover,lookup,List.length_map,limits,guard,if_true,decide_true,Option.bind_eq_bind,
      Option.bind_some,Nat.zero_add,atNode,Nat.shiftLeft_eq,Nat.zero_mul] using
    recover_path h row valid ⟨i,mem_ordered.mpr hit⟩ 0 tail

-- Only compare the hash inputs of a parent actually issued by the
-- receiver with the corresponding children of the fixed tree.
private def levelBound (h : Digests A H) (f : Nat → H) (values : Nat → Option H) :
    List Nat → List H → Prop
  | [], _ => True
  | i::is, bytes =>
    let s := values (i ^^^ 1)
    if i % 2 = 1 ∧ s.isSome then levelBound h f values is bytes
    else ∀ x, values i = some x → ∀ y rest, other s bytes = some (y,rest) →
      (combine h i x y = combine h i (f i) (f (i ^^^ 1)) →
        x = f i ∧ y = f (i ^^^ 1)) ∧ levelBound h f values is rest

private def pathBound (h : Digests A H) (row : Nat → A) (level : Nat) :
    Nat → List Nat → (Nat → Option H) → List H → Prop
  | 0, _, _, _ => True
  | n+1, ids, values, bytes =>
    levelBound h (atNode h row level) values ids bytes ∧
    ∀ next rest, recoverLevel h values ids bytes = some (next,rest) →
      pathBound h row (level+1) n (up ids) next rest

-- Local binding for the indexed leaves and the sibling pairs seen
-- during recovery. No condition is imposed on the trailing digests.
def Bound (h : Digests A H) (row : Nat → A) (height : Nat) (ids : List Nat)
    (rows : List A) (path : List H) : Prop :=
  let ks := ordered ids
  let read := fun i => (ks.zip rows).lookup i
  (∀ i ∈ ks, ∀ x, read i = some x → h.leaf (i,x) = h.leaf (i,row i) → x = row i) ∧
  pathBound h row 0 height ks (fun i => (read i).map fun x => h.leaf (i,x)) path

private def Domain (ids : List Nat) (v : Nat → Option H) :=
  ∀ i, (v i).isSome = true ↔ i ∈ ids

-- Each issued parent occurs just once. Recover the two child hashes
-- from that write, including any sibling read from the path.
private theorem level_binding {h : Digests A H} {row : Nat → A} {level : Nat}
    {known ids : List Nat} {values upper : Nat → Option H} {bytes tail : List H}
    (dom : Domain known values) (present : ∀ i ∈ ids, i ∈ known)
    (sorted : ids.Pairwise (· < ·)) (bound : levelBound h (atNode h row level) values ids bytes)
    (read : recoverLevel h values ids bytes = some (upper,tail)) :
    Domain ((ids.filter (issued known)).map (· / 2)) upper ∧
    ((∀ i ∈ ids, issued known i → upper (i/2) = some (atNode h row (level+1) (i/2))) →
      (∀ i ∈ ids, issued known i → values i = some (atNode h row level i) ∧
        (i ^^^ 1 ∈ known → values (i ^^^ 1) = some (atNode h row level (i ^^^ 1)))) ∧
      bytes = (missing known ids).map (atNode h row level) ++ tail) := by
  induction ids generalizing upper bytes with
  | nil =>
    simp [recoverLevel] at read
    obtain ⟨rfl,rfl⟩ := read
    simp [Domain,missing]
  | cons i is ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp present
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ((dom i).mpr here)
    simp only [recoverLevel,hx,Option.bind_eq_bind,Option.bind_some,levelBound,dom _] at read bound
    by_cases skip : i % 2 = 1 ∧ i ^^^ 1 ∈ known
    · rw [if_pos skip] at read bound
      have no : issued known i = false := by simp [issued,skip]
      simpa [no,missing,skip.2] using ih rest sorted bound read
    rw [if_neg skip] at read bound
    have yes : issued known i = true := by simp [issued]; grind
    obtain ⟨⟨y,bs⟩,otherRead,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨next,t⟩,nextRead,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    obtain ⟨pair,bd⟩ := bound x rfl y bs otherRead
    obtain ⟨keys,auth⟩ := ih rest sorted bd nextRead
    constructor
    · intro k
      by_cases eq : k = i/2
      · simp [eq,yes]
      · simpa [eq,yes] using keys k
    intro agree
    have eq := agree i (by simp) yes
    simp only [if_true,Option.some.injEq,← combine_eq h row level i] at eq
    obtain ⟨ex,ey⟩ := pair eq
    have below (j) (hj : j ∈ is) (writes : issued known j) : j/2 ≠ i/2 := by
      intro same
      have l := lt j hj
      have sib := sibling j
      have a : j % 2 = 1 := by omega
      have b : j ^^^ 1 = i := by omega
      simp [issued,a,b,here] at writes
    obtain ⟨ok,used⟩ := auth fun j hj writes => by
      simpa [below j hj writes] using agree j (by simp [hj]) writes
    simp only [List.forall_mem_cons,yes,forall_const,hx,ex]
    cases s : values (i ^^^ 1) with
    | none =>
      have miss : i ^^^ 1 ∉ known := by simp [← dom _,s]
      cases bytes <;> simp [s,other] at otherRead
      obtain ⟨rfl,rfl⟩ := otherRead
      simp [missing,miss,ey] at used ⊢
      exact ⟨ok,used⟩
    | some z =>
      have mem : i ^^^ 1 ∈ known := by simp [← dom _,s]
      simp [s,other] at otherRead
      obtain ⟨rfl,rfl⟩ := otherRead
      simp [missing,mem,ey] at used ⊢
      exact ⟨ok,used⟩

private theorem path_binding {h : Digests A H} {row : Nat → A} {level n ids values bytes tail}
    (dom : Domain ids values) (sorted : ids.Pairwise (· < ·)) (range : InRange n ids)
    (bound : pathBound h row level n ids values bytes)
    (read : recoverPath h n ids values bytes = some (atNode h row (level+n) 0,tail)) :
    (∀ i ∈ ids, values i = some (atNode h row level i)) ∧
      bytes = (route level n ids).map (fun p => atNode h row p.1 p.2) ++ tail := by
  induction n generalizing level ids values bytes with
  | zero =>
    rw [recoverPath] at read
    obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨fun i hi => ?_,rfl⟩
    have zero : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (range i hi))
    exact zero.symm ▸ hit
  | succ n ih =>
    rw [recoverPath] at read
    obtain ⟨⟨next,rest⟩,step,more⟩ := Option.bind_eq_some_iff.mp read
    rw [pathBound] at bound
    obtain ⟨keys,auth⟩ := level_binding dom (fun _ m => m) sorted bound.1 step
    have valid : Domain (up ids) next := fun k => (keys k).trans (issued_keys ids k)
    rw [show level+(n+1) = level+1+n by omega] at more
    obtain ⟨ok,used⟩ := ih valid (increasing _) (up_range range) (bound.2 _ _ step) more
    obtain ⟨cells,first⟩ := auth fun i hi _ =>
      ok (i/2) (mem_ordered.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩))
    constructor
    · intro i hi
      by_cases emit : issued ids i
      · exact (cells i hi emit).1
      -- The odd child was checked as the sibling of the even one.
      simp [issued] at emit
      have even := (cells (i ^^^ 1) emit.2 (by simp [issued,emit.1])).2
      rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at even
      exact even hi
    · simp [route,first,used,Function.comp_def]

private theorem lookup_domain (h : Digests A H) {ks : List Nat} {rows : List A}
    (len : ks.length = rows.length) :
    Domain ks (fun i => ((ks.zip rows).lookup i).map fun x => h.leaf (i,x)) := by
  intro i
  induction ks generalizing rows with
  | nil => simp
  | cons k ks ih =>
    cases rows with
    | nil => simp at len
    | cons x xs =>
      by_cases eq : i = k
      · simp [eq]
      · have ne : (i == k) = false := by simp [eq]
        simpa [List.lookup,eq,ne] using ih (rows := xs) (by simpa using len)

private theorem lookup_rows (row : Nat → A) {ks : List Nat} {rows : List A}
    (len : ks.length = rows.length) (sorted : ks.Pairwise (· < ·))
    (read : ∀ i ∈ ks, (ks.zip rows).lookup i = some (row i)) : rows = ks.map row := by
  induction ks generalizing rows with
  | nil => simpa using len.symm
  | cons k ks ih =>
    cases rows with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp sorted
      have ex : x = row k := by simpa using read k (by simp)
      rw [List.map_cons,ex]
      congr 1
      exact ih (by simpa using len) sorted fun i hi => by
        have ne : (i == k) = false := by simp [Nat.ne_of_gt (lt i hi)]
        simpa [List.lookup,ne] using read i (by simp [hi])

private theorem recover_agreement {h : Digests A H} {row : Nat → A} {height ids rows path tail}
    (bound : Bound h row height ids rows path)
    (accepted : recover h height ids rows path = some (root h (segment row 0 height),tail)) :
    (ordered ids).length = rows.length ∧
    (∀ i ∈ ordered ids, ((ordered ids).zip rows).lookup i = some (row i)) ∧
    path = (route 0 height (ordered ids)).map (fun p => atNode h row p.1 p.2) ++ tail := by
  by_cases len : (ordered ids).length = rows.length
  · by_cases valid : (ordered ids).all (fun i => decide (i < 2^height)) = true
    · have range : InRange height (ordered ids) :=
        fun i hi => of_decide_eq_true (List.all_eq_true.mp valid i hi)
      simp only [recover,len,valid,guard,if_true,Option.bind_eq_bind] at accepted
      obtain ⟨hashes,used⟩ := path_binding (tail := tail) (lookup_domain h len)
        (increasing ids) range bound.2 (by
          simpa only [Nat.zero_add,atNode,Nat.shiftLeft_eq,Nat.zero_mul] using accepted)
      refine ⟨len,fun i hi => ?_,used⟩
      obtain ⟨x,hit,eq⟩ := Option.map_eq_some_iff.mp (hashes i hi)
      rw [hit,bound.1 i hi x hit (by simpa [atNode,segment,root] using eq)]
    · simp [recover,len,valid,guard] at accepted; contradiction
  · simp [recover,len,guard] at accepted; contradiction

-- The receiver can look up any original draw, including a duplicate.
theorem recover_lookup {h : Digests A H} {row : Nat → A} {height ids rows path tail}
    (bound : Bound h row height ids rows path)
    (accepted : recover h height ids rows path = some (root h (segment row 0 height),tail))
    {i} (hit : i ∈ ids) :
    ((ordered ids).zip rows).lookup i = some (row i) :=
  (recover_agreement bound accepted).2.1 i (mem_ordered.mpr hit)

-- All the supplied rows and exactly the consumed path prefix match
-- the canonical packet for this fixed tree.
theorem recover_binding {h : Digests A H} {row : Nat → A} {height ids rows path tail}
    (bound : Bound h row height ids rows path)
    (accepted : recover h height ids rows path = some (root h (segment row 0 height),tail)) :
    rows = (ordered ids).map row ∧
    path = (route 0 height (ordered ids)).map (fun p => atNode h row p.1 p.2) ++ tail := by
  obtain ⟨len,read,used⟩ := recover_agreement bound accepted
  exact ⟨lookup_rows row len (increasing ids) read,used⟩

#print axioms recover_lookup
#print axioms recover_binding

-- Digest storage excludes the original evaluation columns. The cached
-- layers include the final singleton even for a tree below the cutoff.
private theorem size_levels (h : Digests A H) (row : Nat → A) (level n : Nat) :
    ((levels h.node n (layer h row level n)).map List.length).sum + 1 = 2^(n+1) := by
  induction n generalizing level with
  | zero => simp [levels,layer]
  | succ n ih =>
    rw [levels,parent_layer,List.map_cons,List.sum_cons]
    have bound := ih (level+1)
    have width : (layer h row level (n+1)).length = 2^(n+1) := by simp [layer]
    rw [width,Nat.pow_succ 2 (n+1)]
    omega

theorem cached_count (h : Digests A H) (row : Nat → A) (height skip : Nat) :
    ((retained h row height skip).map List.length).sum + 1 =
      2^(height - min skip height + 1) :=
  size_levels ..

private theorem no_growth (ids : List Nat) : (up ids).length ≤ ids.length := by
  rw [up,ordered,Std.TreeSet.length_toList]
  exact Nat.le_trans Std.TreeSet.size_ofList_le (by simp)

def countAt (k : Nat) (path : List (Nat × Nat)) := path.countP fun p => p.1 == k

private theorem count_bound (k level n : Nat) (ids : List Nat) :
    countAt k (route level n ids) ≤ if k < level then 0 else ids.length := by
  induction n generalizing level ids with
  | zero => simp [countAt,route]
  | succ n ih =>
    have less : (missing ids ids).length ≤ ids.length := List.length_filterMap_le ..
    have growth := no_growth ids
    have rest := ih (level+1) (up ids)
    unfold countAt at *
    rw [route,List.countP_append,List.countP_map]
    by_cases hit : level = k
    · subst level
      rw [if_pos (by omega)] at rest
      simp [Function.comp_def]
      omega
    · have ne : (level == k) = false := by simp [hit]
      simp [Function.comp_def,ne]
      split <;> split at rest <;> omega

-- With the two-level cutoff, level zero costs one leaf and level one
-- costs two leaves and one parent per missing sibling. Higher levels
-- use the cache. Count distinct requests, even for repeated draws.
theorem rebuild_bound (height : Nat) (ids : List Nat) :
    let keys := ordered ids
    let path := route 0 height keys
    countAt 0 path + 2*countAt 1 path ≤ 3*keys.length ∧ countAt 1 path ≤ keys.length := by
  have top := count_bound 0 0 height (ordered ids)
  have next := count_bound 1 0 height (ordered ids)
  simp only [Nat.not_lt_zero,if_false] at top next
  dsimp only
  omega

-- At each committed fold, project the original draws to opposite
-- pairs in that domain. Different draws may hit the same pair.
def paired (halfLog : Nat) (draws : List Nat) : List Nat :=
  draws.flatMap fun i =>
    let j := i % (2^halfLog)
    [j,j+2^halfLog]

theorem paired_range (halfLog : Nat) (draws : List Nat) :
    InRange (halfLog+1) (paired halfLog draws) := by
  intro i hi
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hi
  simp at hit
  have lt := Nat.mod_lt j (by exact Nat.pow_pos (a:=2) (n:=halfLog) (by decide))
  rw [Nat.pow_succ]
  omega

-- The padded trace has at least two rows. Four evaluations per row
-- give height log2(n)+2. The last committed layer has four values.
-- The terminal scalar is separate and gets no Merkle opening.
def padded (used reserved : Nat) := max 2 (used+reserved).nextPowerOfTwo

theorem rate_four (used reserved : Nat) :
    2^((padded used reserved).log2 + 2) = padded used reserved * 4 := by
  have power : (padded used reserved).isPowerOfTwo := by
    unfold padded
    rcases Nat.le_total 2 (used+reserved).nextPowerOfTwo with h|h
    · rw [Nat.max_eq_right h]; exact Nat.isPowerOfTwo_nextPowerOfTwo _
    · rw [Nat.max_eq_left h]; exact ⟨1,rfl⟩
  obtain ⟨k,eq⟩ := power
  rw [eq,Nat.log2_two_pow,Nat.pow_add]

def halfLogs (used reserved : Nat) :=
  (List.range' 1 ((padded used reserved).log2+1)).reverse

def rounds (h : Nat → Digests A H) (row : Nat → Nat → A)
    (used reserved skip : Nat) (draws : List Nat) :=
  (halfLogs used reserved).mapM fun k =>
    produce (h (k+1)) (row (k+1)) (k+1) skip (paired k draws)

theorem rounds_eq (h : Nat → Digests A H) (row : Nat → Nat → A)
    (used reserved skip : Nat) (draws : List Nat) :
    rounds h row used reserved skip draws = rounds h row used reserved 0 draws := by
  unfold rounds
  congr 1
  funext k
  exact same _ _ _ _ (paired_range k draws)

#guard (halfLogs 0 0).map (fun k => 2^(k+1)) == [8,4]
#guard (halfLogs 3 2).map (fun k => 2^(k+1)) == [32,16,8,4]

theorem endpoints (used reserved : Nat) :
    let sizes := (halfLogs used reserved).map fun k => 2^(k+1)
    sizes.head? = some (padded used reserved * 4) ∧ sizes.getLast? = some 4 := by
  constructor
  · rw [halfLogs,List.range'_1_concat,List.reverse_append,← rate_four]
    simp [Nat.add_comm 1]
  · rw [halfLogs,List.range'_succ,List.reverse_cons]
    simp

-- A transparent test algebra records absolute leaf positions. Repeated
-- rows, overlapping branches and unsorted requests are all permitted.
private def positions : Digests Nat (List Nat) := ⟨fun p => [p.1],(· ++ ·)⟩
private def exampleRow (i : Nat) := i % 2

#guard (produce positions exampleRow 3 2 [1,3,1,2]).map Packet.path == some [[0],[4,5,6,7]]
#guard (produce positions exampleRow 3 2 [1,3,1,2]).map Packet.rows == some [1,0,1]
#guard (produce positions exampleRow 2 2 [2,0]).map Packet.path == some [[1],[3]]
#guard (produce positions exampleRow 1 2 [0]).map Packet.path == some [[1]]
#guard (produce positions exampleRow 0 2 [0]).map Packet.path == some []
#guard (List.range' 1 255).all fun mask =>
  let ids := (List.range 8).filter fun i => mask.testBit i
  match produce positions exampleRow 3 2 ids with
  | none => false
  | some p =>
    let rest := [[100,99],[101]]
    recover positions 3 ids p.rows (p.path ++ rest) == some (p.commitment,rest)

#print axioms retained_eq
#print axioms root_eq
#print axioms read_eq
#print axioms increasing
#print axioms aliases
#print axioms route_range
#print axioms packet
#print axioms serialized
#print axioms recover_prefix
#print axioms cached_count
#print axioms rebuild_bound
#print axioms rate_four
#print axioms endpoints
#print axioms rounds_eq

-- Account for the actual hash calls even when there is no full tree
-- behind a root. The predicates describe the log of the execution.
-- Only the bytes consumed by an issued parent can contribute a sibling.
private def loggedLevel (node : H → H → Prop) (values : Nat → Option H) :
    List Nat → List H → Prop
  | [], _ => True
  | i::is, bytes =>
    let s := values (i ^^^ 1)
    if i % 2 = 1 ∧ s.isSome then loggedLevel node values is bytes
    else ∀ x, values i = some x → ∀ y rest, other s bytes = some (y,rest) →
      (if i % 2 = 0 then node x y else node y x) ∧ loggedLevel node values is rest

private def loggedPath (h : Digests A H) (node : H → H → Prop) :
    Nat → List Nat → (Nat → Option H) → List H → Prop
  | 0, _, _, _ => True
  | n+1, ids, values, bytes =>
    loggedLevel node values ids bytes ∧
    ∀ next rest, recoverLevel h values ids bytes = some (next,rest) →
      loggedPath h node n (up ids) next rest

def Logged (h : Digests A H) (leaf : Nat → A → Prop) (node : H → H → Prop)
    (height : Nat) (ids : List Nat) (rows : List A) (path : List H) :=
  let ks := ordered ids
  let read := fun i => (ks.zip rows).lookup i
  (∀ i ∈ ks, ∀ x, read i = some x → leaf i x) ∧
    loggedPath h node height ks (fun i => (read i).map fun x => h.leaf (i,x)) path

private def Holds (P : Nat → H → Prop) (values : Nat → Option H) (i : Nat) :=
  ∃ x, values i = some x ∧ P i x

private theorem pull_level {h : Digests A H} {node : H → H → Prop}
    {P Q : Nat → H → Prop}
    (pull : ∀ i x y, node x y → Q i (h.node x y) → P (2*i) x ∧ P (2*i+1) y)
    {known ids : List Nat} {values upper : Nat → Option H} {bytes tail : List H}
    (dom : Domain known values) (present : ∀ i ∈ ids, i ∈ known)
    (sorted : ids.Pairwise (· < ·)) (logged : loggedLevel node values ids bytes)
    (read : recoverLevel h values ids bytes = some (upper,tail)) :
    Domain ((ids.filter (issued known)).map (· / 2)) upper ∧
    ((∀ i ∈ ids, issued known i → Holds Q upper (i/2)) →
      ∀ i ∈ ids, issued known i → Holds P values i ∧
        (i ^^^ 1 ∈ known → Holds P values (i ^^^ 1))) := by
  induction ids generalizing upper bytes with
  | nil =>
    simp [recoverLevel] at read
    obtain ⟨rfl,rfl⟩ := read
    simp [Domain]
  | cons i is ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp present
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ((dom i).mpr here)
    simp only [recoverLevel,hx,Option.bind_eq_bind,Option.bind_some,loggedLevel,dom _] at read logged
    by_cases skip : i % 2 = 1 ∧ i ^^^ 1 ∈ known
    · rw [if_pos skip] at read logged
      have no : issued known i = false := by simp [issued,skip]
      simpa [no] using ih rest sorted logged read
    rw [if_neg skip] at read logged
    have yes : issued known i = true := by simp [issued]; grind
    obtain ⟨⟨y,bs⟩,otherRead,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨next,t⟩,nextRead,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    obtain ⟨pair,bd⟩ := logged x rfl y bs otherRead
    obtain ⟨keys,auth⟩ := ih rest sorted bd nextRead
    constructor
    · intro k
      by_cases eq : k = i/2
      · simp [eq,yes]
      · simpa [eq,yes] using keys k
    intro agree
    have eq := agree i (by simp) yes
    simp only [Holds,if_true,Option.some.injEq] at eq
    obtain ⟨_,rfl,eq⟩ := eq
    have both : P i x ∧ P (i ^^^ 1) y := by
      have parity := sibling i
      unfold combine at eq
      split at eq <;> rename_i par
      · rw [if_pos par] at pair
        simpa only [show 2*(i/2) = i by omega,show i+1 = i ^^^ 1 by omega]
          using pull (i/2) x y pair eq
      · rw [if_neg par] at pair
        simpa only [show 2*(i/2) = i ^^^ 1 by omega,show (i ^^^ 1)+1 = i by omega]
          using (pull (i/2) y x pair eq).symm
    rw [List.forall_mem_cons]
    constructor
    · refine fun _ => ⟨⟨x,hx,both.1⟩,fun mem => ?_⟩
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp ((dom _).mpr mem)
      simp [hz,other] at otherRead
      exact ⟨y,otherRead.1 ▸ hz,both.2⟩
    · apply auth
      intro j hj writes
      have below : j/2 ≠ i/2 := by
        intro same
        have l := lt j hj
        have sib := sibling j
        have a : j % 2 = 1 := by omega
        have b : j ^^^ 1 = i := by omega
        simp [issued,a,b,here] at writes
      simpa [Holds,below] using agree j (by simp [hj]) writes

private theorem pull_path {h : Digests A H} {node : H → H → Prop}
    (P : Nat → Nat → H → Prop)
    (pull : ∀ n i x y, node x y → P n i (h.node x y) →
      P (n+1) (2*i) x ∧ P (n+1) (2*i+1) y)
    {n ids values bytes r tail}
    (dom : Domain ids values) (sorted : ids.Pairwise (· < ·)) (range : InRange n ids)
    (logged : loggedPath h node n ids values bytes)
    (read : recoverPath h n ids values bytes = some (r,tail)) (top : P 0 0 r) :
    ∀ i ∈ ids, Holds (P n) values i := by
  induction n generalizing ids values bytes with
  | zero =>
    rw [recoverPath] at read
    obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    intro i hi
    have zero : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (range i hi))
    subst i
    exact ⟨_,hit,top⟩
  | succ n ih =>
    rw [recoverPath] at read
    obtain ⟨⟨next,rest⟩,step,more⟩ := Option.bind_eq_some_iff.mp read
    rw [loggedPath] at logged
    obtain ⟨keys,auth⟩ := pull_level (pull n) dom (fun _ m => m) sorted logged.1 step
    have valid : Domain (up ids) next := fun k => (keys k).trans (issued_keys ids k)
    have ok := ih valid (increasing _) (up_range range) (logged.2 _ _ step) more
    have cells := auth fun i hi _ =>
      ok (i/2) (mem_ordered.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩))
    intro i hi
    by_cases emit : issued ids i
    · exact (cells i hi emit).1
    simp [issued] at emit
    have even := (cells (i ^^^ 1) emit.2 (by simp [issued,emit.1])).2
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at even
    exact even hi

-- Propagate an invariant indexed by depth from the recovered root to
-- every requested row, using only the parent pairs actually hashed.
theorem recover_logged {h : Digests A H} {node : H → H → Prop} {leaf : Nat → A → Prop}
    {height ids rows path r tail} (logged : Logged h leaf node height ids rows path)
    (accepted : recover h height ids rows path = some (r,tail))
    (P : Nat → Nat → H → Prop) (top : P 0 0 r)
    (pull : ∀ n i x y, node x y → P n i (h.node x y) →
      P (n+1) (2*i) x ∧ P (n+1) (2*i+1) y)
    {i} (hit : i ∈ ids) :
    ∃ x, ((ordered ids).zip rows).lookup i = some x ∧ leaf i x ∧ P height i (h.leaf (i,x)) := by
  by_cases len : (ordered ids).length = rows.length
  · by_cases valid : (ordered ids).all (fun i => decide (i < 2^height)) = true
    · have range : InRange height (ordered ids) :=
        fun i hi => of_decide_eq_true (List.all_eq_true.mp valid i hi)
      simp only [recover,len,valid,guard,if_true,Option.bind_eq_bind] at accepted
      have mem := mem_ordered.mpr hit
      obtain ⟨_,read,ok⟩ := pull_path P pull (lookup_domain h len) (increasing ids)
        range logged.2 accepted top i mem
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp read
      exact ⟨x,hx,logged.1 i mem x hx,ok⟩
    · simp [recover,len,valid,guard] at accepted; contradiction
  · simp [recover,len,guard] at accepted; contradiction

#print axioms recover_logged

-- Change the digest representation without changing recovery, including
-- failures. In particular we can recover an Opening before evaluating it.
section Map
variable {K : Type} {h : Digests A H} {g : Digests A K} {f : H → K}
  (node : ∀ x y, f (h.node x y) = g.node (f x) (f y))

private def mapped (f : H → K) (v : Nat → Option H) (i : Nat) := (v i).map f

private theorem map_other (f : H → K) (s : Option H) (bs : List H) :
    other (s.map f) (bs.map f) = (other s bs).map (Prod.map f (List.map f)) := by
  cases s <;> cases bs <;> rfl

include node in
private theorem map_level (v : Nat → Option H) (ids : List Nat) (bs : List H) :
    recoverLevel g (mapped f v) ids (bs.map f) =
      (recoverLevel h v ids bs).map (Prod.map (mapped f) (List.map f)) := by
  induction ids generalizing bs with
  | nil => rfl
  | cons i is ih =>
    rw [recoverLevel,recoverLevel]
    simp only [mapped,Option.isSome_map,map_other]
    cases vi : v i with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      split
      · exact ih bs
      cases pair : other (v (i ^^^ 1)) bs with
      | none => rfl
      | some z =>
        obtain ⟨y,rest⟩ := z
        simp only [Option.map_some,Option.bind_some,Prod.map]
        rw [ih rest]
        cases step : recoverLevel h v is rest with
        | none => rfl
        | some t =>
          obtain ⟨upper,tail⟩ := t
          simp only [Option.map_some,Option.bind_some,Prod.map,pure,Option.some.injEq,Prod.mk.injEq]
          refine ⟨?_,trivial⟩
          funext k
          simp only [mapped,combine]
          split
          · split <;> simp [node]
          · rfl

include node in
private theorem map_path (v : Nat → Option H) (n : Nat) (ids : List Nat) (bs : List H) :
    recoverPath g n ids (mapped f v) (bs.map f) =
      (recoverPath h n ids v bs).map (Prod.map f (List.map f)) := by
  induction n generalizing v ids bs with
  | zero => rw [recoverPath,recoverPath,mapped]; cases v 0 <;> rfl
  | succ n ih =>
    rw [recoverPath,recoverPath,map_level node]
    cases read : recoverLevel h v ids bs with
    | none => rfl
    | some z =>
      obtain ⟨upper,tail⟩ := z
      exact ih upper (up ids) tail

private theorem leaf_map (leaf : ∀ x, f (h.leaf x) = g.leaf x) (ks : List Nat) (rows : List A) :
    (fun i => ((ks.zip rows).lookup i).map fun x => g.leaf (i,x)) =
      mapped f (fun i => ((ks.zip rows).lookup i).map fun x => h.leaf (i,x)) := by
  funext i
  simp [mapped,Function.comp_def,leaf]

include node in
theorem map_recover (leaf : ∀ x, f (h.leaf x) = g.leaf x)
    (n : Nat) (ids : List Nat) (rows : List A) (bs : List H) :
    recover g n ids rows (bs.map f) =
      (recover h n ids rows bs).map (Prod.map f (List.map f)) := by
  unfold recover
  dsimp only
  by_cases len : (ordered ids).length = rows.length
  · by_cases valid : (ordered ids).all (fun i => decide (i < 2^n)) = true
    · simp only [len,valid,guard,if_true,Option.bind_eq_bind]
      rw [leaf_map leaf,map_path node]; rfl
    · simp [guard,valid,len]; rfl
  · simp [guard,len]; rfl

private theorem trivial_level (values : Nat → Option H) (ids : List Nat) (bs : List H) :
    loggedLevel (fun _ _ => True) values ids bs := by
  induction ids generalizing bs with
  | nil => trivial
  | cons _ _ ih => rw [loggedLevel]; split <;> simp [ih]

private theorem trivial_path (h : Digests A H) (n : Nat) (ids : List Nat)
    (values : Nat → Option H) (bs : List H) :
    loggedPath h (fun _ _ => True) n ids values bs := by
  induction n generalizing ids values bs with
  | zero => trivial
  | succ n ih => exact ⟨trivial_level ..,fun _ _ _ => ih ..⟩

variable {P : H → Prop} {N : K → K → Prop}
    (seen : ∀ x y, P (h.node x y) → N (f x) (f y))

include seen in
private theorem logged_level_map {known ids : List Nat} {v upper : Nat → Option H}
    {bs tail : List H}
    (dom : Domain known v) (present : ∀ i ∈ ids, i ∈ known)
    (sorted : ids.Pairwise (· < ·)) (read : recoverLevel h v ids bs = some (upper,tail))
    (all : ∀ i ∈ ids, issued known i → Holds (fun _ => P) upper (i/2)) :
    loggedLevel N (mapped f v) ids (bs.map f) := by
  induction ids generalizing upper bs with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp present
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ((dom i).mpr here)
    simp only [recoverLevel,hx,Option.bind_eq_bind,Option.bind_some,dom _] at read
    rw [loggedLevel]
    simp only [mapped,Option.isSome_map,dom _]
    by_cases skip : i % 2 = 1 ∧ i ^^^ 1 ∈ known
    · rw [if_pos skip] at read ⊢
      exact ih rest sorted read (fun j hit => all j (List.mem_cons_of_mem _ hit))
    rw [if_neg skip] at read ⊢
    have yes : issued known i = true := by simp [issued]; grind
    obtain ⟨⟨y,left⟩,siblingRead,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨next,t⟩,step,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    have head := all i (by simp) yes
    simp only [Holds,if_true,Option.some.injEq] at head
    obtain ⟨_,rfl,ok⟩ := head
    simp only [hx,map_other,siblingRead,Option.map_some,Option.some.injEq,Prod.map,Prod.mk.injEq]
    rintro _ rfl _ _ ⟨rfl,rfl⟩
    constructor
    · unfold combine at ok
      split at ok <;> rename_i parity
      · rw [if_pos parity]; exact seen _ _ ok
      · rw [if_neg parity]; exact seen _ _ ok
    · apply ih rest sorted step
      intro j hj writes
      have below : j/2 ≠ i/2 := by
        intro same
        have l := lt j hj
        have sib := sibling j
        have a : j % 2 = 1 := by omega
        have b : j ^^^ 1 = i := by omega
        simp [issued,a,b,here] at writes
      simpa [Holds,below] using all j (List.mem_cons_of_mem _ hj) writes

variable (pull : ∀ x y, P (h.node x y) → P x ∧ P y)

include node seen pull in
private theorem logged_path_map {n : Nat} {ids : List Nat} {v : Nat → Option H}
    {bs tail : List H} {root : H}
    (dom : Domain ids v) (sorted : ids.Pairwise (· < ·)) (range : InRange n ids)
    (read : recoverPath h n ids v bs = some (root,tail)) (top : P root) :
    loggedPath g N n ids (mapped f v) (bs.map f) := by
  induction n generalizing ids v bs with
  | zero => trivial
  | succ n ih =>
    rw [recoverPath] at read
    obtain ⟨⟨next,rest⟩,step,more⟩ := Option.bind_eq_some_iff.mp read
    have keys := (pull_level (P:=fun _ => P) (Q:=fun _ => P)
      (fun _ x y _ => pull x y) dom (fun _ m => m) sorted (trivial_level ..) step).1
    have valid : Domain (up ids) next := fun k => (keys k).trans (issued_keys ids k)
    have parents := pull_path (fun _ _ => P) (fun _ _ x y _ => pull x y)
      valid (increasing _) (up_range range) (trivial_path ..) more top
    rw [loggedPath]
    constructor
    · exact logged_level_map seen dom (fun _ m => m) sorted step fun i hi _ =>
        parents (i/2) (mem_ordered.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩))
    · intro upper after result
      rw [map_level node,step] at result
      cases result
      exact ih valid (increasing _) (up_range range) more

-- The converse needed by a byte collector. A root property inherited
-- by both children reaches every requested leaf and every issued parent.
include node seen pull in
theorem logged_map {L : Nat → A → Prop}
    (leaf : ∀ x, f (h.leaf x) = g.leaf x)
    (cell : ∀ i x, P (h.leaf (i,x)) → L i x)
    {n ids rows bs root tail}
    (read : recover h n ids rows bs = some (root,tail)) (top : P root) :
    Logged g L N n ids rows (bs.map f) := by
  by_cases len : (ordered ids).length = rows.length
  · by_cases valid : (ordered ids).all (fun i => decide (i < 2^n)) = true
    · have range : InRange n (ordered ids) :=
        fun i hi => of_decide_eq_true (List.all_eq_true.mp valid i hi)
      simp only [recover,len,valid,guard,if_true,Option.bind_eq_bind] at read
      have dom := lookup_domain h len
      constructor
      · intro i hi x hit
        obtain ⟨_,entry,ok⟩ := pull_path (fun _ _ => P) (fun _ _ x y _ => pull x y)
          dom (increasing _) range (trivial_path ..) read top i hi
        dsimp only at hit entry
        rw [hit] at entry
        cases entry
        exact cell i x ok
      · rw [leaf_map leaf]
        exact logged_path_map node seen pull dom (increasing _) range read top
    · simp [recover,len,valid,guard] at read; contradiction
  · simp [recover,len,guard] at read; contradiction

#print axioms map_recover
#print axioms logged_map
end Map

-- Bound the cost of evaluating a recovered digest. The sibling
-- supplied by the path is opaque. A parent can at most double the
-- current cost plus one, even when the batch leaves a path suffix.
section Cost
variable {h : Digests A H} (cost : H → Nat)
  (node : ∀ x y, cost (h.node x y) ≤ cost x + cost y + 1)

include node in
private theorem cost_level {v upper : Nat → Option H} {ids bs tail limit}
    (values : ∀ i x, v i = some x → cost x + 1 ≤ limit)
    (pos : 0 < limit) (closed : ∀ x ∈ bs, cost x = 0)
    (ok : recoverLevel h v ids bs = some (upper,tail)) :
    (∀ k x, upper k = some x → cost x + 1 ≤ 2*limit) ∧
    (∀ x ∈ tail, cost x = 0) := by
  induction ids generalizing upper bs with
  | nil =>
    rw [recoverLevel] at ok
    cases ok
    exact ⟨by simp,closed⟩
  | cons i is ih =>
    rw [recoverLevel] at ok
    obtain ⟨x,here,ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok
    · exact ih closed ok
    obtain ⟨⟨y,rest⟩,sib,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨next,bytes⟩,read,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    have side : cost y + 1 ≤ limit ∧ ∀ x ∈ rest, cost x = 0 := by
      cases s : v (i ^^^ 1) with
      | some z =>
        rw [s,other] at sib
        cases sib
        exact ⟨values _ _ s,closed⟩
      | none =>
        cases bs with
        | nil => rw [s,other] at sib; contradiction
        | cons z zs =>
          rw [s,other] at sib
          cases sib
          obtain ⟨zero,tail⟩ := List.forall_mem_cons.mp closed
          exact ⟨by omega,tail⟩
    obtain ⟨below,left⟩ := ih side.2 read
    refine ⟨?_,left⟩
    intro k z found
    dsimp only at found
    split at found
    · cases found
      have := values _ _ here
      unfold combine
      split
      · have := node x y; omega
      · have := node y x; omega
    · exact below _ _ found

include node in
private theorem cost_path {v : Nat → Option H} {n ids bs result tail level}
    (values : ∀ i x, v i = some x → cost x + 1 ≤ 2^(level+1))
    (closed : ∀ x ∈ bs, cost x = 0)
    (ok : recoverPath h n ids v bs = some (result,tail)) :
    cost result + 1 ≤ 2^(level+n+1) := by
  induction n generalizing v ids bs level with
  | zero =>
    rw [recoverPath] at ok
    obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact values _ _ hit
  | succ n ih =>
    rw [recoverPath] at ok
    obtain ⟨⟨next,rest⟩,step,read⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨upper,suffix⟩ := cost_level cost node values (Nat.two_pow_pos _) closed step
    rw [show level+n.succ = level+1+n by omega]
    exact ih (level := level+1) (by rw [Nat.pow_succ']; exact upper) suffix read

include node in
theorem recover_cost (leaf : ∀ x, cost (h.leaf x) ≤ 1)
    {height ids rows bs result tail}
    (closed : ∀ x ∈ bs, cost x = 0)
    (ok : recover h height ids rows bs = some (result,tail)) :
    cost result + 1 ≤ 2^(height+1) := by
  obtain ⟨_,_,after⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp after
  rw [← Nat.zero_add height]
  apply cost_path cost node _ closed read
  intro i x hit
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact Nat.succ_le_succ (leaf _)

#print axioms recover_cost
end Cost

-- Sort and deduplicate the recovery addresses once. At each level
-- siblings are adjacent, so emitting their parent just once leaves
-- the next level strictly ordered. Only lone nodes consume a digest.
private abbrev Nodes (H : Type) := List (Nat × H)
private abbrev Scanned (H : Type) := Option (Nodes H × List H)

private def pushNode (i : Nat) (x : H) (rest : Scanned H) : Scanned H :=
  rest.map fun (xs,bs) => ((i,x)::xs,bs)

private def scanLevel (h : Digests A H) : Nodes H → List H → Scanned H
  | [],bs => some ([],bs)
  | [(i,x)],bs => match bs with
    | [] => none
    | y::ys => some ([(i/2,combine h i x y)],ys)
  | (i,x)::(j,y)::tail,bs =>
    if i/2 = j/2 then pushNode (i/2) (h.node x y) (scanLevel h tail bs)
    else match bs with
      | [] => none
      | z::zs => pushNode (i/2) (combine h i x z) (scanLevel h ((j,y)::tail) zs)

private def scanPath (h : Digests A H) : Nat → Nodes H → List H → Option (H × List H)
  | 0,xs,bs => (xs.lookup 0).map fun x => (x,bs)
  | n+1,xs,bs => do
    let (parents,rest) ← scanLevel h xs bs
    scanPath h n parents rest

def scan (h : Digests A H) (height : Nat) (ids : List Nat)
    (rows : List A) (path : List H) : Option (H × List H) := do
  let ks := ordered ids
  guard (ks.length = rows.length)
  guard (ks.all fun i => decide (i < 2^height))
  scanPath h height ((ks.zip rows).map fun p => (p.1,h.leaf p)) path

-- When consuming a suffix, the old map may still contain the
-- processed prefix. None of those entries shares a remaining parent.
private def Ready (current : Nat → Option H) (xs : Nodes H) :=
  ∀ i ∈ xs.map Prod.fst, ∀ k, i/2 = k/2 → current k = xs.lookup k

private theorem discard {current : Nat → Option H} {xs ys : Nodes H}
    (ok : Ready current (xs ++ ys))
    (sep : ∀ i ∈ xs.map Prod.fst, ∀ j ∈ ys.map Prod.fst, i/2 < j/2) :
    Ready current ys := by
  intro i hi k eq
  rw [ok i (by simp [hi]) k eq,List.lookup_append]
  have gone : xs.lookup k = none := List.lookup_eq_none_iff.mpr (by
    intro u hu
    have := sep u.1 (List.mem_map_of_mem hu) i hi
    simp only [bne_iff_ne]; omega)
  rw [gone]; rfl

private theorem up_cons {i : Nat} {ids : List Nat}
    (sep : ∀ j ∈ ids, i/2 < j/2) : up (i::ids) = i/2 :: up ids := by
  have ord : (i/2 :: up ids).Pairwise (· < ·) := by
    refine List.pairwise_cons.mpr ⟨?_,increasing _⟩
    intro k hk
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp (mem_ordered.mp hk)
    exact sep _ mem
  have left : (up (i::ids)).Pairwise (· < ·) := increasing _
  apply List.Perm.eq_of_sorted (fun _ _ _ _ a b => (Nat.lt_asymm a b).elim) left ord
  apply List.perm_iff_count.mpr
  intro k
  rw [List.Nodup.count (left.imp Nat.ne_of_lt),List.Nodup.count (ord.imp Nat.ne_of_lt)]
  simp [up]

-- Each level must agree on failure or return the same map of
-- parent digests in the same order with the same path suffix.
private inductive Correspond : List Nat → Option ((Nat → Option H) × List H) → Scanned H → Prop where
  | failed (ks) : Correspond ks none none
  | done (ys : Nodes H) (tail : List H) :
      Correspond (ys.map Prod.fst) (some (fun i => ys.lookup i,tail)) (some (ys,tail))

private theorem rise {ks : List Nat} {slow : Option ((Nat → Option H) × List H)} {fast : Scanned H}
    (k : Nat) (x : H) (below : Correspond ks slow fast) :
    Correspond (k::ks) (do
      let (upper,tail) ← slow
      return (fun i => if i = k then some x else upper i,tail))
      (pushNode k x fast) := by
  cases below with
  | failed => exact .failed _
  | done ys tail =>
    have eq : (fun i => if i = k then some x else ys.lookup i) =
        (fun i => ((k,x)::ys).lookup i) := by
      funext i
      by_cases same : i = k
      · simp [List.lookup,same]
      · simp [List.lookup,same,show (i == k) = false by simp [same]]
    simp only [Option.bind_eq_bind,Option.bind_some,pure,eq]
    exact .done ((k,x)::ys) tail

private theorem lone (h : Digests A H) (current : Nat → Option H) (i : Nat) (x : H)
    (xs : Nodes H) (bs : List H)
    (ok : Ready current ((i,x)::xs))
    (sep : ∀ j ∈ xs.map Prod.fst, i/2 < j/2) :
    recoverLevel h current (i::xs.map Prod.fst) bs =
      match bs with
      | [] => none
      | y::ys => do
        let (upper,tail) ← recoverLevel h current (xs.map Prod.fst) ys
        return (fun k => if k = i/2 then some (combine h i x y) else upper k,tail) := by
  have here : current i = some x := by rw [ok i (by simp) i rfl]; simp [List.lookup]
  have missing : current (i ^^^ 1) = none := by
    rw [ok i (by simp) _ (sibling i).1.symm]
    apply List.lookup_eq_none_iff.mpr
    intro v hv
    have := sibling i
    simp only [bne_iff_ne]
    rcases List.mem_cons.mp hv with rfl | rest
    · simp only; omega
    · have := sep v.1 (List.mem_map_of_mem rest); omega
  cases bs <;> simp [recoverLevel,here,missing,other]

private theorem together (h : Digests A H) (current : Nat → Option H)
    (i j : Nat) (x y : H) (xs : Nodes H) (bs : List H)
    (ok : Ready current ((i,x)::(j,y)::xs)) (lt : i < j) (pair : i/2 = j/2) :
    recoverLevel h current (i::j::xs.map Prod.fst) bs = (do
      let (upper,tail) ← recoverLevel h current (xs.map Prod.fst) bs
      return (fun k => if k = i/2 then some (h.node x y) else upper k,tail)) := by
  have here : current i = some x := by rw [ok i (by simp) i rfl]; simp [List.lookup]
  have there : current j = some y := by
    rw [ok i (by simp) j pair]
    simp [List.lookup,show (j == i) = false by simp [Nat.ne_of_gt lt]]
  have s := sibling i
  have t := sibling j
  have left : i ^^^ 1 = j := by omega
  have right : j ^^^ 1 = i := by omega
  have skip (bs : List H) : recoverLevel h current (j::xs.map Prod.fst) bs =
      recoverLevel h current (xs.map Prod.fst) bs := by
    rw [recoverLevel]
    simp [here,there,right,show j%2=1 by omega]
  rw [recoverLevel]
  simp [here,there,left,other,combine,skip,show i%2=0 by omega]

private theorem grouped (h : Digests A H) (current : Nat → Option H) (xs : Nodes H) (bs : List H)
    (ok : Ready current xs) (sorted : (xs.map Prod.fst).Pairwise (· < ·)) :
    Correspond (up (xs.map Prod.fst)) (recoverLevel h current (xs.map Prod.fst) bs)
      (scanLevel h xs bs) := by
  induction xs, bs using scanLevel.induct with
  | case1 bs => exact .done [] bs
  | case2 i x =>
    rw [List.map_cons,lone _ _ _ _ _ _ ok (by simp)]
    exact .failed _
  | case3 i x y ys =>
    rw [List.map_cons,lone _ _ _ _ _ _ ok (by simp),up_cons (by simp)]
    exact rise _ _ (.done [] ys)
  | case4 i x j y xs bs pair ih =>
    simp only [List.map_cons,List.pairwise_cons,List.forall_mem_cons] at sorted
    obtain ⟨⟨lt,_⟩,above,rest⟩ := sorted
    have sep : ∀ k ∈ xs.map Prod.fst, i/2 < k/2 :=
      fun k mem => by have := above k mem; omega
    have keep := discard (xs:=[(i,x),(j,y)]) (ys:=xs) ok (by
      simp only [List.map_cons,List.map_nil,List.forall_mem_cons,List.not_mem_nil,
        false_implies,implies_true]
      exact ⟨sep,by rwa [← pair],trivial⟩)
    have keys : up (i::j::xs.map Prod.fst) = up (i::xs.map Prod.fst) := by
      apply aliases; intro k; simp [pair]
    rw [List.map_cons,List.map_cons,keys,up_cons sep,together _ _ _ _ _ _ _ _ ok lt pair,
      scanLevel.eq_def]
    simp only [if_pos pair]
    exact rise _ _ (ih keep rest)
  | case5 i x j y xs ne =>
    simp only [List.map_cons,List.pairwise_cons,List.forall_mem_cons] at sorted
    have sep : ∀ k ∈ ((j,y)::xs).map Prod.fst, i/2 < k/2 := by
      simp only [List.map_cons,List.forall_mem_cons]
      exact ⟨by omega,fun k mem => by have := sorted.2.1 k mem; omega⟩
    rw [List.map_cons,lone _ _ _ _ _ _ ok sep,scanLevel,if_neg ne]
    exact .failed _
  | case6 i x j y xs ne z zs ih =>
    rw [List.map_cons,List.pairwise_cons] at sorted
    have sep : ∀ k ∈ ((j,y)::xs).map Prod.fst, i/2 < k/2 := by
      simp only [List.map_cons,List.forall_mem_cons] at sorted ⊢
      have later := (List.pairwise_cons.mp sorted.2).1
      exact ⟨by omega,fun k mem => by have := later k mem; omega⟩
    have keep := discard (xs:=[(i,x)]) (ys:=(j,y)::xs) ok (by simpa using sep)
    rw [List.map_cons,lone _ _ _ _ _ _ ok sep,up_cons sep,scanLevel,if_neg ne]
    exact rise _ _ (ih keep sorted.2)

private theorem scan_path (h : Digests A H) (height : Nat) (xs : Nodes H) (bs : List H)
    (sorted : (xs.map Prod.fst).Pairwise (· < ·)) :
    recoverPath h height (xs.map Prod.fst) (fun k => xs.lookup k) bs =
      scanPath h height xs bs := by
  induction height generalizing xs bs with
  | zero => rfl
  | succ n ih =>
    rw [recoverPath,scanPath]
    have step := grouped h (fun k => xs.lookup k) xs bs (fun _ _ _ _ => rfl) sorted
    have ord : (up (xs.map Prod.fst)).Pairwise (· < ·) := increasing _
    generalize up (xs.map Prod.fst) = ks at ord step ⊢
    generalize recoverLevel h (fun k => xs.lookup k) (xs.map Prod.fst) bs = slow at step ⊢
    generalize scanLevel h xs bs = fast at step ⊢
    cases step with
    | failed => rfl
    | done ys rest => exact ih ys rest ord

private theorem leaves (h : Digests A H) (xs : List (Nat × A)) :
    (fun k => (xs.lookup k).map fun x => h.leaf (k,x)) =
    (fun k => (xs.map fun p => (p.1,h.leaf p)).lookup k) := by
  funext k
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i,x⟩ := p
    by_cases same : k = i
    · simp [same,List.lookup]
    · simpa [List.lookup,show (k == i) = false by simp [same]] using ih

-- This compiler rewrite applies to arbitrary cells, digest operations
-- and paths. It covers the symbolic opening used by MerkleCalls too.
@[csimp] theorem scan_eq : @recover = @scan := by
  funext A H h height ids rows path
  let ks := ordered ids
  by_cases live : (ordered ids).length = rows.length
  · let xs := (ks.zip rows).map fun p => (p.1,h.leaf p)
    have keys : xs.map Prod.fst = ks := by
      simp only [xs,List.map_map]
      exact List.map_fst_zip (Nat.le_of_eq live)
    have run := scan_path h height xs path (by rw [keys]; exact increasing _)
    rw [keys] at run
    simp only [recover,scan,leaves]
    exact congrArg (fun f => do
      guard ((ordered ids).length = rows.length)
      guard ((ordered ids).all fun i => decide (i < 2^height))
      f) run
  · simp [recover,scan,guard,live]
    rfl

#print axioms scan_eq

-- A batch reader only needs the number of sibling digests. Count a
-- lone child once and each adjacent pair zero times, visiting each
-- parent once at the next level.
private def countLevel : List Nat → List Nat × Nat
  | [] => ([],0)
  | [i] => ([i/2],1)
  | i::j::ks =>
    if i/2 = j/2 then
      let t := countLevel ks
      (i/2::t.1,t.2)
    else
      let t := countLevel (j::ks)
      (i/2::t.1,t.2+1)

private theorem skip_missing {prefixKeys tail : List Nat}
    (sep : ∀ i ∈ prefixKeys, ∀ j ∈ tail, i/2 < j/2) :
    missing (prefixKeys ++ tail) tail = missing tail tail := by
  suffices ∀ xs ⊆ tail, missing (prefixKeys ++ tail) xs = missing tail xs from
    this tail (List.Subset.refl _)
  intro xs sub
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have fresh : x ^^^ 1 ∉ prefixKeys := by
      intro hit
      have := sep _ hit x (sub List.mem_cons_self)
      rw [(sibling x).1] at this
      exact Nat.lt_irrefl _ this
    have later := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    simp only [missing] at later ⊢
    rw [List.filterMap_cons,List.filterMap_cons]
    simp only [later]
    simp [fresh]

private theorem countLevel_eq (xs : List Nat) (sorted : xs.Pairwise (· < ·)) :
    countLevel xs = (up xs,(missing xs xs).length) := by
  induction xs using countLevel.induct with
  | case1 => rfl
  | case2 i =>
    have ne : i ^^^ 1 ≠ i := by have := sibling i; omega
    rw [countLevel,up_cons (by simp)]
    simp [missing,ne]
    rfl
  | case3 i j ks pair ih =>
    simp only [List.pairwise_cons,List.forall_mem_cons] at sorted
    obtain ⟨⟨lt,_⟩,above,rest⟩ := sorted
    have sep : ∀ k ∈ ks, i/2 < k/2 := fun k mem => by have := above k mem; omega
    have keys : up (i::j::ks) = up (i::ks) := by apply aliases; intro k; simp [pair]
    have left : i ^^^ 1 = j := by have := sibling i; omega
    have right : j ^^^ 1 = i := by have := sibling j; omega
    have misses := skip_missing (prefixKeys:=[i,j]) (tail:=ks) (by
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
      exact ⟨sep,by rwa [← pair],trivial⟩)
    change missing (i::j::ks) ks = _ at misses
    rw [countLevel,if_pos pair,ih rest,keys,up_cons sep]
    unfold missing at misses ⊢
    simp only [List.mem_cons] at misses
    simp only [List.filterMap_cons,left,right,List.mem_cons,true_or,or_true,if_true,misses]
  | case4 i j ks ne ih =>
    obtain ⟨⟨lt,_⟩,ord⟩ := (show (i<j ∧ ∀ k ∈ ks, i<k) ∧ (j::ks).Pairwise (· < ·)
      from by simpa only [List.pairwise_cons,List.forall_mem_cons] using sorted)
    have sep : ∀ k ∈ j::ks, i/2 < k/2 := by
      rw [List.forall_mem_cons]
      exact ⟨by omega,fun k mem => by have := (List.pairwise_cons.mp ord).1 k mem; omega⟩
    have miss : i ^^^ 1 ∉ i::j::ks := by
      have := sibling i
      intro hit
      rcases List.mem_cons.mp hit with eq|mem
      · omega
      · have := sep _ mem; omega
    have misses := skip_missing (prefixKeys:=[i]) (tail:=j::ks) (by simpa using sep)
    change missing (i::j::ks) (j::ks) = _ at misses
    rw [countLevel,if_neg ne,ih ord,up_cons sep]
    unfold missing at misses ⊢
    conv => rhs; rw [List.filterMap_cons,if_neg miss]
    simp only [misses,List.length_cons]

def routeSize : Nat → List Nat → Nat
  | 0,_ => 0
  | n+1,ks =>
    let (ps,m) := countLevel ks
    m + routeSize n ps

theorem routeSize_eq (level n : Nat) (ks : List Nat) (sorted : ks.Pairwise (· < ·)) :
    (route level n ks).length = routeSize n ks := by
  induction n generalizing ks level with
  | zero => rfl
  | succ n ih =>
    rw [route,List.length_append,List.length_map,routeSize,countLevel_eq _ sorted]
    rw [ih (level+1) (up ks) (increasing _)]

#print axioms routeSize_eq
end No.Merkle.Batch
