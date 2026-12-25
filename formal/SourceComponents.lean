import FactorLabels
import SignedSource

/- Project original argument occurrences before any arithmetic rewrites.
   Literals supply values but do not connect factors. Repeated variables
   instead use the same original coordinate in every occurrence. -/
namespace No.AnswerSupport.Components
open SignedText
open Separator.Incidence (classes arrayClasses arrayClasses_eq lookup distinct)

structure Partition where
  owner : Nat → Nat
  tag : Atom → Nat

def reads : Expr → List Nat
  | .arg i => [i]
  | .lit _ => []
  | .bin _ l r => reads l ++ reads r

private def free (a : Arg) := if a.value.isSome then none else some a.origin

def origin (q : Query) (i : Nat) := q.args[i]?.bind free

-- Collect free positions directly from the typed operands, in the
-- original order. A widening does not introduce a position of its own.
private def inputs (q : Query) : Operand → List Nat → List Nat
  | .arg i _, tail => match origin q i with
    | none => tail
    | some j => j::tail
  | .lit .., tail => tail
  | .widen x, tail => inputs q x tail
  | .bin _ _ x y, tail => inputs q x (inputs q y tail)

def ports (q : Query) (t : Atom) := inputs q t.lhs (inputs q t.rhs [])

theorem ports_eq (q : Query) (t : Atom) :
    ports q t = (reads t.left ++ reads t.right).filterMap (origin q) := by
  have gather (x : Operand) (tail) :
      inputs q x tail = (reads x.erase).filterMap (origin q) ++ tail := by
    induction x generalizing tail with
    | arg i _ => cases h : origin q i <;> simp [inputs,h,Operand.erase,reads]
    | lit => rfl
    | widen _ ih => exact ih _
    | bin _ _ _ _ hl hr => simp [inputs,hl,hr,Operand.erase,reads]
  simp [ports,Atom.left,Atom.right,gather]

-- The first free argument owns constant-only tests and fixed columns.
-- With no free arguments, all positions belong to a single component.
private def first (q : Query) := (q.args.findSome? free).getD 0

private def labeling (q : Query) (table : Array Nat) (fallback : Nat) : Partition :=
  ⟨fun i => lookup table ((origin q i).getD fallback),
   fun t => lookup table ((ports q t).headD fallback)⟩

def partition (q : Query) := labeling q (arrayClasses q.args.size (ports q) q.atoms) (first q)

-- Only the free coordinates and the ordered port lists affect the
-- partition. In particular, two different literal values may reuse it.
theorem partition_congr {q r : Query} (size : q.args.size = r.args.size)
    (same : ∀ i, origin q i = origin r i)
    (edges : q.atoms.map (ports q) = r.atoms.map (ports r)) : partition q = partition r := by
  have projected : q.args.map free = r.args.map free := by
    apply Array.ext (by simp [size])
    intro i h k
    have hi : i < q.args.size := by simpa using h
    have hk : i < r.args.size := by simpa using k
    simpa [origin,hi,hk] using same i
  have head : first q = first r := by
    have h := congrArg (fun xs => (Array.findSome? id xs).getD 0) projected
    simpa [first,Array.findSome?_map,Function.comp_def] using h
  have table (s : Query) : arrayClasses s.args.size (ports s) s.atoms =
      arrayClasses s.args.size id (s.atoms.map (ports s)) := by
    rw [arrayClasses_eq,arrayClasses_eq,classes,classes,Array.toList_map,List.foldr_map]
    rfl
  have terms : ports q = ports r := by funext t; simp only [ports_eq,funext same]
  simp only [partition,labeling,table q,table r]
  rw [edges,size,head,funext same,terms]

-- Only allocate the component keys when the owners actually differ.
def disconnected (q : Query) : Option Partition :=
  let table := arrayClasses q.args.size (ports q) q.atoms
  let fallback := first q
  let label := lookup table fallback
  if q.args.all (fun a => lookup table ((free a).getD fallback) == label) then none
  else some (labeling q table fallback)

-- The natural separator's distinct keeps final occurrences. Reverse
-- twice to enumerate components by their first original coordinate.
def keys (q : Query) (d : Partition) :=
  (distinct ((List.range q.args.size).map d.owner).reverse).reverse

def part (q : Query) (d : Partition) (k : Nat) : Query :=
  {q with atoms := q.atoms.filter fun a => d.tag a == k}

theorem part_args (q d k) : (part q d k).args = q.args := rfl

theorem keys_nodup (q d) : (keys q d).Nodup :=
  (List.reverse_perm _).nodup_iff.mpr (Separator.Incidence.distinct_nodup _)

theorem key_mem {q : Query} {d : Partition} {i : Nat} (h : i < q.args.size) :
    d.owner i ∈ keys q d := by
  exact List.mem_reverse.mpr (Separator.Incidence.mem_distinct.mpr (List.mem_reverse.mpr
    (List.mem_map_of_mem (List.mem_range.mpr h))))

theorem restrict {q d k a} (h : Statement q a) : Statement (part q d k) a :=
  ⟨h.1,h.2.1,fun t mem => h.2.2 t (Array.mem_filter.mp mem).1⟩

variable {q : Query} {t : Atom} {i : Nat} {a : Array Int}

theorem mem_keys {d : Partition} {k : Nat} :
    k ∈ keys q d ↔ ∃ j < q.args.size, d.owner j = k := by
  simp only [keys,List.mem_reverse,Separator.Incidence.mem_distinct,List.mem_map,List.mem_range]

-- Choosing a default does not create an extra key. Even a fixed first
-- position has the same owner as the first free coordinate.
private theorem zero_owner (q : Query) :
    (partition q).owner 0 = lookup (classes q.args.size (ports q) q.atoms.toList) (first q) := by
  simp only [partition,labeling,arrayClasses_eq,first,origin,←Array.getElem?_toList,
    ←Array.findSome?_toList]
  cases q.args.toList with
  | nil => rfl
  | cons a xs =>
    cases h : free a <;> simp [h]

private theorem single_owner (q : Query) (d : Partition) :
    (keys q d).length < 2 ↔ ∀ i < q.args.size, d.owner i = d.owner 0 := by
  constructor
  · intro few i bound
    have x := key_mem (d:=d) bound
    have y := key_mem (q:=q) (d:=d) (i:=0) (by omega)
    cases h : keys q d with
    | nil => simp [h] at x
    | cons head rest =>
      have empty : rest = [] := by simp [h] at few; exact List.length_eq_zero_iff.mp (by omega)
      simp [h,empty] at x y
      exact x.trans y.symm
  · intro same
    have eq (k) (mem : k ∈ keys q d) : k = d.owner 0 := by
      obtain ⟨i,hit,rfl⟩ := mem_keys.mp mem
      exact same _ hit
    have nodup := keys_nodup q d
    cases h : keys q d with
    | nil => decide
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have xy := (eq x (by simp [h])).trans (eq y (by simp [h])).symm
        simp [h,xy] at nodup

theorem disconnected_eq (q : Query) :
    disconnected q = if 2 ≤ (keys q (partition q)).length then some (partition q) else none := by
  let table := arrayClasses q.args.size (ports q) q.atoms
  let uniform := q.args.all (fun a => lookup table ((free a).getD (first q)) == lookup table (first q))
  have same : uniform = true ↔ (keys q (partition q)).length < 2 := by
    rw [single_owner]
    simp only [uniform,Array.all_eq_true_iff_forall_mem,beq_iff_eq]
    constructor
    · intro all i hi
      rw [zero_owner]
      simpa only [partition,labeling,origin,Array.getElem?_eq_getElem hi,Option.bind_some,table,
        arrayClasses_eq] using all _ (Array.mem_iff_getElem?.mpr ⟨i,Array.getElem?_eq_getElem hi⟩)
    · intro all a mem
      obtain ⟨i,h⟩ := Array.mem_iff_getElem?.mp mem
      have eq := all i (Array.getElem?_eq_some_iff.mp h).choose
      rw [zero_owner] at eq
      simpa only [partition,labeling,origin,h,Option.bind_some,table,arrayClasses_eq] using eq
  change (if uniform then none else some (partition q)) = _
  simp only [same]
  split <;> split <;> first | rfl | omega

#print axioms partition_congr
#print axioms disconnected_eq

theorem fixed_owner (h : origin q i = none) :
    (partition q).owner i = (partition q).owner 0 := by
  rw [zero_owner]
  simp [partition,labeling,arrayClasses_eq,h]

theorem constant_tag (h : ports q t = []) :
    (partition q).tag t = (partition q).owner 0 := by
  rw [zero_owner]
  simp [partition,labeling,arrayClasses_eq,h]

theorem tag_mem (nonempty : keys q (partition q) ≠ []) (t : Atom) :
    (partition q).tag t ∈ keys q (partition q) := by
  cases hit : ports q t with
  | nil =>
    obtain ⟨k,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨j,bound,_⟩ := mem_keys.mp mem
    rw [constant_tag hit]
    exact key_mem (by omega)
  | cons k ks =>
    have port : k ∈ ports q t := by simp [hit]
    rw [ports_eq] at port
    obtain ⟨j,_,got⟩ := List.mem_filterMap.mp port
    obtain ⟨_,seen,_⟩ := Option.bind_eq_some_iff.mp got
    have eq : (partition q).tag t = (partition q).owner j := by
      simp [partition,labeling,arrayClasses_eq,hit,got]
    rw [eq]
    exact key_mem (Array.getElem?_eq_some_iff.mp seen).choose

-- Original literals are not vertices. Every free occurrence points to
-- a live canonical address, including aliases in a computed argument.
def Live (q : Query) (i : Nat) := origin q i = some i

abbrev Path (q : Query) := Separator.Incidence.Reach (Live q) (ports q) q.atoms.toList

theorem source_live {arg : Arg} (hit : q.args[i]? = some arg)
    (idx : arg.origin = i) (openSlot : arg.value = none) : Live q i := by
  simp [Live,origin,hit,free,idx,openSlot]

private theorem ports_unchanged (q : Query) (atoms) :
    ports {q with atoms} = ports q := by
  funext t
  simp only [ports_eq]
  rfl

-- Extra observations preserve the old paths exactly if every new
-- factor can already be traversed through original occurrences.
theorem append_paths (q : Query) (extra : Array Atom)
    (cover : ∀ t ∈ extra, ∀ x ∈ ports q t, ∀ y ∈ ports q t, Path q x y) (x y : Nat) :
    Path {q with atoms := q.atoms ++ extra} x y ↔ Path q x y := by
  simp only [Path,ports_unchanged,Array.toList_append]
  constructor
  · intro link
    induction link with
    | stay hit => exact .stay hit
    | hop hit a b =>
      rcases List.mem_append.mp hit with old | new
      · exact .hop old a b
      · exact cover _ (Array.mem_toList_iff.mp new) _ a _ b
    | trans _ _ l r => exact .trans l r
  · intro link
    exact link.extend (fun _ h => List.mem_append_left _ h)

private theorem position {j} (hit : origin q i = some j) : i < q.args.size := by
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp hit
  exact (Array.getElem?_eq_some_iff.mp read).choose

theorem live_origin (scope : q.Scoped) {j} (got : origin q i = some j) : Live q j := by
  obtain ⟨a,seen,eq⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨b,slot,id,same⟩ := scope.origin a (Array.mem_of_getElem? seen)
  unfold free at eq
  split at eq
  · contradiction
  rename_i fresh
  cases eq
  simp [Live,origin,slot,free,same,fresh,id]

theorem port_origin (scope : q.Scoped) (live : i ∈ ports q t) : Live q i := by
  rw [ports_eq] at live
  obtain ⟨_,_,got⟩ := List.mem_filterMap.mp live
  exact live_origin scope got

theorem owner_iff (scope : q.Scoped) {j x y}
    (left : origin q i = some x) (right : origin q j = some y) :
    (partition q).owner i = (partition q).owner j ↔ Path q x y := by
  simp only [partition,labeling,arrayClasses_eq,left,right,Option.getD_some]
  exact Separator.Incidence.classes_iff (fun h => position h)
    (fun _ h => port_origin scope h) (live_origin scope left) (live_origin scope right)

private theorem first_live {j} (got : origin q i = some j) :
    ∃ k, origin q k = some (first q) := by
  obtain ⟨a,found,actual⟩ := Option.bind_eq_some_iff.mp got
  have member : j ∈ q.args.toList.filterMap free := List.mem_filterMap.mpr
    ⟨a,Array.mem_toList_iff.mpr (Array.mem_of_getElem? found),actual⟩
  have start : first q ∈ q.args.toList.filterMap free := by
    rw [first,←Array.findSome?_toList,← List.head?_filterMap]
    cases h : q.args.toList.filterMap free with
    | nil => simp [h] at member
    | cons => simp
  obtain ⟨b,h,u⟩ := List.mem_filterMap.mp start
  obtain ⟨k,hk⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp h)
  exact ⟨k,by simp [origin,hk,u]⟩

-- Only free origins need connecting. This is vacuous on a ground or
-- nullary question, even if it contains many constant-only tests.
theorem connected_iff (scope : q.Scoped) :
    disconnected q = none ↔ ∀ i j, Live q i → Live q j → Path q i j := by
  have equivalent : disconnected q = none ↔
      ∀ i < q.args.size, (partition q).owner i = (partition q).owner 0 := by
    rw [disconnected_eq,←single_owner]
    split <;> simp <;> omega
  rw [equivalent]
  constructor
  · intro equal i j x y
    exact (owner_iff scope x y).mp ((equal i (position x)).trans (equal j (position y)).symm)
  · intro all i _
    cases seen : origin q i with
    | none => exact fixed_owner seen
    | some x =>
      obtain ⟨j,hit⟩ := first_live seen
      have eq := (owner_iff scope seen hit).mpr
        (all _ _ (live_origin scope seen) (live_origin scope hit))
      rw [eq,zero_owner]
      simp [partition,labeling,hit,arrayClasses_eq]

theorem port_owner (scope : q.Scoped) (hit : t ∈ q.atoms) (live : i ∈ ports q t) :
    (partition q).owner i = (partition q).tag t := by
  have firstPort : (ports q t).headD (first q) ∈ ports q t := by
    cases h : ports q t with
    | nil => simp [h] at live
    | cons => simp
  have eq := (owner_iff scope (port_origin scope live) (port_origin scope firstPort)).mpr
    (.hop (Array.mem_toList_iff.mpr hit) live firstPort)
  have source := port_origin scope firstPort
  unfold Live at source
  rw [eq]
  simp only [partition,labeling,source,Option.getD_some]

-- Specializing a free slot by a unary test leaves all labels intact.
theorem append_unary (q : Query) (t : Atom) (small : (ports q t).length ≤ 1) :
    partition {q with atoms := q.atoms.push t} = partition q := by
  simp only [partition,labeling,arrayClasses_eq,Array.toList_push,ports_unchanged,
    Separator.Incidence.classes_unary _ _ small]
  rfl

#print axioms owner_iff
#print axioms connected_iff
#print axioms append_unary

theorem owner_origin {arg : Arg} (scope : q.Scoped) (hit : q.args[i]? = some arg) :
    (partition q).owner i = (partition q).owner arg.origin := by
  obtain ⟨_,found,id,val⟩ := scope.origin arg (Array.mem_of_getElem? hit)
  simp [partition,labeling,origin,hit,found,free,id,val]

theorem statement_iff (nonempty : keys q (partition q) ≠ []) :
    Statement q a ↔ ∀ k ∈ keys q (partition q), Statement (part q (partition q) k) a := by
  refine ⟨fun h _ _ => restrict h,?_⟩
  intro every
  obtain ⟨k,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
  have shared := every k mem
  refine ⟨shared.1,shared.2.1,?_⟩
  intro t hit
  exact (every _ (tag_mem nonempty t)).2.2 t (Array.mem_filter.mpr ⟨hit,beq_iff_eq.mpr rfl⟩)

-- Keep the full original coordinate space. A component may choose
-- its own row, but each repeated occurrence reads that same row.
def assemble (q : Query) (d : Partition) (rows : Nat → Array Int) :=
  (Array.range q.args.size).map fun i => (rows (d.owner i))[i]?.getD 0

variable {rows : Nat → Array Int}

theorem assemble_read {d : Partition}
    (valid : ∀ k ∈ keys q d, Statement (part q d k) (rows k))
    (bound : i < q.args.size) :
    (assemble q d rows)[i]? = (rows (d.owner i))[i]? := by
  have size : q.args.size = (rows (d.owner i)).size := (valid _ (key_mem bound)).1
  have live : i < (rows (d.owner i)).size := size ▸ bound
  simp [assemble,bound,live]

private theorem fixed_read {arg : Arg} {z} (stmt : Statement q a)
    (slot : q.args[i]? = some arg) (pin : arg.value = some z) : a[i]? = some z := by
  have bound : i < a.size := stmt.1 ▸ (Array.getElem?_eq_some_iff.mp slot).choose
  have mem : (arg,a[i]) ∈ q.args.zip a :=
    Array.mem_iff_getElem?.mpr ⟨i,Array.getElem?_zip_eq_some.mpr ⟨slot,Array.getElem?_eq_getElem bound⟩⟩
  have fixed : arg.value = none ∨ arg.value = some a[i] := (stmt.2.1 _ mem).2.2
  rw [pin] at fixed
  exact (Array.getElem?_eq_getElem bound).trans (fixed.resolve_left (by simp)).symm

private theorem eval_reads {n : Nat} {b : Array Int} {x : Expr} (ok : x.Scoped n)
    (agree : ∀ i ∈ reads x, i < n → a[i]? = b[i]?) : x.eval a = x.eval b := by
  induction x with
  | lit => rfl
  | arg i => simp [Expr.eval,agree i (by simp [reads]) ok]
  | bin _ _ _ hl hr =>
    have left := hl ok.1 fun i hi => agree i (List.mem_append_left _ hi)
    have right := hr ok.2 fun i hi => agree i (List.mem_append_right _ hi)
    simp [Expr.eval,left,right]

-- A solver may coarsen the source partition. Only the alias and
-- operand ownership conditions matter for the assembly proof.
structure Independent (q : Query) (d : Partition) : Prop where
  aliases : ∀ {i arg}, q.args[i]? = some arg → d.owner i = d.owner arg.origin
  ports : ∀ {t i}, t ∈ q.atoms → i ∈ Components.ports q t → d.owner i = d.tag t
  tags : ∀ t ∈ q.atoms, d.tag t ∈ keys q d

theorem independent (scope : q.Scoped) (nonempty : keys q (partition q) ≠ []) :
    Independent q (partition q) :=
  ⟨owner_origin scope,port_owner scope,fun t _ => tag_mem nonempty t⟩


-- A local producer pass pins unrelated free variables to zero. Keep the
-- original indices and every source literal. In particular a constant
-- test is retained in precisely the part selected by its tag.
private def inactive (p : Partition) (k : Nat) (a : Arg) :=
  a.value.isNone && p.owner a.origin != k

def freeze (q : Query) (p : Partition) (k : Nat) : Query :=
  {part q p k with args := q.args.map (fun a =>
    if inactive p k a then {a with value := some 0} else a)}

theorem freeze_ok {p : Partition} (scope : q.Scoped) (separate : Independent q p)
    (k : Nat) (stmt : Statement q a) :
    ∃ b, Statement (freeze q p k) b ∧ ∀ i, p.owner i = k → b[i]? = a[i]? := by
  let b := q.args.mapIdx fun j x => if inactive p k x then 0 else a[j]?.getD 0
  have read {i : Nat} {x} (slot : q.args[i]? = some x) :
      b[i]? = if inactive p k x then some 0 else a[i]? := by
    obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp slot
    have bound : i < a.size := stmt.1 ▸ lt
    by_cases h : inactive p k q.args[i] <;> simp [b,lt,bound,h]
  have kept (i : Nat) (same : p.owner i = k) : b[i]? = a[i]? := by
    cases hit : q.args[i]? with
    | none =>
      have out := Array.getElem?_eq_none_iff.mp hit
      rw [Array.getElem?_eq_none (by simpa [b] using out),
        Array.getElem?_eq_none (stmt.1 ▸ out)]
    | some x => simp [read hit,inactive,← separate.aliases hit,same]
  refine ⟨b,⟨by simp [freeze,b],?_,?_⟩,kept⟩
  · rintro ⟨x,v⟩ member
    obtain ⟨j,m⟩ := Array.mem_iff_getElem?.mp member
    obtain ⟨arg,w⟩ := Array.getElem?_zip_eq_some.mp m
    simp only [freeze,Array.getElem?_map] at arg
    obtain ⟨y,hit,rfl⟩ := Option.map_eq_some_iff.mp arg
    obtain ⟨z,hz,eq,pin⟩ := scope.origin y (Array.mem_of_getElem? hit)
    have same : inactive p k z = inactive p k y := by simp [inactive,eq,pin]
    rw [read hit] at w
    split at w
    · next cut =>
      cases w
      simp [cut,read hz,same]
    · next live =>
      have before : (y,v) ∈ q.args.zip a :=
        Array.mem_iff_getElem?.mpr ⟨j,Array.getElem?_zip_eq_some.mpr ⟨hit,w⟩⟩
      simpa [live,read hz,same] using stmt.2.1 _ before
  · intro t mem
    obtain ⟨source,tag⟩ := Array.mem_filter.mp mem
    have label : p.tag t = k := beq_iff_eq.mp tag
    have agree (j : Nat) (seen : j ∈ reads t.left ++ reads t.right) (lt : j < q.args.size) :
        b[j]? = a[j]? := by
      have slot := Array.getElem?_eq_getElem lt
      cases pin : q.args[j].value with
      | some v => simp [read slot,inactive,pin]
      | none =>
        have live : q.args[j].origin ∈ ports q t := by
          rw [ports_eq]
          exact List.mem_filterMap.mpr ⟨j,seen,by simp [origin,free,slot,pin]⟩
        exact kept j ((separate.aliases slot).trans ((separate.ports source live).trans label))
    obtain ⟨l,r⟩ := scope.terms t source
    rw [Atom.holds,eval_reads l (fun j h => agree j (List.mem_append_left _ h)),
      eval_reads r (fun j h => agree j (List.mem_append_right _ h))]
    exact stmt.2.2 _ source

#print axioms freeze_ok

theorem assemble_by {d} (scope : q.Scoped) (isolated : Independent q d)
    (valid : ∀ k ∈ keys q d, Statement (part q d k) (rows k)) :
    Statement q (assemble q d rows) := by
  refine ⟨by simp [assemble],?_,?_⟩
  · intro pair mem
    obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
    obtain ⟨slot,value⟩ := Array.getElem?_zip_eq_some.mp hit
    have bound := (Array.getElem?_eq_some_iff.mp slot).choose
    rw [assemble_read valid bound] at value
    have row := valid _ (key_mem bound)
    obtain ⟨sign,link,literal⟩ := row.2.1 pair
      (Array.mem_iff_getElem?.mpr ⟨i,Array.getElem?_zip_eq_some.mpr ⟨slot,value⟩⟩)
    obtain ⟨_,actual,_⟩ := scope.origin _ (Array.mem_of_getElem? slot)
    refine ⟨sign,?_,literal⟩
    rw [assemble_read valid (Array.getElem?_eq_some_iff.mp actual).choose,
      ← isolated.aliases slot]
    exact link
  intro t hit
  have row := valid _ (isolated.tags t hit)
  have holds := row.2.2 t (Array.mem_filter.mpr ⟨hit,beq_iff_eq.mpr rfl⟩)
  have agree (i : Nat) (read : i ∈ reads t.left ++ reads t.right) (bound : i < q.args.size) :
      (assemble q d rows)[i]? = (rows (d.tag t))[i]? := by
    have slot := Array.getElem?_eq_getElem bound
    cases pin : q.args[i].value with
    | none =>
      have live : q.args[i].origin ∈ ports q t := by
        rw [ports_eq]
        exact List.mem_filterMap.mpr ⟨i,read,by simp [origin,slot,free,pin]⟩
      rw [assemble_read valid bound,isolated.aliases slot,isolated.ports hit live]
    | some z =>
      rw [assemble_read valid bound,fixed_read (valid _ (key_mem bound)) slot pin,
        fixed_read row slot pin]
  obtain ⟨l,r⟩ := scope.terms t hit
  rw [Atom.holds,eval_reads l (fun i hi => agree i (List.mem_append_left _ hi)),
    eval_reads r (fun i hi => agree i (List.mem_append_right _ hi))]
  exact holds

theorem assemble_statement (scope : q.Scoped) (nonempty : keys q (partition q) ≠ [])
    (valid : ∀ k ∈ keys q (partition q), Statement (part q (partition q) k) (rows k)) :
    Statement q (assemble q (partition q) rows) :=
  assemble_by scope (independent scope nonempty) valid

-- Conversely, restricting one accepted assignment to each part and
-- reading back its own positions reproduces that very assignment.
theorem assembly_iff (scope : q.Scoped) (nonempty : keys q (partition q) ≠ []) :
    Statement q a ↔ ∃ rows,
      (∀ k ∈ keys q (partition q), Statement (part q (partition q) k) (rows k)) ∧
      assemble q (partition q) rows = a := by
  constructor
  · intro h
    refine ⟨fun _ => a,fun _ _ => restrict h,?_⟩
    apply Array.ext (by simp [assemble,h.1])
    intro i l r
    simp [assemble,r]
  · rintro ⟨rows,valid,rfl⟩
    exact assemble_statement scope nonempty valid

#print axioms assembly_iff
#print axioms assemble_read
#print axioms assemble_by
#print axioms assemble_statement
#print axioms keys_nodup
#print axioms port_owner
#print axioms owner_origin
#print axioms statement_iff
end No.AnswerSupport.Components
