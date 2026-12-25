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

private def reads : Expr → List Nat
  | .arg i => [i]
  | .lit _ => []
  | .bin _ l r => reads l ++ reads r

private def free (a : Arg) := if a.value.isSome then none else some a.origin

private def origin (q : Query) (i : Nat) := q.args[i]?.bind free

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

private theorem ports_eq (q : Query) (t : Atom) :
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

#print axioms disconnected_eq

theorem tag_mem (nonempty : keys q (partition q) ≠ []) (t : Atom) :
    (partition q).tag t ∈ keys q (partition q) := by
  cases hit : ports q t with
  | nil =>
    obtain ⟨k,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨j,bound,_⟩ := mem_keys.mp mem
    have eq : (partition q).tag t = (partition q).owner 0 := by
      rw [zero_owner]
      simp [partition,labeling,arrayClasses_eq,hit]
    rw [eq]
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

private theorem port_origin (scope : q.Scoped) (live : i ∈ ports q t) :
    i < q.args.size ∧ origin q i = some i := by
  rw [ports_eq] at live
  obtain ⟨j,_,got⟩ := List.mem_filterMap.mp live
  obtain ⟨a,seen,eq⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨b,slot,id,same⟩ := scope.origin a (Array.mem_of_getElem? seen)
  unfold free at eq
  split at eq
  · contradiction
  rename_i fresh
  cases eq
  exact ⟨(Array.getElem?_eq_some_iff.mp slot).choose,by simp [origin,slot,free,same,fresh,id]⟩

theorem port_owner (scope : q.Scoped) (hit : t ∈ q.atoms) (live : i ∈ ports q t) :
    (partition q).owner i = (partition q).tag t := by
  obtain ⟨bound,orig⟩ := port_origin scope live
  have firstPort : (ports q t).headD (first q) ∈ ports q t := by
    cases h : ports q t with
    | nil => simp [h] at live
    | cons => simp
  simp only [partition,labeling,arrayClasses_eq,orig,Option.getD_some]
  exact Separator.Incidence.together (Array.mem_toList_iff.mpr hit) live firstPort bound
    (port_origin scope firstPort).1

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

theorem assemble_statement (scope : q.Scoped) (nonempty : keys q (partition q) ≠ [])
    (valid : ∀ k ∈ keys q (partition q), Statement (part q (partition q) k) (rows k)) :
    Statement q (assemble q (partition q) rows) := by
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
      ← owner_origin scope slot]
    exact link
  intro t hit
  have row := valid _ (tag_mem nonempty t)
  have holds := row.2.2 t (Array.mem_filter.mpr ⟨hit,beq_iff_eq.mpr rfl⟩)
  have agree (i : Nat) (read : i ∈ reads t.left ++ reads t.right) (bound : i < q.args.size) :
      (assemble q (partition q) rows)[i]? = (rows ((partition q).tag t))[i]? := by
    have slot := Array.getElem?_eq_getElem bound
    cases pin : q.args[i].value with
    | none =>
      have live : q.args[i].origin ∈ ports q t := by
        rw [ports_eq]
        exact List.mem_filterMap.mpr ⟨i,read,by simp [origin,slot,free,pin]⟩
      rw [assemble_read valid bound,owner_origin scope slot,port_owner scope hit live]
    | some z =>
      rw [assemble_read valid bound,fixed_read (valid _ (key_mem bound)) slot pin,
        fixed_read row slot pin]
  obtain ⟨l,r⟩ := scope.terms t hit
  rw [Atom.holds,eval_reads l (fun i hi => agree i (List.mem_append_left _ hi)),
    eval_reads r (fun i hi => agree i (List.mem_append_right _ hi))]
  exact holds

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
#print axioms assemble_statement
#print axioms keys_nodup
#print axioms port_owner
#print axioms owner_origin
#print axioms statement_iff
end No.AnswerSupport.Components
