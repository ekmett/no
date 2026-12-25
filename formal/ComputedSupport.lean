import PolynomialSupport
import ComponentSupport
import Grouped
import OrderedDefinitions

/- Enumerate independent representatives, then evaluate the omitted
   expressions. Each distinct displayed key has a single rank and all
   of its original input rows, regardless of their multiplicity. -/
namespace No.AnswerSupport
open SignedText

private abbrev Row := List Int
private abbrev Fields := Array (Option Operand)

private def outputs (d : Application) : Fields :=
  Array.ofFn fun i : Fin d.args.size =>
    (d.equations.find? fun e => e.output == i.val).map fun e =>
      e.expr.operand (Application.base d.args)

private def inputs (ops : Fields) := ops.map Option.isNone

private def ready (ops : Fields) (i : Nat) : Expr → Bool
  | .arg j => decide (j < i) || (ops[j]?.any Option.isNone)
  | .lit _ => true
  | .bin _ l r => ready ops i l && ready ops i r

private def safe (ops : Fields) :=
  (List.range ops.size).all fun i => (ops[i]?.join).all fun t => ready ops i t.erase

private def step (ops : Fields) (a : Array Int) (i : Nat) :=
  match ops[i]?.join with
  | some e => a.setIfInBounds i (e.run a)
  | none => a

private def execute (ops : Fields) (a : Array Int) (n : Nat) :=
  (List.range n).foldl (step ops) a

private theorem execute_next (ops : Fields) (a n) :
    execute ops a (n+1) = step ops (execute ops a n) n := by
  simp [execute,List.range_succ]

@[simp] private theorem execute_size (ops : Fields) (a n) :
    (execute ops a n).size = a.size := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [execute_next,step]
    split <;> simp [ih]

private def rebuild (ops : Fields) (seed : Row) : Row :=
  (execute ops seed.toArray seed.length).toList

private theorem input_preserved (ops : Fields) {i : Nat} (keep : (inputs ops)[i]? = some true)
    (a n) : (execute ops a n)[i]? = a[i]? := by
  simp [inputs] at keep
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [execute_next,step]
    by_cases same : n = i
    · subst n; simp [keep,ih]
    · split
      · rw [Array.getElem?_setIfInBounds_ne same,ih]
      · exact ih

private theorem kept (ops : Fields) (seed : Row) :
    select (inputs ops).toList (rebuild ops seed) = select (inputs ops).toList seed := by
  apply (selects (by simp [rebuild]) _).mpr
  intro i keep
  simpa only [rebuild,Array.getElem?_toList,List.getElem?_toArray] using
    input_preserved ops (i:=i) (by simpa using keep) seed.toArray seed.length

private theorem reads_eq {xs ys : Array Int} {ops : Fields} {i} (e : Expr)
    (known : ∀ j : Nat, j < i ∨ (inputs ops)[j]? = some true → xs[j]? = ys[j]?)
    (ok : ready ops i e = true) : e.eval xs = e.eval ys := by
  induction e with
  | arg j =>
    have h : j < i ∨ (inputs ops)[j]? = some true := by
      simpa [ready,inputs,Option.any_eq_true] using ok
    simp [Expr.eval,known _ h]
  | lit => rfl
  | bin op x y l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    rw [Expr.eval,Expr.eval,l u,r v]

-- A single lookup recovers both the output address and its original
-- defining equality for scope, value and component proofs.
private theorem output_rule {d : Application} {i : Nat} {e : Operand}
    (hit : (outputs d)[i]? = some (some e)) :
    ∃ eqn ∈ d.equations, eqn.output = i ∧
      (⟨.arg i eqn.natural,e,false,false,true⟩ : Atom) ∈ d.query.atoms := by
  simp [outputs,Array.getElem?_ofFn] at hit
  obtain ⟨_,eqn,found,rfl⟩ := hit
  have eq : eqn.output = i := by simpa only [beq_iff_eq] using List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  refine ⟨eqn,mem,eq,Array.mem_append.mpr (.inr ?_)⟩
  subst i
  simp only [List.mem_toArray,List.mem_flatMap]
  exact ⟨eqn,mem,List.mem_cons_self⟩

private theorem output_at {d : Application} {a : Array Int} {i : Nat} {e : Operand}
    (stmt : Statement d.query a) (hit : (outputs d)[i]? = some (some e)) :
    a[i]?.getD 0 = e.erase.eval a := by
  obtain ⟨_,_,_,member⟩ := output_rule hit
  simpa [Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval] using stmt.2.2 _ member

-- No producer is substituted into another. At the next write, every
-- independent coordinate and every earlier output has its final value.
private def fields (d : Application) :=
  if d.equations.isEmpty then
    let defs := Definitions.table d.query
    Array.ofFn fun i : Fin d.args.size => defs[i.val]?
  else outputs d

private theorem field_at {d : Application} {a : Array Int} {i : Nat} {e : Operand}
    (stmt : Statement d.query a) (hit : (fields d)[i]? = some (some e)) :
    a[i]?.getD 0 = e.erase.eval a := by
  unfold fields at hit
  split at hit
  · simp [Array.getElem?_ofFn] at hit
    exact Definitions.value stmt hit.2
  · exact output_at stmt hit

@[simp] private theorem fields_size (d : Application) : (fields d).size = d.args.size := by
  unfold fields
  split <;> simp [outputs]

private theorem rebuild_ok {d : Application} {seed row : Row}
    (checked : safe (fields d) = true) (stmt : Statement d.query row.toArray)
    (size : seed.length = row.length)
    (same : select (inputs (fields d)).toList seed = select (inputs (fields d)).toList row) :
    rebuild (fields d) seed = row := by
  have agree := (selects size _).mp same
  let a := seed.toArray
  let b := row.toArray
  let ops := fields d
  have len : a.size = b.size := by simp [a,b,size]
  have count : ops.size = a.size := by
    have h : d.args.size = row.toArray.size := stmt.1
    simp [ops,a,h,size]
  have done (n : Nat) (bound : n ≤ a.size) : ∀ j : Nat,
      j < n ∨ (inputs ops)[j]? = some true → (execute ops a n)[j]? = b[j]? := by
    induction n with
    | zero =>
      intro j h
      have keep := h.resolve_left (Nat.not_lt_zero _)
      simpa [execute,a,b] using agree j (by simpa using keep)
    | succ n ih =>
      intro j h
      have prev := ih (by omega)
      rw [execute_next,step]
      by_cases eq : n = j
      · subst j
        have lt : n < ops.size := by omega
        have input := Array.getElem?_eq_getElem (xs:=ops) (i:=n) lt
        cases found : ops[n] with
        | none =>
          have keep : (inputs ops)[n]? = some true := by simp [inputs,input,found]
          simpa [input,found] using prev _ (Or.inr keep)
        | some e =>
          have slot : ops[n]? = some (some e) := by rw [input,found]
          have ready := List.all_eq_true.mp checked n (List.mem_range.mpr lt)
          have reads : No.AnswerSupport.ready ops n e.erase = true := by
            change (ops[n]?.join).all _ = true at ready
            simpa [slot] using ready
          have seen := reads_eq e.erase prev reads
          have actual : b[n]?.getD 0 = e.erase.eval b := field_at stmt slot
          have ha : n < a.size := by omega
          have hb : n < b.size := by omega
          simp [slot,ha,hb,Operand.run_eq,seen]
          simpa [hb] using actual.symm
      · have keep : j < n ∨ (inputs ops)[j]? = some true :=
          h.elim (fun lt => Or.inl (by omega)) Or.inr
        split
        · rw [Array.getElem?_setIfInBounds_ne eq,prev _ keep]
        · exact prev _ keep
  have correct : execute ops a a.size = b := by
    apply Array.ext_getElem?
    intro i
    by_cases inside : i < a.size
    · exact done _ (Nat.le_refl _) i (Or.inl inside)
    · rw [Array.getElem?_eq_none (by simp; omega),Array.getElem?_eq_none (by omega)]
  simpa [ops,a,b,rebuild] using congrArg Array.toList correct

-- A family comparison can constrain a computed field even when it
-- supplies no endpoint for the bare field. Substitute the expressions
-- once, so the same bound analysis sees both sides in input coordinates.
private def substitute (ops : Fields) : Operand → Operand
  | .arg i n => ops[i]?.join.getD (.arg i n)
  | .lit z n => .lit z n
  | .widen x => .widen (substitute ops x)
  | .bin op n x y => .bin op n (substitute ops x) (substitute ops y)

private def instantiated (ops : Fields) (t : Atom) :=
  {t with lhs := substitute ops t.lhs, rhs := substitute ops t.rhs}

private theorem substitute_ok {d : Application} {a} (stmt : Statement d.query a) (e : Operand) :
    (substitute (outputs d) e).erase.eval a = e.erase.eval a := by
  induction e with
  | arg i n =>
    cases hit : (outputs d)[i]? with
    | none => simp [substitute,hit]
    | some slot =>
      cases slot with
      | none => simp [substitute,hit]
      | some x =>
        simp [substitute,hit]
        exact (output_at stmt hit).symm
  | lit => rfl
  | widen _ ih => exact ih
  | bin _ _ _ _ l r => simp [substitute,Operand.erase,Expr.eval,l,r]

private def withFields (d : Application) (ops : Fields) : Query :=
  if d.equations.isEmpty then d.query
  else {d.query with atoms := d.query.atoms ++ d.family.atoms.map (instantiated ops)}

def analysis (d : Application) := withFields d (outputs d)

private theorem analysis_fields (d : Application) : withFields d (fields d) = analysis d := by
  cases h : d.equations.isEmpty <;> simp [analysis,withFields,fields,h]

theorem analysis_iff (d : Application) (a : Array Int) :
    Statement (analysis d) a ↔ Statement d.query a := by
  rw [analysis,withFields]
  split
  · rfl
  constructor
  · intro h
    exact ⟨h.1,h.2.1,fun t mem => h.2.2 t (Array.mem_append.mpr (.inl mem))⟩
  intro stmt
  refine ⟨stmt.1,stmt.2.1,?_⟩
  intro t mem
  rcases Array.mem_append.mp mem with old | added
  · exact stmt.2.2 t old
  obtain ⟨u,h,rfl⟩ := Array.mem_map.mp added
  have valid := stmt.2.2 u (Array.mem_append.mpr (.inl h))
  simpa [instantiated,Atom.holds,Atom.left,Atom.right,substitute_ok stmt] using valid

private theorem substituted_scope {d : Application} (scope : d.query.Scoped) (e : Operand)
    (ok : e.erase.Scoped d.args.size) :
    (substitute (outputs d) e).erase.Scoped d.args.size := by
  induction e with
  | arg i n =>
    rw [substitute]
    cases h : (outputs d)[i]? with
    | none => exact ok
    | some x =>
      cases x with
      | none => exact ok
      | some term =>
        obtain ⟨_,_,_,member⟩ := output_rule h
        exact (scope.terms _ member).2
  | lit => exact ok
  | widen _ ih => exact ih ok
  | bin _ _ _ _ l r => exact ⟨l ok.1,r ok.2⟩

theorem analysis_scope {d : Application} (scope : d.query.Scoped) : (analysis d).Scoped := by
  rw [analysis,withFields]
  split
  · exact scope
  refine ⟨scope.origin,?_⟩
  intro t mem
  rcases Array.mem_append.mp mem with old | added
  · exact scope.terms t old
  obtain ⟨u,h,rfl⟩ := Array.mem_map.mp added
  have saved := scope.terms u (Array.mem_append.mpr (.inl h))
  exact ⟨substituted_scope scope _ saved.1,substituted_scope scope _ saved.2⟩

namespace Components

private def uses (q : Query) (e : Operand) := (reads e.erase).filterMap (origin q)

private theorem both_sides (q : Query) (t : Atom) :
    ports q t = uses q t.lhs ++ uses q t.rhs := by
  rw [ports_eq,List.filterMap_append]
  rfl

-- Any port introduced by field substitution reaches that field
-- through its original defining equality, even across a widening.
private theorem substituted_owner {source allowAll d k}
    (parsed : Application.parse source allowAll = some d) (e : Operand)
    (inside : ∀ i ∈ uses d.query e, (partition d.query).owner i = k) :
    ∀ i ∈ uses d.query (substitute (outputs d) e), (partition d.query).owner i = k := by
  induction e with
  | lit => exact inside
  | widen _ ih => exact ih inside
  | bin op n l r left right =>
    simp only [substitute,uses,Operand.erase,reads,List.filterMap_append,List.forall_mem_append] at inside ⊢
    exact ⟨left inside.1,right inside.2⟩
  | arg i n =>
    rw [substitute]
    cases found : (outputs d)[i]? with
    | none => exact inside
    | some entry =>
      cases entry with
      | none => exact inside
      | some x =>
        obtain ⟨eqn,member,address,present⟩ := output_rule found
        subst i
        obtain ⟨arg,slot,id,free⟩ := Application.parsed_output parsed member
        have live := source_live (q:=d.query) slot id free
        have scope := Application.wellScoped (Application.parsed parsed).2.1
        let defn : Atom := ⟨.arg eqn.output eqn.natural,x,false,false,true⟩
        have field (b) : eqn.output ∈ uses d.query (.arg eqn.output b) := by
          exact List.mem_filterMap.mpr ⟨_,List.mem_cons_self,live⟩
        have old : eqn.output ∈ ports d.query defn := by
          rw [both_sides]
          exact List.mem_append_left _ (field _)
        intro j port
        have new : j ∈ ports d.query defn := by
          rw [both_sides]
          exact List.mem_append_right _ port
        rw [port_owner scope present new,←port_owner scope present old]
        exact inside _ (field _)

-- The extra bounds pass sees precisely the same connected classes
-- as the query and its original arithmetic definitions.
theorem analysis_path {source allowAll d} (parsed : Application.parse source allowAll = some d)
    (i j : Nat) : Path (analysis d) i j ↔ Path d.query i j := by
  rw [analysis,withFields]
  split
  · rfl
  apply append_paths
  intro t hit
  obtain ⟨u,read,rfl⟩ := Array.mem_map.mp hit
  have scope := Application.wellScoped (Application.parsed parsed).2.1
  have same : ∀ x ∈ ports d.query u, (partition d.query).owner x = (partition d.query).tag u :=
    fun _ m => port_owner scope (Array.mem_append.mpr (.inl read)) m
  have extended : ∀ x ∈ ports d.query (instantiated (outputs d) u),
      (partition d.query).owner x = (partition d.query).tag u := by
    rw [both_sides,List.forall_mem_append] at same ⊢
    exact ⟨substituted_owner parsed _ same.1,substituted_owner parsed _ same.2⟩
  intro x a y b
  exact (owner_iff scope (port_origin scope a) (port_origin scope b)).mp
    ((extended _ a).trans (extended _ b).symm)

theorem analysis_connected {source allowAll d}
    (parsed : Application.parse source allowAll = some d) :
    disconnected (analysis d) = none ↔ disconnected d.query = none := by
  have scope := Application.wellScoped (Application.parsed parsed).2.1
  rw [connected_iff (analysis_scope scope),connected_iff scope]
  have live : Live (analysis d) = Live d.query := by
    rw [analysis,withFields]; split <;> rfl
  simp only [live,analysis_path parsed]

#print axioms analysis_path
#print axioms analysis_connected
end Components

-- Each component has its own assignment on the original address space.
-- Reading only its owned coordinates gives precisely the source witness.
theorem component_source {source all d a} (read : Application.parse source all = some d)
    (nonempty : 0 < d.args.size) :
    let q := analysis d
    let split := Components.partition q
    d.Realizes a ↔ ∃ rows, (∀ k ∈ Components.keys q split,
      Statement (Components.part q split k) (rows k)) ∧ Components.assemble q split rows = a := by
  have scope := analysis_scope (Application.wellScoped (Application.parsed read).2.1)
  have shape : (analysis d).args = d.args := by rw [analysis,withFields]; split <;> rfl
  have mem := Components.key_mem (q:=analysis d) (d:=Components.partition (analysis d))
    (i:=0) (by rwa [shape])
  rw [←Application.realizes_iff read,←analysis_iff]
  exact Components.assembly_iff scope (List.ne_nil_of_mem mem)

#print axioms component_source

#print axioms analysis_iff

-- Ordered equalities can repeatedly square a previously computed
-- value even when the entire input box is a singleton. Bound each
-- intermediate before passing it to a parent or the next definition.
-- This check is restricted to reconstruction, and propagates failure
-- to the whole census. Statement evaluation remains exact.
def checkedValue (z : Int) : Option Int :=
  if z.natAbs < 10^(2 * integerDigits) then some z else none

theorem checkedValue_eq {x y} (ok : checkedValue x = some y) : x = y := by
  unfold checkedValue at ok
  split at ok <;> simp_all

-- Reuse the typed source operands for every candidate. Their erasure
-- is needed only in the correctness proof.
def checkedOperand (read : Nat → Int) : Operand → Option Int
  | .arg i _ => checkedValue (read i)
  | .lit z _ => checkedValue z
  | .widen x => checkedOperand read x
  | .bin op _ x y => do checkedValue (op.eval (← checkedOperand read x) (← checkedOperand read y))

theorem checkedOperand_eq {a : Array Int} {read e x} (hit : checkedOperand read e = some x)
    (seen : ∀ i ∈ Components.reads e.erase, read i = a[i]?.getD 0) : e.erase.eval a = x := by
  induction e generalizing x with
  | arg i _ =>
    rw [Operand.erase,Expr.eval,← seen i (by simp [Operand.erase,Components.reads])]
    exact checkedValue_eq hit
  | lit => exact checkedValue_eq hit
  | widen _ ih => exact ih hit seen
  | bin op n l r left right =>
    rw [checkedOperand] at hit
    obtain ⟨_,hl,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,hr,ok⟩ := Option.bind_eq_some_iff.mp rest
    rw [Operand.erase,Expr.eval,left hl (fun i h => seen i (List.mem_append_left _ h)),
      right hr (fun i h => seen i (List.mem_append_right _ h))]
    exact checkedValue_eq ok

private def checkedStep (ops : Fields) (a : Array Int) (i : Nat) : Option (Array Int) := do
  let some e := ops[i]?.join | return a
  return a.setIfInBounds i (← checkedOperand (fun j => a[j]?.getD 0) e)

private theorem checkedStep_eq {ops a i b} (ok : checkedStep ops a i = some b) :
    step ops a i = b := by
  unfold checkedStep step at *
  cases h : ops[i]?.join <;> simp [h,Option.bind_eq_some_iff] at ok ⊢
  · exact ok
  · obtain ⟨v,h,rfl⟩ := ok
    rw [Operand.run_eq,checkedOperand_eq (a:=a) h (fun _ _ => rfl)]

private def checkedRow (ops : Fields) (seed : Row) : Option Row := do
  let a ← (List.range seed.length).foldlM (checkedStep ops) seed.toArray
  return a.toList

private theorem checkedRow_eq {ops seed row} (ok : checkedRow ops seed = some row) :
    rebuild ops seed = row := by
  have run (is : List Nat) (a b) (done : is.foldlM (checkedStep ops) a = some b) :
      is.foldl (step ops) a = b := by
    induction is generalizing a with
    | nil => exact Option.some.inj done
    | cons i is ih =>
      rw [List.foldlM_cons] at done
      obtain ⟨_,hit,rest⟩ := Option.bind_eq_some_iff.mp done
      rw [List.foldl_cons,checkedStep_eq hit]
      exact ih _ rest
  obtain ⟨a,hit,eq⟩ := Option.bind_eq_some_iff.mp ok
  rw [rebuild,execute,run _ _ _ hit]
  exact Option.some.inj eq

private def evaluate (direct : Bool) (ops : Fields) (seeds : List Row) :=
  if direct then seeds.mapM (checkedRow ops) else some (seeds.map (rebuild ops))

private theorem evaluate_eq {direct ops seeds rows} (ok : evaluate direct ops seeds = some rows) :
    seeds.map (rebuild ops) = rows := by
  unfold evaluate at ok
  split at ok
  · induction seeds generalizing rows with
    | nil => simpa using ok
    | cons x xs ih =>
      simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
      obtain ⟨_,h,_,rest,rfl⟩ := ok
      rw [List.map_cons,checkedRow_eq h,ih rest]
  · exact Option.some.inj ok

-- The budget counts every cell of every candidate row, even though
-- the box has only one axis for each independent affine class.
private def enumerated (d : Application) : Option (List Row) := do
  let ops := fields d
  guard (safe ops)
  let seeds ← Components.candidates (withFields d ops) (inputs ops).toList
  let rows ← evaluate d.equations.isEmpty ops seeds
  return rows.filter fun row => decide (Statement d.query row.toArray)

private theorem enumerated_exact {d rows} (ok : enumerated d = some rows) :
    rows.Nodup ∧ d.args.size * rows.length ≤ 65536 ∧
      ∀ row, row ∈ rows ↔ Statement d.query row.toArray := by
  simp [enumerated,analysis_fields,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨safe,initial,plan,_,done,rfl⟩ := ok
  rw [← evaluate_eq done]
  obtain ⟨nd,bound,cover⟩ := Components.candidates_ok plan
  refine ⟨List.Pairwise.filter _ ?_,?_,fun row => ?_⟩
  · unfold List.Nodup at *
    rw [List.pairwise_map] at nd ⊢
    apply nd.imp
    intro a b ne same
    exact ne (by simpa [kept] using congrArg (select (inputs (fields d)).toList) same)
  · apply Nat.le_trans (Nat.mul_le_mul_left _ (List.filter_sublist.length_le))
    have shape : (analysis d).args = d.args := by rw [analysis,withFields]; split <;> rfl
    simpa [shape] using bound
  · simp only [List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun stmt => ⟨?_,stmt⟩⟩
    obtain ⟨seed,mem,size,same⟩ := cover row ((analysis_iff ..).mpr stmt)
    exact List.mem_map.mpr ⟨seed,mem,rebuild_ok safe stmt size same⟩

-- Preserve every successful existing answer table and its choice
-- of witness. A declined enumeration can still be a finite polynomial
-- family of one source coordinate, including the computed inputs.
def computed (d : Application) := enumerated d <|> PolynomialSupport.rows d.query

theorem computed_exact {d rows} (ok : computed d = some rows) :
    rows.Nodup ∧ d.args.size * rows.length ≤ 65536 ∧
      ∀ row, row ∈ rows ↔ Statement d.query row.toArray := by
  cases prior : enumerated d with
  | some _ =>
    simp [computed,prior] at ok
    subst rows
    exact enumerated_exact prior
  | none =>
    simp [computed,prior] at ok
    exact PolynomialSupport.rows_ok ok

#print axioms computed_exact

-- Preserve the concrete minus sign in the checked spelling.
-- Positive explicit arguments use the decimal string directly.
def argument (hidden : Bool) (x : Int) :=
  let digits := toString x.natAbs
  if hidden then (if x < 0 then "{-" else "{") ++ digits ++ "}"
  else if x < 0 then "(-" ++ digits ++ ")" else digits

def render (q : Query) (xs : List Int) :=
  String.intercalate " " (q.name :: xs.map (argument false))

-- The family telescope is exactly the visible prefix. Project before
-- drawing, since the private suffix may have many completions.
def display (d : Application) :=
  prefixMask d.arity (d.args.size - d.arity)

theorem display_eq (d : Application) (row : List Int) :
    select (display d) row = (d.shown row.toArray).toList := by
  simp [display,select_prefix,Application.shown]

-- Hashing groups the completions. Only the lexicographic order of the
-- visible integer tuples determines their public ranks.
private def grouped (d : Application) (rows : List Row) :=
  rows.groupByKey (select (display d))

def preimages (d : Application) (rows : List Row) (key : Row) :=
  (grouped d rows)[key]?.getD []

theorem preimages_rows {d : Application} {rows : List Row}
    (nd : rows.Nodup) (exact : ∀ row, row ∈ rows ↔ Statement d.query row.toArray) (key) :
    (preimages d rows key).Nodup ∧ ∀ row, row ∈ preimages d rows key ↔
      Statement d.query row.toArray ∧ (d.shown row.toArray).toList = key := by
  rw [preimages,grouped,Grouped.lookup]
  refine ⟨nd.filter _,fun row => ?_⟩
  simp [exact,display_eq]

theorem preimages_exact {d rows} (ok : computed d = some rows) (key) :
    (preimages d rows key).Nodup ∧ ∀ row, row ∈ preimages d rows key ↔
      Statement d.query row.toArray ∧ (d.shown row.toArray).toList = key :=
  preimages_rows (computed_exact ok).1 (computed_exact ok).2.2 key

structure PrivateCursor where
  size : Nat
  inspect : Nat → Option (List Int)

structure KeyedRows where
  cursor : List Int → PrivateCursor

def KeyedRows.size (r : KeyedRows) (key : List Int) := (r.cursor key).size
def KeyedRows.inspect (r : KeyedRows) (key : List Int) := (r.cursor key).inspect

-- Affine boxes have the same private width at every public key.
-- Keep that static information for the global draw cost model.
def PrivateRows.keyed (r : PrivateRows) : KeyedRows :=
  ⟨fun key => ⟨r.size,r.inspect key⟩⟩

instance : Coe PrivateRows KeyedRows := ⟨PrivateRows.keyed⟩

-- A single grouped table supports both public ranking and a private
-- cursor per key. Convert each group to an array once, in source order.
structure RowTable where
  private mk ::
  keys : Array Row
  group : Row → Array Row

private def sortedKeys (table : Std.HashMap Row (List Row)) :=
  table.keys.mergeSort (fun x y => decide (x ≤ y))

-- Publication alone can read the distinct keys without allocating
-- witness cursors for groups it will never need to inspect.
def groupedKeys (d : Application) (rows : List Row) := sortedKeys (grouped d rows)

def tabulate (d : Application) (rows : List Row) : RowTable :=
  let table := grouped d rows
  let keys := sortedKeys table
  let buckets := table.map (fun _ entries => entries.toArray)
  ⟨keys.toArray,fun key => buckets[key]?.getD #[]⟩

def RowTable.project (t : RowTable) (allow : Array Int → Bool) : Projection :=
  Projection.index t.keys (fun key => (t.group key).find? (allow ∘ List.toArray))

def RowTable.privateRows (t : RowTable) (allow : Array Int → Bool) : KeyedRows :=
  ⟨fun key =>
    let entries := t.group key
    ⟨entries.size,fun i => entries[i]?.filter (allow ∘ List.toArray)⟩⟩

theorem tabulate_group (d rows key) :
    (tabulate d rows).group key = (preimages d rows key).toArray := by
  simp only [tabulate,Std.HashMap.getElem?_map,preimages]
  cases (grouped d rows)[key]? <;> rfl

def index (d : Application) (rows : List Row) (allow : Array Int → Bool) :=
  (tabulate d rows).project allow

theorem index_keys (d rows allow) :
    (index d rows allow).keys = groupedKeys d rows := by
  simp only [index,RowTable.project,tabulate,Projection.keys_index]
  rfl

private theorem index_member (d rows allow key) :
    key ∈ (index d rows allow).keys ↔ ∃ row ∈ rows, select (display d) row = key := by
  simp only [index_keys,groupedKeys,sortedKeys,List.mem_mergeSort,grouped,Grouped.mem]

theorem index_order (d : Application) (rows : List Row) (allow) :
    (index d rows allow).keys.Nodup ∧ (index d rows allow).keys.Pairwise (· ≤ ·) := by
  simp only [index_keys,groupedKeys,sortedKeys]
  refine ⟨(List.mergeSort_perm ..).symm.nodup Std.HashMap.nodup_keys,?_⟩
  apply (List.sorted_mergeSort (le:=fun x y : Row => decide (x ≤ y)) ?_ ?_ _).imp
  · exact fun h => of_decide_eq_true h
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ => List.le_trans
  · simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact List.le_total

-- Grouping permutes the original rows, preserving even repeated
-- occurrences. Only the distinct keys receive public ranks.
theorem gather_preimages (d : Application) (rows : List Row) (allow) :
    ((index d rows allow).keys.flatMap (preimages d rows)).Perm rows := by
  change ((index d rows allow).keys.flatMap (fun key => preimages d rows key)).Perm rows
  simp only [preimages,grouped,Grouped.lookup]
  apply Grouped.gather _ _ (index_order ..).1
  intro row mem
  rw [index_member]
  exact ⟨row,mem,rfl⟩

theorem index_witness (d : Application) (rows : List Row) (allow) (key) :
    (index d rows allow).witness key = (preimages d rows key).find? (allow ∘ List.toArray) := by
  simp [index,RowTable.project,Projection.index,tabulate_group]

-- With no extra predicate every stored group has a usable witness.
-- This holds even if several private rows have the same public key.
theorem index_all (d : Application) (rows : List Row) :
    let p := index d rows (fun _ => true)
    p.keys.filter p.accepts = p.keys := by
  apply List.filter_eq_self.mpr
  intro key hit
  rw [Projection.accepts,index_witness,preimages,grouped,Grouped.lookup,List.find?_isSome]
  obtain ⟨row,inside,eq⟩ := (index_member ..).mp hit
  exact ⟨row,List.mem_filter.mpr ⟨inside,beq_iff_eq.mpr eq⟩,rfl⟩

theorem index_exact {d : Application} {rows : List Row}
    (exact : ∀ row, row ∈ rows ↔ Statement d.query row.toArray) (allow : Array Int → Bool) :
    Valid d.query (display d) allow (index d rows allow) := by
  refine ⟨(index_order ..).1,?_,?_⟩
  · intro key
    rw [List.mem_filter,Projection.accepts,index_witness,preimages,grouped,Grouped.lookup,List.find?_isSome]
    simp only [index_member,List.mem_filter,beq_iff_eq,Function.comp_apply,exact]
    grind
  · intro key row hit
    rw [index_witness,preimages,grouped,Grouped.lookup] at hit
    obtain ⟨mem,eq⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hit)
    exact ⟨(exact _).mp mem,
      by simpa only [Function.comp_apply] using List.find?_some hit,beq_iff_eq.mp eq⟩

theorem index_bound (d : Application) (rows : List Row) (allow) :
    (index d rows allow).size ≤ rows.length := by
  have length : (index d rows allow).size = (grouped d rows).size := by
    simp [index,RowTable.project,tabulate,sortedKeys,Projection.index,Std.HashMap.length_keys]
  rw [length]
  exact Grouped.size (select (display d)) rows

private theorem index_ok {d rows} (ok : computed d = some rows) (allow : Array Int → Bool) :
    Valid d.query (display d) allow (index d rows allow) :=
  index_exact (computed_exact ok).2.2 allow

-- Keep one priority rule for publishing keys and reading witnesses.
-- A public candidate box may still contain rejected keys.
def supportWith (d : Application) (allow : Array Int → Bool)
    (candidates : Projection → α) (groups : List Row → α) : Option α :=
  let direct := if d.equations.isEmpty then visible d.query (display d) allow else none
  direct.map candidates <|> (computed d).map groups

def support (d : Application) (allow : Array Int → Bool := fun _ => true) : Option Projection :=
  supportWith d allow id (fun rows => index d rows allow)

-- Keep direct ranks wherever the public box fits. The optional
-- completion predicate cannot choose a different ranking strategy.
private theorem support_eq (d : Application) (allow) :
    support d allow = if d.equations.isEmpty && (visible d.query (display d)).isSome then
      visible d.query (display d) allow
    else (computed d).map (fun rows => index d rows allow) := by
  cases empty : d.equations.isEmpty with
  | false => simp [support,supportWith,empty]
  | true =>
    cases direct : visible d.query (display d) with
    | some p =>
      obtain ⟨_,available,_⟩ := same_ranks direct allow
      simp [support,supportWith,empty,available]
    | none =>
      have no : visible d.query (display d) allow = none := by
        cases found : visible d.query (display d) allow with
        | none => rfl
        | some p =>
          obtain ⟨_,contrary,_⟩ := same_ranks found (fun _ => true)
          exact (Option.noConfusion (direct.symm.trans contrary))
      simp [support,supportWith,empty,no]

theorem support_ok {d p allow} (ok : support d allow = some p) :
    Valid d.query (display d) allow p := by
  rw [support_eq] at ok
  split at ok
  · exact visible_ok ok
  · obtain ⟨rows,done,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact index_ok done allow

theorem support_order {d p allow} (ok : support d allow = some p)
    (active : d.equations.isEmpty = false) : p.keys.Pairwise (· ≤ ·) := by
  simp [support,supportWith,active] at ok
  obtain ⟨_,_,rfl⟩ := ok
  exact (index_order ..).2

-- A different source of ranks can change the order or the number of
-- rejected candidates. The checked keys agree as a permutation.
theorem Valid.perm {q mask allow p r} (a : Valid q mask allow p) (b : Valid q mask allow r) :
    (p.keys.filter p.accepts).Perm (r.keys.filter r.accepts) := by
  rw [List.perm_iff_count]
  intro k
  have h : k ∈ p.keys.filter p.accepts ↔ k ∈ r.keys.filter r.accepts :=
    (a.exact k).trans (b.exact k).symm
  rw [List.Nodup.count (a.distinct.filter _),List.Nodup.count (b.distinct.filter _)]
  simp only [h]

theorem support_bound {d p allow} (ok : support d allow = some p) :
    d.args.size * p.size ≤ 65536 := by
  rw [support_eq] at ok
  split at ok
  · exact rank_bound ok
  · obtain ⟨rows,done,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact Nat.le_trans (Nat.mul_le_mul_left _ (index_bound ..)) (computed_exact done).2.1

theorem support_relax {d p r f g} (small : support d f = some p)
    (large : support d g = some r) (includeRows : ∀ a, Statement d.query a → f a = true → g a = true) :
    p.size = r.size ∧ p.key? = r.key? ∧ ∀ key, p.accepts key = true → r.accepts key = true := by
  have valid := support_ok small
  rw [support_eq] at small large
  split at small
  · next h =>
    rw [if_pos h] at large
    exact relax small large includeRows
  · next h =>
    rw [if_neg h] at large
    obtain ⟨rows,ok,rfl⟩ := Option.map_eq_some_iff.mp small
    rw [ok,Option.map_some] at large
    cases large
    refine ⟨rfl,rfl,?_⟩
    intro key hit
    obtain ⟨row,found⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨stmt,admit,eq⟩ := valid.witness found
    exact (List.mem_filter.mp (((index_ok ok g).exact key).mpr
      ⟨row,stmt,includeRows _ stmt admit,eq⟩)).2

#print axioms preimages_exact
#print axioms index_order
#print axioms index_all
#print axioms support_ok
#print axioms support_order
#print axioms support_relax
#print axioms Valid.perm
#print axioms support_bound

theorem Valid.realized {source all} {d : Application} {allow p} (ok : Valid d.query (display d) allow p)
    (read : Application.parse source all = some d) :
    (p.keys.filter p.accepts).Nodup ∧
      ∀ key, key ∈ p.keys.filter p.accepts ↔
        ∃ a : Array Int, d.Realizes a ∧ allow a = true ∧ (d.shown a).toList = key := by
  obtain ⟨nd,mem,_⟩ := ok
  refine ⟨nd.filter _,fun key => ?_⟩
  rw [mem]
  simp only [display_eq,Application.realizes_iff read]
  exact ⟨fun ⟨row,h⟩ => ⟨row.toArray,h⟩,fun ⟨a,h⟩ => ⟨a.toList,by simpa using h⟩⟩

theorem support_exact {source all d allow p} (read : Application.parse source all = some d)
    (ok : support d allow = some p) :
    (p.keys.filter p.accepts).Nodup ∧
      ∀ key, key ∈ p.keys.filter p.accepts ↔
        ∃ a : Array Int, d.Realizes a ∧ allow a = true ∧ (d.shown a).toList = key :=
  (support_ok ok).realized read

theorem Valid.decoded {source all} {d : Application} {allow p key row}
    (ok : Valid d.query (display d) allow p) (read : Application.parse source all = some d)
    (hit : p.witness key = some row) :
    d.Realizes row.toArray ∧ allow row.toArray = true ∧
      key ++ (d.hidden row.toArray).toList = row := by
  obtain ⟨stmt,extra,shown⟩ := ok.witness hit
  refine ⟨(Application.realizes_iff read).mp stmt,extra,?_⟩
  rw [← shown,display_eq,← Array.toList_append,d.rejoin,List.toList_toArray]

theorem support_witness {source all d allow p key row} (read : Application.parse source all = some d)
    (ok : support d allow = some p) (hit : p.witness key = some row) :
    d.Realizes row.toArray ∧ allow row.toArray = true ∧
      key ++ (d.hidden row.toArray).toList = row :=
  (support_ok ok).decoded read hit

-- Where the old complete box fits, both plans recover exactly the
-- same rows. A second projection keeps only one rank for each sum.
#guard Id.run do
  let some d := Application.parse "p : nat -> type = z => lt z 4. %query p (X+Y)."
    | return false
  let some full := enumerate d.query | return false
  let some rows := computed d | return false
  let some p := support d | return false
  unless rows.Perm full do return false
  unless p.keys == [[0],[1],[2],[3]] do return false
  return p.keys.all fun key =>
    let group := preimages d rows key
    group.length == (key.headD 0).toNat + 1

-- Different branches may complete the same visible tuple. Each
-- accepted row can be recovered from its original private coordinates.
#guard Id.run do
  let some d := Application.parse (
    "p : int -> int -> int -> type = a b c => not (ne a 0) & " ++
    "not (ne b 96) & not (ne c 9). %query p (sub (int_mul X Y) T) " ++
    "(sub (int_mul 5 X) T) (int_mul Y Y).") | return false
  let some rows := computed d | return false
  let key := [0,96,9]
  let left := key ++ [12,-3,-36]
  let right := key ++ [48,3,144]
  return (preimages d rows key).Perm [left,right]

#print axioms display_eq
#print axioms support_exact
#print axioms support_witness

end No.AnswerSupport
