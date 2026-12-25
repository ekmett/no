import AnswerSupport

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

private def reads (mask : Array Bool) : Expr → Bool
  | .arg i => mask[i]?.getD false
  | .lit _ => true
  | .bin _ l r => reads mask l && reads mask r

private def safe (ops : Fields) := ops.all fun x => x.all (fun t => reads (inputs ops) t.erase)

private def rebuild (ops : Fields) (seed : Row) : Row :=
  let a := seed.toArray
  seed.mapIdx fun i x => match ops[i]?.join with
    | some e => e.run a
    | none => x

private theorem selects {xs ys : Row} (len : xs.length = ys.length) (mask : List Bool) :
    select mask xs = select mask ys ↔
    ∀ i : Nat, mask[i]? = some true → xs[i]? = ys[i]? := by
  induction mask generalizing xs ys with
  | nil => simp [select]
  | cons b mask ih =>
    cases xs <;> cases ys <;> simp at len
    · simp [select]
    rename_i x xs y ys
    have prev := ih len
    unfold select at prev
    have step {p : Nat → Prop} : (∀ i, p i) ↔ p 0 ∧ ∀ i, p (i+1) :=
      ⟨fun h => ⟨h 0,fun i => h _⟩,fun h n => by cases n; exact h.1; exact h.2 _⟩
    rw [step]
    cases b <;> simp [select,prev]

private theorem kept (ops : Fields) (seed : Row) :
    select (inputs ops).toList (rebuild ops seed) = select (inputs ops).toList seed := by
  apply (selects (by simp [rebuild]) _).mpr
  intro i keep
  simp [inputs] at keep
  simp [rebuild,keep]

private theorem reads_eq {xs ys : Row} {mask : Array Bool} (e : Expr)
    (known : ∀ i : Nat, mask[i]? = some true → xs[i]? = ys[i]?)
    (ok : reads mask e = true) : e.eval xs.toArray = e.eval ys.toArray := by
  induction e with
  | arg i =>
    have h : mask[i]? = some true := by
      cases s : mask[i]? <;> simp [reads,s] at ok ⊢
      exact ok
    simp [Expr.eval,known i h]
  | lit => rfl
  | bin op x y l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    rw [Expr.eval,Expr.eval,l u,r v]

private theorem output_at {d : Application} {a : Array Int} {i : Nat} {e : Operand}
    (stmt : Statement d.query a) (hit : (outputs d)[i]? = some (some e)) :
    a[i]?.getD 0 = e.erase.eval a := by
  simp [outputs,Array.getElem?_ofFn] at hit
  obtain ⟨_,eqn,found,rfl⟩ := hit
  have eq : eqn.output = i := by simpa only [beq_iff_eq] using List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  have valid (t) (ht : t ∈ Application.rules d.args eqn) : Atom.holds a t :=
    stmt.2.2 t (Array.mem_append.mpr (.inr (by simp; exact ⟨eqn,mem,ht⟩)))
  simpa [Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval,eq] using
    valid _ (List.mem_cons_self ..)

private theorem rebuild_ok {d : Application} {seed row : Row}
    (ready : safe (outputs d) = true) (stmt : Statement d.query row.toArray)
    (size : seed.length = row.length)
    (same : select (inputs (outputs d)).toList seed = select (inputs (outputs d)).toList row) :
    rebuild (outputs d) seed = row := by
  have agree := (selects size _).mp same
  apply List.ext_getElem
  · simp [rebuild,size]
  intro i hi hj
  have lt : i < seed.length := by omega
  have arity : d.args.size = row.length := by simpa [Application.query] using stmt.1
  have inBounds : i < (outputs d).size := by simp [outputs,arity,hj]
  let entry := (outputs d)[i]
  have hit : (outputs d)[i]? = some entry := Array.getElem?_eq_getElem inBounds
  simp only [rebuild,List.getElem_mapIdx]
  cases foundEntry : entry with
  | none =>
    rw [foundEntry] at hit
    have input : (inputs (outputs d))[i]? = some true := by simp [inputs,hit]
    have eq := agree i (by simpa using input)
    simpa [hit,lt,hj] using eq
  | some expr =>
    rw [foundEntry] at hit
    have inside := Array.mem_of_getElem? hit
    have scope := Array.all_eq_true_iff_forall_mem.mp ready _ inside
    have found := reads_eq (mask:=inputs (outputs d)) expr.erase
      (fun j h => agree j (by simpa using h)) (by simpa using scope)
    have actual := output_at stmt hit
    simpa [hit,Operand.run_eq,found,hj] using actual.symm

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
  {d.query with atoms := d.query.atoms ++ d.family.atoms.map (instantiated ops)}

def analysis (d : Application) := withFields d (outputs d)

theorem analysis_iff (d : Application) (a : Array Int) :
    Statement (analysis d) a ↔ Statement d.query a := by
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

#print axioms analysis_iff

-- The budget counts every cell of every candidate row, even though
-- the box has only one axis for each independent affine class.
def computed (d : Application) : Option (List Row) := do
  let ops := outputs d
  guard (safe ops)
  let seeds ← independent (withFields d ops) (inputs ops).toList
  return (seeds.map (rebuild ops)).filter fun row => decide (Statement d.query row.toArray)

theorem computed_exact {d rows} (ok : computed d = some rows) :
    rows.Nodup ∧ d.args.size * rows.length ≤ 65536 ∧
      ∀ row, row ∈ rows ↔ Statement d.query row.toArray := by
  simp [computed,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨safe,initial,plan,rfl⟩ := ok
  obtain ⟨nd,bound,cover⟩ := independent_ok plan
  refine ⟨List.Pairwise.filter _ ?_,?_,fun row => ?_⟩
  · unfold List.Nodup at *
    rw [List.pairwise_map] at nd ⊢
    apply nd.imp
    intro a b ne same
    exact ne (by simpa [kept] using congrArg (select (inputs (outputs d)).toList) same)
  · apply Nat.le_trans (Nat.mul_le_mul_left _ (List.filter_sublist.length_le))
    simpa using bound
  · simp only [List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun stmt => ⟨?_,stmt⟩⟩
    obtain ⟨seed,mem,size,same⟩ := cover row ((analysis_iff ..).mpr stmt)
    exact List.mem_map.mpr ⟨seed,mem,rebuild_ok safe stmt size same⟩

#print axioms computed_exact

private def argument (x : Int) := if x < 0 then s!"({x})" else toString x

def render (q : Query) (xs : List Int) :=
  String.intercalate " " (q.name :: xs.map argument)

-- The family telescope is exactly the visible prefix. Project before
-- drawing, since the private suffix may have many completions.
def display (d : Application) :=
  List.replicate d.arity true ++ List.replicate (d.args.size - d.arity) false

private theorem prefix_only (n m : Nat) (xs : List Int) :
    select (List.replicate n true ++ List.replicate m false) xs = xs.take n := by
  induction n generalizing xs with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,List.take_zero]
    induction m generalizing xs with
    | zero => simp [select]
    | succ i ih =>
      cases xs with
      | nil => simp [select]
      | cons x xs => simpa [select,List.replicate_succ] using ih xs
  | succ i ih =>
    cases xs with
    | nil => simp [select]
    | cons x xs => simpa [select,List.replicate_succ] using ih xs

theorem display_eq (d : Application) (row : List Int) :
    select (display d) row = (d.shown row.toArray).toList := by
  simp [display,prefix_only,Application.shown]

-- Hashing groups the completions. Only the lexicographic order of the
-- visible integer tuples determines their public ranks.
private def grouped (d : Application) (rows : List Row) :=
  rows.groupByKey (select (display d))

def preimages (d : Application) (rows : List Row) (key : Row) :=
  (grouped d rows)[key]?.getD []

private theorem lookup (d : Application) (rows : List Row) (key : Row) :
    preimages d rows key = rows.filter (fun row => select (display d) row == key) := by
  induction rows with
  | nil => simp [preimages,grouped,List.groupByKey]
  | cons x xs ih =>
    simp only [preimages,grouped,List.groupByKey,List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_alter,List.filter_cons]
    split
    · next h => rw [beq_iff_eq.mp h]; simp [ih]
    · exact ih

private theorem grouped_mem (d : Application) (rows : List Row) (key : Row) :
    key ∈ (grouped d rows).keys ↔ ∃ row ∈ rows, select (display d) row = key := by
  simp only [Std.HashMap.mem_keys]
  induction rows with
  | nil => simp [grouped,List.groupByKey]
  | cons x xs ih =>
    simp only [grouped,List.groupByKey,List.foldr_cons] at ih ⊢
    rw [Std.HashMap.mem_alter]
    simp [beq_iff_eq,ih]
    grind

theorem preimages_exact {d rows} (ok : computed d = some rows) (key) :
    (preimages d rows key).Nodup ∧ ∀ row, row ∈ preimages d rows key ↔
      Statement d.query row.toArray ∧ (d.shown row.toArray).toList = key := by
  rw [lookup]
  refine ⟨(computed_exact ok).1.filter _,fun row => ?_⟩
  simp [(computed_exact ok).2.2,display_eq]

def index (d : Application) (rows : List Row) (allow : Array Int → Bool) :=
  let table := grouped d rows
  let keys := table.keys.mergeSort (fun x y => decide (x ≤ y))
  Projection.index keys.toArray (fun key => (table[key]?.getD []).find? (allow ∘ List.toArray))

theorem index_order (d : Application) (rows : List Row) (allow) :
    (index d rows allow).keys.Nodup ∧ (index d rows allow).keys.Pairwise (· ≤ ·) := by
  simp only [index,Projection.keys_index]
  refine ⟨(List.mergeSort_perm ..).symm.nodup Std.HashMap.nodup_keys,?_⟩
  apply (List.sorted_mergeSort (le:=fun x y : Row => decide (x ≤ y)) ?_ ?_ _).imp
  · exact fun h => of_decide_eq_true h
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ => List.le_trans
  · simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact List.le_total

private theorem index_witness (d : Application) (rows : List Row) (allow) (key) :
    (index d rows allow).witness key = (preimages d rows key).find? (allow ∘ List.toArray) := rfl

private theorem index_ok {d rows} (ok : computed d = some rows) (allow : Array Int → Bool) :
    Valid d.query (display d) allow (index d rows allow) := by
  refine ⟨(index_order ..).1,?_,?_⟩
  · intro key
    rw [List.mem_filter,Projection.accepts,index_witness,lookup,List.find?_isSome]
    simp only [index,Projection.keys_index,List.mem_mergeSort,grouped_mem,
      List.mem_filter,beq_iff_eq,Function.comp_apply,(computed_exact ok).2.2]
    grind
  · intro key row hit
    rw [index_witness,lookup] at hit
    obtain ⟨mem,eq⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some hit)
    exact ⟨((computed_exact ok).2.2 _).mp mem,
      by simpa only [Function.comp_apply] using List.find?_some hit,beq_iff_eq.mp eq⟩

def support (d : Application) (allow : Array Int → Bool := fun _ => true) : Option Projection :=
  if d.equations.isEmpty then visible d.query (display d) allow
  else (computed d).map (fun rows => index d rows allow)

theorem support_ok {d p allow} (ok : support d allow = some p) :
    Valid d.query (display d) allow p := by
  unfold support at ok
  split at ok
  · exact visible_ok ok
  · obtain ⟨rows,done,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact index_ok done allow

theorem support_order {d p allow} (ok : support d allow = some p)
    (active : d.equations.isEmpty = false) : p.keys.Pairwise (· ≤ ·) := by
  simp [support,active] at ok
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

private theorem group_bound (d : Application) (rows : List Row) :
    (grouped d rows).size ≤ rows.length := by
  induction rows with
  | nil => simp [grouped,List.groupByKey]
  | cons x xs ih =>
    simp only [grouped,List.groupByKey,List.foldr_cons,List.length_cons] at ih ⊢
    rw [Std.HashMap.size_alter]
    split
    · omega
    · split <;> omega

theorem support_bound {d p allow} (ok : support d allow = some p) :
    d.args.size * p.size ≤ 65536 := by
  unfold support at ok
  split at ok
  · exact rank_bound ok
  · obtain ⟨rows,done,rfl⟩ := Option.map_eq_some_iff.mp ok
    have length : (index d rows allow).size = (grouped d rows).size := by
      simp [index,Projection.index,Std.HashMap.length_keys]
    rw [length]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (group_bound d rows)) (computed_exact done).2.1

theorem support_relax {d p r f g} (small : support d f = some p)
    (large : support d g = some r) (includeRows : ∀ a, Statement d.query a → f a = true → g a = true) :
    p.size = r.size ∧ p.key? = r.key? ∧ ∀ key, p.accepts key = true → r.accepts key = true := by
  have valid := support_ok small
  unfold support at small large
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
#print axioms support_ok
#print axioms support_order
#print axioms support_relax
#print axioms Valid.perm
#print axioms support_bound

theorem support_exact {source all d allow p} (read : Application.parse source all = some d)
    (ok : support d allow = some p) :
    (p.keys.filter p.accepts).Nodup ∧
      ∀ key, key ∈ p.keys.filter p.accepts ↔
        ∃ a : Array Int, d.Realizes a ∧ allow a = true ∧ (d.shown a).toList = key := by
  obtain ⟨nd,mem,_⟩ := support_ok ok
  refine ⟨nd.filter _,fun key => ?_⟩
  rw [mem]
  simp only [display_eq,Application.realizes_iff read]
  exact ⟨fun ⟨row,h⟩ => ⟨row.toArray,h⟩,fun ⟨a,h⟩ => ⟨a.toList,by simpa using h⟩⟩

theorem support_witness {source all d allow p key row} (read : Application.parse source all = some d)
    (ok : support d allow = some p) (hit : p.witness key = some row) :
    d.Realizes row.toArray ∧ allow row.toArray = true ∧
      key ++ (d.hidden row.toArray).toList = row := by
  obtain ⟨stmt,extra,shown⟩ := (support_ok ok).witness hit
  refine ⟨(Application.realizes_iff read).mp stmt,extra,?_⟩
  rw [← shown,display_eq,← Array.toList_append,d.rejoin,List.toList_toArray]

def lines (source : String) : Option (List String) := do
  let d ← Application.parse source (allowAll := true)
  let p ← support d
  return (p.keys.filter p.accepts).map (render d.query)

theorem output {source rows} (ok : lines source = some rows) :
    ∃ d p, Application.parse source (allowAll := true) = some d ∧
      support d = some p ∧ (p.keys.filter p.accepts).Nodup ∧
      rows = (p.keys.filter p.accepts).map (render d.query) ∧
      ∀ line, line ∈ rows ↔
        ∃ a : Array Int, d.Realizes a ∧ render d.query (d.shown a).toList = line := by
  simp [lines,Option.bind_eq_some_iff] at ok
  obtain ⟨d,parsed,p,found,rfl⟩ := ok
  obtain ⟨nd,mem⟩ := support_exact parsed found
  refine ⟨d,p,parsed,found,nd,rfl,fun line => ?_⟩
  rw [List.mem_map]
  simp only [mem]
  constructor
  · rintro ⟨_,⟨a,h,_,rfl⟩,rendered⟩
    exact ⟨a,h,rendered⟩
  · rintro ⟨a,h,rendered⟩
    exact ⟨_,⟨a,h,trivial,rfl⟩,rendered⟩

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

#print axioms display_eq
#print axioms support_exact
#print axioms support_witness

#print axioms output
end No.AnswerSupport
