import SplitSupport
import ComponentProduct
import BoundarySlice

/- Run each disconnected source component once. The one remaining
   allowance pays for local analyses and rows, then for the cells
   materialized at each join. A failed component supplies no guesses. -/
namespace No.AnswerSupport.Components
open SignedText

-- A temporary equality is an additional test on one original input.
-- Unlike a source literal, it preserves the input vertex.
theorem partition_pin (q : Query) (i : Nat) (z : Int) :
    partition (pin q i z) = partition q := by
  apply append_unary
  rw [ports_eq]
  simp [Atom.left,Atom.right,reads,Operand.erase]
  exact List.length_filterMap_le _ _

theorem disconnected_pin (q : Query) (i : Nat) (z : Int) :
    disconnected (pin q i z) = disconnected q := by
  rw [disconnected_eq,disconnected_eq,partition_pin]
  rfl

#print axioms partition_pin
#print axioms disconnected_pin

-- Local rejection may inspect only positions this table reconstructs.
-- The final checker still tests all bindings and all original atoms.
private def available (m : Array Bool) : Expr → Bool
  | .arg i => m[i]? == some true
  | .lit _ => true
  | .bin _ x y => available m x && available m y

private theorem agrees {m : List Bool} {x y : Seed} (len : x.length = y.length)
    (eq : select m x = select m y) {e : Expr} (reads : available m.toArray e = true) :
    e.eval x.toArray = e.eval y.toArray := by
  induction e with
  | lit => rfl
  | arg i =>
    have hit := (selects len m).mp eq i (by simpa [available] using reads)
    simp [Expr.eval,hit]
  | bin _ _ _ l r =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp reads
    rw [Expr.eval,Expr.eval,l a,r b]

private def tests (q : Query) (mask : List Bool) :=
  let m := mask.toArray
  q.atoms.filter fun t => available m t.left && available m t.right

private def accept (q : Query) (mask : List Bool) :=
  let ts := tests q mask
  fun (r : Seed) =>
    let a := r.toArray
    r.length == q.args.size && ts.all fun t => decide (t.holds a)

private theorem keeps {q : Query} {m : List Bool} {x y : Seed}
    (stmt : Statement q y.toArray) (len : x.length = y.length)
    (eq : select m x = select m y) : accept q m x = true := by
  apply Bool.and_eq_true_iff.mpr
  have width : y.length = q.args.size := by simpa using stmt.1.symm
  refine ⟨beq_iff_eq.mpr (len.trans width),Array.all_eq_true_iff_forall_mem.mpr ?_⟩
  intro t hit
  obtain ⟨mem,ready⟩ := Array.mem_filter.mp hit
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ready
  apply decide_eq_true
  rw [Atom.holds,agrees len eq left,agrees len eq right]
  exact stmt.2.2 _ mem

private structure Piece where
  key : Nat
  rows : List Seed

private structure Bank where
  remaining : Nat
  pending : Bool
  parts : List Piece

-- Stop at a proved empty table. On an unresolved part, only its actual
-- unspent allowance survives. No candidate from that part is retained.
private def gather (q : Query) (d : Partition) (m : List Bool) : List Nat → Nat → Bank
  | [],cap => ⟨cap,false,[]⟩
  | k::ks,cap =>
    match trySolve (part q d k) (columns d.owner [k] m) cap with
    | .error left => {gather q d m ks left with pending := true}
    | .ok b =>
      let rows := b.rows.filter (fun r => r.length == q.args.size)
      if rows.isEmpty then ⟨b.remaining,true,[⟨k,[]⟩]⟩
      else
        let bank := gather q d m ks b.remaining
        {bank with parts := ⟨k,rows⟩ :: bank.parts}

private def charges (q : Query) (d : Partition) (ks : List Nat) :=
  (ks.map fun k => setup (part q d k)).sum

private def Tables (q : Query) (d : Partition) (m : List Bool) (ps : List Piece) :=
  ∀ p ∈ ps, Table q (columns d.owner [p.key] m) p.rows

private structure Good (q : Query) (d : Partition) (m : List Bool) (ks : List Nat)
    (cap : Nat) (a : Bank) : Prop where
  bounded : a.remaining ≤ cap
  tables : Tables q d m a.parts
  complete : a.pending = false → a.parts.map Piece.key = ks ∧ a.remaining + charges q d ks ≤ cap

variable {q : Query} {d : Partition} {m : List Bool} {k : Nat}
  {ks : List Nat} {fuel : Nat} {b : Batch} {a : Bank}

private theorem gathered (q d m ks fuel) : Good q d m ks fuel (gather q d m ks fuel) := by
  induction ks generalizing fuel with
  | nil => simp [gather]; exact ⟨Nat.le_refl _,by simp [Tables],by simp [charges]⟩
  | cons key ks ih =>
    rw [gather]
    split
    · rename_i left failed
      have t := ih left
      exact ⟨Nat.le_trans t.bounded (refused failed).1,t.tables,by simp⟩
    · rename_i result solved
      have found : solve (part q d key) (columns d.owner [key] m) fuel = some result :=
        by rw [solve,solved]; rfl
      obtain ⟨nd,_,cover⟩ := solve_ok found
      have cost := solve_cost found
      let rs := result.rows.filter fun r => r.length == q.args.size
      have one : Table q (columns d.owner [key] m) rs := by
        constructor
        · unfold List.Nodup at nd ⊢
          rw [List.pairwise_map] at nd ⊢
          exact nd.filter _
        · exact fun _ mem => beq_iff_eq.mp (List.mem_filter.mp mem).2
        · intro r valid
          obtain ⟨s,mem,len,same⟩ := cover r (restrict valid)
          exact ⟨s,List.mem_filter.mpr ⟨mem,by simp [len,show q.args.size = r.length by simpa using valid.1]⟩,same⟩
      have le : result.remaining ≤ fuel := by omega
      dsimp only
      split
      · rename_i empty
        have none : rs = [] := List.isEmpty_iff.mp empty
        rw [none] at one
        exact ⟨le,List.forall_mem_singleton.mpr one,by simp⟩
      · have t := ih result.remaining
        refine ⟨Nat.le_trans t.bounded le,List.forall_mem_cons.mpr ⟨one,t.tables⟩,?_⟩
        intro paid
        obtain ⟨same,prior⟩ := t.complete paid
        refine ⟨congrArg (key :: ·) same,?_⟩
        simp only [charges,List.map_cons,List.sum_cons] at prior ⊢
        omega

-- Only an unresolved or excessive product needs this pass. Check
-- directly observable predicates before trying to join the reduced
-- tables. Every tested candidate pays, including each rejected one.
private def narrow (limit volume : Option Nat) (q : Query) (d : Partition) (m : List Bool) :
    List Piece → Nat → List Piece × Nat
  | [],cap => ([],cap)
  | p::ps,cap =>
    let sub := part q d p.key
    let cost := (setup sub - q.args.size) * p.rows.length
    if cost ≤ cap ∧ limit.all (cost ≤ ·) ∧ volume.all (cost ≤ ·) then
      let keep := p.rows.filter (accept sub (columns d.owner [p.key] m))
      let head := {p with rows := keep}
      if keep.isEmpty then (head::ps,cap-cost)
      else
        let smaller := volume.map fun n => n / p.rows.length * keep.length
        let (tail,left) := narrow limit smaller q d m ps (cap-cost)
        (head::tail,left)
    else
      let (tail,left) := narrow limit volume q d m ps cap
      (p::tail,left)

private theorem narrowed (limit volume : Option Nat) {ps : List Piece} (ts : Tables q d m ps) (cap : Nat) :
    let rs := narrow limit volume q d m ps cap
    rs.2 ≤ cap ∧ Tables q d m rs.1 ∧ rs.1.map Piece.key = ps.map Piece.key := by
  induction ps generalizing cap volume with
  | nil => simp [narrow,Tables]
  | cons p ps ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ts
    rw [narrow]
    dsimp only
    split
    · let test := accept (part q d p.key) (columns d.owner [p.key] m)
      have tab : Table q (columns d.owner [p.key] m) (p.rows.filter test) := by
        constructor
        · have nd := first.distinct
          unfold List.Nodup at nd ⊢
          rw [List.pairwise_map] at nd ⊢
          exact nd.filter _
        · exact fun r hit => first.width r (List.mem_filter.mp hit).1
        · intro row stmt
          obtain ⟨s,h,eq⟩ := first.cover row stmt
          have len : s.length = row.length := (first.width s h).trans (by simpa using stmt.1)
          exact ⟨s,List.mem_filter.mpr ⟨h,keeps (restrict stmt) len eq⟩,eq⟩
      split
      · exact ⟨Nat.sub_le _ _,List.forall_mem_cons.mpr ⟨tab,rest⟩,rfl⟩
      · obtain ⟨size,valid,same⟩ := ih _ rest (cap - (setup (part q d p.key) - q.args.size) * p.rows.length)
        exact ⟨Nat.le_trans size (Nat.sub_le _ _),List.forall_mem_cons.mpr ⟨tab,valid⟩,congrArg (p.key :: ·) same⟩
    · obtain ⟨size,valid,same⟩ := ih volume rest cap
      exact ⟨size,List.forall_mem_cons.mpr ⟨first,valid⟩,congrArg (p.key :: ·) same⟩

-- Rebuilding the component predicates for a narrowing pass repeats
-- one source scan per stored table. A rejected plan never forces any
-- of its delayed products.
private def reduce (limit : Option Nat) (q : Query) (d : Partition) (m : List Bool) (a : Bank) : Option Bank := do
  let scan := a.parts.length * setup q
  guard (scan ≤ a.remaining)
  -- An unresolved component can only benefit from a proof of
  -- emptiness. Otherwise compare a screen with the product that
  -- remains, updating its size after each successful contraction.
  let share := if a.pending then none else limit
  let volume := share.map fun _ => a.parts.foldl (fun n p => n*p.rows.length) q.args.size
  let (ps,left) := narrow share volume q d m a.parts (a.remaining - scan)
  return ⟨left,a.pending,ps⟩

private theorem Good.reduce {limit} {a' : Bank} (ok : Good q d m ks fuel a)
    (hit : reduce limit q d m a = some a') : Good q d m ks fuel a' := by
  simp [Components.reduce,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,rfl⟩ := hit
  let share := if a.pending then none else limit
  let volume := share.map fun _ => a.parts.foldl (fun n p => n*p.rows.length) q.args.size
  obtain ⟨bound,valid,same⟩ := narrowed share volume ok.tables (a.remaining - a.parts.length * setup q)
  have size := Nat.le_trans bound (Nat.sub_le a.remaining _)
  refine ⟨Nat.le_trans size ok.bounded,valid,?_⟩
  intro all
  obtain ⟨keys,cost⟩ := ok.complete all
  exact ⟨same.trans keys,Nat.le_trans (Nat.add_le_add_right size _) cost⟩

-- Keep singleton factors on the inside. Moving a unique choice past
-- another table cannot change the enumeration order. A product is a
-- delayed computation until all of its suffixes fit the remaining cap.
private def arrange (ps : List Piece) :=
  let multiple := fun p : Piece => decide (1 < p.rows.length)
  ps.filter multiple ++ ps.filter (fun p => !multiple p)

private theorem order (ps) : (arrange ps).Perm ps := List.filter_append_perm _ _

private structure Product where
  remaining : Nat
  count : Nat
  rows : Thunk (List Seed)

private def stage (q : Query) (d : Partition) : List Piece → Nat → Option Product
  | [],_ => none
  | p::ps,cap =>
    if ps.isEmpty then some ⟨cap,p.rows.length,Thunk.mk fun _ => p.rows⟩
    else do
      let tail ← stage q d ps cap
      let n := p.rows.length * tail.count
      let cost := q.args.size * n
      guard (cost ≤ tail.remaining)
      return ⟨tail.remaining-cost,n,Thunk.mk fun _ => cross q.args.size d.owner p.key p.rows tail.rows.get⟩

private theorem staged {ps : List Piece} {out : Product}
    (valid : Tables q d m ps) (distinct : (ps.map Piece.key).Nodup)
    (ok : stage q d ps fuel = some out) :
    Table q (columns d.owner (ps.map Piece.key) m) out.rows.get ∧
      out.rows.get.length = out.count ∧ out.remaining ≤ fuel ∧
      (2 ≤ ps.length → out.remaining + q.args.size * out.count ≤ fuel) := by
  induction ps generalizing out with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp distinct
    rw [stage] at ok
    split at ok
    · rename_i empty
      obtain rfl := List.isEmpty_iff.mp empty
      cases ok
      exact ⟨one,rfl,Nat.le_refl _,by simp⟩
    · simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨tail,found,paid,rfl⟩ := ok
      obtain ⟨tab,len,bound,_⟩ := ih rest unique found
      refine ⟨one.join fresh tab,?_,Nat.le_trans (Nat.sub_le _ _) bound,?_⟩
      · change (cross _ _ _ _ _).length = _
        rw [size,len]
      · intro _
        dsimp
        omega

private def release (limit : Option Nat) (q : Query) (d : Partition) (a : Bank) : Option Batch :=
  if a.parts.any (fun p => p.rows.isEmpty) then some ⟨a.remaining,[]⟩
  else if a.pending then none
  else do
    let out ← stage q d (arrange a.parts) a.remaining
    guard (limit.all (q.args.size * out.count ≤ ·))
    return ⟨out.remaining,out.rows.get⟩

def completedSetup (q : Query) (d : Partition) (ks : List Nat) (rows : List Seed) :=
  if rows.isEmpty then 0 else charges q d ks

private theorem released (ok : Good q d m ks fuel a) (nd : ks.Nodup) (many : 2 ≤ ks.length)
    {limit : Option Nat} (done : release limit q d a = some b) :
    Table q (columns d.owner ks m) b.rows ∧
    b.remaining + q.args.size * b.rows.length + completedSetup q d ks b.rows ≤ fuel := by
  unfold release at done
  split at done
  · rename_i empty
    obtain ⟨p,h,none⟩ := List.any_eq_true.mp empty
    have valid := ok.tables p h
    rw [List.isEmpty_iff.mp none] at valid
    cases done
    exact ⟨valid.empty _,by simpa [completedSetup] using ok.bounded⟩
  split at done <;> try contradiction
  rename_i complete
  obtain ⟨all,paid⟩ := ok.complete (Bool.eq_false_iff.mpr complete)
  have perm := order a.parts
  have prior := perm.map Piece.key
  rw [all] at prior
  obtain ⟨out,found,step⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp step
  cases eq
  obtain ⟨rows,len,_,cost⟩ := staged (m:=m)
    (fun p hp => ok.tables p (perm.mem_iff.mp hp)) (prior.nodup_iff.mpr nd) found
  have same : columns d.owner ((arrange a.parts).map Piece.key) m = columns d.owner ks m := by
    unfold columns
    apply List.map_congr_left
    rintro ⟨v,i⟩ _
    exact congrArg (v && ·) (Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem,prior.mem_iff]))
  rw [same] at rows
  have size : (arrange a.parts).length = ks.length := by simpa using prior.length_eq
  specialize cost (by omega)
  refine ⟨rows,?_⟩
  simp only [len,completedSetup]
  split <;> omega

-- Delay a large join when the other slices still need room. This
-- threshold only triggers screening. The reduced tables may use all
-- the remaining allowance, and every predicate check is charged.
private def collectBelow (limit : Option Nat) (q : Query) (d : Partition)
    (m : List Bool) (ks : List Nat) (cap : Nat) : Option Batch :=
  let a := gather q d m ks cap
  release limit q d a <|> (reduce limit q d m a).bind (release none q d)

private theorem below_ok {limit} (nd : ks.Nodup) (many : 2 ≤ ks.length)
    (ok : collectBelow limit q d m ks fuel = some b) :
    Table q (columns d.owner ks m) b.rows ∧
    b.remaining + q.args.size * b.rows.length + completedSetup q d ks b.rows ≤ fuel := by
  let a := gather q d m ks fuel
  have good := gathered q d m ks fuel
  change (release limit q d a <|> (reduce limit q d m a).bind (release none q d)) = some b at ok
  cases first : release limit q d a with
  | some r =>
    rw [first] at ok
    cases ok
    exact released good nd many first
  | none =>
    rw [first] at ok
    obtain ⟨smaller,hit,done⟩ := Option.bind_eq_some_iff.mp ok
    exact released (good.reduce hit) nd many done

def collect (q : Query) (d : Partition) (m : List Bool) (ks : List Nat) (cap : Nat) :=
  collectBelow none q d m ks cap

theorem collected (nd : ks.Nodup) (many : 2 ≤ ks.length) (ok : collect q d m ks fuel = some b) :
    Table q (columns d.owner ks m) b.rows ∧
    b.remaining + q.args.size * b.rows.length + completedSetup q d ks b.rows ≤ fuel :=
  below_ok nd many ok

private theorem all_columns (d : Partition) (len : m.length = q.args.size) :
    columns d.owner (keys q d) m = m := by
  apply List.ext_getElem?
  intro i
  cases hit : m[i]? with
  | none => simp [columns,List.getElem?_zipIdx,hit]
  | some b =>
    have lt : i < q.args.size := len ▸ (List.getElem?_eq_some_iff.mp hit).1
    simp [columns,List.getElem?_zipIdx,hit,key_mem (d:=d) lt]

-- The incidence scan may relabel every position once per source
-- occurrence. Selecting the atoms of a part makes one additional
-- source traversal. Neither estimate depends on a Cartesian width.
@[inline] def scanCost (q : Query) := q.args.size * setup q

def separated (q : Query) (d : Partition) (m : List Bool) : Option Batch := do
  let blocks := keys q d
  let cost := scanCost q + (blocks.length+1) * setup q
  guard (2 ≤ blocks.length ∧ cost ≤ cellLimit)
  collect q d m blocks (cellLimit-cost)

theorem separated_ok (width : m.length = q.args.size) (ok : separated q d m = some b) :
    Table q m b.rows ∧ scanCost q + ((keys q d).length+1) * setup q +
      b.remaining + q.args.size * b.rows.length +
      completedSetup q d (keys q d) b.rows ≤ cellLimit := by
  simp [separated,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨table,bound⟩ := collected (keys_nodup q d) ok.1.1 ok.2
  rw [all_columns d width] at table
  exact ⟨table,by omega⟩

-- Specialization keeps the original row width. The selected origin
-- is a literal in every local predicate, including its aliases. Only
-- the first table owns its restored position.
private def slice (q : Query) (d : Partition) (m : List Bool) (i limit : Nat)
    (blocks : List Nat) (cost : Nat) (z : Int) (cap : Nat) : Option Batch := do
  guard (2 ≤ blocks.length ∧ cost ≤ cap)
  collectBelow (some limit) (specialize q i z) d m blocks (cap-cost)

private theorem slice_ok {i limit cost z cap} (width : m.length = q.args.size)
    (ok : slice q d m i limit (keys q d) cost z cap = some b) :
    ValidBatch (pin q i z) m cap b := by
  simp [slice,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨table,bound⟩ := below_ok (keys_nodup q d) ok.1.1 ok.2
  rw [all_columns d width] at table
  rw [specialize_size] at bound
  refine ⟨table.distinct,?_,?_⟩
  · change b.remaining + q.args.size * b.rows.length ≤ cap
    omega
  · intro row valid
    obtain ⟨stmt,known⟩ := pin_at valid
    obtain ⟨seed,mem,same⟩ := table.cover row (specialize_ok stmt known)
    exact ⟨seed,mem,by simpa [stmt.1] using table.width _ mem,same⟩

-- The first branch is the last value in rank order. If it already
-- closes within a proportional share, keep that grid and the ordinary
-- search for its siblings. Its cells and setup are charged exactly once.
private def reuse (q : Query) (m : List Bool) (i : Nat) (tested : Int)
    (spent : Nat) (rows : List Seed) (z : Int) (cap : Nat) : Option Batch :=
  if z = tested then
    if spent ≤ cap then some ⟨cap-spent,rows⟩ else none
  else pinned q m i z cap

private theorem reused {i tested limit spent rows z cap}
    (first : grid (pin q i tested) m limit = .ready spent rows)
    (ok : reuse q m i tested spent rows z cap = some b) :
    ValidBatch (pin q i z) m cap b := by
  unfold reuse at ok
  split at ok
  · subst z
    split at ok <;> try contradiction
    cases ok
    obtain ⟨nd,_,cost,cover⟩ := grid_ready first
    exact ⟨nd,by dsimp; omega,cover⟩
  · exact pinned_ok ok

-- Reuse the first affordable closure in rank order. An empty
-- contradiction alone cannot price the other slices. Otherwise
-- label the residual graph once for all values of this boundary.
private def route (q : Query) (m : List Bool) (b : Boundary) (fuel : Nat) :
    Nat × (Int → Nat → Option Batch) :=
  let setupPin := setup q + 4
  let scan := setupPin + 2 * setup q + scanCost q
  let direct := pinned q m b.slot
  if q.args.size < 3 ∨ fuel < scan + (setupPin + q.args.size) * b.width then
    (0,direct)
  else
    let inspect := fun _ : Unit =>
      match disconnected (specialize q b.slot 0) with
      | none => (scan,direct)
      | some d =>
        let ks := keys q d
        (scan,slice q d m b.slot ((fuel-scan) / b.width) ks (ks.length * setup q))
    let z := b.value (b.width-1)
    match grid (pin q b.slot z) m (fuel / b.width - setupPin) with
    | .ready spent rows =>
      if spent = 0 ∧ b.width > 1 then inspect () else (0,reuse q m b.slot z spent rows)
    | .wide _ => inspect ()

private theorem route_ok {choice fuel z n} (width : m.length = q.args.size)
    (hit : (route q m choice fuel).2 z n = some b) :
    ValidBatch (pin q choice.slot z) m n b := by
  unfold route at hit
  dsimp only at hit
  split at hit
  · exact pinned_ok hit
  split at hit
  · rename_i first
    split at hit
    · split at hit
      · exact pinned_ok hit
      · exact slice_ok width hit
    · exact reused first hit
  split at hit
  · exact pinned_ok hit
  · exact slice_ok width hit

def connectedPlan (q : Query) (m : List Bool) (options : List Boundary)
    (cap : Nat) : Option Batch := do
  let base := setup q
  guard (base ≤ cap)
  let fuel := cap - base
  let b ← choose q (eligibleBoundaries q [] fuel options true)
  let picked := route q m b fuel
  guard (picked.1 ≤ fuel)
  solveAt q b (fuel-picked.1) picked.2

-- The failed closure probe, specialization, labeling and key scan
-- are charged once when used. Every child also pays setup, even a
-- certified empty one. Its tables and tests draw from the same balance.
theorem connected_ok {options cap} (width : m.length = q.args.size)
    (pending : grid q m cellLimit = .wide options)
    (ok : connectedPlan q m options cap = some b) :
    ValidBatch q m cap b ∧ ∃ c ∈ options, 1 ≤ c.width ∧
      setup q + (route q m c (cap - setup q)).1 + (setup q + 4) * c.width +
        b.remaining + q.args.size * b.rows.length ≤ cap := by
  simp [connectedPlan,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨enough,choice,picked,paid,done⟩ := ok
  obtain ⟨member,positive,_⟩ := choose_fresh picked
  obtain ⟨⟨nd,cost,cover⟩,bound⟩ :=
    solveAt_ok pending member (fun _ _ _ => route_ok width) done
  exact ⟨⟨nd,by omega,cover⟩,choice,member,positive,by omega⟩

private def plan (q : Query) (m : List Bool) (options : List Boundary) : Option Batch :=
  if m.length = q.args.size ∧ 2 ≤ q.args.size ∧ scanCost q + setup q ≤ cellLimit then
    if let some d := disconnected q then separated q d m
    else connectedPlan q m options (cellLimit - scanCost q)
  else wideWithin q m options cellLimit

-- A direct box keeps its existing rank order and charge. On a wide
-- query, inspect the incidence graph before making any split choices.
def candidates (q : Query) (m : List Bool) : Option (List Seed) :=
  match grid q m cellLimit with
  | .ready _ rows => some rows
  | .wide options => (plan q m options).map Batch.rows

theorem candidates_ok {rows} (ok : candidates q m = some rows) :
    (rows.map (select m)).Nodup ∧ q.args.size * rows.length ≤ cellLimit ∧
    ∀ row : Seed, Statement q row.toArray →
      ∃ seed ∈ rows, seed.length = row.length ∧ select m seed = select m row := by
  cases outer : grid q m cellLimit with
  | ready cost seeds =>
    simp only [candidates,outer,Option.some.injEq] at ok
    obtain ⟨nd,bound,size,cover⟩ := grid_ready outer
    subst seeds
    exact ⟨nd,Nat.le_trans size bound,cover⟩
  | wide bs =>
    simp only [candidates,outer] at ok
    obtain ⟨result,done,rfl⟩ := Option.map_eq_some_iff.mp ok
    have connected {cap} (fits : cap ≤ cellLimit) (hit : wideWithin q m bs cap = some result) :
        (result.rows.map (select m)).Nodup ∧ q.args.size * result.rows.length ≤ cellLimit ∧
        ∀ row : Seed, Statement q row.toArray →
          ∃ seed ∈ result.rows, seed.length = row.length ∧ select m seed = select m row := by
      obtain ⟨nd,bound,cover⟩ := wideWithin_ok outer hit
      exact ⟨nd,by omega,cover⟩
    unfold plan at done
    split at done
    · rename_i small
      split at done
      · obtain ⟨table,bound⟩ := separated_ok small.1 done
        refine ⟨table.distinct,by omega,?_⟩
        intro row valid
        obtain ⟨seed,mem,same⟩ := table.cover row valid
        exact ⟨seed,mem,(table.width _ mem).trans (by simpa using valid.1),same⟩
      · obtain ⟨distinct,bound,cover⟩ := (connected_ok small.1 outer done).1
        exact ⟨distinct,by omega,cover⟩
    · exact connected (Nat.le_refl _) done

#print axioms collected
#print axioms separated_ok
#print axioms connected_ok
#print axioms candidates_ok
end No.AnswerSupport.Components
