import AnswerSupport

/- A sequence of bounded splits can settle an otherwise wide grid.
   Each branch is a constraint on an original coordinate. It changes
   neither the statement to check nor the order of reconstructed fields. -/
namespace No.AnswerSupport
open SignedText

private abbrev Seed := List Int
private def atSlot (i : Nat) (row : Seed) := row[i]?.getD 0

-- A selected coordinate distinguishes its branch even after forgetting
-- the dependent outputs. Its position is the number of earlier inputs.
private theorem selected_at {mask : List Bool} {i} (keep : mask[i]? = some true) (xs : Seed) :
    (select mask xs)[(mask.take i).count true]? = xs[i]? := by
  induction i generalizing mask xs with
  | zero =>
    cases mask with
    | nil => contradiction
    | cons b mask =>
      have : b = true := Option.some.inj keep
      cases xs <;> simp [select,this]
  | succ i ih =>
    cases mask with
    | nil => contradiction
    | cons b mask =>
      cases xs with
      | nil => simp [select]
      | cons x xs =>
        have h := ih (mask:=mask) keep xs
        cases b <;> simpa [select] using h

private theorem atSlot_eq {mask : List Bool} {i} (keep : mask[i]? = some true) {xs ys}
    (same : select mask xs = select mask ys) : atSlot i xs = atSlot i ys := by
  rw [atSlot,atSlot,← selected_at keep xs,← selected_at keep ys,same]

def pin (q : Query) (i : Nat) (z : Int) : Query :=
  let t : Atom := ⟨.arg i false,.lit z false,false,false,true⟩
  {q with atoms := q.atoms.push t}

@[simp] theorem pin_source (q : Query) (i : Nat) (z : Int) (k : Nat) :
    sourceIndex (pin q i z) k = sourceIndex q k := rfl

private theorem pin_iff (q : Query) (i : Nat) (z : Int) (row : Seed) :
    Statement (pin q i z) row.toArray ↔ Statement q row.toArray ∧ atSlot i row = z := by
  let test : Atom := ⟨.arg i false,.lit z false,false,false,true⟩
  have check : test.holds row.toArray ↔ atSlot i row = z := by
    simp [test,atSlot,Atom.holds,Atom.left,Atom.right,Operand.erase,Expr.eval]
  constructor
  · rintro ⟨size,args,all⟩
    exact ⟨⟨size,args,fun t mem => all t (Array.mem_push.mpr (.inl mem))⟩,
      check.mp (all test (Array.mem_push.mpr (.inr rfl)))⟩
  · rintro ⟨⟨size,args,all⟩,eq⟩
    refine ⟨size,args,?_⟩
    intro t member
    rcases Array.mem_push.mp member with old | rfl
    · exact all t old
    · exact check.mpr eq

private def under (i : Nat) (z : Int) (rs : List Seed) :=
  rs.filter (fun r => atSlot i r == z)

private theorem under_mem {i z rs r} : r ∈ under i z rs ↔ r ∈ rs ∧ atSlot i r = z := by
  simp [under]

structure Batch where
  remaining : Nat
  rows : List (List Int)

def ValidBatch (q : Query) (mask : List Bool) (cap : Nat) (b : Batch) : Prop :=
  (b.rows.map (select mask)).Nodup ∧
  b.remaining + q.args.size * b.rows.length ≤ cap ∧
  ∀ row : List Int, Statement q row.toArray →
    ∃ seed ∈ b.rows, seed.length = row.length ∧ select mask seed = select mask row

-- One atom, one source argument and its incidence, and one literal.
-- Account for the pinned query before planning even an empty branch.
private def fee (q : Query) := setup q + 4

private theorem fee_eq (q : Query) (i : Nat) (z : Int) :
    fee q = setup (pin q i z) := by
  simp only [fee,pin,setup,Array.foldl_push]
  rfl

-- Refusal carries the unused allowance, never a candidate prefix.
-- The enclosing product can spend that remainder proving a different
-- component empty. The public census still returns no partial list.
abbrev Attempt := Except Nat Batch

private theorem bound_ok {a : Attempt} {f : Batch → Attempt} {b}
    (h : (a >>= f) = .ok b) : ∃ v, a = .ok v ∧ f v = .ok b := by
  cases a with
  | error => contradiction
  | ok v => exact ⟨v,rfl,h⟩

private theorem yielded {r : Attempt} {b} (h : r.toOption = some b) : r = .ok b := by
  cases r <;> simp_all [Except.toOption]

-- The recursive callback can inspect a child only after its setup
-- has been paid. Even if the child has no rows its allowance is smaller.
private abbrev Next (cap : Nat) := Nat → Query → (n : Nat) → n < cap → Attempt

private def branch {cap} (next : Next cap) (q : Query) (i : Nat) (z : Int) (tail : Batch) :
    Attempt := do
  if paid : fee q ≤ tail.remaining ∧ tail.remaining ≤ cap then
    let child ← next (sourceIndex q i) (pin q i z) (tail.remaining - fee q) (by unfold fee at *; omega)
    return ⟨child.remaining, under i z child.rows ++ tail.rows⟩
  else .error tail.remaining

def eligibleBoundaries (q : Query) (seen : List Nat) (fuel : Nat) (bs : List Boundary)
    (separate : Bool := false) :=
  let perChoice := fee q + q.args.size
  bs.filter fun b => decide (sourceIndex q b.slot ∉ seen ∧ b.width * perChoice ≤ fuel ∧
    (b.settled = false ∨ separate = true ∧ q.args[b.slot]?.any (fun a => a.value.isNone) = true))

-- Pinning changes only the comparisons, so each original coordinate
-- permanently leaves the eligible set after its first specialization.
theorem choose_fresh {q seen fuel bs b separate}
    (ok : choose q (eligibleBoundaries q seen fuel bs separate) = some b) :
    b ∈ bs ∧ 1 ≤ b.width ∧ sourceIndex q b.slot ∉ seen := by
  obtain ⟨hit,width,_⟩ := choose_spec ok
  obtain ⟨mem,valid⟩ := List.mem_filter.mp hit
  exact ⟨mem,width,(of_decide_eq_true valid).1⟩

private def splitRows {cap} (next : Next cap) (q : Query) (seen : List Nat) (base : Nat)
    (options : List Boundary) : Attempt := do
  if base ≤ cap then
    match choose q (eligibleBoundaries q seen (cap-base) options) with
    | none => .error (cap-base)
    | some b => b.choices.foldrM (branch next q b.slot) ⟨cap-base,[]⟩
  else .error cap

-- Each child receives the remainder from its preceding sibling.
-- A child only starts after its parent has paid setup.
private def search (q : Query) (mask : List Bool) (cap : Nat) (seen : List Nat) : Attempt :=
  match grid q mask cap with
  | .ready spent rows => .ok ⟨cap-spent,rows⟩
  | .wide options =>
    splitRows (cap:=cap) (fun i c n _ => search c mask n (i::seen)) q seen 0 options
termination_by cap

private def Sound {cap} (next : Next cap) (mask : List Bool) :=
  ∀ i q n h b, next i q n h = .ok b → ValidBatch q mask n b

private theorem sweep {q mask i zs fuel batch cap} {next : Int → Next cap}
    (children : ∀ z n h child, next z (sourceIndex q i) (pin q i z) n h = .ok child →
      ValidBatch (pin q i z) mask n child) (keep : mask[i]? = some true)
    (unique : List.Nodup zs)
    (hit : zs.foldrM (fun z => branch (next z) q i z) (Batch.mk fuel []) = .ok batch) :
    (batch.rows.map (select mask)).Nodup ∧
    batch.remaining + fee q * zs.length + q.args.size * batch.rows.length ≤ fuel ∧
    (∀ row ∈ batch.rows, atSlot i row ∈ zs) ∧
    ∀ row : Seed, Statement q row.toArray → atSlot i row ∈ zs →
      ∃ seed ∈ batch.rows, seed.length = row.length ∧ select mask seed = select mask row := by
  induction zs generalizing batch with
  | nil =>
    cases hit
    simp
  | cons z zs ih =>
    rw [List.foldrM_cons] at hit
    obtain ⟨tail,prev,step⟩ := bound_ok hit
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    obtain ⟨distinct,budget,part,cover⟩ := ih nd prev
    unfold branch at step
    split at step <;> try contradiction
    next paid =>
      obtain ⟨child,solved,joined⟩ := bound_ok step
      cases joined
      obtain ⟨inside,cost,all⟩ := children z _ _ child solved
      refine ⟨?_,?_,?_,?_⟩
      · rw [List.map_append,List.nodup_append]
        refine ⟨?_,distinct,?_⟩
        · unfold List.Nodup at inside ⊢
          rw [List.pairwise_map] at inside ⊢
          exact inside.filter _
        intro a x b y eq
        obtain ⟨r,h,rfl⟩ := List.mem_map.mp x
        obtain ⟨s,g,rfl⟩ := List.mem_map.mp y
        apply fresh
        rw [← (under_mem.mp h).2,atSlot_eq keep eq]
        exact part _ g
      · have le := Nat.mul_le_mul_left q.args.size
          (show (under i z child.rows).length ≤ child.rows.length from List.filter_sublist.length_le)
        change child.remaining + q.args.size * child.rows.length ≤ tail.remaining - fee q at cost
        simp only [List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
      · intro row mem
        rcases List.mem_append.mp mem with left | right
        · exact List.mem_cons.mpr (.inl (under_mem.mp left).2)
        · exact List.mem_cons_of_mem _ (part _ right)
      · intro row stmt mem
        rcases List.mem_cons.mp mem with here | later
        · obtain ⟨seed,seen,len,same⟩ := all row ((pin_iff ..).mpr ⟨stmt,here⟩)
          exact ⟨seed,List.mem_append.mpr (.inl (under_mem.mpr
            ⟨seen,(atSlot_eq keep same).trans here⟩)),len,same⟩
        · obtain ⟨seed,seen,len,same⟩ := cover row stmt later
          exact ⟨seed,List.mem_append.mpr (.inr seen),len,same⟩

private theorem split_valid {q mask cap base bs result observed seen} {next : Next cap}
    (children : Sound next mask) (pending : grid q mask observed = .wide bs)
    (ok : splitRows next q seen base bs = .ok result) :
    ValidBatch q mask cap result ∧
    ∃ b ∈ bs, 1 ≤ b.width ∧ ∀ z,
      base + setup (pin q b.slot z) * b.width + q.args.size * result.rows.length ≤ cap := by
  unfold splitRows at ok
  split at ok <;> try contradiction
  rename_i fits
  split at ok <;> try contradiction
  rename_i b pick
  have done := ok
  obtain ⟨mem,width,_⟩ := choose_fresh pick
  obtain ⟨sel,unique,seen⟩ := grid_wide pending mem
  have usable := (of_decide_eq_true (List.mem_filter.mp (choose_mem pick)).2).2.2
  have keep := sel.resolve_right (by simp at usable; simp [usable])
  obtain ⟨distinct,bound,_,cover⟩ :=
    sweep (next := fun _ => next) (fun _ _ _ _ => children _ _ _ _ _) keep unique done
  refine ⟨⟨distinct,by omega,?_⟩,b,mem,width,?_⟩
  · intro row stmt
    exact cover row stmt (by simpa [atSlot] using seen _ stmt)
  · intro z
    rw [← fee_eq]
    simp only [Boundary.choices,List.length_map,List.length_range] at bound
    omega

private theorem search_ok {q mask cap seen result} (ok : search q mask cap seen = .ok result) :
    ValidBatch q mask cap result := by
  induction cap using Nat.strongRecOn generalizing q seen result with
  | ind cap ih =>
    rw [search] at ok
    split at ok
    · next spent seeds ready =>
      cases ok
      obtain ⟨distinct,limit,cost,cover⟩ := grid_ready ready
      refine ⟨distinct,?_,cover⟩
      dsimp only
      omega
    · next options pending =>
      exact (split_valid (fun _ _ _ lt _ hit => ih _ lt hit) pending ok).1

-- No failed branch can restore a spent unit. In particular, after the
-- first unresolved child the complete sibling prefix has already paid.
private def left : Attempt → Nat
  | .ok b => b.remaining
  | .error rest => rest

private theorem balance {cap} {next : Next cap} (child : ∀ i q n h, left (next i q n h) ≤ n)
    (q : Query) (i : Nat) (zs : List Int) (initial : Batch) :
    left (zs.foldrM (branch (cap:=cap) next q i) initial) ≤ initial.remaining := by
  induction zs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    rw [List.foldrM_cons]
    refine Nat.le_trans ?_ ih
    cases tail : zs.foldrM (branch next q i) initial with
    | error => exact Nat.le_refl _
    | ok b =>
      change left (branch next q i z b) ≤ b.remaining
      unfold branch
      split
      · rename_i paid
        have cost := child (sourceIndex q i) (pin q i z) (b.remaining-fee q)
          (by unfold fee at *; omega)
        cases found : next _ _ _ _ <;> rw [found] at cost <;>
          exact Nat.le_trans cost (Nat.sub_le _ _)
      · exact Nat.le_refl _

private theorem search_left (q m cap seen) : left (search q m cap seen) ≤ cap := by
  induction cap using Nat.strongRecOn generalizing q seen with
  | ind cap ih =>
    rw [search]
    split
    · exact Nat.sub_le _ _
    · unfold splitRows
      split
      · split
        · exact Nat.sub_le _ _
        · apply Nat.le_trans (balance (fun _ _ _ h => ih _ h _ _) _ _ _ _)
          exact Nat.sub_le _ _
      · exact Nat.le_refl _

def trySolve (q : Query) (mask : List Bool) (cap : Nat) : Attempt :=
  let limit := min cap cellLimit
  if setup q ≤ limit then search q mask (limit-setup q) [] else .error limit

theorem refused {q mask cap rest} (hit : trySolve q mask cap = .error rest) :
    rest ≤ cap ∧ (setup q ≤ min cap cellLimit → setup q + rest ≤ min cap cellLimit) := by
  unfold trySolve at hit
  dsimp only at hit
  split at hit
  · have h := search_left q mask (min cap cellLimit - setup q) []
    rw [hit,left] at h
    omega
  · cases hit
    omega

-- A component caller pays setup before entering even a direct box.
def solve (q : Query) (mask : List Bool) (cap : Nat) : Option Batch :=
  (trySolve q mask cap).toOption

private theorem done {q mask cap result} (ok : solve q mask cap = some result) :
    setup q ≤ min cap cellLimit ∧ search q mask (min cap cellLimit - setup q) [] = .ok result := by
  have h := yielded ok
  unfold trySolve at h
  dsimp only at h
  split at h <;> try contradiction
  exact ⟨by assumption,h⟩

theorem solve_cost {q mask cap result} (ok : solve q mask cap = some result) :
    setup q + result.remaining + q.args.size * result.rows.length ≤ min cap cellLimit := by
  have ok := done ok
  have bound := (search_ok ok.2).2.1
  omega

theorem solve_ok {q mask cap result} (ok : solve q mask cap = some result) :
    (result.rows.map (select mask)).Nodup ∧ result.remaining + q.args.size * result.rows.length ≤ cap ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ result.rows, seed.length = row.length ∧ select mask seed = select mask row := by
  have ok := done ok
  obtain ⟨distinct,bound,cover⟩ := search_ok ok.2
  exact ⟨distinct,by omega,cover⟩

private def fromOption : Option Batch → Attempt
  | none => .error 0
  | some b => .ok b

-- A different planner may supply the children of a single cut.
-- The original boundary iterator and its accounting remain unchanged.
def solveAt (q : Query) (b : Boundary) (cap : Nat)
    (child : Int → Nat → Option Batch) : Option Batch := do
  guard (fee q * b.width ≤ cap)
  -- A forced output need not occur in the input mask. There is
  -- only one branch, so it needs no private digit to separate it.
  if b.width = 1 then child (b.value 0) (cap - fee q)
  else
    let next := fun z => (fun _ _ n _ => fromOption (child z n) : Next cap)
    (b.choices.foldrM (fun z => branch (next z) q b.slot z) (Batch.mk cap [])).toOption

theorem solveAt_ok {q m limit bs b cap child result}
    (pending : grid q m limit = .wide bs) (mem : b ∈ bs)
    (children : ∀ z n batch, child z n = some batch → ValidBatch (pin q b.slot z) m n batch)
    (ok : solveAt q b cap child = some result) :
    ValidBatch q m cap result ∧
    result.remaining + (setup q + 4) * b.width + q.args.size * result.rows.length ≤ cap := by
  have ⟨keep,unique,cover⟩ := grid_wide pending mem
  let next := fun z => (fun _ _ n _ => fromOption (child z n) : Next cap)
  have handles : ∀ z n h batch,
      next z (sourceIndex q b.slot) (pin q b.slot z) n h = .ok batch →
        ValidBatch (pin q b.slot z) m n batch := by
    intro z n _ batch hit
    apply children
    change fromOption (child z n) = .ok batch at hit
    cases done : child z n <;> rw [done] at hit <;> cases hit
    rfl
  unfold solveAt at ok
  simp only [guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,feeFits,done⟩ := ok
  split at done
  · rename_i one
    obtain ⟨distinct,cost,all⟩ := children _ _ _ done
    change result.remaining + q.args.size * result.rows.length ≤ cap - fee q at cost
    have paid : fee q ≤ cap := by simpa [one] using (show fee q * b.width ≤ cap by
      split at feeFits <;> first | assumption | contradiction)
    simp only [one,Nat.mul_one,fee] at cost paid ⊢
    refine ⟨⟨distinct,by omega,?_⟩,by omega⟩
    intro row stmt
    apply all row
    apply (pin_iff ..).mpr
    have value := cover _ stmt
    simp [Boundary.choices,one,List.range_succ] at value
    exact ⟨stmt, value⟩
  rename_i many
  have kept := keep.resolve_right (fun h => many h.1)
  obtain ⟨distinct,paid,_,all⟩ := sweep (next := next) handles kept unique (yielded done)
  simp only [Boundary.choices,List.length_map,List.length_range,fee] at paid
  refine ⟨⟨distinct,by omega,?_⟩,paid⟩
  intro row stmt
  exact all row stmt (by simpa [atSlot] using cover _ stmt)

theorem pin_at {q i z row} (stmt : Statement (pin q i z) row) :
    Statement q row ∧ row[i]?.getD 0 = z := by
  simpa [atSlot] using (pin_iff q i z row.toList).mp (by simpa using stmt)

def pinned (q : Query) (mask : List Bool) (i : Nat) (z : Int) (cap : Nat) :=
  (search (pin q i z) mask cap [sourceIndex q i]).toOption

theorem pinned_ok {q m i z n b} (ok : pinned q m i z n = some b) :
    ValidBatch (pin q i z) m n b :=
  search_ok (yielded ok)

-- Reuse a wide grid after an outer caller has debited its own scan.
def wideWithin (q : Query) (mask : List Bool) (bs : List Boundary) (cap : Nat) : Option Batch :=
  (splitRows (cap:=min cap cellLimit) (fun i c n _ => search c mask n [i]) q [] (setup q) bs).toOption

theorem wideWithin_ok {q mask bs cap result} (pending : grid q mask cellLimit = .wide bs)
    (ok : wideWithin q mask bs cap = some result) :
    (result.rows.map (select mask)).Nodup ∧ result.remaining + q.args.size * result.rows.length ≤ cap ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ result.rows, seed.length = row.length ∧ select mask seed = select mask row := by
  obtain ⟨⟨distinct,bound,cover⟩,_⟩ :=
    split_valid (fun _ _ _ _ _ hit => search_ok hit) pending (yielded ok)
  exact ⟨distinct,Nat.le_trans bound (Nat.min_le_left _ _),cover⟩

def wide (q : Query) (mask : List Bool) (bs : List Boundary) : Option (List (List Int)) :=
  (wideWithin q mask bs cellLimit).map Batch.rows

-- No factor scan or setup charge is needed on direct success.
def independent (q : Query) (mask : List Bool) : Option (List Seed) :=
  match grid q mask cellLimit with
  | .ready _ rows => some rows
  | .wide bs => wide q mask bs

theorem independent_wide {q mask bs} (pending : grid q mask cellLimit = .wide bs) :
    independent q mask = wide q mask bs := by rw [independent,pending]

theorem split_ok {q mask bs rows} (pending : grid q mask cellLimit = .wide bs)
    (ok : independent q mask = some rows) :
    (rows.map (select mask)).Nodup ∧
    (∃ b ∈ bs, 1 ≤ b.width ∧
      ∀ z, setup q + setup (pin q b.slot z) * b.width + q.args.size * rows.length ≤ cellLimit) ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ rows, seed.length = row.length ∧ select mask seed = select mask row := by
  rw [independent_wide pending] at ok
  obtain ⟨result,done,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨valid,paid⟩ := split_valid (fun _ _ _ _ _ hit => search_ok hit) pending (yielded done)
  exact ⟨valid.1,paid,valid.2.2⟩

theorem independent_ok {q mask rows} (ok : independent q mask = some rows) :
    (rows.map (select mask)).Nodup ∧ q.args.size * rows.length ≤ cellLimit ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ rows, seed.length = row.length ∧ select mask seed = select mask row := by
  cases current : grid q mask cellLimit with
  | ready cost seeds =>
    simp only [independent,current,Option.some.injEq] at ok
    subst seeds
    obtain ⟨distinct,limit,spent,cover⟩ := grid_ready current
    exact ⟨distinct,Nat.le_trans spent limit,cover⟩
  | wide bs =>
    obtain ⟨distinct,⟨_,_,_,charge⟩,cover⟩ := split_ok current ok
    have := charge 0
    exact ⟨distinct,by omega,cover⟩

theorem wide_ok {q mask bs rows} (pending : grid q mask cellLimit = .wide bs)
    (ok : wide q mask bs = some rows) :
    (rows.map (select mask)).Nodup ∧ q.args.size * rows.length ≤ cellLimit ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ rows, seed.length = row.length ∧ select mask seed = select mask row :=
  independent_ok ((independent_wide pending).trans ok)

#print axioms choose_fresh
#print axioms solveAt_ok
#print axioms wideWithin_ok
#print axioms wide_ok
#print axioms refused
#print axioms solve_cost
#print axioms solve_ok
#print axioms split_ok
#print axioms independent_ok
end No.AnswerSupport
