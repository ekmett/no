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

private def ValidBatch (q : Query) (mask : List Bool) (cap : Nat) (b : Batch) : Prop :=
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

-- The recursive callback can inspect a child only after its setup
-- has been paid. Even if the child has no rows its allowance is smaller.
private abbrev Next (cap : Nat) := Nat → Query → (n : Nat) → n < cap → Option Batch

private def branch {cap} (next : Next cap) (q : Query) (i : Nat) (z : Int) (tail : Batch) :
    Option Batch := do
  if paid : fee q ≤ tail.remaining ∧ tail.remaining ≤ cap then
    let child ← next (sourceIndex q i) (pin q i z) (tail.remaining - fee q) (by unfold fee at *; omega)
    return ⟨child.remaining, under i z child.rows ++ tail.rows⟩
  else failure

def eligibleBoundaries (q : Query) (seen : List Nat) (fuel : Nat) (bs : List Boundary) :=
  let perChoice := fee q + q.args.size
  bs.filter (fun b => decide (sourceIndex q b.slot ∉ seen ∧ b.width * perChoice ≤ fuel))

-- Pinning changes only the comparisons, so each original coordinate
-- permanently leaves the eligible set after its first specialization.
theorem choose_fresh {q seen fuel bs b}
    (ok : choose q (eligibleBoundaries q seen fuel bs) = some b) :
    b ∈ bs ∧ 1 ≤ b.width ∧ sourceIndex q b.slot ∉ seen := by
  obtain ⟨hit,width,_⟩ := choose_spec ok
  obtain ⟨mem,valid⟩ := List.mem_filter.mp hit
  exact ⟨mem,width,(of_decide_eq_true valid).1⟩

private def splitRows {cap} (next : Next cap) (q : Query) (seen : List Nat) (base : Nat)
    (options : List Boundary) : Option Batch := do
  guard (base ≤ cap)
  let b ← choose q (eligibleBoundaries q seen (cap-base) options)
  b.choices.foldrM (branch next q b.slot) ⟨cap-base,[]⟩

-- Each child receives the remainder from its preceding sibling.
-- A child only starts after its parent has paid setup.
private def search (q : Query) (mask : List Bool) (cap : Nat) (seen : List Nat) : Option Batch :=
  match grid q mask cap with
  | .ready spent rows => some ⟨cap-spent,rows⟩
  | .wide options =>
    splitRows (cap:=cap) (fun i c n _ => search c mask n (i::seen)) q seen 0 options
termination_by cap

private def Sound {cap} (next : Next cap) (mask : List Bool) :=
  ∀ i q n h b, next i q n h = some b → ValidBatch q mask n b

private theorem sweep {q mask i zs fuel batch cap} {next : Next cap}
    (children : Sound next mask) (keep : mask[i]? = some true)
    (unique : List.Nodup zs)
    (hit : zs.foldrM (branch next q i) (Batch.mk fuel []) = some batch) :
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
    obtain ⟨tail,prev,step⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    obtain ⟨distinct,budget,part,cover⟩ := ih nd prev
    unfold branch at step
    split at step <;> try contradiction
    next paid =>
      obtain ⟨child,solved,joined⟩ := Option.bind_eq_some_iff.mp step
      cases joined
      obtain ⟨inside,cost,all⟩ := children _ _ _ _ child solved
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
    (ok : splitRows next q seen base bs = some result) :
    ValidBatch q mask cap result ∧
    ∃ b ∈ bs, 1 ≤ b.width ∧ ∀ z,
      base + setup (pin q b.slot z) * b.width + q.args.size * result.rows.length ≤ cap := by
  simp [splitRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨fits,b,pick,done⟩ := ok
  obtain ⟨mem,width,_⟩ := choose_fresh pick
  obtain ⟨keep,unique,seen⟩ := grid_wide pending mem
  obtain ⟨distinct,bound,_,cover⟩ := sweep children keep unique done
  refine ⟨⟨distinct,by omega,?_⟩,b,mem,width,?_⟩
  · intro row stmt
    exact cover row stmt (by simpa [atSlot] using seen _ stmt)
  · intro z
    rw [← fee_eq]
    simp only [Boundary.choices,List.length_map,List.length_range] at bound
    omega

private theorem search_ok {q mask cap seen result} (ok : search q mask cap seen = some result) :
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

-- A component caller pays setup before entering even a direct box.
def solve (q : Query) (mask : List Bool) (cap : Nat) : Option Batch := do
  let limit := min cap 65536
  guard (setup q ≤ limit)
  search q mask (limit-setup q) []

theorem solve_cost {q mask cap result} (ok : solve q mask cap = some result) :
    setup q + result.remaining + q.args.size * result.rows.length ≤ min cap 65536 := by
  simp [solve,guard,Option.bind_eq_some_iff] at ok
  have bound := (search_ok ok.2).2.1
  omega

theorem solve_ok {q mask cap result} (ok : solve q mask cap = some result) :
    (result.rows.map (select mask)).Nodup ∧ result.remaining + q.args.size * result.rows.length ≤ cap ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ result.rows, seed.length = row.length ∧ select mask seed = select mask row := by
  simp [solve,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨distinct,bound,cover⟩ := search_ok ok.2
  exact ⟨distinct,by omega,cover⟩

-- Reuse a wide grid after an outer caller has debited its own scan.
def wideWithin (q : Query) (mask : List Bool) (bs : List Boundary) (cap : Nat) : Option Batch :=
  splitRows (cap:=min cap 65536) (fun i c n _ => search c mask n [i]) q [] (setup q) bs

theorem wideWithin_ok {q mask bs cap result} (pending : grid q mask 65536 = .wide bs)
    (ok : wideWithin q mask bs cap = some result) :
    (result.rows.map (select mask)).Nodup ∧ result.remaining + q.args.size * result.rows.length ≤ cap ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ result.rows, seed.length = row.length ∧ select mask seed = select mask row := by
  obtain ⟨⟨distinct,bound,cover⟩,_⟩ :=
    split_valid (fun _ _ _ _ _ hit => search_ok hit) pending ok
  exact ⟨distinct,Nat.le_trans bound (Nat.min_le_left _ _),cover⟩

def wide (q : Query) (mask : List Bool) (bs : List Boundary) : Option (List (List Int)) :=
  (wideWithin q mask bs 65536).map Batch.rows

-- No factor scan or setup charge is needed on direct success.
def independent (q : Query) (mask : List Bool) : Option (List Seed) :=
  match grid q mask 65536 with
  | .ready _ rows => some rows
  | .wide bs => wide q mask bs

theorem independent_wide {q mask bs} (pending : grid q mask 65536 = .wide bs) :
    independent q mask = wide q mask bs := by rw [independent,pending]

theorem split_ok {q mask bs rows} (pending : grid q mask 65536 = .wide bs)
    (ok : independent q mask = some rows) :
    (rows.map (select mask)).Nodup ∧
    (∃ b ∈ bs, 1 ≤ b.width ∧
      ∀ z, setup q + setup (pin q b.slot z) * b.width + q.args.size * rows.length ≤ 65536) ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ rows, seed.length = row.length ∧ select mask seed = select mask row := by
  rw [independent_wide pending] at ok
  obtain ⟨result,done,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨valid,paid⟩ := split_valid (fun _ _ _ _ _ hit => search_ok hit) pending done
  exact ⟨valid.1,paid,valid.2.2⟩

theorem independent_ok {q mask rows} (ok : independent q mask = some rows) :
    (rows.map (select mask)).Nodup ∧ q.args.size * rows.length ≤ 65536 ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ rows, seed.length = row.length ∧ select mask seed = select mask row := by
  cases current : grid q mask 65536 with
  | ready cost seeds =>
    simp only [independent,current,Option.some.injEq] at ok
    subst seeds
    obtain ⟨distinct,limit,spent,cover⟩ := grid_ready current
    exact ⟨distinct,Nat.le_trans spent limit,cover⟩
  | wide bs =>
    obtain ⟨distinct,⟨_,_,_,charge⟩,cover⟩ := split_ok current ok
    have := charge 0
    exact ⟨distinct,by omega,cover⟩

theorem wide_ok {q mask bs rows} (pending : grid q mask 65536 = .wide bs)
    (ok : wide q mask bs = some rows) :
    (rows.map (select mask)).Nodup ∧ q.args.size * rows.length ≤ 65536 ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ rows, seed.length = row.length ∧ select mask seed = select mask row :=
  independent_ok ((independent_wide pending).trans ok)

#print axioms choose_fresh
#print axioms wideWithin_ok
#print axioms wide_ok
#print axioms solve_cost
#print axioms solve_ok
#print axioms split_ok
#print axioms independent_ok
end No.AnswerSupport
