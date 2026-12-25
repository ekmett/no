import AnswerSupport

/- A bounded split of one input can settle an otherwise wide grid.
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

private structure Batch where
  remaining : Nat
  rows : List Seed

-- Check the branch charge before any grid is materialized. The
-- rectangle cost includes the empty-axis guard before filtering.
private def branch (q : Query) (mask : List Bool) (i fee : Nat) (z : Int) (tail : Batch) :
    Option Batch := do
  guard (fee ≤ tail.remaining)
  let .ready spent rows := grid (pin q i z) mask (tail.remaining-fee) | failure
  return ⟨tail.remaining-fee-spent, under i z rows ++ tail.rows⟩

private theorem sweep {q mask i fee zs fuel batch} (keep : mask[i]? = some true)
    (unique : List.Nodup zs)
    (hit : zs.foldrM (branch q mask i fee) (Batch.mk fuel []) = some batch) :
    (batch.rows.map (select mask)).Nodup ∧
    batch.remaining + fee * zs.length + q.args.size * batch.rows.length ≤ fuel ∧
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
    simp only [branch,guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,pay,rest⟩ := step
    split at pay <;> try contradiction
    next can =>
      split at rest <;> try contradiction
      next spent rs built =>
        cases rest
        obtain ⟨inside,fits,cost,all⟩ := grid_ready built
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
            (show (under i z rs).length ≤ rs.length from List.filter_sublist.length_le)
          change q.args.size * rs.length ≤ spent at cost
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

-- One atom, one source argument and its incidence, and one literal.
-- Account for the pinned query before planning even an empty branch.
private def fee (q : Query) := setup q + 4

private theorem fee_eq (q : Query) (i : Nat) (z : Int) :
    fee q = setup (pin q i z) := by
  simp only [fee,pin,setup,Array.foldl_push]
  rfl

private def possible (q : Query) (bs : List Boundary) :=
  let base := setup q
  let perChoice := fee q + q.args.size
  bs.filter (fun b => decide (base + b.width * perChoice ≤ 65536))

private def splitRows (q : Query) (mask : List Bool) (options : List Boundary) :
    Option (List Seed) := do
  let b ← choose q (possible q options)
  let result ← b.choices.foldrM (branch q mask b.slot (fee q)) ⟨65536-setup q,[]⟩
  return result.rows

-- The successful direct path does no incidence scoring or splitting.
-- If no choice fits, or any branch fails, no partial list escapes.
def independent (q : Query) (mask : List Bool) : Option (List Seed) :=
  match grid q mask 65536 with
  | .ready _ rows => some rows
  | .wide options => splitRows q mask options

-- The setup charge is independent of the selected value. Every branch
-- additionally debits its full rectangle before retaining the matching
-- rows. Thus even a table with no survivors pays for all its attempts.
theorem split_ok {q mask bs rows} (pending : grid q mask 65536 = .wide bs)
    (ok : independent q mask = some rows) :
    (rows.map (select mask)).Nodup ∧
    (∃ b ∈ bs, 2 ≤ b.width ∧
      ∀ z, setup q + setup (pin q b.slot z) * b.width + q.args.size * rows.length ≤ 65536) ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ rows, seed.length = row.length ∧ select mask seed = select mask row := by
  simp only [independent,pending,splitRows] at ok
  obtain ⟨b,pick,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨result,done,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  obtain ⟨possible,width,_⟩ := choose_spec pick
  obtain ⟨mem,room⟩ := List.mem_filter.mp possible
  have initial := of_decide_eq_true room
  obtain ⟨keep,unique,seen⟩ := grid_wide pending mem
  obtain ⟨distinct,bound,_,cover⟩ := sweep keep unique done
  refine ⟨distinct,⟨b,mem,width,?_⟩,?_⟩
  · intro z
    rw [← fee_eq]
    simp only [Boundary.choices,List.length_map,List.length_range] at bound
    omega
  · intro row stmt
    exact cover row stmt (by simpa [atSlot] using seen _ stmt)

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

#print axioms split_ok
#print axioms independent_ok
end No.AnswerSupport
