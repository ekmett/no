import RunOmission
import ZeroProbe

/- Check proposed zero ranks against the original arithmetic and
   comparison occurrences. All indices remain ordinals in the old
   axis until its last probe returns. -/
namespace No.ConflictRanks
open RankedRuns (Span Normal values size rank select select_eq omitRanks)
open ZeroProbe (Index Snapshot Satisfies prepare refutes)

abbrev Runs := List Span
abbrev Table := Std.HashMap Nat Runs
abbrev Requests := List (Nat × List Nat)

private abbrev IndexSet := Std.TreeMap Nat (Std.TreeSet Nat)
private def post (t : IndexSet) (pair : Nat × Nat) :=
  t.insert pair.1 ((t[pair.1]?.getD ∅).insert pair.2)

def ordered (candidates : List (Nat × Nat)) : Requests :=
  (candidates.foldl post ∅).toList.map fun (i,hs) => (i,hs.toList)

theorem sorted (candidates) :
    ((ordered candidates).map Prod.fst).Pairwise (· < ·) ∧
    ∀ p ∈ ordered candidates, p.2.Pairwise (· < ·) := by
  constructor
  · simp only [ordered,List.map_map]
    rw [List.pairwise_map]
    exact Std.TreeMap.ordered_keys_toList.imp fun lt => Nat.compare_eq_lt.mp lt
  intro p h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact Std.TreeSet.ordered_toList.imp fun lt => Nat.compare_eq_lt.mp lt

private theorem collect (t : IndexSet) (xs : List (Nat × Nat)) (i h : Nat) :
    h ∈ (xs.foldl post t)[i]?.getD ∅ ↔ (i,h) ∈ xs ∨ h ∈ t[i]?.getD ∅ := by
  induction xs generalizing t with
  | nil => simp
  | cons pair xs ih =>
    obtain ⟨k,r⟩ := pair
    rw [List.foldl_cons,ih]
    by_cases eq : k = i
    · subst k
      simp [post]; grind
    · simp [post,Std.TreeMap.getElem?_insert,eq,Ne.symm eq]

theorem requested (candidates) (i h) :
    (∃ hs, (i,hs) ∈ ordered candidates ∧ h ∈ hs) ↔ (i,h) ∈ candidates := by
  have eq := collect ∅ candidates i h
  simp at eq
  rw [←eq]
  simp [ordered,Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  constructor
  · rintro ⟨hs,⟨a,b,hit,rfl,rfl⟩,mem⟩
    simpa [hit] using mem
  · intro mem
    cases slot : (candidates.foldl post ∅)[i]? with
    | none => simp [slot] at mem
    | some b => exact ⟨b.toList,⟨i,b,slot,rfl,rfl⟩,by simpa [slot] using mem⟩

-- One debit selects the original rank. The existing reader queue
-- then charges the fixed value and the visits on its own trail.
def test (p : Index) (i : Nat) (rs : Runs) (h n : Nat) : Option Bool × Nat :=
  if n ≤ 1 then (none,0) else
  match select rs h with
  | none => (none,n-1)
  | some x =>
    let (rejected,left) := refutes p i x (n-1)
    (if left = 0 then none else some rejected,left)

def scan (p : Index) (i : Nat) (rs : Runs) : List Nat → Nat → Option (List Nat) × Nat
  | [],n => (some [],n)
  | h::hs,n =>
    match test p i rs h n with
    | (none,left) => (none,left)
    | (some drop,left) =>
      let (cuts,rest) := scan p i rs hs left
      (if drop then cuts.map (h::·) else cuts,rest)

variable {s : Snapshot} {p : Index} {rs out : Runs} {hs cuts : List Nat}
  {i h work left : Nat} {v : AffineView.Assignment}

theorem test_budget (s : Snapshot) (i rs h n) :
    let m := (test (prepare s) i rs h n).2
    m ≤ n ∧ n ≤ m + 2 + ZeroProbe.occurrences s := by
  simp only [test]
  split
  · omega
  split
  · omega
  next x _ =>
    have := ZeroProbe.refutes_budget s i x (n-1)
    omega

theorem scan_budget (s : Snapshot) (i rs hs n) :
    let m := (scan (prepare s) i rs hs n).2
    m ≤ n ∧ n ≤ m + hs.length * (2 + ZeroProbe.occurrences s) := by
  induction hs generalizing n with
  | nil => simp [scan]
  | cons h hs ih =>
    have debit := test_budget s i rs h n
    simp only at debit ⊢
    rw [scan,List.length_cons,Nat.succ_mul]
    cases trial : test (prepare s) i rs h n with
    | mk answer m =>
      rw [trial] at debit
      have := ih m
      cases answer <;> simp only at * <;> omega

-- A propagated contradiction is the only positive reason to drop
-- an ordinal. Even a repeated request cannot assume the hypothesis.
theorem conflict (sat : Satisfies p.source v) (yes : test p i rs h work = (some true,left))
    {x} (read : select rs h = some x) : v i ≠ x := by
  unfold test at yes
  split at yes
  · simp at yes
  simp only [read] at yes
  apply ZeroProbe.refutes_ok (work:=work-1) sat
  cases hit : refutes p i x (work-1) with
  | mk b n =>
    rw [hit] at yes
    by_cases empty : n = 0 <;> simp [empty] at yes
    exact yes.1

theorem omitted (sat : Satisfies p.source v) (ok : scan p i rs hs work = (some cuts,left)) :
    cuts.Sublist hs ∧ ∀ h ∈ cuts, select rs h ≠ some (v i) := by
  induction hs generalizing work cuts with
  | nil => simp [scan] at ok; simp [ok.1]
  | cons h hs ih =>
    rw [scan] at ok
    cases tried : test p i rs h work with
    | mk verdict m =>
      rw [tried] at ok
      cases verdict with
      | none => simp at ok
      | some b =>
        cases tail : scan p i rs hs m with
        | mk answer n =>
          cases answer with
          | none => cases b <;> simp [tail] at ok
          | some xs =>
            cases b <;> simp [tail] at ok
            · obtain ⟨rfl,rfl⟩ := ok
              obtain ⟨sub,never⟩ := ih tail
              exact ⟨sub.cons _,never⟩
            · obtain ⟨rfl,rfl⟩ := ok
              obtain ⟨sub,never⟩ := ih tail
              exact ⟨sub.cons₂ _,List.forall_mem_cons.mpr
                ⟨fun read => conflict sat tried read rfl,never⟩⟩

theorem preserved (normal : Normal rs) (sat : Satisfies p.source v)
    (ok : scan p i rs hs work = (some cuts,left)) (hit : omitRanks rs cuts = some out) :
    v i ∈ values out ↔ v i ∈ values rs := by
  refine ⟨fun h => RankedRuns.omitRanks_subset normal hit h,?_⟩
  intro member
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp member
  rw [←select_eq] at atJ
  have keep : j ∉ cuts := fun cut => (omitted sat ok).2 j cut atJ
  have read := RankedRuns.omitRanks_select normal hit atJ keep
  rw [select_eq] at read
  exact List.mem_of_getElem? read


-- Keep an unchanged result distinct from a genuinely empty support.
-- A partial set of edits is never returned on a later failure.
inductive Decision where
  | unresolved
  | empty
  | changed (table : Table)

def drive (p : Index) : Requests → Table → Bool → Nat → Decision × Nat
  | [],axes,changed,n => (if changed then .changed axes else .unresolved,n)
  | (i,rs)::jobs,axes,changed,n =>
    match axes[i]? with
    | none => (.unresolved,n)
    | some spans =>
      match scan p i spans rs n with
      | (none,left) => (.unresolved,left)
      | (some [],left) => drive p jobs axes changed left
      | (some (h::hs),left) =>
        match RankedRuns.omitWithin spans (h::hs) left with
        | (none,m) => (.unresolved,m)
        | (some fresh,m) =>
          if size fresh = 0 then (.empty,m)
          else drive p jobs (axes.insert i fresh) true m

def probe (s : Snapshot) (axes : Table) (requests : List (Nat × Nat)) (n : Nat) :=
  match ZeroProbe.start s n with
  | none => (Decision.unresolved,0)
  | some (p,work) => drive p (ordered requests) axes false work

def screen (s : Snapshot) (axes : Table) (requests : List (Nat × Nat)) (n : Nat) :=
  probe s axes requests (n - axes.size)

def Normalized (axes : Table) := ∀ (i : Nat) (rs : Runs), axes[i]? = some rs → Normal rs
def Within (axes : Table) (v : AffineView.Assignment) :=
  ∀ (i : Nat) (rs : Runs), axes[i]? = some rs → v i ∈ values rs

def Safe (s : Snapshot) (axes : Table) : Decision → Prop
  | .unresolved => True
  | .empty => ∀ v, Satisfies s v → ¬Within axes v
  | .changed fresh => Normalized fresh ∧ ∀ v, Satisfies s v → (Within fresh v ↔ Within axes v)

variable {axes : Table} {jobs : Requests}

private theorem updated (normal : Normalized axes) (prior : axes[i]? = some rs)
    (valid : Normal out) (same : ∀ v, Satisfies s v → (v i ∈ values out ↔ v i ∈ values rs)) :
    Normalized (axes.insert i out) ∧
    ∀ v, Satisfies s v → (Within (axes.insert i out) v ↔ Within axes v) := by
  constructor
  · intro j ys read
    by_cases h : i = j
    · subst j
      simp at read
      exact read ▸ valid
    · exact normal _ _ (by simpa [Std.HashMap.getElem?_insert,h] using read)
  · intro v sat
    have iff := same v sat
    constructor
    · intro all j ys slot
      by_cases h : i = j
      · subst j
        cases Option.some.inj (slot.symm.trans prior)
        exact iff.mp (all _ _ (by simp))
      · exact all _ _ (by simp [Std.HashMap.getElem?_insert,h,slot])
    · intro all j ys slot
      by_cases h : i = j
      · subst j
        simp at slot
        exact slot ▸ iff.mpr (all _ _ prior)
      · exact all _ _ (by simpa [Std.HashMap.getElem?_insert,h] using slot)

private theorem drive_ok (normal : Normalized axes)
    (changed n) : Safe p.source axes (drive p jobs axes changed n).1 := by
  induction jobs generalizing axes changed n with
  | nil => cases changed <;> simp [drive,Safe,normal]
  | cons job jobs ih =>
    obtain ⟨j,is⟩ := job
    rw [drive]
    split
    · trivial
    next rs slot =>
      split
      · trivial
      · exact ih normal _ _
      next i hs paid tested =>
        split
        · trivial
        next fresh m issued =>
          have hit := (RankedRuns.omitWithin_iff.mp issued).1
          obtain ⟨ok,same⟩ := updated (s:=p.source) normal slot
            (RankedRuns.omitRanks_ok (normal _ _ slot) hit).1
            (fun _ sat => preserved (normal _ _ slot) sat tested hit)
          split
          · next empty =>
            intro v sat before
            have inside := ((same v sat).mpr before) j fresh (by simp)
            have positive := List.length_pos_of_mem inside
            rw [RankedRuns.length,empty] at positive
            exact Nat.lt_irrefl _ positive
          · have safe := ih ok true m
            cases verdict : (drive p jobs (axes.insert j fresh) true m).1 with
            | unresolved => trivial
            | empty =>
              rw [verdict] at safe
              exact fun v sat before => safe v sat ((same v sat).mpr before)
            | changed next =>
              rw [verdict] at safe
              exact ⟨safe.1,fun v sat => (safe.2 v sat).trans (same v sat)⟩

theorem probed (s : Snapshot) (normal : Normalized axes) (requests n) :
    Safe s axes (probe s axes requests n).1 := by
  unfold probe
  split
  · trivial
  next p left started =>
    simp [ZeroProbe.start,guard,Option.bind_eq_some_iff] at started
    obtain ⟨_,rfl,_⟩ := started
    exact drive_ok (p:=prepare s) normal _ _

theorem screened (s : Snapshot) (normal : Normalized axes) (requests n) :
    Safe s axes (screen s axes requests n).1 :=
  probed s normal requests _

-- Keep the old balance on unsupported requests until a real charge
-- is due. A later failure never returns earlier setup or probe work.
private theorem drive_le (s : Snapshot) (jobs : Requests) (a : Table) (changed n) :
    (drive (prepare s) jobs a changed n).2 ≤ n := by
  induction jobs generalizing a changed n with
  | nil => simp [drive]
  | cons job rest ih =>
    obtain ⟨j,hs⟩ := job
    rw [drive]
    split
    · exact Nat.le_refl _
    next rs _ =>
      have bound := (scan_budget s j rs hs n).1
      split
      · next paid test => rw [test] at bound; exact bound
      · next paid test =>
        rw [test] at bound
        exact Nat.le_trans (ih _ _ _) bound
      next i is paid test =>
        rw [test] at bound
        have charge : (RankedRuns.omitWithin rs (i::is) paid).2 ≤ n :=
          Nat.le_trans (Nat.sub_le ..) bound
        split
        · next m issued => rw [issued] at charge; exact charge
        next out m issued =>
          rw [issued] at charge
          split
          · exact charge
          · exact Nat.le_trans (ih _ _ _) charge

theorem debit (s : Snapshot) (axes : Table) (requests n) :
    (probe s axes requests n).2 ≤ n - (s.size + s.delayed) := by
  unfold probe
  split
  · exact Nat.zero_le _
  next p left started =>
    simp [ZeroProbe.start,guard,Option.bind_eq_some_iff] at started
    obtain ⟨_,rfl,rfl⟩ := started
    exact drive_le ..

-- A fresh rank can change its ordinal. The same assignment still
-- supplies every original address, including repeated or hidden reads.
theorem witnesses {fresh requests} (normal : Normalized axes)
    (hit : (screen s axes requests work).1 = .changed fresh)
    (slots : List Nat) (row : List Int) :
    (∃ v, Satisfies s v ∧ Within fresh v ∧ slots.map v = row) ↔
      ∃ v, Satisfies s v ∧ Within axes v ∧ slots.map v = row := by
  have safe := screened s normal requests work
  rw [hit] at safe
  exact exists_congr fun v => and_congr_right fun sat =>
    and_congr (safe.2 v sat) Iff.rfl

theorem impossible {requests} (normal : Normalized axes)
    (hit : (screen s axes requests work).1 = .empty)
    (complete : ∀ v, Satisfies s v → Within axes v) : ¬∃ v, Satisfies s v := by
  have safe := screened s normal requests work
  rw [hit] at safe
  rintro ⟨v,sat⟩
  exact safe v sat (complete v sat)

-- Old ranks 1 and 3 denote -2 and 0. After removing -2, rank 3
-- still tests 0. Exhaustion while editing the run publishes nothing.
#guard Id.run do
  let s : Snapshot := ⟨3,2,8,Std.HashMap.ofList [(1,-2),(2,0)],
    #[.factor (.different 0 1),.factor (.different 0 2)]⟩
  let axes : Table := Std.HashMap.ofList [(0,[⟨-3,1⟩])]
  let cuts := [(0,3),(0,1),(0,3)]
  let (.changed fresh,1) := screen s axes cuts 17 | return false
  let (.unresolved,0) := screen s axes cuts 16 | return false
  let (.unresolved,_) := screen s axes [(0,2)] 17 | return false
  let (.empty,_) := screen s (axes.insert 0 [⟨-2,-2⟩]) [(0,0)] 17 | return false
  return fresh[0]? == some [⟨-3,-3⟩,⟨-1,-1⟩,⟨1,1⟩]

-- y=x², 2z=y²+3, w*(x+1)=z². At original rank 3, x=-1
-- forces z=2, so the final product must equal both 0 and 4.
-- Removing this one request leaves the untested even values in the
-- axis. Testing every rank separately also exposes nonintegral z.
#guard Id.run do
  let s : Snapshot := ⟨11,7,4096,Std.HashMap.ofList [(5,3),(7,2),(9,1)],
    #[.factor (.define ⟨.mul,0,0,1⟩ true),
      .factor (.define ⟨.mul,1,1,4⟩ true),
      .factor (.define ⟨.add,4,5,6⟩ true),
      .factor (.define ⟨.mul,7,2,6⟩ false),
      .factor (.define ⟨.add,0,9,8⟩ true),
      .factor (.define ⟨.mul,3,8,10⟩ false),
      .factor (.define ⟨.mul,2,2,10⟩ true)]⟩
  let rs : Runs := [⟨-4,2⟩]
  let axes : Table := Std.HashMap.ofList [(0,rs)]
  let (.changed fresh,left) := screen s axes [(0,3)] 100 | return false
  -- Spending the measured work exactly leaves no credit to publish.
  let (.unresolved,0) := screen s axes [(0,3)] (100-left) | return false
  return fresh[0]? == some [⟨-4,-2⟩,⟨0,2⟩] &&
    (scan (prepare s) 0 rs (List.range 7) 200).1 == some [0,2,3,4,6]

#print axioms sorted
#print axioms requested
#print axioms debit
#print axioms witnesses
#print axioms impossible
#print axioms screened
#print axioms scan_budget
#print axioms preserved
end No.ConflictRanks
