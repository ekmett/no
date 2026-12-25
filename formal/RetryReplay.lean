import DivisorRetry
import LateChoice

/- Track a physical pivot through one paid retry. Earlier positions
   can disappear, but no successful probe changes the value at a
   surviving original position. -/
namespace No.ConflictRanks
open RankedRuns (Normal values select select_eq rank omitRanks omitWithin)
open ZeroProbe (Snapshot Satisfies prepare)

variable {s : Snapshot} {axes fresh : Table} {jobs : Requests} {i n m left work : Nat}
  {rs out : Runs} {cuts hs : List Nat} {v : AffineView.Assignment}

-- Even an unresolved value needs a positive balance before scanning
-- may continue. A depleted trail cannot produce a list of edits.
private theorem positive {p : ZeroProbe.Index} (funded : 0 < n)
    (hit : scan p i rs hs n = (some cuts,m)) : 0 < m := by
  induction hs generalizing n cuts with
  | nil => simp [scan] at hit; omega
  | cons h hs ih =>
    rw [scan] at hit
    split at hit
    · simp at hit
    next drop k paid =>
      have live : 0 < k := by
        unfold test at paid
        split at paid
        · simp at paid
        split at paid
        · simp at paid
        split at paid <;> simp at paid
        omega
      cases tail : scan p i rs hs k with
      | mk result rest =>
        cases result <;> cases drop <;> simp [tail] at hit
        all_goals obtain ⟨_,rfl⟩ := hit; exact ih live tail

-- One axis occurs at most once in the ordered requests. The actual
-- probe balance pays the run edit, which is skipped for an unchanged axis.
def Entry (s : Snapshot) (jobs : Requests) (n left i : Nat)
    (before after : Option Runs) : Prop :=
  before = after ∨ ∃ rs out hs cuts start paid finish,
    before = some rs ∧ after = some out ∧ (i,hs) ∈ jobs ∧
    start ≤ n ∧ scan (prepare s) i rs hs start = (some cuts,paid) ∧
    cuts ≠ [] ∧ omitWithin rs cuts paid = (some out,finish) ∧ left ≤ finish

private theorem Entry.later {x y : Option Runs}
    (entry : Entry s jobs m left i x y) (prior : m ≤ n) (job) :
    Entry s (job::jobs) n left i x y := by
  rcases entry with same|⟨_,_,_,_,_,_,_,e,f,mem,h,more⟩
  · exact .inl same
  exact .inr ⟨_,_,_,_,_,_,_,e,f,List.mem_cons_of_mem _ mem,Nat.le_trans h prior,more⟩

private theorem Entry.absent {x y : Option Runs}
    (entry : Entry s jobs m left i x y) (unused : i ∉ jobs.map Prod.fst) : x = y := by
  rcases entry with same|⟨_,_,_,_,_,_,_,_,_,mem,_⟩
  · exact same
  exact (unused (List.mem_map.mpr ⟨_,mem,rfl⟩)).elim

private theorem driven {verdict : Decision} {changed : Bool}
    (distinct : (jobs.map Prod.fst).Nodup) (funded : 0 < n)
    (done : drive (prepare s) jobs axes changed n = (verdict,left))
    (issued : verdict ≠ .unresolved) :
    0 < left ∧ left ≤ n ∧ ∀ fresh, verdict = .changed fresh →
      ∀ i, Entry s jobs n left i axes[i]? fresh[i]? := by
  induction jobs generalizing axes changed n with
  | nil =>
    simp [drive] at done
    obtain ⟨rfl,rfl⟩ := done
    cases changed <;> simp_all [Entry]
  | cons job jobs ih =>
    obtain ⟨j,hs⟩ := job
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    rw [drive] at done
    split at done
    · cases done; contradiction
    next rs slot =>
      have cap := (scan_budget s j rs hs n).1
      split at done
      · cases done; contradiction
      · next paid tried =>
        rw [tried] at cap
        obtain ⟨pos,le,entry⟩ := ih tail (positive funded tried) done
        exact ⟨pos,Nat.le_trans le cap,fun t e i => (entry t e i).later cap _⟩
      next h holes paid tried =>
        rw [tried] at cap
        split at done
        · cases done; contradiction
        next out finish edit =>
          obtain ⟨_,enough,total⟩ := RankedRuns.omitWithin_iff.mp edit
          have debit : finish ≤ n := by simp only at cap; omega
          split at done
          · cases done; exact ⟨enough,debit,by simp⟩
          obtain ⟨pos,le,entry⟩ := ih tail enough done
          refine ⟨pos,Nat.le_trans le debit,?_⟩
          intro t e i
          by_cases same : j = i
          · subst i
            have read : t[j]? = some out := by simpa using ((entry t e j).absent absent).symm
            exact .inr ⟨_,_,_,_,_,_,_,slot,read,List.mem_cons_self,Nat.le_refl _,tried,
              by simp,edit,le⟩
          · exact Entry.later (by simpa [Std.HashMap.getElem?_insert,same] using entry t e i)
              debit _

variable {fields : DirectedBounds.Divisor.Fields} {seeds : Ranks} {waiting : List Nat}

-- Waiting multiplier profiles and probe setup are paid before the
-- first job. A successful edit has strictly positive credit left.
theorem receipt {verdict : Decision}
    (hit : retry s axes fields seeds waiting work = (verdict,left))
    (issued : verdict ≠ .unresolved) :
    let posted := revisit axes fields seeds waiting work
    let budget := posted.2 - (s.size + s.delayed)
    0 < left ∧ left ≤ budget ∧ ∀ fresh, verdict = .changed fresh → ∀ i,
      Entry s (ordered posted.1) budget left i axes[i]? fresh[i]? := by
  unfold retry at hit
  split at hit
  · cases hit; contradiction
  simp only [probe] at hit
  split at hit
  · cases hit; contradiction
  next p credit start =>
    simp [ZeroProbe.start,guard,Option.bind_eq_some_iff] at start
    obtain ⟨prior,rfl,rfl⟩ := start
    exact driven ((sorted _).1.imp fun h => Nat.ne_of_lt h) (Nat.sub_pos_of_lt prior) hit issued

theorem exhausted {verdict : Decision}
    (hit : retry s axes fields seeds waiting work = (verdict,0)) : verdict = .unresolved := by
  by_cases ok : verdict = .unresolved
  · exact ok
  exact (Nat.lt_irrefl _ (receipt hit ok).1).elim

-- One physical axis, in its original coordinates, regardless of
-- whether the next solve attempt chooses this pivot or another one.
structure Edit (s : Snapshot) (i : Nat) (rs out : Runs) (cuts : List Nat) : Prop where
  normal : Normal rs
  result : omitRanks rs cuts = some out
  conflict : ∀ v, Satisfies s v → ∀ j ∈ cuts, select rs j ≠ some (v i)

theorem edited (normal : Normalized axes)
    (hit : retry s axes fields seeds waiting work = (.changed fresh,left))
    (slot : axes[i]? = some rs) :
    ∃ out cuts, fresh[i]? = some out ∧ Edit s i rs out cuts ∧
      (cuts = [] ∨ ∃ hs start paid finish,
        (i,hs) ∈ ordered (revisit axes fields seeds waiting work).1 ∧
        start ≤ (revisit axes fields seeds waiting work).2 - (s.size + s.delayed) ∧
        scan (prepare s) i rs hs start = (some cuts,paid) ∧
        rs.length + cuts.length + finish = paid ∧ left ≤ finish) := by
  have info := (receipt hit (by simp)).2.2 fresh rfl i
  have ready := normal i rs slot
  rcases info with same|⟨prior,out,hs,cuts,start,paid,finish,old,new,job,cap,seen,_,issued,le⟩
  · exact ⟨rs,[],same.symm.trans slot,⟨ready,RankedRuns.omitRanks_nil _,by simp⟩,.inl rfl⟩
  obtain rfl := Option.some.inj (old.symm.trans slot)
  obtain ⟨result,_,cost⟩ := RankedRuns.omitWithin_iff.mp issued
  exact ⟨out,cuts,new,⟨ready,result,fun _ sat => (omitted sat seen).2⟩,
    .inr ⟨hs,start,paid,finish,job,cap,seen,cost,le⟩⟩

private theorem includes {id h : Nat}
    (live : 0 < (gather axes fields waiting seeds work).2)
    (offered : (i,h) ∈ seeds ∨ id ∈ waiting ∧ (i,h) ∈ (proposal axes fields id).1) :
    (i,h) ∈ (gather axes fields waiting seeds work).1 := by
  induction waiting generalizing seeds work with
  | nil => simpa [gather] using offered
  | cons j rest ih =>
    by_cases dry : work ≤ 1
    · simp [gather,dry] at live
    by_cases short : work < (proposal axes fields j).2
    · simp [gather,dry,short] at live
    simp only [gather,dry,short,if_false] at live ⊢
    apply ih live
    simp only [List.mem_cons,List.mem_append] at *
    grind

-- With positive credit, a pending nonconstant divisor nominates
-- every legal zero at its original rank. It cannot certify a cut.
theorem nominated {verdict : Decision} {id h : Nat} {f : QuadraticOrigin.Form} {x}
    (hit : retry s axes fields seeds waiting work = (verdict,left))
    (issued : verdict ≠ .unresolved) (normal : Normalized axes)
    (dormant : id ∈ waiting) (field : fields id = some (some i,f))
    (slot : axes[i]? = some rs) (active : f.raw.y ≠ 0 ∨ f.raw.x ≠ 0)
    (read : select rs h = some x) (zero : f.read x = 0) :
    ∃ hs, (i,hs) ∈ ordered (revisit axes fields seeds waiting work).1 ∧ h ∈ hs := by
  obtain ⟨live,le,_⟩ := receipt hit issued
  have positive : 0 < (revisit axes fields seeds waiting work).2 := by omega
  apply (requested ..).mpr
  apply includes (id:=id) positive
  have rank := (QuadraticMinimum.zeroPositions_exact (normal _ _ slot) active h).mpr
    ⟨x,read,zero⟩
  exact .inr ⟨by simpa using dormant,by simp [proposal,field,slot,rank]⟩

#print axioms nominated
-- Membership in a nonempty cut list requires a positive test on that
-- original rank, even if the underlying conjunction has no solutions.
theorem paid_cut {h : Nat} (done : scan (prepare s) i rs hs n = (some cuts,m))
    (removed : h ∈ cuts) :
    h ∈ hs ∧ ∃ a b, a ≤ n ∧ m ≤ b ∧ test (prepare s) i rs h a = (some true,b) := by
  induction hs generalizing n cuts with
  | nil => simp [scan] at done; obtain ⟨rfl,_⟩ := done; contradiction
  | cons j js ih =>
    have step := (test_budget s i rs j n).1
    rw [scan] at done
    split at done
    · simp at done
    next drop k paid =>
      rw [paid] at step
      have later := (scan_budget s i rs js k).1
      cases tail : scan (prepare s) i rs js k with
      | mk result rest =>
        rw [tail] at later
        cases result with
        | none => cases drop <;> simp [tail] at done
        | some xs =>
          have past (endAt : m = rest) (mem : h ∈ xs) :
              h ∈ j::js ∧ ∃ a b, a ≤ n ∧ m ≤ b ∧ test (prepare s) i rs h a = (some true,b) := by
            subst rest
            obtain ⟨asked,a,b,le,more,hit⟩ := ih tail mem
            exact ⟨List.mem_cons_of_mem _ asked,a,b,Nat.le_trans le step,more,hit⟩
          cases drop <;> simp [tail] at done <;> obtain ⟨rfl,rfl⟩ := done
          · exact past rfl removed
          rcases List.mem_cons.mp removed with rfl|old
          · exact ⟨List.mem_cons_self,n,k,Nat.le_refl _,later,paid⟩
          exact past rfl old

#print axioms paid_cut
theorem Edit.select (e : Edit s i rs out cuts) (sat : Satisfies s v) {j}
    (old : select rs j = some (v i)) :
    j ∉ cuts ∧ select out (j - (cuts.filter (· < j)).length) = some (v i) := by
  have kept := fun h => e.conflict v sat j h old
  exact ⟨kept,RankedRuns.omitRanks_select e.normal e.result old kept⟩

-- The same continuation can emit zero, one or many answers for a
-- value. It need only justify nonempty branches by original witnesses.
theorem Edit.replay {α : Type} (e : Edit s i rs out cuts) (emit : Int → List α)
    (real : ∀ x, emit x ≠ [] → ∃ v, Satisfies s v ∧ v i = x) :
    (values out).flatMap emit = (values rs).flatMap emit := by
  apply RankedRuns.omitRanks_replay e.normal e.result
  intro j cut x selected
  by_cases empty : emit x = []
  · exact empty
  obtain ⟨v,sat,rfl⟩ := real x empty
  exact (e.conflict _ sat _ cut selected).elim

open LateChoice (Axis Covered Rechecked branch)
open SignedText (Query Statement)

-- The link is to the actual pivot slot, which can differ from the
-- query ordinal. The physical snapshot still owns the original rules.
def Linked (s : Snapshot) (i : Nat) (q : Query) (a : Axis) :=
  ∀ row, Statement q row → ∃ v, Satisfies s v ∧ row[a.slot]? = some (v i)

variable {q g : Query} {a : Axis}

theorem Edit.covered (e : Edit s i a.runs out cuts)
    (prior : Covered q g a) (link : Linked s i q a) :
    Covered q g {a with runs := out} := by
  refine ⟨prior.live,(RankedRuns.omitRanks_ok e.normal e.result).1,?_⟩
  intro row stmt
  obtain ⟨x,member,slot,fields⟩ := prior.complete row stmt
  obtain ⟨v,sat,atSlot⟩ := link row stmt
  obtain rfl := Option.some.inj (slot.symm.trans atSlot)
  obtain ⟨j,old⟩ := List.mem_iff_getElem?.mp member
  rw [←select_eq] at old
  have read := (e.select sat old).2
  rw [select_eq] at read
  exact ⟨_,List.mem_of_getElem? read,slot,fields⟩

-- A digit is still a branch of the original query, including the
-- same specializations, input aliases and all deferred predicates.
theorem Edit.rechecked {j : Nat} {row : Array Int} (e : Edit s i a.runs out cuts)
    (prior : Covered q g a) (link : Linked s i q a) (valid : Rechecked q a j row) :
    let next := j - (cuts.filter (· < j)).length
    j ∉ cuts ∧ branch q {a with runs := out} next = branch q a j ∧
      Rechecked q {a with runs := out} next row := by
  obtain ⟨stmt,rank⟩ := (prior.branch_iff _).mp valid
  obtain ⟨v,sat,slot⟩ := link row stmt
  rw [slot,Option.bind_some] at rank
  have read := (prior.normal.rank_iff _ _).mp rank
  obtain ⟨survives,now⟩ := e.select sat read
  refine ⟨survives,?_,((e.covered prior link).branch_iff _).mpr ⟨stmt,?_⟩⟩
  · simp [branch,now,read]
  · simp only [slot,Option.bind_some]
    exact ((e.covered prior link).normal.rank_iff _ _).mpr now

#print axioms receipt
#print axioms exhausted
#print axioms edited
#print axioms Edit.select
#print axioms Edit.replay
#print axioms Edit.covered
#print axioms Edit.rechecked
end No.ConflictRanks
