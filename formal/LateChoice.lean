import SignedQuery
import LateBindings
import PolynomialSupport
import BoundarySlice

/- A late search digit restricts one original input. Delayed equations
   can make the chosen run a strict superset of viable values. Recheck
   the whole source at every leaf, preserving the original slots. -/
namespace No.LateChoice
open SignedText AnswerSupport.Components
open RankedRuns (Span)

-- Keep source occurrences by position. Even if two occurrences
-- print identically, either may remain for the final recheck.
def retained (q : Query) (keep : Nat → Bool) :=
  {q with atoms := ((q.atoms.toList.zipIdx.filter (fun p : Atom × Nat => keep p.2)).map Prod.fst).toArray}

variable {q : Query} {keep : Nat → Bool} {i : Nat} {v : Array Int}

theorem occurrence {t} : t ∈ (retained q keep).atoms ↔
    ∃ i, q.atoms[i]? = some t ∧ keep i = true := by
  simp only [retained,List.mem_toArray,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨a,i⟩,⟨pos,yes⟩,rfl⟩
    exact ⟨i,by simpa using List.mem_zipIdx_iff_getElem?.mp pos,yes⟩
  · rintro ⟨i,hit,yes⟩
    exact ⟨(t,i),⟨List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit),yes⟩,rfl⟩

private theorem original {t} (mem : t ∈ (retained q keep).atoms) : t ∈ q.atoms := by
  obtain ⟨_,hit,_⟩ := occurrence.mp mem
  exact Array.mem_of_getElem? hit

theorem retained_scope (ok : q.Scoped) : (retained q keep).Scoped :=
  ⟨ok.origin,fun t h => ok.terms t (original h)⟩

theorem weaken (ok : Statement q v) : Statement (retained q keep) v :=
  ⟨ok.1,ok.2.1,fun t h => ok.2.2 t (original h)⟩

-- A projected label can only identify two origins already connected
-- by a path of original factor incidences, even across aliases.
theorem source_path (scope : q.Scoped) {x y j}
    (live : origin q i = some x) (other : origin q j = some y)
    (same : (partition (retained q keep)).owner i =
      (partition (retained q keep)).owner j) : Path q x y := by
  have path := (owner_iff (retained_scope (keep:=keep) scope) live other).mp same
  have ports : AnswerSupport.Components.ports (retained q keep) =
      AnswerSupport.Components.ports q := by
    funext t
    rw [ports_eq,ports_eq]
    rfl
  unfold Path at path
  rw [ports] at path
  exact path.extend (fun _ h =>
    Array.mem_toList_iff.mpr (original (Array.mem_toList_iff.mp h)))

structure Axis where
  slot : Nat
  fields : SpanRows.Row
  runs : List Span

def project (g : Query) (p : Partition) (slot : Nat) : Option Axis := do
  let src ← origin g slot
  let (fields,runs) ← PolynomialSupport.compileAt (expand (freeze g p (p.owner slot))) src
  return ⟨slot,fields,runs⟩

-- A selected column is in original signed coordinates. Its branch
-- contains every original atom, including the deferred ones.
def branch (q : Query) (axis : Axis) (k : Nat) : Option Query := do
  let z ← RankedRuns.select axis.runs k
  return specialize q axis.slot z

structure Covered (q g : Query) (a : Axis) : Prop where
  live : ∃ x, origin q a.slot = some x
  normal : RankedRuns.Normal a.runs
  complete : ∀ v, Statement q v →
    ∃ x ∈ RankedRuns.values a.runs, v[a.slot]? = some x ∧
      ∀ j, (partition g).owner j = (partition g).owner a.slot →
        (SpanRows.values a.fields x)[j]? = v[j]?

theorem read_original {o} (live : origin q i = some o) (ok : Statement q v) :
    ∃ z, v[i]? = some z ∧ v[o]? = some z := by
  obtain ⟨a,hit,h⟩ := Option.bind_eq_some_iff.mp live
  have eq : o = a.origin := by
    change (if a.value.isSome then none else some a.origin) = some o at h
    split at h <;> cases h
    rfl
  have b : i < v.size := ok.1 ▸ (Array.getElem?_eq_some_iff.mp hit).choose
  have member : (a,v[i]) ∈ q.args.zip v :=
    Array.mem_iff_getElem?.mpr ⟨i,Array.getElem?_zip_eq_some.mpr ⟨hit,Array.getElem?_eq_getElem b⟩⟩
  exact ⟨_,Array.getElem?_eq_getElem b,eq.symm ▸ (ok.2.1 _ member).2.1⟩

theorem projected {a : Axis} (scope : q.Scoped)
    (ok : project (retained q keep) (partition (retained q keep)) i = some a) :
    a.slot = i ∧ Covered q (retained q keep) a := by
  simp [project,Option.bind_eq_some_iff] at ok
  obtain ⟨o,live,fields,runs,compiled,rfl⟩ := ok
  let g := retained q keep
  let p := partition g
  have originalSlot : origin q i = some o := live
  obtain ⟨arg,slot,_⟩ := Option.bind_eq_some_iff.mp live
  have inside := key_mem (q:=g) (d:=p) (Array.getElem?_eq_some_iff.mp slot).choose
  have nd : keys g p ≠ [] := List.ne_nil_of_mem inside
  have safe := retained_scope (keep:=keep) scope
  have same := (owner_iff safe (live_origin safe live) live).mpr
    (.stay (live_origin safe live))
  obtain ⟨normal,_,covers⟩ := PolynomialSupport.compileAt_ok compiled
  refine ⟨rfl,⟨o,originalSlot⟩,normal,?_⟩
  intro vs stmt
  obtain ⟨row,valid,onOwner⟩ :=
    freeze_ok safe (AnswerSupport.Components.independent safe nd) (p.owner i) (weaken stmt)
  obtain ⟨x,read,src⟩ := read_original originalSlot stmt
  have pivot : row[o]? = some x := (onOwner _ same).trans src
  obtain ⟨mem,eq⟩ := (covers row).mp ((expand_iff ..).mpr valid)
  simp only [pivot,Option.getD_some] at mem eq
  exact ⟨x,mem,read,fun j h => by dsimp only; rw [eq]; exact onOwner j h⟩

def Rechecked (q : Query) (a : Axis) (n : Nat) (v : Array Int) :=
  ∃ sub, branch q a n = some sub ∧ Statement sub v

variable {a : Axis} {g : Query}

theorem Covered.branch_iff (ok : Covered q g a) (n : Nat) :
    Rechecked q a n v ↔ Statement q v ∧
      v[a.slot]?.bind (RankedRuns.rank a.runs) = some n := by
  obtain ⟨o,live⟩ := ok.live
  constructor
  · rintro ⟨sub,hit,stmt⟩
    obtain ⟨z,selected,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    obtain ⟨full,slot⟩ := (specialize_iff live).mp stmt
    exact ⟨full,Option.bind_eq_some_iff.mpr ⟨z,slot,(ok.normal.rank_iff z n).mpr selected⟩⟩
  · rintro ⟨stmt,hit⟩
    obtain ⟨z,slot,rank⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨z,(ok.normal.rank_iff z n).mp rank,rfl⟩,
      (specialize_iff live).mpr ⟨stmt,slot⟩⟩

-- Every full original witness belongs to exactly one digit, even
-- though many private completions may share that digit.
theorem Covered.unique (ok : Covered q g a) (stmt : Statement q v) :
    ∃ n < RankedRuns.size a.runs, Rechecked q a n v ∧
      ∀ m, Rechecked q a m v → m = n := by
  obtain ⟨x,inside,slot,_⟩ := ok.complete v stmt
  obtain ⟨n,read⟩ := List.mem_iff_getElem?.mp inside
  have select := (RankedRuns.select_eq a.runs n).trans read
  have inRange := (List.getElem?_eq_some_iff.mp read).1
  rw [RankedRuns.length] at inRange
  have digit : v[a.slot]?.bind (RankedRuns.rank a.runs) = some n :=
    Option.bind_eq_some_iff.mpr ⟨x,slot,(ok.normal.rank_iff x n).mpr select⟩
  refine ⟨n,inRange,(ok.branch_iff _).mpr ⟨stmt,digit⟩,fun m hit => ?_⟩
  exact Option.some.inj (((ok.branch_iff _).mp hit).2.symm.trans digit)

def preview (a : Axis) (n : Nat) :=
  (RankedRuns.select a.runs n).map (SpanRows.values a.fields)

-- Only use the local reconstruction at its own occurrences. A path
-- in the original graph justifies that read even after projection.
theorem Covered.restored {j y n} (scope : q.Scoped) (ok : Covered q (retained q keep) a)
    (hit : Rechecked q a n v) (live : origin q j = some y)
    (owns : (partition (retained q keep)).owner j =
      (partition (retained q keep)).owner a.slot) :
    (∃ x, origin q a.slot = some x ∧ Path q x y) ∧
    (preview a n).bind (fun row => row[j]?) = v[j]? := by
  obtain ⟨x,initial⟩ := ok.live
  obtain ⟨stmt,rank⟩ := (ok.branch_iff n).mp hit
  obtain ⟨z,_,slot,read⟩ := ok.complete _ stmt
  rw [slot,Option.bind_some] at rank
  refine ⟨⟨x,initial,source_path scope initial live owns.symm⟩,?_⟩
  rw [preview,(ok.normal.rank_iff z n).mp rank]
  exact read j owns

theorem Covered.empty (ok : Covered q g a) (none : RankedRuns.size a.runs = 0) :
    ¬Statement q v := by
  intro stmt
  obtain ⟨_,inside,_⟩ := ok.unique stmt
  omega

theorem recheck {src all d} (parsed : Application.parse src all = some d)
    (ok : Covered d.query g a) :
    d.Realizes v ↔ ∃ n < RankedRuns.size a.runs, Rechecked d.query a n v := by
  rw [← Application.realizes_iff parsed]
  constructor
  · intro stmt
    obtain ⟨n,inside,hit,_⟩ := ok.unique stmt
    exact ⟨n,inside,hit⟩
  · rintro ⟨n,_,hit⟩
    exact ((ok.branch_iff n).mp hit).1

#print axioms source_path
#print axioms projected
#print axioms Covered.branch_iff
#print axioms Covered.unique
#print axioms Covered.restored
#print axioms Covered.empty
#print axioms recheck
end No.LateChoice
