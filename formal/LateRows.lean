import ComputedSupport
import LateChoice
import LateInverse
import Rectangle

/- Enumerate finite original coordinates and use signed equalities to
   recover the others. A nonintegral inverse excludes one digit vector.
   A failed arithmetic or size check declines the entire enumeration. -/
namespace No.LateChoice
open SignedText AnswerSupport.Components
open AnswerSupport (checkedValue checkedValue_eq checkedExpr checkedExpr_eq cellLimit setup)

private abbrev Link := Target × Expr

private def links (q : Query) : List Link :=
  ((List.range q.atoms.size).flatMap fun i => [Step.mk i false,Step.mk i true]).filterMap
    (equation q)

private def known (q : Query) (ids : List Nat) (i : Nat) :=
  (origin q i).all ids.contains

-- Write each original coordinate once. The source equalities used for
-- recovery, including any alternative writers, all remain in the query.
private def schedule (q : Query) (es : List Link) :
    Nat → List Nat → Option (List Link)
  | fuel,ids =>
    if (List.range q.args.size).all (known q ids) then some [] else
    match fuel with
    | 0 => none
    | k+1 => do
      let e ← es.find? fun ⟨f,x⟩ =>
        !(ids.contains f.origin) && (reads x).all (known q ids)
      return e :: (← schedule q es k (e.1.origin::ids))

private abbrev Heap := Nat → Int

private def fetch (q : Query) (h : Heap) (i : Nat) : Int :=
  match q.args[i]? with
  | some a => a.value.getD (h a.origin)
  | none => 0

private def replay (q : Query) : Heap → List Link → Option (Option (List Int))
  | h,[] => some (some (Rectangle.display q.args.toList h))
  | h,(f,x)::es => do
    let y ← checkedExpr (fetch q h) x
    let some z := f.invert y | return none
    let v ← checkedValue z
    replay q (fun i => if i = f.origin then v else h i) es

private def Agrees (v : Array Int) (h : Heap) (ids : List Nat) :=
  ∀ i ∈ ids, h i = v[i]?.getD 0

variable {q : Query} {v : Array Int} {h : Heap} {ids : List Nat}

private theorem fetch_ok (stmt : Statement q v) (old : Agrees v h ids)
    {i : Nat} (ok : known q ids i = true) : fetch q h i = v[i]?.getD 0 := by
  cases hit : q.args[i]? with
  | none =>
    have absent : v[i]? = none := Array.getElem?_eq_none (stmt.1 ▸ Array.getElem?_eq_none_iff.mp hit)
    simp [fetch,hit,absent]
  | some a =>
    cases val : a.value with
    | some z => simp [fetch,hit,val,fixed_read stmt hit val]
    | none =>
      have live : origin q i = some a.origin := by
        rw [origin,hit,Option.bind_some]
        change (if a.value.isSome then none else some a.origin) = _
        simp [val]
      obtain ⟨_,read,root⟩ := read_original live stmt
      have mem : a.origin ∈ ids := by simpa [known,live] using ok
      simp [fetch,hit,val,old _ mem,read,root]

private theorem finished (stmt : Statement q v) (old : Agrees v h ids)
    (ok : (List.range q.args.size).all (known q ids) = true) :
    Rectangle.display q.args.toList h = v.toList := by
  apply List.ext_getElem
  · simpa [Rectangle.display] using stmt.1
  intro i a b
  have lt : i < q.args.size := by simpa [Rectangle.display] using a
  have eq := fetch_ok stmt old (List.all_eq_true.mp ok i (List.mem_range.mpr lt))
  have inside : i < v.size := stmt.1 ▸ lt
  simpa [Rectangle.display,fetch,lt,inside] using eq

-- Completion is forced by the seed digits. No satisfying row is lost
-- even if several orientations could have supplied the next field.
private theorem restored {fuel es result} (scope : q.Scoped) (stmt : Statement q v)
    (old : Agrees v h ids) (built : schedule q (links q) fuel ids = some es)
    (done : replay q h es = some result) : result = some v.toList := by
  induction fuel generalizing ids h es with
  | zero =>
    rw [schedule] at built
    split at built
    · next ok =>
      cases built
      rw [replay,finished stmt old ok] at done
      exact (Option.some.inj done).symm
    · contradiction
  | succ k ih =>
    rw [schedule] at built
    split at built
    · next ok =>
      cases built
      rw [replay,finished stmt old ok] at done
      exact (Option.some.inj done).symm
    · obtain ⟨⟨f,x⟩,hit,step⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨tail,next,eq⟩ := Option.bind_eq_some_iff.mp step
      cases eq
      obtain ⟨_,_,link⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hit)
      have start := List.find?_some hit
      have ready := List.all_eq_true.mp (Bool.and_eq_true_iff.mp start).2
      rw [replay] at done
      obtain ⟨y,eval,rest⟩ := Option.bind_eq_some_iff.mp done
      have val := checkedExpr_eq eval (fun i hi => fetch_ok stmt old (ready i hi))
      rw [←val,(equation_ok scope stmt link).2] at rest
      obtain ⟨z,safe,go⟩ := Option.bind_eq_some_iff.mp rest
      refine ih (h:=fun i => if i = f.origin then z else h i) ?_ next go
      intro i mem
      dsimp only
      split
      · next same => exact same.symm ▸ (checkedValue_eq safe).symm
      · next diff => exact old _ ((List.mem_cons.mp mem).resolve_left diff)

private theorem assigned (ids : List Nat) (f : Nat → Int) (i) (mem : i ∈ ids) :
    Rectangle.fill ids (ids.map f) i = f i := by
  induction ids with
  | nil => contradiction
  | cons j js ih =>
    rw [List.map_cons,Rectangle.fill]
    split
    · next eq => rw [eq]
    · next ne => exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))

private def digits (vs : Array Int) (axes : List Axis) :=
  (axes.map Axis.slot).map fun i => vs[i]?.getD 0

variable {axes : List Axis} {g : Query}

private theorem inside (stmt : Statement q v) (ok : ∀ a ∈ axes, Covered q g a) :
    digits v axes ∈ Rectangle.keys (axes.map Axis.runs) := by
  induction axes with
  | nil => exact List.mem_cons_self
  | cons a tail ih =>
    obtain ⟨live,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨x,mem,slot,_⟩ := live.complete _ stmt
    simp only [digits,List.map_cons,Rectangle.keys,slot,Option.getD_some]
    exact List.mem_flatMap.mpr ⟨x,mem,List.mem_map.mpr ⟨_,ih rest,rfl⟩⟩

private theorem mapped {α β : Type} {f : α → Option (Option β)} {xs ys}
    (ok : List.mapM f xs = some ys) :
    (ys.filterMap id).length ≤ xs.length ∧
    (∀ x ∈ xs, ∃ result, f x = some result) ∧
    ∀ y, y ∈ ys.filterMap id ↔ ∃ x ∈ xs, f x = some (some y) := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons a xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨b,hit,ys,done,eq⟩ := ok
    cases eq
    obtain ⟨size,all,mem⟩ := ih done
    refine ⟨?_,List.forall_mem_cons.mpr ⟨⟨_,hit⟩,all⟩,fun y => ?_⟩
    · cases b <;> simp [size,Nat.le_succ_of_le size]
    · cases b <;> simp [mem] <;> grind

-- Arbitrary finite axes may overlap. Soundness only needs each axis
-- to cover every genuine row. Count the whole box before expanding it.
def completeRows (q : Query) (axes : List Axis) : Option (List (List Int)) := do
  guard (0 < q.args.size)
  let box := axes.map Axis.runs
  if axes.any (fun a => RankedRuns.size a.runs == 0) then return []
  guard (q.args.size * Rectangle.width box ≤ cellLimit)
  let ids := axes.map Axis.slot
  let es ← schedule q (links q) q.args.size ids
  let tried ← (Rectangle.keys box).mapM fun ds => replay q (Rectangle.fill ids ds) es
  return (tried.filterMap id).filter fun row => decide (Statement q row.toArray)

theorem completeRows_ok {rows} (scope : q.Scoped)
    (covered : ∀ a ∈ axes, Covered q g a)
    (ok : completeRows q axes = some rows) :
    q.args.size * rows.length ≤ cellLimit ∧
      ∀ row, row ∈ rows ↔ Statement q row.toArray := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · next none =>
    obtain ⟨a,mem,empty⟩ := List.any_eq_true.mp none
    cases ok
    exact ⟨by simp,fun row => iff_of_false (by simp) ((covered a mem).empty (beq_iff_eq.mp empty))⟩
  · obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,paid,rest⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨es,built,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tried,done,final⟩ := Option.bind_eq_some_iff.mp rest
    cases final
    obtain ⟨length,all,mem⟩ := mapped done
    rw [Rectangle.length] at length
    refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
      List.filter_sublist.length_le length)) (by simpa [guard] using paid),fun row => ?_⟩
    rw [List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun stmt => ⟨(mem row).mpr ?_,stmt⟩⟩
    have found := inside stmt covered
    obtain ⟨result,run⟩ := all _ found
    have same := restored scope stmt (fun i seen => assigned _ _ i seen) built run
    refine ⟨_,found,?_⟩
    simpa only [same,List.toList_toArray] using run

-- Isolate each free origin with its own unary factors. Incidence
-- counts pins as constants and repeated occurrences as one origin.
private def unary (q : Query) (i : Nat) : Bool :=
  q.atoms[i]?.any fun t =>
    match ports q t with
    | [] => true
    | j::js => js.all (· == j)

private def seeds (q : Query) : List Axis :=
  let g := retained q (unary q)
  let p := partition g
  (Rectangle.coordinates [] q.args.toList).filterMap (project g p)

def rows (q : Query) : Option (List (List Int)) := do
  guard (q.args.size * setup q ≤ cellLimit)
  completeRows q (seeds q)

theorem rows_ok {out} (scope : q.Scoped) (ok : rows q = some out) :
    q.args.size * out.length ≤ cellLimit ∧
      ∀ row, row ∈ out ↔ Statement q row.toArray := by
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  apply completeRows_ok (g:=retained q (unary q)) scope _ done
  intro axis mem
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp mem
  exact (projected scope hit).2

-- The last displayed slot aliases the second private input.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> int -> type = x y c => " ++
    "lt (int_mul (int_add x x) (int_add x 2)) 30 & " ++
    "not (ne (int_mul 2 x) (int_mul 3 y)). %query p (sub 1 X) (int_add Y 2) Y.")
    | return false
  let some out := rows d.query | return false
  return out.Perm [[-3,-2,-4,4,-4],[0,0,-2,1,-2]]

#print axioms completeRows_ok
#print axioms rows_ok
end No.LateChoice
