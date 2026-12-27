import LFSequenceUnion
import LFSequenceFixedSound
import ChoiceExact

namespace No.LFSequencePlan.Fixed
set_option autoImplicit false
open LFRelative.Sequence (Schedule)
open ChoiceTape (count pack unpack Within)

variable {a b : Columns} {small large digits : List Nat}
  {before now bits : List Bool} {s : Schedule} {start fuel left : Nat}

open EventText.CoreReduct (dimensions)

private theorem charged {xs : Array Explicit.Raw}
    (paid : xs.foldlM (fun s t => (LFRelative.Meter.reserve t s).map Subtype.val)
      fuel = some left) :
    fuel = left + 2*(xs.toList.map fun t => (dimensions t).1).sum := by
  rw [←Array.foldlM_toList] at paid
  generalize xs.toList = terms at *
  induction terms generalizing fuel with
  | nil => simp at paid; simp [paid]
  | cons t ts ih =>
    rw [List.foldlM_cons] at paid
    obtain ⟨next,hit,more⟩ := Option.bind_eq_some_iff.mp paid
    obtain ⟨r,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
    have step := ((LFRelative.Meter.reserve_cost ..).2 ok).1
    have tail := ih more
    simp only [List.map_cons,List.sum_cons]
    omega

-- Each term in the earlier visible columns is measured once and
-- compared once. A shared subterm is charged at every occurrence.
theorem syntax_paid (ok : compareColumns a b small large fuel = some left) :
    2 * ((a.flatMap Array.toList).map fun t => (dimensions t).1).sum + left ≤ fuel := by
  induction a generalizing b small large fuel with
  | nil => cases b <;> cases small <;> cases large <;> simp [compareColumns] at ok ⊢; omega
  | cons x xs ih =>
    match b,small,large with
    | y::ys,m::ms,n::ns =>
      simp [compareColumns,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,limit,k,paid,_,rest⟩ := ok
      have charge := charged paid
      have tail := ih rest
      simp only [List.flatMap_cons,List.map_append,List.sum_append_nat]
      omega
    | [],_,_ | _::_,[],_ | _::_,_::_,[] => simp [compareColumns] at ok

#print axioms syntax_paid

private theorem same (ok : compareColumns a b small large fuel = some left)
    (bounded : Within small digits) :
    Within large digits ∧ read a digits = read b digits := by
  induction bounded generalizing a b large fuel with
  | nil =>
    cases a <;> cases b <;> cases large <;> simp [compareColumns,read] at ok ⊢
    exact .nil
  | @cons j m ms js lt _ ih =>
    match a,b,large with
    | x::xs,y::ys,n::ns =>
      simp [compareColumns,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨sx,_,le⟩,_,f,_,prefixEq,more⟩ := ok
      obtain ⟨within,tail⟩ := ih more
      have head : x[j]? = y[j]? := by
        have atJ := congrArg (fun ts => ts[j]?) prefixEq
        simpa [List.getElem?_take,lt] using atJ
      exact ⟨.cons (Nat.lt_of_lt_of_le lt le) within,by simp [read,head,tail]⟩
    | [],_,_ | _::_,[],_ | _::_,_::_,[] => simp [compareColumns] at ok

private theorem at_rank (len : now.length = count large)
    (bounded : Within large digits) :
    (unionBits small large before now)[pack large digits]? = some true ↔
      now[pack large digits]? = some true ∨
        Within small digits ∧ before[pack small digits]? = some true := by
  obtain ⟨lt,eq⟩ := ChoiceTape.unpack_pack bounded
  have inList : pack large digits < now.length := len.symm ▸ lt
  have pos : pack large digits < now.zipIdx.length := by simpa using inList
  rw [unionBits,List.getElem?_map,List.getElem?_eq_getElem pos,List.getElem_zipIdx]
  simp only [Option.map_some,Nat.zero_add,eq,Option.some.injEq,Bool.or_eq_true,Bool.and_eq_true,
    ChoiceRelation.range_iff,List.getElem?_toArray,List.getElem?_eq_getElem inList]
  cases h : before[pack small digits]? <;> simp

theorem merge_iff (hit : merge a b small large before now = some bits)
    (bounded : Within large digits) :
    bits[pack large digits]? = some true ↔
      now[pack large digits]? = some true ∨
        Within small digits ∧ before[pack small digits]? = some true := by
  simp [merge,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,len,rfl⟩ := hit
  exact at_rank len bounded

theorem merge_prefix (hit : merge a b small large before now = some bits)
    (bounded : Within small digits) :
    Within large digits ∧ read a digits = read b digits := by
  simp [merge,guard,Option.bind_eq_some_iff] at hit
  exact same hit.2.2.2.1.choose_spec bounded

theorem merge_keeps (hit : merge a b small large before now = some bits)
    (bounded : Within small digits) (old : before[pack small digits]? = some true) :
    Within large digits ∧ bits[pack large digits]? = some true := by
  have more := (merge_prefix hit bounded).1
  exact ⟨more,(merge_iff hit more).mpr (.inr ⟨bounded,old⟩)⟩

-- Every positive comes from one of the original replays of these
-- very terms at these same ordinals. Its grant and its rank remain
-- those of the originating table, even after repeated widening.
theorem Funded.origin {status : Coverage} {terms : List Explicit.Raw}
    (cert : Funded s start b large bits status)
    (used : bits[pack large digits]? = some true)
    (bounded : Within large digits) (selected : read b digits = some terms) :
    ∃ cols sizes fuel, Within sizes digits ∧ read cols digits = some terms ∧
      (audit s start fuel cols sizes).bits[pack sizes digits]? = some true := by
  induction cert with
  | paid cols sizes fuel => exact ⟨cols,sizes,fuel,bounded,selected,used⟩
  | union _ _ hit earlier later =>
    rcases (merge_iff hit bounded).mp used with live | ⟨prior,old⟩
    · exact later live bounded selected
    · exact earlier old prior ((merge_prefix hit prior).2.trans selected)


-- The first row contains duplicate terms. The later duplicate is
-- accepted only under the second history. Its rank moves from 3 to 4.
#guard Id.run do
  let f := Explicit.Raw.lam (.var 0)
  let old : Columns := [#[f,f],#[.num 1,.num 2]]
  let wide : Columns := [#[f,f,.atom 3],#[.num 1,.num 2,.num 3]]
  let combine := fun cols => merge old cols [2,2] [3,3]
    [false,false,false,true] [true,false,false,false,false,false,false,false,true]
  let changed : Columns := [#[f,f,.atom 3],#[.num 2,.num 1,.num 3]]
  let replaced : Columns := [#[f,.lam (.atom 3),.atom 3],#[.num 1,.num 2,.num 3]]
  return combine wide == some [true,false,false,false,true,false,false,false,true] &&
    (combine changed).isNone && (combine replaced).isNone &&
    (compareColumns old wide [2,2] [3,3] 1).isNone

#print axioms merge_iff
#print axioms merge_prefix
#print axioms merge_keeps
#print axioms Funded.origin
end No.LFSequencePlan.Fixed
