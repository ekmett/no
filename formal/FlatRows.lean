import ComponentRows

/- Stable compaction during scalar/guard.rs Filter::fix. The buffer
   includes any unused suffix still present after a previous pass.
   Row count remains independent of the number of visible cells. -/
namespace No.Separator.FlatRows

variable {α : Type} {data row tail : List α} {src dst last col : Nat}

-- copy_within reads a snapshot of the old range even if the ranges
-- overlap. Its destination ends before the old final cell.
def copyWithin (data : List α) (src dst last : Nat) :=
  data.take dst ++ (data.drop src).take last ++ data.drop (dst+last)

private theorem self (data : List α) (src n : Nat) :
    copyWithin data src src n = data := by
  rw [copyWithin,List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]

private theorem room (read : data.drop src = row ++ tail) (width : row.length = last+1) :
    src+last < data.length := by
  have size := congrArg List.length read
  simp only [List.length_drop,List.length_append] at size
  omega

theorem copy_ok (read : data.drop src = row ++ tail) (width : row.length = last+1)
    (before : dst ≤ src) :
    let out := copyWithin data src dst last
    out.length = data.length ∧ out[src+last]? = row.getLast? ∧
    out.take (dst+last) = data.take dst ++ row.dropLast ∧
    out.drop (dst+last) = data.drop (dst+last) := by
  have fit := room read width
  have part : (data.drop src).take last = row.dropLast := by
    rw [read,List.take_append_of_le_length (by omega),List.dropLast_eq_take,width]
    simp
  let head := data.take dst ++ row.dropLast
  have size : head.length = dst+last := by
    simp [head,width,Nat.min_eq_left (by omega : dst ≤ data.length)]
  have eq : copyWithin data src dst last = head ++ data.drop (dst+last) := by
    rw [copyWithin,part]
  simp only [eq]
  refine ⟨by simp only [List.length_append,size,List.length_drop];omega,?_,?_,?_⟩
  · rw [List.getElem?_append_right (by omega),List.getElem?_drop,size,
      show dst+last+(src+last-(dst+last)) = src+last by omega,← List.getElem?_drop,read,
      List.getElem?_append_left (by omega),List.getLast?_eq_getElem?,width]
    simp
  · rw [← size,List.take_left]
  · rw [← size,List.drop_left]

def copyCost (src dst last : Nat) := if dst = src then 0 else last

def writeCost (src dst last col : Nat) :=
  copyCost src dst last + if col = last then 0 else 1

-- A refused debit reports the remaining allowance to the cache owner.
-- No partially rewritten buffer escapes that path.
private theorem option_bind {β : Type} (p : Except Nat α) (next : α → Except Nat β) :
    (p >>= next).toOption = (p.toOption.bind fun x => (next x).toOption) := by
  cases p <;> rfl

def write (data : List α) (src dst last col budget : Nat) : Except Nat (List α × Nat) :=
  let cost := copyCost src dst last
  if budget < cost then .error budget else
  let moved := if dst = src then data else copyWithin data src dst last
  let left := budget - cost
  if col = last then .ok (moved,left)
  else if left = 0 then .error left
  else match moved[src+last]? with
    | some trailing => .ok (moved.set (dst+col) trailing,left-1)
    | none => .error (left-1)

theorem write_ok (read : data.drop src = row ++ tail) (width : row.length = last+1)
    (before : dst ≤ src) (inside : col ≤ last) (budget : Nat) :
    let charge := writeCost src dst last col
    (write data src dst last col budget).toOption =
      if charge ≤ budget then
        some (data.take dst ++ Column.remove row col ++ data.drop (dst+last),budget-charge)
      else none := by
  have fit := room read width
  obtain ⟨_,untouched,head,after⟩ := copy_ok read width before
  have same : (if dst = src then data else copyWithin data src dst last) =
      copyWithin data src dst last := by split <;> simp_all only [self]
  let moved := copyWithin data src dst last
  have out : moved = data.take dst ++ row.dropLast ++ data.drop (dst+last) := by
    rw [← head,← after]
    exact (List.take_append_drop _ moved).symm
  have lastSize : row.dropLast.length = last := by simp [width]
  have prefixSize : (data.take dst).length = dst := by
    simp [Nat.min_eq_left (by omega : dst ≤ data.length)]
  have old : row ≠ [] := by intro nil;subst row;contradiction
  simp only [write,same,Column.remove,List.getLast?_eq_getLast old]
  rw [List.getLast?_eq_getLast old] at untouched
  by_cases endSlot : col = last
  · subst col
    have unchanged : row.dropLast.set last (row.getLast old) = row.dropLast :=
      List.set_eq_of_length_le (Nat.le_of_eq lastSize)
    change copyWithin data src dst last = _ at out
    simp only [writeCost,if_true,Nat.add_zero,unchanged,out]
    split <;> split <;> first | rfl | omega
  · have strict : col < last := by omega
    have replaced : moved.set (dst+col) (row.getLast old) =
        data.take dst ++ row.dropLast.set col (row.getLast old) ++ data.drop (dst+last) := by
      rw [out,List.set_append_left _ _ (by simp [lastSize,prefixSize,strict]),
        List.set_append_right _ _ (by omega),prefixSize,Nat.add_sub_cancel_left]
    change (copyWithin data src dst last).set _ _ = _ at replaced
    simp only [endSlot,if_false,writeCost,untouched,replaced,Nat.sub_sub]
    split <;> split <;> try split
    all_goals first | rfl | omega

private theorem removed (width : row.length = last+1) (col : Nat) :
    (Column.remove row col).length = last := by
  have old : row ≠ [] := by intro nil;subst row;contradiction
  simp [Column.remove,List.getLast?_eq_getLast old,width]

private theorem installed (read : data.drop src = row ++ tail) (width : row.length = last+1)
    (before : dst ≤ src) (col : Nat) :
    let next := data.take dst ++ Column.remove row col ++ data.drop (dst+last)
    next.length = data.length ∧ next.take (dst+last) = data.take dst ++ Column.remove row col ∧
    next.drop (src+(last+1)) = tail := by
  have fit := room read width
  let keep := data.take dst ++ Column.remove row col
  have len : keep.length = dst+last := by
    simp [keep,removed width,Nat.min_eq_left (by omega : dst ≤ data.length)]
  change (keep ++ _).length = _ ∧ (keep ++ _).take _ = keep ∧ (keep ++ _).drop _ = _
  refine ⟨by simp only [List.length_append,List.length_drop,len]; omega,?_,?_⟩
  · rw [← len,List.take_left]
  · rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,List.drop_drop,
      show dst+last+(src+(last+1)-keep.length) = src+(last+1) by omega,
      ← List.drop_drop,read,← width,List.drop_left]

variable [DecidableEq α]

structure Result (α : Type) where
  data : List α
  count : Nat
  left : Nat

abbrev Rows (α : Type) := List (List α)

def scan (last col : Nat) (want : α) :
    Nat → Nat → Nat → List α → Nat → Except Nat (Result α)
  | 0,_,k,data,budget => .ok ⟨data,k,budget⟩
  | count+1,i,k,data,budget => do
    let src := i*(last+1)
    if data[src+col]? ≠ some want then
      scan last col want count (i+1) k data budget
    else
      let (out,left) ← write data src (k*last) last col budget
      scan last col want count (i+1) (k+1) out left

def select (col : Nat) (want : α) (row : List α) :=
  if row[col]? = some want then some (Column.remove row col) else none

def copies (last col : Nat) (want : α) : Nat → Nat → Rows α → Nat
  | _,_,[] => 0
  | i,k,row::rest =>
    if row[col]? = some want then
      writeCost (i*(last+1)) (k*last) last col + copies last col want (i+1) (k+1) rest
    else copies last col want (i+1) k rest

private def Complete (budget work : Nat) (out : Option (Result α))
    (count width : Nat) (wanted : List α) (size : Nat) : Prop :=
  match out with
  | none => budget < work
  | some r => work ≤ budget ∧ r.left = budget-work ∧ r.count = count ∧
      r.data.length = size ∧ r.data.take (count*width) = wanted

omit [DecidableEq α] in
private theorem Complete.charge {budget n cost count width size} {want : List α} {result}
    (paid : n ≤ budget) (ok : Complete (budget-n) cost result count width want size) :
    Complete budget (n+cost) result count width want size := by
  cases result with
  | none => unfold Complete at ok ⊢;omega
  | some r =>
    obtain ⟨enough,balance,rest⟩ := ok
    exact ⟨by omega,by omega,rest⟩

-- After i input rows and k survivors, only the contiguous destination
-- prefix and unvisited suffix are live. The space between can contain
-- arbitrary data left from copies or earlier column edits.
private theorem scan_ok (want : α) (rows : Rows α)
    (sized : ∀ r ∈ rows, r.length = last+1) (inside : col ≤ last)
    (i k : Nat) (before : k ≤ i) (read : data.drop (i*(last+1)) = rows.flatten ++ tail)
    (budget : Nat) :
    let kept := rows.filterMap (select col want)
    Complete budget (copies last col want i k rows)
      (scan last col want rows.length i k data budget).toOption
      (k + kept.length) last (data.take (k*last) ++ kept.flatten) data.length := by
  induction rows generalizing i k data budget with
  | nil => simp [copies,scan,Complete,Except.toOption]
  | cons row rows ih =>
    have width := sized row List.mem_cons_self
    have next (r) (mem : r ∈ rows) := sized r (List.mem_cons_of_mem _ mem)
    rw [List.flatten_cons,List.append_assoc] at read
    have here : data[i*(last+1)+col]? = row[col]? := by
      rw [← List.getElem?_drop,read,List.getElem?_append_left (by omega)]
    have later : data.drop ((i+1)*(last+1)) = rows.flatten ++ tail := by
      rw [Nat.succ_mul,← List.drop_drop,read]
      exact width ▸ List.drop_left
    by_cases pass : row[col]? = some want
    · have offset : k*last ≤ i*(last+1) := Nat.mul_le_mul before (by omega)
      have move := write_ok read width offset inside budget
      have saved := installed read width offset col
      simp only [List.filterMap_cons,select,pass,if_true,List.length_cons,List.flatten_cons,copies,
        scan,here,ne_eq,not_true_eq_false,if_false,option_bind,move]
      split
      · next paid =>
        let fresh := data.take (k*last) ++ Column.remove row col ++ data.drop (k*last+last)
        obtain ⟨size,built,left⟩ := saved
        have suffix : fresh.drop ((i+1)*(last+1)) = rows.flatten ++ tail := by
          rw [Nat.succ_mul];exact left
        have prefixEq : fresh.take ((k+1)*last) = data.take (k*last) ++ Column.remove row col := by
          rw [Nat.succ_mul];exact built
        have more := ih next (i+1) (k+1) (by omega) suffix
          (budget - writeCost (i*(last+1)) (k*last) last col)
        change fresh.length = _ at size
        dsimp only at more
        rw [prefixEq,size,Nat.add_right_comm k 1,List.append_assoc] at more
        exact Complete.charge paid more
      · next short =>
        simp only [Option.bind,Complete]
        omega
    · simp only [List.filterMap_cons,select,pass,if_false,List.length_cons,copies,
        scan,here,ne_eq,not_false_eq_true,if_true]
      exact ih next (i+1) k (by omega) later budget

abbrev Edits (α : Type) := List (Nat × α)

def Valid : Nat → Edits α → Prop
  | _,[] => True
  | 0,_::_ => False
  | last+1,(i,_)::es => i ≤ last ∧ Valid last es

def reduced (rows : Rows α) (es : Edits α) :=
  rows.filterMap (fun r => Column.restrictRow r es)

theorem reduced_cons (rows : Rows α) (col : Nat) (want : α) (es : Edits α) :
    reduced rows ((col,want)::es) = reduced (rows.filterMap (select col want)) es := by
  rw [reduced,reduced,List.filterMap_filterMap]
  congr 1
  funext r
  by_cases test : r[col]? = some want <;> simp [Column.restrictRow,select,test]

omit [DecidableEq α] in
private theorem flattened {width} {rows : Rows α} (sized : ∀ r ∈ rows, r.length = width) :
    rows.flatten.length = rows.length * width := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatten_cons,List.length_append,sized r List.mem_cons_self,
      ih (fun x hit => sized x (List.mem_cons_of_mem _ hit)),List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem shorter {rows : Rows α} (sized : ∀ r ∈ rows, r.length = last+1) (want : α) :
    ∀ r ∈ rows.filterMap (select col want), r.length = last := by
  intro r hit
  obtain ⟨x,old,same⟩ := List.mem_filterMap.mp hit
  rw [select] at same
  split at same <;> try contradiction
  cases same
  exact removed (sized _ old) col

-- The width debit covers the original descending column scan.
-- Each pin pays for all row tests before any copying on that pass.
def passes (width : Nat) (rows : Rows α) : Edits α → Nat
  | [] => 0
  | (i,v)::es =>
    let last := width-1
    rows.length + copies last i v 0 0 rows + passes last (rows.filterMap (select i v)) es

theorem passes_nil (width : Nat) (es : Edits α) : passes width [] es = 0 := by
  induction es generalizing width with
  | nil => rfl
  | cons p es ih => simp [passes,copies,ih]

def process : Edits α → Nat → Nat → List α → Nat → Except Nat (Result α)
  | [],width,count,data,budget => .ok ⟨data.take (count*width),count,budget⟩
  | _::_,_,0,_,budget => .ok ⟨[],0,budget⟩
  | _::_,0,_+1,_,budget => .error budget
  | (i,w)::es,last+1,n+1,data,budget => do
    if budget < n+1 then .error budget else
    let pass ← scan last i w (n+1) 0 0 data (budget-(n+1))
    process es last pass.count pass.data pass.left

def publish (rows : Rows α) (budget charge : Nat) : Option (Result α) :=
  if charge ≤ budget then some ⟨rows.flatten,rows.length,budget-charge⟩ else none

omit [DecidableEq α] in
private theorem publish_charge (rows : Rows α) {budget n} (paid : n ≤ budget) (cost : Nat) :
    publish rows (budget-n) cost = publish rows budget (n+cost) := by
  rw [publish,publish,Nat.sub_sub]
  split <;> split <;> first | rfl | omega

private theorem processed {width : Nat} {rows : Rows α} {es : Edits α}
    (sized : ∀ r ∈ rows, r.length = width) (ok : Valid width es) (tail : List α) (budget : Nat) :
    (process es width rows.length (rows.flatten ++ tail) budget).toOption =
      publish (reduced rows es) budget (passes width rows es) := by
  induction es generalizing width rows tail budget with
  | nil =>
    have keep : reduced rows [] = rows := by simp [reduced,Column.restrictRow]
    rw [process,passes,keep,publish,← flattened sized,List.take_left]
    simp [Except.toOption]
  | cons p es ih =>
    obtain ⟨i,v⟩ := p
    cases width with
    | zero => contradiction
    | succ last =>
      obtain ⟨inside,rest⟩ := ok
      cases rows with
      | nil => simp [Except.toOption,process,passes_nil,reduced,publish]
      | cons r rs =>
        let rows := r::rs
        let selected := rows.filterMap (select i v)
        let cost := copies last i v 0 0 rows
        have charge : passes (last+1) rows ((i,v)::es) =
            rows.length + cost + passes last selected es := by simp [passes,cost,selected]
        rw [charge,reduced_cons,List.length_cons,process]
        split
        · next short => simp [Except.toOption,publish,show ¬(rs.length+1+cost+passes last selected es ≤ budget) by omega]
        next enough =>
          rw [option_bind]
          have eval := scan_ok (last:=last) (data:=rows.flatten ++ tail) (tail:=tail) v rows
            sized inside 0 0 (by omega) (by simp) (budget-rows.length)
          cases actual : (scan last i v (rs.length+1) 0 0 ((r::rs).flatten ++ tail)
              (budget-(rs.length+1))).toOption with
          | none =>
            change Complete (budget-(rs.length+1)) cost _ _ _ _ _ at eval
            simp only [rows,List.length_cons] at eval
            rw [actual] at eval
            change budget-(rs.length+1) < cost at eval
            simp [publish,show ¬(rs.length+1+cost+passes last selected es ≤ budget) by omega]
          | some out =>
            change Complete (budget-(rs.length+1)) cost _ _ _ _ _ at eval
            simp only [rows,List.length_cons] at eval
            rw [actual] at eval
            obtain ⟨paid,left,count,_,head⟩ := eval
            have lead : out.data.take (selected.length * last) = selected.flatten := by
              simpa [selected] using head
            have size : out.count = selected.length := by simpa [selected] using count
            have full := List.take_append_drop (selected.length * last) out.data
            rw [lead] at full
            simp only [Option.bind]
            rw [size,left,← full,ih (shorter sized v) rest,publish_charge _ paid,
              publish_charge _ (by omega)]
            simp only [selected,rows,Nat.add_assoc]

def work (width : Nat) (rows : Rows α) (es : Edits α) :=
  width + passes width rows es

def attempt (width count : Nat) (data : List α) (es : Edits α) (budget : Nat) :
    Except Nat (Result α) :=
  if width ≤ budget then process es width count data (budget-width) else .error budget

def fix (width count : Nat) (data : List α) (es : Edits α) (budget : Nat) :=
  (attempt width count data es budget).toOption

theorem fix_ok {width : Nat} {rows : Rows α} {es : Edits α}
    (sized : ∀ r ∈ rows, r.length = width) (ok : Valid width es) (tail : List α) (budget : Nat) :
    fix width rows.length (rows.flatten ++ tail) es budget =
      publish (reduced rows es) budget (work width rows es) := by
  rw [fix,attempt,work]
  split
  · next enough =>
    rw [processed sized ok,publish_charge _ enough]
  · next short =>
    exact (if_neg (by omega : ¬ width + passes width rows es ≤ budget)).symm

theorem complete_iff {width : Nat} {rows : Rows α} {es : Edits α}
    (sized : ∀ r ∈ rows, r.length = width) (ok : Valid width es) (tail : List α) (budget : Nat) :
    (fix width rows.length (rows.flatten ++ tail) es budget).isSome ↔
      work width rows es ≤ budget := by
  rw [fix_ok sized ok,publish]
  split <;> simp_all

-- A failed copy or swap can leave an overwritten prefix in scratch
-- storage. Its remaining allowance, unlike its data, is still observable.
def balance : Except Nat (Result α) → Nat
  | .ok result => result.left
  | .error left => left

omit [DecidableEq α] in
private theorem written (data : List α) (src dst last col budget) :
    (match write data src dst last col budget with
      | .error left => left
      | .ok pair => pair.2) ≤ budget := by
  let left : Except Nat (List α × Nat) → Nat := fun state =>
    match state with | .error rem => rem | .ok pair => pair.2
  change left (write data src dst last col budget) ≤ budget
  simp only [write]
  by_cases short : budget < copyCost src dst last
  · rw [if_pos short];exact Nat.le_refl _
  rw [if_neg short]
  by_cases final : col = last
  · rw [if_pos final];exact Nat.sub_le _ _
  rw [if_neg final]
  by_cases zero : budget - copyCost src dst last = 0
  · rw [if_pos zero];exact Nat.sub_le _ _
  rw [if_neg zero]
  cases (if dst = src then data else copyWithin data src dst last)[src+last]? <;>
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)

private theorem scanned (data : List α) (want : α) (count i k last col budget) :
    balance (scan last col want count i k data budget) ≤ budget := by
  induction count generalizing data i k budget with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [scan]
    split
    · exact ih _ _ _ _
    have bound := written data (i*(last+1)) (k*last) last col budget
    cases tested : write data (i*(last+1)) (k*last) last col budget with
    | error left => rw [tested] at bound;exact bound
    | ok result =>
      rw [tested] at bound
      exact Nat.le_trans (ih _ _ _ _) bound

private theorem processed_left (es : Edits α) (width count data budget) :
    balance (process es width count data budget) ≤ budget := by
  induction es generalizing width count data budget with
  | nil => exact Nat.le_refl _
  | cons p es ih =>
    obtain ⟨col,x⟩ := p
    cases count with
    | zero => cases width <;> exact Nat.le_refl _
    | succ n =>
      cases width with
      | zero => exact Nat.le_refl _
      | succ last =>
        rw [process]
        split
        · exact Nat.le_refl _
        have bound := Nat.le_trans (scanned data x (n+1) 0 0 last col (budget-(n+1))) (Nat.sub_le _ _)
        cases tried : scan last col x (n+1) 0 0 data (budget-(n+1)) with
        | error left => rw [tried] at bound;exact bound
        | ok result =>
          rw [tried] at bound
          exact Nat.le_trans (ih _ _ _ _) bound

theorem balance_le (width count : Nat) (data : List α) (es budget) :
    balance (attempt width count data es budget) ≤ budget := by
  rw [attempt]
  split
  · exact Nat.le_trans (processed_left ..) (Nat.sub_le _ _)
  · exact Nat.le_refl _

#print axioms balance_le
#print axioms copy_ok
#print axioms write_ok
#print axioms reduced_cons
#print axioms fix_ok
#print axioms complete_iff
end No.Separator.FlatRows

namespace No.Separator.FlatRows
variable {α : Type}

def edits (ids : List Nat) (pin : Nat → Option α) : Edits α :=
  (List.range ids.length).reverse.filterMap fun i =>
    (ids[i]?.bind pin).map fun x => (i,x)

theorem edits_iff {ids : List Nat} {pin : Nat → Option α} {i x} :
    (i,x) ∈ edits ids pin ↔ ∃ k, ids[i]? = some k ∧ pin k = some x := by
  simp only [edits,List.mem_filterMap,List.mem_reverse,List.mem_range,Option.map_eq_some_iff,
    Option.bind_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,⟨k,slot,hit⟩,rfl,rfl⟩
    exact ⟨k,slot,hit⟩
  · rintro ⟨k,slot,hit⟩
    exact ⟨i,(List.getElem?_eq_some_iff.mp slot).choose,x,⟨k,slot,hit⟩,rfl,rfl⟩

theorem descending (ids : List Nat) (pin : Nat → Option α) :
    (edits ids pin).Pairwise (fun x y => y.1 < x.1) := by
  rw [edits,List.pairwise_filterMap,List.pairwise_reverse]
  apply List.pairwise_lt_range.imp
  intro a b lt
  simp only [Option.map_eq_some_iff]
  grind

private theorem ordered {width : Nat} {es : Edits α}
    (before : es.Pairwise (fun a b => b.1 < a.1)) (inside : ∀ x ∈ es, x.1 < width) :
    Valid width es := by
  induction es generalizing width with
  | nil => cases width <;> trivial
  | cons p es ih =>
    obtain ⟨i,x⟩ := p
    obtain ⟨below,rest⟩ := List.pairwise_cons.mp before
    have lt : i < width := inside _ List.mem_cons_self
    cases width with
    | zero => omega
    | succ last =>
      exact ⟨by omega,ih rest (fun q hit => Nat.lt_of_lt_of_le (below q hit) (show i ≤ last by omega))⟩

theorem valid (ids : List Nat) (pin : Nat → Option α) : Valid ids.length (edits ids pin) := by
  apply ordered (descending ..)
  rintro ⟨i,x⟩ hit
  obtain ⟨k,slot,_⟩ := edits_iff.mp hit
  exact (List.getElem?_eq_some_iff.mp slot).choose

theorem layout (ids : List Nat) (pin : Nat → Option Nat) :
    ∃ keep extra, Column.layout ids (edits ids pin) = some (keep,extra) ∧
      ∀ i x, (i,x) ∈ extra ↔ i ∈ ids ∧ pin i = some x := by
  have plan {es : Pins} (ok : Valid ids.length es) : ∃ result, Column.layout ids es = some result := by
    induction es generalizing ids with
    | nil => exact ⟨_,rfl⟩
    | cons p es ih =>
      obtain ⟨i,x⟩ := p
      cases width : ids.length with
      | zero => rw [width] at ok;contradiction
      | succ last =>
        rw [width] at ok
        obtain ⟨inside,rest⟩ := ok
        have bound : i < ids.length := by omega
        have selected : ids[i]? = some ids[i] := List.getElem?_eq_getElem bound
        obtain ⟨⟨keep,pins⟩,found⟩ := ih (ids:=Column.remove ids i) (by rw [removed width];exact rest)
        exact ⟨(keep,(ids[i],x)::pins),by simp [Column.layout,selected,found]⟩
  obtain ⟨⟨keep,extra⟩,found⟩ := plan (valid ids pin)
  refine ⟨keep,extra,found,?_⟩
  intro i x
  rw [Column.layout_original found (descending ..),List.mem_iff_getElem?]
  simp only [edits_iff]
  grind

#print axioms descending
#print axioms valid
#print axioms layout
end No.Separator.FlatRows
