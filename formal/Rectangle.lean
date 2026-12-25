import RunDifference
import AffineView
import AnswerSupport

/- Rank a product of independent scalar coordinates in mathematical
   tuple order. Selection uses the last coordinate as the low digit.
   Only the specification lists all the keys. -/
namespace No.Rectangle
open RankedRuns (Span)

abbrev Axis := List Span
abbrev Box := List Axis
abbrev Key := List Int

def width : Box → Nat
  | [] => 1
  | a::as => RankedRuns.size a * width as

def keys : Box → List Key
  | [] => [[]]
  | a::as => (RankedRuns.values a).flatMap fun x => (keys as).map (x :: ·)

def Sorted (as : Box) := ∀ a ∈ as, RankedRuns.Normal a

theorem length (as : Box) : (keys as).length = width as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [keys,List.length_flatMap,ih,List.map_const',List.sum_replicate_nat,
      RankedRuns.length,width]

theorem ordered {as : Box} (normal : Sorted as) :
    (keys as).Pairwise (· < ·) := by
  induction as with
  | nil => simp [keys]
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp normal
    rw [keys,List.pairwise_flatMap]
    constructor
    · intro x _
      rw [List.pairwise_map]
      exact (ih tail).imp (fun lt => List.cons_lt_cons_iff.mpr (.inr ⟨rfl,lt⟩))
    · apply head.sorted.imp
      rintro i j h x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact List.cons_lt_cons_iff.mpr (.inl h)

theorem distinct {as : Box} (normal : Sorted as) : (keys as).Nodup := by
  apply (ordered normal).imp
  rintro a _ lt rfl
  exact List.lt_irrefl _ lt

-- Return the unused quotient with the decoded suffix. No cumulative
-- product needs to be recomputed at an interior digit.
private def digits : Box → Nat → Option (Nat × Key)
  | [], i => some (i,[])
  | a::as, i => do
    let (q,xs) ← digits as i
    let n := RankedRuns.size a
    return (q/n,(← RankedRuns.select a (q%n))::xs)

def select (as : Box) (i : Nat) :=
  if i < width as then (digits as i).map Prod.snd else none

private theorem flat {xs : List Int} {ys : List Key} {i j x y}
    (l : xs[i]? = some x) (r : ys[j]? = some y) :
    (xs.flatMap fun v => ys.map (v :: ·))[j+ys.length*i]? = some (x::y) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons u xs ih =>
    cases i with
    | zero =>
      cases l
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp r
      rw [List.flatMap_cons,Nat.mul_zero,Nat.add_zero,List.getElem?_append_left (by simpa using lt)]
      simp [r]
    | succ i =>
      rw [List.flatMap_cons,Nat.mul_succ,List.getElem?_append_right (by simp; omega)]
      rw [List.length_map,show j+(ys.length*i+ys.length)-ys.length=j+ys.length*i by omega]
      exact ih l

private theorem position {as : Box} {xs} (found : xs ∈ keys as) :
    ∃ i, (keys as)[i]? = some xs ∧
      ∀ q, digits as (i+width as*q) = some (q,xs) := by
  induction as generalizing xs with
  | nil =>
    obtain rfl : xs = [] := by simpa [keys] using found
    exact ⟨0,rfl,by simp [width,digits]⟩
  | cons a as ih =>
    rw [keys,List.mem_flatMap] at found
    obtain ⟨x,inside,t⟩ := found
    obtain ⟨ys,later,rfl⟩ := List.mem_map.mp t
    obtain ⟨j,hj,step⟩ := ih later
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hi
    rw [RankedRuns.length] at lt
    refine ⟨j+width as*i,by rw [keys,←length]; exact flat hi hj,?_⟩
    intro q
    have pos := Nat.zero_lt_of_lt lt
    rw [width,Nat.mul_comm (RankedRuns.size a),Nat.add_assoc,Nat.mul_assoc,
      ← Nat.mul_add,digits,step]
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt lt,RankedRuns.select_eq,hi]

theorem select_eq {as : Box} (normal : Sorted as) (i : Nat) :
    select as i = (keys as)[i]? := by
  unfold select
  split
  next lt =>
    have bound : i < (keys as).length := by rwa [length]
    obtain ⟨j,hj,step⟩ := position (List.getElem_mem bound)
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp hj
    have ne := List.pairwise_iff_getElem.mp (ordered normal)
    have same : j = i := by
      rcases Nat.lt_trichotomy j i with lo | hit | hi
      · exact False.elim (List.lt_irrefl _ (eq ▸ ne j i inside bound lo))
      · exact hit
      · exact False.elim (List.lt_irrefl _ (eq ▸ ne i j bound inside hi))
    subst j
    simpa [bound] using congrArg (Option.map Prod.snd) (step 0)
  next outside =>
    exact (List.getElem?_eq_none (by rw [length]; omega)).symm

theorem shape {as : Box} {xs} (h : xs ∈ keys as) : xs.length = as.length := by
  induction as generalizing xs with
  | nil => simp [keys] at h; simp [h]
  | cons a as ih =>
    simp only [keys,List.mem_flatMap,List.mem_map] at h
    obtain ⟨_,_,_,mem,rfl⟩ := h
    simp [ih mem]

-- Accumulate the high digits without materialising the Cartesian product
-- or computing a suffix width at every field.
private def locate : Box → Key → Nat → Option Nat
  | [], [], n => some n
  | a::as, x::xs, n => do
    let d ← RankedRuns.rank a x
    locate as xs (d + RankedRuns.size a * n)
  | _, _, _ => none

def rank (as : Box) (xs : Key) := locate as xs 0

private theorem locate_iff {as} (normal : Sorted as) (xs n i) :
    locate as xs n = some i ↔ ∃ j, (keys as)[j]? = some xs ∧ i = j + width as * n := by
  induction as generalizing xs n with
  | nil =>
    constructor
    · cases xs
      · exact fun hit => ⟨0,rfl,by simpa [locate,width] using hit.symm⟩
      · simp [locate]
    · rintro ⟨j,hit,rfl⟩
      cases j
      · cases hit; simp [locate,width]
      · contradiction
  | cons a as ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp normal
    cases xs with
    | nil =>
      refine ⟨by simp [locate],?_⟩
      rintro ⟨j,hit,_⟩
      have := shape (List.mem_of_getElem? hit)
      contradiction
    | cons x xs =>
      simp [locate,Option.bind_eq_some_iff,head.rank_iff,RankedRuns.select_eq,ih tail]
      have digits (d j n : Nat) : j + width as * (d + RankedRuns.size a * n)
          = j + (keys as).length * d + width (a::as) * n := by
        rw [length,Nat.mul_add,← Nat.add_assoc,width,Nat.mul_comm (RankedRuns.size a) (width as),
          Nat.mul_assoc]
      constructor
      · rintro ⟨d,hi,j,hj,rfl⟩
        exact ⟨_,by rw [keys]; exact flat hi hj,digits ..⟩
      · rintro ⟨k,hk,rfl⟩
        have mem := List.mem_of_getElem? hk
        rw [keys,List.mem_flatMap] at mem
        obtain ⟨v,hv,rest⟩ := mem
        obtain ⟨ys,hy,eq⟩ := List.mem_map.mp rest
        cases eq
        obtain ⟨d,hi⟩ := List.mem_iff_getElem?.mp hv
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hy
        have found : (keys (a::as))[j + (keys as).length*d]? = some (x::xs) := by
          rw [keys]; exact flat hi hj
        have same := List.getElem?_inj (List.getElem?_eq_some_iff.mp hk).1 (distinct normal)
          (hk.trans found.symm)
        exact ⟨d,hi,j,hj,by rw [same,digits]⟩

theorem rank_iff {as} (normal : Sorted as) (xs i) :
    rank as xs = some i ↔ select as i = some xs := by
  simp [rank,locate_iff normal,select_eq normal]

theorem rank_lt {as xs i} (normal : Sorted as) (hit : rank as xs = some i) : i < width as := by
  rw [rank_iff normal,select_eq normal] at hit
  rw [← length]
  exact (List.getElem?_eq_some_iff.mp hit).choose

theorem rank_cons {a as} (normal : Sorted (a::as)) (x xs i) :
    rank (a::as) (x::xs) = some i ↔
      ∃ d j, RankedRuns.rank a x = some d ∧ rank as xs = some j ∧ i = j + width as * d := by
  have tail := (List.forall_mem_cons.mp normal).2
  simp only [rank,locate,Option.bind_eq_bind,Option.bind_eq_some_iff,Nat.mul_zero,Nat.add_zero,
    locate_iff tail]
  grind

theorem append_iff {as bs : Box} {row} :
    row ∈ keys (as ++ bs) ↔ ∃ x ∈ keys as, ∃ y ∈ keys bs, row = x ++ y := by
  induction as generalizing row with
  | nil => simp [keys]
  | cons a as ih =>
    simp only [List.cons_append,keys,List.mem_flatMap,List.mem_map,ih]
    constructor
    · rintro ⟨i,hi,_,⟨xs,hx,ys,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨i,hi,xs,hx,rfl⟩,ys,hy,rfl⟩
    · rintro ⟨_,⟨i,hi,xs,hx,rfl⟩,ys,hy,rfl⟩
      exact ⟨i,hi,_,⟨xs,hx,ys,hy,rfl⟩,rfl⟩

-- One private witness serves every public row, irrespective of the
-- number of other witnesses. A zero private width has no such witness.
theorem visible {pub hidden : Box} (live : 0 < width hidden) (key : Key) :
    key ∈ keys pub ↔ ∃ row ∈ keys (pub ++ hidden), row.take pub.length = key := by
  constructor
  · intro h
    have len : 0 < (keys hidden).length := by rwa [length]
    exact ⟨_,append_iff.mpr ⟨_,h,_,List.getElem_mem len,rfl⟩,by rw [← shape h,List.take_left]⟩
  · rintro ⟨row,hit,rfl⟩
    obtain ⟨x,hx,y,_,rfl⟩ := append_iff.mp hit
    rwa [← shape hx,List.take_left]

theorem witness {pub hidden : Box} {i : Nat} (normal : Sorted (pub ++ hidden))
    (inside : i < width pub) (live : 0 < width hidden) :
    ∃ x y, select pub i = some x ∧ select hidden 0 = some y ∧ x ++ y ∈ keys (pub ++ hidden) := by
  rw [Sorted,List.forall_mem_append] at normal
  have h : i < (keys pub).length := by rwa [length]
  have t : 0 < (keys hidden).length := by rwa [length]
  rw [select_eq normal.1,select_eq normal.2]
  exact ⟨_,_,List.getElem?_eq_getElem h,List.getElem?_eq_getElem t,
    append_iff.mpr ⟨_,List.getElem_mem h,_,List.getElem_mem t,rfl⟩⟩

theorem same_sorted {xs ys : List Key}
    (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·))
    (same : ∀ key, key ∈ xs ↔ key ∈ ys) : xs = ys := by
  have once {zs : List Key} (sorted : zs.Pairwise (· < ·)) (k : Key) :
      zs.count k ≤ 1 := by
    refine List.nodup_iff_count.mp ?_ k
    apply sorted.imp
    rintro a _ h rfl
    exact List.lt_irrefl _ h
  apply List.Perm.eq_of_sorted (fun _ _ _ _ h g => (List.lt_asymm h g).elim) sx sy
  apply List.perm_iff_count.mpr
  intro k
  have := once sx k
  have := once sy k
  have present := same k
  rw [← List.count_pos_iff,← List.count_pos_iff] at present
  omega

-- The same numerical rank can be drawn before projecting all private
-- completions. A sorted census fixes that rank independently of traversal.
theorem canonical {pub hidden : Box} (normal : Sorted pub) (live : 0 < width hidden)
    {table : List Key} (sort : table.Pairwise (· < ·))
    (reference : ∀ x, x ∈ table ↔ ∃ row ∈ keys (pub ++ hidden), row.take pub.length = x) :
    table.length = width pub ∧ ∀ i, select pub i = table[i]? := by
  have eq := same_sorted sort (ordered normal)
    (fun k => (reference k).trans (visible live k).symm)
  subst table
  exact ⟨length _,select_eq normal⟩

#print axioms ordered
#print axioms distinct
#print axioms select_eq
#print axioms rank_iff
#print axioms witness
#print axioms canonical

open AffineView SignedText
abbrev Rule := Nat × Domain

-- Compare the signed difference with zero. The polarity of a variable
-- on the right reverses the interval when pulling the test back.
private def limit (t : Atom) : Domain :=
  match t.less,t.negated with
  | true,false => ⟨none,some (-1),[]⟩
  | true,true => ⟨some 0,none,[]⟩
  | false,false => ⟨none,none,[0]⟩
  | false,true => ⟨some 0,some 0,[]⟩

private def rule (t : Atom) : Option Rule :=
  match t.left,t.right with
  | .arg i,.lit k => some (i,(limit t).pull ⟨false,-k⟩)
  | .lit k,.arg i => some (i,(limit t).pull ⟨true,k⟩)
  | _,_ => none

private theorem rule_ok {t i d} (h : rule t = some (i,d)) (row : Array Int) :
    t.holds row ↔ d.allows (row[i]?.getD 0) := by
  unfold rule at h
  split at h <;> cases h <;> rw [Domain.transport] <;>
    unfold Atom.holds <;> cases l : t.less <;> cases n : t.negated <;>
    simp_all [limit,Domain.allows,View.eval,Expr.eval] <;> omega

private theorem rules_ok {cs : List Atom} {ds} (h : cs.mapM rule = some ds)
    (row : Array Int) :
    (∀ t ∈ cs, t.holds row) ↔
      ∀ i d, (i,d) ∈ ds → d.allows (row[i]?.getD 0) := by
  induction cs generalizing ds with
  | nil => simp [List.mapM_nil] at h; subst ds; simp
  | cons t cs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨i,d,read,ds,rest,rfl⟩ := h
    rw [List.forall_mem_cons,rule_ok read,ih rest]
    simp only [List.mem_cons,Prod.mk.injEq]
    grind

def collect (ds : List Domain) : Option Axis := do
  let l ← (ds.filterMap Domain.low).max?
  let h ← (ds.filterMap Domain.high).min?
  return RankedRuns.exclude [⟨l,h⟩] (ds.flatMap Domain.excluded)

theorem collect_ok {ds runs} (h : collect ds = some runs) :
    RankedRuns.Normal runs ∧
      ∀ x, x ∈ RankedRuns.values runs ↔ ∀ d ∈ ds, d.allows x := by
  simp [collect,Option.bind_eq_some_iff] at h
  obtain ⟨lo,a,hi,b,rfl⟩ := h
  haveI : Std.LawfulOrderSup Int := ⟨by intros; omega⟩
  haveI : Std.LawfulOrderInf Int := ⟨by intros; omega⟩
  refine ⟨RankedRuns.exclude_normal ..,fun x => ?_⟩
  simp only [RankedRuns.exclude_mem,List.mem_singleton,exists_eq_left,Span.has]
  rw [List.max?_le_iff a,List.le_min?_iff b]
  simp only [List.mem_filterMap,List.mem_flatMap,Domain.allows,Option.mem_def]
  grind

private def constraints (ds : List Rule) (i : Nat) (a : Arg) : List Domain :=
  ⟨if a.natural then some 0 else none,none,[]⟩ ::
    ds.filterMap fun (j,d) => if i = j then some d else none

private theorem constraints_iff (ds i a x) :
    (∀ d ∈ constraints ds i a, d.allows x) ↔
    (a.natural = true → 0 ≤ x) ∧ ∀ d, (i,d) ∈ ds → d.allows x := by
  cases e : a.natural <;>
    simp [constraints,Domain.allows,e,List.mem_filterMap] <;> grind

private def fields (ds : List Rule) : Nat → List Arg → Option Box
  | _, [] => some []
  | i, a::as => do
    guard (a.origin = i ∧ a.value = none)
    let runs ← collect (constraints ds i a)
    return runs :: (← fields ds (i+1) as)

private theorem fields_ok {ds off args box} (h : fields ds off args = some box) :
    Sorted box ∧ box.length = args.length ∧
    ∀ i a, args[i]? = some a → a.origin = off+i ∧ a.value = none ∧
      ∃ s, box[i]? = some s ∧ ∀ x, x ∈ RankedRuns.values s ↔
        (a.natural = true → 0 ≤ x) ∧ ∀ d, (off+i,d) ∈ ds → d.allows x := by
  induction args generalizing off box with
  | nil => cases h; simp [Sorted]
  | cons a args ih =>
    simp [fields,guard,Option.bind_eq_some_iff] at h
    obtain ⟨⟨orig,pin⟩,s,field,bs,tail,rfl⟩ := h
    obtain ⟨normal,ok⟩ := collect_ok field
    obtain ⟨rest,len,atIndex⟩ := ih tail
    refine ⟨List.forall_mem_cons.mpr ⟨normal,rest⟩,by simp [len],?_⟩
    intro i b hit
    cases i with
    | zero =>
      cases hit
      exact ⟨orig,pin,s,rfl,fun x => (ok x).trans (constraints_iff ..)⟩
    | succ i =>
      rw [show off+i.succ=off+1+i by omega]
      exact atIndex i b hit

private theorem pointwise (as : Box) (row : Key) :
    row ∈ keys as ↔ as.length = row.length ∧
      ∀ (i : Nat) a x, as[i]? = some a → row[i]? = some x → x ∈ RankedRuns.values a := by
  induction as generalizing row with
  | nil => cases row <;> simp [keys]
  | cons a as ih =>
    cases row with
    | nil => simp [keys]
    | cons x xs =>
      simp only [keys,List.mem_flatMap,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨_,mem,_,inTail,rfl,rfl⟩
        obtain ⟨len,ok⟩ := (ih _).mp inTail
        refine ⟨len,?_⟩
        intro i s y hit atY
        cases i with
        | zero => cases hit; cases atY; exact mem
        | succ i => exact ok i s y hit atY
      · rintro ⟨len,ok⟩
        exact ⟨x,ok 0 _ _ rfl rfl,xs,(ih xs).mpr ⟨len,fun i => ok (i+1)⟩,rfl,rfl⟩

-- Only direct, independent query fields and unary primitive comparisons
-- are accepted. Unbounded or coupled fields leave the plan unresolved.
def compile (q : Query) : Option Box := do
  let ds ← q.atoms.toList.mapM rule
  guard (ds.all fun d => d.1 < q.args.size)
  fields ds 0 q.args.toList

theorem compile_ok {q box} (built : compile q = some box) :
    Sorted box ∧ box.length = q.args.size ∧
      ∀ row, row ∈ keys box ↔ Statement q row.toArray := by
  simp [compile,guard,Option.bind_eq_some_iff,List.all_eq_true] at built
  obtain ⟨ds,atoms,scope,made⟩ := built
  obtain ⟨order,len,lookup⟩ := fields_ok made
  simp only [Array.length_toList,Array.getElem?_toList,Nat.zero_add] at len lookup
  refine ⟨order,len,fun row => ?_⟩
  have rules : (∀ t ∈ q.atoms, t.holds row.toArray) ↔
      ∀ i d, (i,d) ∈ ds → d.allows (row.toArray[i]?.getD 0) := by
    simpa only [Array.mem_toList_iff] using rules_ok atoms row.toArray
  rw [pointwise,Statement,rules]
  constructor
  · rintro ⟨size,valid⟩
    have eq : q.args.size = row.toArray.size := by simp [← len,size]
    refine ⟨eq,?_,?_⟩
    · intro pair mem
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
      rw [Array.getElem_zip]
      have lt : i < q.args.size := by simp at hi; omega
      have inside : i < row.length := by omega
      obtain ⟨orig,pin,s,field,ok⟩ := lookup i _ (Array.getElem?_eq_getElem lt)
      have good := (ok _).mp (valid i s _ field (List.getElem?_eq_getElem inside))
      exact ⟨by simpa using good.1,by simp [orig,inside],.inl pin⟩
    · intro i d mem
      have lt : i < q.args.size := scope _ _ mem
      have inside : i < row.length := by omega
      obtain ⟨_,_,s,field,ok⟩ := lookup i _ (Array.getElem?_eq_getElem lt)
      have good := (ok _).mp (valid i s _ field (List.getElem?_eq_getElem inside))
      simpa [inside] using good.2 d mem
  · rintro ⟨size,bound,good⟩
    simp only [List.size_toArray] at size
    refine ⟨len.trans size,?_⟩
    intro i s x field hit
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    have lt : i < q.args.size := by omega
    obtain ⟨_,_,t,other,ok⟩ := lookup i _ (Array.getElem?_eq_getElem lt)
    cases Option.some.inj (field.symm.trans other)
    apply (ok _).mpr
    have zip : (q.args[i],row.toArray[i]) ∈ q.args.zip row.toArray :=
      Array.mem_of_getElem (i:=i) (h:=by simp; omega) Array.getElem_zip
    exact ⟨by simpa using (bound _ zip).1,fun d hd => by simpa [inside] using good i d hd⟩

-- Each public rank is the same rank a full census gives to that key.
-- Hiding a nonempty suffix consumes no rank digits. A successful draw
-- also recovers a concrete completion by selecting private rank zero.
theorem source_rank {q pub hidden}
    (built : compile q = some (pub ++ hidden)) (live : 0 < width hidden)
    {table : List Key} (sort : table.Pairwise (· < ·))
    (support : ∀ key, key ∈ table ↔
      ∃ row : Key, Statement q row.toArray ∧ row.take pub.length = key) :
    table.length = width pub ∧ ∀ i, select pub i = table[i]? := by
  obtain ⟨normal,_,exactRows⟩ := compile_ok built
  refine canonical (List.forall_mem_append.mp normal).1 live sort ?_
  intro key
  simp only [support,exactRows]

theorem source_witness {q pub hidden i}
    (built : compile q = some (pub ++ hidden)) (live : 0 < width hidden)
    (inside : i < width pub) :
    ∃ x y, select pub i = some x ∧ select hidden 0 = some y ∧
      Statement q (x ++ y).toArray := by
  obtain ⟨order,_,exactRows⟩ := compile_ok built
  obtain ⟨x,y,l,r,mem⟩ := witness (pub:=pub) (hidden:=hidden) order inside live
  exact ⟨x,y,l,r,(exactRows _).mp mem⟩

-- The final coordinate is too large to enumerate. It cannot change
-- any of the sixteen public ranks. A repeated exclusion costs one hole.
#guard Id.run do
  let some q := parse ("p : int -> nat -> nat -> type = x y h => " ++
    "lt -6 x & lt x -1 & lt y 5 & ne y 2 & ne y 2 & " ++
    "lt h 1000000000000000000000000000. %query p _ _ _.") | return false
  let some [x,y,h] := compile q | return false
  return width [x,y] == 16 && select [x,y] 0 == some [-5,0] &&
    select [x,y] 15 == some [-2,4] && (select [x,y] 16).isNone &&
    select [h] 0 == some [0]

#guard Id.run do
  let some q := parse "p : nat -> nat -> type = x y => lt x y & lt y 5. %query p _ _." | return false
  return (compile q).isNone

#print axioms compile_ok
#print axioms source_rank
#print axioms source_witness

def census (p : AnswerSupport.Projection) :=
  (p.keys.filter p.accepts).mergeSort (fun x y => decide (x ≤ y))

theorem census_order {q mask p} (checked : AnswerSupport.visible q mask = some p) :
    (census p).Pairwise (· < ·) := by
  have nd : (census p).Nodup :=
    (List.mergeSort_perm ..).symm.nodup
      (List.Pairwise.filter _ (AnswerSupport.visible_exact checked).1)
  have order : (census p).Pairwise (· ≤ ·) := by
    apply (List.sorted_mergeSort (le:=fun x y : Key => decide (x ≤ y)) ?_ ?_ _).imp
    · exact fun h => of_decide_eq_true h
    · simp only [decide_eq_true_eq]
      exact fun _ _ _ => List.le_trans
    · simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact List.le_total
  exact (order.and nd).imp (fun h => Std.lt_of_le_of_ne h.1 h.2)

-- Compare the actual independent enumerator whenever its full product
-- fits. The selector itself needs no bound on the number of private rows.
theorem census_rank {q pub hidden p}
    (built : compile q = some (pub ++ hidden)) (live : 0 < width hidden)
    (checked : AnswerSupport.visible q (AnswerSupport.prefixMask pub.length hidden.length) = some p) :
    (census p).length = width pub ∧ ∀ i, select pub i = (census p)[i]? := by
  apply source_rank built live (census_order checked)
  intro x
  simp only [census,List.mem_mergeSort,(AnswerSupport.visible_exact checked).2,
    AnswerSupport.select_prefix,true_and]

#print axioms census_rank

-- Empty private support gives no public key, even if the public
-- coordinates alone form a nonempty product.
theorem no_completion {q pub hidden}
    (built : compile q = some (pub ++ hidden)) (empty : width hidden = 0) :
    ¬ ∃ row : Key, Statement q row.toArray := by
  rintro ⟨row,stmt⟩
  obtain ⟨_,_,ys,mem,_⟩ := append_iff.mp (((compile_ok built).2.2 row).mpr stmt)
  rw [← length,List.length_eq_zero_iff] at empty
  simp [empty] at mem

#guard Id.run do
  let some q := parse ("p : int -> nat -> nat -> type = x y h => " ++
    "lt -5 x & lt x 2 & lt y 5 & ne y 2 & lt h 4. %query p _ _ _.") | return false
  let some [x,y,h] := compile q | return false
  let some table := AnswerSupport.visible q [true,true,false] | return false
  return width [h] == 4 && (census table).length == width [x,y] &&
    (List.range 25).all (fun i => select [x,y] i == (census table)[i]?)

#print axioms no_completion

-- The saturated public spine may contain pins and multiple occurrences
-- of a heap coordinate. Retain the first occurrence of each free slot,
-- irrespective of its numerical address. A slot fixed by matching is
-- a pin at every occurrence. The scalar domains are already combined.
-- More generally several slots can depend bijectively on a common
-- coordinate. Keep the actual first slot, even if it reverses the axis.
def pivots (axis : Nat → Nat) (seen : List Nat) : List Arg → List Nat
  | [] => []
  | a::as => if a.value.isSome || axis a.origin ∈ seen then pivots axis seen as
    else a.origin :: pivots axis (axis a.origin::seen) as

def coordinates := pivots id

def display (spine : List Arg) (heap : Nat → Int) : Key :=
  spine.map fun a => a.value.getD (heap a.origin)

theorem fresh_axes (axis seen spine) :
    ((pivots axis seen spine).map axis).Nodup ∧
      ∀ i ∈ (pivots axis seen spine).map axis, i ∉ seen := by
  induction spine generalizing seen with
  | nil => simp [pivots]
  | cons a as ih =>
    rw [pivots]
    split
    · exact ih seen
    · rename_i skip
      obtain ⟨distinct,unused⟩ := ih (axis a.origin::seen)
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at skip
      simp only [List.mem_cons,not_or] at unused
      rw [List.map_cons]
      refine ⟨List.nodup_cons.mpr ⟨fun mem => (unused _ mem).1 rfl,distinct⟩,?_⟩
      intro i h
      rcases List.mem_cons.mp h with rfl | mem
      · exact skip.2
      · exact (unused i mem).2

private theorem fresh (seen spine) :
    (coordinates seen spine).Nodup ∧ ∀ i ∈ coordinates seen spine, i ∉ seen := by
  simpa [coordinates] using fresh_axes id seen spine

-- Only the first visible occurrence must distinguish values of an
-- axis. Later occurrences can be noninjective functions of that value.
theorem pivot_lt (axis : Nat → Nat) (spine : List Arg) (x y : Nat → Int)
    (same : Nat → Prop) (shared : ∀ i, same (axis i) → x i = y i)
    (detect : ∀ i ∈ pivots axis [] spine, x i = y i → same (axis i)) :
    display spine x < display spine y ↔
      (pivots axis [] spine).map x < (pivots axis [] spine).map y := by
  suffices ∀ seen, (∀ i ∈ seen, same i) →
      (∀ i ∈ pivots axis seen spine, x i = y i → same (axis i)) →
      (display spine x < display spine y ↔
        (pivots axis seen spine).map x < (pivots axis seen spine).map y) from
    this [] (by simp) detect
  clear detect
  induction spine with
  | nil => simp [display,pivots]
  | cons a as ih =>
    intro seen agree detects
    rw [pivots] at detects ⊢
    change a.value.getD (x a.origin) :: display as x <
      a.value.getD (y a.origin) :: display as y ↔ _
    cases pin : a.value with
    | some v =>
      simp [pin] at detects
      simp [ih seen agree detects]
    | none =>
      by_cases h : axis a.origin ∈ seen
      · simp [pin,h] at detects
        simp [h,shared _ (agree _ h),ih seen agree detects]
      · simp [pin,h] at detects
        simp only [h,decide_false,Bool.false_or,Option.isSome_none,
          Bool.false_eq_true,if_false,List.map_cons,Option.getD_none,List.cons_lt_cons_iff]
        have tail (eq : x a.origin = y a.origin) :=
          ih (axis a.origin::seen) (List.forall_mem_cons.mpr ⟨detects.1 eq,agree⟩) detects.2
        exact or_congr_right (and_congr_right tail)

theorem display_lt (spine : List Arg) (x y : Nat → Int) :
    display spine x < display spine y ↔
      (coordinates [] spine).map x < (coordinates [] spine).map y :=
  pivot_lt id spine x y (fun i => x i = y i) (fun _ h => h) (fun _ _ h => h)

-- The default is outside the assigned slots. fill_ok proves that every
-- read of an assigned slot returns its corresponding digit.
def fill : List Nat → Key → Nat → Int
  | i::is, x::xs, j => if i = j then x else fill is xs j
  | _, _, _ => 0

theorem fill_ok {is : List Nat} {xs : Key} (nd : is.Nodup)
    (length : xs.length = is.length) : is.map (fill is xs) = xs := by
  induction is generalizing xs with
  | nil => simp at length; simp [length]
  | cons i is ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,fill,if_pos rfl, List.cons.injEq]
      refine ⟨rfl, ?_⟩
      apply Eq.trans _ (ih rest (by simpa using length))
      apply List.map_congr_left
      intro j mem
      have ne : i ≠ j := fun eq => absent (eq ▸ mem)
      simp [fill,ne]

def expand (spine : List Arg) (xs : Key) : Key :=
  display spine (fill (coordinates [] spine) xs)

theorem expand_display (spine : List Arg) (heap : Nat → Int) :
    expand spine ((coordinates [] spine).map heap) = display spine heap := by
  unfold expand
  apply List.le_antisymm <;> rw [← List.not_lt,display_lt,fill_ok (fresh ..).1 (by simp)]
    <;> exact List.lt_irrefl _

-- Compare every rank with a sorted table of original tuples, including
-- all repeated positions and intervening pins. The statement restricts
-- the representative values followed by any private completion.
theorem original_rank {q pub hidden spine}
    (built : compile q = some (pub ++ hidden)) (live : 0 < width hidden)
    (size : (coordinates [] spine).length = pub.length)
    {table : List Key} (sort : table.Pairwise (· < ·))
    (support : ∀ key, key ∈ table ↔ ∃ (heap : Nat → Int) (row : Key),
      Statement q row.toArray ∧ row.take pub.length = (coordinates [] spine).map heap ∧
      display spine heap = key) :
    table.length = width pub ∧
      ∀ i, (select pub i).map (expand spine) = table[i]? := by
  obtain ⟨normal,_,ok⟩ := compile_ok built
  have sorted := (List.forall_mem_append.mp normal).1
  have write {xs} (mem : xs ∈ keys pub) :=
    fill_ok (fresh [] spine).1 ((shape mem).trans size.symm)
  have increasing : ((keys pub).map (expand spine)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    apply (ordered sorted).imp_of_mem
    intro xs ys x y lt
    rwa [expand,expand,display_lt,write x,write y]
  have eq : table = (keys pub).map (expand spine) := by
    apply same_sorted sort increasing
    intro key
    rw [support,List.mem_map]
    constructor
    · rintro ⟨heap,row,good,eq,rfl⟩
      exact ⟨_,(visible live _).mpr ⟨row,(ok _).mpr good,eq⟩,expand_display ..⟩
    · rintro ⟨xs,mem,rfl⟩
      obtain ⟨row,covered,same⟩ := (visible live _).mp mem
      exact ⟨fill _ xs,row,(ok _).mp covered,same.trans (write mem).symm,rfl⟩
  subst table
  simp [select_eq sorted,length]

#print axioms display_lt
#print axioms expand_display
#print axioms original_rank

#guard Id.run do
  let spine : List Arg := [⟨true,none,9⟩,⟨true,none,0⟩,⟨true,none,0⟩,
    ⟨true,some 2,5⟩,⟨true,none,9⟩,⟨true,none,0⟩]
  let pub : Box := [[⟨0,2⟩],[⟨0,0⟩,⟨3,3⟩]]
  return coordinates [] spine == [9,0] && (List.range 6).all fun i =>
    let a := Int.ofNat (i / 2)
    let x := Int.ofNat (3 * (i % 2))
    (select pub i).map (expand spine) == some [a,x,x,2,a,x]

-- Hide every pin and every repeat after the first visible occurrence.
-- An earlier hidden occurrence does not consume a public rank digit.
def firstMask (seen : List Nat) : List Bool → List Arg → List Bool
  | [], _ | _, [] => []
  | false::bs, _::as => false :: firstMask seen bs as
  | true::bs, a::as => if a.value.isSome || a.origin ∈ seen then
      false :: firstMask seen bs as
    else true :: firstMask (a.origin::seen) bs as

private theorem selected (seen bs args heap) :
    AnswerSupport.select bs (display args heap) =
      display (AnswerSupport.select bs args) heap ∧
    AnswerSupport.select (firstMask seen bs args) (display args heap) =
      (coordinates seen (AnswerSupport.select bs args)).map heap := by
  induction args generalizing bs seen with
  | nil => simp [display,AnswerSupport.select,coordinates,pivots]
  | cons a as ih =>
    have yes {α : Type} (x : α) xs ms :
        AnswerSupport.select (true::ms) (x::xs) = x :: AnswerSupport.select ms xs :=
      by simp [AnswerSupport.select]
    have no {α : Type} (x : α) xs ms :
        AnswerSupport.select (false::ms) (x::xs) = AnswerSupport.select ms xs :=
      by simp [AnswerSupport.select]
    have emit : display (a::as) heap = a.value.getD (heap a.origin) :: display as heap := rfl
    cases bs with
    | nil => simp [AnswerSupport.select,display,firstMask,coordinates,pivots]
    | cons b bs =>
      cases b
      · rw [emit,no,no,firstMask,no]
        exact ih seen bs
      · rw [emit,yes,yes,firstMask,coordinates,pivots,id_eq]
        constructor
        · exact congrArg (_ :: ·) (ih seen bs).1
        · split
          · rw [no]; exact (ih seen bs).2
          · rw [yes,List.map_cons]
            rename_i h
            simp at h
            simp [← show coordinates = pivots id from rfl,h.1,(ih (a.origin::seen) bs).2]

private theorem original {q row} (ok : Statement q row.toArray) :
    ∃ heap, row = display q.args.toList heap := by
  refine ⟨fun i => row[i]?.getD 0,List.ext_getElem (by simp [display,ok.1]) ?_⟩
  intro i h _
  have lt : i < q.args.size := by simpa [ok.1] using h
  have pair : (q.args[i],row.toArray[i]) ∈ q.args.zip row.toArray :=
    Array.mem_of_getElem (i:=i) (h:=by simp; omega) Array.getElem_zip
  obtain ⟨_,base,pin⟩ := ok.2.1 _ pair
  dsimp at base pin
  simp only [List.getElem?_toArray] at base
  rcases pin with free | fixed
  · simp [display,free,base]
  · simp [display,fixed]

-- The two executable projections come from exactly the same source.
-- Their sorted censuses agree pointwise after reinserting all original
-- occurrences. This law also holds for coupled, nonrectangular supports.
theorem original_census {q mask p c}
    (full : AnswerSupport.visible q mask = some p)
    (compact : AnswerSupport.visible q (firstMask [] mask q.args.toList) = some c) :
    census p = (census c).map (expand (AnswerSupport.select mask q.args.toList)) := by
  let spine := AnswerSupport.select mask q.args.toList
  have pair {row} (ok : Statement q row.toArray) :
      ∃ heap, AnswerSupport.select mask row = display spine heap ∧
        AnswerSupport.select (firstMask [] mask q.args.toList) row =
          (coordinates [] spine).map heap := by
    obtain ⟨heap,rfl⟩ := original ok
    exact ⟨heap,selected ..⟩
  have mem {a m} (valid : AnswerSupport.visible q m = some a) (xs) :
      xs ∈ census a ↔ ∃ row, Statement q row.toArray ∧ AnswerSupport.select m row = xs := by
    simp only [census,List.mem_mergeSort,(AnswerSupport.visible_exact valid).2,true_and]
  have digits {xs} (h : xs ∈ census c) :
      ∃ heap, xs = (coordinates [] spine).map heap := by
    obtain ⟨row,ok,rfl⟩ := (mem compact _).mp h
    obtain ⟨heap,_,eq⟩ := pair ok
    exact ⟨heap,eq⟩
  apply same_sorted (census_order full)
  · rw [List.pairwise_map]
    apply (census_order compact).imp_of_mem
    intro x y hx hy lt
    obtain ⟨a,rfl⟩ := digits hx
    obtain ⟨b,rfl⟩ := digits hy
    rwa [expand_display,expand_display,display_lt]
  · intro key
    rw [mem full,List.mem_map]
    constructor
    · rintro ⟨row,ok,rfl⟩
      obtain ⟨heap,shown,eq⟩ := pair ok
      exact ⟨_,(mem compact _).mpr ⟨row,ok,eq⟩,(expand_display ..).trans shown.symm⟩
    · rintro ⟨xs,h,rfl⟩
      obtain ⟨row,ok,rfl⟩ := (mem compact _).mp h
      obtain ⟨heap,shown,eq⟩ := pair ok
      exact ⟨row,ok,by rw [eq,expand_display]; exact shown⟩

#print axioms original_census

#guard Id.run do
  let some q := parse ("p : int -> int -> nat -> int -> int -> type = x y f z t => " ++
    "lt -2 x & lt y 2 & lt f 5 & lt -3 z & lt z 3 & lt x z. %query p X X 2 _ X.")
    | return false
  let shown := [false,true,true,true,true]
  let kept := firstMask [] shown q.args.toList
  let some p := AnswerSupport.visible q shown | return false
  let some c := AnswerSupport.visible q kept | return false
  return kept == [false,true,false,true,false] && (census p).length == 6 &&
    census p == (census c).map (expand (AnswerSupport.select shown q.args.toList))

end No.Rectangle
