import RankedRuns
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

private theorem same_sorted {xs ys : List Key}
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

-- Removing an isolated value splits only the run containing it.
-- Normalization drops empty fragments and ignores repeated exclusions.
private def cut (x : Int) (s : Span) : List Span :=
  [⟨s.low,min (x-1) s.high⟩,⟨max (x+1) s.low,s.high⟩]

private def remaining (holes : List Int) (span : Span) : Axis :=
  holes.foldr (fun x runs => RankedRuns.merge (runs.flatMap (cut x))) (RankedRuns.merge [span])

private theorem remaining_ok (holes span) : RankedRuns.Normal (remaining holes span) := by
  cases holes <;> apply RankedRuns.normal

private theorem remaining_mem (holes span x) :
    x ∈ RankedRuns.values (remaining holes span) ↔ span.has x ∧ x ∉ holes := by
  induction holes with
  | nil => simp [remaining,RankedRuns.mem]
  | cons n holes ih =>
    change x ∈ RankedRuns.values (RankedRuns.merge ((remaining holes span).flatMap (cut n))) ↔ _
    rw [RankedRuns.mem, List.mem_cons]
    rw [RankedRuns.mem_values] at ih
    simp only [List.mem_flatMap,cut,List.mem_cons,List.not_mem_nil,or_false]
    unfold Span.has at *
    constructor
    · rintro ⟨t,⟨s,mem,rfl|rfl⟩,hs⟩ <;> dsimp at hs <;>
        exact ⟨(ih.mp ⟨s,mem,by omega⟩).1,by have := (ih.mp ⟨s,mem,by omega⟩).2; grind⟩
    · rintro ⟨inside,out⟩
      obtain ⟨s,mem,low,high⟩ := ih.mpr ⟨inside,fun m => out (.inr m)⟩
      by_cases h : x < n
      · exact ⟨_,⟨s,mem,.inl rfl⟩,by dsimp; omega⟩
      · exact ⟨_,⟨s,mem,.inr rfl⟩,by dsimp; omega⟩

private def collect (ds : List Domain) : Option Axis := do
  let l ← (ds.filterMap Domain.low).max?
  let h ← (ds.filterMap Domain.high).min?
  return remaining (ds.flatMap Domain.excluded) ⟨l,h⟩

private theorem collect_ok {ds runs} (h : collect ds = some runs) :
    RankedRuns.Normal runs ∧
      ∀ x, x ∈ RankedRuns.values runs ↔ ∀ d ∈ ds, d.allows x := by
  simp [collect,Option.bind_eq_some_iff] at h
  obtain ⟨lo,a,hi,b,rfl⟩ := h
  haveI : Std.LawfulOrderSup Int := ⟨by intros; omega⟩
  haveI : Std.LawfulOrderInf Int := ⟨by intros; omega⟩
  refine ⟨remaining_ok ..,fun x => ?_⟩
  rw [remaining_mem,Span.has]
  dsimp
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

def prefixMask (n m : Nat) := List.replicate n true ++ List.replicate m false

private theorem select_prefix (n m) (xs : Key) : AnswerSupport.select (prefixMask n m) xs = xs.take n := by
  induction n generalizing xs with
  | zero =>
    induction m generalizing xs with
    | zero => simp [AnswerSupport.select,prefixMask]
    | succ m ih =>
      cases xs <;> simp [AnswerSupport.select,prefixMask,List.replicate_succ] at * <;> simp_all
  | succ n ih =>
    cases xs <;> simp [AnswerSupport.select,prefixMask,List.replicate_succ] at * <;> simp_all

def census (p : AnswerSupport.Projection) :=
  (p.keys.filter p.accepts).mergeSort (fun x y => decide (x ≤ y))

-- Compare the actual independent enumerator whenever its full product
-- fits. The selector itself needs no bound on the number of private rows.
theorem census_rank {q pub hidden p}
    (built : compile q = some (pub ++ hidden)) (live : 0 < width hidden)
    (checked : AnswerSupport.visible q (prefixMask pub.length hidden.length) = some p) :
    (census p).length = width pub ∧ ∀ i, select pub i = (census p)[i]? := by
  obtain ⟨distinct,support⟩ := AnswerSupport.visible_exact checked
  apply source_rank built live
  · have nd : (census p).Nodup :=
      (List.mergeSort_perm ..).symm.nodup (List.Pairwise.filter _ distinct)
    have order : (census p).Pairwise (· ≤ ·) := by
      apply (List.sorted_mergeSort (le:=fun x y : Key => decide (x ≤ y)) ?_ ?_ _).imp
      · exact fun h => of_decide_eq_true h
      · simp only [decide_eq_true_eq]
        exact fun _ _ _ => List.le_trans
      · simp only [Bool.or_eq_true,decide_eq_true_eq]
        exact List.le_total
    exact (order.and nd).imp (fun h => Std.lt_of_le_of_ne h.1 h.2)
  · intro x
    simp only [census,List.mem_mergeSort,support,select_prefix,true_and]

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
end No.Rectangle
