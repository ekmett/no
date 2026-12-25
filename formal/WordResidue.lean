import WordRoots

/- A product with one fixed nonzero factor permits only a single
   congruence class at its output. Scan that class until a second
   solution or the upper endpoint, retaining the original coordinates. -/
namespace No.WordPool.Residue
open SharedCalc.Pooled Centered Product AffineView

-- The first two visits can settle the question without an index.
-- Building it on demand, keep one key per adjacent run. Repetitions
-- in different runs collapse in the table.
private def heads (prior : Option Word) : List Word → List Word
  | [] => []
  | w::ws =>
    let rest := heads (some w) ws
    if prior = some w then rest else w::rest

private theorem heads_mem (x : Word) (ws : List Word) (prior : Option Word) :
    (prior = some x ∨ x ∈ heads prior ws) ↔ (prior = some x ∨ x ∈ ws) := by
  induction ws generalizing prior with
  | nil => simp [heads]
  | cons w ws ih =>
    have next := ih (some w)
    simp only [heads,List.mem_cons]
    split <;> grind

inductive Index
  | plain (ws : List Word) (left : Nat)
  | indexed (table : Std.HashSet Word)

def Index.probe (x : Word) : Index → Bool × Index
  | .plain ws (k+1) => (ws.contains x,.plain ws k)
  | .plain ws 0 =>
    let m := Std.HashSet.ofList (heads none ws)
    (m.contains x,.indexed m)
  | .indexed m => (m.contains x,.indexed m)

def Index.Covers (ws : List Word) : Index → Prop
  | .plain xs _ => xs = ws
  | .indexed m => ∀ x, x ∈ m ↔ x ∈ ws

theorem Index.probe_ok {ws : List Word} {u : Index} (ok : u.Covers ws) (x : Word) :
    ((u.probe x).1 = true ↔ x ∈ ws) ∧ (u.probe x).2.Covers ws := by
  cases u with
  | indexed m => exact ⟨Std.HashSet.contains_iff_mem.trans (ok x),ok⟩
  | plain xs k =>
    change xs = ws at ok
    subst xs
    cases k with
    | succ k => exact ⟨List.contains_iff_mem,rfl⟩
    | zero =>
      have h (w : Word) : w ∈ Std.HashSet.ofList (heads none ws) ↔ w ∈ ws := by
        simpa [Std.HashSet.mem_ofList] using heads_mem w ws none
      exact ⟨Std.HashSet.contains_iff_mem.trans (h x),h⟩

inductive Outcome
  | missing
  | zero
  | empty
  | unique (w : Word)
  | multiple

-- Distinguish the two deferrals before projecting to the Rust result.
def Outcome.result : Outcome → Except Unit (Option Word)
  | .empty => .error ()
  | .unique w => .ok (some w)
  | .missing | .zero | .multiple => .ok none

def Classification (s : Store) (p : Int → Prop) : Outcome → Prop
  | .empty => ∀ y, ¬ p y
  | .unique w => ∃ x, Live s w x ∧ ∀ y, p y ↔ y = x
  | .multiple => ∃ x y, x < y ∧ p x ∧ p y
  | _ => False

private def pending (holes : List Int) (start : Int) (found : Option Int) :=
  ((Std.HashSet.ofList holes).toList.filter (fun x => start ≤ x)).length +
    if found.isSome then 1 else 2

private theorem filtered (xs : List Int) (x y : Int) (lt : x < y) :
    (xs.filter fun z => y ≤ z).length + (if x ∈ xs then 1 else 0) ≤
    (xs.filter fun z => x ≤ z).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons,decide_eq_true_eq,List.mem_cons]
    split <;> split <;> grind

private def survives (start stop step : Int) (holes : List Int) (prior : Option Int) (x : Int) :=
  x ∈ prior ∨ x ≤ stop ∧ x ∉ holes ∧ ∃ i : Nat, x = start + step*i

private theorem shifted (a k x : Int) :
    (∃ i : Nat, x = a + k*i) ↔ x = a ∨ ∃ i : Nat, x = a+k + k*i := by
  constructor
  · rintro ⟨_|i,rfl⟩
    · simp
    · exact Or.inr ⟨i,by simp [Int.mul_add];omega⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨0,by simp⟩
    · exact ⟨i+1,by simp [Int.mul_add];omega⟩

def advance {α} (blocked : Bool) (x : α) (old : Option α) :=
  if blocked then old else some x

private theorem step {start stop step : Int} {holes : List Int} {prior : Option Int}
    (pos : 0 < step) (within : start ≤ stop) (earlier : ∀ x ∈ prior, x < start)
    (moveOn : ¬(start ∉ holes ∧ prior.isSome = true)) :
    let kept := advance (decide (start ∈ holes)) start prior
    pending holes (start+step) kept < pending holes start prior ∧
    (∀ x ∈ kept, x < start+step) ∧
    survives start stop step holes prior = survives (start+step) stop step holes kept := by
  have smaller := filtered (Std.HashSet.ofList holes).toList start (start+step) (by omega)
  simp only [Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem] at smaller
  by_cases hit : start ∈ holes
  · simp only [hit,if_true] at smaller
    simp only [advance,hit,decide_true,if_true]
    refine ⟨by unfold pending;omega,fun x old => Int.lt_trans (earlier x old) (by omega),?_⟩
    funext x
    apply propext
    rw [survives,survives,shifted]
    grind
  · have empty : prior = none := by simpa [hit] using moveOn
    subst prior
    simp only [hit,if_false] at smaller
    simp only [advance,hit,decide_false,Bool.false_eq_true,if_false]
    refine ⟨by simp [pending];omega,by simp [Option.mem_def];omega,?_⟩
    funext x
    apply propext
    rw [survives,survives,shifted]
    simp only [Option.mem_def,Option.some.injEq]
    grind

private def finish : Option Word → Outcome
  | none => .empty
  | some w => .unique w

variable {s t : Store} {h : Hash} {u : Index} {holes : List Int} {ws : List Word}
  {start stop stride : Int} {a b k : Word} {prior : Option Int} {old : Option Word}

private theorem closed (passed : stop < start) (pos : 0 < stride)
    (seen : Product.Reads s old prior) :
    Classification s (survives start stop stride holes prior) (finish old) := by
  have same : survives start stop stride holes prior = (· ∈ prior) := by
    funext x
    apply propext
    rw [survives]
    refine or_iff_left ?_
    rintro ⟨_,_,i,rfl⟩
    have nz := Int.mul_nonneg (Int.le_of_lt pos) (Int.natCast_nonneg i)
    omega
  rw [same]
  cases old <;> cases prior <;> try contradiction
  · simp [Classification,finish]
  · exact ⟨_,seen,by simp [Option.mem_def,eq_comm]⟩

private theorem many (within : start ≤ stop) (earlier : ∀ x ∈ prior, x < start)
    (second : start ∉ holes ∧ prior.isSome = true) :
    Classification s (survives start stop stride holes prior) .multiple := by
  obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp second.2
  exact ⟨x,start,earlier x eq,Or.inl eq,Or.inr ⟨within,second.1,0,by simp⟩⟩

def scan (h : Hash) (stop stride : Word) :
    Nat → Store → Index → Word → Option Word → Option (Outcome × Store × Nat)
  | 0,_,_,_,_ => none
  | fuel+1,s,index,x,old => do
    let (blocked,next) := index.probe x
    if !blocked && old.isSome then return (.multiple,s,1)
    let kept := advance blocked x old
    let (y,t) ← operation h s .add x stride
    if ← Arithmetic.lessSigned t stop y then return (finish kept,t,1)
    let (answer,last,n) ← scan h stop stride fuel t next y kept
    return (answer,last,n+1)

private theorem scan_ok (fuel : Nat) (live : History h s)
    (enough : pending holes start prior ≤ fuel) (room : s.values.size + pending holes start prior ≤ radix)
    (index : u.Covers ws) (excluded : Aligned s ws holes) (seen : Product.Reads s old prior)
    (current : Live s a start) (endpoint : Live s b stop) (period : Live s k stride)
    (pos : 0 < stride) (within : start ≤ stop) (earlier : ∀ x ∈ prior, x < start) :
    ∃ answer t n, scan h b k fuel s u a old = some (answer,t,n) ∧
      Growth h s t n ∧ n ≤ pending holes start prior ∧
      Classification t (survives start stop stride holes prior) answer := by
  induction fuel generalizing s u start a old prior with
  | zero => unfold pending at enough;split at enough <;> omega
  | succ fuel ih =>
    obtain ⟨probe,rest⟩ := Index.probe_ok index a
    have blocked : (u.probe a).1 = decide (start ∈ holes) :=
      Bool.eq_iff_iff.mpr (probe.trans ((excluded.member live current).trans (by simp)))
    have present : old.isSome = prior.isSome := by
      cases old <;> cases prior <;> first | contradiction | rfl
    have stopNow : (!((u.probe a).1) && old.isSome) = true ↔
        start ∉ holes ∧ prior.isSome = true := by simp [blocked,present]
    rw [scan]
    by_cases done : start ∉ holes ∧ prior.isSome = true
    · exact ⟨.multiple,s,1,by simp [stopNow.mpr done],Growth.refl live _,
        by unfold pending;split <;> omega,many within earlier done⟩
    have again := mt stopNow.mp done
    obtain ⟨progress,before,eq⟩ := step pos within earlier done
    let found := advance (decide (start ∈ holes)) start prior
    change pending holes (start+stride) found < _ at progress
    let next := advance (u.probe a).1 a old
    have kept : Product.Reads s next found := by
      simp only [next,found,blocked,advance]
      split
      · exact seen
      · exact current
    obtain ⟨y,v,add,held,grow⟩ := applied live (by omega) .add current period
    have after : Live v y (start+stride) := held
    have kept' := kept.kept grow.same
    have upper := endpoint.kept grow.same
    have test := Centered.less grow.live upper after
    rw [eq]
    by_cases over : stop < start+stride
    · exact ⟨finish next,v,1,by simp [again,add,test,over,next],grow,by omega,
        closed over pos kept'⟩
    have cap := grow.limit
    obtain ⟨answer,t,n,call,more,bound,valid⟩ :=
      ih grow.live (by omega) (by omega) rest (fun i => (excluded i).kept grow.same) kept'
        after upper (period.kept grow.same) (by omega) before
    refine ⟨answer,t,n+1,?_,by rw [Nat.add_comm];exact grow.compose more,by omega,valid⟩
    simp only [again,if_false,add,test,over,decide_false,Bool.false_eq_true,bind,Option.bind,pure]
    unfold next at call
    rw [call]

def period (h : Hash) (s : Store) (divisor : Word) : Option (Word × Store) := do
  let cell ← read s.values divisor false
  if Arithmetic.negative cell then operation h s .sub (single 0) divisor
  else return (divisor,s)

private theorem period_ok (live : History h s) (room : s.values.size < radix)
    (value : Live s k stride) :
    ∃ w t, period h s k = some (w,t) ∧ Live t w stride.natAbs ∧ Growth h s t 1 := by
  obtain ⟨z,readable,eq⟩ := value.2
  have meaning : z.value = stride := congrArg Prod.fst eq
  rw [period,readable]
  simp only [bind,Option.bind,Arithmetic.negative,decide_eq_true_eq]
  rw [AnswerKey.Cell.value] at meaning
  split
  · next neg =>
    rw [if_pos neg] at meaning
    obtain ⟨w,t,called,got,grow⟩ := applied live room .sub (literal s 0) value
    refine ⟨w,t,called,?_,grow⟩
    rw [show (stride.natAbs : Int) = -stride by omega]
    simpa [SignedText.Op.eval] using got
  · next pos =>
    rw [if_neg pos] at meaning
    rw [Int.natAbs_of_nonneg (show 0 ≤ stride by omega)]
    exact ⟨k,s,rfl,value,Growth.refl live _⟩

def run (h : Hash) (s : Store) (r : Region) (origin divisor : Word) :
    Option (Outcome × Store × Nat) := do
  let some lo := r.low | return (.missing,s,0)
  let some hi := r.high | return (.missing,s,0)
  let (shift,t) ← operation h s .sub origin lo
  let some (_,delta,p) := Arithmetic.divide Binary.wide h t shift divisor | return (.zero,t,0)
  let (first,q) ← operation h p .add lo delta
  if ← Arithmetic.lessSigned q hi first then return (.empty,q,0)
  let (step,v) ← period h q divisor
  scan h hi step (r.excluded.length+2) v (.plain r.excluded 2) first none

private theorem aligned_length (ex : Aligned s ws holes) : ws.length = holes.length := by
  have eq (i : Nat) : ws[i]? = none ↔ holes[i]? = none := by
    have p := ex i
    cases a : ws[i]? <;> cases b : holes[i]? <;> rw [a,b] at p <;> first | contradiction | simp
  have one := eq ws.length
  have two := eq holes.length
  simp at one two
  omega

private theorem initial (holes : List Int) (start : Int) :
    pending holes start none ≤ (Std.HashSet.ofList holes).size + 2 := by
  unfold pending
  have bound := List.length_filter_le (fun x => decide (start ≤ x)) (Std.HashSet.ofList holes).toList
  rw [Std.HashSet.length_toList] at bound
  exact Nat.add_le_add_right bound _

variable {lo hi origin factor : Int} {l r u0 : Word}

private theorem valid (nz : factor ≠ 0) (lo hi origin : Int) (holes : List Int) :
    survives (firstResidue factor origin lo) hi factor.natAbs holes none =
      fun x => (Domain.mk (some lo) (some hi) holes).allows x ∧ factor ∣ x-origin := by
  funext x
  apply propext
  simp only [survives,Domain.allows,← residue_iff nz,Option.mem_def,Option.some.injEq,
    forall_eq']
  grind

theorem bounded (live : History h s)
    (room : s.values.size + (Std.HashSet.ofList holes).size + 8 ≤ radix)
    (low : Live s l lo) (high : Live s r hi) (excluded : Aligned s ws holes)
    (base : Live s u0 origin) (value : Live s k factor) (nz : factor ≠ 0) :
    ∃ answer t n, run h s ⟨some l,some r,ws⟩ u0 k = some (answer,t,n) ∧
      Growth h s t (6+n) ∧ n ≤ (Std.HashSet.ofList holes).size + 2 ∧
      Classification t (fun x => (Domain.mk (some lo) (some hi) holes).allows x ∧
        factor ∣ x-origin) answer := by
  obtain ⟨shift,t,sub,diff,one⟩ := applied live (by omega) .sub base low
  have count := one.limit
  obtain ⟨quot,delta,p,div,_,residue,two⟩ :=
    divided one.live (by omega) diff (value.kept one.same) nz
  have interim := one.compose two
  have size := interim.limit
  obtain ⟨first,q,add,sum,three⟩ := applied two.live (by omega) .add (low.kept interim.same) residue
  have start : Live q first (firstResidue factor origin lo) := sum
  have pre := interim.compose three
  have cap := pre.limit
  have test := Centered.less three.live (high.kept pre.same) start
  rw [← valid nz lo hi origin holes]
  by_cases before : hi < firstResidue factor origin lo
  · have pos : 0 < (factor.natAbs : Int) := by omega
    have empty : Product.Reads q none none := trivial
    exact ⟨.empty,q,0,by simp [run,sub,div,add,test,before],
      ⟨pre.live,pre.same,pre.monotone,by omega,pre.rewind⟩,by omega,closed before pos empty⟩
  obtain ⟨step,v,call,periodic,four⟩ := period_ok three.live (by omega) (value.kept pre.same)
  have warm := pre.compose four
  have space := warm.limit
  have top := initial holes (firstResidue factor origin lo)
  have length := aligned_length excluded
  have enough : (Std.HashSet.ofList holes).size ≤ holes.length := Std.HashSet.size_ofList_le
  have index : (Index.plain ws 2).Covers ws := rfl
  have empty : Product.Reads v none none := trivial
  obtain ⟨answer,last,n,scanCall,more,visits,proof⟩ :=
    scan_ok (ws.length+2) warm.live (by omega) (by omega) index
      (fun i => (excluded i).kept warm.same) empty (start.kept four.same)
      (high.kept warm.same) periodic (by omega) (by omega) (by simp)
  exact ⟨answer,last,n,by simp [run,sub,div,add,test,before,call,scanCall],
    warm.compose more,Nat.le_trans visits top,proof⟩

theorem missing_bound (h : Hash) (s : Store) (r : Region) (origin divisor : Word)
    (absent : r.low = none ∨ r.high = none) :
    run h s r origin divisor = some (.missing,s,0) := by
  cases lt : r.low <;> cases rt : r.high <;> simp [run,lt,rt] at *

theorem zero_divisor (live : History h s) (room : s.values.size < radix)
    (low : Live s l lo) (high : Word) (excluded : List Word)
    (base : Live s u0 origin) (zero : Live s k 0) :
    ∃ t, run h s ⟨some l,some high,excluded⟩ u0 k = some (.zero,t,0) ∧ Growth h s t 1 := by
  obtain ⟨shift,t,sub,_,one⟩ := applied live room .sub base low
  have same : k = single 0 ↔ (0 : Int) = 0 := SharedCalc.Pooled.same live zero (literal s 0)
  exact ⟨t,by simp [run,sub,same.mpr rfl,Arithmetic.divide],one⟩

-- Projection::forced_product publishes the value of the original
-- output wire, even when its coordinate reflects the representative.
def publish (h : Hash) (s : Store) (reflected : Bool) (offset : Word) :
    Outcome → Option (Outcome × Store)
  | .unique w => do
    let (y,t) ← operation h s (if reflected then .sub else .add) offset w
    return (.unique y,t)
  | answer => some (answer,s)

private theorem publish_ok (live : History h s) (room : s.values.size < radix)
    {f : View} {w answer p} (offset : Live s w f.offset)
    (valid : Classification s p answer) :
    ∃ out t, publish h s f.reflected w answer = some (out,t) ∧ Growth h s t 1 ∧
      Classification t (p ∘ f.inverse.eval) out := by
  cases answer <;> try contradiction
  · exact ⟨.empty,s,rfl,Growth.refl live _,fun _ => valid _⟩
  · next candidate =>
    obtain ⟨x,point,sole⟩ := valid
    obtain ⟨y,t,called,held,more⟩ := applied live room
      (if f.reflected then .sub else .add) offset point
    have value : Live t y (f.eval x) := by
      cases flag : f.reflected <;> simpa [flag,SignedText.Op.eval,View.eval,Int.add_comm] using held
    exact ⟨.unique y,t,by simp [publish,called],more,_,value,fun z =>
      (sole _).trans (f.inv_eq z x)⟩
  · obtain ⟨x,y,lt,a,b⟩ := valid
    have diff : f.eval x ≠ f.eval y := by
      intro eq
      have same := congrArg f.inverse.eval eq
      simp at same
      omega
    refine ⟨.multiple,s,rfl,Growth.refl live _,?_⟩
    cases Int.lt_or_gt_of_ne diff with
    | inl order => exact ⟨_,_,order,by simp [a],by simp [b]⟩
    | inr order => exact ⟨_,_,order,by simp [b],by simp [a]⟩

def force (h : Hash) (s : Store) (r : Region) (reflected : Bool) (offset divisor : Word) := do
  let (origin,t) ← Product.origin h s reflected offset
  let (answer,q,n) ← run h t r origin divisor
  let (out,v) ← publish h q reflected offset answer
  return (out,v,n)

theorem forced_product (live : History h s)
    (room : s.values.size + (Std.HashSet.ofList holes).size + 11 ≤ radix)
    (low : Live s l lo) (high : Live s r hi) (excluded : Aligned s ws holes)
    {f : View} {w} (offset : Live s w f.offset) (value : Live s k factor) (nz : factor ≠ 0) :
    ∃ out t n, force h s ⟨some l,some r,ws⟩ f.reflected w k = some (out,t,n) ∧
      Growth h s t (9+n) ∧ n ≤ (Std.HashSet.ofList holes).size + 2 ∧
      Classification t (fun y => (Domain.mk (some lo) (some hi) holes).allows (f.inverse.eval y) ∧
        ∃ x, y = factor*x) out := by
  obtain ⟨u,p,init,held,first⟩ := Product.origin_ok live (by omega) offset
  have bound := first.limit
  obtain ⟨answer,q,n,called,second,length,ok⟩ := bounded first.live (by omega)
    (low.kept first.same) (high.kept first.same) (fun i => (excluded i).kept first.same)
    held (value.kept first.same) nz
  have growth := first.compose second
  have size := growth.limit
  obtain ⟨out,t,final,third,result⟩ := publish_ok second.live (by omega) (offset.kept growth.same) ok
  refine ⟨out,t,n,by simp [force,init,called,final],?_,length,?_⟩
  · rw [show 9+n = 2+(6+n)+1 by omega]
    exact growth.compose third
  · have product (y : Int) := f.product_iff factor (f.inverse.eval y)
    simp only [View.undo] at product
    simp only [product]
    exact result

#print axioms Index.probe_ok
#print axioms bounded
#print axioms missing_bound
#print axioms zero_divisor
#print axioms forced_product
end No.WordPool.Residue
