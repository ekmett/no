import Separator
import WordViews

/- The projection split uses host-sized counts and unbounded natural
   endpoints. The next endpoint is computed even for the last part,
   where it may lie just outside the original wire width. -/
namespace No.WordPool.Split
open Separator SharedCalc.Pooled Centered

structure Span where
  low : Word
  high : Word

structure Named (s : Store) (w : Span) (a : Interval) : Prop where
  low : Live s w.low a.lo
  high : Live s w.high a.hi

inductive Parts (s : Store) : List Span → List Interval → Prop
  | nil : Parts s [] []
  | more {w a ws as} : Named s w a → Parts s ws as → Parts s (w::ws) (a::as)

variable {h : Hash} {s t : Store} {w : Span} {a : Interval} {ws : List Span} {cells : List Interval}
    {bits width count lo hi : Nat}

theorem Named.kept (ok : Named s w a) (old : Preserves s.values t.values) : Named t w a :=
  ⟨ok.low.kept old,ok.high.kept old⟩

theorem Parts.kept (ok : Parts s ws cells) (old : Preserves s.values t.values) :
    Parts t ws cells := by
  induction ok with
  | nil => exact .nil
  | more head _ rest => exact .more (head.kept old) rest

private theorem small (s : Store) (n : Nat) (fit : n < radix) :
    Live s (single n.toUInt64) n := by
  have same : n.toUInt64.toNat = n := Nat.mod_eq_of_lt fit
  simpa [same] using literal s n.toUInt64

private theorem index_ok (live : History h s) {x : Word} {z : Int} (used : Live s x z)
    (fits : bits ≤ 64) (n : Nat) :
    indexValue bits x = some n ↔ z = n ∧ n < 2^bits := by
  have host : 2^bits ≤ radix := Nat.pow_le_pow_right (by decide) fits
  constructor
  · intro call
    obtain ⟨val,bound⟩ := (index_iff used.1 fits n).mp call
    have plain : escaped x = false := by
      rw [Bool.eq_false_iff,Ne,reserved used.1,val]
      unfold radix at host
      omega
    obtain ⟨cell,read,eq⟩ := used.2
    have same := Arithmetic.plain_value read plain
    rw [val] at same
    exact ⟨(congrArg Prod.fst eq).symm.trans same,bound⟩
  · rintro ⟨rfl,bound⟩
    have healthy := small s n (by omega)
    have same : x = single n.toUInt64 := (SharedCalc.Pooled.same live used healthy).mpr rfl
    rw [same,index_iff healthy.1 fits,(single_exact _).1]
    exact ⟨Nat.mod_eq_of_lt (by omega : n < radix),bound⟩

def spanWidth (h : Hash) (s : Store) (bits : Nat) (w : Span) :
    Option (Option Nat × Store) := do
  let (delta,t) ← operation h s .sub w.high w.low
  let some d := indexValue bits delta | return (none,t)
  return (if d+1 < 2^bits then some (d+1) else none,t)

theorem spanWidth_ok (live : History h s) (room : s.values.size < radix)
    (named : Named s w a) (fits : bits ≤ 64) :
    ∃ result t, spanWidth h s bits w = some (result,t) ∧ Growth h s t 1 ∧
      ∀ n, result = some n ↔ a.lo + n = a.hi + 1 ∧ 0 < n ∧ n < 2^bits := by
  obtain ⟨delta,t,call,held,more⟩ := applied live room .sub named.high named.low
  have diff : Live t delta ((a.hi : Int) - a.lo) := held
  have eq := index_ok more.live diff fits
  cases got : indexValue bits delta with
  | none =>
    refine ⟨none,t,by simp [spanWidth,call,got],more,?_⟩
    intro n
    have absent := eq (n-1)
    rw [got] at absent
    simp at absent ⊢
    omega
  | some k =>
    refine ⟨if k+1 < 2^bits then some (k+1) else none,t,by simp [spanWidth,call,got],more,?_⟩
    intro n
    have value := (eq k).mp got
    split <;> simp <;> omega

-- Divide the remaining width, rather than multiplying the full width
-- by an index. Each part leaves at least one point per later part.
def balanced (h : Hash) : Store → Word → Nat → Nat → Option (List Span × Store)
  | s,_,_,0 => some ([],s)
  | s,start,width,count+1 => do
    let n := width/(count+1)
    let (last,t) ← operation h s .add start (single (n-1).toUInt64)
    let (next,u) ← operation h t .add last (single 1)
    let (tail,v) ← balanced h u next (width-n) count
    return (⟨start,last⟩::tail,v)

private theorem remaining (enough : count+1 ≤ width) :
    let n := width/(count+1)
    0 < n ∧ n ≤ width ∧ count ≤ width-n ∧ (count = 0 ↔ width-n = 0) := by
  have pos := Nat.div_pos enough (Nat.succ_pos _)
  have room := Nat.div_mul_le_self width (count+1)
  rw [Nat.mul_add,Nat.mul_one] at room
  have room' := Nat.mul_le_mul_right count pos
  rw [Nat.one_mul] at room'
  refine ⟨pos,Nat.div_le_self ..,by omega,?_⟩
  constructor
  · intro endCount;subst count;simp
  · omega

private theorem build (live : History h s) (room : s.values.size + 2*count ≤ radix)
    {start} (low : Live s start lo) (size : lo+width = hi+1) (fit : width < radix)
    (enough : count ≤ width) (positive : count = 0 ↔ width = 0) :
    ∃ ws cells t, balanced h s start width count = some (ws,t) ∧
      Growth h s t (2*count) ∧ Parts t ws cells ∧ cells.length = count ∧ Partition cells lo hi := by
  induction count generalizing s start width lo with
  | zero =>
    exact ⟨[],[],s,rfl,Growth.refl live _,.nil,rfl,by change lo=hi+1;omega⟩
  | succ count ih =>
    let n := width/(count+1)
    obtain ⟨pos,cap,keep,lastZero⟩ := remaining enough
    have smallSize : n ≤ width := cap
    have defined := small s (n-1) (by omega)
    obtain ⟨last,t,first,maxWord,one⟩ := applied live (by omega) .add low defined
    have value : Live t last (lo+(n-1) : Nat) := by
      simpa [SignedText.Op.eval] using maxWord
    have slots := one.limit
    obtain ⟨next,u,second,nextWord,two⟩ :=
      applied one.live (by omega) .add value (literal t 1)
    have moved := one.compose two
    have bound := moved.limit
    have minimum : Live u next (lo+(n-1)+1 : Nat) := by
      simpa [SignedText.Op.eval] using nextWord
    obtain ⟨out,xs,v,call,more,held,length,partition⟩ :=
      ih moved.live (by omega) minimum (width:=width-n) (by unfold n;omega)
        (by omega) keep lastZero
    refine ⟨⟨start,last⟩::out,⟨lo,lo+(n-1)⟩::xs,v,?_,?_,
      .more ⟨low.kept (moved.compose more).same,value.kept (two.compose more).same⟩ held,?_,
      rfl,Nat.le_add_right ..,partition⟩
    · simp [balanced,n,first,second] at call ⊢
      rw [call];rfl
    · rw [show 2*(count+1)=1+1+2*count by omega]
      exact moved.compose more
    · simp [length]

theorem balanced_ok (live : History h s) (room : s.values.size + 2*count ≤ radix)
    {start} (low : Live s start lo) (size : lo+width = hi+1) (fit : width < radix)
    (enough : count ≤ width) (positive : 0 < count) :
    ∃ ws cells t, balanced h s start width count = some (ws,t) ∧
      Growth h s t (2*count) ∧ Parts t ws cells ∧ cells.length = count ∧
      cells ≠ [] ∧ Partition cells lo hi := by
  obtain ⟨ws,cells,t,call,growth,held,len,partition⟩ :=
    build live room low size fit enough (by omega)
  exact ⟨ws,cells,t,call,growth,held,len,List.ne_nil_of_length_pos (by omega),partition⟩

-- The checker does not trust the proposed count or widths. It checks
-- the first endpoint of each cell and the final endpoint separately,
-- rejecting the empty vector even when the enclosing hull is crossed.
def scan (h : Hash) (upper : Word) : Store → Word → List Span → Option (Bool × Store)
  | s,_,[] => some (false,s)
  | s,next,cell::rest => do
    if cell.low ≠ next then return (false,s)
    if ← Arithmetic.lessSigned s cell.high cell.low then return (false,s)
    let (after,t) ← operation h s .add cell.high (single 1)
    if rest.isEmpty then return (cell.high == upper,t)
    scan h upper t after rest

def covers (h : Hash) (s : Store) (w : Span) (ws : List Span) :=
  scan h w.high s w.low ws

theorem Parts.length (seen : Parts s ws cells) : ws.length = cells.length := by
  induction seen <;> simp [*]

private theorem check (live : History h s) (room : s.values.size + cells.length ≤ radix)
    {lower upper} (start : Live s lower lo) (stop : Live s upper hi)
    (seen : Parts s ws cells) :
    ∃ pass t, scan h upper s lower ws = some (pass,t) ∧ Growth h s t cells.length ∧
      (pass = true ↔ cells ≠ [] ∧ Partition cells lo hi) := by
  induction cells generalizing lo lower s ws with
  | nil =>
    cases seen
    exact ⟨false,s,rfl,Growth.refl live _,by simp⟩
  | cons cell cells ih =>
    cases seen with
    | @more span a rest tail head others =>
      have matchStart : span.low = lower ↔ cell.lo = lo := by
        rw [SharedCalc.Pooled.same live head.low start];dsimp only;omega
      have sorted := Centered.less live head.high head.low
      by_cases aligned : cell.lo = lo
      · rw [matchStart.mpr aligned] at sorted
        by_cases valid : cell.lo ≤ cell.hi
        · have ascending : ¬cell.hi < cell.lo := by omega
          have bound : lo ≤ cell.hi := by omega
          rw [List.length_cons] at room
          obtain ⟨next,t,step,held,grow⟩ :=
            applied live (by omega) .add head.high (literal s 1)
          have endpoint : Live t next (cell.hi+1 : Nat) := by
            simpa [SignedText.Op.eval] using held
          by_cases done : rest = []
          · subst rest
            cases others
            have same : span.high = upper ↔ cell.hi = hi := by
              rw [SharedCalc.Pooled.same live head.high stop];dsimp only;omega
            exact ⟨span.high == upper,t,by simp [scan,matchStart.mpr aligned,sorted,ascending,step],
              grow,by simp [Partition,aligned,bound,same]⟩
          · have nonempty : cells ≠ [] := by
              have eq := others.length
              exact fun no => done (List.length_eq_zero_iff.mp (by rw [eq,no];rfl))
            have size := grow.limit
            obtain ⟨pass,v,call,more,result⟩ :=
              ih grow.live (by omega) endpoint (stop.kept grow.same) (others.kept grow.same)
            exact ⟨pass,v,by rw [scan.eq_def];simp [matchStart.mpr aligned,sorted,ascending,step,done,call],
              by rw [List.length_cons,Nat.add_comm];exact grow.compose more,by
                simpa [Partition,aligned,bound,nonempty] using result⟩
        · have crossed : cell.hi < cell.lo := by omega
          exact ⟨false,s,by rw [scan.eq_def];simp [matchStart.mpr aligned,sorted,crossed],
            Growth.refl live _,by simp [Partition,valid]⟩
      · exact ⟨false,s,by rw [scan.eq_def];simp [mt matchStart.mp aligned],
          Growth.refl live _,by simp [Partition,aligned]⟩

theorem covers_iff (live : History h s) (room : s.values.size + cells.length ≤ radix)
    (bound : Named s w a) (seen : Parts s ws cells) :
    ∃ pass t, covers h s w ws = some (pass,t) ∧ Growth h s t cells.length ∧
      (pass = true ↔ cells ≠ [] ∧ Partition cells a.lo a.hi) :=
  check live room bound.low bound.high seen

theorem accepts (live : History h s) (room : s.values.size + 3*count ≤ radix)
    (bound : Named s w a) (size : a.lo+width = a.hi+1) (fit : width < radix)
    (enough : count ≤ width) (positive : 0 < count) :
    ∃ ws cells t u, balanced h s w.low width count = some (ws,t) ∧
      covers h t w ws = some (true,u) ∧ Growth h s u (3*count) ∧
      Parts u ws cells ∧ cells.length = count ∧ Partition cells a.lo a.hi := by
  obtain ⟨ws,cells,t,build,more,names,length,nonempty,exact⟩ :=
    balanced_ok live (by omega) bound.low size fit enough positive
  have cap := more.limit
  obtain ⟨pass,u,check,last,valid⟩ :=
    covers_iff more.live (by omega) (bound.kept more.same) names
  rw [valid.mpr ⟨nonempty,exact⟩] at check
  exact ⟨ws,cells,t,u,build,check,by
    rw [show 3*count=2*count+cells.length by omega];exact more.compose last,
    names.kept last.same,length,exact⟩

#print axioms spanWidth_ok
#print axioms balanced_ok
#print axioms covers_iff
#print axioms accepts
end No.WordPool.Split
