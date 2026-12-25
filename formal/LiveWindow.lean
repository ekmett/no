import WindowOffsets
import WordDistance
import WordKeep
import AffineComparison

/- Intersect a previously chosen window in the selected wire's order.
   The representative can face either direction. The finite span belongs
   to the original choice, even when the representative is unbounded. -/
namespace No.WordPool.Windows
open SharedCalc.Pooled Centered AffineView Views WindowOffsets Distances

structure Window where
  base : Word
  high : Nat
  excluded : List Nat

def Window.len (w : Window) := w.high+1-w.excluded.length

def Window.keys (w : Window) (base : Int) := values base w.high w.excluded

def Window.valid (w : Window) (cap : Nat) :=
  w.high ≤ cap ∧ Ready w.high w.excluded

theorem Window.length {w : Window} {cap : Nat} (ok : w.valid cap) (x : Int) :
    (w.keys x).length = w.len := by
  have len := (offsets_ok ok.2).1
  rw [keys,values,List.length_map,Window.len]
  omega

structure Bounds where
  lower : Word
  upper : Word
  excluded : List Word

-- Preserve the order of live allocations. Root exclusions are
-- transformed before computing the original upper endpoint.
def clip (h : Hash) (s : Store) (w : Window) (reflected : Bool)
    (offset : Word) (root : Region) : Option (Bounds × Store) := do
  let (r,t) ← Views.image h s reflected offset ⟨none,none,[]⟩ root
  let (top,u) ← operation h t .add w.base (single w.high.toUInt64)
  let some lo ← tighten u true r.low (some w.base) | none
  let some hi ← tighten u false r.high (some top) | none
  return (⟨lo,hi,r.excluded⟩,u)

variable {s : Store} {h : Hash} {offset : Word} {f : View} {q : Region} {d : Domain}
  {w : Window} {base : Int} {bits cap : Nat}

private def endValue (lower : Bool) (fixed : Int) : Option Int → Int
  | none => fixed
  | some y => if lower then max y fixed else min y fixed

private theorem clamp_ok (live : History h s) {a b x y} (left : Views.Reads s a x)
    (right : Live s b y) (lower : Bool) :
    ∃ v, tighten s lower a (some b) = some (some v) ∧ Live s v (endValue lower y x) := by
  obtain ⟨v,made,held⟩ := tighten_ok live left
    (show Views.Reads s (some b) (some y) from right) lower
  have eq : Option.merge (if lower then max else min) x (some y) =
      some (endValue lower y x) := by cases x <;> cases lower <;> rfl
  rw [eq] at held
  cases v
  · contradiction
  · exact ⟨_,made,held⟩

private theorem clip_ok (live : History h s)
    (space : s.values.size + 3 + d.excluded.length ≤ radix) (fits : w.high < radix)
    (held : Live s w.base base) (shift : Live s offset f.offset) (root : Represents s q d) :
    ∃ box t lo hi, clip h s w f.reflected offset q = some (box,t) ∧
      Growth h s t (3+d.excluded.length) ∧ Live t box.lower lo ∧ Live t box.upper hi ∧
      Aligned t box.excluded (d.image f).excluded ∧ base ≤ lo ∧ hi ≤ base+w.high ∧
      ∀ x, (lo ≤ x ∧ x ≤ hi ∧ x ∉ (d.image f).excluded) ↔
        base ≤ x ∧ x ≤ base+w.high ∧ (d.image f).allows x := by
  have empty : Represents s ⟨none,none,[]⟩ .unrestricted :=
    ⟨trivial,trivial,fun i => by simp [Domain.unrestricted,Views.Reads]⟩
  obtain ⟨r,t,start,got,built⟩ := image_ok live (by omega) shift empty root
  have first : Domain.unrestricted.intersect (d.image f) = d.image f := by
    generalize d.image f = a
    rcases a with ⟨_|lo,_|hi,holes⟩ <;> rfl
  rw [first] at got
  have budget := built.limit
  obtain ⟨top,u,add,high,plus⟩ := applied built.live (by omega) .add (held.kept built.same)
    (small t w.high fits)
  have together := built.compose plus
  have topValue : Live u top (base+w.high) := high
  obtain ⟨low,one,left⟩ := clamp_ok plus.live (got.low.kept plus.same) (held.kept together.same) true
  obtain ⟨upper,two,right⟩ := clamp_ok plus.live (got.high.kept plus.same) topValue false
  refine ⟨⟨low,upper,r.excluded⟩,u,_,_,by simp [clip,start,add,one,two],
    by rw [show 3+d.excluded.length = 2+d.excluded.length+1 by omega];exact together,
    left,right,got.excluded.kept plus.same,?_⟩
  cases lower : (d.image f).low <;> cases upper : (d.image f).high <;>
    simp [endValue,Domain.allows,lower,upper] <;> grind

-- Outer failure is a bad arithmetic read or a failed width/shift
-- expectation. The inner none is a checked, empty intersection.
def narrow (h : Hash) (s : Store) (bits cap : Nat) (w : Window) (b : Bounds) :
    Option (Option Window × Store) := do
  if ← Arithmetic.lessSigned s b.upper b.lower then return (none,s)
  let (some high,t) ← measure h s bits b.lower b.upper | none
  guard (high ≤ cap)
  let (raw,u) ← collect h bits high b.lower t b.excluded
  let (some shift,v) ← measure h u bits w.base b.lower | none
  let result : Window := ⟨b.lower,high,rebase shift high w.excluded (sorted raw)⟩
  return (if result.len = 0 then none else some result,v)

def Shows (s : Store) (cap : Nat) (xs : List Int) : Option Window → Prop
  | none => xs = []
  | some v => v.valid cap ∧ xs ≠ [] ∧ ∃ y, Live s v.base y ∧ xs = v.keys y

private theorem fresh {high : Nat} {lo hi : Int} {raw : List Nat} {holes : List Int}
    (width : hi = lo + high)
    (hit : ∀ i : Nat, i ∈ raw ↔ i ≤ high ∧ lo+i ∈ holes) :
    Ready high (sorted raw) ∧
    ∀ x, x ∈ values lo high (sorted raw) ↔ lo ≤ x ∧ x ≤ hi ∧ x ∉ holes := by
  have ready : Ready high (sorted raw) := ⟨ordered _,fun i read =>
    ((hit _).mp ((member _ _).mp read)).1⟩
  refine ⟨ready,fun x => ?_⟩
  rw [contains ready,member,hit]
  by_cases inside : lo ≤ x ∧ x ≤ hi
  · rw [show lo + (x-lo).toNat = x by omega]
    simp [show lo ≤ x by omega,show x ≤ hi by omega,show x ≤ lo+high by omega,
      show (x-lo).toNat ≤ high by omega]
  · grind

private theorem narrow_ok (live : History h s) {b : Bounds} {lo hi : Int} {holes : List Int}
    (room : s.values.size + 2 + holes.length ≤ radix)
    (fits : bits ≤ 64) (maxFit : cap+1 < 2^bits)
    (chosen : w.valid cap) (held : Live s w.base base)
    (lower : Live s b.lower lo) (upper : Live s b.upper hi)
    (aligned : Aligned s b.excluded holes) (left : base ≤ lo) (right : hi ≤ base+w.high)
    (keep : Int → Bool)
    (inside : ∀ x, (lo ≤ x ∧ x ≤ hi ∧ x ∉ holes) ↔ base ≤ x ∧ x ≤ base+w.high ∧ keep x) :
    ∃ out t, narrow h s bits cap w b = some (out,t) ∧ Growth h s t (2+holes.length) ∧
      Shows t cap ((w.keys base).filter keep) out := by
  have cmp := Centered.less live upper lower
  by_cases crossed : hi < lo
  · refine ⟨none,s,by simp [narrow,cmp,crossed],Growth.refl live _,?_⟩
    apply List.filter_eq_nil_iff.mpr
    intro x old
    obtain ⟨low,high,_⟩ := (contains chosen.2 base _).mp old
    have absent : ¬keep x := fun yes =>
      (Int.not_le.mpr crossed) (Int.le_trans ((inside x).mpr ⟨low,high,yes⟩).1
        ((inside x).mpr ⟨low,high,yes⟩).2.1)
    simpa using absent
  let n := (hi-lo).toNat
  let delta := (lo-base).toNat
  have size := chosen.1
  have height : n ≤ cap := by unfold n;omega
  have width : hi = lo+n := by unfold n;omega
  have origin : lo = base+delta := by unfold delta;omega
  obtain ⟨_,t,high,one,actual⟩ := measured live (by omega) lower upper fits
  rw [(actual n).mpr ⟨width,by omega⟩] at high
  have cost := one.limit
  obtain ⟨raw,u,mapped,two,hit⟩ := collected one.live (by omega) (lower.kept one.same)
    (aligned.kept one.same) fits (by omega : n < 2^bits)
  have done := one.compose two
  have space := done.limit
  obtain ⟨_,v,moved,last,test⟩ := measured two.live (by omega) (held.kept done.same)
    (lower.kept done.same) fits
  rw [(test delta).mpr ⟨origin,by unfold delta;omega⟩] at moved
  have total : Growth h s v (2+holes.length) := by
    rw [show 2+holes.length = 1+holes.length+1 by omega]
    exact done.compose last
  obtain ⟨ready,ok⟩ := fresh width hit
  let next : Window := ⟨b.lower,n,rebase delta n w.excluded (sorted raw)⟩
  have valid : next.valid cap := ⟨height,rebased _ _ ready⟩
  have order : next.keys lo = (w.keys base).filter keep :=
    filtered chosen.2 ready origin keep (fun x => (ok x).trans (inside x))
  refine ⟨if next.len = 0 then none else some next,v,?_,total,?_⟩
  · simp [narrow,cmp,crossed,high,height,mapped,moved,next,guard]
  · rw [← order]
    split
    · next empty => exact List.length_eq_zero_iff.mp ((Window.length valid lo).trans empty)
    · next nonempty =>
      exact ⟨valid,fun bad => nonempty ((Window.length valid lo).symm.trans
        (List.length_eq_zero_iff.mpr bad)),lo,lower.kept total.same,rfl⟩

def restrict (h : Hash) (s : Store) (bits cap : Nat) (w : Window)
    (reflected : Bool) (offset : Word) (root : Region) := do
  let (box,t) ← clip h s w reflected offset root
  narrow h t bits cap w box

theorem restrict_ok (live : History h s)
    (space : s.values.size + 5 + 2*d.excluded.length ≤ radix)
    (fits : bits ≤ 64) (maxFit : cap+1 < 2^bits)
    (chosen : w.valid cap) (held : Live s w.base base)
    (shift : Live s offset f.offset) (root : Represents s q d) :
    ∃ out t, restrict h s bits cap w f.reflected offset q = some (out,t) ∧
      Growth h s t (5+2*d.excluded.length) ∧
      Shows t cap ((w.keys base).filter (Comparison.accepts (d.image f))) out := by
  have maxWord : 2^bits ≤ radix := Nat.pow_le_pow_right (by decide) fits
  have ok := chosen.1
  obtain ⟨b,t,lo,hi,start,growth,lower,upper,aligned,left,right,meaning⟩ :=
    clip_ok live (by omega) (by omega) held shift root
  have budget := growth.limit
  have count : (d.image f).excluded.length = d.excluded.length := List.length_map _
  obtain ⟨out,u,step,more,checked⟩ :=
    narrow_ok growth.live (by omega) fits maxFit chosen (held.kept growth.same) lower upper aligned
      left right (Comparison.accepts (d.image f)) (by simpa [Comparison.accepts_iff] using meaning)
  refine ⟨out,u,by simp [restrict,start,step],?_,checked⟩
  rw [show 5+2*d.excluded.length = 3+d.excluded.length+(2+(d.image f).excluded.length) by omega]
  exact growth.compose more

-- The original choice and offsets are unchanged when restriction
-- fails. Rewind that base as well as a successful replacement.
def finish (h : Hash) (t : Store) (mark : Nat) (original : Window)
    (out : Option Window) : Option (Option Window × Store) := do
  let (base,u) ← t.rewindKeep h mark (out.getD original).base
  return (out.map (fun w => {w with base}),u)

theorem kept {t : Store} {xs : List Int} {out : Option Window} {cost}
    (prior : Live s w.base base) (growth : Growth h s t cost)
    (answer : Shows t cap xs out) :
    ∃ result u, finish h t s.values.size w out = some (result,u) ∧
      Growth h s u 1 ∧ Shows u cap xs result ∧ (result = none → u = s) := by
  cases out with
  | none =>
    have original := prior.kept growth.same
    obtain ⟨u,call,_,more,_,unchanged⟩ := growth.live.rewind_keep growth.monotone original
    rw [growth.restore] at more unchanged
    have safe : reclaimed w.base s.values.size = false := by
      apply Bool.eq_false_iff.mpr
      intro reclaimed
      have gone := growth.live.scope original.2.choose_spec.1 s.values.size
      rw [growth.restore] at gone
      obtain ⟨tag,large⟩ := Bool.and_eq_true_iff.mp reclaimed
      rw [if_pos ⟨tag,of_decide_eq_true large⟩] at gone
      obtain ⟨_,_,found,_⟩ := prior
      exact nomatch gone.symm.trans found
    exact ⟨none,u,by simp [finish,call],more,answer,fun _ => unchanged safe⟩
  | some selected =>
    obtain ⟨valid,nonempty,x,held,order⟩ := answer
    obtain ⟨u,call,survives,more,_⟩ := saved growth held
    exact ⟨some {selected with base := afterKeep selected.base s.values.size},u,
      by simp [finish,call],more,⟨valid,nonempty,x,survives,order⟩,by simp⟩

-- Candidates::Offsets reads the offset first, then adds the retained
-- base. No selection is possible past the number of surviving values.
def select (h : Hash) (s : Store) (w : Window) (rank : Nat) := do
  let i ← (offsets w.high w.excluded)[rank]?
  operation h s .add (single i.toUInt64) w.base

theorem select_ok (live : History h s) (space : s.values.size < radix)
    (bound : w.high < radix) (valid : w.valid cap) (origin : Live s w.base base)
    (rank : Nat) :
    match (w.keys base)[rank]? with
    | none => select h s w rank = none
    | some z => ∃ v u, select h s w rank = some (v,u) ∧ Live u v z ∧ Growth h s u 1 := by
  rw [select,Window.keys,values,List.getElem?_map]
  cases atRank : (offsets w.high w.excluded)[rank]? with
  | none => rfl
  | some i =>
    have smallEnough := ((offsets_ok valid.2).2.2 i).mp (List.mem_of_getElem? atRank)
    obtain ⟨v,u,call,val,more⟩ := applied live space .add
      (small s i (Nat.lt_of_le_of_lt smallEnough.1 bound)) origin
    exact ⟨v,u,call,by simpa [SignedText.Op.eval,Int.add_comm] using val,more⟩

def trial (h : Hash) (t : Store) (mark bits cap : Nat) (w : Window)
    (reflected : Bool) (offset : Word) (root : Region) := do
  let (out,u) ← restrict h t bits cap w reflected offset root
  finish h u mark w out

-- Temporary root facts can be allocated after the mark. The original
-- base was already live there, even when the comparison rejects.
theorem ranked {t : Store} {cost} (earlier : Growth h s t cost)
    (space : t.values.size + 5 + 2*d.excluded.length ≤ radix)
    (fits : bits ≤ 64) (maxFit : cap+1 < 2^bits)
    (chosen : w.valid cap) (held : Live s w.base base)
    (shift : Live t offset f.offset) (root : Represents t q d) :
    let xs := (w.keys base).filter (Comparison.accepts (d.image f))
    ∃ out u, trial h t s.values.size bits cap w f.reflected offset q = some (out,u) ∧
      Growth h s u 1 ∧
      match out with
      | none => xs = [] ∧ u = s
      | some next => xs ≠ [] ∧ xs.length = next.len ∧
        ∀ rank, match xs[rank]? with
        | none => select h u next rank = none
        | some z => ∃ v r, select h u next rank = some (v,r) ∧ Live r v z ∧ Growth h s r 2 := by
  obtain ⟨out,r,run,growth,answer⟩ :=
    restrict_ok earlier.live space fits maxFit chosen (held.kept earlier.same) shift root
  obtain ⟨result,u,move,final,read,rollback⟩ :=
    kept held (earlier.compose growth) answer
  refine ⟨result,u,by simp [trial,run,move],final,?_⟩
  cases result with
  | none => exact ⟨read,rollback rfl⟩
  | some next =>
    obtain ⟨valid,nonempty,origin,baseLive,labels⟩ := read
    refine ⟨nonempty,
      (congrArg List.length labels).trans (Window.length valid origin),?_⟩
    intro rank
    have low := earlier.monotone
    have high := final.limit
    have capFit : 2^bits ≤ radix := Nat.pow_le_pow_right (by decide) fits
    have allowed := valid.1
    have selectRank := select_ok final.live (by omega) (by omega) valid baseLive rank
    rw [← labels] at selectRank
    split at selectRank
    · next _ =>
      exact selectRank
    · next _ _ =>
      obtain ⟨v,r,step,value,more⟩ := selectRank
      exact ⟨v,r,step,value,final.compose more⟩

#print axioms Window.length
#print axioms restrict_ok
#print axioms kept
#print axioms select_ok
#print axioms ranked
end No.WordPool.Windows
