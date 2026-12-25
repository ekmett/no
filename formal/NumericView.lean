import SharedCalc

/- First-order numeric views in frontend/views/arithmetic.rs. The LF
   operand and independent scalar domains come from the checked head.
   Formal parameters remain separate even when their caller IDs agree. -/
namespace No.SharedCalc.NumericView
open SignedText QueryRows

-- The source checks explicit widenings. The solver posts only integer
-- arithmetic and interns equal literals under one key, including zero.
def syntaxOf (project : Bool) : Operand → Calc
  | .arg i _ => .var i
  | .lit z n => .lit z (if project then decide (0 ≤ z) else n)
  | .widen x => if project then syntaxOf true x else .widen (syntaxOf false x)
  | .bin op n x y => .bin op (!n) (syntaxOf project x) (syntaxOf project y)

abbrev Values := Nat → Int

def guards (sorts : Array Bool) (v : Values) :=
  ∀ i < sorts.size, sorts[i]? = some true → 0 ≤ v i

private def natural (sorts : Array Bool) (i : Nat) := sorts[i]?.getD false
private def atSlot (a : Array Int) (i : Nat) := a[i]?.getD 0

-- An of_nat in the body never consumes a negative intermediate.
private theorem checked {x : Operand} {sorts : Array Bool} {a : Array Int}
    (ok : x.Typed sorts) (typed : guards sorts (atSlot a)) :
    (syntaxOf false x).run (natural sorts) a = some (x.run a,x.natural) ∧
      (x.natural → 0 ≤ x.run a) := by
  induction x with
  | arg i n =>
    change sorts[i]? = some n at ok
    refine ⟨by simp [syntaxOf,Calc.run,natural,ok,Operand.run,Operand.natural],?_⟩
    intro yes
    exact typed i (Array.getElem?_eq_some_iff.mp ok).choose (yes ▸ ok)
  | lit => exact ⟨rfl,ok⟩
  | widen x ih =>
    obtain ⟨run,nonneg⟩ := ih ok.1
    change _ = some (x.run a,false) ∧ (false = true → _)
    simp [syntaxOf,Calc.run,run,guard,ok.2,nonneg ok.2]
  | bin op n x y ih jh =>
    obtain ⟨left,right,l,r,legal⟩ := ok
    obtain ⟨a₁,xpos⟩ := ih left
    obtain ⟨a₂,ypos⟩ := jh right
    constructor
    · change _ = some (op.eval (x.run a) (y.run a),n)
      simp [syntaxOf,Calc.run,a₁,a₂,l,r]
    · intro yes
      specialize xpos (l.trans yes)
      specialize ypos (r.trans yes)
      cases op
      · exact Int.add_nonneg xpos ypos
      · exact Int.mul_nonneg xpos ypos
      · exact (legal yes rfl).elim

private theorem projected (x : Operand) (a : Array Int) (f : Nat → Bool) :
    (syntaxOf true x).require false = some [] ∧
    ∃ kind, (syntaxOf true x).run f a = some (x.run a,kind) := by
  induction x with
  | arg i _ => exact ⟨rfl,f i,rfl⟩
  | lit z _ => exact ⟨rfl,_,rfl⟩
  | widen _ ih => exact ih
  | bin op n x y ih jh =>
    obtain ⟨lx,_,rx⟩ := ih
    obtain ⟨ly,_,ry⟩ := jh
    simp [syntaxOf,Calc.require,guard,lx,ly,Calc.run,rx,ry,Operand.run]

private theorem inside {x : Operand} {n} (bound : x.erase.Scoped n) :
    ∀ i ∈ (syntaxOf true x).variables, i < n := by
  induction x with
  | arg i _ => simpa [syntaxOf,Calc.variables] using (show i < n from bound)
  | lit => simp [syntaxOf,Calc.variables]
  | widen _ ih => exact ih bound
  | bin _ _ _ _ ih jh => exact List.forall_mem_append.mpr ⟨ih bound.1,jh bound.2⟩

structure Call where
  sorts : Array Bool
  args : Array Nat
  body : Operand

namespace Call
variable {c : Call} {base : Nat}

structure Ready (c : Call) (base : Nat) : Prop where
  typed : c.body.Typed c.sorts
  arity : c.args.size = c.sorts.size
  earlier : ∀ i ∈ c.args, i < base

-- One link and one domain guard per parameter precede the ANF body.
def layout (c : Call) := lower (syntaxOf true c.body) {next := 2*c.sorts.size}
def output (c : Call) := c.layout.1.input
def width (c : Call) := c.layout.2.next

-- Widenings were erased, so the exposed result is the actual root
-- address returned by normalization, including for a bare parameter.
theorem root (c : Call) : c.output = c.layout.1.index := by
  have plain (x : Operand) : (syntaxOf true x).cast = false := by
    induction x <;> simp_all [syntaxOf,Calc.cast]
  have empty : c.layout.1.wrapped = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp
      ((wrapped_at (syntaxOf true c.body) {next:=2*c.sorts.size}).trans (plain _)))
  simp [output,Ref.input,empty]

def Produces (c : Call) (old : Values) (z : Int) :=
  let a := c.args.map old
  guards c.sorts (atSlot a) ∧
    (syntaxOf false c.body).run (natural c.sorts) a = some (z,c.body.natural)

def Posted (c : Call) (heap slots : Values) :=
  guards c.sorts slots ∧ Equations c.sorts.size c.layout.2 (c.args.map heap) slots

private theorem linked {old heap slots : Values} (ok : Ready c base)
    (keep : ∀ i < base, heap i = old i) :
    Posted c heap slots ↔ Equations c.sorts.size c.layout.2 (c.args.map old) slots ∧
      guards c.sorts (atSlot (c.args.map old)) := by
  have same : c.args.map heap = c.args.map old :=
    Array.map_congr_left fun i h => keep i (ok.earlier i h)
  rw [Posted,same,and_comm]
  apply and_congr_right
  intro eqs
  exact forall_congr' fun i => forall_congr' fun h => by rw [eqs.link i h]; rfl

-- Any solution yields the checked result. Conversely, a source value
-- permits filling a fresh block without constraining any later slots.
theorem block (ok : Ready c base) (old : Values) :
    c.output < c.width ∧
    (∀ heap slots, (∀ i < base, heap i = old i) → Posted c heap slots →
      Produces c old (slots c.output)) ∧
    (∀ z, Produces c old z → ∃ localValues : Values,
      ∀ heap slots, (∀ i < base, heap i = old i) →
        (∀ i < c.width, slots i = localValues i) →
        Posted c heap slots ∧ slots c.output = z) := by
  let a := c.args.map old
  obtain ⟨req,kind,result⟩ := projected c.body a (natural c.sorts)
  obtain ⟨bound,⟨values,possible⟩,forced⟩ :=
    equations (start:=2*c.sorts.size) (by omega) req (inside ok.typed.scoped) result
  refine ⟨bound,?_,?_⟩
  · intro heap slots keep hit
    obtain ⟨solved,typed⟩ := (linked ok keep).mp hit
    exact ⟨typed,(checked ok.typed typed).1.trans
      (congrArg (fun z => some (z,c.body.natural)) (forced slots solved).symm)⟩
  · rintro z ⟨typed,value⟩
    have eq := (checked ok.typed typed).1.symm.trans value
    refine ⟨values,?_⟩
    intro heap slots keep localEq
    have solved := possible slots localEq
    exact ⟨(linked ok keep).mpr ⟨solved,typed⟩,
      (forced slots solved).trans (Prod.mk.inj (Option.some.inj eq)).1⟩

-- Every formal has a real earlier source, even if it has no uses in
-- the body. No out-of-bounds default participates in the equations.
theorem parameter {heap slots} (ok : c.Ready base) (hit : c.Posted heap slots)
    (i : Nat) (inside : i < c.sorts.size) :
    ∃ wire < base, c.args[i]? = some wire ∧ slots i = heap wire ∧
      (c.sorts[i]? = some true → 0 ≤ heap wire) := by
  have index : i < c.args.size := by rwa [ok.arity]
  have link : slots i = heap c.args[i] := by
    simpa [Array.getElem?_eq_getElem index] using hit.2.link i inside
  refine ⟨_,ok.earlier _ (Array.getElem_mem index),Array.getElem?_eq_getElem index,link,?_⟩
  rw [← link]
  exact hit.1 i inside

-- The other side may already be a number or an earlier slot.
theorem target (ok : c.Ready base) (old : Values) (z : Int) :
    (∃ heap : Values, (∀ i < base, heap i = old i) ∧
      c.Posted heap (fun i => heap (base+i)) ∧ heap (base+c.output) = z) ↔
    c.Produces old z := by
  obtain ⟨_,read,build⟩ := block ok old
  constructor
  · rintro ⟨heap,keep,hit,rfl⟩
    exact read _ _ keep hit
  · intro valid
    obtain ⟨slots,fill⟩ := build z valid
    let heap := fun i => if i < base then old i else slots (i-base)
    have keep (i) (h : i < base) : heap i = old i := if_pos h
    refine ⟨heap,keep,fill heap (fun i => heap (base+i)) keep ?_⟩
    intro i _
    simp [heap,show ¬base+i < base by omega]

-- Both operands can read the same original wires. Their posted blocks
-- are disjoint. Only their two result slots are equated.
def Expansion (l r : Call) (base : Nat) (old heap : Values) :=
  let next := base + l.width
  (∀ i < base, heap i = old i) ∧
  l.Posted heap (fun i => heap (base+i)) ∧ r.Posted heap (fun i => heap (next+i)) ∧
  heap (base+l.output) = heap (next+r.output)

theorem equality {l r : Call} (left : l.Ready base) (right : r.Ready base) (old : Values) :
    (∃ heap, Expansion l r base old heap) ↔
    ∃ z, l.Produces old z ∧ r.Produces old z := by
  constructor
  · rintro ⟨heap,keep,a,b,same⟩
    refine ⟨_,(block left old).2.1 _ _ keep a,?_⟩
    rw [same]
    exact (block right old).2.1 _ _ keep b
  · rintro ⟨z,a,b⟩
    obtain ⟨x,hx⟩ := (block left old).2.2 z a
    obtain ⟨y,hy⟩ := (block right old).2.2 z b
    let next := base + l.width
    let heap := fun i => if i < base then old i else if i < next then x (i-base) else y (i-next)
    have keep (i) (h : i < base) : heap i = old i := if_pos h
    have first (i) (h : i < l.width) : heap (base+i) = x i := by
      simp [heap,next,h,show ¬base+i < base by omega]
    have second (i) (_ : i < r.width) : heap (next+i) = y i := by
      simp [heap,show ¬next+i < next by omega,show ¬next+i < base by unfold next; omega]
    obtain ⟨posted,output⟩ := hx heap (fun i => heap (base+i)) keep first
    obtain ⟨posted',output'⟩ := hy heap (fun i => heap (next+i)) keep second
    exact ⟨heap,keep,posted,posted',output.trans output'.symm⟩

-- Opposite signed inputs to the same definition can compare equal.
-- Each actual occurs twice in its own call.
example :
    let square := fun i => Call.mk #[false,false] #[i,i]
      (.bin .mul false (.arg 0 false) (.arg 1 false))
    ∃ heap, Expansion (square 0) (square 1) 2 (fun i => if i = 0 then 2 else -2) heap := by
  intro square
  apply (equality (l:=square 0) (r:=square 1) (base:=2) ?_ ?_ _).mpr
  · refine ⟨4,⟨?_,rfl⟩,?_,rfl⟩ <;> simp [guards,square] <;> grind
  all_goals constructor <;> simp [square,Operand.Typed,Operand.natural]

-- A negative actual invalidates even a constant result if the unused
-- parameter was declared natural.
example :
    let c : Call := ⟨#[true],#[0],.lit 0 true⟩
    ¬∃ heap : Values, (∀ i < 1, heap i = -1) ∧
      c.Posted heap (fun i => heap (1+i)) ∧ heap (1+c.output) = 0 := by
  intro c
  have ok : c.Ready 1 := by constructor <;> simp [c,Operand.Typed]
  rw [target ok (fun _ => -1)]
  exact fun h => (by decide : ¬(0:Int) ≤ -1) (h.1 0 (by decide) rfl)

end Call
#print axioms Call.root
#print axioms Call.parameter
#print axioms Call.block
#print axioms Call.target
#print axioms Call.equality
end No.SharedCalc.NumericView
