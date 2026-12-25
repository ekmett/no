import ClaimBindings
import IntegerCompare

/- Decide the fixed conjunction of closed scalar comparisons. Advance
   the same store through every operand and both sides of a conjunction,
   even when an earlier comparison returned false. -/
namespace No.FamilyDecision
open SignedText WordPool SharedCalc.Pooled ClaimBindings

def slots : Operand → Nat
  | .arg .. => 0
  | .lit .. => 1
  | .widen x => slots x
  | .bin _ _ x y => slots x + slots y + 1

def evaluate (h : Hash) (ws : Array Word) : Store → Operand → Option (Handle × Store)
  | s,.arg i n => do return (⟨← ws[i]?,n⟩,s)
  | s,.lit z n => some (materialize h s (z,n))
  | s,.widen x => do
    let (a,t) ← evaluate h ws s x
    guard a.natural
    return (⟨a.word,false⟩,t)
  | s,.bin op n x y => do
    let (a,t) ← evaluate h ws s x
    let (b,u) ← evaluate h ws t y
    guard (a.natural = n ∧ b.natural = n ∧ (n = true → op ≠ .sub))
    let (w,v) ← match op with
      | .add => Arithmetic.add h u a.word b.word
      | .sub => Arithmetic.sub h u a.word b.word
      | .mul => Arithmetic.mul h u a.word b.word
    return (⟨w,n⟩,v)

structure Domains (sorts : Array Bool) (vs : Array Int) : Prop where
  size : sorts.size = vs.size
  natural : ∀ i : Nat, sorts[i]? = some true → 0 ≤ vs[i]?.getD 0

variable {h : Hash} {s : Store} {sorts : Array Bool} {ws : Array Word} {vs : Array Int}

theorem eval_ok (live : History h s) (row : Row s ws vs) (bounds : Domains sorts vs)
    {x : Operand} (typed : x.Typed sorts) (room : s.values.size + slots x ≤ radix) :
    ∃ a t, evaluate h ws s x = some (a,t) ∧ Growth h s t (slots x) ∧
      Holds t a (x.run vs,x.natural) ∧ (x.natural = true → 0 ≤ x.run vs) := by
  induction x generalizing s with
  | arg i n =>
    have atI : sorts[i]? = some n := typed
    have li := (Array.getElem?_eq_some_iff.mp atI).choose
    have slot := Array.getElem?_eq_getElem (show i < ws.size by rw [row.size,← bounds.size];exact li)
    obtain ⟨x,read,actual⟩ := row.atWord slot
    exact ⟨⟨_,n⟩,s,by simp [evaluate,slot],Growth.refl live _,
      ⟨row.fixed _ (Array.getElem_mem _),x,read,by simp [Operand.run,actual,Operand.natural]⟩,
      fun eq => bounds.natural i (by rw [atI]; exact congrArg some eq)⟩
  | lit z n =>
    have issued := allocated live (show s.values.size < radix from room) (z,n)
    exact ⟨_,_,by rw [evaluate];rfl,issued.2,issued.1,typed⟩
  | widen x ih =>
    obtain ⟨a,t,run,growth,⟨size,z,hit,eq⟩,_⟩ := ih live row typed.1 room
    have yes : a.natural = true := (congrArg Prod.snd eq).trans typed.2
    refine ⟨⟨a.word,false⟩,t,by simp [evaluate,run,yes,guard],growth,?_,by simp [Operand.natural]⟩
    have val : z.value = x.run vs := congrArg Prod.fst eq
    exact ⟨size,z,hit,Prod.ext val rfl⟩
  | bin op n x y l r =>
    rw [slots] at room
    obtain ⟨tx,ty,lx,ly,allowed⟩ := typed
    obtain ⟨a,t,left,one,ax,nx⟩ := l live row tx (by omega)
    have bound := one.limit
    obtain ⟨b,u,right,two,by',ny⟩ := r one.live (row.kept one.same) ty (by omega)
    have next := two.limit
    obtain ⟨sa,p,ra,va⟩ := ax.kept two.same
    obtain ⟨sb,q,rb,vb⟩ := by'
    have aTag : a.natural = n := (congrArg Prod.snd va).trans lx
    have bTag : b.natural = n := (congrArg Prod.snd vb).trans ly
    have aValue : p.value = x.run vs := congrArg Prod.fst va
    have bValue : q.value = y.run vs := congrArg Prod.fst vb
    let z := op.eval (x.run vs) (y.run vs)
    have fits : u.values.size < radix := by omega
    have call : evaluate h ws s (.bin op n x y) = some (materialize h u (z,n)) := by
      cases op <;> simp [evaluate,left,right,guard,aTag,bTag,Op.eval,z,materialize_eq,
        Arithmetic.add_eq two.live fits sa sb ra rb,Arithmetic.sub_eq two.live fits sa sb ra rb,
        Arithmetic.mul_eq two.live fits sa sb ra rb,aValue,bValue]
      have signed : n = false := by cases n <;> simp_all
      simp [signed]
    have issued := allocated two.live fits (z,n)
    refine ⟨_,_,call,(one.compose two).compose issued.2,issued.1,?_⟩
    intro natural
    have yes : n = true := natural
    have aPos := nx (lx.trans yes)
    have bPos := ny (ly.trans yes)
    cases op with
    | add => exact Int.add_nonneg aPos bPos
    | sub => exact (allowed yes rfl).elim
    | mul => exact Int.mul_nonneg aPos bPos

def atomCost (a : Atom) := slots a.lhs + slots a.rhs

def test (h : Hash) (ws : Array Word) (s : Store) (a : Atom) :
    Option (Bool × Store) := do
  let (x,t) ← evaluate h ws s a.lhs
  let (y,u) ← evaluate h ws t a.rhs
  guard (x.natural = a.natural ∧ y.natural = a.natural)
  let truth ← Arithmetic.comparison u a.less x.word y.word
  return (truth != a.negated,u)

theorem test_ok (live : History h s) (row : Row s ws vs) (bounds : Domains sorts vs)
    {a : Atom} (typed : a.Typed sorts) (room : s.values.size + atomCost a ≤ radix) :
    ∃ u, test h ws s a = some (decide (a.holds vs),u) ∧ Growth h s u (atomCost a) := by
  unfold atomCost at room
  obtain ⟨tx,ty,sx,sy⟩ := typed
  obtain ⟨x,t,left,one,ax,_⟩ := eval_ok live row bounds tx (by omega)
  have size := one.limit
  obtain ⟨y,u,right,two,ay,_⟩ := eval_ok one.live (row.kept one.same) bounds ty (by omega)
  obtain ⟨sa,p,ra,lv⟩ := ax.kept two.same
  obtain ⟨sb,q,rb,rv⟩ := ay
  have lTag : x.natural = a.natural := (congrArg Prod.snd lv).trans sx
  have rTag : y.natural = a.natural := (congrArg Prod.snd rv).trans sy
  have lValue : p.value = a.left.eval vs := (congrArg Prod.fst lv).trans (a.lhs.run_eq vs)
  have rValue : q.value = a.right.eval vs := (congrArg Prod.fst rv).trans (a.rhs.run_eq vs)
  have compare := Arithmetic.comparison_eq two.live sa sb ra rb a.less
  refine ⟨u,?_,one.compose two⟩
  simp [test,left,right,guard,lTag,rTag,compare]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Atom.holds]
  cases a.less <;> cases a.negated <;> simp [lValue,rValue]

def capacity (atoms : List Atom) := (atoms.map atomCost).sum

def all (h : Hash) (ws : Array Word) : Store → List Atom → Option (Bool × Store)
  | s,[] => some (true,s)
  | s,a::as => do
    let (left,t) ← test h ws s a
    let (right,u) ← all h ws t as
    return (left && right,u)

theorem all_ok (live : History h s) (row : Row s ws vs) (bounds : Domains sorts vs)
    {as : List Atom} (typed : ∀ a ∈ as, a.Typed sorts)
    (room : s.values.size + capacity as ≤ radix) :
    ∃ u, all h ws s as = some (as.all (fun a => decide (a.holds vs)),u) ∧
      Growth h s u (capacity as) := by
  induction as generalizing s with
  | nil => exact ⟨s,rfl,Growth.refl live _⟩
  | cons a as ih =>
    have need : capacity (a::as) = atomCost a + capacity as := by simp [capacity]
    rw [need] at room ⊢
    obtain ⟨aOk,more⟩ := List.forall_mem_cons.mp typed
    obtain ⟨t,one,grow⟩ := test_ok live row bounds aOk (by omega)
    have used := grow.limit
    obtain ⟨u,two,extra⟩ := ih grow.live (row.kept grow.same) more (by omega)
    exact ⟨u,by simp [all,one,two],grow.compose extra⟩

-- A false first conjunct cannot hide a stuck second one.
#guard Id.run do
  let h : Hash := fun _ => 0
  let (_,s) := Store.empty.assign h [1] true
  let no : Atom := ⟨.lit 1 true,.lit 0 true,true,true,false⟩
  let bad : Atom := ⟨.lit 1 true,.lit 1 false,true,false,false⟩
  return (all h #[] s [no]).any (fun p => !p.1) && (all h #[] s [no,bad]).isNone

#print axioms eval_ok
#print axioms test_ok
#print axioms all_ok
end No.FamilyDecision
