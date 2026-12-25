import HoasUsage
import Footprint

/- A context mixes linear and reusable hypotheses independently of the
   grade on the constructors of "of". Lexical levels count both fields
   in every block. The residual bits count only linear hypotheses. -/
namespace No.Stlc.Hoas
open No.Core No.Usage No.Levels No.Quantitative
open No.Kernel (Grade)

abbrev Grades := List Grade

def layout (gs : Grades) := gs.flatMap fun q => [q,Grade.zero]

def initial (gs : Grades) := live (keys (layout gs))

def index (gs : Grades) (i : Nat) := ((layout gs).take (2*i)).countP linear

theorem field {gs : Grades} {i q} (hit : gs[i]? = some q) :
    (layout gs)[2*i]? = some q ∧ (layout gs)[2*i+1]? = some .zero := by
  induction gs generalizing i with
  | nil => simp at hit
  | cons g gs ih =>
    cases i with
    | zero => simp [layout] at hit ⊢; exact hit
    | succ i =>
      simpa [layout,Nat.mul_succ,Nat.add_assoc] using ih (i:=i) (by simpa using hit)

-- Drop the counts of reusable hypotheses and retain the order of
-- the remaining slots, including those already spent by the caller.
def tally : Grades → Counts → Counts
  | [], _ => Footprint.zero
  | g::gs, x => fun j =>
    if g = .one then match j with
      | 0 => x 0
      | j+1 => tally gs (Footprint.lower x) j
    else tally gs (Footprint.lower x) j

@[simp] private theorem none_used (gs) : tally gs (fun _ => 0) = Footprint.zero := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    funext i
    have low : Footprint.lower (fun _ => 0) = (fun _ => 0) := rfl
    cases i <;> simp [tally,low,ih,Footprint.zero]

private theorem plus (gs) (x y : Counts) :
    tally gs (Footprint.merge x y) = Footprint.merge (tally gs x) (tally gs y) := by
  induction gs generalizing x y with
  | nil => rfl
  | cons g gs ih =>
    have same := congrFun (ih (Footprint.lower x) (Footprint.lower y))
    have low : Footprint.lower (Footprint.merge x y) =
        Footprint.merge (Footprint.lower x) (Footprint.lower y) := rfl
    funext i
    cases i <;> by_cases h : g = .one <;>
      simp only [tally,h,low,if_true,if_false,same] <;> rfl

theorem tally_at {gs : Grades} {i} (hit : gs[i]? = some .one) (x : Counts) :
    tally gs x (index gs i) = x i := by
  induction gs generalizing i x with
  | nil => simp at hit
  | cons g gs ih =>
    cases i with
    | zero => simp at hit; simp [hit,tally,index]
    | succ i =>
      have step := ih (i:=i) (by simpa using hit) (Footprint.lower x)
      cases g <;> simp [index,layout,Nat.mul_succ,linear,tally] at step ⊢ <;> exact step

private theorem single {gs : Grades} {i q} (hit : gs[i]? = some q) :
    tally gs (uses (.var i)) =
      if q = .one then Footprint.singleton (index gs i) else Footprint.zero := by
  induction gs generalizing i with
  | nil => simp at hit
  | cons g gs ih =>
    cases i with
    | zero =>
      simp at hit
      subst g
      have low : Footprint.lower (uses (.var 0)) = (fun _ => 0) := by
        funext j; simp [Footprint.lower,uses]
      funext j
      cases j <;> by_cases h : q = .one <;>
        simp only [tally,low,none_used] <;>
        simp [uses,h,index,Footprint.singleton,Footprint.zero]
    | succ i =>
      have step := ih (i:=i) (by simpa using hit)
      have low : Footprint.lower (uses (.var (i+1))) = uses (.var i) := by
        funext j; simp [Footprint.lower,uses]
      funext j
      cases g <;> cases j <;> by_cases h : q = .one <;>
        simp only [tally,low,step] <;>
        simp [index,layout,Nat.mul_succ,linear,h,
          Footprint.singleton,Footprint.zero,uses]

variable {gs : Grades} {Γ : Stlc.Context} {m v : Term} {a : Tp} {s r : Env}

structure Fits (gs : Grades) (Γ : Stlc.Context) : Prop where
  size : gs.length = Γ.length
  valid : Grade.zero ∉ gs

theorem Fits.push (ok : Fits gs Γ) {q : Grade} (h : q ≠ .zero) (a) :
    Fits (q::gs) (a::Γ) := ⟨by simp [ok.size],by simp [Ne.symm h,ok.valid]⟩

theorem Fits.atIndex (ok : Fits gs Γ) {i : Nat} {b} (hit : Γ[i]? = some b) :
    ∃ q : Grade, gs[i]? = some q ∧ q ≠ .zero := by
  have bound : i < gs.length := by rw [ok.size]; exact (List.getElem?_eq_some_iff.mp hit).1
  exact ⟨_,List.getElem?_eq_getElem bound,fun h => ok.valid (h ▸ List.getElem_mem bound)⟩

def budgetFlow (q : Grade) (gs : Grades) (d : Of Γ m a) := compact (layout gs) (evidence q d)

theorem counts (ok : Fits gs Γ) (d : Of Γ m a) :
    Path (budgetFlow .one gs d) (tally gs (uses m)) := by
  induction d generalizing gs with
  | hyp h =>
    obtain ⟨q,hit,nz⟩ := ok.atIndex h
    rw [single hit]
    simp only [budgetFlow,compact,evidence,lookup,Nat.mul_comm _ 2,(field hit).1]
    cases q with
    | zero => contradiction
    | one => exact .read
    | many => exact .skip
  | lit => rw [show uses (.num _) = (fun _ => 0) from rfl,none_used]; exact .skip
  | lam _ ih => exact .bind (ih (ok.push (by decide : Grade.one ≠ .zero) _))
  | @app _ m _ _ n _ _ l r =>
    rw [show uses (.app m n) = Footprint.merge (uses m) (uses n) from rfl,plus]
    exact .seq (l ok) (r ok)

theorem need (ok : Fits gs Γ) (d : Of Γ m a) (live : run (budgetFlow .one gs d) s = some r) :
    Linear m := by
  induction d generalizing gs s r with
  | hyp | lit => trivial
  | app _ _ l t =>
    obtain ⟨_,left,right⟩ := Option.bind_eq_some_iff.mp live
    exact ⟨l ok left,t ok right⟩
  | @lam a _ _ _ body ih =>
    have bound := ok.push (by decide : Grade.one ≠ .zero) a
    have one := binder_once live (counts bound body)
    obtain ⟨cs,h,rest⟩ := Option.bind_eq_some_iff.mp live
    cases cs with
    | nil => contradiction
    | cons b bs =>
      cases b with
      | false => exact ⟨ih bound h,one⟩
      | true => contradiction

private theorem footprint (ok : Fits gs Γ) (d : Of Γ m a) (lin : Linear m)
    (bound : ∀ i, tally gs (uses m) i ≤ 1) :
    Footprint.Uses (budgetFlow .one gs d) (tally gs (uses m)) := by
  induction d generalizing gs with
  | hyp h =>
    obtain ⟨q,hit,nz⟩ := ok.atIndex h
    rw [single hit]
    simp only [budgetFlow,compact,evidence,lookup,Nat.mul_comm _ 2,(field hit).1]
    cases q with
    | zero => contradiction
    | one => exact .read
    | many => exact .skip
  | lit => rw [show uses (.num _) = (fun _ => 0) from rfl,none_used]; exact .skip
  | @app _ m _ _ n _ _ l r =>
    rw [show uses (.app m n) = Footprint.merge (uses m) (uses n) from rfl,plus] at bound ⊢
    unfold Footprint.merge at bound
    exact .seq (l ok lin.1 (fun i => by have := bound i; omega))
      (r ok lin.2 (fun i => by have := bound i; omega))
      (fun i => by have := bound i; omega)
  | @lam a _ _ _ body ih =>
    have ext := ok.push (by decide : Grade.one ≠ .zero) a
    have used := ih ext lin.1 (by
      intro i
      cases i with
      | zero => exact Nat.le_of_eq lin.2
      | succ i => exact bound i)
    exact .bind used lin.2

theorem linear_iff (ok : Fits gs Γ) (d : Of Γ m a) :
    (∃ t, run (budgetFlow .one gs d) s = some t) ↔
      Linear m ∧ Footprint.fits s (tally gs (uses m)) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨need ok d h,fun i => by have := balance h (counts ok d) i; omega⟩
  · rintro ⟨lin,fit⟩
    have bound (i) : tally gs (uses m) i ≤ 1 := by
      refine Nat.le_trans (fit i) ?_
      unfold units; split <;> decide
    obtain ⟨_,h,_⟩ := Footprint.runs (footprint ok d lin bound) fit
    exact ⟨_,h⟩

-- Counts may differ at reusable hypotheses. Only linear positions
-- matter to the residual, even when their initial bit is false.
theorem transport_usage {b} (ok : Fits gs Γ) (d : Of Γ m a) (out : Of Γ v b)
    (live : run (budgetFlow .one gs d) s = some r)
    (lin : Linear v) (same : tally gs (uses v) = tally gs (uses m)) :
    run (budgetFlow .one gs out) s = some r := by
  obtain ⟨_,start,_⟩ := Footprint.extract live
  rw [agree live start.path (counts ok d)] at start
  have finish := footprint ok out lin (by rw [same]; exact start.bit)
  rw [same] at finish
  exact start.replay finish live

-- A change of address must fix every linear position, and only that
-- position may reach it. Reusable evidence is never present in a budget.
def Stable (gs : Grades) (dest : Nat → Nat) :=
  ∀ k, gs[k]? = some .one → ∀ i, dest i = k ↔ i = k

theorem Stable.id (gs : Grades) : Stable gs _root_.id := fun _ _ _ => Iff.rfl

theorem tally_congr {x y : Counts} (same : ∀ i, gs[i]? = some .one → x i = y i) :
    tally gs x = tally gs y := by
  induction gs generalizing x y with
  | nil => rfl
  | cons g gs ih =>
    have tail := ih (x:=Footprint.lower x) (y:=Footprint.lower y)
      (fun i h => same (i+1) h)
    funext j
    by_cases h : g = .one
    · have first := same 0 (by simp [h])
      cases j <;> simp [tally,h,tail,first]
    · simp [tally,h,tail]

-- Necessity as well as sufficiency. An incoming read that can run
-- cannot be replaced by a distinct linear read, even when the types
-- and grades agree and both hypotheses are initially available.
theorem read_iff {i j q g h} (ok : Fits gs Γ)
    (left : Of Γ (.var i) a) (right : Of Γ (.var j) a)
    (src : gs[i]? = some g) (dst : gs[j]? = some h)
    (pass : run (budgetFlow q gs left) s = some r) :
    run (budgetFlow q gs right) s = some r ↔ i = j ∨ g = .many ∧ h = .many := by
  have path {k} (proof : Of Γ (.var k) a) :
      Path (budgetFlow q gs proof) (tally gs (uses (.var k))) := by
    cases proof with
    | hyp hit => exact counts ok (.hyp hit)
  constructor
  · intro finish
    by_cases same : i = j
    · exact .inl same
    have nonzero {k : Nat} {g : Grade} (hit : gs[k]? = some g) : g ≠ .zero :=
      fun e => ok.valid (e ▸ List.mem_of_getElem? hit)
    have equal (k) (lin : gs[k]? = some .one) :
        uses (.var i) k = uses (.var j) k := by
      have before := balance pass (path left) (index gs k)
      have after := balance finish (path right) (index gs k)
      rw [tally_at lin] at before after
      omega
    have ng := nonzero src
    have nh := nonzero dst
    refine .inr ⟨?_,?_⟩
    · cases g with
      | many => rfl
      | zero => contradiction
      | one => simpa [uses,Ne.symm same] using equal i src
    · cases h with
      | many => rfl
      | zero => contradiction
      | one => simpa [uses,same] using equal j dst
  · cases left
    cases right
    rintro (rfl | ⟨rfl,rfl⟩)
    · exact pass
    · simp [budgetFlow,evidence,compact,lookup,Nat.mul_comm _ 2,(field src).1,run] at pass
      simpa [budgetFlow,evidence,compact,lookup,Nat.mul_comm _ 2,(field dst).1,run] using pass

-- Reusable constructors check every premise with no linear resources.
def Independent (gs : Grades) (m : Term) :=
  ∀ i : Nat, gs[i]? = some .one → uses m i = 0

theorem independent_app {n} :
    Independent gs (.app m n) ↔ Independent gs m ∧ Independent gs n := by
  simp [Independent,uses,forall_and]

theorem Independent.eval {dest} (free : Independent gs m) (e : EvalAt dest m v)
    (fixed : Stable gs dest) : Independent gs v := by
  induction e with
  | @hyp i =>
    intro j hit
    simpa only [uses,fixed j hit] using free j hit
  | lit | lam => exact free
  | app _ _ _ first second third =>
    obtain ⟨l,r⟩ := independent_app.mp free
    apply third
    intro i hit
    rw [substitution_uses,second r i hit,Nat.mul_zero,Nat.add_zero]
    exact first l i hit

theorem many_iff (ok : Fits gs Γ) (d : Of Γ m a) :
    run (budgetFlow .many gs d) [] = some [] ↔ Independent gs m := by
  induction d generalizing gs with
  | @hyp _ i _ h =>
    obtain ⟨q,hit,nz⟩ := ok.atIndex h
    simp only [budgetFlow,compact,evidence,lookup,Nat.mul_comm _ 2,(field hit).1]
    cases q with
    | zero => contradiction
    | one =>
      have absent : ¬ Independent gs (.var i) := fun w => by simpa [uses] using w i hit
      simp [run,absent]
    | many =>
      simp only [run,true_iff]
      intro j h
      have ne : i ≠ j := by rintro rfl; simp [hit] at h
      simp [uses,ne]
  | lit => simp [budgetFlow,evidence,compact,run,Independent,uses]
  | app _ _ l r =>
    change run (.seq (.many (budgetFlow .many gs _)) (.many (budgetFlow .many gs _))) [] = _ ↔ _
    rw [independent_app,← l ok,← r ok]
    simp [run]
    split <;> simp_all
  | @lam a _ _ _ body ih =>
    change run (.many (budgetFlow .many (.many::gs) body)) [] = _ ↔ _
    simp [run]
    rw [ih (ok.push (by decide) a)]
    constructor
    · exact fun h i hit => h (i+1) hit
    · intro h i hit
      cases i with
      | zero => simp at hit
      | succ i => exact h i hit

theorem many_exec (ok : Fits gs Γ) (d : Of Γ m a) (free : Independent gs m) :
    run (budgetFlow .many gs d) s = some s := by
  obtain ⟨mask,used,fit⟩ := Footprint.extract ((many_iff ok d).mpr free)
  have empty : mask = Footprint.zero := by
    funext i
    simpa [Footprint.zero,units] using fit i
  subst mask
  exact Footprint.Uses.skip.replay used rfl

#print axioms read_iff
#print axioms tally_congr
#print axioms linear_iff
#print axioms tally_at
#print axioms transport_usage
#print axioms many_iff
end No.Stlc.Hoas
