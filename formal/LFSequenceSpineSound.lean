import LFSequenceSpine
import LFSequenceSchemaSound

namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry Derives)
open LFRelative.Sequence (History scope)

variable {ds : Array Entry} {start stop : Nat} {goal ty t : Raw} {xs : Requests}

abbrev Satisfied (ds : Array Entry) (past : History) (start stop : Nat) (xs : Requests) :=
  ∀ p ∈ xs, start+p.1 < stop → p.2 < stop+3 →
    EventText.Join (scope ds past).env (.atom (start+3+p.1)) (.atom p.2)

theorem matches_goal (past : History) {nested : Bool}
    (ok : matchSpines start stop nested goal ty = some xs)
    (satisfied : Satisfied ds past start stop xs) :
    EventText.Join (scope ds past).env goal ty := by
  induction goal,ty using matchSpines.induct generalizing xs with
  | case1 | case7 => exact ⟨_,.refl,.refl⟩
  | case2 i j ne => simp [matchSpines,ne] at ok
  | case3 f i g j ih =>
    rw [matchSpines] at ok
    obtain ⟨ys,hit,r⟩ := Option.bind_eq_some_iff.mp ok
    split at r
    · subst j; cases r
      obtain ⟨m,x,y⟩ := ih hit satisfied
      exact ⟨_,.app x .refl,.app y .refl⟩
    obtain ⟨_,bounds,r⟩ := Option.bind_eq_some_iff.mp r
    simp [guard] at bounds
    split at r
    · cases r
      rw [Satisfied,List.forall_mem_cons] at satisfied
      obtain ⟨m,x,y⟩ := ih hit satisfied.2
      have ends := satisfied.1 (by dsimp; omega) (by dsimp; omega)
      dsimp only at ends
      rw [show start+3+(i-(start+3))=i by omega] at ends
      obtain ⟨_,a,b⟩ := ends
      exact ⟨_,.app x a,.app y b⟩
    simp [guard,Option.bind_eq_some_iff] at r
    obtain ⟨_,rfl⟩ := r
    rw [Satisfied,List.forall_mem_cons] at satisfied
    obtain ⟨m,x,y⟩ := ih hit satisfied.2
    have ends := satisfied.1 (by dsimp; omega) (by dsimp; omega)
    dsimp only at ends
    rw [show start+3+(j-(start+3))=j by omega] at ends
    obtain ⟨_,b,a⟩ := ends
    exact ⟨_,.app x a,.app y b⟩
  | case4 f h x g k y head arg =>
    simp [matchSpines,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,fs,hf,as,ha,rfl⟩ := ok
    rw [Satisfied,List.forall_mem_append] at satisfied
    obtain ⟨_,l,r⟩ := head hf satisfied.2
    obtain ⟨_,a,b⟩ := arg ha satisfied.1
    exact ⟨_,.app l a,.app r b⟩
  | case5 f i g j ih =>
    rw [matchSpines] at ok
    obtain ⟨_,same,rest⟩ := Option.bind_eq_some_iff.mp ok
    have eq : i = j ∧ i < 2^256 := by simpa [guard] using same
    obtain ⟨rfl,_⟩ := eq
    obtain ⟨_,l,r⟩ := ih rest satisfied
    exact ⟨_,.app l .refl,.app r .refl⟩
  | case6 q a b r x y l k =>
    simp [matchSpines,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨rfl,as,first,bs,second,rfl⟩ := ok
    rw [Satisfied,List.forall_mem_append] at satisfied
    obtain ⟨_,l₁,l₂⟩ := l first satisfied.1
    obtain ⟨_,r₁,r₂⟩ := k second satisfied.2
    exact ⟨_,.pi l₁ r₁,.pi l₂ r₂⟩
  | case8 t x n m a u p c => rw [matchSpines.eq_7 _ _ _ _ _ n m a u p c] at ok; contradiction

open EventText.CoreReduct (dimensions)
variable {s next : Spine} {j fuel left : Nat}

-- A successful push records exactly the tagged product consumed and
-- the original instantiated codomain. The remaining tags belong to
-- the codomain, even when the consumed domain contains more products.
def Spine.Progress (ds : Array Entry) (start stop : Nat) (s : Spine) (j : Nat)
    (next : Spine) :=
  ∃ q a body tag tail shape tags actual asks,
    s.ty = .pi q a body ∧ s.binders = tag :: tail ∧ (tag ∈ ["arrow","pi","implicit"]) ∧
    LFRelative.Readback.split a tail = some (shape,tags) ∧
    Schema.prior ds stop j = some actual ∧ matchType start stop a actual = some asks ∧
    next = ⟨.app s.term (.atom j),Eliminators.instantiate [.atom j] 0 body,asks ++ s.needs,
      tags,s.depth+1⟩ ∧ next.depth ≤ 256 ∧
    (dimensions next.ty).1 ≤ 32768 ∧ (dimensions next.ty).2 ≤ 256

theorem Spine.push_ok {out : Option Spine}
    (hit : s.push ds start stop j fuel = some (out,left)) :
    left < fuel ∧ ∀ next, out = some next → Progress ds start stop s j next := by
  unfold push at hit
  split at hit <;> try contradiction
  rename_i f
  split at hit
  · rename_i q a body prod
    obtain ⟨⟨n,paid⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i tags asks arg
      obtain ⟨_,depth,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨ty,r⟩,subst,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      obtain ⟨eq,small,low,spent⟩ := LFRelative.Meter.subst_ok subst
      have d : s.depth < 256 := by simpa [guard] using depth
      refine ⟨by omega,?_⟩
      intro next same
      cases Option.some.inj same
      unfold argument at arg
      split at arg <;> try contradiction
      rename_i tag tail binders
      obtain ⟨_,visible,arg⟩ := Option.bind_eq_some_iff.mp arg
      simp [Option.bind_eq_some_iff] at arg
      obtain ⟨shape,_,seen,actual,get,matched,rfl⟩ := arg
      subst ty
      refine ⟨q,a,body,tag,tail,shape,_,_,_,prod,binders,?_,seen,get,matched,rfl,d,small,low⟩
      unfold guard at visible
      split at visible <;> first | assumption | contradiction
    · cases rest; exact ⟨by omega,by simp⟩
  · cases hit; exact ⟨Nat.lt_succ_self _,by simp⟩

private theorem earlier (hit : Schema.prior ds stop j = some ty) :
    LFRelative.InScope stop (.atom j) := by
  have lt : j < stop + 3 := by
    obtain _|_|_|j := j
    · omega
    · omega
    · omega
    have read := Schema.prior_ok hit
    simp [LFRelative.arrayPrefix] at read
    omega
  simpa [LFRelative.InScope,Eliminators.refs] using lt

def Spine.Typed (ds : Array Entry) (start stop : Nat) (s : Spine) :=
  LFRelative.InScope stop s.term ∧
  ∀ past : History, past.size = stop → Satisfied ds past start stop s.needs →
    ∃ u, Derives (scope ds past) s.term s.ty u ∧ Usage.run u [] = some []

theorem beginAt_ok (hit : beginAt ds stop j = some s) :
    s.term = .atom j ∧ Spine.Typed ds start stop s := by
  simp [beginAt,Option.bind_eq_some_iff] at hit
  obtain ⟨a,read,d,_,rfl⟩ := hit
  refine ⟨rfl,earlier read,?_⟩
  intro past sz _
  subst stop
  exact ⟨_,.global (Schema.prior_ok read),rfl⟩

theorem Spine.Progress.typed (step : Progress ds start stop s j next)
    (prev : Typed ds start stop s) : Typed ds start stop next := by
  obtain ⟨q,a,body,_,_,_,_,_,_,prod,_,_,_,read,arg,rfl,_⟩ := step
  constructor
  · simpa [LFRelative.InScope,Eliminators.refs,List.mem_append,or_imp,forall_and]
      using And.intro prev.1 (earlier read)
  intro past sz conditions
  subst stop
  obtain ⟨here,rest⟩ := List.forall_mem_append.mp conditions
  obtain ⟨u,fn,usage⟩ := prev.2 past rfl rest
  rw [prod] at fn
  obtain ⟨v,l,r⟩ := matches_goal past arg here
  have actual := Derives.global (σ:=scope ds past) (Schema.prior_ok read)
  refine ⟨_,.app fn (.convert actual ⟨v,r,l⟩),?_⟩
  rw [Usage.run,usage]
  cases q <;> rfl

-- The structural path erases the allowance while keeping the precise
-- term, tagged arguments, residual types and conversion obligations.
inductive Spine.Path (ds : Array Entry) (start stop : Nat) : Raw → Spine → Prop where
  | root {j s} : beginAt ds stop j = some s → Path ds start stop (.atom j) s
  | app {t s j next} : Path ds start stop t s → Progress ds start stop s j next →
      Path ds start stop (.app t (.atom j)) next

theorem Spine.Path.checked (path : Path ds start stop t s) :
    s.term = t ∧ Typed ds start stop s := by
  induction path with
  | root hit => exact beginAt_ok hit
  | app _ step ih =>
    refine ⟨?_,step.typed ih.2⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    simp [ih.1]

private theorem replay_ok (hit : Spine.replay ds start stop t fuel = some (s,left)) :
    left ≤ fuel ∧ Spine.Path ds start stop t s := by
  induction t generalizing s left with
  | atom i =>
    rw [Spine.replay] at hit
    obtain ⟨a,read,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    exact ⟨Nat.le_refl _,.root read⟩
  | app fn x ih _ =>
    cases x <;> try contradiction
    rw [Spine.replay] at hit
    obtain ⟨⟨prev,n⟩,prior,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,step,done⟩ := Option.bind_eq_some_iff.mp rest
    split at done <;> try contradiction
    cases done
    obtain ⟨before,path⟩ := ih prior
    obtain ⟨lower,more⟩ := Spine.push_ok step
    exact ⟨Nat.le_trans (Nat.le_of_lt lower) before,.app path (more _ rfl)⟩
  | _ => contradiction

theorem inferSpine_path (hit : inferSpine ds start stop t fuel = some (s,left)) :
    left < fuel ∧ Spine.Path ds start stop t s := by
  obtain ⟨n,_,replay⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨spent,ok⟩ := replay_ok replay
  exact ⟨Nat.lt_of_le_of_lt spent n.property,ok⟩

theorem inferSpine_ok (hit : inferSpine ds start stop t fuel = some (s,left)) :
    left < fuel ∧ s.term = t ∧ Spine.Typed ds start stop s := by
  have ⟨spent,path⟩ := inferSpine_path hit
  exact ⟨spent,path.checked⟩

theorem inferSpine_typed (past : History) (sz : past.size = stop)
    (hit : inferSpine ds start stop t fuel = some (s,left))
    (ok : Satisfied ds past start stop s.needs) :
    ∃ u, Derives (scope ds past) t s.ty u ∧ Usage.run u [] = some [] := by
  obtain ⟨_,rfl,typed⟩ := inferSpine_ok hit
  exact typed.2 past sz ok

#print axioms matches_goal
#print axioms Spine.push_ok
#print axioms Spine.Progress.typed
#print axioms inferSpine_path
#print axioms inferSpine_ok
#print axioms inferSpine_typed
end No.LFSequencePlan
