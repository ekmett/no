import LFSequenceSpine
import LFSequenceCallbackSound
import LFSequenceNumeralSound

namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open ChoiceRelation.Resolved (Comparison PairTest)
open LFRelative (Entry Derives)
open LFRelative.Sequence (History scope)

variable {ds : Array Entry} {start stop : Nat} {goal ty t : Raw} {xs : Requests}

abbrev Guards (ds : Array Entry) (past : History) (start _stop : Nat) (gs : List Condition) :=
  ∀ t ∈ gs, match t with
  | .unary g => ∃ n, n < 2^256 ∧ g.test.accept n ∧
      Eliminators.Forward (scope ds past).env (.atom (start+3+g.row)) (.num n)
  | .binary g => ∃ m n, m < 2^256 ∧ n < 2^256 ∧ g.test.accept m n ∧
      Eliminators.Forward (scope ds past).env (.atom (start+3+g.x)) (.num m) ∧
      Eliminators.Forward (scope ds past).env (.atom (start+3+g.y)) (.num n)

private theorem guardRow_ok (past : History) (sz : past.size = stop) {i row : Nat}
    (hit : guardRow ds start stop i = some row) :
    Derives (scope ds past) (.atom i) .nat .skip ∧ start+3+row = i := by
  simp [guardRow,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨lo,_⟩,typed,rfl⟩ := hit
  subst stop
  exact ⟨.global (Schema.prior_ok typed),by omega⟩

private theorem namedGuard_ok (past : History) (sz : past.size = stop)
    {i n : Nat} {test : Comparison} {gs : List Condition}
    (hit : namedGuard ds start stop i n test = some gs) (sat : Guards ds past start stop gs) :
    Derives (scope ds past) (.atom i) .nat .skip ∧ n < 2^256 ∧
    ∃ m, m < 2^256 ∧ test.accept m ∧
      Eliminators.Forward (scope ds past).env (.atom i) (.num m) := by
  simp [namedGuard,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨small,_,read,rfl⟩ := hit
  obtain ⟨typed,eq⟩ := guardRow_ok past sz read
  exact ⟨typed,small,by simpa only [eq] using sat _ (.head _)⟩

private theorem pairGuard_ok (past : History) (sz : past.size = stop)
    {i j : Nat} {test : PairTest} {gs : List Condition}
    (hit : pairGuard ds start stop i j test = some gs) (sat : Guards ds past start stop gs) :
    Derives (scope ds past) (.atom i) .nat .skip ∧ Derives (scope ds past) (.atom j) .nat .skip ∧
    ∃ m n, m < 2^256 ∧ n < 2^256 ∧ test.accept m n ∧
      Eliminators.Forward (scope ds past).env (.atom i) (.num m) ∧
      Eliminators.Forward (scope ds past).env (.atom j) (.num n) := by
  simp [pairGuard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,left,_,right,rfl⟩ := hit
  obtain ⟨l,le⟩ := guardRow_ok past sz left
  obtain ⟨r,re⟩ := guardRow_ok past sz right
  exact ⟨l,r,by simpa only [le,re] using sat _ (.head _)⟩

theorem decisionGuards_ok (past : History) (sz : past.size = stop)
    {a : Raw} {gs : List Condition} (hit : decisionGuards ds start stop a = some gs)
    (sat : Guards ds past start stop gs) : Derives (scope ds past) .decide a .skip := by
  unfold decisionGuards at hit
  split at hit
  · obtain ⟨_,small,m,bound,ok,path⟩ := namedGuard_ok past sz hit sat
    exact .convert (.decision (.less bound small (.ltYes (of_decide_eq_true ok))))
      ⟨_,.refl,.app (.app .refl path) .refl⟩
  · obtain ⟨_,small,m,bound,ok,path⟩ := namedGuard_ok past sz hit sat
    exact .convert (.decision (.less small bound (.ltYes (of_decide_eq_true ok))))
      ⟨_,.refl,.app (.app .refl .refl) path⟩
  · obtain ⟨_,small,m,bound,ok,path⟩ := namedGuard_ok past sz hit sat
    exact .convert (.decision (.different bound small (.neYes (of_decide_eq_true ok))))
      ⟨_,.refl,.app (.app .refl path) .refl⟩
  · obtain ⟨_,small,m,bound,ok,path⟩ := namedGuard_ok past sz hit sat
    exact .convert (.decision (.different small bound (.neYes (Ne.symm (of_decide_eq_true ok)))))
      ⟨_,.refl,.app (.app .refl .refl) path⟩
  · obtain ⟨_,_,m,n,bm,bn,ok,left,right⟩ := pairGuard_ok past sz hit sat
    exact .convert (.decision (.less bm bn (.ltYes (of_decide_eq_true ok))))
      ⟨_,.refl,.app (.app .refl left) right⟩
  · obtain ⟨_,_,m,n,bm,bn,ok,left,right⟩ := pairGuard_ok past sz hit sat
    exact .convert (.decision (.different bm bn (.neYes (of_decide_eq_true ok))))
      ⟨_,.refl,.app (.app .refl left) right⟩
  · split at hit <;> try contradiction
    exact .decision (LFRelative.affirmative_ok.mp (by assumption))

#print axioms decisionGuards_ok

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

def Spine.Admitted (ds : Array Entry) (start stop : Nat) (q : Kernel.Grade) (a x : Raw) :=
  ∃ fuel left, admit ds start stop q a x fuel = some (true,left)

private theorem Spine.admit_le {q : Kernel.Grade} {a x : Raw} {pass : Bool}
    (hit : admit ds start stop q a x fuel = some (pass,left)) : left ≤ fuel := by
  unfold admit at hit
  split at hit
  · exact Nat.le_of_lt (callbackCheck_lt hit)
  · exact Nat.le_of_lt (callbackCheck_lt hit)
  · obtain ⟨n,_,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    exact Nat.le_of_lt n.property
  · cases hit; exact Nat.le_refl _

-- A successful push records exactly the tagged product consumed and
-- the original instantiated codomain. The remaining tags belong to
-- the codomain, even when the consumed domain contains more products.
def Spine.Progress (ds : Array Entry) (start stop : Nat) (s : Spine) (x : Raw)
    (next : Spine) :=
  ∃ q a body tag tail shape tags actual asks lits,
    s.ty = .pi q a body ∧ s.binders = tag :: tail ∧ (tag ∈ ["arrow","pi","implicit"]) ∧
    LFRelative.Readback.split a tail = some (shape,tags) ∧
    operandType ds stop a x = some actual ∧ matchDomain start stop a x actual = some (asks,lits) ∧
    next = ⟨.app s.term x,Eliminators.instantiate [x] 0 body,asks ++ s.needs,
      tags,s.depth+1,lits ++ s.literals,obligations ds start stop a x ++ s.guards⟩ ∧ next.depth ≤ 256 ∧
    (dimensions next.ty).1 ≤ 32768 ∧ (dimensions next.ty).2 ≤ 256 ∧
    Admitted ds start stop q a x

variable {x : Raw} {mixed : Bool}

private theorem Spine.compared {a actual : Raw} {cost : Nat}
    {out : Option (Requests × Requests)}
    (hit : compareDomain start stop a x actual mixed cost fuel = some (out,left)) :
    left ≤ fuel ∧ ∀ asks lits, out = some (asks,lits) →
      matchDomain start stop a x actual = some (asks,lits) := by
  unfold compareDomain at hit
  split at hit
  · rename_i ok
    cases hit
    simp [matchDomain,ok]
  · rename_i miss
    cases mixed
    · cases hit; simp
    simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,rfl,rfl⟩ := hit
    simp [matchDomain,miss]

private theorem Spine.step_ok {out : Option Spine}
    (hit : s.step ds start stop x mixed fuel = some (out,left)) :
    left < fuel ∧ ∀ next, out = some next → Progress ds start stop s x next := by
  unfold step at hit
  split at hit <;> try contradiction
  split at hit
  · rename_i q a body prod
    obtain ⟨⟨n,paid⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i tags actual arg
      obtain ⟨⟨opt,k⟩,read,more⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨le,matched⟩ := compared read
      cases opt with
      | none => cases more; exact ⟨by omega,by simp⟩
      | some pair =>
        obtain ⟨asks,lits⟩ := pair
        obtain ⟨_,depth,more⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨⟨pass,l⟩,check,more⟩ := Option.bind_eq_some_iff.mp more
        have enough := admit_le check
        cases pass
        · cases more
          exact ⟨by omega,by simp⟩
        simp only [Bool.not_true,Bool.false_eq_true,if_false,pure_bind] at more
        obtain ⟨⟨ty,r⟩,subst,done⟩ := Option.bind_eq_some_iff.mp more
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
        obtain ⟨⟨shape,seen⟩,get⟩ := arg
        subst ty
        refine ⟨q,a,body,tag,tail,shape,_,_,_,_,prod,binders,?_,seen,get,
          matched asks lits rfl,rfl,d,small,low,_,_,check⟩
        unfold guard at visible
        split at visible <;> first | assumption | contradiction
    · cases rest; exact ⟨by omega,by simp⟩
  · cases hit; exact ⟨Nat.lt_succ_self _,by simp⟩

theorem Spine.push_ok {out : Option Spine}
    (hit : s.push ds start stop j fuel = some (out,left)) :
    left < fuel ∧ ∀ next, out = some next → Progress ds start stop s (.atom j) next :=
  step_ok (mixed:=false) hit

theorem Spine.pushOperand_ok {out : Option Spine}
    (hit : s.pushOperand ds start stop x fuel = some (out,left)) :
    left < fuel ∧ ∀ next, out = some next → Progress ds start stop s x next :=
  step_ok (mixed:=true) hit

-- A successful named step replays with exactly the same remaining work.
theorem Spine.push_preserved
    (hit : s.push ds start stop j fuel = some (some next,left)) :
    s.pushOperand ds start stop (.atom j) fuel = some (some next,left) := by
  unfold push step at hit
  unfold pushOperand step
  cases fuel <;> try contradiction
  cases h : s.ty <;> simp only [h] at hit ⊢ <;> try exact hit
  obtain ⟨m,spent,rest⟩ := Option.bind_eq_some_iff.mp hit
  refine Option.bind_eq_some_iff.mpr ⟨m,spent,?_⟩
  obtain ⟨u,bound,rest⟩ := Option.bind_eq_some_iff.mp rest
  refine Option.bind_eq_some_iff.mpr ⟨u,bound,?_⟩
  dsimp only at rest ⊢
  split at rest <;> try cases rest
  obtain ⟨⟨opt,n⟩,seen,more⟩ := Option.bind_eq_some_iff.mp rest
  cases opt with
  | none => cases more
  | some req =>
    refine Option.bind_eq_some_iff.mpr ⟨(some req,n),?_,more⟩
    unfold compareDomain at seen ⊢
    split at seen
    · exact seen
    · cases seen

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
    Literals ds past start stop s.literals → Guards ds past start stop s.guards →
    ∃ u, Derives (scope ds past) s.term s.ty u ∧ Usage.run u [] = some []

theorem beginAt_ok (hit : beginAt ds stop j = some s) :
    s.term = .atom j ∧ Spine.Typed ds start stop s := by
  simp [beginAt,Option.bind_eq_some_iff] at hit
  obtain ⟨a,read,d,_,rfl⟩ := hit
  refine ⟨rfl,earlier read,?_⟩
  intro past sz _ _ _
  subst stop
  exact ⟨_,.global (Schema.prior_ok read),rfl⟩

private theorem operand {a : Raw} {q : Kernel.Grade}
    (hit : Spine.operandType ds stop a x = some ty)
    (auth : Spine.Admitted ds start stop q a x) :
    LFRelative.InScope stop x ∧
      ∀ past : History, past.size = stop →
        Guards ds past start stop (Spine.obligations ds start stop a x) →
        ∃ u, Derives (scope ds past) x ty u ∧ Usage.run (Quantitative.arg q u) [] = some [] := by
  cases x with
  | atom j =>
    refine ⟨earlier hit,?_⟩
    intro past sz _
    subst stop
    exact ⟨_,.global (Schema.prior_ok hit),by cases q <;> rfl⟩
  | num n =>
    rw [Spine.operandType] at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨by simp [LFRelative.InScope,Eliminators.refs],
      fun _ _ _ => ⟨_,.numeral,by cases q <;> rfl⟩⟩
  | decide =>
    cases hit
    obtain ⟨fuel,left,pass⟩ := auth
    rw [Spine.admit] at pass
    obtain ⟨n,_,done⟩ := Option.bind_eq_some_iff.mp pass
    have allowed := (congrArg Prod.fst (Option.some.inj done))
    obtain ⟨gs,hit⟩ := Option.isSome_iff_exists.mp allowed
    refine ⟨by simp [LFRelative.InScope,Eliminators.refs],?_⟩
    intro past sz valid
    rw [Spine.obligations,hit] at valid
    exact ⟨_,decisionGuards_ok past sz hit valid,by cases q <;> rfl⟩
  | lam | app =>
    cases hit
    obtain ⟨fuel,left,pass⟩ := auth
    rw [Spine.admit] at pass
    exact ⟨((callbackCheck_iff pass).mp rfl).2.2.1,
      fun past sz _ => (callbackCheck_ok past sz pass).2⟩
  | _ => contradiction

private theorem domain (past : History) {ls : Requests}
    (read : Spine.operandType ds stop goal x = some ty)
    (ok : Spine.matchDomain start stop goal x ty = some (xs,ls))
    (sat : Satisfied ds past start stop xs) (nums : Literals ds past start stop ls) :
    EventText.Join (scope ds past).env goal ty := by
  unfold Spine.matchDomain at ok
  split at ok
  · rename_i direct
    cases ok
    unfold Spine.direct at direct
    split at direct
    · cases read; exact ⟨_,.refl,.refl⟩
    · cases read; exact ⟨_,.refl,.refl⟩
    · cases read; exact ⟨_,.refl,.refl⟩
    split at direct
    · rename_i equal
      rw [equal.2]
      exact ⟨_,.refl,.refl⟩
    exact matches_goal past direct sat
  · exact numeralMatch_ok past ok sat nums

theorem Spine.Progress.typed (step : Progress ds start stop s x next)
    (prev : Typed ds start stop s) : Typed ds start stop next := by
  obtain ⟨q,a,body,_,_,_,_,_,_,_,prod,_,_,_,read,arg,rfl,_,_,_,auth⟩ := step
  obtain ⟨seen,typed⟩ := operand read auth
  constructor
  · simpa [LFRelative.InScope,Eliminators.refs,List.mem_append,or_imp,forall_and]
      using And.intro prev.1 seen
  intro past sz conditions nums guards
  obtain ⟨here,rest⟩ := List.forall_mem_append.mp conditions
  obtain ⟨extra,prior⟩ := List.forall_mem_append.mp nums
  obtain ⟨front,back⟩ := List.forall_mem_append.mp guards
  obtain ⟨u,fn,usage⟩ := prev.2 past sz rest prior back
  rw [prod] at fn
  obtain ⟨v,l,r⟩ := domain past read arg here extra
  obtain ⟨_,actual,used⟩ := typed past sz front
  refine ⟨_,.app fn (.convert actual ⟨v,r,l⟩),?_⟩
  rw [Usage.run,usage,Option.bind_some,used]

-- The structural path erases the allowance while keeping the precise
-- term, tagged arguments, residual types and conversion obligations.
inductive Spine.Path (ds : Array Entry) (start stop : Nat) : Raw → Spine → Prop where
  | root {j s} : beginAt ds stop j = some s → Path ds start stop (.atom j) s
  | app {t s x next} : Path ds start stop t s → Progress ds start stop s x next →
      Path ds start stop (.app t x) next

theorem Spine.Path.checked (path : Path ds start stop t s) :
    s.term = t ∧ Typed ds start stop s := by
  induction path with
  | root hit => exact beginAt_ok hit
  | app _ step ih =>
    refine ⟨?_,step.typed ih.2⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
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
    rw [Spine.replay] at hit
    obtain ⟨⟨prev,n⟩,prior,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,step,done⟩ := Option.bind_eq_some_iff.mp rest
    split at done <;> try contradiction
    cases done
    obtain ⟨before,path⟩ := ih prior
    obtain ⟨lower,more⟩ := Spine.pushOperand_ok step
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
    (ok : Satisfied ds past start stop s.needs) (nums : Literals ds past start stop s.literals)
    (sat : Guards ds past start stop s.guards) :
    ∃ u, Derives (scope ds past) t s.ty u ∧ Usage.run u [] = some [] := by
  obtain ⟨_,rfl,typed⟩ := inferSpine_ok hit
  exact typed.2 past sz ok nums sat

-- A hidden index fixes the next premise and the result. Even when
-- the premise constrains an earlier binding to 1, its name survives.
private def sample : Array Entry :=
  #[⟨"p",.pi .many .nat .universe,["arrow"]⟩,
    ⟨"q",.pi .many .nat .universe,["arrow"]⟩,
    ⟨"one",.app (.atom 3) (.num 1),[]⟩,
    ⟨"use",.pi .zero .nat (.pi .one (.app (.atom 3) (.var 0)) (.app (.atom 4) (.var 1))),
      ["implicit","arrow"]⟩,
    ⟨"n",.nat,[]⟩]

private def replaySample (i : Raw) :=
  let t := Raw.app (.app (.atom 6) i) (.atom 5)
  (inferSpine sample 4 5 t 10000).map fun (s,_) => (s.term,s.ty,s.literals,s.binders)

#guard replaySample (.num 1) ==
  some (.app (.app (.atom 6) (.num 1)) (.atom 5),.app (.atom 4) (.num 1),[],[])
#guard replaySample (.atom 7) ==
  some (.app (.app (.atom 6) (.atom 7)) (.atom 5),.app (.atom 4) (.atom 7),[(0,1)],[])
#guard (replaySample (.num 2)).isNone
#guard (replaySample (.atom 8)).isNone
#guard (Spine.operandType sample 5 .nat (.num (2^256))).isNone
#guard (inferSpine sample 4 5 (.app (.app (.atom 6) (.num 1)) (.num 1)) 10000).isNone

-- The lexical slot survives until its actual choice is known. Changing
-- the orientation changes which choices work, never the slot number.
private def eligible (a : Raw) (key : Nat) :=
  (decisionGuards sample 4 5 a).any fun gs => gs.all fun
    | .unary g => g.allows key
    | .binary _ => false

#guard eligible (.app (.app .lt (.num 1)) (.atom 7)) 3
#guard !eligible (.app (.app .lt (.num 1)) (.atom 7)) 2
#guard eligible (.app (.app .lt (.atom 7)) (.num 1)) 1
#guard !eligible (.app (.app .lt (.atom 7)) (.num 1)) 0
#guard !eligible (.app (.app .ne (.atom 7)) (.num 1)) (2^256+1)
#guard !eligible (.app (.app .ne (.num 1)) (.atom 8)) 3
#guard !eligible (.app (.app .lt (.num 1)) (.var 0)) 3

-- The test follows the original argument order. Values here are the
-- actual naturals, after removing the numeric label offset.
private def pairEligible (op : Raw) (i j : Nat) (values : List Nat) : Bool :=
  let ds := sample.push ⟨"m",.nat,[]⟩
  match decisionGuards ds 4 6 (.app (.app op (.atom i)) (.atom j)) with
  | some [.binary g] =>
    (values[g.x]?).any fun m => (values[g.y]?).any fun n => g.test.accept m n
  | _ => false

#guard pairEligible .lt 7 8 [0,1]
#guard !pairEligible .lt 8 7 [0,1]
#guard pairEligible .lt 8 7 [2,1]
#guard pairEligible .ne 8 7 [0,1]
#guard !pairEligible .ne 7 8 [0,0]
#guard !pairEligible .lt 7 8 [2,2]
#guard !pairEligible .ne 7 7 [0,1]
#guard !pairEligible .lt 7 9 [0,1,2]

#print axioms matches_goal
#print axioms Spine.push_preserved
#print axioms Spine.push_ok
#print axioms Spine.pushOperand_ok
#print axioms Spine.Progress.typed
#print axioms inferSpine_path
#print axioms inferSpine_ok
#print axioms inferSpine_typed
end No.LFSequencePlan
