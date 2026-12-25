import MixedMethod

/- Contract an application using the indexed evidence itself. Its
   annotations can survive a prior substitution even when the raw
   operand no longer occurs at any node of the source graph. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)
open Eliminators (instantiate)

def betaReady : Proof → Bool
  | .convert _ p => betaReady p
  | .app _ d _ y => d != .base .nat || (quotedNatural y).isSome
  | _ => true

-- A derived grade-zero argument can have been normalized. Read the
-- written operand for substitution so that its syntax is preserved.
def betaProof (ks : Roles) (x : Raw) : Proof → Option Proof
  | .convert a p => (betaProof ks x p).map (.convert a)
  | p@(.app _ d _ y) =>
    if d = .base .nat then do appendIndex some (← quotedNatural y) p
    else appendObject some p
  | p@(.atNat ..) => do appendIndex some (← readIx ks (← parseIndex x)) p
  | p => appendParameter some p

private theorem quoted_view {ks t e v} (input : View ks t e) (hit : quotedNatural e = some v) :
    ∃ y, t = indexRaw y ∧ readIx ks y = some v ∧ ∀ grades, e.flow grades = v.flow grades := by
  induction input <;> simp [quotedNatural] at hit
  case natural read => subst v; exact ⟨_,rfl,read,fun _ => rfl⟩
  case convert ih =>
    obtain ⟨y,rfl,read,same⟩ := ih hit
    exact ⟨y,rfl,read,same⟩

private abbrev Fits (ks : Roles) :=
  Proof.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index)

theorem beta_view {ks body x e objects grades goal}
    (ready : betaReady e) (view : View ks (.app (.lam body) x) e)
    (ok : Index.check objects goal e) (fit : Fits ks e) :
    ∃ u, betaProof ks x e = some u ∧ View ks (Eliminators.instantiate [x] 0 body) u ∧
      Index.check objects goal u ∧ Fits ks u ∧ Simulates (e.flow grades) (u.flow grades) := by
  generalize src : Raw.app (.lam body) x = t at view
  induction view generalizing goal
  case natural t => rename_i raw _; cases raw <;> cases src
  case convert a _ ih =>
    simp only [Index.check,Fits,Proof.fitsIn,Bool.and_eq_true] at ok fit
    obtain ⟨u,done,raw,typed,bounds,use⟩ := ih ready ok.2 fit.2 src
    exact ⟨_,by rw [betaProof,done]; rfl,.convert raw,
      Bool.and_eq_true_iff.mpr ⟨ok.1,typed⟩,Bool.and_eq_true_iff.mpr ⟨fit.1,bounds⟩,use⟩
  all_goals cases src
  case app =>
    rename_i ks f y q d fn _ operand _
    simp only [Index.check,Fits,Proof.fitsIn,Bool.and_eq_true] at ok fit
    by_cases nat : d = .base .nat
    · subst d
      have present : (quotedNatural y).isSome := by simpa [betaReady] using ready
      obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp present
      obtain ⟨_,rfl,read,same⟩ := quoted_view operand hit
      rw [arrow,if_pos rfl] at ok
      obtain ⟨z,done,raw,typed,bounds,use⟩ :=
        next_valid (goal:=goal) (tag:=none) (grades:=grades) read fn ok.1 fit.1.2 rfl
      refine ⟨z,?_,raw,typed,bounds,?_⟩
      · rw [betaProof,if_pos rfl,hit]
        exact done
      · rw [Proof.flow,same]
        exact use
    · rw [arrow,if_neg nat] at ok
      obtain ⟨z,done,raw,typed,bounds,use⟩ :=
        object_valid (grades:=grades) nat fn operand ok.1 ok.2 fit.1.2 fit.2 fit.1.1
      exact ⟨z,by rw [betaProof,if_neg nat]; exact done,raw,typed,bounds,use⟩
  case atNat =>
    rename_i ks f written u v q b read same fn _
    simp only [Index.check,Fits,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    obtain ⟨rfl,checked⟩ := ok
    have eq : u.normal = v.normal := same.elim (congrArg Ix.normal) And.right
    obtain ⟨z,done,raw,typed,bounds,use⟩ := next_valid
      (goal:=normal (inst b v)) (tag:=some b) (grades:=grades) read fn checked fit.1.2
      ⟨rfl,(inst_congr rfl eq).symm,fit.1.1⟩
    refine ⟨z,?_,raw,typed,bounds,?_⟩
    · rw [betaProof,show parseIndex (indexRaw written) = some written from parseIndex_iff.mpr rfl]
      simpa only [Option.bind_eq_bind,Option.bind_some,read] using done
    · rcases same with rfl | ⟨rfl,_⟩
      · exact use
      · intro budget residual paid
        apply use
        simpa [Proof.flow,Quantitative.arg,run] using paid
  case atTy =>
    rename_i ks f a b fn _ _
    simp only [Index.check,Fits,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    obtain ⟨rfl,checked⟩ := ok
    obtain ⟨z,done,raw,typed,bounds,same⟩ := specialize_at (x:=x) (grades:=grades)
      (k:=.typeVar) (w:=0) (View.binder fn) checked fit.2 fit.1.1 fit.1.2 rfl
    rw [TypeSubst.type_zero] at typed
    exact ⟨z,by simp only [betaProof,appendParameter,Option.bind_some]; exact done,raw,typed,bounds,
      Simulates.of_eq (congrArg run same)⟩
  case atMotive =>
    rename_i ks f k p b fn _ _
    simp only [Index.check,Fits,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    obtain ⟨⟨rfl,width⟩,checked⟩ := ok
    obtain ⟨z,done,raw,typed,bounds,same⟩ := specialize_at (x:=x) (grades:=grades)
      (k:=.motive) (View.binder fn) checked fit.2 fit.1.1 fit.1.2 rfl
    rw [TypeSubst.motive_zero _ width] at typed
    exact ⟨z,by simp only [betaProof,appendParameter,width,if_true,Option.bind_some]; exact done,
      raw,typed,bounds,Simulates.of_eq (congrArg run same)⟩

#print axioms beta_view

-- A substituted type argument need not have a graph node. Here a
-- natural proof must still be readable as an arithmetic expression.
def resumable (env : Layout) (x : Raw) : Bool :=
  ((parseIndex x).bind (readIx env.roles)).isSome ||
    erasedField env.roles x || (stableShape env x).knownObject

private theorem can_beta {env : Layout} {objects : List Ty} {x b e goal}
    (allowed : resumable env x) (slots : objects.map shape = env.slots)
    (src : View env.roles (.app (.lam b) x) e) (ok : Index.check objects goal e) :
    betaReady e := by
  obtain ⟨ks,slots'⟩ := env
  obtain rfl : objects.map shape = slots' := slots
  change View ks (.app (.lam b) x) e at src
  generalize raw : Raw.app (.lam b) x = t at src
  induction src generalizing goal
  case natural => rfl
  case convert ih => exact ih (Bool.and_eq_true_iff.mp ok).2 allowed raw
  all_goals cases raw
  all_goals try rfl
  case app =>
    rename_i inner fn arg q d head _ operand _
    by_cases nat : d = .base .nat
    · subst d
      simp only [resumable,Bool.or_eq_true] at allowed
      rcases allowed with (ix|erased)|obj
      · obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ix
        obtain ⟨_,parsed,read⟩ := Option.bind_eq_some_iff.mp hit
        obtain rfl := parseIndex_iff.mp parsed
        simp [betaReady,View.quoted operand read]
      · exact (erased_not_term erased operand).elim
      · exact (Shape.excludes_nat (View.stable operand (Bool.and_eq_true_iff.mp ok).2) obj rfl).elim
    · simp [betaReady,nat]

theorem Motion.beta {env : Layout} {x} (allowed : resumable env x) (body objects grades) :
    Motion env (.app (.lam body) x) (instantiate [x] 0 body)
      (betaProof env.roles x) objects grades := by
  intro goal p slots view check fit
  exact beta_view (grades:=grades) (can_beta allowed slots view check) view check fit

#print axioms Motion.beta
end No.EventText.MixedReduct

/- Push a selected motion through its caller. Conversions preserve the
   source annotations. Projecting a converted pair carries only the
   conversion belonging to the selected component. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)

def carry (f : Demand) (act : Proof → Option Proof) := keepConversions (frame f act)

private def component (side : Bool) : Proof → Option Proof
  | .pair l r => some (if side then l else r)
  | .convert (.both a b) p => (component side p).map (.convert (if side then a else b))
  | _ => none

def chooseSide (side : Bool) := keepConversions fun
  | .fst _ p => if side then component true p else none
  | .snd _ p => if side then none else component false p
  | _ => none

variable {env : Layout} {x y : Raw} {act : Proof → Option Proof}
  {objects : List Ty} {grades : Grades}

theorem Motion.conversions (core : ∀ {a p}, objects.map shape = env.slots →
    View env.roles x p → Index.check objects a p → Scoped env.roles p →
    (∀ b q, p ≠ .convert b q) →
    ∃ q, act p = some q ∧ View env.roles y q ∧ Index.check objects a q ∧ Scoped env.roles q ∧
      Simulates (p.flow grades) (q.flow grades)) :
    Motion env x y (keepConversions act) objects grades := by
  intro a p slots src ok fit
  induction p generalizing a
  case convert t p ih =>
    cases src with
    | convert body =>
      simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true] at ok fit
      obtain ⟨q,hit,view,typed,bound,used⟩ := ih body ok.2 fit.2
      exact ⟨_,by rw [keepConversions,hit]; rfl,.convert view,Bool.and_eq_true_iff.mpr ⟨ok.1,typed⟩,
        Bool.and_eq_true_iff.mpr ⟨fit.1,bound⟩,used⟩
  all_goals exact core slots src ok fit (by simp)

private theorem both_normal {a b c : Ty} (eq : normal c = normal (.both a b)) :
    ∃ l r, c = .both l r ∧ normal l = normal a ∧ normal r = normal b := by
  cases c <;> simp [normal] at eq
  · unfold arrow at eq; split at eq <;> contradiction
  · exact ⟨_,_,rfl,eq⟩

private theorem project {ks : Roles} {l r : Raw} {p : Proof} {a b : Ty}
    (v : View ks (.pair l r) p) (ok : Index.check objects (.both a b) p)
    (fit : Scoped ks p) (side : Bool) (grades : Grades) :
    ∃ q, component side p = some q ∧ View ks (if side then l else r) q ∧
      Index.check objects (if side then a else b) q ∧ Scoped ks q ∧
      Simulates (p.flow grades) (q.flow grades) := by
  generalize src : Raw.pair l r = t at v
  induction v generalizing a b
  case natural => rename_i _ written _ _; cases written <;> cases src
  case convert =>
    rename_i ks e c raw ih
    simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    obtain ⟨m,n,rfl,left,right⟩ := both_normal ok.1
    obtain ⟨q,hit,v,valid,scope,used⟩ := ih ok.2 fit.2 src
    refine ⟨_,by rw [component,hit]; rfl, .convert v,?_,?_,used⟩
    · apply Bool.and_eq_true_iff.mpr
      exact ⟨decide_eq_true_iff.mpr (by cases side; exact right; exact left),valid⟩
    · simp only [Ty.fitsIn,Bool.and_eq_true] at fit
      apply Bool.and_eq_true_iff.mpr
      exact ⟨by cases side; exact fit.1.2; exact fit.1.1,scope⟩
  all_goals cases src
  case pair =>
    simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true] at ok fit
    cases side
    · exact ⟨_,rfl,by assumption,ok.2,fit.2,Simulates.right _ _⟩
    · exact ⟨_,rfl,by assumption,ok.1,fit.1,Simulates.left _ _⟩

theorem Motion.choose (env objects grades side l r) :
    Motion env (.proj side (.pair l r)) (if side then l else r) (chooseSide side) objects grades := by
  refine Motion.conversions ?_
  intro a p _ v ok fit bare
  generalize src : Raw.proj side (.pair l r) = t at v
  cases v
  case natural => rename_i written _ _; cases written <;> cases src
  case convert => exact (bare _ _ rfl).elim
  all_goals cases src
  case fst =>
    rename_i b body
    exact project (a:=a) (b:=b) body ok (Bool.and_eq_true_iff.mp fit).2 true grades
  case snd =>
    rename_i b body
    exact project (a:=b) (b:=a) body ok (Bool.and_eq_true_iff.mp fit).2 false grades

theorem Motion.wrap (hot : ¬ MethodStep.inert false x)
    (step : Motion env x y act objects grades) (f : Demand) (outer : f.outer) :
    Motion env (f.fill x) (f.fill y) (carry f act) objects grades := by
  refine Motion.conversions ?_
  intro a p slots v ok fit bare
  generalize src : f.fill x = t at v
  cases v
  case convert => exact (bare _ _ rfl).elim
  case natural =>
    have inert : MethodStep.inert false (f.fill x) := by
      rw [src]
      exact MethodStep.erased_inert .index
    cases f <;> simp [Demand.outer,Demand.fill,MethodStep.inert] at outer inert
    all_goals exact (hot (by first | exact inert | exact inert.1)).elim
  all_goals cases f <;> cases src <;> try contradiction
  all_goals simp only [Index.check,Scoped,Proof.fitsIn,Bool.and_eq_true] at ok fit
  case app =>
    rename_i sx sf
    obtain ⟨_,hit,body,valid,scope,used⟩ := step slots sf ok.1 fit.1.2
    refine ⟨_,by simp only [frame,hit]; rfl,.app body sx,?_,?_,used.after _⟩
    · exact Bool.and_eq_true_iff.mpr ⟨valid,ok.2⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩
  case atNat =>
    rename_i eq read sf
    obtain ⟨_,hit,body,valid,scope,used⟩ := step slots sf ok.2 fit.1.2
    refine ⟨_,by simp only [frame,hit]; rfl,.atNat body read eq,?_,?_,used.after _⟩
    · exact Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩
  case atTy =>
    rename_i _ sf
    obtain ⟨_,hit,body,valid,scope,used⟩ := step slots sf ok.2 fit.2
    exact ⟨_,by simp only [frame,hit]; rfl,.atTy body trivial,Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,scope⟩,used⟩
  case atMotive =>
    rename_i _ sf
    obtain ⟨_,hit,body,valid,scope,used⟩ := step slots sf ok.2 fit.2
    exact ⟨_,by simp only [frame,hit]; rfl,.atMotive body trivial,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ok.1,valid⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,scope⟩,used⟩
  case fst =>
    rename_i ss
    obtain ⟨_,hit,body,valid,scope,used⟩ := step slots ss ok fit.2
    exact ⟨_,by simp only [frame,hit]; rfl,.fst body,valid,Bool.and_eq_true_iff.mpr ⟨fit.1,scope⟩,used⟩
  case snd =>
    rename_i ss
    obtain ⟨_,hit,body,valid,scope,used⟩ := step slots ss ok fit.2
    exact ⟨_,by simp only [frame,hit]; rfl,.snd body,valid,Bool.and_eq_true_iff.mpr ⟨fit.1,scope⟩,used⟩
  case cases =>
    rename_i sl sr ss
    obtain ⟨_,hit,body,valid,scope,used⟩ := step slots ss ok.1.1 fit.1.1.2
    refine ⟨_,by simp only [frame,hit]; rfl,.cases body sl sr,?_,?_,used.after _⟩
    · simp only [Index.check,Bool.and_eq_true]; exact ⟨⟨valid,ok.1.2⟩,ok.2⟩
    · simp only [Scoped,Proof.fitsIn,Bool.and_eq_true]
      exact ⟨⟨⟨fit.1.1.1,scope⟩,fit.1.2⟩,fit.2⟩

#print axioms Motion.choose
#print axioms Motion.wrap
end No.EventText.MixedReduct
