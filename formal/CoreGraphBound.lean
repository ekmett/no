import CoreGraphShape
import RoutingInverse
import ApplicationReadBounds

/- Bound actual selected syntax along every application rule. A choice
   uses one arm. A shared proof occurrence pays once per parent. -/
namespace No.CoreGraph
set_option autoImplicit false
open Core Routing
open Applications (Work measure)
open Index.Dimensions (Dim next join)

def dim : Evidence → Dim
  | .lam x | .fst _ x | .snd _ x => next (dim x)
  | .app _ _ f x | .pair f x => join (dim f) (dim x)
  | _ => (1,1)

variable {Γ : Scope} {a b : Ty} {r : Rule Γ a} {e : Evidence}
    {fuel depth n : Nat} {left : Unit × Nat} {conditional : Bool}

theorem depth_bound (hit : (measure r conditional depth).run fuel = some left)
    (mem : Member r e) : (dim e).2 ≤ depth := by
  induction mem generalizing depth fuel left conditional <;>
    simp only [Applications.measure,StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit <;>
    obtain ⟨mid,hg,paid⟩ := hit <;>
    (have pos : 0 < depth := by cases depth with | zero => cases hg | succ => omega)
  case read => exact pos
  case lam _ ih =>
    split at paid <;>
      simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at paid <;>
      obtain ⟨_,_,child⟩ := paid <;>
      have := ih child <;> simp only [dim,next] <;> omega
  case app _ _ hf hx =>
    split at paid <;>
      simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at paid <;>
      obtain ⟨_,_,_,fn,arg⟩ := paid <;>
      have := hf fn <;> have := hx arg <;> simp only [dim,join] <;> omega
  case pair _ _ hl hr =>
    obtain ⟨_,lh,rh⟩ := paid
    have := hl lh
    have := hr rh
    simp only [dim,join]
    omega
  case left _ ih | right _ ih =>
    obtain ⟨_,_,_,l,r⟩ := paid
    first | have h := ih l; omega | have h := ih r; omega
  all_goals rename_i ih; have := ih paid; simp only [dim,next]; omega


open Applications (spend alternatives handlers eliminate introduce search)

private def Safe (n : Nat) (r : Rule Γ a) :=
  ∀ e, Member r e → Normal e ∧ (dim e).1 ≤ n

private def Neutral (n : Nat) (r : Rule Γ a) :=
  ∀ e, Member r e → Head e ∧ Normal e ∧ (dim e).1 ≤ n+1

private def Contains (n : Nat) (o : Option (Rule Γ a)) :=
  ∀ r, o = some r → Safe n r

private def Cost (credit : Nat) (job : Work (Option (Rule Γ a))) :=
  ∀ {fuel rest o}, job.run fuel = some (o,rest) →
    rest ≤ fuel ∧ Contains (credit + fuel - rest) o

private theorem noneOk (n : Nat) : Contains (Γ:=Γ) (a:=a) n none := fun _ h => nomatch h

private theorem Contains.more {m} {o : Option (Rule Γ a)} (old : Contains n o) (le : n ≤ m) :
    Contains m o := fun _ eq _ mem =>
  ⟨(old _ eq _ mem).1,Nat.le_trans (old _ eq _ mem).2 le⟩

private theorem alt {x y : Option (Rule Γ a)}
    (l : Contains n x) (r : Contains n y) : Contains n (alternatives x y) := by
  cases x with
  | none => cases y <;> exact r
  | some x =>
    cases y with
    | none => exact l
    | some y =>
      intro z eq e mem
      cases eq
      cases mem with
      | left h => exact l _ rfl _ h
      | right h => exact r _ rfl _ h

private theorem tick {out} (hit : (spend 1).run fuel = some out) : out.2 + 1 = fuel := by
  simp [spend,guard] at hit
  split at hit <;> cases hit
  dsimp; omega

private theorem cases_paid {goal : Ty} {sub : (x : Ty) → Work (Option (Rule Γ x))}
    (paid : ∀ x, Cost 0 (sub x)) (t : Rule Γ a) :
    Cost 0 (handlers goal sub a t) := by
  intro f b r done
  unfold handlers at done
  split at done
  · simp only [StateT.run_bind,Option.bind_eq_bind,
      Option.bind_eq_some_iff] at done
    obtain ⟨⟨l,_⟩,first,next⟩ := done
    have h := (paid _ first).1
    cases l with
    | none => cases next; exact ⟨h,noneOk _⟩
    | some l =>
      simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at next
      obtain ⟨⟨u,_⟩,second,eq⟩ := next
      have le := Nat.le_trans (paid _ second).1 h
      cases u with
      | none => cases eq; exact ⟨le,noneOk _⟩
      | some u =>
        cases eq
        refine ⟨le,?_⟩
        intro t h e mem; cases h; cases mem
  cases done; exact ⟨Nat.le_refl _,noneOk _⟩

private theorem introCost {sub : (Δ : Scope) → (x : Ty) → Work (Option (Rule Δ x))}
    (paid : ∀ Δ x, Cost 0 (sub Δ x)) : Cost 1 (introduce (Γ:=Γ) sub a) := by
  intro f b r done
  unfold introduce at done
  split at done <;> simp only [StateT.run_bind,StateT.run_pure,Option.pure_def,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at done
  case h_1 | h_2 =>
    obtain ⟨⟨t,b⟩,hit,rfl,rfl⟩ := done
    obtain ⟨le,ok⟩ := paid _ _ hit
    refine ⟨le,?_⟩
    intro z eq e mem
    obtain ⟨body,atB,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨_,rfl,h⟩ := body_of mem
    obtain ⟨good,size⟩ := ok _ atB _ h
    exact ⟨good,by simp only [dim,next]; omega⟩
  case h_3 =>
    obtain ⟨⟨x,m⟩,l,⟨y,b⟩,r,rfl,rfl⟩ := done
    obtain ⟨le,hx⟩ := paid _ _ l
    obtain ⟨lo,hy⟩ := paid _ _ r
    refine ⟨by omega,?_⟩
    intro z atZ e mem
    cases x with
    | none => contradiction
    | some x =>
      cases y with
      | none => contradiction
      | some y =>
        cases atZ
        cases mem with
        | pair hl hr =>
          obtain ⟨gx,sx⟩ := hx _ rfl _ hl
          obtain ⟨gy,sy⟩ := hy _ rfl _ hr
          exact ⟨⟨gx,gy⟩,by simp only [dim,join]; omega⟩
  case h_4 =>
    obtain ⟨⟨x,m⟩,l,⟨y,b⟩,r,rfl,rfl⟩ := done
    refine ⟨Nat.le_trans (paid _ _ r).1 (paid _ _ l).1,alt ?_ ?_⟩
    all_goals
      intro t eq e mem
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
      cases mem
  case h_5 =>
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨Nat.le_refl _,noneOk _⟩

-- The next elimination visit pays for the outermost head node.
private theorem Neutral.extend {q} {x : Rule Γ a} {fn : Rule Γ (.arr a b (grade q))}
    {m} (h : Neutral n fn) (ok : Safe m x) : Neutral (n+1+m) (.app q fn x) := by
  intro e mem
  cases mem with
  | app f a =>
    obtain ⟨ne,nf,sf⟩ := h _ f
    obtain ⟨na,sa⟩ := ok _ a
    exact ⟨trivial,⟨ne,nf,na⟩,by simp only [dim,join]; omega⟩

private theorem Neutral.proj {p : Rule Γ (.both a b)} (h : Neutral n p) :
    Neutral (n+1) (.fst p) ∧ Neutral (n+1) (.snd p) := by
  constructor <;> intro e mem <;> cases mem
  all_goals
    rename_i inner
    obtain ⟨ne,ok,size⟩ := h _ inner
    exact ⟨trivial,⟨ne,ok⟩,by simp only [dim,next]; omega⟩

private theorem splitCost {goal : Ty} {sub : (x : Ty) → Work (Option (Rule Γ x))}
    {arms : Option ((x : Ty) → Work (Option (Rule Γ x)))}
    (paid : ∀ x, Cost 0 (sub x)) (casesOk : ∀ f, arms = some f → ∀ x, Cost 0 (f x))
    (h : Neutral n r) : Cost n (eliminate goal sub arms a r) := by
  intro f b o run
  induction f using Nat.strongRecOn generalizing a b o n with
  | ind f ih =>
    rw [eliminate,StateT.run_bind] at run
    obtain ⟨z,first,rest⟩ := Option.bind_eq_some_iff.mp run
    have step := tick first
    clear run
    cases arms <;> rw [StateT.run_bind] at rest <;>
      obtain ⟨⟨arm,m⟩,aux,more⟩ := Option.bind_eq_some_iff.mp rest
    all_goals
      have bounds : m ≤ z.2 ∧ Contains (0+z.2-m) arm := by
        first
        | exact cases_paid (casesOk _ rfl) _ aux
        | cases aux; exact ⟨Nat.le_refl _,noneOk _⟩
      obtain ⟨lt,other⟩ := bounds
      clear rest aux
      dsimp only at more
      split at more
      · rename_i eq
        subst goal
        cases more
        refine ⟨by omega,alt ?_ (other.more (by omega))⟩
        intro t ht x mem; cases ht
        obtain ⟨_,ok,size⟩ := h x mem
        exact ⟨ok,by omega⟩
      rw [StateT.run_bind,StateT.run_pure,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at more
      cases a <;> first
        | cases more; exact ⟨by omega,other.more (by omega)⟩
        | skip
    case none.isFalse.arr | some.isFalse.arr =>
      rename_i a b q ne
      dsimp only at more
      split at more
      · cases more; exact ⟨by omega,noneOk _⟩
      simp only [StateT.run_bind,StateT.run_pure,Option.bind_eq_bind,Option.pure_def,
        Option.bind_some,Option.bind_eq_some_iff] at more
      obtain ⟨⟨arg,y⟩,got,done⟩ := more
      obtain ⟨le,ok⟩ := paid _ got
      cases arg with
      | none => cases done; exact ⟨by omega,noneOk _⟩
      | some arg =>
        cases q
        · cases done; exact ⟨by omega,noneOk _⟩
        all_goals
          obtain ⟨lo,cost⟩ := ih y (by omega) (h.extend (ok _ rfl)) done
          exact ⟨by omega,cost.more (by omega)⟩
    case none.isFalse.both | some.isFalse.both =>
      rename_i l u ne
      dsimp only at more
      split at more
      · rename_i same
        subst u
        have pick : Neutral (n+1) (.choice (.fst r) (.snd r)) := by
          intro e mem
          cases mem with
          | left h' => exact h.proj.1 _ h'
          | right h' => exact h.proj.2 _ h'
        rw [StateT.run_bind] at more
        obtain ⟨_,made,done⟩ := Option.bind_eq_some_iff.mp more
        cases done
        obtain ⟨le,ok⟩ := ih m (by omega) pick made
        exact ⟨by omega,ok.more (by omega)⟩
      simp only [StateT.run_bind,StateT.run_pure,Option.bind_eq_bind,Option.pure_def,
        Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at more
      obtain ⟨⟨x,k⟩,first,⟨y,q⟩,last,rfl,rfl⟩ := more
      obtain ⟨le,xok⟩ := ih m (by omega) h.proj.1 first
      obtain ⟨lo,yok⟩ := ih k (by omega) h.proj.2 last
      exact ⟨by omega,alt (xok.more (by omega)) (yok.more (by omega))⟩

private theorem loop {α β : Type} {xs : List α} {start out : β} {budget : Nat}
    {step : α → β → Work (ForInStep β)}
    (P : β → Nat → Prop) (init : P start fuel)
    (advance : ∀ x b f c g, P b f → (step x b).run f = some (c,g) → P c.value g)
    (hit : (forIn xs start step).run fuel = some (out,budget)) : P out budget := by
  induction xs generalizing start fuel with
  | nil => cases hit; exact init
  | cons x xs ih =>
    rw [List.forIn_cons,StateT.run_bind] at hit
    obtain ⟨⟨tag,m⟩,step,more⟩ := Option.bind_eq_some_iff.mp hit
    have next := advance _ _ _ _ _ init step
    cases tag with
    | done b => cases more; exact next
    | yield b => exact ih next more

private theorem searchCost (depth rounds : Nat) (spent : List Ty) (Γ : Scope) (a : Ty) :
    Cost 0 (search depth rounds spent Γ a) := by
  induction depth generalizing rounds spent Γ a with
  | zero => intro _ _ _ h; cases h
  | succ depth ih =>
    intro f b o done
    simp only [search,StateT.run_bind,StateT.run_pure,Option.pure_def,
        Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at done
    obtain ⟨z,ticked,_,guarded,⟨initial,left⟩,built,⟨result,out⟩,steps,rfl,rfl⟩ := done
    have first := tick ticked
    unfold guard at guarded
    split at guarded <;> cases guarded
    obtain ⟨small,introOk⟩ := introCost (ih rounds spent) built
    let Good := fun (v : MProd (Std.HashSet (Ty × Bool))
      (MProd (List Ty) (Option (Rule Γ a)))) (n : Nat) =>
      n ≤ f ∧ Contains (0+f-n) v.2.2
    refine loop Good ⟨by omega,introOk.more (by omega)⟩ ?_ steps
    rintro ⟨ty,q⟩ ⟨seen,used,ways⟩ k s m ⟨le,prior⟩ hit
    split at hit
    · cases hit; exact ⟨le,prior⟩
    rw [StateT.run_bind,StateT.run_pure,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at hit
    split at hit
    · cases hit; exact ⟨le,prior⟩
    simp only [StateT.run_bind,StateT.run_pure,Option.pure_def,
      Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq,
      Prod.mk.injEq] at hit
    obtain ⟨⟨branch,u⟩,run,rfl,rfl⟩ := hit
    have head : Neutral 0 (Rule.read (Γ:=Γ) (a:=ty) q) := by
      intro e h; cases h; exact ⟨trivial,trivial,Nat.le_refl _⟩
    have charge : u ≤ k ∧ Contains (0+k-u) branch := by
      refine splitCost ?_ ?_ head run
      · intro t
        cases rounds with
        | succ => exact ih _ _ _ _
        | zero => intro _ _ _ eq; cases eq; exact ⟨Nat.le_refl _,noneOk _⟩
      · intro sub got t
        split at got <;> cases got
        exact ih _ _ _ _
    exact ⟨by omega,alt (prior.more (by omega)) (charge.2.more (by omega))⟩

-- The measure bounds the depth of a selected caller. Search charges
-- the nodes that appear along that caller, including both pair fields.
theorem derived {s : EventText.Signature} {r : Rule (outer s.globals) s.target.ty}
    (hit : Applications.derive s = some r) (mem : Member r e) :
    Normal e ∧ (dim e).1 ≤ 16384 ∧ (dim e).2 ≤ 256 := by
  simp [Applications.derive,Option.bind_eq_some_iff] at hit
  obtain ⟨_|r',_,found,next⟩ := hit
  · contradiction
  obtain ⟨_,depth,eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  obtain ⟨yes,sz⟩ := (searchCost 256 4 [] (outer s.globals) s.target.ty found).2 _ rfl _ mem
  exact ⟨yes,by omega,depth_bound depth mem⟩

#print axioms depth_bound
#print axioms derived
end No.CoreGraph
