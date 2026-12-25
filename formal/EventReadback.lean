import IndexEvents

/- Conditional agreement with the independent graph annotator.
   Each rule determines the same term and raw type at every admitted
   demand. A checked handler may convert its inferred type, so the case
   rule uses only equality of the handler terms. -/

namespace No.IndexEvents
open Index EventText

def Allowed (accept : Ty → Bool) : Option Ty → Prop
  | none => True
  | some a => accept a = true

def Agrees (g : Graph) (ks : Roles) (Γ : List Ty) (i : Nat) (a : Ty) (e : Proof)
    (accept : Ty → Bool) : Prop :=
  ∀ {fuel want out}, Allowed accept want →
    annotate g fuel ks Γ i want = some out → out.ty = a ∧ out.term = e

def Checks (g : Graph) (ks : Roles) (Γ : List Ty) (i : Nat) (a : Ty) (e : Proof) : Prop :=
  ∀ {fuel out}, annotate g fuel ks Γ i (some a) = some out → out.term = e

section
variable {g : Graph} {ks : Roles} {Γ : List Ty} {i j k t : Nat}
  {a b c : Ty} {x y z : Proof} {p r accept : Ty → Bool}

theorem Agrees.checks (h : Agrees g ks Γ i a x p) (demand : p b = true) :
    Checks g ks Γ i b x :=
  fun {_ _} ok => (h (want:=some b) demand ok).2

-- The four abstractions inspect the expected type before reading the
-- body. Each extends only the context indexed by its binder kind.
inductive Body (g : Graph) (ks : Roles) (Γ : List Ty) (i : Nat) : Ty → Proof → Prop where
  | lam {a b q x} : Checks g (.proof::ks) (a::Γ) i b x → Body g ks Γ i (.arr q a b) (.lam q x)
  | intro {b q x} : Checks g (.index::ks) (Γ.map weaken) i b x → Body g ks Γ i (.pi q b) (.intro q x)
  | ty {b x} : Checks g (.typeVar::ks) (Γ.map weakenTy) i b x → Body g ks Γ i (.allTy b) (.introTy x)
  | motive {b x} : Checks g (.motive::ks) (Γ.map weakenMotive) i b x →
      Body g ks Γ i (.allMotive b) (.introMotive x)

theorem Agrees.abstraction (src : g.code k = some (.lam i)) (body : Body g ks Γ i a x) :
    Agrees g ks Γ k a x (a == ·) := by
  intro fuel want out demand built
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    rw [annotate] at built
    split at built <;> rename_i hit <;> simp [src] at hit
    subst_vars
    cases want with
    | none => contradiction
    | some goal =>
      simp [Allowed] at demand
      subst goal
      cases body with
      | lam h | intro h | ty h | motive h =>
        simp [Option.bind_eq_some_iff] at built
        obtain ⟨child,hit,rfl⟩ := built
        simp [h hit]

theorem Agrees.var (src : g.code k = some (.var i))
    (role : ks[i]? = some .proof) (type : Γ[(ks.take i).count .proof]? = some a) :
    Agrees g ks Γ k a (.localVar ((ks.take i).count .proof)) accept := by
  intro fuel want out demand built
  cases fuel with
  | zero => contradiction
  | succ n =>
    rw [annotate] at built
    split at built <;> rename_i hit <;> simp [src] at hit
    subst_vars
    simp [role,type] at built
    cases built
    exact ⟨rfl,rfl⟩

theorem Agrees.global (src : g.code k = some (.global i))
    (type : Γ[ks.count .proof + i]? = some a) :
    Agrees g ks Γ k a (.localVar (ks.count .proof+i)) accept := by
  intro fuel want out demand built
  cases fuel with
  | zero => contradiction
  | succ n =>
    rw [annotate] at built
    split at built <;> rename_i hit <;> simp [src] at hit
    subst_vars
    simp [type] at built
    cases built
    exact ⟨rfl,rfl⟩

theorem Agrees.natural {v : Ix} (code : g.code k = none ∨
    ∃ i, g.code k = some (.var i) ∧ ks[i]? ≠ some .proof)
    (arg : argument g ks k = some v) :
    Agrees g ks Γ k (.base .nat) (.natural v) accept := by
  intro fuel want out demand built
  have isValue : value g ks k = some out := by
    cases fuel with
    | zero => contradiction
    | succ n =>
      rw [annotate] at built
      rcases code with src|⟨i,src,wrong⟩
      · split at built <;> rename_i hit <;> simp [src] at hit
        exact built
      · split at built <;> rename_i hit <;> simp [src] at hit
        subst_vars
        simpa only [dif_neg wrong] using built
  unfold value at isValue
  split at isValue <;> try contradiction
  all_goals
    rename_i seen
    rw [arg] at seen
    cases seen
    cases isValue
    exact ⟨rfl,rfl⟩

theorem Agrees.pair (src : g.code k = some (.pair i j))
    (l : Agrees g ks Γ i a x p) (u : Agrees g ks Γ j b y r) :
    Agrees g ks Γ k (.both a b) (.pair x y) (fun
      | .both a b => p a && r b
      | _ => false) := by
  intro fuel want out demand built
  have both : Allowed p (pairGoals want).1 ∧ Allowed r (pairGoals want).2 := by
    cases want with
    | none => exact ⟨True.intro,True.intro⟩
    | some t => cases t <;> simp_all [Allowed,pairGoals]
  cases fuel with
  | zero => contradiction
  | succ n =>
    rw [annotate] at built
    split at built <;> rename_i hit <;> simp [src] at hit
    obtain ⟨rfl,rfl⟩ := hit
    simp [guard,Option.bind_eq_some_iff] at built
    obtain ⟨s,h₁,t,h₂,_,rfl⟩ := built
    obtain ⟨rfl,rfl⟩ := l both.1 h₁
    obtain ⟨rfl,rfl⟩ := u both.2 h₂
    exact ⟨rfl,rfl⟩

theorem Agrees.proj {first : Bool} (src : g.code k = some (.proj first i))
    (child : Agrees g ks Γ i (.both a b) x p) :
    Agrees g ks Γ k (if first then a else b)
      (if first then .fst (normal b) x else .snd (normal a) x) accept := by
  intro fuel want out demand built
  cases fuel with
  | zero => contradiction
  | succ n =>
    rw [annotate] at built
    split at built <;> rename_i hit <;> simp [src] at hit
    obtain ⟨rfl,rfl⟩ := hit
    obtain ⟨f,h,rest⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨eq,rfl⟩ := child (want:=none) True.intro h
    rw [eq] at rest
    cases first <;> cases rest <;> exact ⟨rfl,rfl⟩

theorem Agrees.inj {first : Bool} (src : g.code k = some (.inj first i))
    (child : Checks g ks Γ i (if first then a else b) x) :
    Agrees g ks Γ k (either a b) (if first then .inl x else .inr x)
      (either a b == ·) := by
  intro fuel want out demand built
  cases fuel with
  | zero => contradiction
  | succ n =>
    rw [annotate] at built
    split at built <;> rename_i hit <;> simp [src] at hit
    obtain ⟨rfl,rfl⟩ := hit
    cases want with
    | none => contradiction
    | some goal =>
      simp [Allowed] at demand
      subst goal
      cases first <;> simp [either,Option.bind_eq_some_iff] at built <;>
        obtain ⟨t,h,rfl⟩ := built <;> simp [child h,either]

theorem Agrees.cases (src : g.code k = some (.cases i j t))
    (subject : Agrees g ks Γ i (either a b) x p)
    (left : Checks g ks Γ j (arrow .one a c) y)
    (right : Checks g ks Γ t (arrow .one b c) z) :
    Agrees g ks Γ k c (.cases (normal a) (normal b) x y z) (c == ·) := by
  intro fuel want out demand built
  cases fuel with
  | zero => contradiction
  | succ n =>
    rw [annotate] at built
    split at built <;> rename_i hit <;> simp [src] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    cases want with
    | none => contradiction
    | some goal =>
      simp [Allowed] at demand
      subst goal
      simp [Option.bind_eq_some_iff] at built
      obtain ⟨f,h,rest⟩ := built
      obtain ⟨eq,rfl⟩ := subject (want:=none) True.intro h
      simp [eq,either,Option.bind_eq_some_iff] at rest
      obtain ⟨l,hl,r,hr,rfl⟩ := rest
      simp [left hl,right hr]

end

-- Synthesis fixes the raw function type before checking the argument.
-- The outer demand cannot change the choice of elimination or its
-- erased arguments.
inductive Operand (g : Graph) (ks : Roles) (Γ : List Ty) (j : Nat) (f : Proof) :
    Ty → Ty → Proof → Prop where
  | app : Checks g ks Γ j a x →
      Operand g ks Γ j f (.arr q a b) b (.app q (normal a) f x)
  | valueApp : Checks g ks Γ j (.base .nat) x → g.index j = none → strengthen? b = some c →
      Operand g ks Γ j f (.pi q b) c (.app q (.base .nat) f x)
  | atNat : argument g ks j = some n → specializeNat b n = some c →
      Operand g ks Γ j f (.pi q b) c (.atNat q (normal b) f n)
  | atTy : typeArg g ks j = some a → specializeTy b a = some c →
      Operand g ks Γ j f (.allTy b) c (.atTy (normal b) a f)
  | atMotive : motiveArg g ks j = some a → specializeMotive b a = some c →
      Operand g ks Γ j f (.allMotive b) c (.atMotive (normal b) a f)

variable {g : Graph} {ks : Roles} {Γ : List Ty} {i j k : Nat}
  {f : Proof} {fp accept : Ty → Bool}

theorem Agrees.application {t result : Ty} {e : Proof} (src : g.code k = some (.app i j))
    (fn : Agrees g ks Γ i t f fp) (step : Operand g ks Γ j f t result e) :
    Agrees g ks Γ k result e accept := by
  intro fuel want out _ ok
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    rw [annotate] at ok
    split at ok <;> rename_i node <;> simp [src] at node
    obtain ⟨rfl,rfl⟩ := node
    obtain ⟨head,synth,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ty,term⟩ := fn (want:=none) trivial synth
    rw [ty] at ok
    cases step with
    | app arg =>
      obtain ⟨_,read,done⟩ := Option.bind_eq_some_iff.mp ok
      cases done
      exact ⟨rfl,by simp [term,arg read]⟩
    | valueApp arg absent indep =>
      dsimp only at ok
      have noneIx : argument g ks j = none := by simp [argument,absent]
      split at ok <;> rename_i hit <;> simp [noneIx] at hit
      simp [indep,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,read,rfl⟩ := ok
      simp [term,arg read]
    | atTy arg inst | atMotive arg inst =>
      dsimp only at ok
      split at ok <;> rename_i hit <;> simp [arg] at hit
      cases hit
      simp [inst] at ok
      cases ok
      simp [term]
    | @atNat n _ _ _ arg inst =>
      dsimp only at ok
      split at ok <;> rename_i hit <;> simp [arg] at hit
      cases hit
      cases n with
      | var _ | lit _ =>
        simp [inst] at ok
        cases ok
        simp [term]
      | add _ _ | mul _ _ =>
        -- Composite index syntax additionally passes an erasure guard.
        simp [inst,guard,Option.bind_eq_some_iff] at ok
        obtain ⟨_,rfl⟩ := ok
        simp [term]

#print axioms Agrees.abstraction
#print axioms Agrees.cases
#print axioms Agrees.application
end No.IndexEvents
