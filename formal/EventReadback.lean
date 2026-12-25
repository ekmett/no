import IndexEvents

/- The frame distinguishes inferred terms from checked introductions.
   Reading a checked term always has a demand. An inferred term may
   additionally be read without a demand, as required by eliminations. -/
namespace No.IndexEvents
open Index EventText

-- Arbitrary replay prefixes need no framing assumptions. A canonical
-- table activates the readback invariant in addition to typing and usage.
structure Schedule (g : Graph) where
  markers : Option (Nat → Bool)
  depth : Nat → Nat
  bounds : ∀ i, 0 < depth i ∧ depth i ≤ 256
  decrease : ∀ {i node}, g.code i = some node → ∀ j ∈ nodeChildren node, depth j < depth i

def Schedule.framed {g : Graph} (v : Schedule g) : Prop := v.markers.isSome

def Schedule.infer {g : Graph} (v : Schedule g) (i : Nat) := v.markers.any (· i)

def Allowed (infer : Bool) (accept : Ty → Bool) : Option Ty → Prop
  | none => infer = true
  | some a => accept a = true

-- Widths record only motive binders, nearest first. Other roles
-- leave their positions unchanged.
def Agrees {g : Graph} (v : Schedule g) (infer : Bool) (ks : Roles) (widths : List Nat) (Γ : List Ty)
    (i : Nat) (a : Ty) (e : Proof) (accept : Ty → Bool) : Prop :=
  ∀ {fuel want}, v.framed → v.depth i ≤ fuel → Allowed infer accept want →
    ∃ out, annotate g fuel ks widths Γ i want = some out ∧ out.ty = a ∧ out.term = e

-- A handler may convert its inferred type. The term remains exact.
def Checks {g : Graph} (v : Schedule g) (ks : Roles) (widths : List Nat) (Γ : List Ty)
    (i : Nat) (a : Ty) (e : Proof) : Prop :=
  ∀ {fuel}, v.framed → v.depth i ≤ fuel →
    ∃ out, annotate g fuel ks widths Γ i (some a) = some out ∧ out.term = e

section
variable {g : Graph} {v : Schedule g} {ks : Roles} {widths : List Nat} {Γ : List Ty} {i j k t : Nat}
  {a b c : Ty} {x y z : Proof} {p r accept : Ty → Bool} {u w l : Bool}

theorem Agrees.checks (h : Agrees v u ks widths Γ i a x p) (demand : p b = true) :
    Checks v ks widths Γ i b x := by
  intro fuel live enough
  obtain ⟨out,ok,_,eq⟩ := h (want:=some b) live enough demand
  exact ⟨out,ok,eq⟩

theorem Agrees.synth (h : Agrees v u ks widths Γ i a x p) (enable : v.framed)
    (flag : u = true) {fuel} (n : v.depth i ≤ fuel) :
    ∃ out, annotate g fuel ks widths Γ i none = some out ∧ out.ty = a ∧ out.term = x :=
  h enable n flag

inductive Body {g : Graph} (v : Schedule g) (ks : Roles) (widths : List Nat)
    (Γ : List Ty) (i : Nat) : Ty → Proof → Prop where
  | lam {a b q x} : Checks v (.proof::ks) widths (a::Γ) i b x →
      Body v ks widths Γ i (.arr q a b) (.lam q x)
  | intro {b q x} : Checks v (.index::ks) widths (Γ.map weaken) i b x →
      Body v ks widths Γ i (.pi q b) (.intro q x)
  | ty {b x} : Checks v (.typeVar::ks) widths (Γ.map weakenTy) i b x →
      Body v ks widths Γ i (.allTy b) (.introTy x)
  | motive {arity b x} : Checks v (.motive::ks) (arity::widths) (Γ.map weakenMotive) i b x →
      Body v ks widths Γ i (.allMotive arity b) (.introMotive x)

private theorem Schedule.down {fuel node} (src : g.code k = some node)
    (n : v.depth k ≤ fuel+1) (hit : i ∈ nodeChildren node) : v.depth i ≤ fuel :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (v.decrease src _ hit) n)

private theorem demand_eq (flag : u = false) {want}
    (demand : Allowed u (a == ·) want) : want = some a := by
  cases want <;> simp_all [Allowed]

theorem Agrees.abstraction (src : g.code k = some (.lam i)) (body : Body v ks widths Γ i a x)
    (flag : v.framed → u = false) : Agrees v u ks widths Γ k a x (a == ·) := by
  intro fuel want live enough demand
  obtain rfl := demand_eq (flag live) demand
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_of_ge enough (v.bounds k).1)
  | succ fuel =>
    have n : v.depth i ≤ fuel := Schedule.down src enough (by simp [nodeChildren])
    rw [annotate]
    split <;> rename_i hit <;> simp [src] at hit
    subst_vars
    cases body with
    | lam h | intro h | ty h | motive h =>
      obtain ⟨_,done,rfl⟩ := h live n
      simp [done]

theorem Agrees.var (src : g.code k = some (.var i))
    (role : ks[i]? = some .proof) (type : Γ[(ks.take i).count .proof]? = some a) :
    Agrees v u ks widths Γ k a (.localVar ((ks.take i).count .proof)) accept := by
  intro fuel want _ enough _
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_of_ge enough (v.bounds k).1)
  | succ n =>
    rw [annotate]
    split <;> rename_i hit <;> simp [src] at hit
    subst_vars
    simp [role,type]

theorem Agrees.global (src : g.code k = some (.global i)) (type : Γ[ks.count .proof + i]? = some a) :
    Agrees v u ks widths Γ k a (.localVar (ks.count .proof+i)) accept := by
  intro fuel want _ enough _
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_of_ge enough (v.bounds k).1)
  | succ n =>
    rw [annotate]
    split <;> rename_i hit <;> simp [src] at hit
    subst_vars
    simp [type]

def Admissible (q : Kernel.Grade) : Ix → Prop
  | .add .. | .mul .. => q = .zero
  | _ => True

theorem Agrees.natural {n : Ix} (code : g.code k = none ∨
    ∃ i, g.code k = some (.var i) ∧ ks[i]? ≠ some .proof)
    (arg : argument g ks k = some n) (atom : Admissible .one n) :
    Agrees v u ks widths Γ k (.base .nat) (.natural n) accept := by
  intro fuel want _ enough _
  have val : ∃ out, value g ks k = some out ∧ out.ty = .base .nat ∧ out.term = .natural n := by
    unfold value
    split <;> rename_i eq <;> simp [arg] at eq
    · subst n; exact ⟨_,rfl,rfl,rfl⟩
    · subst n; exact ⟨_,rfl,rfl,rfl⟩
    · cases n <;> simp_all [Admissible]
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_of_ge enough (v.bounds k).1)
  | succ n =>
    rw [annotate]
    rcases code with src|⟨i,src,wrong⟩
    · split <;> rename_i hit <;> simp [src] at hit
      exact val
    · split <;> rename_i hit <;> simp [src] at hit
      subst_vars
      simpa only [dif_neg wrong] using val

theorem Agrees.pair (src : g.code k = some (.pair i j))
    (left : Agrees v u ks widths Γ i a x p) (right : Agrees v w ks widths Γ j b y r)
    (flag : v.framed → l = (u && w)) (size : v.framed → inBounds (.both a b)) :
    Agrees v l ks widths Γ k (.both a b) (.pair x y) (fun
      | .both a b => p a && r b
      | _ => false) := by
  intro fuel want live enough demand
  have both : Allowed u p (pairGoals want).1 ∧ Allowed w r (pairGoals want).2 := by
    cases want with
    | none => rw [flag live] at demand; exact Bool.and_eq_true_iff.mp demand
    | some a => cases a <;> simp_all [Allowed,pairGoals]
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_of_ge enough (v.bounds k).1)
  | succ n =>
    obtain ⟨s,ls,tx,rfl⟩ := left live (Schedule.down src enough (by simp [nodeChildren])) both.1
    obtain ⟨t,rt,ty,rfl⟩ := right live (Schedule.down src enough (by simp [nodeChildren])) both.2
    rw [annotate]
    split <;> rename_i hit <;> simp [src] at hit
    obtain ⟨rfl,rfl⟩ := hit
    simp [guard,ls,rt,tx,ty,size live]

theorem Agrees.proj {first : Bool} (src : g.code k = some (.proj first i))
    (child : Agrees v u ks widths Γ i (.both a b) x p) (flag : v.framed → u = true) :
    Agrees v l ks widths Γ k (if first then a else b)
      (if first then .fst (normal b) x else .snd (normal a) x) accept := by
  intro fuel want live enough _
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_of_ge enough (v.bounds k).1)
  | succ n =>
    obtain ⟨t,read,ty,rfl⟩ := child.synth live (flag live) (Schedule.down src enough (by simp [nodeChildren]))
    rw [annotate]
    split <;> rename_i hit <;> simp [src] at hit
    obtain ⟨rfl,rfl⟩ := hit
    cases first <;> simp [read,ty]

theorem Agrees.inj {first : Bool} (src : g.code k = some (.inj first i))
    (child : Checks v ks widths Γ i (if first then a else b) x) (flag : v.framed → l = false) :
    Agrees v l ks widths Γ k (either a b) (if first then .inl x else .inr x)
      (either a b == ·) := by
  intro fuel want live enough demand
  obtain rfl := demand_eq (flag live) demand
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_of_ge enough (v.bounds k).1)
  | succ n =>
    obtain ⟨t,read,rfl⟩ := child live (Schedule.down src enough (by simp [nodeChildren]))
    rw [annotate]
    split <;> rename_i hit <;> simp [src] at hit
    obtain ⟨rfl,rfl⟩ := hit
    cases first <;> simp [either] at read ⊢ <;> simp [read]

theorem Agrees.cases (src : g.code k = some (.cases i j t))
    (subject : Agrees v u ks widths Γ i (either a b) x p)
    (left : Checks v ks widths Γ j (arrow .one a c) y)
    (right : Checks v ks widths Γ t (arrow .one b c) z)
    (flags : v.framed → u = true ∧ l = false) :
    Agrees v l ks widths Γ k c (.cases (normal a) (normal b) x y z) (c == ·) := by
  intro fuel want live enough demand
  obtain rfl := demand_eq (flags live).2 demand
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_of_ge enough (v.bounds k).1)
  | succ n =>
    obtain ⟨_,scrut,ty,rfl⟩ := subject.synth live (flags live).1 (Schedule.down src enough (by simp [nodeChildren]))
    obtain ⟨_,l,rfl⟩ := left live (Schedule.down src enough (by simp [nodeChildren]))
    obtain ⟨_,r,rfl⟩ := right live (Schedule.down src enough (by simp [nodeChildren]))
    rw [annotate]
    split <;> rename_i hit <;> simp [src] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    simp [scrut,ty,either,l,r]

end

-- The function type selects the application form. Recover the erased
-- argument and its specialization before constructing the result.
inductive Operand {g : Graph} (v : Schedule g) (ks : Roles) (widths : List Nat)
    (Γ : List Ty) (i j : Nat) (f : Proof) : Ty → Ty → Proof → Prop where
  | app : Checks v ks widths Γ j a x →
      Operand v ks widths Γ i j f (.arr q a b) b (.app q (normal a) f x)
  | valueApp : Checks v ks widths Γ j (.base .nat) x → q ≠ .zero → g.index j = none → strengthen? b = some c →
      Operand v ks widths Γ i j f (.pi q b) c (.app q (.base .nat) f x)
  | atNat : argument g ks j = some n → Admissible q n → specializeNat b n = some c →
      Operand v ks widths Γ i j f (.pi q b) c (.atNat q (normal b) f n)
  | atTy : typeArg g ks j = some a → matchesWidths widths a = true →
      specializeTy b a = some c →
      Operand v ks widths Γ i j f (.allTy b) c (.atTy (normal b) a f)
  | atMotive : motiveArg g ks i j arity = some a → matchesWidths widths a = true →
      specializeMotive arity b a = some c →
      Operand v ks widths Γ i j f (.allMotive arity b) c (.atMotive arity (normal b) a f)

variable {g : Graph} {v : Schedule g} {ks : Roles} {widths : List Nat} {Γ : List Ty} {i j k : Nat}
  {p accept : Ty → Bool} {u l : Bool}

theorem Agrees.application {t result : Ty} {f e : Proof} (src : g.code k = some (.app i j))
    (fn : Agrees v u ks widths Γ i t f p)
    (step : Operand v ks widths Γ i j f t result e)
    (flag : v.framed → u = true) : Agrees v l ks widths Γ k result e accept := by
  intro fuel want live enough _
  cases fuel with
  | zero => exact False.elim (Nat.not_lt_of_ge enough (v.bounds k).1)
  | succ fuel =>
    obtain ⟨head,read,ty,rfl⟩ := fn.synth live (flag live) (Schedule.down src enough (by simp [nodeChildren]))
    have n : v.depth j ≤ fuel := Schedule.down src enough (by simp [nodeChildren])
    rw [annotate]
    split <;> rename_i hit <;> simp [src] at hit
    obtain ⟨rfl,rfl⟩ := hit
    simp only [read,Option.bind_eq_bind,Option.bind_some]
    rw [ty]
    cases step with
    | app arg =>
      obtain ⟨_,right,rfl⟩ := arg live n
      simp [right]
    | valueApp arg nz absent indep =>
      obtain ⟨_,right,rfl⟩ := arg live n
      have noneIx : argument g ks j = none := by simp [argument,absent]
      dsimp only
      split <;> rename_i found <;> simp [noneIx] at found
      simp [indep,guard,nz,right]
    | atTy arg checked inst | atMotive arg checked inst =>
      dsimp only
      split <;> rename_i found <;> simp [arg] at found
      subst_vars
      simp [checked,guard,inst]
    | @atNat x _ _ _ arg allowed inst =>
      dsimp only
      split <;> rename_i found <;> simp [arg] at found
      subst_vars; rename_i ix
      cases ix with
      | var | lit => simp [inst]
      | add | mul => simp [Admissible] at allowed; simp [inst,guard,allowed]

#print axioms Agrees.abstraction
#print axioms Agrees.cases
#print axioms Agrees.application
end No.IndexEvents
