import IndexEvents

/- The role telescope locates raw binders. The context stores just
   object assumptions, with the global declarations following them. -/
namespace No.IndexEvents
set_option autoImplicit false
open EventText Index

set_option autoImplicit true in
inductive Derives (g : Graph) : Roles → List Ty → Nat → Proof → Ty → Prop where
  | var : g.code k = some (.var i) → d[i]? = some .proof →
      Γ[(d.take i).count .proof]? = some a →
      Derives g d Γ k (.localVar ((d.take i).count .proof)) a
  | global : g.code k = some (.global i) → Γ[d.count .proof + i]? = some a →
      Derives g d Γ k (.localVar (d.count .proof + i)) a
  | natural : argument g d k = some x → Derives g d Γ k (.natural x) (.base .nat)
  | lam : g.code k = some (.lam i) → Derives g (.proof::d) (a::Γ) i t b →
      Derives g d Γ k (.lam q t) (.arr q a b)
  | intro : g.code k = some (.lam i) → Derives g (.index::d) (Γ.map weaken) i t b →
      Derives g d Γ k (.intro q t) (.pi q b)
  | introTy : g.code k = some (.lam i) → Derives g (.typeVar::d) (Γ.map weakenTy) i t b →
      Derives g d Γ k (.introTy t) (.allTy b)
  | introMotive : g.code k = some (.lam i) →
      Derives g (.motive::d) (Γ.map weakenMotive) i t b →
      Derives g d Γ k (.introMotive t) (.allMotive arity b)
  | app : g.code k = some (.app i j) → Derives g d Γ i f (arrow q a b) →
      Derives g d Γ j x a → Derives g d Γ k (.app q a f x) b
  | atNat : g.code k = some (.app i j) → Derives g d Γ i f (.pi q b) →
      argument g d j = some x → Derives g d Γ k (.atNat q b f x) (normal (inst b x))
  | atTy : g.code k = some (.app i j) → Derives g d Γ i f (.allTy b) →
      typeArg g d j = some a → Derives g d Γ k (.atTy b a f) (normal (instTy b a))
  | atMotive : g.code k = some (.app i j) → Derives g d Γ i f (.allMotive arity b) →
      motiveArg g d i j arity = some p → b.arityOk 0 arity →
      Derives g d Γ k (.atMotive arity b p f) (normal (instMotive b p))
  | pair : g.code k = some (.pair i j) → Derives g d Γ i x a → Derives g d Γ j y b →
      Derives g d Γ k (.pair x y) (.both a b)
  | fst : g.code k = some (.proj true i) → Derives g d Γ i p (.both a b) →
      Derives g d Γ k (.fst b p) a
  | snd : g.code k = some (.proj false i) → Derives g d Γ i p (.both a b) →
      Derives g d Γ k (.snd a p) b
  | inl : g.code k = some (.inj true i) → Derives g d Γ i x a →
      Derives g d Γ k (.inl x) (either a b)
  | inr : g.code k = some (.inj false i) → Derives g d Γ i y b →
      Derives g d Γ k (.inr y) (either a b)
  | cases : g.code k = some (.cases i j l) → Derives g d Γ i x (either a b) →
      Derives g d Γ j f (arrow .one a c) → Derives g d Γ l h (arrow .one b c) →
      Derives g d Γ k (.cases a b x f h) c

variable {g : Graph} {d : Roles} {Γ : List Ty} {k : Nat} {t : Proof} {a : Ty}

theorem Derives.reads (ok : Derives g d Γ k t a) : Reads g d k t := by
  induction ok <;> constructor <;> assumption

theorem Derives.check (ok : Derives g d Γ k t a) : Index.check Γ a t := by
  induction ok <;> simp [Index.check, *] <;> assumption

theorem Reads.derive (read : Reads g d k t) (ok : Index.check Γ a t) :
    Derives g d Γ k t a := by
  induction read generalizing Γ a with
  | var h role => exact .var h role (by simpa [Index.check] using ok)
  | global h => exact .global h (by simpa [Index.check] using ok)
  | natural h =>
    simp [Index.check] at ok
    exact ok.symm ▸ .natural h
  | lam h _ body =>
    cases a <;> simp [Index.check] at ok
    obtain ⟨rfl,valid⟩ := ok
    exact .lam h (body valid)
  | intro h _ body =>
    cases a <;> simp [Index.check] at ok
    obtain ⟨rfl,valid⟩ := ok
    exact .intro h (body valid)
  | introTy h _ body =>
    cases a <;> simp [Index.check] at ok
    exact .introTy h (body ok)
  | introMotive h _ body =>
    cases a <;> simp [Index.check] at ok
    exact .introMotive h (body ok)
  | app h _ _ fn arg =>
    obtain ⟨lhs,rhs⟩ := Bool.and_eq_true_iff.mp ok
    exact .app h (fn lhs) (arg rhs)
  | atNat h _ x fn =>
    simp [Index.check] at ok
    obtain ⟨rfl,valid⟩ := ok
    exact .atNat h (fn valid) x
  | atTy h _ x fn =>
    simp [Index.check] at ok
    obtain ⟨rfl,valid⟩ := ok
    exact .atTy h (fn valid) x
  | atMotive h _ x fn =>
    simp [Index.check] at ok
    obtain ⟨⟨rfl,arity⟩,valid⟩ := ok
    exact .atMotive h (fn valid) x arity
  | pair h _ _ left right =>
    cases a <;> simp [Index.check] at ok
    exact .pair h (left ok.1) (right ok.2)
  | fst h _ arg => exact .fst h (arg ok)
  | snd h _ arg => exact .snd h (arg ok)
  | inl h _ arg =>
    simp only [Index.check] at ok
    split at ok <;> try contradiction
    exact .inl h (arg ok)
  | inr h _ arg =>
    simp only [Index.check] at ok
    split at ok <;> try contradiction
    exact .inr h (arg ok)
  | cases h _ _ _ subj left right =>
    simp [Index.check] at ok
    exact .cases h (subj ok.1.1) (left ok.1.2) (right ok.2)

theorem derives_iff : Derives g d Γ k t a ↔ Reads g d k t ∧ Index.check Γ a t :=
  ⟨fun h => ⟨h.reads,h.check⟩, fun h => h.1.derive h.2⟩

-- Empty local scope, including the three erased binder sorts. A body
-- uses its own declaration prefix for Γ and its own graph node for k.
structure Judgment (g : Graph) (Γ : List Ty) (k : Nat) (t : Proof) (a : Ty) : Prop where
  derivation : Derives g [] Γ k t a
  fits : Γ.all (Ty.fits 0) && a.fits 0 && t.fits 0
  usage : Usage.run (t.flow (signature Γ)) [] = some []

theorem judgment_iff : Judgment g Γ k t a ↔ Reads g [] k t ∧ Index.verify Γ a t := by
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨der,fit,used⟩
    simp only [Bool.and_eq_true] at fit
    exact ⟨der.reads,⟨fit,der.check⟩,used⟩
  · rintro ⟨read,⟨fit,typed⟩,used⟩
    exact ⟨read.derive typed,by simpa only [Bool.and_eq_true] using fit,used⟩

theorem Program.judgment {s : Statement} (p : Program s)
    (ok : Index.verify s.globals s.goal p.term) :
    Judgment s.graph s.globals s.graph.root p.term s.goal :=
  judgment_iff.mpr ⟨p.source,ok⟩

#print axioms derives_iff
#print axioms judgment_iff
#print axioms Program.judgment
end No.IndexEvents
