import IndexedUsage

/- Inclusive bounded search on natural products. Distinguish a stuck
   comparison from completing the finite interval. -/
namespace No.Index
open No.Kernel (Grade)

inductive Result where
  | found (x : Nat)
  | exhausted
  | stuck
  deriving DecidableEq, Repr

def scan (f : Nat → Option Bool) (start : Nat) : Nat → Result
  | 0 => .exhausted
  | k+1 =>
    match f start with
    | none => .stuck
    | some false => .found start
    | some true => scan f (start+1) k

def instanceAt (body : Ty) (i : Nat) := truth (inst body (.lit i))
def find (body : Ty) (bound : Nat) := scan (instanceAt body) 0 (bound+1)

theorem first {f start size n} :
    scan f start size = .found n ↔
    start ≤ n ∧ n < start+size ∧ f n = some false ∧
    ∀ j, start ≤ j → j < n → f j = some true := by
  induction size generalizing start with
  | zero => simp [scan]; omega
  | succ size ih =>
    cases h : f start with
    | none =>
      simp [scan,h]
      intro lo _ bad
      have ne : start ≠ n := by intro eq; subst n; grind
      exact ⟨start, by omega, by omega, by simp [h]⟩
    | some b =>
      cases b with
      | false =>
        simp only [scan,h,Result.found.injEq]
        constructor
        · rintro rfl
          exact ⟨by omega,by omega,h,by intro j lo lt; omega⟩
        · rintro ⟨lo,_,_,earlier⟩
          apply Classical.byContradiction
          intro different
          have := earlier start (by omega) (by omega)
          grind
      | true =>
        simp only [scan,h,ih]
        constructor
        · rintro ⟨lo,hi,bad,earlier⟩
          refine ⟨by omega,by omega,bad,?_⟩
          intro j fromStart lt
          by_cases eq : j=start
          · rwa [eq]
          · exact earlier j (by omega) lt
        · rintro ⟨lo,hi,bad,earlier⟩
          have ne : start ≠ n := by intro eq; subst n; grind
          exact ⟨by omega,by omega,bad,fun j h1 => earlier j (by omega)⟩

theorem through {f start size} :
    scan f start size = .exhausted ↔ ∀ j, start ≤ j → j < start+size → f j = some true := by
  induction size generalizing start with
  | zero => simp [scan]; intro j lo hi; omega
  | succ size ih =>
    by_cases yes : f start = some true
    · simp only [scan,yes,ih]
      constructor
      · intro all j lo hi
        by_cases eq : j=start
        · rwa [eq]
        · exact all j (by omega) (by omega)
      · intro all j lo hi
        exact all j (by omega) (by omega)
    · have no : scan f start (size+1) ≠ .exhausted := by
        cases h : f start with
        | none => simp [scan,h]
        | some a => cases a <;> simp_all [scan]
      exact ⟨fun h => False.elim (no h), fun h => False.elim (yes (h start (by omega) (by omega)))⟩

theorem checked_counter {body : Ty} {bound n : Nat} (q : Grade)
    (scope : body.fits 1 = true) (found : find body bound = .found n) :
    verify [] (.neg (.pi q body)) (.counter q (.lit n) .decide) = true := by
  have hit := (first.mp found).2.2.1
  have no : truth (.neg (inst body (.lit n))) = some true := by
    unfold instanceAt at hit
    rw [truth,hit]
    rfl
  change body.fitsIn 0 0 1 = true at scope
  cases q <;> simp [verify,Ty.fits,Ty.fitsAt,Ty.fitsIn,Proof.fits,Proof.fitsAt,
    Proof.fitsIn,Ix.fits,scope,check,arithmetic,no,
    Proof.flow,Ix.flow,Usage.run,Quantitative.arg]

theorem least {body : Ty} {bound n : Nat} (found : find body bound = .found n)
    (v R ρ) :
    n ≤ bound ∧ ¬ holds v R (Core.cons n ρ) body ∧
      ∀ j < n, holds v R (Core.cons j ρ) body := by
  obtain ⟨_,hi,no,earlier⟩ := first.mp found
  refine ⟨by omega,?_,?_⟩
  · intro h
    have hit := (instantiate v R ρ body (.lit n)).mpr h
    exact Bool.false_ne_true ((truth_ok no v R ρ).mp hit)
  · intro j lt
    exact (instantiate v R ρ body (.lit j)).mp
      ((truth_ok (earlier j (by omega) lt) v R ρ).mpr rfl)

theorem exhausted {body : Ty} {bound : Nat} (h : find body bound = .exhausted)
    (v R ρ) : ∀ j ≤ bound, holds v R (Core.cons j ρ) body := by
  intro j le
  have hit := through.mp h j (by omega) (by omega)
  exact (instantiate v R ρ body (.lit j)).mp ((truth_ok hit v R ρ).mpr rfl)

example : find (.lt (.var 0) (.lit 10)) 9 = .exhausted := by decide
example : find (.lt (.var 0) (.lit 10)) 10 = .found 10 := by decide
example : find (.pred 0 (.var 0)) 10 = .stuck := by decide

#print axioms first
#print axioms checked_counter
#print axioms least
#print axioms exhausted
end No.Index
