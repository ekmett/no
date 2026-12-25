import SignedSource

/- A direct argument may itself be determined by earlier source
   arguments. Read the original equality once. Reverse demand and
   forward witness reconstruction use the very same ordered definitions. -/
namespace No.SignedText.Definitions

private def earlier (i : Nat) : Expr → Bool
  | .arg j => decide (j < i)
  | .lit _ => true
  | .bin _ x y => earlier i x && earlier i y

private def solve (x y : Operand) : Option (Nat × Operand) := do
  let .arg i := x.erase | failure
  guard (earlier i y.erase)
  return (i,y)

def target (t : Atom) : Option (Nat × Operand) := do
  guard (!t.less && t.negated)
  solve t.lhs t.rhs <|> solve t.rhs t.lhs

private theorem solve_ok {x y i e} {a : Array Int}
    (eq : Expr.eval a (Operand.erase x) = Expr.eval a (Operand.erase y))
    (hit : solve x y = some (i,e)) : a[i]?.getD 0 = e.erase.eval a := by
  unfold solve at hit
  split at hit <;> try contradiction
  next j found =>
    simp [Option.bind_eq_some_iff] at hit
    obtain ⟨_,rfl,rfl⟩ := hit
    rw [found] at eq
    exact eq

theorem target_ok {t i e a} (holds : Atom.holds a t)
    (hit : target t = some (i,e)) : a[i]?.getD 0 = e.erase.eval a := by
  obtain ⟨_,yes,choice⟩ := Option.bind_eq_some_iff.mp hit
  have parts : t.less = false ∧ t.negated = true := by simpa [guard] using yes
  have eq : t.lhs.erase.eval a = t.rhs.erase.eval a := by
    simpa [Atom.holds,Atom.left,Atom.right,parts.1,parts.2] using holds
  cases h : solve t.lhs t.rhs with
  | some pair =>
    have same : some pair = some (i,e) := by simpa [h] using choice
    exact solve_ok eq (h.trans same)
  | none => exact solve_ok eq.symm (by simpa [h] using choice)

abbrev Table := Std.HashMap Nat Operand

private def remember (s : Table) (t : Atom) :=
  match target t with
  | none => s
  | some (i,e) => s.insertIfNew i e

def table (q : Query) := q.atoms.toList.foldl remember ∅

theorem value {q a} (stmt : Statement q a) {i : Nat} {e : Operand}
    (hit : (table q)[i]? = some e) : a[i]?.getD 0 = e.erase.eval a := by
  have run (xs : List Atom) (s : Table)
      (init : ∀ (j : Nat) (v : Operand), s[j]? = some v → a[j]?.getD 0 = v.erase.eval a)
      (good : ∀ t ∈ xs, t.holds a) :
      ∀ (j : Nat) (v : Operand), (xs.foldl remember s)[j]? = some v → a[j]?.getD 0 = v.erase.eval a := by
    induction xs generalizing s with
    | nil => exact init
    | cons t xs ih =>
      obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp good
      apply ih _ _ tail
      intro j v got
      unfold remember at got
      split at got
      · exact init _ _ got
      · next k y found =>
        rw [Std.HashMap.getElem?_insertIfNew] at got
        split at got
        · have val := target_ok ok found
          grind
        · exact init _ _ got
  exact run _ ∅ (by simp) (by simpa using stmt.2.2) i e hit

#print axioms target_ok
#print axioms value
end No.SignedText.Definitions
