import SignedSource

/- In the source tree, two uses of the same arithmetic result need not
   be adjacent. A known output can stand for the whole expression at
   another read site. Keep the original equalities for the final check. -/
namespace No.LateChoice
open SignedText

deriving instance Hashable for Expr

private abbrev Outputs := Std.HashMap Expr Nat

private def register (m : Outputs) (x y : Expr) :=
  match x,y with
  | .arg i,.bin .. => m.insertIfNew y i
  | _,_ => m

private def record (m : Outputs) (t : Atom) :=
  if !t.less && t.negated then register (register m t.left t.right) t.right t.left else m

private def Valid (vs : Array Int) (m : Outputs) :=
  ∀ (x : Expr) (i : Nat), m[x]? = some i → x.eval vs = vs[i]?.getD 0

private theorem register_ok {vs m x y} (ok : Valid vs m) (eq : Expr.eval vs x = Expr.eval vs y) :
    Valid vs (register m x y) := by
  unfold register
  split
  · intro e j found
    rw [Std.HashMap.getElem?_insertIfNew] at found
    split at found
    · grind [Expr.eval]
    · exact ok _ _ found
  · exact ok

private theorem records {vs} (ts : List Atom) (holds : ∀ t ∈ ts, t.holds vs)
    {m} (ok : Valid vs m) : Valid vs (ts.foldl record m) := by
  induction ts generalizing m with
  | nil => exact ok
  | cons t ts ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp holds
    apply ih rest
    unfold record
    split
    · next flags =>
      simp at flags
      have eq : t.left.eval vs = t.right.eval vs := by
        simpa [Atom.holds,flags.1,flags.2] using h
      exact register_ok (register_ok ok eq) eq.symm
    · exact ok

-- Only integral units have a multiplication inverse with no side
-- condition. Other scales keep their full original operand.
private def product (n : Bool) (x y : Operand) :=
  if x.erase = .lit 1 then y else if y.erase = .lit 1 then x
  else if x.erase = .lit (-1) then .bin .sub false (.lit 0 false) y
  else if y.erase = .lit (-1) then .bin .sub false (.lit 0 false) x
  else .bin .mul n x y

private theorem product_ok (a : Array Int) (n x y) :
    (product n x y).erase.eval a = x.erase.eval a * y.erase.eval a := by
  unfold product
  split
  · next h => simp [h,Expr.eval]
  split
  · next h => simp [h,Expr.eval]
  split
  · next h => simp [h,Operand.erase,Expr.eval,Op.eval]
  split
  · next h => simp [h,Operand.erase,Expr.eval,Op.eval]
  · rfl

private def read (m : Outputs) (original rebuilt : Operand) : Operand :=
  match m[original.erase]? with
  | some i => .arg i original.natural
  | none => rebuilt

private def rewrite (m : Outputs) : Operand → Operand
  | .lit z n => .lit z n
  | .arg i n => .arg i n
  | .widen x => .widen (rewrite m x)
  | .bin op n x y =>
    let l := read m x (rewrite m x)
    let r := read m y (rewrite m y)
    if op = .mul then product n l r else .bin op n l r

private theorem rewrite_ok {vs m} (ok : Valid vs m) (e : Operand) :
    (rewrite m e).erase.eval vs = e.erase.eval vs := by
  have exactRead {x y : Operand} (eq : y.erase.eval vs = x.erase.eval vs) :
      (read m x y).erase.eval vs = x.erase.eval vs := by
    unfold read
    split
    · next i hit => exact (ok _ _ hit).symm
    · exact eq
  induction e with
  | lit | arg => rfl
  | widen _ ih => exact ih
  | bin op n x y l r =>
    cases op <;> simp [rewrite, Operand.erase,Expr.eval,Op.eval,product_ok,exactRead l,exactRead r]

private def hint (m : Outputs) (t : Atom) : Option Atom :=
  let u := {t with lhs := rewrite m t.lhs, rhs := rewrite m t.rhs}
  if t = u then none else some u

def expand (q : Query) :=
  let m := q.atoms.toList.foldl record ∅
  {q with atoms := q.atoms ++ q.atoms.filterMap (hint m)}

theorem expand_iff (q : Query) (vs : Array Int) :
    Statement (expand q) vs ↔ Statement q vs := by
  constructor
  · rintro ⟨len,bind,holds⟩
    exact ⟨len,bind,fun t mem => holds _ (Array.mem_append.mpr (.inl mem))⟩
  · intro stmt
    have ok := records q.atoms.toList (vs:=vs) (by simpa using stmt.2.2)
      (m:=∅) (by simp [Valid])
    refine ⟨stmt.1,stmt.2.1,?_⟩
    intro t mem
    rcases Array.mem_append.mp mem with orig | added
    · exact stmt.2.2 _ orig
    obtain ⟨a,hit,eq⟩ := Array.mem_filterMap.mp added
    simp only [hint] at eq
    split at eq <;> cases eq
    simpa only [Atom.holds,Atom.left,Atom.right,rewrite_ok ok] using stmt.2.2 a hit

#print axioms expand_iff
end No.LateChoice
