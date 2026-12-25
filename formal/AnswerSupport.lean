import SignedText

/- Enumerate the decoded scalar statement directly, without consulting
   a search path, a proposed answer or an arithmetic plan. -/
namespace No.AnswerSupport
open SignedText

-- An interval includes its lower endpoint and excludes its upper one.
private def endpoint (i : Nat) (lower : Bool) : Atom → Option Int
  | ⟨.arg j, .lit n, true, neg⟩ => if j = i ∧ lower = neg then some n else none
  | ⟨.lit n, .arg j, true, neg⟩ => if j = i ∧ lower = !neg then some (n+1) else none
  | _ => none

private theorem bound {q a i x lower n} (ok : Statement q a)
    (arg : a[i]? = some x)
    (hit : q.atoms.findSome? (endpoint i lower) = some n) :
    if lower then n ≤ x else x < n := by
  obtain ⟨⟨l,r,lt,neg⟩,mem,eq⟩ := Array.exists_of_findSome?_eq_some hit
  have h := ok.2.2 _ mem
  cases l <;> cases r <;> cases lt <;> simp [endpoint] at eq
  all_goals
    obtain ⟨⟨rfl,e⟩,rfl⟩ := eq
    subst lower
    cases neg <;> simp [Atom.holds,Expr.eval,arg] at h ⊢ <;> omega

private def interval (q : Query) (arg : Arg) : Option (Int × Int) := do
  if let some x := arg.value then return (x,x+1)
  let lo ← q.atoms.findSome? (endpoint arg.origin true) <|>
    if arg.natural then some 0 else none
  let hi ← q.atoms.findSome? (endpoint arg.origin false)
  return (lo,hi)

private theorem covers {q a arg x lo hi} (ok : Statement q a)
    (entry : (arg,x) ∈ q.args.zip a)
    (found : interval q arg = some (lo,hi)) : lo ≤ x ∧ x < hi := by
  obtain ⟨nat,origin,pin⟩ := ok.2.1 _ entry
  dsimp only at pin nat origin
  rcases pin with free | fixed
  · simp [interval,free,Option.bind_eq_some_iff] at found
    obtain ⟨lower,upper⟩ := found
    refine ⟨?_,bound ok origin upper⟩
    rcases lower with hit | ⟨_,natural,rfl⟩
    · exact bound ok origin hit
    · exact nat natural
  · simp [interval,fixed] at found
    omega

private def product : List (Int × Int) → List (List Int)
  | [] => [[]]
  | (lo,hi) :: rest =>
    let tails := product rest
    (List.range (hi-lo).toNat).flatMap fun (i : Nat) => tails.map ((lo+i) :: ·)

private theorem distinct (boxes) : (product boxes).Nodup := by
  induction boxes with
  | nil => simp [product]
  | cons b bs ih =>
    obtain ⟨lo,hi⟩ := b
    rw [product,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro i _
      rw [List.pairwise_map]
      exact ih.imp (by simp)
    · apply List.nodup_range.imp
      intro i j ne
      simp
      omega

private theorem complete {q a} (ok : Statement q a) {args : List Arg} {xs boxes}
    (len : args.length = xs.length)
    (pairs : ∀ pair ∈ args.zip xs, pair ∈ q.args.zip a)
    (found : args.mapM (interval q) = some boxes) : xs ∈ product boxes := by
  induction args generalizing xs boxes with
  | nil =>
    simp at len found
    simp [found,product]
    exact List.length_eq_zero_iff.mp len.symm
  | cons arg args ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp [List.mapM_cons,Option.bind_eq_some_iff] at found
      obtain ⟨lo,hi,hit,rest,more,rfl⟩ := found
      obtain ⟨l,h⟩ := covers ok (pairs (arg,x) (by simp)) hit
      have tail := ih (by simpa using len) (fun p hp => pairs p (by simp [hp])) more
      rw [product,List.mem_flatMap]
      exact ⟨(x-lo).toNat,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨xs,tail,by simp; omega⟩⟩

-- Count at least one unit even for an empty interval. Otherwise a
-- contradiction in the first column could hide an enormous suffix.
def enumerate (q : Query) : Option (List (List Int)) := do
  let boxes ← q.args.toList.mapM (interval q)
  let cells := boxes.foldl (fun n b => n * max 1 (b.2-b.1).toNat) q.args.size
  guard (cells ≤ 65536)
  return (product boxes).filter fun xs => decide (Statement q xs.toArray)

theorem exact {q keys} (ok : enumerate q = some keys) :
    keys.Nodup ∧ ∀ xs, xs ∈ keys ↔ Statement q xs.toArray := by
  simp [enumerate,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨boxes,found,_,rfl⟩ := ok
  refine ⟨(distinct boxes).filter _,fun xs => ?_⟩
  simp only [List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  intro h
  exact complete h (by simpa using h.1) (by simp [← Array.mem_toList_iff]) found

-- Forgetting private coordinates turns them into existential witnesses.
theorem projected {q keys} (ok : enumerate q = some keys) (observe : List Int → α) (y : α) :
    y ∈ keys.map observe ↔ ∃ xs, Statement q xs.toArray ∧ observe xs = y := by
  simp only [List.mem_map,(exact ok).2]

private def argument (x : Int) := if x < 0 then s!"({x})" else toString x

def render (q : Query) (xs : List Int) :=
  String.intercalate " " (q.name :: xs.map argument)

def lines (source : String) : Option (List String) := do
  let q ← parse source (allowAll := true)
  let keys ← enumerate q
  return keys.map (render q)

theorem output {source rows} (ok : lines source = some rows) :
    ∃ q, parse source (allowAll := true) = some q ∧
      ∀ line, line ∈ rows ↔ ∃ xs, Statement q xs.toArray ∧ render q xs = line := by
  simp [lines,Option.bind_eq_some_iff] at ok
  obtain ⟨q,parsed,keys,found,rfl⟩ := ok
  exact ⟨q,parsed,projected found (render q)⟩

#print axioms exact
#print axioms projected
#print axioms output
end No.AnswerSupport
