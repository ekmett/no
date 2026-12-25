import AffineSampler
import SpanCheck

/- A row formula for one branch of a signed query. Check it on the
   entire closed span before using it in place of a private search.
   A formula may contain constants, signed offsets and scaled roots. -/
namespace No.SpanRows
open SignedText FusedSweep RankedRuns SpanCheck
open AffineCover (Branch tuple)

abbrev Poly := Line Int
abbrev Row := Array Poly

def values (r : Row) (x : Int) : Array Int := r.map (eval · x)

def constant (z : Int) : Poly := ⟨0,0,z⟩
private def plus (p q : Poly) : Poly := ⟨p.x+q.x,p.y+q.y,p.bias+q.bias⟩
def minus (p q : Poly) : Poly := ⟨p.x-q.x,p.y-q.y,p.bias-q.bias⟩

-- Reject a product if a cubic or quartic term remains. Large
-- coefficients change the arithmetic cost, never the number of rows.
private def times (p q : Poly) : Option Poly := do
  guard (p.y*q.y = 0 ∧ p.y*q.x + p.x*q.y = 0)
  return ⟨p.x*q.bias + p.bias*q.x,p.y*q.bias + p.x*q.x + p.bias*q.y,p.bias*q.bias⟩

theorem eval_constant (z x) : eval (constant z) x = z := by
  simp [eval,constant,QuadraticBounds.term]

private theorem eval_plus (p q x) : eval (plus p q) x = eval p x + eval q x := by
  simp only [eval,plus,QuadraticBounds.term]
  grind

theorem eval_minus (p q x) : eval (minus p q) x = eval p x - eval q x := by
  simp only [eval,minus,QuadraticBounds.term]
  grind

private theorem eval_times {p q z} (ok : times p q = some z) (x) :
    eval z x = eval p x * eval q x := by
  simp [times,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨quartic,cubic⟩,rfl⟩ := ok
  simp only [eval,QuadraticBounds.term]
  have := congrArg (fun a => a*x*x*x*x) quartic
  have := congrArg (fun a => a*x*x*x) cubic
  grind

private def lower (r : Row) : Expr → Option Poly
  | .lit z => some (constant z)
  | .arg i => r[i]?
  | .bin op a b => do
    let p ← lower r a
    let q ← lower r b
    match op with
    | .add => return plus p q
    | .mul => times p q
    | .sub => return minus p q

private theorem lower_ok {r e p} (ok : lower r e = some p) (x) :
    eval p x = e.eval (values r x) := by
  induction e generalizing p with
  | lit z => cases ok; exact eval_constant z x
  | arg i =>
    rw [lower] at ok
    simp [Expr.eval,values,ok]
  | bin op a b left right =>
    rw [lower] at ok
    obtain ⟨p,h,q,g,done⟩ := by simpa only [Option.bind_eq_bind,Option.bind_eq_some_iff] using ok
    rw [Expr.eval,← left h,← right g]
    cases op with
    | add => cases done; exact eval_plus p q x
    | mul => exact eval_times done x
    | sub => cases done; exact eval_minus p q x

def residual (r : Row) (t : Atom) : Option Poly := do
  let p ← lower r t.left
  let q ← lower r t.right
  return minus p q

theorem holds_iff {r t p} (found : residual r t = some p) (x) :
    t.holds (values r x) ↔
      ((if t.less then eval p x < 0 else eval p x ≠ 0) ↔ t.negated = false) := by
  simp [residual,Option.bind_eq_some_iff] at found
  obtain ⟨_,left,_,right,rfl⟩ := found
  rw [Atom.holds,eval_minus,lower_ok left,lower_ok right]
  cases t.less <;> simp <;> omega

-- An affine disequality can remove a single root. Confirm the
-- proposed point against the residual, so a nonintegral quotient
-- cannot exclude a satisfying assignment.
private def forbidden (r : Row) (t : Atom) : Option Int := do
  guard (!t.less && !t.negated)
  let p ← residual r t
  guard (p.y = 0 ∧ p.x ≠ 0)
  let x := -p.bias/p.x
  guard (eval p x = 0)
  return x

def exclusions (q : Query) (r : Row) := q.atoms.toList.filterMap (forbidden r)

theorem exclusions_ok {q r x} (ok : Statement q (values r x)) :
    x ∉ exclusions q r := by
  intro mem
  obtain ⟨t,atom,found⟩ := List.mem_filterMap.mp mem
  simp [forbidden,guard,Option.bind_eq_some_iff] at found
  obtain ⟨⟨less,neg⟩,p,ready,_,zero,rfl⟩ := found
  have valid := (holds_iff ready _).mp (ok.2.2 t (Array.mem_toList_iff.mp atom))
  simp [less,neg,zero] at valid

theorem excluded {q : Query} {t r p x} (member : t ∈ q.atoms)
    (ne : t.less = false) (direct : t.negated = false)
    (found : residual r t = some p) (flat : p.y = 0)
    (vary : p.x ≠ 0) (root : eval p x = 0) : x ∈ exclusions q r := by
  have eq : -p.bias = p.x*x := by
    simp [eval,QuadraticBounds.term,flat] at root
    omega
  have div : -p.bias/p.x = x := by rw [eq,Int.mul_ediv_cancel_left _ vary]
  exact List.mem_filterMap.mpr ⟨t,Array.mem_toList_iff.mpr member,by
    simp [forbidden,guard,found,flat,vary,ne,direct,div,root]⟩

private def equal (s : Span) (p q : Poly) := check s (minus p q) false true

private theorem equal_ok {s p q x} (ok : equal s p q = true) (live : s.has x) :
    eval p x = eval q x := by
  have := check_ok ok live
  simp [eval_minus] at this
  omega

private def guardHolds (s : Span) (r : Row) (t : Atom) : Bool :=
  (residual r t).any fun p => check s p t.less t.negated

private theorem guard_ok {s r t x} (ok : guardHolds s r t = true) (live : s.has x) :
    t.holds (values r x) := by
  simp [guardHolds,Option.any_eq_true] at ok
  obtain ⟨_,found,valid⟩ := ok
  exact (holds_iff found _).mpr (check_ok valid live)

private def bound (s : Span) (r : Row) (a : Arg) (p : Poly) : Bool :=
  (!a.natural || check s p true true) &&
    (r[a.origin]?).any (equal s p) &&
    (a.value.all fun z => equal s p (constant z))

private theorem bound_ok {s r a p x} (ok : bound s r a p = true) (live : s.has x) :
    (a.natural = true → 0 ≤ eval p x) ∧
    (values r x)[a.origin]? = some (eval p x) ∧
    (a.value = none ∨ a.value = some (eval p x)) := by
  simp [bound,Option.any_eq_true,Option.all_eq_true] at ok
  obtain ⟨⟨natural,q,read,same⟩,fixed⟩ := ok
  refine ⟨?_,by simp [values,read,equal_ok same live],?_⟩
  · intro h
    have := check_ok (natural.resolve_left (by simp [h])) live
    simpa using this
  · cases pin : a.value with
    | none => exact .inl rfl
    | some z =>
      have eq := equal_ok (fixed z pin) live
      exact .inr (congrArg some (eq.trans (eval_constant z x)).symm)

def validates (s : Span) (q : Query) (r : Row) : Bool :=
  q.args.size == r.size &&
    (q.args.zip r).all (fun pair => bound s r pair.1 pair.2) &&
    q.atoms.all (guardHolds s r)

theorem validates_ok {s q r x} (ok : validates s q r = true) (live : s.has x) :
    Statement q (values r x) := by
  simp only [validates,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true_iff_forall_mem] at ok
  obtain ⟨⟨size,bindings⟩,atoms⟩ := ok
  refine ⟨by simp [values,size],?_,fun t mem => guard_ok (atoms t mem) live⟩
  intro pair mem
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp mem
  have valid : i < (q.args.zip r).size := by simpa [values] using hi
  have hit := bindings _ (Array.mem_of_getElem (i:=i) (h:=valid) Array.getElem_zip)
  rw [Array.getElem_zip]
  simp only [values,Array.getElem_map]
  exact bound_ok hit live

def view (v : AffineView.View) : Poly :=
  ⟨if v.reflected then -1 else 1,0,v.offset⟩

theorem eval_view (v x) : eval (view v) x = v.eval x := by
  cases h : v.reflected <;> simp [eval,view,h,QuadraticBounds.term,AffineView.View.eval] <;> omega

theorem project (mask : List Bool) (fs : List Poly) (x : Int) :
    AnswerSupport.select mask (fs.map (eval · x)) =
      (AnswerSupport.select mask fs).map (eval · x) := by
  induction fs generalizing mask with
  | nil => simp [AnswerSupport.select]
  | cons f fs ih =>
    cases mask with
    | nil => simp [AnswerSupport.select]
    | cons b mask => cases b <;> simp [AnswerSupport.select] at ih ⊢ <;> exact ih mask

private def same (s : Span) : List Poly → List Poly → Bool
  | [],[] => true
  | p::ps,q::qs => equal s p q && same s ps qs
  | _,_ => false

private theorem same_ok {s fs gs x} (ok : same s fs gs = true) (live : s.has x) :
    fs.map (eval · x) = gs.map (eval · x) := by
  induction fs generalizing gs with
  | nil => cases gs <;> simp_all [same]
  | cons p ps ih =>
    cases gs with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp ok
      rw [List.map_cons,List.map_cons,equal_ok now live,ih later]

-- Check the whole visible tuple, including repeated arguments and
-- constants. A branch can be a singleton with nonconstant views.
def displays {n : Nat} (b : Branch n) (mask : List Bool) (r : Row) :=
  same b.root (AnswerSupport.select mask r.toList)
    (view b.anchor :: List.ofFn fun i => view (b.members i))

theorem displays_ok {n mask r x} {b : Branch n} (ok : displays b mask r = true)
    (inside : b.root.has x) :
    AnswerSupport.select mask (values r x).toList = tuple (b.read x) := by
  unfold displays at ok
  rw [values,Array.toList_map,project,same_ok ok inside,List.map_cons,eval_view]
  rw [tuple,Branch.read]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [eval_view]

-- Interpolation is just a source of proposals. Endpoint agreement
-- does not imply that any interior arithmetic guard holds.
private def interpolate (s : Span) (ab : Int × Int) : Option Poly := do
  let slope := if s.high = s.low then 0 else (ab.2-ab.1)/(s.high-s.low)
  let f : Poly := ⟨slope,0,ab.1-slope*s.low⟩
  guard (eval f s.high = ab.2)
  return f

def through (s : Span) (left right : List Int) : Option Row := do
  guard (left.length = right.length)
  let row ← (left.zip right).mapM (interpolate s)
  return row.toArray

-- Every interpolated coordinate is affine, even when the guards
-- checked above are genuinely quadratic.
theorem through_affine {s left right r} (ok : through s left right = some r) :
    ∀ p ∈ r, p.y = 0 := by
  simp [through,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,ps,made,rfl⟩ := ok
  suffices ∀ (xs : List (Int × Int)) (fs : List Poly), xs.mapM (interpolate s) = some fs → ∀ p ∈ fs, p.y = 0 by
    simpa using this _ _ made
  intro xs
  induction xs with
  | nil => simp
  | cons ab xs ih =>
    intro fs found
    simp [List.mapM_cons,Option.bind_eq_some_iff] at found
    obtain ⟨p,head,tail,rest,rfl⟩ := found
    refine List.forall_mem_cons.mpr ⟨?_,ih tail rest⟩
    simp [interpolate,guard,Option.bind_eq_some_iff] at head
    obtain ⟨_,rfl⟩ := head
    rfl

#print axioms holds_iff
#print axioms excluded
#print axioms exclusions_ok
#print axioms through_affine
#print axioms validates_ok
#print axioms displays_ok
end No.SpanRows
