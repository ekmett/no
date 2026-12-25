import RunEnvelope

/- Two checked assignments cover all weak and strict linear bounds.
   Every possible zero of a nonconstant disequality must additionally
   be outside the legal runs. Work in the original source coordinates. -/
namespace No.AffineEndpoints
open SignedText SpanCheck SpanRows
open RankedRuns (Span)

def linear (q : Query) (fs : Row) :=
  q.atoms.all fun t => (residual fs t).any (fun p => p.y == 0)

private theorem between {f : Poly} (affine : f.y = 0) {lo hi x : Int} (a : lo ≤ x) (b : x ≤ hi) :
    min (eval f lo) (eval f hi) ≤ eval f x ∧ eval f x ≤ max (eval f lo) (eval f hi) := by
  simp only [eval,QuadraticBounds.term,affine,Int.zero_mul,Int.zero_add]
  rcases Int.le_total 0 f.x with rising | falling
  · have := Int.mul_le_mul_of_nonneg_left a rising
    have := Int.mul_le_mul_of_nonneg_left b rising
    omega
  · have := Int.mul_le_mul_of_nonpos_left falling a
    have := Int.mul_le_mul_of_nonpos_left falling b
    omega

private theorem same {f g : Poly} (left : f.y = 0) (right : g.y = 0)
    {lo hi x : Int} (a : lo ≤ x) (b : x ≤ hi)
    (low : eval f lo = eval g lo) (high : eval f hi = eval g hi) :
    eval f x = eval g x := by
  have flat : (minus f g).y = 0 := by simp [minus,left,right]
  have bounds := between flat a b
  simp only [eval_minus] at bounds
  omega

private theorem at_slot {q fields x} {i : Nat} {arg : Arg} {f : Poly} (stmt : Statement q (values fields x))
    (param : q.args[i]? = some arg) (view : fields[i]? = some f) :
    (arg.natural = true → 0 ≤ eval f x) ∧
    (values fields x)[arg.origin]? = some (eval f x) ∧
    (arg.value = none ∨ arg.value = some (eval f x)) := by
  obtain ⟨ha,rfl⟩ := Array.getElem?_eq_some_iff.mp param
  obtain ⟨hf,rfl⟩ := Array.getElem?_eq_some_iff.mp view
  have live : i < (q.args.zip (values fields x)).size := by simp [values,Nat.lt_min,ha,hf]
  have member := Array.mem_of_getElem (i:=i) (h:=live) Array.getElem_zip
  simpa [values] using stmt.2.1 _ member

private theorem binding {q fields lo hi x} (row : ∀ f ∈ fields, f.y = 0)
    (a : lo ≤ x) (b : x ≤ hi)
    (low : Statement q (values fields lo)) (high : Statement q (values fields hi)) :
    Bindings q.args (values fields x) := by
  intro pair mem
  obtain ⟨i,live,rfl⟩ := Array.mem_iff_getElem.mp mem
  have bounds : i < q.args.size ∧ i < fields.size := by simpa [values,Nat.lt_min] using live
  have arg := Array.getElem?_eq_getElem bounds.1
  have field := Array.getElem?_eq_getElem bounds.2
  obtain ⟨natL,copyL,pinL⟩ := at_slot low arg field
  obtain ⟨natH,copyH,pinH⟩ := at_slot high arg field
  have affine := row _ (Array.getElem_mem bounds.2)
  rw [Array.getElem_zip]
  simp only [values,Array.getElem_map,Array.getElem?_map] at copyL copyH ⊢
  refine ⟨?_,?_,?_⟩
  · intro natural
    have := between affine a b
    have := natL natural
    have := natH natural
    omega
  · cases other : fields[q.args[i].origin]? with
    | none => rw [other] at copyL; contradiction
    | some f =>
      rw [other,Option.map_some] at copyL copyH
      exact congrArg some (same (row _ (Array.mem_of_getElem? other)) affine a b
        (Option.some.inj copyL) (Option.some.inj copyH))
  · cases pin : q.args[i].value with
    | none => exact .inl rfl
    | some v =>
      simp [pin] at pinL pinH
      have := between affine a b
      exact .inr (congrArg some (by omega))

theorem interior {q lo hi x} {fields : Row} (row : ∀ f ∈ fields, f.y = 0)
    (guards : linear q fields = true) (a : lo ≤ x) (b : x ≤ hi)
    (low : Statement q (values fields lo)) (high : Statement q (values fields hi))
    (clear : x ∉ exclusions q fields) : Statement q (values fields x) := by
  refine ⟨by simpa [values] using low.1,binding row a b low high,?_⟩
  simp only [linear,Array.all_eq_true_iff_forall_mem,Option.any_eq_true,beq_iff_eq] at guards
  intro t ht
  obtain ⟨f,found,flat⟩ := guards t ht
  have l := (holds_iff found _).mp (low.2.2 _ ht)
  have r := (holds_iff found _).mp (high.2.2 _ ht)
  have bounds := between flat a b
  apply (holds_iff found _).mpr
  cases test : t.less <;> cases neg : t.negated <;> simp [test,neg] at l r ⊢
  · intro zero
    have nonzero : f.x ≠ 0 := by
      intro fixed
      simp [eval,QuadraticBounds.term,fixed,flat] at zero l
      contradiction
    exact clear (excluded ht test neg found flat nonzero zero)
  all_goals omega

private def passes (q : Query) (fields : Row) (rs : List Span) (i : Nat) :=
  (RankedRuns.select rs i).all fun x => decide (Statement q (values fields x))

-- An empty set has no obligations. For a singleton the two endpoints
-- coincide. All membership queries use the surviving integer runs.
def extrema (q : Query) (fields : Row) (rs : List Span) :=
  passes q fields rs 0 && passes q fields rs (RankedRuns.size rs - 1)

def check (q : Query) (fields : Row) (rs : List Span) :=
  extrema q fields rs && (exclusions q fields).all (fun x => (RankedRuns.rank rs x).isNone)

theorem check_iff {q fields rs} (normal : RankedRuns.Normal rs)
    (row : ∀ f ∈ fields, f.y = 0) (guards : linear q fields = true) :
    check q fields rs = true ↔ ∀ x ∈ RankedRuns.values rs, Statement q (values fields x) := by
  simp only [check,extrema,Bool.and_eq_true,passes,Option.all_eq_true,decide_eq_true_eq,
    List.all_eq_true,Option.isNone_iff_eq_none,RankedRuns.select_eq,← RankedRuns.length]
  constructor
  · rintro ⟨⟨first,last⟩,holes⟩ x mem
    obtain ⟨i,inside,rfl⟩ := List.mem_iff_getElem.mp mem
    have left := Nat.lt_of_le_of_lt (Nat.zero_le _) inside
    have right : (RankedRuns.values rs).length-1 < (RankedRuns.values rs).length := by omega
    apply interior row guards (RunEnvelope.sorted_at normal inside (Nat.zero_le _))
      (RunEnvelope.sorted_at normal right (by omega))
      (first _ (List.getElem?_eq_getElem left)) (last _ (List.getElem?_eq_getElem right))
    intro hole
    have missing := holes _ hole
    have known := (normal.rank_iff _ i).mpr
      ((RankedRuns.select_eq rs i).trans (List.getElem?_eq_getElem inside))
    rw [missing] at known
    contradiction
  · intro all
    refine ⟨⟨fun _ h => all _ (List.mem_of_getElem? h),
      fun _ h => all _ (List.mem_of_getElem? h)⟩,?_⟩
    intro x hole
    cases hit : RankedRuns.rank rs x with
    | none => rfl
    | some i =>
      have mem := List.mem_of_getElem?
        ((RankedRuns.select_eq rs i).symm.trans ((normal.rank_iff _ i).mp hit))
      exact (exclusions_ok (all x mem) hole).elim

-- Only affine residuals permit this shortcut. A remaining square
-- keeps the original per-run interval checks, including its interior.
def validate (q : Query) (fields : Row) (rs : List Span) :=
  if fields.all (fun f => f.y == 0) && linear q fields then check q fields rs
  else rs.all (fun s => validates s q fields)

theorem validate_ok {q fields rs} (normal : RankedRuns.Normal rs)
    (ok : validate q fields rs = true) :
    ∀ x ∈ RankedRuns.values rs, Statement q (values fields x) := by
  unfold validate at ok
  split at ok
  · next ready =>
    simp only [Bool.and_eq_true,Array.all_eq_true_iff_forall_mem,beq_iff_eq] at ready
    exact (check_iff normal ready.1 ready.2).mp ok
  · intro x mem
    obtain ⟨s,member,inside⟩ := (RankedRuns.mem_values rs x).mp mem
    exact validates_ok (List.all_eq_true.mp ok s member) inside

-- The compiler already constructs its runs by splitting at every
-- excluded value. It can use the same law without searching those
-- runs a second time for roots that it has just removed.
def reduced (q : Query) (fields : Row) (rs : List Span)
    (_ : ∀ f ∈ fields, f.y = 0)
    (_ : ∀ x ∈ RankedRuns.values rs, x ∉ exclusions q fields) :=
  if linear q fields then extrema q fields rs
  else rs.all (fun s => validates s q fields)

theorem reduced_eq {q fields rs} (normal : RankedRuns.Normal rs) (row clear) :
    reduced q fields rs row clear = validate q fields rs := by
  have affine : fields.all (fun f => f.y == 0) = true := by
    simp only [Array.all_eq_true_iff_forall_mem,beq_iff_eq]
    exact row
  have holes : (exclusions q fields).all (fun x => (RankedRuns.rank rs x).isNone) = true := by
    apply List.all_eq_true.mpr
    intro x mem
    cases hit : RankedRuns.rank rs x with
    | none => rfl
    | some i =>
      have legal := List.mem_of_getElem?
        ((RankedRuns.select_eq rs i).symm.trans ((normal.rank_iff _ i).mp hit))
      exact (clear x legal mem).elim
  simp only [reduced,validate,affine,Bool.true_and,check,holes,Bool.and_true]

-- Both extrema pass. One affine hole and one genuine quadratic
-- hole are invisible there. Each disappears in the disjoint runs.
#guard Id.run do
  let full := [Span.mk (-2) 2]
  let split := [Span.mk (-2) (-1),Span.mk 1 2]
  let fs : Row := #[⟨1,0,0⟩]
  for expr in ["x","(int_mul x x)"] do
    let some q := SignedText.parse s!"p : int -> type = x => ne {expr} 0. %query p _."
      | return false
    unless passes q fs full 0 && passes q fs full 4 &&
        !validate q fs full && validate q fs split && validate q fs [] do return false
  return true

#print axioms interior
#print axioms check_iff
#print axioms validate_ok
#print axioms reduced_eq
end No.AffineEndpoints
