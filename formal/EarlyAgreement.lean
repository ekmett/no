import Extraction

/- Sampled recovery of a table of arbitrary width. All rows used in
   one query are readings of the same authenticated column oracles. -/
namespace No.EarlyAgreement
open Polynomial Batch Extraction Distance
open Classical

abbrev Residual (F I : Type) := F → (I → F) → (I → F) → F

variable {F I J : Type} [Lean.Grind.Field F]

def eval (R : J → Residual F I) (g : F) (t : I → F → F) (j : J) (x : F) :=
  R j x (fun i => t i x) (fun i => t i (g*x))

def RowBound (n d : Nat) (r : Residual F I) :=
  ∀ a b : I → F → F, (∀ i, Degree (n-1) (a i)) → (∀ i, Degree (n-1) (b i)) →
    Degree d (fun x => r x (fun i => a i x) (fun i => b i x))

-- A public local constraint must ignore every possible next row.
-- Its quotient needs no shifted test and can have degree up to 2n−1.
def BoundFor (n : Nat) (R : J → Residual F I) (localOnly : J → Bool) :=
  ∀ j, if localOnly j then
    (∀ x a b c, R j x a b = R j x a c) ∧ RowBound n (3*n-1) (R j)
  else RowBound n (2*n-1) (R j)

abbrev Bound (n : Nat) (R : J → Residual F I) :=
  BoundFor n R (fun _ => false)

def Valid (n : Nat) (g : F) (R : J → Residual F I) (t : I → F → F) :=
  ∀ x, x^n = 1 → ∀ j, eval R g t j x = 0

def Near (n : Nat) (xs : List F) (v p : Col F) :=
  Degree (n-1) p ∧ ∃ bad, count xs bad ≤ lost n ∧ ∀ x ∈ xs, ¬bad x → p x = v x

-- Only the authenticated column, fixed domain and degree enter the
-- decoder. The default branch is unreachable on a successful extraction.
noncomputable def decode (n : Nat) (xs : List F) (v : Col F) : Col F :=
  if fit : ∃ p, Near n xs v p then fit.choose else fun _ => 0

variable {n : Nat} {g : F} {xs pairs : List F} {R : J → Residual F I}
  {localOnly : J → Bool} {t : I → Col F} {v p : Col F}

theorem canonical (dom : Domain n xs) (fit : Near n xs v p) : decode n xs v = p := by
  have hit : ∃ w, Near n xs v w := ⟨p,fit⟩
  rw [decode,dif_pos hit]
  obtain ⟨a,bad,few,eq⟩ := hit.choose_spec
  obtain ⟨b,other,small,same⟩ := fit
  have space := room n dom.size
  rw [← dom.length] at space
  exact Batch.unique dom.distinct (by omega) few small a b eq same

-- One local quotient per equation, computed using the current and next
-- authenticated row at a sample. It is never supplied by the prover.
def quotient (n : Nat) (g : F) (R : J → Residual F I) (t : I → Col F) (j : J) : Col F :=
  fun x => eval R g t j x / (x^n-1)

def tests (n : Nat) (v : Col F) := [v,fun x => x^n*v x]

def columnsFor (n : Nat) (g : F) (R : J → Residual F I) (t : I → Col F)
    (localOnly : J → Bool) (is : List I) (js : List J) :=
  is.flatMap (fun i => tests n (t i)) ++ js.flatMap fun j =>
    let q := quotient n g R t j
    if localOnly j then [q] else tests n q

abbrev columns (n : Nat) (g : F) (R : J → Residual F I) (t : I → Col F) :=
  columnsFor n g R t (fun _ => false)

-- The table and the public constraints are fixed before the batching
-- coefficients. Both signs of each checked pair evaluate this same sum.
-- The frequency is over query sequences after fixing the fold layers.
def HeavyFor (n : Nat) (pairs : List F) (g : F) (R : J → Residual F I) (t : I → Col F)
    (localOnly : J → Bool) :=
  ∃ (is : List I) (js : List J) (ws : List (Col F × F))
    (folds : Sampling.Transcript F) (ok : F → Bool),
    (∀ i, i ∈ is) ∧ (∀ j, j ∈ js) ∧
    ws.map Prod.fst = columnsFor n g R t localOnly is js ∧
    Sampling.bound folds = 2*n-1 ∧
    Batch.regular (Combined.domain pairs) (2*n-1) (lost n) (fun _ => 0) ws ∧
    Proximity.Clean pairs folds (pairs.length/6) ∧
    (∀ x ∈ pairs, ok x = true → Combined.Checked folds (Batch.sum (fun _ => 0) ws) x) ∧
    pairs.length^512 < 2^134 * ((Sampling.draws pairs 512).filter (fun v => v.all ok)).length

abbrev Heavy (n : Nat) (pairs : List F) (g : F) (R : J → Residual F I) (t : I → Col F) :=
  HeavyFor n pairs g R t (fun _ => false)

set_option exponentiation.threshold 520 in
theorem joint (arity : pairs.length = 2*n) (odd : (2:F) ≠ 0) (heavy : HeavyFor n pairs g R t localOnly) :
    ∃ (is : List I) (js : List J), (∀ i, i ∈ is) ∧ (∀ j, j ∈ js) ∧
      Batch.Joint (Combined.domain pairs) (2*n-1) (lost n) (fun _ => 0)
        (columnsFor n g R t localOnly is js) := by
  obtain ⟨is,js,ws,folds,ok,allI,allJ,cols,rate,reg,clean,checked,many⟩ := heavy
  refine ⟨is,js,allI,allJ,?_⟩
  rw [← cols,← rate,lost,← arity]
  rw [← rate,lost,← arity] at reg
  exact Classical.byContradiction fun far =>
    Nat.not_lt_of_ge (Combined.query_bound odd clean reg far ok checked) many

private theorem rotate {k : Nat} (deg : Degree k p) (g : F) :
    Degree k (fun x => p (g*x)) := by
  induction deg with
  | constant => exact .constant _
  | @step _ a c _ ih =>
    have eq : (fun x => c + g*x*a (g*x)) = (fun x => c + x*(g*a (g*x))) := by
      funext x; grind
    change Degree _ (fun x => c + g*x*a (g*x))
    rw [eq]
    exact .step c (ih.scale g)

private noncomputable def good (xs : List F) (bad : F → Prop) :=
  xs.filter fun x => @decide (¬bad x) (Classical.propDecidable _)

private theorem points {bad : F → Prop} (dom : Domain n xs) (few : count xs bad ≤ lost n) :
    (good xs bad).Nodup ∧ 3*n ≤ (good xs bad).length ∧
    ∀ x ∈ good xs bad, x ∈ xs ∧ ¬bad x := by
  unfold good
  refine ⟨List.Pairwise.filter _ dom.distinct,?_,?_⟩
  · rw [filter_count]
    have := complement xs bad
    have len := dom.length
    unfold lost at few
    omega
  · intro x hx
    obtain ⟨inXs,ok⟩ := List.mem_filter.mp hx
    exact ⟨inXs,@of_decide_eq_true _ (Classical.propDecidable _) ok⟩

-- Every shifted test uses the same agreement set.
private theorem low {bad : F → Prop} (dom : Domain n xs) (few : count xs bad ≤ lost n)
    (both : ∀ w ∈ tests n v, FitsOn xs (2*n-1) bad w) :
    Degree (n-1) (decode n xs v) ∧ ∀ x ∈ xs, ¬bad x → decode n xs v x = v x := by
  let ys := good xs bad
  obtain ⟨sep,enough,subset⟩ := points dom few
  have fits : ∀ w ∈ tests n v, Composition.Fits ys (2*n-1) w := by
    intro w hw
    obtain ⟨a,deg,h⟩ := both w hw
    exact ⟨a,deg,fun x hx => h x (subset x hx).1 (subset x hx).2⟩
  obtain ⟨a,deg,eq⟩ := Composition.trace_degree (n:=n) (v:=v)
    sep (fun x hx => dom.nonzero x (subset x hx).1)
    enough (fits _ (by simp [tests])) (fits _ (by simp [tests]))
  have agree : ∀ x ∈ xs, ¬bad x → a x = v x := fun x hx ok =>
    eq x (List.mem_filter.mpr ⟨hx,@decide_eq_true _ (Classical.propDecidable _) ok⟩)
  rw [canonical dom (v:=v) (p:=a) ⟨deg,bad,few,agree⟩]
  exact ⟨deg,agree⟩

-- The same decoded polynomial must work in every execution that
-- authenticates this column. A rotation loses at most one more copy
-- of the common exceptional set, regardless of the number of columns.
theorem extract {is : List I} {js : List J} (dom : Domain n xs)
    (perm : (xs.map (g*·)).Perm xs) (bound : BoundFor n R localOnly)
    (allI : ∀ i, i ∈ is) (allJ : ∀ j, j ∈ js)
    (jointly : Batch.Joint xs (2*n-1) (lost n) (fun _ => 0) (columnsFor n g R t localOnly is js)) :
    (∀ i, Near n xs (t i) (decode n xs (t i))) ∧
    Valid n g R (fun i => decode n xs (t i)) := by
  obtain ⟨bad,few,_,all⟩ := jointly
  let a := fun i => decode n xs (t i)
  have col (i : I) := low (v:=t i) dom few fun w hw =>
    all w (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,allI i,hw⟩))
  refine ⟨fun i => ⟨(col i).1,bad,few,(col i).2⟩,?_⟩
  have rotated : count xs (fun x => bad (g*x)) ≤ lost n := by
    rw [← Proximity.count_map xs (g*·) bad,← filter_count]
    rw [(perm.filter _).length_eq,filter_count]
    exact few
  have table (x : F) (hx : x ∈ xs) (ok : ¬bad x) :
      (fun i => a i x) = fun i => t i x := funext fun i => (col i).2 x hx ok
  have space := room n dom.size
  rw [← dom.length] at space
  intro u root j
  let q := quotient n g R t j
  have checks : ∀ v ∈ (if localOnly j then [q] else tests n q),
      FitsOn xs (2*n-1) bad v := fun v hv =>
    all v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,allJ j,hv⟩))
  have deg (i) := (col i).1
  have nextDeg (i) := rotate (deg i) g
  have pos := dom.size
  have vanish (b : Col F) (eq : ∀ x, eval R g a j x - (x^n-1)*b x = 0) :
      eval R g a j u = 0 := by
    have atRoot := eq u
    rw [root] at atRoot
    grind
  have limit := bound j
  split at limit
  · rename_i here
    rw [if_pos here] at checks
    obtain ⟨b,dq,exactQ⟩ := checks q List.mem_cons_self
    have numerator : Degree (3*n-1) (eval R g a j) :=
      limit.2 a (fun i x => a i (g*x)) deg nextDeg
    have product : Degree (3*n-1) (fun x => (x^n-1)*b x) :=
      (((power n).sub (const n 1)).mul dq).weaken (by omega)
    obtain ⟨sep,len,subset⟩ := points dom few
    have same := (numerator.sub product).zeros _ sep (by omega) (by
      intro x hx
      obtain ⟨mem,ok⟩ := subset x hx
      have nz := dom.coset x mem
      change eval R g a j x - (x^n-1)*b x = 0
      rw [eval,table x mem ok,limit.1 x _ _ (fun i => t i (g*x)),exactQ x mem ok]
      unfold q quotient eval
      grind)
    exact vanish b same
  · rename_i here
    rw [if_neg here] at checks
    let b := decode n xs q
    obtain ⟨dq,exactQ⟩ := low dom few checks
    have numerator : Degree (2*n-1) (eval R g a j) :=
      limit a (fun i x => a i (g*x)) deg nextDeg
    have product : Degree (2*n-1) (fun x => (x^n-1)*b x) :=
      (((power n).sub (const n 1)).mul dq).weaken (by omega)
    have same := Agreement.common (g:=id) (by simpa using dom.distinct) space few rotated few
      (numerator.sub product) (by
        intro x hx good next _
        have hx' := perm.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩)
        have nz := dom.coset x hx
        change eval R g a j x - (x^n-1)*decode n xs q x = 0
        rw [eval,table x hx good,table (g*x) hx' next,exactQ x hx good]
        unfold q quotient eval
        grind)
    exact vanish b same

theorem valid (arity : pairs.length = 2*n) (odd : (2:F) ≠ 0)
    (dom : Domain n (Combined.domain pairs))
    (perm : ((Combined.domain pairs).map (g*·)).Perm (Combined.domain pairs))
    (bound : BoundFor n R localOnly) (heavy : HeavyFor n pairs g R t localOnly) :
    Valid n g R (fun i => decode n (Combined.domain pairs) (t i)) := by
  obtain ⟨_,_,allI,allJ,hit⟩ := joint arity odd heavy
  exact (extract dom perm bound allI allJ hit).2

-- On-domain equality suffices. In particular an early commitment need
-- not assign values to any off-domain queries to fix the decoded rows.
theorem fixed {E : Type} (slot : E → I) (early : E → Col F)
    (same : ∀ i x, x ∈ Combined.domain pairs → t (slot i) x = early i x)
    (arity : pairs.length = 2*n) (odd : (2:F) ≠ 0)
    (dom : Domain n (Combined.domain pairs))
    (perm : ((Combined.domain pairs).map (g*·)).Perm (Combined.domain pairs))
    (bound : BoundFor n R localOnly) (heavy : HeavyFor n pairs g R t localOnly) :
    ∃ a, Valid n g R a ∧ ∀ i, a (slot i) = decode n (Combined.domain pairs) (early i) := by
  obtain ⟨_,_,allI,allJ,hit⟩ := joint arity odd heavy
  obtain ⟨near,ok⟩ := extract dom perm bound allI allJ hit
  refine ⟨_,ok,fun i => Eq.symm (canonical dom ?_)⟩
  obtain ⟨deg,bad,few,agree⟩ := near (slot i)
  exact ⟨deg,bad,few,fun x hx good => (agree x hx good).trans (same i x hx)⟩

#print axioms canonical
#print axioms joint
#print axioms extract
#print axioms valid
#print axioms fixed
end No.EarlyAgreement
