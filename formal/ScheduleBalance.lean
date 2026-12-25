import ScheduleUsage

/- A sufficient resource condition on first-order, single-input clauses.
   Compare linear coefficients on the original clause levels. A premise
   transfers its input demand to its answer, independently of any later
   use as a type index or as a parameter of another premise. -/
namespace No.Coverage.Schedule.Data.Live

-- Projection only through a rigid declared constructor. Under arbitrary
-- substitution such a prefix keeps both its symbol and field position.
def admitted (sig : Signature) (n : Nat) : P → Bool
  | .var i => decide (i < n)
  | .symbol k => (sig.lookup k).isSome
  | .app f x => (grade sig f).isSome && admitted sig n f && admitted sig n x

private theorem slot {sig f q} (ok : grade sig f = some q) (s) :
    grade sig (act s f) = some q := by
  have stable {t} (h : (head t).isSome) : head (act s t) = head t ∧
      arity (act s t) = arity t := by
    induction t with
    | var => contradiction
    | symbol => exact ⟨rfl,rfl⟩
    | app f x ih _ =>
      obtain ⟨same,len⟩ := ih h
      exact ⟨same,congrArg Nat.succ len⟩
  have known : (head f).isSome := by
    cases h : head f with
    | none => simp [grade,h] at ok
    | some => rfl
  obtain ⟨h,len⟩ := stable known
  rwa [grade,h,len]

private theorem substitute {sig n p} (ok : admitted sig n p) (s v) :
    weight sig v (act s p) = weight sig (fun i => weight sig v (s i)) p := by
  induction p with
  | var | symbol => rfl
  | app f x left right =>
    simp only [admitted,Bool.and_eq_true,Option.isSome_iff_exists] at ok
    obtain ⟨⟨⟨q,hit⟩,fok⟩,xok⟩ := ok
    simp only [act,weight,slot hit s,hit,left fok,right xok]

def total (sig : Signature) (v : Nat → Nat) (xs : Row) :=
  (xs.map (weight sig v)).sum

private theorem totals {sig n xs} (ok : ∀ x ∈ xs, admitted sig n x) (s v) :
    total sig v (request s xs) = total sig (fun i => weight sig v (s i)) xs := by
  unfold total request
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x mem => substitute (ok x mem) s v)

private theorem plus (f g : Nat → Nat) (xs : List Nat) :
    (xs.map fun i => f i + g i).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

private theorem scale (f : Nat → Nat) (ys : List Nat) (k : Nat) :
    (ys.map fun i => k * f i).sum = k * (ys.map f).sum := by
  induction ys with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.mul_add]

private theorem unit (v : Nat → Nat) (j n : Nat) :
    ((List.range n).map fun i => Footprint.singleton i j * v i).sum =
      if j < n then v j else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append_nat,ih]
    by_cases same : j = n
    · subst j
      simp [Footprint.singleton]
    · have bound : j < n+1 ↔ j < n := by omega
      simp [Footprint.singleton,same,bound]

private theorem expand {sig n x} (ok : admitted sig n x) (v) :
    weight sig v x = ((List.range n).map fun i =>
      weight sig (Footprint.singleton i) x * v i).sum := by
  induction x with
  | var j =>
    simp only [weight,unit,if_pos (of_decide_eq_true ok)]
  | symbol k => simp [weight,List.map_const',List.sum_replicate_nat]
  | app f x left right =>
    simp only [admitted,Bool.and_eq_true,Option.isSome_iff_exists] at ok
    obtain ⟨⟨⟨q,hit⟩,fok⟩,xok⟩ := ok
    simp only [weight,hit,Nat.add_mul,Nat.mul_assoc]
    rw [plus,scale,← left fok,← right xok]

private theorem expand_all {sig n xs} (ok : ∀ x ∈ xs, admitted sig n x) (v) :
    total sig v xs = ((List.range n).map fun i =>
      total sig (Footprint.singleton i) xs * v i).sum := by
  induction xs with
  | nil => simp [total,List.map_const',List.sum_replicate_nat]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    simp only [total,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    rw [plus,← expand head,← ih tail]

def balanced (sig : Signature) (n : Nat) (lhs rhs : Row) :=
  lhs.all (admitted sig n) && rhs.all (admitted sig n) &&
    (List.range n).all fun i =>
      total sig (Footprint.singleton i) lhs == total sig (Footprint.singleton i) rhs

theorem balanced_substitution {sig n lhs rhs} (ok : balanced sig n lhs rhs) (s v) :
    total sig v (request s lhs) = total sig v (request s rhs) := by
  simp only [balanced,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  rw [totals ok.1.1,totals ok.1.2,expand_all ok.1.1,expand_all ok.1.2]
  exact congrArg List.sum (List.map_congr_left fun i mem => by rw [ok.2 i mem])

-- Count both sides in the same namespace, including slots after earlier
-- proofs. Equal input/output totals on premises then cancel over Nat.
def conserves (sig : Signature) (r : Clause) :=
  r.inputs.length == 1 && (r.calls.all fun c => c.inputs.length == 1) &&
  balanced sig r.slots.length (r.inputs ++ r.calls.map Call.result)
    (r.result :: r.calls.flatMap Call.inputs)

private theorem premises {sig s v} {cs : List Call} (ok : ∀ c ∈ cs,
    total sig v (request s c.inputs) = weight sig v (act s c.result)) :
    total sig v (request s (cs.flatMap Call.inputs)) =
      total sig v (request s (cs.map Call.result)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have remaining := ih tail
    simp only [total,request,List.flatMap_cons,List.map_append,List.map_cons,
      List.sum_append_nat,List.sum_cons] at head remaining ⊢
    rw [head,remaining]

def balancedGroup (d : Checked) :=
  d.group.members.all fun p => p.clauses.all (conserves d.sig)

theorem demand {d policy parameters f xs y proof} (ok : balancedGroup d)
    (run : Fold.Execution d.group parameters policy f xs y proof) (v) :
    total d.sig v xs = weight d.sig v y := by
  induction run with
  | @apply p r s a member clause _ _ _ placed _ ih =>
    have row := List.all_eq_true.mp (List.all_eq_true.mp ok p member) r clause
    have eq := balanced_substitution (Bool.and_eq_true_iff.mp row).2 s v
    have calls := premises (sig:=d.sig) (s:=s) (v:=v) (cs:=r.calls) (by
      intro c hc
      obtain ⟨t,hit⟩ := placed c hc
      exact ih c hc t hit)
    simp only [total,request,List.map_append,List.map_cons,List.sum_append_nat,List.sum_cons] at eq calls ⊢
    exact Nat.add_right_cancel (eq.trans (congrArg (_ + ·) calls))

theorem transport {d policy parameters f x y proof} (ok : balancedGroup d)
    (run : Fold.Execution d.group parameters policy f [x] y proof)
    (gs : List Kernel.Grade) (bits : Usage.Env) (fit : bits.length ≤ (Levels.keys gs).length) :
    Levels.exec gs (trace d.sig x) (Levels.live (Levels.keys gs) bits) =
      Levels.exec gs (trace d.sig y) (Levels.live (Levels.keys gs) bits) := by
  apply residual _ _ _ fit
  intro v
  simpa [total] using demand ok run v

#print axioms balanced_substitution
#print axioms demand
#print axioms transport
end No.Coverage.Schedule.Data.Live
