import SubjectRead

/- The numeric rank of an index counts naturals only. A constructor's
   raw result indices count every preceding binder, including recursive
   children. Read them against the fields of the very same witness. -/
namespace No.IndexPositive.Subject
open Index IndexEvents EventText
open Explicit (Raw)
open Eliminators (spine telescope Rule)

def fieldValue (stack : Fields) : Ix → Option Nat
  | .var i => do
    let .natural _ n ← stack[i]? | failure
    return n
  | .lit n => some n
  | .add x y => return (← fieldValue stack x) + (← fieldValue stack y)
  | .mul x y => return (← fieldValue stack x) * (← fieldValue stack y)

def value (stack : Fields) (t : Raw) := (parseIndex t).bind (fieldValue stack)

private def Aligned (ks : Roles) (ρ : Env) (stack : Fields) :=
  ∀ (i : Nat), ks[i]? = some .index →
    ∃ q, stack[i]? = some (.natural q (ρ ((ks.take i).count .index)))

variable {ks : Roles} {ρ : Env} {δ : Props} {μ : Motives} {stack fs : Fields}
  {X : Fiber} {W : World} {i : Address} {a : Ty} {k n : Nat}
  {m : Rule} {head f out : Form} {hs : Pending}

private theorem Aligned.push (h : Aligned ks ρ stack) (q x) :
    Aligned (.index::ks) (Core.cons x ρ) (.natural q x :: stack) := by
  rintro (_|j) hit
  · exact ⟨q,rfl⟩
  · simpa [Core.cons] using h j hit

private theorem Aligned.other (h : Aligned ks ρ stack) (role : Kind)
    (ne : role ≠ .index) (field : Field Subject) :
    Aligned (role::ks) ρ (field :: stack) := by
  rintro (_|j) hit
  · exact (ne (Option.some.inj hit)).elim
  · simpa [ne] using h j hit

private theorem Aligned.read (h : Aligned ks ρ stack) {x y} (ok : readIx ks x = some y) :
    fieldValue stack x = some (eval ρ y) := by
  induction x generalizing y with
  | var j =>
    simp [readIx,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨atVar,rfl⟩ := ok
    obtain ⟨_,hit⟩ := h j atVar
    simp [fieldValue,hit,eval]
  | lit => cases ok; rfl
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [readIx,Option.bind_eq_some_iff] at ok
    obtain ⟨y,l,_,r,rfl⟩ := ok
    simp [fieldValue,ih l,ik r,eval]

private theorem Aligned.many (h : Aligned ks ρ stack) {xs ys}
    (ok : List.mapM (readIx ks) xs = some ys) :
    (xs.map indexRaw).mapM (value stack) = some (ys.map (eval ρ)) := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨y,l,_,r,rfl⟩ := ok
    have exact : value stack (indexRaw x) = some (eval ρ y) :=
      by rw [value,parseIndex_iff.mpr rfl,Option.bind_some]; exact h.read l
    simp [List.mapM_cons,exact,ih r]

private def Evaluates (f : Form) (slots : Fields) (i : Address) :=
  ∃ ns, (spine (telescope f.dataRaw).2).2.mapM (value slots) = some ns ∧ i = address ns

private theorem last {xs}
    (key : head.dataRaw = .atom k) (term : natSpine head f = some xs)
    (read : resolve ks f .nil = some a)
    (env : Aligned ks ρ stack) (built : Build k W X i ρ δ μ a fs) :
    Evaluates f (fs.reverse ++ stack) i := by
  have endForm := natSpine_raw key term
  rw [natSpine_eq term] at read
  obtain ⟨ys,found,typed⟩ := resolve_nats key read
  have done : fs = [] ∧ arguments (atoms W) (families W) ρ δ μ (natArgs ys) = i := by
    have unique {a xs fs} (hit : At k a xs) (build : Build k W X i ρ δ μ a fs) :
        fs = [] ∧ arguments (atoms W) (families W) ρ δ μ xs = i := by
      cases hit <;> cases build
      all_goals rename_i _ eq atEnd; cases atEnd; exact ⟨rfl,eq⟩
    exact unique typed built
  obtain ⟨rfl,eq⟩ := done
  refine ⟨ys.map (eval ρ),?_,?_⟩
  · simpa [endForm,telescope_apps (h:=Raw.atom k) rfl,Eliminators.spine_apps,spine]
      using env.many found
  · exact eq.symm.trans (nat_values ..)

private theorem tail {q dom named b}
    (ok : projectedArm m head n hs (.arr named q dom b) = some out) :
    ∃ ps next, projectedArm m head (n+1) ps b = some next := by
  rw [projectedArm] at ok
  obtain ⟨result,_,more⟩ := Option.bind_eq_some_iff.mp ok
  cases result <;> simp [Option.bind_eq_some_iff] at more
  all_goals obtain ⟨next,read,_⟩ := more; exact ⟨_,_,read⟩

private theorem produced (key : head.dataRaw = .atom k)
    (ok : projectedArm m head n hs f = some out)
    (read : resolve ks f .nil = some a)
    (env : Aligned ks ρ stack) (built : Build k W X i ρ δ μ a fs) :
    Evaluates f (fs.reverse ++ stack) i := by
  induction f generalizing ks n hs out a ρ δ μ stack fs with
  | all _ b ih | allMotive _ _ b ih | implicitNat b ih =>
    simp [projectedArm,Option.bind_eq_some_iff] at ok
    obtain ⟨_,more,_⟩ := ok
    simp [resolve,Option.bind_eq_some_iff] at read
    obtain ⟨_,body,rfl⟩ := read
    cases built
    all_goals first
      | rename_i bad; cases bad; done
      | rename_i inner; rw [List.reverse_cons,List.append_assoc]; exact ih more body (env.push _ _) inner
      | rename_i inner; rw [List.reverse_cons,List.append_assoc]; exact ih more body (env.other _ (by decide) _) inner
  | arr _ _ dom _ _ ih =>
    obtain ⟨_,_,more⟩ := tail ok
    by_cases nat : dom = .atom 0
    · subst dom
      simp [resolve,Option.bind_eq_some_iff] at read
      obtain ⟨_,body,rfl⟩ := read
      cases built with
      | result bad => cases bad
      | natural inner =>
        rw [List.reverse_cons,List.append_assoc]
        exact ih more body (env.push _ _) inner
    · simp [resolve,guard,Option.bind_eq_some_iff] at read
      obtain ⟨_,_,_,_,body,rfl⟩ := read
      cases built with
      | result bad => cases bad
      | premise _ _ inner | child _ _ _ inner =>
        rw [List.reverse_cons,List.append_assoc]
        exact ih more body (env.other .proof (by decide) _) inner
  | atom | head | natArg =>
    obtain ⟨_,term,_⟩ := Option.map_eq_some_iff.mp ok
    exact last key term read env built
  | _ => contradiction



theorem Build.open_address {d : DataBlock} {j : Nat} {name : String} {scope indices}
    (projected : d.projected m = some out)
    (slot : d.ctors[j]? = some (name,f)) (checked : readTy [] f = some a)
    (result : telescope f.dataRaw = (scope,Eliminators.apps (.atom d.family.id) indices))
    (h : Build d.family.id W X i ρ δ μ a fs) :
    fs.map charge = scope.map Prod.fst ∧
      ∃ ns, indices.mapM (value fs.reverse) = some ns ∧ i = address ns := by
  have grades := h.declared_grades checked
  rw [CaseFlow.grades,result] at grades
  refine ⟨grades,?_⟩
  obtain ⟨_,_,_,arms,_⟩ := DataBlock.projected_shape projected
  obtain ⟨_,arm,_⟩ := mapped_slot arms
    (show (d.ctors.map Prod.snd)[j]? = some f by simp [slot])
  simp [readTy,guard,Option.bind_eq_some_iff] at checked
  have right := produced d.checkedCase.1 arm checked.2.1 (stack:=[]) (by simp [Aligned]) h
  simpa [Evaluates,result,Eliminators.spine_apps,spine] using right

#print axioms Build.open_address
end No.IndexPositive.Subject
