import SubjectRead
import InductionArm

/- The numeric rank of an index counts naturals only. A constructor's
   raw result indices count every preceding binder, including recursive
   children. Read them against the fields of the very same witness. -/
namespace No.IndexPositive.Subject
open Index IndexEvents EventText
open Explicit (Raw)
open Eliminators (spine telescope Rule)

section
open Eliminators (apps)
variable {d : DataBlock} {k : Nat} {a : Ty} {ns : List Nat}
  {fs : Fields} {t : Raw} {v : Subject}

def charge : Field Subject → Kernel.Grade
  | .natural q _ | .child q .. | .premise q => q
  | .typeArg _ | .motiveArg .. => .zero

theorem Build.grades {X : Fiber} {W i ρ δ μ} (h : Build k W X i ρ δ μ a fs) :
    fs.map charge = CaseFlow.mixedGrades a := by
  induction h with
  | result hit => cases hit <;> rfl
  | natural _ ih | typeArg _ ih | motiveArg _ ih | premise _ _ _ ih | child _ _ _ _ ih =>
    simp only [List.map_cons,charge,ih,CaseFlow.mixedGrades]

theorem Build.declared_grades {X : Fiber} {W i ρ δ μ} {f}
    (h : Build k W X i ρ δ μ a fs) (typed : readTy [] f = some a) :
    fs.map charge = CaseFlow.grades f := by
  simp [readTy,guard,Option.bind_eq_some_iff] at typed
  exact h.grades.trans (CaseFlow.ix_grades f typed.2.1).1.symm

theorem read_exact (ok : read d t = some (ns,v)) :
    ∃ j name f args fields, d.ctors[j]? = some (name,f) ∧
      t = apps (.atom (objectKey (d.first+j))) args ∧
      v = .node d.family.id (d.first+j) fields ∧ Matches d args fields ∧
      fields.map charge = CaseFlow.grades f ∧
      args.length = (Eliminators.telescope f.dataRaw).1.length := by
  cases read_concrete ok with
  | node slot form build seen =>
    have exact := (build (fun _ _ => False) (fun _ => False) noMotives).declared_grades form
    refine ⟨_,_,_,_,_,slot,rfl,rfl,seen,exact,?_⟩
    have size := congrArg List.length exact
    rw [CaseFlow.grades,List.length_map,List.length_map] at size
    exact seen.length.trans size

#print axioms Build.declared_grades
#print axioms read_exact
end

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

/- The occurrence in the goal and the constructor result can use
   different arithmetic spelling. Reuse the evaluator's own index keys
   after substituting the fields of the observed subject. -/
namespace No.IndexPositive.Subject
open EventText
open Index (Ix)
open Explicit (Raw)
open Eliminators (instantiate)

private def Key (x : Raw) (n : Nat) :=
  ∃ v : Ix, x = indexRaw v ∧ v.normal = .lit n

private theorem Key.natural {x n} (hit : Subject.natural x = some n) : Key x n :=
  natural_normal hit

private theorem Key.index {x n} (hit : Key x n) : indexKey x = .num n := by
  obtain ⟨e,rfl,ok⟩ := hit
  rw [indexKey_raw,ok]
  rfl

variable {d : DataBlock} {xs : List Raw} {fs : Fields}

private theorem Matches.at_natural {i : Nat} {q n} (matchFields : Matches d xs fs)
    (hit : fs[i]? = some (.natural q n)) :
    ∃ x, xs[i]? = some x ∧ Key x n := by
  induction xs generalizing i fs with
  | nil => cases matchFields; simp at hit
  | cons x xs ih =>
    cases i with
    | zero =>
      cases matchFields with
      | natural h _ => cases hit; exact ⟨x,rfl,.natural h⟩
      | child => simp at hit
    | succ i =>
      cases matchFields with
      | natural _ rest | child _ rest => exact ih rest hit

private theorem Matches.substitute {x n} (matchFields : Matches d xs fs)
    (atIndex : fieldValue fs.reverse x = some n) :
    Key (instantiate xs.reverse 0 (indexRaw x)) n := by
  induction x generalizing n with
  | var i =>
    cases h : fs.reverse[i]? with
    | none => simp [fieldValue,h] at atIndex
    | some f =>
      cases f <;> simp [fieldValue,h] at atIndex
      subst n
      obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
      have bound : i < fs.length := by simpa using lt
      rw [List.getElem_reverse] at eq
      obtain ⟨arg,atArg,value⟩ := matchFields.at_natural
        (List.getElem?_eq_some_iff.mpr ⟨_,eq⟩)
      have found : xs.reverse[i]? = some arg := by
        rw [List.getElem?_eq_getElem (by simpa [matchFields.length] using bound),List.getElem_reverse]
        rw [List.getElem?_eq_getElem (by rw [matchFields.length]; omega)] at atArg
        simpa [matchFields.length] using atArg
      simpa [indexRaw,instantiate,Eliminators.read,found] using value
  | lit n => cases atIndex; exact ⟨.lit n,rfl,rfl⟩
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [fieldValue,Option.bind_eq_some_iff] at atIndex
    obtain ⟨_,left,_,right,rfl⟩ := atIndex
    obtain ⟨a,ha,ka⟩ := ih left
    obtain ⟨b,hb,kb⟩ := ik right
    simp only [indexRaw,instantiate,ha,hb]
    first | exact ⟨.add a b,rfl,by simp [Ix.normal,ka,kb]⟩
          | exact ⟨.mul a b,rfl,by simp [Ix.normal,ka,kb]⟩

theorem Matches.indices {is ns} (matchFields : Matches d xs fs)
    (keys : List.mapM (value fs.reverse) is = some ns) :
    (is.map (instantiate xs.reverse 0)).map indexKey = ns.map Raw.num := by
  induction is generalizing ns with
  | nil => cases keys; rfl
  | cons x is ih =>
    simp [List.mapM_cons,value,Option.bind_eq_some_iff] at keys
    obtain ⟨_,⟨e,parsed,val⟩,_,more,rfl⟩ := keys
    rw [parseIndex_iff.mp parsed]
    simp only [List.map_cons,(matchFields.substitute val).index,ih more]

theorem natural_keys {is ns} (keys : List.mapM natural is = some ns) :
    is.map indexKey = ns.map Raw.num := by
  induction is generalizing ns with
  | nil => cases keys; rfl
  | cons x is ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at keys
    obtain ⟨_,one,_,rest,rfl⟩ := keys
    simp only [List.map_cons,(Key.natural one).index,ih rest]

-- For a closed subject, recover the constructor's original spelling
-- of every index by using its checked telescope as well as its fields.
theorem Concrete.keys {t ns v mode out}
    (hit : Concrete d t ns v) (projection : d.projected mode = some out) :
    ∃ j name f xs, d.ctors[j]? = some (name,f) ∧
      t = Eliminators.apps (.atom (objectKey (d.first+j))) xs ∧
      xs.length = (Eliminators.telescope f.dataRaw).1.length ∧
      (Eliminators.indicesAt (objectKey (d.first+j),f.dataRaw) xs).map indexKey =
        ns.map Raw.num := by
  cases hit with
  | @node j name f a args ns fs slot ty build matching =>
    have valid := (d.constructorAt slot).2
    obtain ⟨is,body,_⟩ := (Eliminators.direct_only valid).1
    have shape : Eliminators.telescope f.dataRaw =
        ((Eliminators.telescope f.dataRaw).1,Eliminators.apps (.atom d.family.id) is) :=
      by rw [← body]
    let empty : World := fun _ _ => False
    have observation := build empty (fun _ => False) (fun _ _ => False)
    obtain ⟨charges,values,eval,equation⟩ := observation.open_address projection slot ty shape
    have actual : ns = values := (List.map_inj_right (f:=Sum.inl) (fun _ _ => Sum.inl.inj)).mp equation
    refine ⟨j,name,f,args,slot,rfl,matching.length.trans ?_,?_⟩
    · simpa using congrArg List.length charges
    · simp only [Eliminators.indicesAt,body,Eliminators.spine_apps,Eliminators.spine,
        List.nil_append,actual]
      exact matching.indices eval

#print axioms Concrete.keys
end No.IndexPositive.Subject
