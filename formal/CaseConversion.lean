import DataSignature
import IndexNormal
import EliminatorUsage
import Positivity

/- Reuse the mixed checker's natural normal form only at arithmetic
   indices. Other arguments, including types containing naturals,
   remain opaque. The directed data rule still uses exact indices. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)
open Index (Ix)

def parseIndex : Raw → Option Ix
  | .var i => some (.var i)
  | .num n => some (.lit n)
  | .app (.app .add x) y => return .add (← parseIndex x) (← parseIndex y)
  | .app (.app .mul x) y => return .mul (← parseIndex x) (← parseIndex y)
  | _ => none

private theorem parse_raw (x : Ix) : parseIndex (indexRaw x) = some x := by
  induction x <;> simp_all [indexRaw,parseIndex]

private theorem parsed {t x} (hit : parseIndex t = some x) : t = indexRaw x := by
  induction t using parseIndex.induct generalizing x with
  | case1 | case2 => cases hit; rfl
  | case3 _ _ ih ik | case4 _ _ ih ik =>
    simp [parseIndex,Option.bind_eq_some_iff] at hit
    obtain ⟨_,l,_,r,rfl⟩ := hit
    rw [ih l,ik r]
    rfl
  | case5 t a b c d => rw [parseIndex.eq_5 t a b c d] at hit; contradiction

theorem parseIndex_iff {t x} : parseIndex t = some x ↔ t = indexRaw x :=
  ⟨parsed,fun eq => eq ▸ parse_raw x⟩

def indexKey (x : Raw) :=
  ((parseIndex x).map (indexRaw ∘ Ix.normal)).getD x

theorem indexKey_raw (x : Ix) : indexKey (indexRaw x) = indexRaw x.normal := by
  simp [indexKey,parse_raw]

theorem indexKey_iff (x y : Raw) :
    indexKey x = indexKey y ↔ x = y ∨
      ∃ a b, x = indexRaw a ∧ y = indexRaw b ∧ a.normal = b.normal := by
  constructor
  · intro eq
    cases l : parseIndex x <;> cases r : parseIndex y
    · left; simpa [indexKey,l,r] using eq
    · simp [indexKey,l,r] at eq
      rw [eq,parse_raw] at l
      contradiction
    · simp [indexKey,l,r] at eq
      rw [← eq,parse_raw] at r
      contradiction
    · right
      refine ⟨_,_,parsed l,parsed r,?_⟩
      simpa [indexKey,l,r,parse_raw] using congrArg parseIndex eq
  · rintro (rfl|⟨_,_,rfl,rfl,same⟩)
    · rfl
    · rw [indexKey_raw,indexKey_raw,same]

theorem indexKey_raw_iff {x y : Ix} :
    indexKey (indexRaw x) = indexKey (indexRaw y) ↔ x.normal = y.normal := by
  rw [indexKey_raw,indexKey_raw]
  constructor
  · intro equal
    simpa only [parse_raw,Option.some.injEq] using congrArg parseIndex equal
  · exact congrArg indexRaw

private def up (n d i : Nat) := if i < d then i else i+n

private theorem lift_raw (n d : Nat) (x : Ix) :
    lift n d (indexRaw x) = indexRaw (Index.replace (Ix.var ∘ up n d) x) := by
  induction x with
  | var i => by_cases h : i < d <;> simp [lift,indexRaw,Index.replace,up,h]
  | _ => simp_all [lift,indexRaw,Index.replace]

-- Lifting a binder preserves every accepted comparison, even for opaque
-- type indices. It need not know which positions in the telescope are Nat.
theorem indexKey_lift {x y} (same : indexKey x = indexKey y) (n d) :
    indexKey (lift n d x) = indexKey (lift n d y) := by
  rcases (indexKey_iff ..).mp same with rfl|⟨_,_,rfl,rfl,eq⟩
  · rfl
  · rw [lift_raw,lift_raw,indexKey_raw_iff,Ix.normal_ren,Ix.normal_ren,eq]

private def substIx (env : List Ix) (d i : Nat) : Ix :=
  if i < d then .var i else
    Index.replace (Ix.var ∘ up d 0) (env[i-d]?.getD (.var (i-d-env.length)))

private theorem instantiate_raw (env : List Ix) (d : Nat) (x : Ix) :
    instantiate (env.map indexRaw) d (indexRaw x) =
      indexRaw (Index.replace (substIx env d) x) := by
  induction x with
  | var i =>
    simp only [indexRaw,instantiate,Index.replace,substIx]
    split
    · rfl
    · simp only [Eliminators.read,List.length_map,List.getElem?_map]
      cases env[i-d]? with
      | none => exact lift_raw d 0 (.var (i-d-env.length))
      | some y => exact lift_raw d 0 y
  | _ => simp_all [instantiate,indexRaw,Index.replace]

-- Substitution can expose new closed arithmetic. Recompute the key
-- after replacing any number of variables by possibly open indices.
theorem indexKey_instantiate {x y} (same : indexKey x = indexKey y) (env : List Ix) (d) :
    indexKey (instantiate (env.map indexRaw) d x) =
      indexKey (instantiate (env.map indexRaw) d y) := by
  rcases (indexKey_iff ..).mp same with rfl|⟨a,b,rfl,rfl,eq⟩
  · rfl
  · rw [instantiate_raw,instantiate_raw,indexKey_raw_iff]
    have stable := Ix.replace_normal (σ:=substIx env d) (σ':=substIx env d) (fun _ => rfl)
    rw [← stable a,eq,stable b]

theorem type_head (t : Form) :
    (spine t.dataRaw).1 ≠ .add ∧ (spine t.dataRaw).1 ≠ .mul := by
  induction t with
  | atom i => cases i <;> simp [Form.dataRaw,spine]
  | natArg _ _ ih | tyArg _ _ ih _ => exact ih
  | _ => simp [Form.dataRaw,spine_apps,spine]

theorem indexKey_type (t : Form) : indexKey t.dataRaw = t.dataRaw := by
  have safe := type_head t
  cases h : parseIndex t.dataRaw with
  | none => simp [indexKey,h]
  | some x =>
    rw [parsed h] at safe ⊢
    rw [indexKey_raw]
    cases x <;> simp [indexRaw,spine] at safe <;> rfl

private theorem normalize (p : Prefix) (x : Ix) :
    Forward p (indexRaw x) (indexRaw x.normal) := by
  induction x with
  | lit | var => exact .refl
  | add x y l r | mul x y l r =>
    apply Forward.trans (.app (.app .refl l) r)
    rw [Ix.normal]
    cases x.normal <;> cases y.normal <;>
      first | exact .refl | exact .add | exact .mul

theorem indexKey_forward (p : Prefix) (x : Raw) : Forward p x (indexKey x) := by
  cases h : parseIndex x with
  | none => simp [indexKey,h,Forward.refl]
  | some i => rw [parsed h,indexKey_raw]; exact normalize p i

-- Computing *both* spines to the same intermediate term is legitimate
-- conversion. Turning either equality backwards into a Forward step
-- would invalidate the positivity invariant.
def Join (p : Prefix) (a b : Raw) :=
  ∃ common, Forward p a common ∧ Forward p b common

private theorem forward_args {p a b} (fn : Forward p a b) (xs : List Raw) :
    Forward p (apps a xs) (apps b (xs.map indexKey)) := by
  induction xs generalizing a b with
  | nil => exact fn
  | cons x xs ih => exact ih (.app fn (indexKey_forward _ x))

theorem join_args {xs ys : List Raw} (same : xs.map indexKey = ys.map indexKey)
    (p : Prefix) (fn : Raw) : Join p (apps fn xs) (apps fn ys) := by
  refine ⟨apps fn (xs.map indexKey), forward_args .refl xs,?_⟩
  rw [same]
  exact forward_args .refl ys

-- The unchanged registered operator fires on exactly the constructor's
-- spelling. The submitted redex and the exact one have a common reduct.
-- If the indices are identical, the submitted redex itself takes the step.
def CaseReduction (env : Prefix) (written exact rhs : Raw) : Prop :=
  Join env written exact ∧ Forward env exact rhs

theorem CaseReduction.of_step {env op p is js subject h rhs}
    (same : List.map indexKey is = List.map indexKey js)
    (step : Forward env (apps op ([p] ++ js ++ [subject,h])) rhs) :
    CaseReduction env (apps op ([p] ++ is ++ [subject,h]))
      (apps op ([p] ++ js ++ [subject,h])) rhs := by
  refine ⟨?_,step⟩
  obtain ⟨mid,l,r⟩ := join_args same env (.app op p)
  simp only [apps,List.foldl_append,List.foldl_cons,List.foldl_nil] at l r ⊢
  exact ⟨_, .app (.app l .refl) .refl, .app (.app r .refl) .refl⟩

theorem converted_forward {s m elim lhs rhs} {env : Prefix} (installed : env.elim elim = some (s,m))
    (done : stepBy (List.map indexKey) s m elim lhs = some rhs) :
    ∃ exact, CaseReduction env lhs exact rhs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,same,canonical,_⟩ := stepBy_shape done
  exact ⟨_,CaseReduction.of_step same (.data installed canonical)⟩

-- Descend only through the matching outer telescope. The output retains
-- precisely those lambdas, even when the chosen method itself is a lambda.
def underLams (f : Raw → Option Raw) : Raw → Option Raw
  | .lam b => return .lam (← underLams f b)
  | t => f t

def closeLams : Nat → Raw → Raw
  | 0,t => t
  | n+1,t => .lam (closeLams n t)

theorem underLams_some {f lhs rhs} (ok : underLams f lhs = some rhs) :
    ∃ n l r, lhs = closeLams n l ∧ rhs = closeLams n r ∧ f l = some r := by
  induction lhs using underLams.induct generalizing rhs with
  | case1 b ih =>
    simp [underLams,Option.bind_eq_some_iff] at ok
    obtain ⟨_,done,rfl⟩ := ok
    obtain ⟨n,l,r,rfl,rfl,step⟩ := ih done
    exact ⟨n+1,l,r,rfl,rfl,step⟩
  | case2 t h =>
    rw [underLams.eq_2 f t h] at ok
    exact ⟨0,t,rhs,rfl,rfl,ok⟩

theorem CaseReduction.close {env l e r} (h : CaseReduction env l e r) (n : Nat) :
    CaseReduction env (closeLams n l) (closeLams n e) (closeLams n r) := by
  induction n with
  | zero => exact h
  | succ _ ih =>
    obtain ⟨⟨_,a,b⟩,c⟩ := ih
    exact ⟨⟨_,.lam a,.lam b⟩,.lam c⟩

-- The branch inherits the written outer arguments. Its final domain is
-- the constructor's conclusion, including its actual index spelling.
-- The two result types therefore have a common reduct even when the
-- motive inspects both the indices and the subject.
def Converted (s : Family) (types : Rule → Raw) (m : Rule) (elim : Nat)
    (lhs rhs : Raw) : Prop :=
  ∃ i c p h xs method is,
    let js := indicesAt c xs
    let subject := apps (.atom c.1) xs
    let redex := fun ks => apps (.atom elim) ([p] ++ ks ++ [subject,h])
    let args := arguments m s.id elim c p h xs
    let branch := arm m s.id s.indices.length c
    let ctorTy := instantiate xs.reverse 0 (telescope c.2).2
    let armTy := instantiate (args.reverse ++ outer p is subject) 0 (telescope branch).2
    s.ctors[i]? = some c ∧ xs.length = (telescope c.2).1.length ∧
    lhs = redex is ∧ is.length = s.indices.length ∧
    is.map indexKey = js.map indexKey ∧ step s m elim (redex js) = some rhs ∧
    Eliminators.project h i (s.ctors.map (arm m s.id s.indices.length)) = some (method,branch) ∧
    rhs = apps method args ∧
    ctorTy = instantiate (js.reverse ++ [p]) 0 s.subject ∧
    args.length = (telescope branch).1.length ∧ armTy = resultAt (types m) p js subject h ∧
    (∀ env, Join env (instantiate (is.reverse ++ [p]) 0 s.subject) ctorTy ∧
      Join env (resultAt (types m) p is subject h) armTy) ∧
    (∀ d ∈ children m s.id c, CallMatches s types m elim c d p h xs is) ∧
    ∀ flows algebra r rest, Usage.run (redexFlow m c flows algebra) r = some rest →
      Usage.run (reductFlow m s.id c flows algebra) r = some rest

theorem checked_conversion {s types m elim lhs rhs} (accepted : validate s types = true)
    (done : stepBy (List.map indexKey) s m elim lhs = some rhs) :
    Converted s types m elim lhs rhs := by
  obtain ⟨i,c,p,h,xs,method,is,slot,arity,rfl,same,canonical,chosen,out⟩ := stepBy_shape done
  have member := List.mem_of_getElem? slot
  obtain ⟨subject,len,count,armAt⟩ := principal accepted member m elim p h xs arity
  have size : is.length = s.indices.length := by
    have eq := congrArg List.length same
    simp only [List.length_map] at eq
    exact eq.trans count
  have result := armAt is size
  refine ⟨i,c,p,h,xs,method,is,slot,arity,rfl,size,same,canonical,chosen,out,subject,len,result,
    ?_,fun d mem => calls_match accepted member xs arity mem elim p h is size,
    fun _ _ _ _ => preserve_usage _⟩
  intro env
  constructor
  · rw [subject,subject_at _ _ size,subject_at _ _ count]
    exact join_args same _ _
  · have decl := ((admissible accepted).2.2 m).1
    rw [result,result_at decl _ _ _ _ size,result_at decl _ _ _ _ count]
    unfold conclusion
    split
    · exact ⟨_,.refl,.refl⟩
    · obtain ⟨_,l,r⟩ := join_args same env p
      exact ⟨_,.app l .refl,.app r .refl⟩

def matchesCase (s : Family) (types : Rule → Raw) (m : Rule) (elim : Nat) (lhs rhs : Raw) :=
  validate s types && decide (underLams (stepBy (List.map indexKey) s m elim) lhs = some rhs)

theorem matchesCase_sound {s types m elim lhs rhs} (ok : matchesCase s types m elim lhs rhs) :
    ∃ n l r, lhs = closeLams n l ∧ rhs = closeLams n r ∧ Converted s types m elim l r ∧
      ∀ env : Prefix, env.elim elim = some (s,m) → ∃ exact, CaseReduction env lhs exact rhs := by
  simp only [matchesCase,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨n,l,r,rfl,rfl,done⟩ := underLams_some ok.2
  refine ⟨n,l,r,rfl,rfl,checked_conversion ok.1 done,?_⟩
  intro env installed
  obtain ⟨_,proof⟩ := converted_forward installed done
  exact ⟨_,proof.close n⟩

#print axioms parseIndex_iff
#print axioms checked_conversion
#print axioms matchesCase_sound
#print axioms indexKey_iff
#print axioms indexKey_lift
#print axioms indexKey_instantiate
#print axioms indexKey_type
#print axioms indexKey_forward
#print axioms join_args
#print axioms converted_forward
end No.EventText
