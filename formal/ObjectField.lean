import MixedContext

/- Detect operands with an unambiguous role in an indexed method.
   An object may share graph syntax with an index or a bound type.
   Their readings in the same lexical telescope are disjoint. -/
namespace No.EventText.MixedReduct
open Index IndexEvents
open Eliminators (spine spine_apps)

-- A shared variable can denote an index or an object here. Neither
-- possibility admits the interpretation as a type or motive variable.
private def NonType (ks : Roles) (x : Ix) :=
  ∀ i, x = .var i → ks[i]? = some .index ∨ ks[i]? = some .proof

private theorem naturalRole {ks x v} (read : readIx ks x = some v) : NonType ks x := by
  rintro i rfl
  simp [readIx,guard,Option.bind_eq_some_iff] at read
  exact .inl read.1

private theorem not_form {ks x f a} (read : NonType ks x)
    (ty : readTy ks f = some a) (eq : f.dataRaw = indexRaw x) : False := by
  have head := type_head f
  rw [eq] at head
  cases x with
  | add => exact head.1 rfl
  | mul => exact head.2 rfl
  | lit =>
    cases f with
    | atom i => cases i <;> contradiction
    | motive j xs =>
      have h := congrArg (fun t => (spine t).1) eq
      simp [Form.dataRaw,spine_apps,indexRaw,spine] at h
    | _ => contradiction
  | var i =>
    have role := read i rfl
    cases f with
    | atom j => cases j <;> contradiction
    | motive j xs =>
      have h := congrArg (fun t => (spine t).1) eq
      simp [Form.dataRaw,spine_apps,indexRaw,spine] at h
      subst j
      rcases role with h|h <;> simp [readTy,resolve,guard,h,Option.bind_eq_some_iff] at ty
    | bound j =>
      have h : j = i := Explicit.Raw.var.inj eq
      subst j
      rcases role with h|h <;> simp [readTy,resolve,guard,h,Option.bind_eq_some_iff] at ty
    | _ => contradiction

private theorem not_type_at {h dag g n i ks x a} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some (indexRaw x)) (read : NonType ks x)
    (ty : typeArg g ks i = some a) : False := by
  obtain ⟨f,form,typed⟩ := Option.bind_eq_some_iff.mp ty
  have shared {y} (ix : g.index i = some y) (same : indexRaw y = indexRaw x) : False := by
    obtain ⟨j,rfl,rfl⟩ := index_type graph ix form
    exact not_form read typed same
  cases code : g.code i with
  | some node =>
    obtain ⟨j,rfl,rfl⟩ := Graph.index_node exp code
    exact shared (index_var graph code) rfl
  | none =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Graph.expand,code] at exp
      cases ix : g.index i with
      | some y =>
        rw [ix] at exp
        exact shared ix (Option.some.inj exp)
      | none =>
        rw [ix,form] at exp
        exact not_form read typed (Option.some.inj exp)

private theorem not_motive_at {h dag g n i ks x j k p} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some (indexRaw x)) (read : NonType ks x)
    (ty : motiveArg g ks j i k = some p) : False := by
  obtain ⟨t,lams,body⟩ := motiveArg_iff.mp ty
  have no_lam (m : Nat) (hit : peelLams g (m+1) i = some t) : False := by
    simp [peelLams,Option.bind_eq_some_iff] at hit
    obtain ⟨node,code,rest⟩ := hit
    obtain ⟨_,_,rfl⟩ := Graph.index_node exp code
    contradiction
  cases dep : g.dependent j with
  | true => exact no_lam k (by simpa [dep] using lams)
  | false =>
    cases k with
    | succ m => exact no_lam m (by simpa [dep] using lams)
    | zero =>
      simp [dep,peelLams] at lams
      subst t
      exact not_type_at graph exp read (by simpa [dep] using body)

theorem not_type {h dag g n i ks x v a} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some (indexRaw x)) (read : readIx ks x = some v)
    (ty : typeArg g ks i = some a) : False :=
  not_type_at graph exp (naturalRole read) ty

theorem not_motive {h dag g n i ks x v j k p} (graph : readGraph h dag = some g)
    (exp : g.expand n i = some (indexRaw x)) (read : readIx ks x = some v)
    (ty : motiveArg g ks j i k = some p) : False :=
  not_motive_at graph exp (naturalRole read) ty

open Explicit (Raw)
open Eliminators (refs Ref apps)

-- Only object keys occupy residue two. Requiring a global in a
-- lambda excludes even a motive with several nested formals.
def eligible (ks : Roles) : Raw → Bool
  | .var i => decide (ks[i]? = some .proof)
  | .pair .. | .inj .. => true
  | .lam b => (refs 1 b).any fun
      | .global n => n % 3 == 2
      | .bound _ => false
  | _ => false

private theorem no_apps (ks : Roles) (f x : Raw) (xs : List Raw) :
    eligible ks (apps (.app f x) xs) = false := by
  induction xs generalizing f x with
  | nil => rfl
  | cons a xs ih => exact ih (.app f x) a

private theorem eligible_erased {ks x} (ok : eligible ks x) (shape : ErasedOperand x) :
    ∃ i, x = .var i ∧ ks[i]? = some .proof := by
  have free := shape.free
  cases shape with
  | var => exact ⟨_,rfl,of_decide_eq_true ok⟩
  | index =>
    rename_i ix
    cases ix <;> try contradiction
    exact ⟨_,rfl,of_decide_eq_true ok⟩
  | form =>
    rename_i f
    cases f with
    | atom i => cases i <;> contradiction
    | bound i => exact ⟨i,rfl,of_decide_eq_true ok⟩
    | motive i xs =>
      cases xs with
      | nil => exact ⟨i,rfl,of_decide_eq_true ok⟩
      | cons v vs =>
        change eligible ks (apps (.app (.var i) (indexRaw v)) (vs.map indexRaw)) = true at ok
        rw [no_apps] at ok
        contradiction
    | _ => contradiction
  | app => contradiction
  | lam =>
    obtain ⟨r,mem,good⟩ := List.any_eq_true.mp ok
    cases r with
    | bound => contradiction
    | global n =>
      have mod : n % 3 = 2 := eq_of_beq good
      have key : objectKey (n/3) = n := by unfold objectKey; omega
      exact (free (n/3) 0 (by rw [key]; exact mem)).elim

private theorem eligible_not_index {ks x u} (ok : eligible ks (indexRaw x))
    (read : readIx ks x = some u) : False := by
  cases x <;> try contradiction
  simp [readIx,guard,Option.bind_eq_some_iff] at read
  have role := of_decide_eq_true ok
  rw [read.1] at role
  contradiction

theorem normal_nat {a : Ty} (eq : normal a = .base .nat) : a = .base .nat := by
  cases a with
  | arr => simp [normal,arrow] at eq; split at eq <;> contradiction
  | base => exact eq
  | _ => contradiction

private theorem no_natural {objects ks x u} (clean : ObjectSlots ks objects)
    (yes : eligible ks x) (view : View ks x u)
    (ok : Index.check objects (.base .nat) u) : False := by
  induction view
  case localVar hit => exact clean _ (rank_below hit) (of_decide_eq_true ok)
  case natural read => exact eligible_not_index yes read
  case convert ih =>
    obtain ⟨eq,check⟩ := Bool.and_eq_true_iff.mp ok
    obtain rfl := normal_nat (of_decide_eq_true eq)
    exact ih clean yes check
  all_goals contradiction

-- Recognition may use either the declaration or the lexical role.
-- The substitution law depends only on these disjointness facts.
structure ObjectRole (ks : Roles) (x : Raw) : Prop where
  proper : ∀ {objects u}, ObjectSlots ks objects → View ks x u →
    Index.check objects (.base .nat) u → False
  index : ∀ {v u}, x = indexRaw v → readIx ks v = some u → False
  type : ∀ {h dag g n i a}, readGraph h dag = some g → g.expand n i = some x →
    typeArg g ks i = some a → False
  motive : ∀ {h dag g n i j k p}, readGraph h dag = some g → g.expand n i = some x →
    motiveArg g ks j i k = some p → False

theorem object_role {ks x} (yes : eligible ks x) : ObjectRole ks x := by
  refine ⟨fun clean => no_natural clean yes,?_,?_,?_⟩
  · rintro _ _ rfl read
    exact eligible_not_index yes read
  · intro _ _ _ _ _ _ graph exp ty
    obtain ⟨_,form,_⟩ := Option.bind_eq_some_iff.mp ty
    obtain ⟨i,rfl,role⟩ := eligible_erased yes (.type_at graph form exp)
    exact not_type_at (x:=.var i) graph exp (by rintro j h; cases h; exact .inr role) ty
  · intro _ _ _ _ _ _ _ _ graph exp motive
    obtain ⟨i,rfl,role⟩ := eligible_erased yes (.motive_at graph motive exp)
    exact not_motive_at (x:=.var i) graph exp (by rintro j h; cases h; exact .inr role) motive

theorem ObjectRole.application {h dag g ks f x e objects a} (graph : readGraph h dag = some g)
    (clean : ObjectSlots ks objects) (yes : ObjectRole ks x) (hot : ¬ MethodStep.inert false f)
    (rep : Evidence g ks (.app f x) e) (ok : Index.check objects a e) :
    ∃ q d p u, e = .app q d p u ∧ d ≠ .base .nat ∧ Evidence g ks f p ∧ Evidence g ks x u := by
  cases rep.expose graph (fun h => hot h.1) with
  | app fn arg =>
    refine ⟨_,_,_,_,rfl,?_,fn,arg⟩
    rintro rfl
    exact yes.proper clean (arg.view graph) (Bool.and_eq_true_iff.mp ok).2
  | derived _ read => exact (yes.index rfl read).elim
  | atNat _ exp idx =>
    obtain ⟨_,rfl,read⟩ := argument_read graph exp idx
    exact (yes.index rfl read).elim
  | atTy _ exp ty => exact (yes.type graph exp ty).elim
  | atMotive _ _ exp motive => exact (yes.motive graph exp motive).elim

#print axioms not_type
#print axioms not_motive
#print axioms object_role
#print axioms ObjectRole.application
end No.EventText.MixedReduct
