import LFRelativeExamples
import LFRelativeMeaning

/- A typed function can have an inhabited codomain even when the
   model's designated token is outside it. A dependent use can tell
   these cases apart. No source spellings or graph addresses enter
   the construction. -/
namespace No.LFRelative.ActionExamples
set_option autoImplicit false
open Explicit (Raw)
open Examples (ref)

inductive Simple : Raw → Prop where
  | sort : Simple .universe
  | point (a : Nat) : Simple (ref a)
  | family (q a) : Simple (.pi q (ref a) .universe)
  | endo (q a) : Simple (.pi q (ref a) (ref a))
  | produce (q a f) : Simple (.pi q (ref a) (.app (ref f) (.var 0)))

-- An enabled unary implementation passes its input token through.
-- For every nominal index there is one permitted token in the
-- corresponding fiber. No fiber accepts the untyped default token.
def model (ds : List Entry) (enabled : Track) : Model where
  carrier _ := Bool
  index i args := match args with
    | [] => match ds[i]?.map Entry.ty with
      | some (.atom (a+3)) => .nominal a false
      | _ => .other
    | x::_ => if enabled i then x else .other
  family _ args v := ∃ i b, args = [.nominal i b] ∧ v = .nominal i b

variable {ds : List Entry} {m : Track} {i : Nat} {d : Entry}

private theorem row (slot : ds[i]? = some d) (simple : Simple d.ty) :
    let M := model ds m
    let v := global M (i+3)
    Member M [] d.ty v ∧ (m i → Implements M [] d.ty v) := by
  have ty : ds[i]?.map Entry.ty = some d.ty := by rw [slot]; rfl
  generalize d.ty = a at ty simple ⊢
  intro M v
  cases simple with
  | sort => exact ⟨trivial,fun _ => trivial⟩
  | point k =>
    have value : (v []).1 = .nominal k false := by simp [v,M,global,model,ty,ref]
    exact ⟨⟨false,value⟩,fun _ => ⟨false,value⟩⟩
  | family q k =>
    rw [Member,Implements]
    exact ⟨fun _ _ => ⟨empty,trivial⟩,fun _ _ _ => trivial⟩
  | endo q k =>
    rw [Member,Implements]
    refine ⟨fun x hx => ⟨x,hx⟩,?_⟩
    intro on x hx
    obtain ⟨b,value⟩ := (nominal ..).mp hx
    exact ⟨b,by simp [v,M,global,model,on,value]⟩
  | produce q k f =>
    rw [Member,Implements]
    constructor
    · intro x hx
      obtain ⟨b,value⟩ := (nominal ..).mp hx
      exact ⟨x,k,b,congrArg (fun u => [u]) value,value⟩
    · intro on x hx
      obtain ⟨b,value⟩ := (nominal ..).mp hx
      exact ⟨k,b,congrArg (fun u => [u]) value,by simp [v,M,global,model,on,value]⟩

theorem valid (all : ∀ d ∈ ds, Simple d.ty) : Valid (model ds m) ds :=
  fun _ _ hit => (row hit (all _ (List.mem_of_getElem? hit))).1

theorem tracked (all : ∀ d ∈ ds, Simple d.ty) : Actions m (model ds m) ds :=
  fun _ _ hit => (row hit (all _ (List.mem_of_getElem? hit))).2

theorem enabled (on : m i) (a f : Nat) (b : Bool) :
    let M := model ds m
    let x : Value M := point (.nominal a b)
    let term := Raw.app (ref i) (.var 0)
    Member M [] (ref a) x ∧ (eval M [x] term []).1 = (x []).1 ∧
      Member M [x] (.app (ref f) term) x := by
  intro M x term
  have same : (eval M [x] term []).1 = (x []).1 := by
    simp [term,ref,eval,M,global,model,on]
  exact ⟨⟨b,rfl⟩,same,a,b,congrArg (fun u => [u]) same,rfl⟩

private theorem rejects_default {f : Nat} {ρ : Env (model ds m)} {x : Raw}
    (bad : (eval (model ds m) ρ x []).1 = .other) :
    ¬ Holds (model ds m) ρ (.app (ref f) x) := by
  rintro ⟨_,_,_,eq,_⟩
  rw [bad] at eq
  cases eq

theorem disabled (off : m i = false) (f : Nat) (x : Raw) :
    ¬ Holds (model ds m) [] (.app (ref f) (.app (ref i) x)) := by
  apply rejects_default
  simp [ref,eval,global,model,off]

variable {s : Source} {src dag : String}

theorem realized (ok : verifyWith m src dag) (parsed : parse src = some s)
    (all : ∀ d ∈ s.decls, Simple d.ty) :
    let M := model s.decls m
    Valid M s.decls ∧ Actions m M s.decls ∧ Holds M [] s.goal := by
  obtain ⟨_,_,_,cert,_,claim⟩ := relativeWith ok
  cases Option.some.inj (parsed.symm.trans (parse_iff.mpr cert.parsed))
  exact ⟨valid all,tracked all,claim _ (valid all) (tracked all)⟩

def omitSlot (m : Track) (i : Nat) : Track := fun j => if j = i then false else m j

-- Remove the action premise at just this global. Every other action
-- can remain valid while the goal becomes uninhabited.
theorem required {f : Nat} {x : Raw} (ok : verifyWith m src dag)
    (parsed : parse src = some s) (all : ∀ d ∈ s.decls, Simple d.ty)
    (goal : s.goal = .app (ref f) (.app (ref i) x)) :
    let weak := model s.decls (omitSlot m i)
    m i = true ∧ Valid weak s.decls ∧ Actions (omitSlot m i) weak s.decls ∧
      ¬ Actions m weak s.decls ∧ ¬ Holds weak [] s.goal := by
  intro weak
  have absent : ¬ Holds weak [] s.goal := by
    rw [goal]
    exact disabled (by simp [omitSlot]) _ _
  refine ⟨?_,valid all,tracked all,?_,absent⟩
  · have held := (realized ok parsed all).2.2
    rw [goal] at held
    cases h : m i with
    | false => exact (disabled h f x held).elim
    | true => rfl
  · intro claimed
    obtain ⟨_,_,_,cert,_,result⟩ := relativeWith ok
    cases Option.some.inj (parsed.symm.trans (parse_iff.mpr cert.parsed))
    exact absent (result weak (valid all) claimed)

-- Even tracking every global says nothing about an arbitrary local
-- function. The empty value is a member of this function type, yet
-- its designated output is the default at every argument.
theorem local_refused {q grade : Kernel.Grade} {a f : Nat} {x : Raw}
    (parsed : parse src = some s) (all : ∀ d ∈ s.decls, Simple d.ty)
    (goal : s.goal = .pi q (.pi grade (ref a) (ref a)) (.app (ref f) (.app (.var 0) x)))
    (m : Track) (dag : String) : verifyWith m src dag = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have held := (realized ok parsed all).2.2
  rw [goal,holds_pi] at held
  have member : Member (model s.decls m) [] (.pi grade (ref a) (ref a)) empty := by
    rw [Member]
    exact fun v hv => ⟨v,hv⟩
  exact rejects_default (x:=.app (.var 0) x) rfl (held empty member)

#print axioms valid
#print axioms tracked
#print axioms enabled
#print axioms disabled
#print axioms realized
#print axioms required
#print axioms local_refused
end No.LFRelative.ActionExamples
