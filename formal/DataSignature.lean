import EventForm
import EliminatorScope

/- Project the mixed event telescope to the same raw signature used by
   the data declaration proofs. Visibility is needed in the event graph
   but drops out of the LF products. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)
open Kernel (Grade)

def indexRaw : Index.Ix → Raw
  | .var i => .var i
  | .lit n => .num n
  | .add x y => .app (.app .add (indexRaw x)) (indexRaw y)
  | .mul x y => .app (.app .mul (indexRaw x)) (indexRaw y)

-- Motive arguments keep declaration order, including the empty
-- telescope. No artificial variable is introduced at arity zero.
def motiveKind (n : Nat) := products (List.replicate n (.many,.nat)) .universe

@[simp] theorem motiveKind_refs (n d : Nat) : refs d (motiveKind n) = [] := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [motiveKind,List.replicate_succ]
    change refs d (.pi .many .nat (motiveKind n)) = _
    simp [refs,ih]

theorem refs_apps (h : Raw) (xs : List Raw) (d : Nat) :
    refs d (apps h xs) = refs d h ++ xs.flatMap (refs d) := by
  induction xs generalizing h with
  | nil => simp [apps]
  | cons x xs ih =>
    change refs d (apps (.app h x) xs) = _
    simp [ih,refs]

theorem telescope_apps {h : Raw} (base : telescope h = ([],h)) (xs : List Raw) :
    telescope (apps h xs) = ([],apps h xs) := by
  induction xs generalizing h with
  | nil => exact base
  | cons x xs ih => exact ih (h:=.app h x) rfl

-- Atom keys, indexed family keys, and constructor positions are
-- independent namespaces. Reusing a numeric key across namespaces
-- cannot introduce a recursive occurrence.
def Form.dataRaw : Form → Raw
  | .atom 0 => .nat
  | .atom (i+1) => .atom (3*(i+1))
  | .head k => .atom (3*k+1)
  | .bound i => .var i
  | .all _ b => .pi .zero .universe b.dataRaw
  | .allMotive _ n b => .pi .zero (motiveKind n) b.dataRaw
  | .motive i xs => apps (.var i) (xs.map indexRaw)
  | .implicitNat b => .pi .zero .nat b.dataRaw
  | .natArg t i => .app t.dataRaw (indexRaw i)
  | .tyArg t a => .app t.dataRaw a.dataRaw
  | .arr _ q a b => .pi q a.dataRaw b.dataRaw
  | .both a b => .both a.dataRaw b.dataRaw
  | .neg a => .neg a.dataRaw

private def parameter : Parameter → Grade × Raw
  | .nat => (.many,.nat)
  | .ty => (.zero,.universe)

-- Object keys use the actual slot in Header.objects, including all
-- earlier opaque declarations, constructors and simple cases.
def objectKey (i : Nat) := 3*i+2

def dataFamily (id : Nat) (ps : List Parameter) (cs : List Form) (first := 0) : Family :=
  ⟨id,products (ps.map parameter) .universe,
    cs.zipIdx.map fun (c,i) => (objectKey (first+i),c.dataRaw)⟩

-- The signature reader reserves the first two atom keys for nat and
-- int. Indexed families have their own keys and a nonempty telescope.
private def owner : Form → List Parameter → Option Nat
  | .atom (i+2), [] => some (3*(i+2))
  | .head k, _::_ => some (3*k+1)
  | _,_ => none

-- Enter the family indices in declaration order. The earliest of
-- them is farthest away when forming the scrutinee's type.
def subject (h : Form) : List Parameter → Form
  | [] => h
  | .nat::ps => subject (.natArg h (.var ps.length)) ps
  | .ty::ps => subject (.tyArg h (.bound ps.length)) ps

def implicitParams : List Parameter → Form → Form
  | [], b => b
  | .nat::ps, b => .implicitNat (implicitParams ps b)
  | .ty::ps, b => .all true (implicitParams ps b)

-- A case handler takes each implicit constructor field explicitly.
-- Existing named and anonymous object fields keep their visibility.
def branch (k : Nat) : Form → Form
  | .all _ b => .all false (branch (k+1) b)
  | .allMotive _ n b => .allMotive false n (branch (k+1) b)
  | .implicitNat b => .arr true .zero (.atom 0) (branch (k+1) b)
  | .arr named q a b => .arr named q a (branch (k+1) b)
  | _ => .bound k

def tupleForm (a : Form) : List Form → Form
  | [] => a
  | b::bs => .both a (tupleForm b bs)

def caseForm (head : Form) (params : List Parameter) (c : Form) (cs : List Form) : Form :=
  let armAt := branch (params.length+1)
  let hs := tupleForm (armAt c) (cs.map armAt)
  Form.all true (implicitParams params (.arr true .one (subject head params)
    (.arr false .one hs (.bound (params.length+2)))))

-- Charge the expanded constructor telescopes before building arms.
-- The outer signature reader also charges the enclosing declaration.
def simpleCase (head : Form) (params : List Parameter) (ctors : List Form) : Option Form := do
  let f ← owner head params
  let c :: cs := ctors | failure
  guard (params.length ≤ 255 ∧ ctors.length ≤ 256)
  let _ ← ctors.foldlM (fun left t => remaining 256 t left) 32768
  guard (ctors.all Form.supported)
  let s := dataFamily f params ctors
  guard (s.ctors.all (fun row => ctorOK f params.length row.2))
  let result := caseForm head params c cs
  guard (remaining 256 result 32768).isSome
  return result

structure DataBlock where
  name : String
  head : Form
  params : List Parameter
  ctors : List (String × Form)
  caseType : Form
  checked : simpleCase head params (ctors.map Prod.snd) = some caseType
  first : Nat := 0

theorem DataBlock.shape (d : DataBlock) :
    ∃ c cs, d.ctors.map Prod.snd = c::cs ∧ d.caseType = caseForm d.head d.params c cs := by
  have ok := d.checked
  cases eq : d.ctors.map Prod.snd with
  | nil => simp [eq,simpleCase,Option.bind_eq_some_iff] at ok
  | cons c cs =>
    simp [eq,simpleCase,guard,Option.bind_eq_some_iff] at ok
    exact ⟨c,cs,rfl,by grind⟩

def DataBlock.caseSlot (d : DataBlock) := d.first + d.ctors.length

private theorem params_kind (ps : List Parameter) :
    telescope (products (ps.map parameter) .universe) = (ps.map parameter,.universe) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change telescope (.pi (parameter p).1 (parameter p).2 (products (ps.map parameter) .universe)) = _
    simp [telescope,ih]

private theorem params_closed (ps : List Parameter) :
    refs 0 (products (ps.map parameter) .universe) = [] := by
  suffices ∀ d, refs d (products (ps.map parameter) .universe) = [] from this 0
  induction ps with
  | nil => exact fun _ => rfl
  | cons p ps ih =>
    intro d
    change refs d (.pi (parameter p).1 (parameter p).2 (products (ps.map parameter) .universe)) = []
    cases p <;> simp [parameter,refs,ih]

theorem subject_raw (h : Form) (ps : List Parameter) :
    (subject h ps).dataRaw = apps h.dataRaw (variables ps.length 0) := by
  have succ (n : Nat) : variables (n+1) 0 = .var n :: variables n 0 := by
    simp [variables,List.range_succ]
  induction ps generalizing h with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> rw [subject,ih,List.length_cons,succ] <;> rfl

private theorem erased_raw (ps : List Parameter) (b : Form) :
    (implicitParams ps b).dataRaw =
      products ((ps.map parameter).map (fun t => (Grade.zero,t.2))) b.dataRaw := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [implicitParams,Form.dataRaw,ih] <;> rfl

private theorem branch_raw (k : Nat) (b : Form) :
    (branch k b).dataRaw =
      products (telescope b.dataRaw).1 (.var (k+(telescope b.dataRaw).1.length)) := by
  induction b generalizing k with
  | atom i => cases i <;> rfl
  | motive i xs => simp [Form.dataRaw,branch,telescope_apps (h:=.var i) rfl,products]
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih | arr _ _ _ _ _ ih =>
    simp only [branch,Form.dataRaw,telescope,List.length_cons,ih]
    rw [Nat.add_assoc k 1,Nat.add_comm 1]
    rfl
  | _ => rfl

private theorem tuple_raw (a : Form) (cs : List Form) :
    (tupleForm a cs).dataRaw = tuple ((a::cs).map Form.dataRaw) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp only [tupleForm,Form.dataRaw,List.map_cons,tuple]
    rw [ih]
    rfl

private theorem plain_arm (f n i b) :
    arm .simple f n (i,b) =
      products (telescope b).1 (.var (n+1+(telescope b).1.length)) := by
  have fields (bs : Telescope) :
      (bs.zipIdx.map (splitField .simple f)).map Prod.fst = bs := by
    rw [List.map_map]
    exact List.zipIdx_map_fst _ _
  have leaf (bs : Telescope) :
      (bs.zipIdx.map (splitField .simple f)).filterMap Prod.snd = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro c hc
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
    rfl
  simp [arm,fields,leaf]

private theorem branch_list (id n first : Nat) (cs : List Form) :
    ((cs.zipIdx.map (fun (c,i) => (objectKey (first+i),c.dataRaw))).map (arm .simple id n)) =
      (cs.map (branch (n+1))).map Form.dataRaw := by
  rw [List.map_map,List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 cs,List.map_map]
  apply List.map_congr_left
  rintro ⟨c,i⟩ _
  exact (plain_arm id n _ _).trans (branch_raw (n+1) c).symm

private theorem all_arms (id n first : Nat) (c : Form) (cs : List Form) :
    (tupleForm (branch (n+1) c) (cs.map (branch (n+1)))).dataRaw =
      tuple ((((c::cs).zipIdx.map (fun (t,i) => (objectKey (first+i),t.dataRaw))).map
        (arm .simple id n))) := by
  simp only [tuple_raw,branch_list,List.map_cons]

private theorem case_raw {h : Form} {id} (key : h.dataRaw = .atom id)
    (ps : List Parameter) (c : Form) (cs : List Form) (first : Nat) :
    (caseForm h ps c cs).dataRaw = generated (dataFamily id ps (c::cs) first) .simple := by
  simp only [caseForm,Form.dataRaw,erased_raw,subject_raw,key,all_arms id ps.length first,
    generated,motive,motiveArgs,handlerGrade,result,handlers,Family.erased,Family.subject,
    Family.indices,dataFamily,params_kind,List.length_map,if_true]
  simp [products]

private theorem owner_raw {h ps f} (e : owner h ps = some f) :
    h.dataRaw = .atom f ∧ ∀ i : Nat, f ≠ 3*i+2 := by
  unfold owner at e
  split at e <;> try contradiction
  all_goals
    cases e
    exact ⟨rfl,fun i => by omega⟩

private theorem disjoint {f : Nat} (e : ∀ i, f ≠ 3*i+2) (ps cs first) :
    (f :: (dataFamily f ps cs first).ctors.map Prod.fst).Nodup := by
  rw [List.nodup_cons]
  constructor
  · simp [dataFamily]
    exact fun _ i _ => Ne.symm (e (first+i))
  · apply List.pairwise_iff_getElem.mpr
    intro i j _ _ lt
    simp [dataFamily,objectKey]
    omega

def DataBlock.family (d : DataBlock) :=
  dataFamily ((owner d.head d.params).getD 0) d.params (d.ctors.map Prod.snd) d.first

theorem DataBlock.checkedCase (d : DataBlock) :
    d.head.dataRaw = .atom d.family.id ∧
    (d.family.id :: d.family.ctors.map Prod.fst).Nodup ∧
    (∀ c ∈ d.family.ctors, ctorOK d.family.id d.family.indices.length c.2 = true) ∧
    d.caseType.dataRaw = generated d.family .simple ∧ Scoped 0 d.caseType.dataRaw := by
  have ok := d.checked
  unfold DataBlock.family
  generalize d.ctors.map Prod.snd = cs at *
  cases cs with
  | nil => simp [simpleCase,Option.bind_eq_some_iff] at ok
  | cons c cs =>
    simp [simpleCase,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨f,given,_,_,_,valid,_,made⟩ := ok
    obtain ⟨key,separate⟩ := owner_raw given
    let s := dataFamily f d.params (c::cs) d.first
    have arity : s.indices.length = d.params.length := by
      simp [s,Family.indices,dataFamily,params_kind]
    have valid' : ∀ c ∈ s.ctors, ctorOK s.id s.indices.length c.2 = true := by
      rw [arity]
      intro z mem
      simp only [s,dataFamily,List.mem_map] at mem
      obtain ⟨⟨ty,i⟩,slot,rfl⟩ := mem
      exact valid _ _ (List.mem_map_of_mem slot)
    have closed : Scoped 0 s.kind := by
      simp [Scoped,s,dataFamily,params_closed]
    have exactTy : d.caseType.dataRaw = generated s .simple :=
      (congrArg Form.dataRaw made.symm).trans (case_raw key _ _ _ _)
    rw [given,Option.getD_some]
    exact ⟨key,disjoint separate _ _ _,valid',exactTy,
      exactTy.symm ▸ generated_closed closed valid' .simple⟩

theorem DataBlock.indexCount (d : DataBlock) : d.family.indices.length = d.params.length := by
  simp [DataBlock.family,dataFamily,Family.indices,params_kind]

theorem DataBlock.natural_indices {d : DataBlock} {n : Nat}
    (shape : d.params = List.replicate n .nat) :
    d.family.indices = List.replicate n (.many,.nat) := by
  simp only [DataBlock.family,dataFamily,Family.indices,params_kind]
  simp [shape,parameter]

theorem DataBlock.implicit_raw (d : DataBlock) (body : Form) :
    (implicitParams d.params body).dataRaw = products d.family.erased body.dataRaw := by
  simp only [erased_raw,Family.erased,Family.indices,DataBlock.family,dataFamily,params_kind]

theorem DataBlock.kind (d : DataBlock) :
    clean d.family.id 0 d.family.kind = true ∧ (telescope d.family.kind).2 = .universe := by
  simp [clean,DataBlock.family,dataFamily,params_closed,params_kind]

theorem DataBlock.valid_products (d : DataBlock) :
    validate d.family (generated d.family) = true := by
  have nonempty : d.ctors ≠ [] := by
    have ok := d.checked
    rintro eq
    simp [eq,simpleCase,Option.bind_eq_some_iff] at ok
  have cs : ¬ d.family.ctors.isEmpty := by simp [family,dataFamily,nonempty]
  obtain ⟨_,unique,good,_⟩ := d.checkedCase
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨⟨⟨⟨by simpa using cs,unique⟩,d.kind.1⟩,d.kind.2⟩,good⟩,by simp⟩

-- Constructor types can reference earlier type atoms and indexed
-- families. Neither a proof object nor a case operator is a type index
-- in the admitted grammar.
theorem ix_not_object (x : Index.Ix) (i d : Nat) :
    Ref.global (objectKey i) ∉ refs d (indexRaw x) := by
  induction x <;> simp_all [indexRaw,refs]

theorem Form.not_object (t : Form) (i d : Nat) :
    Ref.global (objectKey i) ∉ refs d t.dataRaw := by
  induction t generalizing d with
  | atom n => cases n <;> simp [dataRaw,refs,objectKey]; omega
  | head => simp [dataRaw,refs,objectKey]; omega
  | bound => simp only [dataRaw,refs]; split <;> simp
  | motive =>
    rw [dataRaw,refs_apps]
    simp [refs,List.mem_flatMap,ix_not_object]
  | _ => simp_all [dataRaw,refs,ix_not_object]

theorem DataBlock.not_object (d : DataBlock) (i : Nat) : d.family.id ≠ objectKey i := by
  have h := d.head.not_object i 0
  rw [d.checkedCase.1,refs] at h
  simpa [eq_comm] using h

theorem DataBlock.exactCase (d : DataBlock) :
    d.caseType.dataRaw = generated d.family .simple :=
  d.checkedCase.2.2.2.1

theorem DataBlock.caseClosed (d : DataBlock) : Scoped 0 d.caseType.dataRaw :=
  d.checkedCase.2.2.2.2

-- Recover each constructor at its declared ordinal, including implicit
-- fields and all the mixed indices present before conversion.
theorem DataBlock.constructorAt (d : DataBlock) {i name ty}
    (row : d.ctors[i]? = some (name,ty)) :
    d.family.ctors[i]? = some (objectKey (d.first+i),ty.dataRaw) ∧
    ctorOK d.family.id d.params.length ty.dataRaw = true := by
  obtain ⟨lt,hit⟩ := List.getElem?_eq_some_iff.mp row
  have same : d.family.ctors[i]? = some (objectKey (d.first+i),ty.dataRaw) := by
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨by simpa [DataBlock.family,dataFamily],?_⟩
    simp [DataBlock.family,dataFamily,hit]
  refine ⟨same,?_⟩
  rw [← d.indexCount]
  exact d.checkedCase.2.2.1 _ (List.mem_of_getElem? same)

-- The external interface has an erased result, erased indices, a
-- linear subject and a linear additive handler tuple, in that order.
theorem DataBlock.caseProducts (d : DataBlock) :
    telescope d.caseType.dataRaw = ([(.zero,.universe)] ++ d.family.erased ++
      [(.one,d.family.subject),(.one,handlers d.family .simple)],.var (d.params.length+2)) := by
  rw [d.exactCase,← d.indexCount]
  have prods (bs : Telescope) (i : Nat) : telescope (products bs (.var i)) = (bs,.var i) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change telescope (.pi b.1 b.2 (products bs (.var i))) = _
      simp [telescope,ih]
  exact prods _ _

private def vec (n : Index.Ix) (a : Form) := Form.tyArg (.natArg (.head 0) n) a
private def nilTy := Form.all true (vec (.lit 0) (.bound 0))
private def consTy := Form.implicitNat (.all true (.arr false .one (.bound 0)
    (.arr false .one (vec (.var 2) (.bound 1)) (vec (.add (.var 3) (.lit 1)) (.bound 2)))))
private def consBranch := Form.arr true .zero (.atom 0) (.all false (.arr false .one (.bound 0)
    (.arr false .one (vec (.var 2) (.bound 1)) (.bound 7))))
private def caseTy := Form.all true (.implicitNat (.all true
  (.arr true .one (vec (.var 1) (.bound 0))
    (.arr false .one (.both (.all false (.bound 4)) consBranch) (.bound 4)))))

#guard simpleCase (.head 0) [.nat,.ty] [nilTy,consTy] == some caseTy
#guard (simpleCase (.head 0) [.nat,.ty] [vec (.var 0) (.atom 2)]).isNone
#guard (simpleCase (.head 0) [.nat,.ty] [vec (.lit 0) (vec (.lit 0) (.atom 2))]).isNone
#guard (simpleCase (.atom 2) [] [.arr false .one (.arr false .one (.atom 2) (.atom 0)) (.atom 2)]).isNone
#guard (simpleCase (.atom 2) [] (List.replicate 253 (.atom 2))).isSome
#guard (simpleCase (.atom 2) [] (List.replicate 254 (.atom 2))).isNone

private def wide : Nat → Form
  | 0 => .atom 0
  | n+1 => let p := wide n; .both p p

-- The sum of the two constructor telescopes exceeds the budget even
-- though each separately would pass.
private def field := Form.arr false .one (wide 13) (.atom 2)
#guard (simpleCase (.atom 2) [] [field]).isSome
#guard (simpleCase (.atom 2) [] [field,field]).isNone

#print axioms DataBlock.valid_products
#print axioms Form.not_object
#print axioms DataBlock.caseProducts
#print axioms DataBlock.indexCount
#print axioms DataBlock.constructorAt
#print axioms DataBlock.shape
#print axioms DataBlock.checkedCase
#print axioms DataBlock.exactCase
#print axioms DataBlock.caseClosed
end No.EventText
