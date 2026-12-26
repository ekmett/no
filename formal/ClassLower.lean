import ClassCase
import DefinitionCheck

/- Lower one class over a checked data prefix. The carrier index is
   an atom slot, while constructor, unpacker, method and instance
   references are object slots. All graph names are derived here. -/

namespace No.EventText.Classes
open Explicit (Raw)

structure Registration where
  header : Header
  block : DataBlock
  unpack : Nat
  methods : List (Nat × Raw)
  helpers : List (Nat × Raw)
  instances : List (Nat × Nat × Raw)

def ctorTy (head fields : Form) : Form :=
  .all true (.arr false .one fields (.tyArg head (.bound 1)))

def unpackTy (head fields : Form) : Form :=
  .all true (.arr false .one (.tyArg head (.bound 0)) (fields.lift 1 0))

def methodTy (head field : Form) : Form :=
  .all true (.arr true .many (.tyArg head (.bound 0)) (field.lift 1 0))

-- Split at floor(n/2), the same position used by Kernel::method_halves.
-- A single field retains its own type, including a product type.
def bundle {α : Type} (join : α → α → α) (xs : List α) : Option α :=
  match xs with
  | [] => none
  | [x] => some x
  | x::y::ys => do
    let xs := x::y::ys
    let mid := xs.length / 2
    return join (← bundle join (xs.take mid)) (← bundle join (xs.drop mid))
termination_by xs.length
decreasing_by all_goals simp <;> omega

def project (n i : Nat) (t : Raw) : Raw :=
  if n ≤ 1 then t else
    let mid := n / 2
    if i < mid then project mid i (.proj true t)
    else project (n-mid) (i-mid) (.proj false t)
termination_by n
decreasing_by all_goals omega

def getter (unpack n i : Nat) : Raw :=
  .lam (.lam (project n i (.app (.app (.atom (objectKey unpack)) (.var 1)) (.var 0))))

def instanceName (name carrier : String) :=
  "@instance::" ++ toString name.utf8ByteSize ++ "_" ++ name ++ "::" ++ carrier

def makeBlockAt (name : String) (first family : Nat) (fields : Form) : Option DataBlock := do
  let head := Form.head family
  let ctor := ctorTy head fields
  match ok : simpleCase head [.ty] [ctor] with
  | none => failure
  | some t =>
    return {
      name := "@class::elim::" ++ name, head, params := [.ty],
      ctors := [("@class::ctor::" ++ name,ctor)], caseType := t, checked := ok,
      first := first }

private def makeBlock (src : Probe) (fields : Form) :=
  makeBlockAt src.name src.header.objects.length src.header.families.length fields

-- Restore the data registry before adjoining the class. A source
-- object outside the data blocks cannot disappear from the prefix.
def prefixRegistry (h : Header) : Option Registry := do
  let r ← h.data.foldlM Registry.install Registry.empty
  guard (r.objects.reverse = h.objects)
  return r

-- Only the ordinary source prefix is in scope. A terminal case uses
-- its data blocks and the concrete carrier. An ordinary body needs
-- just the object tables and a temporary slot for its expected type.
def fieldBody (h : Header) (carrier : Nat) : String × Form → Field → Option Raw :=
  let names := h.objects.map Prod.fst
  let types := (h.objects.map Prod.snd).toArray
  fun method f =>
    match f.caseBody with
    | some body => do
      guard f.body.isEmpty
      Case.lower h carrier method.2 f.args body
    | none =>
      let tokens := if f.args.isEmpty then f.body else f.args ++ "=>" :: f.body
      DefinitionChain.readBody names (types.push method.2) ⟨types.size,method.1,tokens⟩

theorem fieldBody_case {h carrier method f raw body}
    (read : fieldBody h carrier method f = some raw) (split : f.caseBody = some body) :
    Case.Correct h carrier method.2 f.args body raw := by
  simp [fieldBody,split,guard,Option.bind_eq_some_iff] at read
  exact Case.lowered read.2

def instanceBodyAt (first : Nat) (src : Probe) (carrier : Nat) (fields : List Field) : Option Raw := do
  let values ← (src.methods.zip fields).mapM (Function.uncurry (fieldBody src.header carrier))
  let payload ← bundle Raw.pair values
  let ctor := Raw.atom (objectKey first)
  return .app (.app ctor (Form.atom carrier).dataRaw) payload

def instanceBody (src : Probe) := instanceBodyAt src.header.objects.length src

abbrev Entry := (String × Form) × Raw

-- All slots are determined by the source. An unused helper can still
-- depend on a method that has no row in the caller's graph.
def accessorsAt (head : Form) (methods : List (String × Form)) (unpack : Nat) : List Entry :=
  methods.zipIdx.map fun ((name,ty),i) =>
    ((name,methodTy head ty),getter unpack methods.length i)

def accessors (src : Probe) (unpack : Nat) : List Entry :=
  accessorsAt (.head src.header.families.length) src.methods unpack

namespace Helper
open Index (Ty)

-- Decode each source signature in its own mixed telescope. Every use
-- of the carrier must point past exactly the intervening proof binders.
-- The resulting types share a single type variable, even under arrows.
def signature (form : Form) : Option Ty := do
  guard (ordinary form)
  IndexEvents.readTy [.typeVar] form

def mentions : Ty → Bool
  | .tvar 0 => true
  | .arr _ a b | .both a b => mentions a || mentions b
  | _ => false

-- Peel just the visible lambdas, retaining any unconsumed arrows.
abbrev telescope := Case.spine

-- The flag says whether this expression synthesizes without its
-- expected type. A pending operand needs a carrier in its domain.
-- It cannot itself determine the function's missing carrier. Leave
-- that question open for later operands and the residual result.
inductive Infers (first : Nat) (scope : Array (String × Form)) (locals : List Ty) :
    Raw → Ty → Bool → Prop where
  | arg : locals[i]? = some t → Infers first scope locals (.var i) t true
  | call : scope[i]? = some (label,form) → signature form = some t →
      Infers first scope locals
        (.app (.app (.atom (objectKey (first+i))) (.var (locals.length+1))) (.var locals.length))
        t false
  | app : Infers first scope locals f (.arr q a b) known →
      Infers first scope locals x a ready → (ready || mentions a) = true →
      Infers first scope locals (.app f x) b (known || (ready && mentions a))

-- Trace an independent synthesis to an ordinary binder. The trace
-- can cross to an operand only at a matching carrier-bearing domain.
inductive FromLocal (first : Nat) (scope : Array (String × Form)) (locals : List Ty) :
    Raw → Ty → Prop where
  | arg : locals[i]? = some t → FromLocal first scope locals (.var i) t
  | head : FromLocal first scope locals f (.arr q a b) →
      FromLocal first scope locals (.app f x) b
  | operand : Infers first scope locals f (.arr q a b) known → mentions a = true →
      FromLocal first scope locals x a → FromLocal first scope locals (.app f x) b

theorem Infers.origin {first scope locals e t known}
    (h : Infers first scope locals e t known) (independent : known = true) :
    FromLocal first scope locals e t := by
  induction h with
  | arg slot => exact .arg slot
  | call => contradiction
  | app fn _ _ left right =>
    rcases Bool.or_eq_true_iff.mp independent with head | arg
    · exact .head (left head)
    obtain ⟨ready,aligned⟩ := Bool.and_eq_true_iff.mp arg
    exact .operand fn aligned (right ready)

private structure Result (first : Nat) (scope : Array (String × Form)) (locals : List Ty)
    (e : Raw) where
  ty : Ty
  known : Bool
  checked : Infers first scope locals e ty known

private def infer (first : Nat) (scope : Array (String × Form)) (locals : List Ty) :
    (e : Raw) → Option (Result first scope locals e)
  | .var i => do
    match h : locals[i]? with
    | some t => return ⟨t,true,.arg h⟩
    | none => failure
  | .app (.app (.atom key) (.var c)) (.var d) => do
    let i := key/3 - first
    if h : key = objectKey (first+i) ∧ c = locals.length+1 ∧ d = locals.length then
      match slot : scope[i]? with
      | some (_,form) =>
        match read : signature form with
        | some t => return ⟨t,false,by rw [h.1,h.2.1,h.2.2]; exact .call slot read⟩
        | none => failure
      | none => failure
    else failure
  | .app f x => do
    let u ← infer first scope locals f
    match shape : u.ty with
    | .arr _ a b =>
      let v ← infer first scope locals x
      if ok : v.ty = a ∧ (v.known || mentions a) = true then
        return ⟨b,u.known || (v.known && mentions a),
          .app (shape ▸ u.checked) (ok.1 ▸ v.checked) ok.2⟩
      else failure
    | _ => failure
  | _ => none

def Determined (first : Nat) (scope : Array (String × Form)) (h : Helper) (e : Raw) : Prop :=
  ∃ ty locals target known, signature h.result = some ty ∧
    telescope h.rhs.args.length ty [] = some (locals,target) ∧
    Infers first scope locals e target known ∧
    ((known = true ∧ FromLocal first scope locals e target) ∨ mentions target = true)

def determine (first : Nat) (scope : Array (String × Form)) (h : Helper) (e : Raw) :
    Option (PLift (Determined first scope h e)) := do
  match read : signature h.result with
  | none => failure
  | some ty =>
    match binders : telescope h.rhs.args.length ty [] with
    | none => failure
    | some (locals,target) =>
      let r ← infer first scope locals e
      if ok : r.ty = target ∧ (r.known || mentions target) = true then
        have checked : Infers first scope locals e target r.known := ok.1 ▸ r.checked
        return ⟨ty,locals,target,r.known,read,binders,checked,
          (Bool.or_eq_true_iff.mp ok.2).imp_left fun k => ⟨k,checked.origin k⟩⟩
      else failure

end Helper

-- Resolve an ordinary argument before a method with the same spelling.
-- The two hidden binders stay in the lexical telescope but cannot be
-- supplied directly as operands. Only prior constrained globals are
-- available through the unique local dictionary.
private def resolve (args : List String) (scope : Std.HashMap String Nat)
    (first : Nat) (x : String) : Option Raw := do
  let depth := args.length
  if let some i := args.idxOf? x then
    return .var i
  let i ← scope[x]?
  return .app (.app (.atom (objectKey (first+i))) (.var (depth+1))) (.var depth)

def helperScope (src : Probe) (i : Nat) :=
  src.methods ++ (src.helpers.take i).map fun h => (h.name,h.result)

private def helperNames (scope : List (String × Form)) :=
  Std.HashMap.ofList (scope.map Prod.fst).zipIdx

def helperBody (names : Std.HashMap String Nat) (first : Nat) (h : Helper) : Option Raw := do
  guard h.rhs.caseBody.isNone
  let call := resolve h.rhs.args.reverse names first
  let (body,depth,[]) ← SourceOverlay.readApplication call (fun _ => false) [] h.rhs.body | failure
  guard (depth + h.rhs.args.length + 2 ≤ 256)
  return body

-- Only the ordinary argument names are available to the resolver.
-- Restore the erased carrier and reusable evidence outside those lambdas.
def Helper.close (h : Helper) (body : Raw) : Raw :=
  .lam (.lam (h.rhs.args.foldr (fun _ t => .lam t) body))

private def buildHelper (src : Probe) (unpack : Nat) (scope : Array (String × Form))
    (names : Std.HashMap String Nat) (h : Helper) : Option Entry := do
  let body ← helperBody names (unpack+1) h
  let _ ← Helper.determine (unpack+1) scope h body
  let ty := methodTy (.head src.header.families.length) h.result
  return ((h.name,ty),h.close body)

def helperEntry (src : Probe) (unpack : Nat) (p : Helper × Nat) : Option Entry :=
  let scope := helperScope src p.2
  buildHelper src unpack scope.toArray (helperNames scope) p.1

def Inferred (src : Probe) (unpack : Nat) (p : Helper × Nat) (e : Entry) : Prop :=
  ∃ body, helperBody (helperNames (helperScope src p.2)) (unpack+1) p.1 = some body ∧
    Helper.Determined (unpack+1) (helperScope src p.2).toArray p.1 body ∧
    e.2 = p.1.close body

theorem helperEntry_ok {src unpack p e} (built : helperEntry src unpack p = some e) :
    e.1 = (p.1.name,methodTy (.head src.header.families.length) p.1.result) ∧
    Inferred src unpack p e := by
  unfold helperEntry buildHelper at built
  obtain ⟨body,read,more⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨valid,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨rfl,body,read,valid.down,rfl⟩

#print axioms Helper.Infers.origin
#print axioms helperEntry_ok

-- Extend the lexical scope only after checking a helper. Reusing both
-- tables avoids rebuilding every previous binding for each equation.
private def buildHelpers (src : Probe) (unpack : Nat) :
    List Helper → Array (String × Form) → Std.HashMap String Nat → List Entry → Option (List Entry)
  | [],_,_,out => some out.reverse
  | h::hs,scope,names,out => do
    let e ← buildHelper src unpack scope names h
    buildHelpers src unpack hs (scope.push (h.name,h.result)) (names.insert h.name scope.size) (e::out)

private theorem buildHelpers_eq (src : Probe) (unpack : Nat) (hs : List Helper)
    (i : Nat) (out : List Entry) (rest : src.helpers.drop i = hs) :
    buildHelpers src unpack hs (helperScope src i).toArray (helperNames (helperScope src i)) out =
      ((hs.zipIdx i).mapM (helperEntry src unpack)).map (out.reverse ++ ·) := by
  induction hs generalizing i out with
  | nil => simp [buildHelpers]
  | cons h hs ih =>
    have tail : src.helpers.drop (i+1) = hs := by rw [← List.drop_drop,rest]; rfl
    have extend : helperScope src (i+1) = helperScope src i ++ [(h.name,h.result)] := by
      simp [helperScope,List.take_add,rest]
    have step : helperNames (helperScope src (i+1)) =
        (helperNames (helperScope src i)).insert h.name (helperScope src i).toArray.size := by
      simp [extend,helperNames,List.zipIdx_append,Std.HashMap.ofList_eq_insertMany_empty,
        Std.HashMap.insertMany_append,Std.HashMap.insertMany_list_singleton]
    rw [buildHelpers,List.push_toArray,← extend,← step,List.zipIdx_cons,List.mapM_cons]
    simp only [helperEntry]
    cases first : buildHelper src unpack (helperScope src i).toArray
        (helperNames (helperScope src i)) h with
    | none => rfl
    | some e =>
      simp only [Option.bind_eq_bind,Option.bind_some,ih (i+1) (e::out) tail]
      cases (hs.zipIdx (i+1)).mapM (helperEntry src unpack) <;> simp

def helperEntries (src : Probe) (unpack : Nat) :=
  buildHelpers src unpack src.helpers src.methods.toArray (helperNames src.methods) []

theorem helperEntries_eq (src : Probe) (unpack : Nat) :
    helperEntries src unpack = src.helpers.zipIdx.mapM (helperEntry src unpack) := by
  simpa [helperEntries,helperScope] using buildHelpers_eq src unpack src.helpers 0 [] rfl

#print axioms helperEntries_eq

def dictionaryAt (head : Form) (first : Nat) (src : Probe) (inst : Instance) : Option (Nat × Entry) := do
  let carrier ← src.header.atoms.idxOf? inst.carrier
  guard (inst.fields.length = src.methods.length)
  let term ← instanceBodyAt first src carrier inst.fields
  let ty := Form.tyArg head (.atom carrier)
  return (carrier,(instanceName src.name inst.carrier,ty),term)

def dictionary (src : Probe) :=
  dictionaryAt (.head src.header.families.length) src.header.objects.length src

def extend (r : Registry) (os : Objects) :=
  os.foldl (fun registry o => registry.declare o.1 o.2) r

def declarations (src : Probe) (fields : Form) (methods : List Entry)
    (dicts : List (Nat × Entry)) : Objects :=
  ("@class::unpack::" ++ src.name, unpackTy (.head src.header.families.length) fields) ::
    (methods.map Prod.fst ++ dicts.map (fun d => d.2.1))

private def assemble (src : Probe) (r : Registry) (d : DataBlock) (fields : Form)
    (helpers : List Entry) (dicts : List (Nat × Entry)) : Registration :=
  let unpack := src.header.objects.length + 2
  let methods := accessors src unpack
  let next := extend r (declarations src fields (methods ++ helpers) dicts)
  let header : Header :=
    ⟨src.header.atoms,src.header.families ++ [(src.name,[.ty])],next.objects.reverse,
      src.header.name,src.header.target,next.blocks.reverse,next.history⟩
  ⟨header,d,unpack,
    (methods.zipIdx (unpack+1)).map fun (m,i) => (i,m.2),
    (helpers.zipIdx (unpack+1+methods.length)).map fun (m,i) => (i,m.2),
    (dicts.zipIdx (unpack+1+methods.length+helpers.length)).map fun (m,i) => (m.1,i,m.2.2)⟩

def lower (src : Probe) : Option Registration := do
  let fields ← bundle Form.both (src.methods.map Prod.snd)
  let d ← makeBlock src fields
  let start ← prefixRegistry src.header
  let r ← start.install d
  let helpers ← helperEntries src (src.header.objects.length+2)
  let dicts ← src.instances.mapM (dictionary src)
  guard (!dicts.isEmpty)
  return assemble src r d fields helpers dicts

private theorem makeBlock_ok {src : Probe} {fields : Form} {d : DataBlock}
    (built : makeBlock src fields = some d) :
    d.name = "@class::elim::" ++ src.name ∧
    d.head = .head src.header.families.length ∧ d.params = [.ty] ∧
    d.ctors = [("@class::ctor::" ++ src.name,ctorTy d.head fields)] ∧
    d.first = src.header.objects.length := by
  dsimp only [makeBlock,makeBlockAt] at built
  split at built
  · contradiction
  · cases built; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem installed_block {r r' : Registry} {d : DataBlock}
    (hit : r.install d = some r') (first : d.first = r.objects.length) :
    r'.objects.reverse = r.objects.reverse ++ d.ctors ++ [(d.name ++ "_case",d.caseType)] ∧
    d ∈ r'.blocks.reverse := by
  dsimp only [Registry.install] at hit
  split at hit
  · cases hit
    simp [←first,List.reverse_append]
  · contradiction

private theorem extend_ok (r : Registry) (os : Objects) :
    (extend r os).objects.reverse = r.objects.reverse ++ os ∧
    (extend r os).blocks = r.blocks := by
  induction os generalizing r with
  | nil => simp [extend]
  | cons p os ih =>
    simpa [extend,Registry.declare,List.append_assoc] using ih (r.declare p.1 p.2)

-- The graph supplies neither the payload layout nor the definitions.
structure Lowered (src : Probe) (r : Registration)
    (fields : Form) (helpers : List Entry) (dicts : List (Nat × Entry)) : Prop where
  functions : src.helpers.zipIdx.mapM (helperEntry src r.unpack) = some helpers
  layout : bundle Form.both (src.methods.map Prod.snd) = some fields
  instances : src.instances.mapM (dictionary src) = some dicts
  name : r.block.name = "@class::elim::" ++ src.name
  head : r.block.head = .head src.header.families.length
  params : r.block.params = [.ty]
  ctor : r.block.ctors = [("@class::ctor::" ++ src.name,ctorTy r.block.head fields)]
  first : r.block.first = src.header.objects.length
  installed : r.block ∈ r.header.data
  unpack : r.unpack = r.block.first + 2
  atoms : r.header.atoms = src.header.atoms
  families : r.header.families = src.header.families ++ [(src.name,[.ty])]
  goal : r.header.name = src.header.name ∧ r.header.target = src.header.target
  entries : r.header.objects =
    src.header.objects ++ r.block.ctors ++ [(r.block.name ++ "_case",r.block.caseType)] ++
      declarations src fields (accessors src r.unpack ++ helpers) dicts
  getters : r.methods =
    ((accessors src r.unpack).zipIdx (r.unpack+1)).map fun (m,i) => (i,m.2)
  helpersAt : r.helpers =
    (helpers.zipIdx (r.unpack+1+r.methods.length)).map fun (m,i) => (i,m.2)
  terms : r.instances =
    (dicts.zipIdx (r.unpack+1+r.methods.length+r.helpers.length)).map fun (m,i) => (m.1,i,m.2.2)

theorem lowered {src : Probe} {r : Registration}
    (ok : lower src = some r) :
    ∃ fields helpers dicts, Lowered src r fields helpers dicts := by
  simp only [lower,helperEntries_eq,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨fields,layout,d,built,start,prior,reg,installed,helpers,checked,dicts,terms,_,_,rfl⟩ := ok
  obtain ⟨name,head,ps,ctor,first⟩ := makeBlock_ok built
  have prev : start.objects.reverse = src.header.objects := by
    simp [prefixRegistry,guard,Option.bind_eq_some_iff] at prior
    exact prior.2
  have index : d.first = start.objects.length := by rw [first,←prev,List.length_reverse]
  obtain ⟨objects,mem⟩ := installed_block installed index
  refine ⟨fields,helpers,dicts,checked,layout,terms,name,head,ps,ctor,first,?_,?_,rfl,rfl,⟨rfl,rfl⟩,?_,rfl,?_,?_⟩
  · simpa only [assemble,(extend_ok _ _).2] using mem
  · exact congrArg (· + 2) first.symm
  · simp only [assemble,(extend_ok _ _).1,objects,prev]
  · simp only [assemble,List.length_map,List.length_zipIdx]
  · simp only [assemble,List.length_map,List.length_zipIdx]

-- Once the private unpacker exposes the tuple, the projection reduces
-- to the method in source order, even if that method returns a pair.
theorem project_bundle {values : List Raw} {payload field t : Raw} {i : Nat}
    {p : Eliminators.Prefix} (packed : bundle Raw.pair values = some payload)
    (slot : values[i]? = some field) (exposed : Eliminators.Forward p t payload) :
    Eliminators.Forward p (project values.length i t) field := by
  induction values using bundle.induct generalizing i payload t with
  | case1 => simp at slot
  | case2 x =>
    cases i with
    | zero =>
      simp [bundle] at packed
      simp at slot
      subst payload field
      simpa [project] using exposed
    | succ => simp at slot
  | case3 x y ys xs mid =>
    rename_i left right
    rw [bundle] at packed
    obtain ⟨a,ha,more⟩ := Option.bind_eq_some_iff.mp packed
    obtain ⟨b,hb,pair⟩ := Option.bind_eq_some_iff.mp more
    cases pair
    have size : 1 < xs.length := by simp [xs]
    rw [project,if_neg (Nat.not_le.mpr size)]
    change Eliminators.Forward p
      (if i < mid then project mid i (.proj true t)
       else project (xs.length-mid) (i-mid) (.proj false t)) field
    split
    · rename_i lt
      have member : (xs.take mid)[i]? = some field :=
        (List.getElem?_take_of_lt lt).trans slot
      have got := left ha member (.trans (.proj exposed) .left)
      rwa [List.length_take,Nat.min_eq_left (Nat.div_le_self ..)] at got
    · rename_i ge
      have member : (xs.drop mid)[i-mid]? = some field := by
        rw [List.getElem?_drop,Nat.add_sub_of_le (Nat.le_of_not_gt ge)]
        exact slot
      have got := right hb member (.trans (.proj exposed) .right)
      rwa [List.length_drop] at got

theorem accessor_iff {src : Probe} {slot : Nat} {e : Entry} :
    e ∈ accessors src slot ↔
    ∃ name ty i, src.methods[i]? = some (name,ty) ∧
      e = ((name,methodTy (.head src.header.families.length) ty),getter slot src.methods.length i) := by
  constructor
  · intro hit
    obtain ⟨⟨⟨name,ty⟩,i⟩,read,entry⟩ := List.mem_map.mp hit
    exact ⟨name,ty,i,List.mem_zipIdx_iff_getElem?.mp read,entry.symm⟩
  · rintro ⟨name,ty,i,read,rfl⟩
    exact List.mem_map.mpr ⟨((name,ty),i),List.mem_zipIdx_iff_getElem?.mpr read,rfl⟩

theorem dictionary_method {src : Probe} {inst : Instance} {key : Nat} {entry : Entry}
    {i : Nat} {m : String × Form} (decl : dictionary src inst = some (key,entry))
    (slot : src.methods[i]? = some m) :
    src.header.atoms[key]? = some inst.carrier ∧
    entry.1 = (instanceName src.name inst.carrier,
      Form.tyArg (.head src.header.families.length) (.atom key)) ∧
    ∃ f field payload, inst.fields[i]? = some f ∧
      fieldBody src.header key m f = some field ∧
      entry.2 = .app (.app (.atom (objectKey src.header.objects.length))
        (Form.atom key).dataRaw) payload ∧
      ∀ p : Eliminators.Prefix, Eliminators.Forward p (project src.methods.length i payload) field := by
  unfold dictionary at decl
  obtain ⟨k,hit,more⟩ := Option.bind_eq_some_iff.mp decl
  obtain ⟨_,valid,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨term,body,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have len : inst.fields.length = src.methods.length := by simpa [guard] using valid
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp slot
  have live : i < inst.fields.length := by rwa [len]
  have pair : (src.methods.zip inst.fields)[i]? = some (m,inst.fields[i]) :=
    List.getElem?_zip_eq_some.mpr ⟨slot,List.getElem?_eq_getElem live⟩
  obtain ⟨values,defs,more⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨payload,shape,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  obtain ⟨field,read,selected⟩ := mapped_slot defs pair
  refine ⟨?_,rfl,_,field,payload,List.getElem?_eq_getElem live,read,rfl,fun p => ?_⟩
  · obtain ⟨h,v,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    rw [List.getElem?_eq_getElem h,beq_iff_eq.mp v]
  · have size : values.length = src.methods.length := by
      rw [Case.width defs,List.length_zip,len,Nat.min_self]
    rw [← size]
    exact project_bundle shape selected .refl

-- Resolve the label in the provider's own scope before projecting the
-- dictionary built in the final data prefix. This also covers an instance
-- whose dictionary has no occurrence in the caller.
theorem dictionary_equation {src : Probe} {inst : Instance} {key : Nat} {entry : Entry}
    {prior members pre scope rhsIn budget decl left tail}
    {h tokens resolve qualify instances rest i method}
    (cls : readClass prior members pre scope rhsIn budget = some (decl,left,tail))
    (read : readInstances h decl tokens resolve qualify = some (instances,rest))
    (mem : inst ∈ instances) (ownerName : src.name = decl.name) (methods : src.methods = decl.methods)
    (slot : src.methods[i]? = some method) (built : dictionary src inst = some (key,entry)) :
    ∃ label blocks written rhs f field payload,
      decl.labels[i]? = some label ∧ method.1 = pre ++ label ∧
      instanceBlocks tokens = some (blocks,rest) ∧ written ∈ blocks ∧
      resolve written.owner = some src.name ∧ resolve written.carrier = some inst.carrier ∧
      written.rows.lookup label = some rhs ∧ qualify rhs = some f ∧ inst.fields[i]? = some f ∧
      src.header.atoms[key]? = some inst.carrier ∧
      entry.1 = (instanceName src.name inst.carrier,
        Form.tyArg (.head src.header.families.length) (.atom key)) ∧
      entry.2 = .app (.app (.atom (objectKey src.header.objects.length))
        (Form.atom key).dataRaw) payload ∧
      fieldBody src.header key method f = some field ∧
      (∀ p, Eliminators.Forward p (project decl.methods.length i payload) field) ∧
      ∀ body, f.caseBody = some body → Case.Correct src.header key method.2 f.args body field := by
  have names : (decl.labels.map (pre ++ ·))[i]? = some method.1 := by
    rw [← readClass_methods cls,← methods,List.getElem?_map,slot]
    rfl
  rw [List.getElem?_map] at names
  obtain ⟨label,name,full⟩ := Option.map_eq_some_iff.mp names
  obtain ⟨_,_,blocks,member,owner,carrier,_,rows⟩ := readInstances_fields read mem
  obtain ⟨_,_,lookup,qualified,position⟩ := rows i label name
  obtain ⟨same,head,_,_,_,pos,parsed,packed,reduce⟩ := dictionary_method built slot
  cases Option.some.inj (position.symm.trans pos)
  rw [← ownerName] at owner
  rw [methods] at reduce
  exact ⟨label,_,_,_,_,_,_,name,full.symm,blocks,member,owner,carrier,lookup,qualified,position,
    same,head,packed,parsed,reduce,fun _ => fieldBody_case parsed⟩

#print axioms lowered
#print axioms accessor_iff
#print axioms project_bundle
#print axioms dictionary_method
#print axioms fieldBody_case
#print axioms dictionary_equation

-- Replaying the data prefix cannot move any constructor slot. The
-- original ordered blocks fit in the resulting table, leaving no gaps.
private theorem replay_data {ds : List DataBlock} {start stop : Registry} {lower : Nat}
    (built : ds.foldlM Registry.install start = some stop)
    (ordered : ds.Pairwise Before) (beginning : start.objects.length ≤ lower)
    (extent : lower ≤ stop.objects.length)
    (inside : ∀ d ∈ ds, lower ≤ d.first ∧ d.caseSlot < stop.objects.length) :
    start.objects.length = lower ∧ stop.blocks.reverse = start.blocks.reverse ++ ds := by
  induction ds generalizing start lower with
  | nil =>
    simp at built
    subst stop
    exact ⟨Nat.le_antisymm beginning extent,by simp⟩
  | cons d ds ih =>
    rw [List.foldlM_cons] at built
    obtain ⟨mid,step,tail⟩ := Option.bind_eq_some_iff.mp built
    have moved : mid.objects.length = start.objects.length + d.ctors.length + 1 ∧
        mid.blocks = { d with first := start.objects.length } :: start.blocks := by
      dsimp only [Registry.install] at step
      split at step
      · cases step
        simp [Nat.add_comm]
      contradiction
    obtain ⟨first,endAt⟩ := inside d List.mem_cons_self
    obtain ⟨later,rest⟩ := List.pairwise_cons.mp ordered
    obtain ⟨same,blocks⟩ := ih tail rest
      (show mid.objects.length ≤ d.caseSlot+1 by unfold DataBlock.caseSlot; omega)
      endAt (fun e hit => ⟨(later e hit).1,(inside e (List.mem_cons_of_mem d hit)).2⟩)
    unfold DataBlock.caseSlot at same
    refine ⟨by omega,?_⟩
    rw [blocks,moved.2,show start.objects.length = d.first by omega]
    simp

theorem registered_data {src : Probe} {r : Registration} (ok : lower src = some r) :
    r.header.data = src.header.data ++ [r.block] := by
  simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨fields,_,d,built,start,prior,reg,installed,_,_,_,_,_,_,rfl⟩ := ok
  simp [prefixRegistry,guard,Option.bind_eq_some_iff] at prior
  have size : start.objects.length = src.header.objects.length :=
    (List.length_reverse ..).symm.trans (congrArg List.length prior.2)
  have same := replay_data prior.1 src.header.history.order (lower := 0) (by decide)
    (Nat.zero_le _) (fun b mem => ⟨Nat.zero_le _,by
      rw [size]
      exact (List.getElem?_eq_some_iff.mp (src.header.history.slots b mem).caseAt).choose⟩)
  obtain ⟨_,_,_,_,first⟩ := makeBlock_ok built
  have blocks : reg.blocks = d :: start.blocks := by
    dsimp only [Registry.install] at installed
    split at installed
    · cases installed
      rw [← size] at first
      simp [← first]
    contradiction
  simp [assemble,(extend_ok _ _).2,blocks,same.2,Registry.empty]

#print axioms registered_data

-- Both source forms restore exactly the same two hidden lambdas.
-- The occurrence of step under x uses the same carrier and dictionary.
#guard Id.run do
  let lowerHelper := fun text => do
    let p ← read ("%data flag : type where on : flag\n" ++
      "%class action a where step : a -o a\n" ++ text ++
      "\n%instance action flag where step x = x\n%synth use : flag -o flag\n")
    let r ← lower p
    let [(method,_)] := r.methods | failure
    let [(_,body)] := r.helpers | failure
    let call := Raw.app (.app (.atom (objectKey method)) (.var 2)) (.var 1)
    guard (body = Raw.lam (.lam (.lam (.app call (.app call (.var 0))))))
    return body
  let short := "twice : [action A]. A ⊸ A\ntwice x = step (step x)"
  let marked := "twice : Π[action A]. A ⊸ A = λx => step (step x)"
  let explicit := "twice : Π {0 a : type}, [action a]. a -o a = λa x => step (step x)"
  let good := lowerHelper short
  return good.isSome && good == lowerHelper explicit && good == lowerHelper marked &&
    (lowerHelper "twice : [action A, action A]. A -o A = x => step (step x)").isNone &&
    (lowerHelper "twice : action A => A -o A = x => step (step x)").isNone &&
    (lowerHelper "twice : {0 a : type, w d : action a}. a -o a = a d x => step (step x)").isNone &&
    (lowerHelper "twice : {0 a : type}. {d : action a}. a -o a = a d x => step (step x)").isNone

end No.EventText.Classes
