import ClassSource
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

private def makeBlock (src : Probe) (fields : Form) : Option DataBlock := do
  let head := Form.head src.header.families.length
  let ctor := ctorTy head fields
  match ok : simpleCase head [.ty] [ctor] with
  | none => failure
  | some t =>
    return {
      name := "@class::elim::" ++ src.name, head, params := [.ty],
      ctors := [("@class::ctor::" ++ src.name,ctor)], caseType := t, checked := ok,
      first := src.header.objects.length }

-- Restore the data registry before adjoining the class. A source
-- object outside the data blocks cannot disappear from the prefix.
private def prefixRegistry (h : Header) : Option Registry := do
  let r ← h.data.foldlM Registry.install Registry.empty
  guard (r.objects.reverse = h.objects)
  return r

-- Resolve references in the ordinary source prefix. As in a closed
-- definition, the method signature determines the visibility of local
-- operands. The new slot is used only for its expected type.
def fieldBody (names : List String) (types : Array Form)
    (method : String × Form) (f : Field) : Option Raw :=
  let tokens := if f.args.isEmpty then f.body else f.args ++ "=>" :: f.body
  DefinitionChain.readBody names (types.push method.2) ⟨types.size,method.1,tokens⟩

def instanceBody (src : Probe) (carrier : Nat) (fields : List Field) : Option Raw := do
  let names := src.header.objects.map Prod.fst
  let types := (src.header.objects.map Prod.snd).toArray
  let values ← (src.methods.zip fields).mapM fun (m,f) => fieldBody names types m f
  let payload ← bundle Raw.pair values
  let ctor := Raw.atom (objectKey src.header.objects.length)
  return .app (.app ctor (Form.atom carrier).dataRaw) payload

abbrev Entry := (String × Form) × Raw

-- All slots are determined by the source. An unused helper can still
-- depend on a method that has no row in the caller's graph.
def accessors (src : Probe) (unpack : Nat) : List Entry :=
  let head := Form.head src.header.families.length
  src.methods.zipIdx.map fun ((name,ty),i) =>
    ((name,methodTy head ty),getter unpack src.methods.length i)

-- The expected result must determine the carrier, even after supplying
-- any number of visible arguments. A use solely in the domain is not
-- enough. Track the carrier through the ordinary, mixed telescope.
private def mentions (n : Nat) : Form → Bool
  | .bound i => i == n
  | .arr _ _ a b => mentions n a || mentions (n+1) b
  | .both a b => mentions n a || mentions n b
  | _ => false

private def rigid (n : Nat) : Form → Bool
  | .arr _ _ _ b => rigid (n+1) b
  | t => mentions n t

-- Resolve an ordinary argument before a method with the same spelling.
-- The two hidden binders stay in the lexical telescope but cannot be
-- supplied directly as operands. Only prior constrained globals are
-- available through the unique local dictionary.
private def resolve (args : List String) (scope : Std.HashMap String (Form × Nat))
    (first : Nat) (x : String) : Option Raw := do
  let depth := args.length - 2
  if let some i := args.idxOf? x then
    guard (i < depth)
    return .var i
  let (ty,i) ← scope[x]?
  guard (ordinary ty && rigid 0 ty)
  return .app (.app (.atom (objectKey (first+i))) (.var (depth+1))) (.var depth)

def helperEntry (src : Probe) (unpack : Nat) (p : Helper × Nat) : Option Entry := do
  let prior := (src.helpers.take p.2).map fun h => (h.name,h.result)
  let args := p.1.rhs.args
  let scope := Std.HashMap.ofList ((src.methods ++ prior).zipIdx.map fun ((x,ty),i) => (x,ty,i))
  let call := resolve args.reverse scope (unpack+1)
  let (body,depth,[]) ← SourceOverlay.readApplication call (fun _ => false) [] p.1.rhs.body | failure
  guard (depth + args.length ≤ 256)
  let ty := methodTy (.head src.header.families.length) p.1.result
  return ((p.1.name,ty),args.foldr (fun _ t => .lam t) body)

def dictionary (src : Probe) (inst : Instance) : Option (Nat × Entry) := do
  let carrier ← src.header.atoms.idxOf? inst.carrier
  guard (inst.fields.length = src.methods.length)
  let term ← instanceBody src carrier inst.fields
  let ty := Form.tyArg (.head src.header.families.length) (.atom carrier)
  return (carrier,(instanceName src.name inst.carrier,ty),term)

private def extend (r : Registry) (os : Objects) :=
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
  let helpers ← src.helpers.zipIdx.mapM (helperEntry src (src.header.objects.length+2))
  let dicts ← src.instances.mapM (dictionary src)
  guard (!dicts.isEmpty)
  return assemble src r d fields helpers dicts

private theorem makeBlock_ok {src : Probe} {fields : Form} {d : DataBlock}
    (built : makeBlock src fields = some d) :
    d.name = "@class::elim::" ++ src.name ∧
    d.head = .head src.header.families.length ∧ d.params = [.ty] ∧
    d.ctors = [("@class::ctor::" ++ src.name,ctorTy d.head fields)] ∧
    d.first = src.header.objects.length := by
  dsimp only [makeBlock] at built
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
  simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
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

private theorem width {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,tail,rfl⟩ := ok
    exact congrArg Nat.succ (ih tail)

theorem dictionary_method {src : Probe} {inst : Instance} {key : Nat} {entry : Entry}
    {i : Nat} {m : String × Form} (decl : dictionary src inst = some (key,entry))
    (slot : src.methods[i]? = some m) :
    src.header.atoms[key]? = some inst.carrier ∧
    entry.1 = (instanceName src.name inst.carrier,
      Form.tyArg (.head src.header.families.length) (.atom key)) ∧
    ∃ f field payload, inst.fields[i]? = some f ∧
      fieldBody (src.header.objects.map Prod.fst) (src.header.objects.map Prod.snd).toArray m f =
        some field ∧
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
      rw [width defs,List.length_zip,len,Nat.min_self]
    rw [← size]
    exact project_bundle shape selected .refl

#print axioms lowered
#print axioms accessor_iff
#print axioms project_bundle
#print axioms dictionary_method
end No.EventText.Classes
