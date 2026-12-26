import CoreText
import EventText

/- Decode a full LF graph for a subject-indexed predicate. An application
   keeps every operand, even when it is erased in the LF product.
   Raw forgets binder visibility, so compare its preorder separately. -/
namespace No.EventText.Subject
open Eliminators
open Explicit (Raw Entry)

instance : Coe SubjectHeader Header := ⟨SubjectHeader.toHeader⟩

def visibility : Form → List String
  | .all hidden b => (if hidden then "implicit" else "pi") :: visibility b
  | .allMotive hidden n b => (if hidden then "implicit" else "pi") ::
      (List.replicate n "arrow" ++ visibility b)
  | .implicitNat b => "implicit" :: visibility b
  | .arr named _ a b => (if named then "pi" else "arrow") :: (visibility a ++ visibility b)
  | .both a b | .tyArg a b => visibility a ++ visibility b
  | .natArg a _ | .neg a => visibility a
  | _ => []

-- Field positions count only the outer products. The graph also
-- records any products inside their domains, in preorder.
private abbrev Binder := String × List String

private def layout : Form → List Binder × List String
  | .all hidden b =>
    let (rows,tail) := layout b
    (((if hidden then "implicit" else "pi"),[]) :: rows,tail)
  | .allMotive hidden n b =>
    let (rows,tail) := layout b
    (((if hidden then "implicit" else "pi"),List.replicate n "arrow") :: rows,tail)
  | .implicitNat b =>
    let (rows,tail) := layout b
    (("implicit",[]) :: rows,tail)
  | .arr named _ a b =>
    let (rows,tail) := layout b
    (((if named then "pi" else "arrow"),visibility a) :: rows,tail)
  | t => ([],visibility t)

private def flatten (rows : List Binder) := rows.flatMap fun b => b.1 :: b.2

def objectFields (h : SubjectHeader) (slot : Nat) (f : Form) :=
  (layout f).1.zipIdx.map fun (b,i) =>
    if i ∈ h.implicitAt slot then ("implicit",b.2) else b

def objectTags (h : SubjectHeader) (slot : Nat) (f : Form) :=
  flatten (objectFields h slot f) ++ (layout f).2

theorem ordinary_tags {h : SubjectHeader} {slot} (clear : h.implicitAt slot = []) (f : Form) :
    objectTags h slot f = visibility f := by
  have same : objectFields h slot f = (layout f).1 := by
    simp [objectFields,clear,List.zipIdx_map_fst]
  rw [objectTags,same]
  clear same
  unfold flatten
  induction f <;> simp_all [layout,visibility]

private theorem positions_count (f : Form) :
    (layout f).1.length = (telescope f.dataRaw).1.length := by
  induction f <;> simp_all [layout,telescope,Form.dataRaw]
  case motive i xs => rw [telescope_apps (h:=.var i) rfl]; rfl
  case atom n => cases n <;> rfl

theorem hidden_tag {h : SubjectHeader} {slot i}
    (mark : i ∈ h.implicitAt slot) :
    ∃ name f tags, h.objects[slot]? = some (name,f) ∧
      (objectFields h slot f)[i]? = some ("implicit",tags) := by
  obtain ⟨_,_,_,name,f,_,_,_,_,slotAt,atField,_⟩ := SubjectHeader.at_slot mark
  have bound : i < (layout f).1.length := by
    rw [positions_count]
    exact (List.getElem?_eq_some_iff.mp atField).choose
  refine ⟨name,f,((layout f).1[i]).2,slotAt,?_⟩
  simp only [objectFields,List.getElem?_map,List.getElem?_zipIdx,
    List.getElem?_eq_getElem bound,Option.map_some,Nat.zero_add,if_pos mark]

-- The graph flattens the product tree. For a fixed declaration no
-- change of field visibility can disappear in a nested domain.
theorem same_fields {h h' : SubjectHeader} {slot slot' f}
    (same : objectTags h slot f = objectTags h' slot' f) :
    objectFields h slot f = objectFields h' slot' f := by
  have decode {xs ys : List Binder} (matching : xs.map Prod.snd = ys.map Prod.snd)
      (tags : flatten xs = flatten ys) : xs = ys := by
    induction xs generalizing ys with
    | nil => simpa using matching
    | cons x xs ih =>
      rcases x with ⟨a,u⟩
      cases ys with
      | nil => contradiction
      | cons y ys =>
        rcases y with ⟨b,v⟩
        obtain ⟨rfl,rest⟩ := List.cons.inj matching
        obtain ⟨rfl,tail⟩ := List.cons.inj tags
        rw [ih rest (List.append_cancel_left tail)]
  apply decode _ (List.append_cancel_right same)
  simp only [objectFields,List.map_map]
  apply List.map_congr_left
  intro entry _
  rcases entry with ⟨v,i⟩
  simp only [Function.comp_apply]
  split <;> split <;> rfl

#print axioms same_fields
#print axioms ordinary_tags
#print axioms hidden_tag

structure Global where
  name : String
  key : Nat
  ty : Raw
  binders : List String
  deriving DecidableEq

def predicateKey (h : Header) := 3*h.families.length + 1

def methodKey (h : Header) (i : Nat) := objectKey (h.objects.length+i)

def operatorKey (h : Header) (extra : List Global) (d : DataBlock) (m : Rule) :=
  if m = .simple then objectKey d.caseSlot
  else methodKey h (extra.length - 1 + (h.projections.map Prod.fst).idxOf (d.operatorName m))

structure Symbol where
  head : Raw
  ty : Raw
  binders : List String
  deriving DecidableEq

structure Declaration where
  address : Nat
  name : String
  atTy : Nat
  symbol : Symbol
  info : List String

structure Graph where
  name : String
  goal : Raw
  binders : List String
  term : Raw
  termBinders : List String
  declarations : List Declaration

def Graph.uses (g : Graph) := g.declarations.map Declaration.name

def Global.symbol (g : Global) : Symbol := ⟨.atom g.key,g.ty,g.binders⟩

private def kind : List Parameter → Raw
  | [] => .universe
  | .nat::ps => .pi .many .nat (kind ps)
  | .ty::ps => .pi .zero .universe (kind ps)

def insert (table : Std.HashMap String Symbol) (name : String) (s : Symbol) :
    Option (Std.HashMap String Symbol) := do
  guard (!table.contains name)
  return table.insert name s

-- The dependent product is the full generated one. Its first binder
-- names the motive, whose own natural binders are named and whose
-- subject is anonymous. The remaining products keep exactly the
-- visibility computed by the ordinary projection checker.
def generatedSymbol (d : DataBlock) (m : Rule) (slot : Nat) : Option Symbol := do
  let .allMotive false n body ← d.projected m | failure
  return ⟨.atom slot,generated d.family m,
    "pi" :: (List.replicate n "pi" ++ "arrow" :: visibility body)⟩

theorem generated_exact {d m k symbol} (ok : generatedSymbol d m k = some symbol) :
    symbol.head = .atom k ∧ symbol.ty = generated d.family m ∧
      ∃ n b, d.projected m = some (.allMotive false n b) ∧
        symbol.binders = "pi" :: (List.replicate n "pi" ++ "arrow" :: visibility b) := by
  obtain ⟨f,found,done⟩ := Option.bind_eq_some_iff.mp ok
  split at done <;> try contradiction
  obtain rfl := Option.some.inj done
  exact ⟨rfl,rfl,_,_,found,rfl⟩

private abbrev Table := Std.HashMap String Symbol

def types (h : Header) : Option Table := do
  let mut table := ∅
  let arith := Raw.pi .one .nat (.pi .one .nat .nat)
  table ← insert table "add" ⟨.add,arith,["arrow","arrow"]⟩
  table ← insert table "mul" ⟨.mul,arith,["arrow","arrow"]⟩
  for (name,i) in h.atoms.zipIdx do
    table ← insert table name ⟨(Form.atom i).dataRaw,.universe,[]⟩
  for ((name,ps),i) in h.families.zipIdx do
    table ← insert table name ⟨.atom (3*i+1),kind ps,List.replicate ps.length "arrow"⟩
  return table

private def entries (h : SubjectHeader) (extra : List Global) :=
  (h.objects.zipIdx.map fun ((name,f),i) =>
    (name,Symbol.mk (.atom (objectKey i)) f.dataRaw (objectTags h i f))) ++
  extra.map fun e => (e.name,e.symbol)

private def install (t : Table) (entry : String × Symbol) :=
  insert t entry.1 entry.2

private def base (h : SubjectHeader) (extra : List Global) : Option Table := do
  let t ← types h
  let metadata := h.metadata
  for (x,i) in extra.zipIdx do
    guard (LFSyntax.constantName x.name && !metadata.contains x.name)
    guard (x.key = if i = 0 then predicateKey h else methodKey h (i-1))
  (entries h extra).foldlM install t

-- Reserve the names even when a product is too large to project.
-- Only successfully generated products advance the operator slot.
private def register (h : Header) (d : DataBlock) (state : Table × Nat) (m : Rule) :
    Option (Table × Nat) := do
  let name := d.operatorName m
  guard (name ∉ state.1)
  match generatedSymbol d m (methodKey h state.2) with
  | none => return state
  | some sym => return (state.1.insert name sym,state.2+1)

def dictionary (h : SubjectHeader) (extra : List Global) : Option (Std.HashMap String Symbol) := do
  let table ← base h extra
  let (result,_) ← h.data.foldlM (fun acc d => indexedModes.foldlM (register h d) acc)
    (table, extra.length - 1)
  return result

private theorem present_iff (d : DataBlock) (m k) :
    (generatedSymbol d m k).isSome = (d.projected m).isSome := by
  cases hit : d.projected m with
  | none => simp [generatedSymbol,hit]
  | some t =>
    obtain ⟨_,a,as,_,rfl⟩ := d.projected_shape hit
    simp [generatedSymbol,hit,projectedCase]

private theorem register_ok {h d m a b} (hit : register h d a m = some b) :
    b.2 = a.2 + (d.projected m).isSome.toNat ∧
    b.1[d.operatorName m]? = generatedSymbol d m (methodKey h a.2) ∧
    ∀ name, d.operatorName m ≠ name → b.1[name]? = a.1[name]? := by
  unfold register at hit
  obtain ⟨_,clear,hit⟩ := Option.bind_eq_some_iff.mp hit
  rw [← present_iff d m (methodKey h a.2)]
  split at hit
  · rename_i miss
    obtain rfl := Option.some.inj hit
    have absent : d.operatorName m ∉ a.1 := by simpa [guard] using clear
    simp [miss,Std.HashMap.getElem?_eq_none absent]
  · rename_i sym found
    obtain rfl := Option.some.inj hit
    simp [found,Std.HashMap.getElem?_insert]
    intro n ne
    simp [ne]

-- Later insertions cannot replace the declaration at an earlier
-- name, including when the generated projections are appended.
private theorem keep {α σ} (P : σ → Prop) {f : σ → α → Option σ}
    (next : ∀ {s x t}, P s → f s x = some t → P t)
    {s t : σ} {xs : List α} (first : P s) (done : xs.foldlM f s = some t) : P t := by
  induction xs generalizing s with
  | nil => cases done; exact first
  | cons x xs ih =>
    obtain ⟨_,change,rest⟩ := Option.bind_eq_some_iff.mp done
    exact ih (next first change) rest

private theorem inserted {t u entry} (ok : install t entry = some u) :
    u[entry.1]? = some entry.2 ∧ ∀ (name : String) (sym : Symbol), t[name]? = some sym → u[name]? = some sym := by
  simp [install,insert,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨fresh,rfl⟩ := ok
  simp [Std.HashMap.getElem?_insert]
  intro name sym hit
  have ne : entry.1 ≠ name := by
    rintro rfl
    rw [Std.HashMap.getElem?_eq_none fresh] at hit
    contradiction
  simp [ne,hit]

private theorem registered_object {h extra table} {slot : Nat} {name : String} {f : Form}
    (ok : dictionary h extra = some table) (field : h.objects[slot]? = some (name,f)) :
    table[name]? = some ⟨.atom (objectKey slot),f.dataRaw,objectTags h slot f⟩ := by
  obtain ⟨t,first,more⟩ := Option.bind_eq_some_iff.mp ok
  let expected : Symbol := ⟨.atom (objectKey slot),f.dataRaw,objectTags h slot f⟩
  have listed : (name,expected) ∈ entries h extra := by
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨((name,f),slot),List.mem_of_getElem? (i:=slot) ?_,rfl⟩
    simp [List.getElem?_zipIdx,field]
  have beginAt : t[name]? = some expected := by
    obtain ⟨start,_,tail⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨_,_,all⟩ := Option.bind_eq_some_iff.mp tail
    change (entries h extra).foldlM install start = some t at all
    obtain ⟨xs,ys,eq⟩ := List.append_of_mem listed
    rw [eq,List.foldlM_append] at all
    obtain ⟨_,_,after⟩ := Option.bind_eq_some_iff.mp all
    obtain ⟨_,found,rest⟩ := Option.bind_eq_some_iff.mp after
    exact keep (fun u : Table => u[name]? = some expected)
      (fun haveIt add => (inserted add).2 _ _ haveIt) (inserted found).1 rest
  obtain ⟨⟨out,k⟩,folded,post⟩ := Option.bind_eq_some_iff.mp more
  obtain rfl := Option.some.inj post
  apply keep (fun r : Table × Nat => r.1[name]? = some expected) _ beginAt folded
  intro state d next atName step
  apply keep (fun r : Table × Nat => r.1[name]? = some expected) _ atName step
  intro before mode after hit tracked
  have fresh : d.operatorName mode ≠ name := by
    obtain ⟨_,clear,_⟩ := Option.bind_eq_some_iff.mp tracked
    have ok : d.operatorName mode ∉ before.1 := by simpa [guard] using clear
    rintro same
    rw [same] at ok
    rw [Std.HashMap.getElem?_eq_none ok] at hit
    contradiction
  exact ((register_ok tracked).2.2 name fresh).trans hit

private theorem mode_order (d : DataBlock) :
    d.operatorName .induction ≠ d.operatorName .dependent := by
  intro eq
  have size := congrArg String.length eq
  simp [DataBlock.operatorName,operatorSuffix] at size
  exact (by decide : "_ind".length ≠ "_caseDep".length) size

private theorem positions {h : Header} {d : DataBlock} (only : h.data = [d]) :
    h.projections = indexedModes.filterMap
      (fun m => (d.projected m).map (fun t => (d.operatorName m,t))) := by
  unfold Header.projections
  change List.filterMap _ (h.data.flatMap fun x => indexedModes.map (x,·)) = _
  rw [only]
  rfl

theorem operator_exact {h d m extra table sym} (env : dictionary h extra = some table)
    (only : h.data = [d]) (dep : m = .dependent ∨ m = .induction)
    (found : table[d.operatorName m]? = some sym) :
    generatedSymbol d m (operatorKey h extra d m) = some sym := by
  simp only [dictionary,only,indexedModes,List.foldlM_cons,List.foldlM_nil,bind_pure,
    Option.bind_eq_bind,Option.bind_eq_some_iff] at env
  obtain ⟨initial,_,last,⟨mid,first,second⟩,done⟩ := env
  obtain rfl := Option.some.inj done
  obtain ⟨advance,here,_⟩ := register_ok first
  obtain ⟨_,there,prior⟩ := register_ok second
  rcases dep with rfl | rfl
  · rw [prior _ (mode_order d),here] at found
    obtain ⟨_,_,n,t,yes,_⟩ := generated_exact found
    simpa [operatorKey,positions only,indexedModes,yes,List.idxOf_cons] using found
  · rw [there,advance] at found
    obtain ⟨_,_,n,t,yes,_⟩ := generated_exact found
    cases other : d.projected .dependent <;>
      simpa [operatorKey,positions only,indexedModes,yes,other,List.idxOf_cons,
        beq_eq_false_iff_ne.mpr (Ne.symm (mode_order d))] using found

#print axioms operator_exact

def split (text : String) : Option (List String × List String) := do
  let footer :: rest := (← tableBody "NO-LF-1" text 262144).reverse | failure
  return (rest.reverse,footer.splitOn " ")

-- Each syntax node carries a difference list of product tags.
-- A shared global is a leaf here, its type is checked separately.
abbrev Tags := List String → List String

def ordinary (nodes : Array Entry) (tags : Array Tags) (fields : List String) :
    Option (Entry × Tags × List Nat) := do
  let (fs,edges,pre) ← match fields with
    | ["type"] => pure (fields,[],[])
    | ["var",x] => do
      let _ ← number x
      pure (fields,[],[])
    | ["num",x] => do
      guard (x.length ≤ 78)
      let n ← x.toNat?
      guard (x = toString n ∧ n < 2^256)
      pure (fields,[],[])
    | ["lam",x] | ["not",x] | ["fst",x] | ["snd",x] | ["inl",x] | ["inr",x] =>
      pure (fields,[x],[])
    | ["app",x,y] | ["with",x,y] | ["pair",x,y] => pure (fields,[x,y],[])
    | ["cases",x,y,z] => pure (fields,[x,y,z],[])
    | [op,q,x,y] => do
      guard (op == "pi" || op == "implicit" || op == "arrow")
      pure (["pi",q,x,y],[x,y],[op])
    | _ => failure
  let refs ← edges.mapM number
  let children ← refs.mapM (fun i => tags[i]?)
  let binder := fun xs => pre ++ children.foldr (fun f ys => f ys) xs
  return (← Explicit.node nodes [] (fun _ _ => none) fs,binder,refs)

structure State where
  seen : Std.HashSet String := ∅
  labels : Std.HashSet String := ∅
  nodes : Array Entry := #[]
  tags : Array Tags := #[]
  order : Array Visit := #[]
  decls : List Declaration := []

def State.inspect (s : State) (i : Nat) : Option (Raw × List String) := do
  return ((← s.nodes[i]?).raw,(← s.tags[i]?) [])

-- Declaration and ordinary rows share one postorder table. A global
-- stays a leaf in the expanded syntax. A definition also depends on
-- the earlier address of its body.
def State.declare (s : State) (table : Std.HashMap String Symbol)
    (text name : String) (j : Nat) (info : List String) (extra : List Nat) : Option State := do
  guard (!s.labels.contains name)
  let symbol ← table[name]?
  guard (j < s.nodes.size ∧ s.inspect j = some (symbol.ty,symbol.binders))
  let d : Declaration := ⟨s.nodes.size,name,j,symbol,info⟩
  return ⟨s.seen.insert text,s.labels.insert name,s.nodes.push ⟨symbol.head,1,1⟩,s.tags.push id,
    s.order.push ⟨(j+1)::extra,true⟩,d::s.decls⟩

def State.syntaxRow (s : State) (text : String) (fields : List String) : Option State := do
  let (node,tag,refs) ← ordinary s.nodes s.tags fields
  guard (node.size ≤ 32768 ∧ node.depth ≤ 256)
  return ⟨s.seen.insert text,s.labels,s.nodes.push node,s.tags.push tag,
    s.order.push ⟨refs.map (·+1),true⟩,s.decls⟩

private def line (metadata : Std.HashMap String (List String)) (table : Table) (s : State) (text : String) : Option State := do
  guard (!s.seen.contains text)
  let fields := text.splitOn " "
  match fields with
  | "const" :: name :: x :: info =>
    let j ← number x
    guard (info = metadata.getD name [] ∧
      text = String.intercalate " " (["const",name,toString j] ++ info))
    s.declare table text name j info []
  | _ => s.syntaxRow text fields

private def scan (h : Header) (table : Table) (rows : List String) :=
  rows.foldlM (line h.metadata table) {}

/-- The type at an earlier address, decoding only the given graph prefix. -/
def typeBefore (h : SubjectHeader) (extra : List Global) (rows : List String) (i : Nat) :
    Option (Raw × List String) := do
  let table ← dictionary h extra
  let s ← scan h table rows
  s.inspect i

-- The declaration row is bound to its lexical name, earlier type
-- address, source symbol and full constructor or eliminator metadata.
structure Declared (h : SubjectHeader) (extra : List Global) (rows : List String)
    (d : Declaration) : Prop where
  present : rows[d.address]? =
    some (String.intercalate " " (["const",d.name,toString d.atTy] ++ d.info))
  earlier : d.atTy < d.address
  suffix : d.info = h.metadata.getD d.name []
  exactType : typeBefore h extra (rows.take d.address) d.atTy = some (d.symbol.ty,d.symbol.binders)
  registered : ∃ table, dictionary h extra = some table ∧ table[d.name]? = some d.symbol

theorem Declared.object {h extra rows row slot f} (ok : Declared h extra rows row)
    (field : h.objects[slot]? = some (row.name,f)) :
    row.symbol.head = .atom (objectKey slot) ∧
      typeBefore h extra (rows.take row.address) row.atTy = some (f.dataRaw,objectTags h slot f) := by
  obtain ⟨_,table,found⟩ := ok.registered
  have sym := Option.some.inj (found.symm.trans (registered_object table field))
  rw [sym,ok.exactType,sym]
  exact ⟨rfl,rfl⟩

#print axioms Declared.object

-- A successful lookup at an original object key cannot have come from
-- a primitive, an extra method, or a generated operator.
private def AtSlot (slot : Nat) (f : Form) (t : Table) :=
  ∀ (name : String) (sym : Symbol), t[name]? = some sym →
    sym.head = .atom (objectKey slot) → sym.ty = f.dataRaw

private theorem AtSlot.extend {t u slot f name sym}
    (prior : AtSlot slot f t) (put : insert t name sym = some u)
    (own : sym.head = .atom (objectKey slot) → sym.ty = f.dataRaw) : AtSlot slot f u := by
  simp [insert,guard,Option.bind_eq_some_iff] at put
  obtain ⟨_,rfl⟩ := put
  intro k s hit
  by_cases eq : name = k
  · simp [eq] at hit
    subst s
    exact own
  · exact prior k s (by simpa [Std.HashMap.getElem?_insert,eq] using hit)

private theorem types_slot {h : Header} {table} (hit : types h = some table) (slot f) :
    AtSlot slot f table := by
  simp only [types,List.forIn_eq_foldlM,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,plus,_,times,_,atoms,_,families,final⟩ := hit
  cases final
  have init := AtSlot.extend (slot:=slot) (f:=f) (by simp [AtSlot]) plus (by simp)
  have start := init.extend times (by simp)
  obtain ⟨s,last,rfl⟩ := Option.map_eq_some_iff.mp families
  obtain ⟨v,first,rfl⟩ := Option.map_eq_some_iff.mp atoms
  refine keep (fun step : ForInStep Table => AtSlot slot f step.value) ?_ ?_ last
  · intro state pair after before step
    cases state with
    | done t => cases step; exact before
    | yield t =>
      obtain ⟨_,ins,out⟩ := Option.bind_eq_some_iff.mp step
      cases out
      exact AtSlot.extend before ins (by simp [objectKey]; omega)
  · refine keep (fun step : ForInStep Table => AtSlot slot f step.value) ?_ (t:=v) (s:=.yield _) start first
    intro state pair after before step
    cases state with
    | done t => cases step; exact before
    | yield t =>
      obtain ⟨_,ins,out⟩ := Option.bind_eq_some_iff.mp step
      cases out
      apply AtSlot.extend before ins
      cases pair.2 <;> simp [Form.dataRaw,objectKey] <;> omega

private theorem install_slot {h extra table} {slot name f}
    (field : h.objects[slot]? = some (name,f)) (hit : base h extra = some table) :
    AtSlot slot f table := by
  have bound := (List.getElem?_eq_some_iff.mp field).choose
  obtain ⟨t,types,tail⟩ := Option.bind_eq_some_iff.mp hit
  simp only [List.forIn_eq_foldlM,Option.bind_eq_bind,Option.bind_eq_some_iff] at tail
  obtain ⟨_,keys,rest⟩ := tail
  have separate : ∀ e ∈ extra, e.key ≠ objectKey slot := by
    obtain ⟨a,walk,_⟩ := Option.map_eq_some_iff.mp keys
    suffices ∀ r ∈ extra.zipIdx, r.1.key ≠ objectKey slot by
      intro e mem
      obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
      exact this (e,i) (List.mem_of_getElem? (i:=i) (by simp [List.getElem?_zipIdx,get]))
    clear rest keys
    generalize extra.zipIdx = xs at *
    induction xs with
    | nil => simp
    | cons e xs ih =>
      obtain ⟨_,step,tail⟩ := Option.bind_eq_some_iff.mp walk
      simp [guard,Option.bind_eq_some_iff] at step
      obtain ⟨_,key,rfl⟩ := step
      refine List.forall_mem_cons.mpr ⟨?_,ih tail⟩
      rw [key]
      split <;> simp [predicateKey,methodKey,objectKey] <;> omega
  have keys : ∀ e ∈ entries h extra,
      e.2.head = .atom (objectKey slot) → e.2.ty = f.dataRaw := by
    intro e mem same
    rcases List.mem_append.mp mem with a|b
    · obtain ⟨⟨⟨n,x⟩,i⟩,seen,rfl⟩ := List.mem_map.mp a
      have eq : i = slot := by simp [objectKey] at same; omega
      subst i
      obtain ⟨_,_,atSlot⟩ := List.mem_zipIdx seen
      rw [List.getElem?_eq_getElem bound] at field
      simp only [Nat.sub_zero] at atSlot
      rw [←atSlot] at field
      exact congrArg Form.dataRaw (Prod.mk.inj (Option.some.inj field)).2
    · obtain ⟨g,present,rfl⟩ := List.mem_map.mp b
      exact False.elim (separate _ present (Raw.atom.inj same))
  have initial := types_slot types slot f
  generalize entries h extra = es at rest keys
  clear types
  induction es generalizing t with
  | nil => cases rest; exact initial
  | cons e es ih =>
    obtain ⟨_,put,next⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp keys
    exact ih _ (initial.extend put first) next more

theorem Declared.at_object_key {h extra rows row slot name f}
    (ok : Declared h extra rows row) (source : h.objects[slot]? = some (name,f))
    (key : row.symbol.head = .atom (objectKey slot)) : row.symbol.ty = f.dataRaw := by
  obtain ⟨_,registered,lookup⟩ := ok.registered
  obtain ⟨t,first,more⟩ := Option.bind_eq_some_iff.mp registered
  obtain ⟨⟨out,k⟩,folded,post⟩ := Option.bind_eq_some_iff.mp more
  obtain rfl := Option.some.inj post
  have initial := install_slot source first
  suffices good : AtSlot slot f out from good _ _ lookup key
  refine keep (fun r : Table × Nat => AtSlot slot f r.1) (t:=(out,k)) ?_ ?_ folded
  · intro state d next before step
    refine keep (fun r : Table × Nat => AtSlot slot f r.1) (t:=next) ?_ ?_ step
    · intro s mode after prior reg n sym hit head
      by_cases eq : d.operatorName mode = n
      · subst n
        rw [(register_ok reg).2.1] at hit
        have wrong := (generated_exact hit).1.symm.trans head
        have bound := (List.getElem?_eq_some_iff.mp source).choose
        simp [methodKey,objectKey] at wrong
        omega
      · rw [(register_ok reg).2.2 _ eq] at hit
        exact prior _ _ hit head
    · exact before
  · exact initial

#print axioms Declared.at_object_key

def Checked (h : SubjectHeader) (extra : List Global) (text : String) (g : Graph) : Prop :=
  ∃ rows a b, split text = some (rows,["bind",g.name,a,b]) ∧
    ∀ d ∈ g.declarations, Declared h extra rows d

theorem State.declare_ok {s : State} {table text name j info extra out}
    (hit : s.declare table text name j info extra = some out) :
    out.nodes.size = s.nodes.size+1 ∧ name ∉ s.labels ∧ out.labels = s.labels.insert name ∧
    ∃ symbol, table[name]? = some symbol ∧ j < s.nodes.size ∧
      s.inspect j = some (symbol.ty,symbol.binders) ∧
      out.decls = ⟨s.nodes.size,name,j,symbol,info⟩ :: s.decls := by
  simp [State.declare,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨fresh,symbol,reg,⟨lt,ty⟩,rfl⟩ := hit
  exact ⟨Array.size_push _,fresh,rfl,symbol,reg,lt,ty,rfl⟩

theorem State.syntax_ok {s : State} {text fields out}
    (hit : s.syntaxRow text fields = some out) :
    out.nodes.size = s.nodes.size+1 ∧ out.labels = s.labels ∧ out.decls = s.decls := by
  obtain ⟨⟨node,tag,refs⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := Option.some.inj done
  exact ⟨Array.size_push _,rfl,rfl⟩

private theorem line_ok {metadata table s row out} (hit : line metadata table s row = some out) :
    out.nodes.size = s.nodes.size+1 ∧ ∀ d ∈ out.decls, d ∈ s.decls ∨
      (d.address = s.nodes.size ∧
       row = String.intercalate " " (["const",d.name,toString d.atTy] ++ d.info) ∧
       d.atTy < d.address ∧ d.info = metadata.getD d.name [] ∧
       s.inspect d.atTy = some (d.symbol.ty,d.symbol.binders) ∧ table[d.name]? = some d.symbol) := by
  unfold line at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit
  · obtain ⟨j,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,good,done⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨size,_,_,symbol,reg,lt,ty,decls⟩ := State.declare_ok done
    simp [guard] at good
    refine ⟨size,?_⟩
    intro d mem
    rw [decls] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .inr ⟨rfl,good.2,lt,good.1,ty,reg⟩
    · exact .inl old
  · obtain ⟨size,_,decls⟩ := State.syntax_ok hit
    exact ⟨size,fun _ mem => .inl (decls ▸ mem)⟩

private theorem scan_ok {h extra table rows s} (lookup : dictionary h extra = some table)
    (hit : scan h table rows = some s) :
    s.nodes.size = rows.length ∧ ∀ d ∈ s.decls, d.address < rows.length ∧ Declared h extra rows d := by
  suffices ∀ (r : List String) (t : State), scan h table r.reverse = some t →
      t.nodes.size = r.reverse.length ∧ ∀ d ∈ t.decls,
        d.address < r.reverse.length ∧ Declared h extra r.reverse d by
    simpa using this rows.reverse s (by simpa using hit)
  intro r
  induction r with
  | nil =>
    intro t ok
    cases ok
    exact ⟨rfl,by simp⟩
  | cons row rs ih =>
    intro t ok
    rw [List.reverse_cons] at ok ⊢
    simp only [scan,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure] at ok
    obtain ⟨prior,before,after⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨len,previous⟩ := ih prior before
    obtain ⟨size,current⟩ := line_ok after
    refine ⟨by simp only [size,len,List.length_append,List.length_singleton],?_⟩
    intro d mem
    rcases current d mem with old | ⟨atSlot,same,lt,suffix,ty,reg⟩
    · obtain ⟨bound,decl⟩ := previous _ old
      exact ⟨by simp only [List.length_append,List.length_singleton]; omega,
        by rw [List.getElem?_append_left bound]; exact decl.present,
        decl.earlier,decl.suffix,
        by rw [List.take_append_of_le_length (Nat.le_of_lt bound)]; exact decl.exactType,
        decl.registered⟩
    · rw [len] at atSlot
      refine ⟨by simp [atSlot],⟨by simp [atSlot,same],lt,suffix,?_,table,lookup,reg⟩⟩
      rw [atSlot,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
      exact Option.bind_eq_some_iff.mpr ⟨table,lookup,
        Option.bind_eq_some_iff.mpr ⟨prior,before,ty⟩⟩

def Roots (h : SubjectHeader) (extra : List Global) (text : String) (g : Graph) : Prop :=
  ∃ rows a b i j, split text = some (rows,["bind",g.name,a,b]) ∧
    number a = some i ∧ number b = some j ∧
    typeBefore h extra rows i = some (g.goal,g.binders) ∧
    typeBefore h extra rows j = some (g.term,g.termBinders)

private def parse (h : SubjectHeader) (extra : List Global) (text : String) :
    Option {g // Checked h extra text g ∧ Roots h extra text g} := do
  let ⟨(rows,footer),input⟩ ← (split text).attach
  let ["bind",who,goal,term] := footer | failure
  guard (LFSyntax.constantName who ∧ rows.length ≤ 16384)
  let ⟨table,chosen⟩ ← (dictionary h extra).attach
  let ⟨s,done⟩ ← (scan h table rows).attach
  let ⟨a,ga⟩ ← (number goal).attach
  let ⟨b,gb⟩ ← (number term).attach
  guard (postorder s.order [a+1,b+1])
  let ⟨(ty,binders),atGoal⟩ ← (s.inspect a).attach
  let ⟨(termRaw,termTags),atTerm⟩ ← (s.inspect b).attach
  let g : Graph := ⟨who,ty,binders,termRaw,termTags,s.decls.reverse⟩
  have atEnd : ∀ i, typeBefore h extra rows i = s.inspect i := by
    intro i
    simp only [typeBefore,chosen,done,Option.bind_eq_bind,Option.bind_some]
  return ⟨g,⟨rows,goal,term,input,by
    intro d mem
    exact ((scan_ok chosen done).2 d (List.mem_reverse.mp mem)).2⟩,
    rows,goal,term,a,b,input,ga,gb,(atEnd a).trans atGoal,(atEnd b).trans atTerm⟩

def read (h : SubjectHeader) (extra : List Global) (dag : String) : Option Graph :=
  (parse h extra dag).map Subtype.val

-- A method definition uses one extra edge in postorder. Expand its
-- body, caller and goal at their own addresses. A reference to the
-- defined method itself stays a leaf at its registered key.
def DefinitionAt (h : SubjectHeader) (extra : List Global) (g : Graph)
    (method : Global) (dag : String) (body : Raw) : Prop :=
  ∃ rows goal term i ty node j a b,
    let opaqueRows := rows.set i (String.intercalate " " ["const",method.name,ty])
    split dag = some (rows,["bind",g.name,goal,term]) ∧
    rows[i]? = some (String.intercalate " " ["def",method.name,ty,node]) ∧
    number node = some j ∧ j < i ∧ number goal = some a ∧ number term = some b ∧
    typeBefore h extra opaqueRows j = some (body,[]) ∧
    typeBefore h extra opaqueRows a = some (g.goal,g.binders) ∧
    typeBefore h extra opaqueRows b = some (g.term,g.termBinders)

def withDefinition (h : SubjectHeader) (extra : List Global)
    (method : Global) (dag : String) :
    Option {out : Graph × Raw // DefinitionAt h extra out.1 method dag out.2} := do
  let ⟨(rows,footer),input⟩ ← (split dag).attach
  let ["bind",who,goal,term] := footer | failure
  guard (rows.length ≤ 16384)
  let i := rows.findIdx (·.startsWith "def ")
  let ⟨row,present⟩ ← rows[i]?.attach
  let ["def",name,ty,node] := row.splitOn " " | failure
  let ⟨j,index⟩ ← (number node).attach
  let ⟨table,chosen⟩ ← (dictionary h extra).attach
  guard (table[name]? = some method.symbol)
  let opaqueRows := rows.set i (String.intercalate " " ["const",name,ty])
  let ⟨state,scanned⟩ ← (scan h table opaqueRows).attach
  let ⟨a,atGoal⟩ ← (number goal).attach
  let ⟨b,atTerm⟩ ← (number term).attach
  let order := state.order.modify i fun v => {v with children := v.children ++ [j+1]}
  guard (postorder order [a+1,b+1])
  let ⟨(body,tags),atBody⟩ ← (state.inspect j).attach
  let ⟨(target,binders),actualGoal⟩ ← (state.inspect a).attach
  let ⟨(expr,termBinders),actualTerm⟩ ← (state.inspect b).attach
  let g : Graph := ⟨who,target,binders,expr,termBinders,state.decls.reverse⟩
  if ok : name = method.name ∧
      row = String.intercalate " " ["def",name,ty,node] ∧ j < i ∧ tags = [] then
    have decode : ∀ k, typeBefore h extra opaqueRows k = state.inspect k := by
      intro k
      simp only [typeBefore,chosen,scanned,Option.bind_eq_bind,Option.bind_some]
    return ⟨(g,body),by
      obtain ⟨rfl,rfl,before,rfl⟩ := ok
      exact ⟨rows,goal,term,i,ty,node,j,a,b,input,present,index,before,atGoal,atTerm,
        (decode j).trans atBody,(decode a).trans actualGoal,(decode b).trans actualTerm⟩⟩
  failure

def methodBody (h : SubjectHeader) (extra : List Global) (g : Graph)
    (method : Global) (dag : String) : Option {t // DefinitionAt h extra g method dag t} := do
  let ⟨(actual,body),site⟩ ← withDefinition h extra method dag
  if ok : actual.name = g.name ∧ actual.goal = g.goal ∧ actual.binders = g.binders ∧
      actual.term = g.term ∧ actual.termBinders = g.termBinders then
    return ⟨body,by simpa only [DefinitionAt,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2] using site⟩
  failure


-- A continuation already knows every body by its source declaration.
-- A reference is still a single leaf, with an additional earlier edge
-- on the declaration. Only reachable declarations need to be present.
abbrev Bindings := List (Global × Raw)

private def linkedLine (metadata : Std.HashMap String (List String)) (table : Table)
    (bindings : Std.HashMap String (Global × Raw)) (s : State) (text : String) : Option State := do
  match text.splitOn " " with
  | ["def",name,ty,node] =>
    let (e,body) ← bindings[name]?
    guard (table[name]? = some e.symbol)
    let j ← number node
    guard (s.inspect j = some (body,[]))
    let next ← line metadata table s (String.intercalate " " ["const",name,ty])
    let order := next.order.modify s.nodes.size fun v => {v with children := v.children ++ [j+1]}
    return {next with order}
  | "const" :: name :: _ =>
    guard (!bindings.contains name)
    line metadata table s text
  | _ => line metadata table s text

def readBound (h : SubjectHeader) (extra : List Global) (bindings : Bindings)
    (dag : String) : Option Graph := do
  let (rows,["bind",who,goal,term]) ← split dag | failure
  guard (LFSyntax.constantName who ∧ rows.length ≤ 16384)
  let table ← dictionary h extra
  let mut byName : Std.HashMap String (Global × Raw) := ∅
  for pair in bindings do
    guard (!byName.contains pair.1.name)
    byName := byName.insert pair.1.name pair
  let s ← rows.foldlM (linkedLine h.metadata table byName) {}
  let a ← number goal
  let b ← number term
  guard (postorder s.order [a+1,b+1])
  let (target,binders) ← s.inspect a
  let (value,tags) ← s.inspect b
  return ⟨who,target,binders,value,tags,s.decls.reverse⟩

theorem checked {h extra dag g} (hit : read h extra dag = some g) :
    Checked h extra dag g := by
  obtain ⟨g',_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact g'.property.1

theorem read_roots {h extra dag g} (hit : read h extra dag = some g) :
    Roots h extra dag g := by
  obtain ⟨g',_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact g'.property.2

theorem read_registered {h extra dag g name} (hit : read h extra dag = some g)
    (used : name ∈ g.uses) :
    ∃ rows a b d, split dag = some (rows,["bind",g.name,a,b]) ∧
      d ∈ g.declarations ∧ d.name = name ∧ Declared h extra rows d := by
  obtain ⟨rows,a,b,full,all⟩ := checked hit
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp used
  exact ⟨rows,a,b,d,full,mem,rfl,all d mem⟩

#print axioms State.declare_ok
#print axioms State.syntax_ok
#print axioms generated_exact
#print axioms checked
#print axioms read_roots
#print axioms read_registered
end No.EventText.Subject
