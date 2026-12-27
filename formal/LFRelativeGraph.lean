import LFRelativeSignature

/- Bind a bounded postorder graph to the declarations of one source.
   Graph addresses select earlier syntax. The source fixes global keys,
   types and binder visibility in declarations and the goal. The caller
   retains its own product tags alongside the raw term. -/
namespace No.LFRelative
set_option autoImplicit false
open EventText (number postorder)
open EventText.Subject (Symbol State Graph Declaration)
open Explicit (Raw)
open Eliminators (Signature)

abbrev SymbolTable := Std.HashMap String Symbol

private def insert (table : SymbolTable) (e : String × Symbol) :=
  EventText.Subject.insert table e.1 e.2

-- Only the graph may reference these primitive heads. They have no
-- source slots and consume two explicit linear natural operands.
def arithmeticSymbols : List (String × Symbol) :=
  let ty := Raw.pi .one .nat (.pi .one .nat .nat)
  [("add",⟨.add,ty,["arrow","arrow"]⟩),("mul",⟨.mul,ty,["arrow","arrow"]⟩)]

def Source.graphSymbols (s : Source) := arithmeticSymbols ++ s.symbols

def dictionary (s : Source) := s.graphSymbols.foldlM insert (∅ : SymbolTable)

-- Source declarations have no graph metadata. The only definition
-- spells out the closed product underlying void at an earlier address.
private def row (table : SymbolTable) (st : State) (text : String) : Option State := do
  guard (!st.seen.contains text)
  match text.splitOn " " with
  | ["const",name,ty] =>
    let j ← number ty
    guard (name ≠ "void" ∧ text = s!"const {name} {j}")
    st.declare table text name j [] []
  | ["def","void",ty,body] =>
    let j ← number ty
    let b ← number body
    guard (text = s!"def void {j} {b}" ∧ b < st.nodes.size ∧
      st.inspect b = some (voidBody,["pi"]))
    st.declare table text "void" j [] [b+1]
  | fields => st.syntaxRow text fields

def scan (table : SymbolTable) (rows : List String) := rows.foldlM (row table) {}

-- State.inspect supplies the actual visibility in preorder. Consume one
-- tag per product, descending through its domain before its body. Shared
-- nodes contribute at each occurrence, while a global is always a leaf.
def consumeTags : Raw → List String → Option (List String)
  | .pi _ a b, tags => do
    let tag :: rest := tags | failure
    guard (tag ∈ ["pi","implicit","arrow"])
    consumeTags b (← consumeTags a rest)
  | .lam t, tags | .neg t, tags | .inj _ t, tags | .proj _ t, tags => consumeTags t tags
  | .app a b, tags | .both a b, tags | .pair a b, tags | .ann a b, tags
  | .cut a b, tags | .counter a b, tags | .unpack a b, tags => do
    consumeTags b (← consumeTags a tags)
  | .cases t a b, tags => do consumeTags b (← consumeTags a (← consumeTags t tags))
  | _, tags => some tags

def read (s : Source) (dag : String) : Option Graph := do
  let (rows,["bind",name,ty,term]) ← EventText.Subject.split dag | failure
  guard (name = s.name ∧ LFSyntax.constantName name ∧ rows.length ≤ 16384)
  let table ← dictionary s
  guard (name ∉ table)
  let st ← scan table rows
  let a ← number ty
  let b ← number term
  guard (postorder st.order [a+1,b+1])
  let (goal,binders) ← st.inspect a
  let (value,tags) ← st.inspect b
  guard (goal = s.goal ∧ binders = s.binders ∧ consumeTags value tags = some [])
  return ⟨name,goal,binders,value,tags,st.decls.reverse⟩

variable {s : Source} {dag text : String} {g : Graph} {table : SymbolTable}
    {st out : State} {rows : List String}

private theorem installed {entries : List (String × Symbol)} {init : SymbolTable}
    (ok : entries.foldlM insert init = some table) (name : String) (sym : Symbol) :
    table[name]? = some sym ↔ (name,sym) ∈ entries ∨ init[name]? = some sym := by
  induction entries generalizing init with
  | nil => cases ok; simp
  | cons e es ih =>
    obtain ⟨x,v⟩ := e
    obtain ⟨next,put,rest⟩ := Option.bind_eq_some_iff.mp ok
    simp [insert,EventText.Subject.insert,guard,Option.bind_eq_some_iff] at put
    obtain ⟨clear,rfl⟩ := put
    rw [ih rest,Std.HashMap.getElem?_insert]
    by_cases same : x = name
    · subst x
      simp [Std.HashMap.getElem?_eq_none clear,or_comm,eq_comm]
    · simp [same,Ne.symm same]

theorem lookup_iff (ok : dictionary s = some table) (name : String) (sym : Symbol) :
    table[name]? = some sym ↔ (name,sym) ∈ s.graphSymbols := by
  simpa using installed (entries:=s.graphSymbols) (init:=∅) ok name sym

-- A certificate for the concrete declaration at this prefix. Grades
-- occur in the raw type and the tag list keeps product visibility.
structure Row (st : State) (text : String) (d : Declaration) : Prop where
  metadata : d.info = []
  earlier : d.atTy < d.address
  typed : st.inspect d.atTy = some (d.symbol.ty,d.symbol.binders)
  spelling : (d.name ≠ "void" ∧ text = s!"const {d.name} {d.atTy}") ∨
    (d.name = "void" ∧ ∃ i < d.address, text = s!"def void {d.atTy} {i}" ∧
      st.inspect i = some (voidBody,["pi"]))

structure Origin (table : SymbolTable) (rows : List String) (d : Declaration) : Prop where
  registered : table[d.name]? = some d.symbol
  prior : ∃ st text, scan table (rows.take d.address) = some st ∧
    rows[d.address]? = some text ∧ Row st text d

private theorem row_ok (hit : row table st text = some out) :
    out.nodes.size = st.nodes.size+1 ∧
    ((out.labels = st.labels ∧ out.decls = st.decls) ∨
     ∃ d : Declaration, out.decls = d :: st.decls ∧ d.address = st.nodes.size ∧
       d.name ∉ st.labels ∧ out.labels = st.labels.insert d.name ∧
       table[d.name]? = some d.symbol ∧ Row st text d) := by
  unfold row at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit
  · rename_i name ty _
    obtain ⟨j,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,shape,added⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨size,fresh,labels,sym,known,lt,typed,decls⟩ := State.declare_ok added
    simp [guard] at shape
    exact ⟨size,.inr ⟨⟨_,name,j,sym,[]⟩,decls,rfl,fresh,labels,known,rfl,lt,typed,.inl shape⟩⟩
  · obtain ⟨j,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨b,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,shape,added⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨size,fresh,labels,sym,known,lt,typed,decls⟩ := State.declare_ok added
    simp [guard] at shape
    exact ⟨size,.inr ⟨⟨_,"void",j,sym,[]⟩,decls,rfl,fresh,labels,known,rfl,lt,typed,
      .inr ⟨rfl,b,shape.2.1,shape.1,shape.2.2⟩⟩⟩
  · obtain ⟨size,same⟩ := State.syntax_ok hit
    exact ⟨size,.inl same⟩

private structure Consistent (table : SymbolTable) (rows : List String) (st : State) : Prop where
  size : st.nodes.size = rows.length
  known : ∀ d ∈ st.decls, d.name ∈ st.labels
  unique : (st.decls.map Declaration.name).Nodup
  origin : ∀ d ∈ st.decls, Origin table rows d

private theorem extend (prior : scan table rows = some st)
    (ok : Consistent table rows st) (hit : row table st text = some out) :
    Consistent table (rows ++ [text]) out := by
  obtain ⟨size,step⟩ := row_ok hit
  have len : out.nodes.size = (rows ++ [text]).length := by simp [size,ok.size]
  have old : ∀ d ∈ st.decls, Origin table (rows ++ [text]) d := by
    intro d mem
    obtain ⟨known,start,written,before,atRow,valid⟩ := ok.origin d mem
    have earlier := (List.getElem?_eq_some_iff.mp atRow).choose
    exact ⟨known,start,written,
      by rw [List.take_append_of_le_length (Nat.le_of_lt earlier)]; exact before,
      by rw [List.getElem?_append_left earlier]; exact atRow,valid⟩
  rcases step with ⟨same,eq⟩|⟨d,added,atRow,fresh,labels,registered,here⟩
  · exact ⟨len,by rw [same,eq]; exact ok.known,by rw [eq]; exact ok.unique,
      by rw [eq]; exact old⟩
  refine ⟨len,?_,?_,?_⟩
  · rw [added,labels]
    exact List.forall_mem_cons.mpr ⟨by simp,
      fun e he => by simp [ok.known e he]⟩
  · rw [added,List.map_cons,List.nodup_cons]
    refine ⟨?_,ok.unique⟩
    intro conflict
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp conflict
    exact fresh (eq ▸ ok.known e mem)
  · rw [added]
    refine List.forall_mem_cons.mpr ⟨⟨registered,st,text,?_,?_,here⟩,old⟩
    · rw [atRow,ok.size,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
      exact prior
    · simp [atRow,ok.size]

private theorem scan_ok (hit : scan table rows = some st) : Consistent table rows st := by
  suffices ∀ xs : List String, ∀ st, scan table xs.reverse = some st →
      Consistent table xs.reverse st by
    simpa using this rows.reverse st (by simpa using hit)
  intro xs
  induction xs with
  | nil =>
    intro st reached
    cases reached
    exact ⟨rfl,by simp,by simp,by simp⟩
  | cons text rows ih =>
    intro st reached
    rw [List.reverse_cons] at reached ⊢
    simp only [scan,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure] at reached
    obtain ⟨prefixState,before,step⟩ := Option.bind_eq_some_iff.mp reached
    exact extend before (ih _ before) step

structure Authenticated (s : Source) (dag : String) (g : Graph) : Prop where
  name : g.name = s.name
  goal : g.goal = s.goal
  binders : g.binders = s.binders
  termBinders : consumeTags g.term g.termBinders = some []
  bounded : dag.utf8ByteSize ≤ 262144
  fresh : g.name ∉ s.symbols.map Prod.fst
  unique : g.uses.Nodup
  registered : ∀ d ∈ g.declarations, (d.name,d.symbol) ∈ s.graphSymbols
  rows : ∃ lines ty term a b table st,
    EventText.Subject.split dag = some (lines,["bind",g.name,ty,term]) ∧
    lines.length ≤ 16384 ∧ dictionary s = some table ∧ scan table lines = some st ∧
    number ty = some a ∧ number term = some b ∧ postorder st.order [a+1,b+1] = true ∧
    st.inspect a = some (g.goal,g.binders) ∧ st.inspect b = some (g.term,g.termBinders) ∧
    g.declarations = st.decls.reverse ∧ ∀ d ∈ g.declarations, Origin table lines d

theorem authenticated (hit : read s dag = some g) : Authenticated s dag g := by
  unfold read at hit
  obtain ⟨pair,input,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  rename_i lines name ty term
  obtain ⟨_,limits,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨table,selected,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,unused,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨state,scanned,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨a,atGoal,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨b,atTerm,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,ordered,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨goal,binders⟩,root,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨value,tags⟩,body,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,matchSource,done⟩ := Option.bind_eq_some_iff.mp hit
  cases done
  simp [guard] at limits unused ordered matchSource
  have valid := scan_ok scanned
  refine ⟨limits.1,matchSource.1,matchSource.2.1,matchSource.2.2,?_,?_,?_,?_,
    lines,ty,term,a,b,table,state,input,limits.2.2,selected,scanned,atGoal,atTerm,ordered,
    root,body,rfl,fun d mem => valid.origin d (List.mem_reverse.mp mem)⟩
  · obtain ⟨_,framed,_⟩ := Option.bind_eq_some_iff.mp input
    exact (TextRecord.framed_iff.mp framed).1
  · intro used
    obtain ⟨⟨n,sym⟩,mem,same⟩ := List.mem_map.mp used
    have registered := (lookup_iff selected n sym).mpr (List.mem_append_right _ mem)
    change n = name at same
    subst n
    rw [Std.HashMap.getElem?_eq_none unused] at registered
    contradiction
  · simpa [Graph.uses] using (List.reverse_perm _).nodup_iff.mpr valid.unique
  · intro d mem
    exact (lookup_iff selected _ _).mp
      (valid.origin d (List.mem_reverse.mp mem)).registered

-- The previous caller language leaves even a nonempty suffix untouched.
theorem strict_clear {t : Raw} (plain : Signature.plainTerm t) (tags : List String) :
    consumeTags t tags = some tags := by
  induction t <;> simp_all [Signature.plainTerm,consumeTags]

theorem no_term_binders (hit : read s dag = some g) (plain : Signature.plainTerm g.term) :
    g.termBinders = [] := by
  have tags := (authenticated hit).termBinders
  rw [strict_clear plain] at tags
  exact Option.some.inj tags

-- Primitive operators do not consume a user slot. Recover the exact
-- original slot from either graph reader, independently of row order.
theorem Source.graph_user {d : Declaration} {i : Nat}
    (registered : (d.name,d.symbol) ∈ s.graphSymbols) (key : d.symbol.head = .atom (i+3)) :
    s.decls[i]? = some ⟨d.name,d.symbol.ty,d.symbol.binders⟩ := by
  rcases List.mem_append.mp registered with op|known
  · simp [arithmeticSymbols] at op
    rcases op with ⟨_,eq⟩|⟨_,eq⟩ <;> rw [eq] at key <;> contradiction
  rcases List.mem_append.mp known with builtin|user
  · simp [builtinSymbols,intTy,voidTy,widen] at builtin
    rcases builtin with ⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩ <;> simp [eq] at key <;> omega
  obtain ⟨⟨e,j⟩,mem,same⟩ := List.mem_map.mp user
  obtain ⟨name,sym⟩ := Prod.mk.inj same
  rw [← sym] at key
  have eq : j = i := Nat.add_right_cancel (Raw.atom.inj key)
  subst j
  rw [← name,← sym]
  exact List.mem_zipIdx_iff_getElem?.mp mem

theorem Authenticated.at_user {d : Declaration} {i : Nat} (ok : Authenticated s dag g)
    (used : d ∈ g.declarations) (key : d.symbol.head = .atom (i+3)) :
    s.decls[i]? = some ⟨d.name,d.symbol.ty,d.symbol.binders⟩ :=
  Source.graph_user (ok.registered d used) key

#print axioms strict_clear
#print axioms no_term_binders
#print axioms Authenticated.at_user
#print axioms read
#print axioms lookup_iff
#print axioms authenticated
end No.LFRelative
