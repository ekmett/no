import ModuleClassAssembly
import ClassBundleCheck

namespace No.EventText.ModuleClassAssembly.Grouped
set_option autoImplicit false

structure Provider where
  unit : Option String
  row : Classes.Grouped.Provider

structure Assembly where
  header : Header
  providers : List Provider
  visible : List String
  imports : List String
  bundle : Classes.Grouped.Bundle

open ModuleAssembly (Scope Exports qualifier qualify resolve bind)
open Classes.Grouped (Cursor Decl)

-- A file starts with the previously checked data prefix. At the first
-- class the data prefix closes, fixing all ordinary type and object IDs.
structure State where
  prior : SignaturePrefix := {}
  exports : Exports := []
  classes : Std.HashMap String Classes.ClassDecl := ∅
  reversed : List (Option String × Decl) := []

structure Local where
  input : Cursor
  names : Std.HashSet String
  classes : Std.HashMap String Classes.ClassDecl

def next (h : Header) (pre : String) (s : Scope) (ctx : Local) : Option (Decl × Local) := do
  let lookup := resolve s pre
  let (ts,budget,count) := ctx.input
  match ts.head? with
  | some "%class" =>
    let (c,input) ← Classes.Grouped.classAtIn h pre lookup ctx.input
    guard (c.names.all fun n => !ctx.names.contains n)
    return (.operation c,⟨input,ctx.names.insertMany c.names,ctx.classes.insert c.name c⟩)
  | some "%instance" =>
    guard (3 ≤ budget ∧ count < 4096)
    let (w,tail) ← Classes.instanceBlock ts
    let decl ← ctx.classes[← lookup w.owner]?
    let inst ← Classes.instanceAt h decl lookup (field s pre) w
    return (.instanceRow ⟨decl.name,inst⟩,{ctx with input := (tail,budget - 3,count + 1)})
  | _ =>
    let (g,input) ← Classes.Grouped.helperAtIn h lookup ctx.input
    let who := g.helper.name
    guard (!ctx.names.contains who)
    let owners ← g.owners.mapM lookup
    let rhs ← field s pre g.helper.rhs
    let helper := {g.helper with name := pre ++ who,rhs}
    return (.helperRow ⟨owners,helper⟩,{ctx with input,names := ctx.names.insert who})

structure File where
  prior : SignaturePrefix
  names : Std.HashSet String
  target : Option (String × Form)
  classes : Std.HashMap String Classes.ClassDecl
  decls : List Decl

def read (st : State) (u : ModuleSource.Unit) (s : Scope) : Option File := do
  let pre := qualifier u
  let (members,goal) := u.tokens.span (· != "%synth")
  let (ordinary,rest) := if st.classes.isEmpty then
      members.span (· != "%class") else ([],members)
  let data ← readSegment false false true (ordinary ++ goal) st.prior pre (resolve s pre)
  let h := data.state.header "" (.atom 0)
  let start : Local := ⟨(rest,data.state.budget,data.state.count),data.names,st.classes⟩
  let rows ← Classes.Grouped.collect (next h pre s) (!·.input.1.isEmpty) start
  let endCtx := rows.val.2
  guard endCtx.input.1.isEmpty
  guard (s.2.all fun p => !endCtx.names.contains p.2)
  let prior := {data.state with budget := endCtx.input.2.1, count := endCtx.input.2.2}
  return ⟨prior,endCtx.names,data.target,endCtx.classes,rows.val.1⟩

def tagged (owner : Option String) (file : File) := file.decls.map (owner,·)

def install (st : State) (u : ModuleSource.Unit) : Option State := do
  let some m := u.owner | failure
  guard (LFSyntax.identifier m && (st.exports.lookup m).isNone)
  let scope ← bind st.exports u
  let file ← read st u scope
  guard file.target.isNone
  return ⟨file.prior,(m,file.names.toList) :: st.exports,file.classes,
    (tagged u.owner file).reverse ++ st.reversed⟩

def provider : Option String × Decl → Option Provider
  | (owner,.instanceRow p) => some ⟨owner,p⟩
  | _ => none

def finish (st : State) (u : ModuleSource.Unit) : Option Assembly := do
  guard u.owner.isNone
  let s ← bind st.exports u
  let file ← read st u s
  let some (name,goal) := file.target | failure
  let rows := st.reversed.reverse ++ tagged u.owner file
  let decls := rows.map Prod.snd
  let ps := rows.filterMap provider
  guard (!ps.isEmpty)
  let h := file.prior.header name goal
  let bundle ← Classes.Grouped.register h file.prior.budget decls
  let visible := ["nat","int","add","mul"] ++ (file.names.erase name).toList ++ s.1.map qualify
  return ⟨h,ps,visible,u.imports,bundle⟩

def assemble (src : ModuleSource.Source) : Option Assembly := do
  let st ← src.files.foldlM install {}
  finish st src.entry

#print axioms assemble
end No.EventText.ModuleClassAssembly.Grouped
