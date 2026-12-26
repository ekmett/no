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

-- Keep the ordinary data signature in its original order. Class slots
-- are assigned later, but every signature and body uses the data that
-- was already visible at that exact position in the source.
structure State where
  prior : SignaturePrefix := {}
  exports : Exports := []
  classes : Std.HashMap String Classes.ClassDecl := ∅
  reversed : List (Option String × Decl) := []

structure Local where
  tokens : List String
  prior : SignaturePrefix
  names : Std.HashSet String
  classes : Std.HashMap String Classes.ClassDecl

def Local.input (ctx : Local) : Cursor :=
  (ctx.tokens,ctx.prior.budget,ctx.prior.count)

def Local.advance (ctx : Local) (cur : Cursor) : Local :=
  {ctx with tokens := cur.1,prior := {ctx.prior with budget := cur.2.1,count := cur.2.2}}

-- Consume exactly one original layout block. readSegment validates
-- the tokens, including the terminator, and charges its generated types.
def dataAt (pre : String) (s : Scope) (ctx : Local) : Option Local := do
  let (block,tail) := ctx.tokens.splitAt (ctx.tokens.idxOf "<dedent>" + 2)
  let data ← readSegment false false true block ctx.prior pre (resolve s pre)
  guard (data.target.isNone && data.names.toList.all fun n => !ctx.names.contains n)
  return {ctx with tokens := tail,prior := data.state,names := ctx.names.insertMany data.names.toList}

def next (pre : String) (s : Scope) (ctx : Local) : Option (Option Decl × Local) := do
  let lookup := resolve s pre
  let h := ctx.prior.header "" (.atom 0)
  match ctx.tokens.head? with
  | some "%data" => return (none, ← dataAt pre s ctx)
  | some "%class" =>
    let (c,input) ← Classes.Grouped.classAtIn h pre lookup ctx.input
    guard (c.names.all fun n => !ctx.names.contains n)
    return (some (.operation c),{ctx.advance input with
      names := ctx.names.insertMany c.names,classes := ctx.classes.insert c.name c})
  | some "%instance" =>
    guard (3 ≤ ctx.prior.budget ∧ ctx.prior.count < 4096)
    let (w,tail) ← Classes.instanceBlock ctx.tokens
    let decl ← ctx.classes[← lookup w.owner]?
    let inst ← Classes.instanceAt h decl lookup (field s pre) w
    return (some (.instanceRow ⟨decl.name,inst,ctx.prior⟩),
      ctx.advance (tail,ctx.prior.budget - 3,ctx.prior.count + 1))
  | _ =>
    let (g,input) ← Classes.Grouped.helperAtIn h lookup ctx.input
    let who := g.helper.name
    guard (!ctx.names.contains who)
    let owners ← g.owners.mapM lookup
    let rhs ← field s pre g.helper.rhs
    let helper := {g.helper with name := pre ++ who,rhs}
    return (some (.helperRow ⟨owners,helper⟩),{ctx.advance input with names := ctx.names.insert who})

structure File where
  prior : SignaturePrefix
  names : Std.HashSet String
  target : Option (String × Form)
  classes : Std.HashMap String Classes.ClassDecl
  decls : List Decl

def read (st : State) (u : ModuleSource.Unit) (s : Scope) : Option File := do
  let pre := qualifier u
  let (members,goal) := u.tokens.span (· != "%synth")
  let start : Local := ⟨members,st.prior,∅,st.classes⟩
  let rows ← Classes.Grouped.collect (next pre s) (!·.tokens.isEmpty) start
  let last := rows.val.2
  guard last.tokens.isEmpty
  let endFile ← readSegment false false true goal last.prior pre (resolve s pre)
  guard (endFile.names.toList.all fun n => !last.names.contains n)
  let names := last.names.insertMany endFile.names.toList
  guard (s.2.all fun p => !names.contains p.2)
  return ⟨endFile.state,names,endFile.target,last.classes,rows.val.1.filterMap id⟩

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

-- A direct file has no siblings, imports or opens. Use the same token
-- boundaries as the unary reader, without a second layout scan.
def isolated (tokens : List String) : ModuleSource.Source :=
  ⟨[],⟨none,[],[],tokens⟩⟩

-- The order of source providers, class fields and constraints can
-- all differ. Only the order of equations is canonicalized.
#guard Id.run do
  let src := "%data color : type where red : color
%class action a where
  step : a -o a
  seed : a
%class show a where display : a -o color
%instance show color where display x = x
%instance action color where
  seed = red
  step x = x
next : {0 a : type}, [action a, show a]. a ⊸ color
next a x = display (step x)
again : [show A, action A]. A ⊸ color = λx => next x
%synth result : color"
  let check := fun text => assemble (isolated (LFSyntax.tokens text))
  let some s := check src | return false
  -- A single nullary method needs six Form nodes and five names.
  let atLimit := fun budget used =>
    Classes.Grouped.classAtIn s.header "" some (LFSyntax.tokens "%class action a where seed : a",budget,used)
  let some (_,[],0,4096) := atLimit 6 4091 | return false
  if (atLimit 5 4091).isSome || (atLimit 6 4092).isSome then return false
  let [first,second] := s.bundle.helpers | return false
  let [_,provider] := s.providers | return false
  let [step,seed] := provider.row.inst.fields | return false
  return s.bundle.classes.map (·.name) == ["action","show"] &&
    s.providers.map (fun p => (p.row.owner,p.row.inst.carrier)) == [("show","color"),("action","color")] &&
    step.args == ["x"] && step.body == ["x"] && seed.body == ["red"] &&
    first.keys == s.bundle.classes.map (·.key) && second.keys == first.keys.reverse &&
    [("show a].","action a]."),("show a].","show b]."),("show a].","ghost a]."),
     ("show a].","show a,]."),("show a].","show a]"),("next a x","next x x"),
     ("again :","step :"),("again :","color_case :"),("again :","result :"),
     ("display","step"),("seed","red"),("seed","color_ind"),
     ("%instance show","%class show b where unused : b\n%instance show"),
     ("seed = red","unknown = red"),("step x = x",""),("show color","show nat"),
     ("show color","missing color"),("again :","next :"),
     ("%instance action","%instance show color where display x = x\n%instance action"),
     ("%class show","bad : [show A]. A -o color = x => display x\n%class show"),
     ("%synth","%instance show color where display x = x\n%synth"),
     ("%synth","extra\n%synth"),("result : color","result : color\n%synth other : color")].all
      fun (a,b) => (check (src.replace a b)).isNone

-- Moving a comma across a bracket boundary preserves the visible
-- equation, dictionary positions and residual budget.
#guard Id.run do
  let src := "%data color : type where red : color
%class action a where step : a ⊸ a
%class show a where display : a ⊸ color
%class trace a where track : a ⊸ a
%instance action color where step x = x
%instance show color where display x = x
%instance trace color where track x = x
next : {0 a : type}, [action a, show a, trace a]. a ⊸ color
next a x = display (step (track x))
again : [show A, action A]. A ⊸ color = λx => display (step x)
%synth result : color"
  let check := fun text => assemble (isolated (LFSyntax.tokens text))
  let probe := fun text => read {} ⟨none,[],[],LFSyntax.tokens text⟩ ([],[])
  let some s := probe src | return false
  let same := fun text => Id.run do
    let some other := probe text | return false
    let actions := fun (f : File) => f.decls.filterMap fun
      | .helperRow g => some (g.owners,g.helper.name,g.helper.result,g.helper.rhs.args,g.helper.rhs.body)
      | _ => none
    return s.prior.budget == other.prior.budget && decide (actions s = actions other)
  let split := fun groups => src.replace "[action a, show a, trace a]" groups
  return same (src.replace "[show A, action A]" "[show A], [action A]") &&
    ["[action a], [show a, trace a]","[action a, show a], [trace a]",
     "[action a], [show a], [trace a]"].all (fun groups => same (split groups)) &&
    ["[], [show a]","[action a], []","[action a], [show a,]","[action a], [show a],",
     "[action a], [show a, action a]","[action a], [show b]","[action a], [ghost a]",
     "[action a], {0 b : type}, [show b]","[action a] [show a]"].all
      fun groups => (check (split groups)).isNone

#print axioms assemble
end No.EventText.ModuleClassAssembly.Grouped
