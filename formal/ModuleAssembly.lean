import ModuleSource
import DefinitionSource

/- The checker retains the whole earlier signature, but each file sees
   only its own declarations and the exports of its direct imports. -/
namespace No.EventText.ModuleAssembly
set_option autoImplicit false

structure Assembly where
  header : Header
  defs : List SourceBody
  visible : List String

abbrev Exports := List (String × List String)
abbrev Scope := List (String × String) × List (String × String)

def bind (ready : Exports) (u : ModuleSource.Unit) :=
  Revision.bindNames ready [] u.imports u.opens

def qualify (p : String × String) := p.1 ++ "::" ++ p.2

def qualifier (u : ModuleSource.Unit) :=
  u.owner.elim "" (· ++ "::")

-- The lexical reader resolves bound variables first. A free unqualified
-- name is either opened or belongs to this unit's own prefix. An absent
-- local declaration cannot resolve to a private global of another owner.
def resolve (s : Scope) (pre x : String) : Option String :=
  match x.splitOn "::" with
  | [m,n] => if (m,n) ∈ s.1 then some (qualify (m,n)) else none
  | [_] =>
    if ["nat","int","add","mul"].contains x then some x else
    match s.2.find? (·.2 == x) with
    | some p => some (qualify p)
    | none => some (pre ++ x)
  | _ => none

-- Equation binders can precede "=" or occur in a lambda at the
-- beginning of the body. They shadow opens by the same lexical rule.
def resolveTerms (s : Scope) (pre : String) (locals terms : List String) : Option (List String) :=
  terms.mapM fun x =>
    if locals.contains x || x.front.isDigit || ["(",")","{","}"].contains x
    then some x else resolve s pre x

def resolveBody (s : Scope) (pre : String) (tokens : List String) : Option (List String) := do
  let tokens ← LFSyntax.lambdaBody tokens
  let vars := tokens.takeWhile (· != "=>")
  let (locals,terms) ← match tokens.drop vars.length with
    | [] => some ([],tokens)
    | "=>" :: rest => do
      guard (!vars.isEmpty && vars.all LFSyntax.identifier)
      some (vars,rest)
    | _ => none
  let args ← resolveTerms s pre locals terms
  return if locals.isEmpty then args else locals ++ "=>" :: args

private def body (s : Scope) (pre : String) (d : SourceBody) : Option SourceBody := do
  return { d with tokens := ← resolveBody s pre d.tokens }

structure State where
  prior : SignaturePrefix := {}
  exports : Exports := []
  reversed : List SourceBody := []

def read (st : State) (u : ModuleSource.Unit) (s : Scope) :
    Option (Segment × List SourceBody) := do
  let pre := qualifier u
  let segment ← readSegment false true false u.tokens st.prior pre (resolve s pre)
  guard (s.2.all fun p => !segment.names.contains p.2)
  return (segment, ← segment.defs.mapM (body s pre))

def install (st : State) (u : ModuleSource.Unit) : Option State := do
  let some m := u.owner | failure
  guard (LFSyntax.identifier m && (st.exports.lookup m).isNone)
  let s ← bind st.exports u
  let (file,defs) ← read st u s
  guard file.target.isNone
  return ⟨file.state,(m,file.names.toList) :: st.exports,defs.reverse ++ st.reversed⟩

def finish (st : State) (u : ModuleSource.Unit) : Option Assembly := do
  guard u.owner.isNone
  let s ← bind st.exports u
  let (file,defs) ← read st u s
  let some (name,goal) := file.target | failure
  let visible := ["nat","int","add","mul"] ++ (file.names.erase name).toList ++ s.1.map qualify
  return ⟨file.state.header name goal,st.reversed.reverse ++ defs,visible⟩

def assemble (src : ModuleSource.Source) : Option Assembly := do
  let st ← src.files.foldlM install {}
  finish st src.entry


variable {ready : Exports} {u : ModuleSource.Unit} {s : Scope}

-- A foreign identity was either qualified at a direct import or
-- selected by its short name from one of the directly opened files.
def Allowed (ready : Exports) (u : ModuleSource.Unit) (x y : String) :=
  (x ∈ ["nat","int","add","mul"] ∧ y = x) ∨
  ((x.splitOn "::").length = 1 ∧ y = qualifier u ++ x) ∨
  ∃ m n, m ∈ u.imports ∧ n ∈ (ready.lookup m).getD [] ∧
    y = qualify (m,n) ∧ (x.splitOn "::" = [m,n] ∨ x = n ∧ m ∈ u.opens)

theorem resolved {x y : String} (scope : bind ready u = some s)
    (hit : resolve s (qualifier u) x = some y) : Allowed ready u x y := by
  obtain ⟨qualified,opened,subset,_,_⟩ := Revision.boundNames scope
  unfold resolve at hit
  split at hit
  · rename_i m n eq
    split at hit <;> try contradiction
    rename_i h
    cases hit
    exact .inr (.inr ⟨m,n,((qualified ..).mp h).1,((qualified ..).mp h).2,rfl,.inl eq⟩)
  · rename_i short eq
    split at hit
    · rename_i builtin
      cases hit
      exact .inl ⟨List.contains_iff_mem.mp builtin,rfl⟩
    split at hit
    · rename_i p found
      cases hit
      have mem := List.mem_of_find?_eq_some found
      have name : p.2 = x := by simpa using List.find?_some found
      exact .inr (.inr ⟨p.1,p.2,((qualified ..).mp (subset mem)).1,
        ((opened ..).mp mem).2,rfl,.inr ⟨name.symm,((opened ..).mp mem).1⟩⟩)
    cases hit
    exact .inr (.inl ⟨by rw [eq]; rfl,rfl⟩)
  · contradiction



def Exported (files : List ModuleSource.Unit) (m n : String) : Prop :=
  ∃ before unit after st scope file defs,
    files = before ++ unit :: after ∧ unit.owner = some m ∧
    before.foldlM install {} = some st ∧ bind st.exports unit = some scope ∧
    read st unit scope = some (file,defs) ∧ file.target = none ∧ n ∈ file.names

def Local (src : ModuleSource.Source) (x : String) : Prop :=
  ∃ st scope file defs name goal,
    src.files.foldlM install {} = some st ∧ bind st.exports src.entry = some scope ∧
    read st src.entry scope = some (file,defs) ∧ file.target = some (name,goal) ∧
    x ≠ name ∧ x ∈ file.names

def Visible (src : ModuleSource.Source) (x : String) :=
  x ∈ ["nat","int","add","mul"] ∨ Local src x ∨
    ∃ m n, m ∈ src.entry.imports ∧ Exported src.files m n ∧ x = qualify (m,n)

theorem exported {files : List ModuleSource.Unit} {st : State} {m n : String}
    (loaded : files.foldlM install {} = some st)
    (hit : n ∈ (st.exports.lookup m).getD []) : Exported files m n := by
  rw [← List.reverse_reverse files] at loaded ⊢
  generalize files.reverse = rev at loaded ⊢
  induction rev generalizing st with
  | nil =>
    cases loaded
    simp at hit
  | cons unit rev ih =>
    rw [List.reverse_cons, List.foldlM_append] at loaded
    obtain ⟨pre,before,last⟩ := Option.bind_eq_some_iff.mp loaded
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at last
    unfold install at last
    split at last <;> try contradiction
    rename_i owner who
    simp [guard,Option.bind_eq_some_iff] at last
    obtain ⟨_,q,o,linked,file,defs,checked,done,rfl⟩ := last
    rw [List.reverse_cons]
    by_cases eq : m = owner
    · subst owner
      exact ⟨rev.reverse,unit,[],pre,(q,o),file,defs,rfl,who,before,linked,checked,done,
        by simpa using hit⟩
    have ne : (m == owner) = false := by simp [eq]
    obtain ⟨p,u,q,t,r,d,x,cut,all⟩ := ih (by simpa [List.lookup_cons,ne] using hit) before
    exact ⟨p,u,q++[unit],t,r,d,x,by simp [cut],all⟩

theorem assembled {src : ModuleSource.Source} {a : Assembly} (ok : assemble src = some a) :
    ∀ x ∈ a.visible, Visible src x := by
  obtain ⟨st,loaded,last⟩ := Option.bind_eq_some_iff.mp ok
  simp [finish,guard,Option.bind_eq_some_iff] at last
  obtain ⟨_,q,o,linked,file,defs,checked,last⟩ := last
  split at last <;> try contradiction
  rename_i name goal target
  cases last
  intro x hit
  change x ∈ ["nat","int","add","mul"] ++ (file.names.erase name).toList ++ q.map qualify at hit
  rcases List.mem_append.mp hit with own | imported
  · rcases List.mem_append.mp own with builtin | localName
    · exact .inl builtin
    exact .inr (.inl ⟨st,(q,o),file,defs,name,goal,loaded,linked,checked,target,
      by simpa [ne_comm] using localName⟩)
  obtain ⟨⟨m,n⟩,present,rfl⟩ := List.mem_map.mp imported
  obtain ⟨direct,decl⟩ := ((Revision.boundNames linked).1 m n).mp present
  exact .inr (.inr ⟨m,n,direct,exported loaded decl,rfl⟩)

-- The body reader can change only the tokens. Keep its input from the
-- original segment and the exact scope used to resolve free names.
def Written (before : List ModuleSource.Unit) (unit : ModuleSource.Unit)
    (file : Segment) (d : SourceBody) : Prop :=
  ∃ st scope defs,
    before.foldlM install {} = some st ∧ bind st.exports unit = some scope ∧
    (∀ x y, resolve scope (qualifier unit) x = some y → Allowed st.exports unit x y) ∧
    read st unit scope = some (file,defs) ∧ d ∈ defs ∧
    readSegment false true false unit.tokens st.prior (qualifier unit)
      (resolve scope (qualifier unit)) = some file ∧
    ∃ raw ∈ file.defs, body scope (qualifier unit) raw = some d ∧
      d.slot = raw.slot ∧ d.name = raw.name

-- A dependency is read after exactly the files preceding it. The
-- anonymous entry is read after all of them.
def Declared (src : ModuleSource.Source) (d : SourceBody) : Prop :=
  ∃ before unit file,
    ((∃ owner after, src.files = before ++ unit :: after ∧
        unit.owner = some owner ∧ file.target = none) ∨
      (before = src.files ∧ unit = src.entry ∧ unit.owner = none ∧ file.target.isSome)) ∧
    Written before unit file d

private theorem body_origin {s : Scope} {pre : String} {raw defs : List SourceBody}
    {d : SourceBody} (ok : raw.mapM (body s pre) = some defs) (hit : d ∈ defs) :
    ∃ b ∈ raw, body s pre b = some d ∧ d.slot = b.slot ∧ d.name = b.name := by
  induction raw generalizing defs with
  | nil => cases ok; contradiction
  | cons b bs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨x,first,xs,rest,rfl⟩ := ok
    rcases List.mem_cons.mp hit with rfl | tail
    · refine ⟨b,List.mem_cons_self,first,?_⟩
      simp [body,Option.bind_eq_some_iff] at first
      obtain ⟨_,_,rfl⟩ := first
      exact ⟨rfl,rfl⟩
    obtain ⟨a,mem,origin⟩ := ih rest tail
    exact ⟨a,List.mem_cons_of_mem _ mem,origin⟩

private theorem written {before : List ModuleSource.Unit}
    {unit : ModuleSource.Unit} {st : State} {scope : Scope} {file : Segment}
    {defs : List SourceBody} {d : SourceBody}
    (loaded : before.foldlM install {} = some st) (linked : bind st.exports unit = some scope)
    (checked : read st unit scope = some (file,defs)) (hit : d ∈ defs) :
    Written before unit file d := by
  refine ⟨st,scope,defs,loaded,linked,fun _ _ => resolved linked,checked,hit,?_⟩
  simp [read,Option.bind_eq_some_iff] at checked
  obtain ⟨_,original,_,mapped,rfl⟩ := checked
  exact ⟨original,body_origin mapped hit⟩

private theorem installed_body {src : ModuleSource.Source} {files after : List ModuleSource.Unit}
    {st : State} {d : SourceBody} (cut : src.files = files ++ after)
    (loaded : files.foldlM install {} = some st) (hit : d ∈ st.reversed) : Declared src d := by
  rw [← List.reverse_reverse files] at loaded cut
  generalize files.reverse = rev at loaded cut
  induction rev generalizing st after with
  | nil => cases loaded; contradiction
  | cons unit rev ih =>
    rw [List.reverse_cons, List.foldlM_append] at loaded
    obtain ⟨pre,before,last⟩ := Option.bind_eq_some_iff.mp loaded
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at last
    unfold install at last
    split at last <;> try contradiction
    rename_i owner who
    simp [guard,Option.bind_eq_some_iff] at last
    obtain ⟨_,q,o,linked,file,defs,checked,done,rfl⟩ := last
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at cut
    rcases List.mem_append.mp hit with here | earlier
    · exact ⟨rev.reverse,unit,file,.inl ⟨owner,after,cut,who,done⟩,
        written before linked checked (List.mem_reverse.mp here)⟩
    exact ih earlier before cut

theorem assembled_body {src : ModuleSource.Source} {a : Assembly} (ok : assemble src = some a) :
    ∀ d ∈ a.defs, Declared src d := by
  obtain ⟨st,loaded,last⟩ := Option.bind_eq_some_iff.mp ok
  simp [finish,guard,Option.bind_eq_some_iff] at last
  obtain ⟨anon,q,o,linked,file,defs,checked,last⟩ := last
  split at last <;> try contradiction
  rename_i name goal target
  cases last
  intro d hit
  rcases List.mem_append.mp hit with earlier | here
  · exact installed_body (after := []) (List.append_nil _).symm loaded (List.mem_reverse.mp earlier)
  exact ⟨src.files,src.entry,file,.inr ⟨rfl,rfl,anon,by simp [target]⟩,
    written loaded linked checked here⟩

#print axioms assembled_body
#print axioms resolved
#print axioms assembled
end No.EventText.ModuleAssembly
