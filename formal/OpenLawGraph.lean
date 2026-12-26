import SubjectGraph
import DataStep

/- Check type and family definitions in the same table as the goal and the caller.
   A reference to an alias keeps its opaque header key. Its declaration
   carries an extra edge to the earlier body supplied by the source. -/
namespace No.EventText.Subject
set_option autoImplicit false
open Explicit (Raw)

abbrev Aliases := List (String × Raw × List String)
private abbrev ByName := Std.HashMap String (Raw × List String)
private abbrev Symbols := Std.HashMap String Symbol

-- Match an exact header key, without resolving or opening a qualifier.
private def aliasKey (x : String) : Bool :=
  LFSyntax.constantName x || match x.splitOn "::" with
    | [m,n] => x == m ++ "::" ++ n && LFSyntax.identifier m && LFSyntax.constantName n
    | _ => false

-- SignaturePrefix starts with ["int","nat"] and reverses the atom
-- list when constructing a Header. Nullary declarations follow the
-- builtins. Their symbol in Subject.types has kind type and no tags.
def aliasNames (h : Header) : List String :=
  (h.atoms.drop 2 ++ h.families.map Prod.fst).filter aliasKey

theorem mem_aliasNames {h : Header} {x : String} :
    x ∈ aliasNames h ↔
      (x ∈ h.atoms.drop 2 ∨ x ∈ h.families.map Prod.fst) ∧ LFReference.Valid x := by
  rw [aliasNames,List.mem_filter,List.mem_append]
  apply and_congr_right
  intro _
  unfold aliasKey
  rw [Bool.or_eq_true_iff]
  constructor
  · rintro (localKey|foreign)
    · exact .inl localKey
    split at foreign <;> try contradiction
    simp only [Bool.and_eq_true,beq_iff_eq] at foreign
    exact .inr ⟨_,_,foreign.1.1,foreign.1.2,foreign.2⟩
  · rintro (localKey|⟨m,n,rfl,owner,decl⟩)
    · exact .inl localKey
    exact .inr (by simp [LFReference.split owner decl,owner,decl])

#print axioms mem_aliasNames

private def addAlias (names : Std.HashSet String) (m : ByName)
    (entry : String × Raw × List String) : Option ByName := do
  guard (entry.1 ∈ names ∧ entry.1 ∉ m)
  return m.insert entry.1 entry.2

private def aliasTable (h : Header) (aliases : Aliases) : Option ByName :=
  aliases.foldlM (addAlias (.ofList (aliasNames h))) ∅

private theorem aliasTable_ok {h : Header} {aliases : Aliases} {m : ByName}
    (hit : aliasTable h aliases = some m) :
    (aliases.map Prod.fst).Nodup ∧ (aliases.map Prod.fst) ⊆ aliasNames h ∧
      ∀ name data, m[name]? = some data ↔ (name,data) ∈ aliases := by
  suffices ∀ (xs : Aliases) (t : ByName), aliasTable h xs.reverse = some t →
      (xs.reverse.map Prod.fst).Nodup ∧ (xs.reverse.map Prod.fst) ⊆ aliasNames h ∧
        ∀ name data, t[name]? = some data ↔ (name,data) ∈ xs.reverse by
    simpa using this aliases.reverse m (by simpa using hit)
  intro xs
  induction xs with
  | nil =>
    intro t done
    cases done
    simp
  | cons e xs ih =>
    intro t done
    rw [List.reverse_cons] at done ⊢
    simp only [aliasTable,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure] at done
    obtain ⟨old,prior,put⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨nd,within,lookup⟩ := ih old prior
    simp [addAlias,guard,Option.bind_eq_some_iff] at put
    obtain ⟨⟨family,fresh⟩,rfl⟩ := put
    have absent : e.1 ∉ xs.reverse.map Prod.fst := by
      rintro mem
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
      apply fresh
      rw [← eq,Std.HashMap.mem_iff_isSome_getElem?,(lookup x.1 x.2).mpr hx]
      rfl
    rw [List.map_append]
    refine ⟨List.nodup_append.mpr ⟨nd,by simp,?_⟩,?_,?_⟩
    · intro k hk l hl eq
      exact absent (by rwa [eq.trans (List.mem_singleton.mp hl)] at hk)
    · intro k hk
      rcases List.mem_append.mp hk with a|b
      · exact within a
      simpa [List.mem_singleton.mp b] using family
    · intro k v
      simp only [Std.HashMap.getElem?_insert,beq_iff_eq]
      rcases e with ⟨a,u⟩
      dsimp only at absent ⊢
      by_cases eq : a = k
      · subst k
        have miss : (a,v) ∉ xs.reverse := fun he => absent (List.mem_map.mpr ⟨_,he,rfl⟩)
        simp [miss,eq_comm]
      · simp [eq,Ne.symm eq,lookup]

private def aliasLine (table : Symbols) (m : ByName) (s : State) (text : String) :
    Option State := do
  guard (text ∉ s.seen)
  let fields := text.splitOn " "
  match fields with
  | ["def",name,ty,node] =>
    let i ← number ty
    let j ← number node
    let body ← m[name]?
    guard (text = s!"def {name} {i} {j}" ∧ j < s.nodes.size ∧ s.inspect j = some body)
    s.declare table text name i [] [j+1]
  | ["const",name,ty] =>
    let i ← number ty
    guard (text = s!"const {name} {i}" ∧ name ∉ m)
    s.declare table text name i [] []
  | _ => s.syntaxRow text fields

private def aliasScan (table : Symbols) (m : ByName) (rows : List String) : Option State :=
  rows.foldlM (aliasLine table m) {}

def AliasRow (aliases : Aliases) (s : State) (line : String) (d : Declaration) : Prop :=
  (line = s!"const {d.name} {d.atTy}" ∧ d.name ∉ aliases.map Prod.fst) ∨
    ∃ j body, line = s!"def {d.name} {d.atTy} {j}" ∧
      j < d.address ∧ (d.name,body) ∈ aliases ∧ s.inspect j = some body

private theorem aliasLine_ok {h : Header} {aliases : Aliases} {m : ByName}
    {table : Symbols} {s out : State} {text : String}
    (index : aliasTable h aliases = some m) (hit : aliasLine table m s text = some out) :
    text ∉ s.seen ∧ out.seen = s.seen.insert text ∧ out.nodes.size = s.nodes.size+1 ∧
      ∀ d ∈ out.decls, d ∈ s.decls ∨ (d.address = s.nodes.size ∧ d.atTy < d.address ∧
        d.info = [] ∧ table[d.name]? = some d.symbol ∧
        s.inspect d.atTy = some (d.symbol.ty,d.symbol.binders) ∧ AliasRow aliases s text d) := by
  have lookup := (aliasTable_ok index).2.2
  unfold aliasLine at hit
  obtain ⟨_,fresh,hit⟩ := Option.bind_eq_some_iff.mp hit
  refine ⟨by simpa [guard] using fresh,?_⟩
  dsimp only at hit
  split at hit
  · obtain ⟨i,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨j,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨body,registered,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,good,done⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨size,_,_,symbol,reg,lt,ty,decls⟩ := State.declare_ok done
    simp [guard] at good
    refine ⟨?_,size,?_⟩
    · simp [State.declare,guard,Option.bind_eq_some_iff] at done
      obtain ⟨_,_,_,_,rfl⟩ := done
      rfl
    intro d mem
    rw [decls] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .inr ⟨rfl,lt,rfl,reg,ty,.inr ⟨j,body,good.1,good.2.1,
        (lookup _ _).mp registered,good.2.2⟩⟩
    exact .inl old
  · obtain ⟨i,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,good,done⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨size,_,_,symbol,reg,lt,ty,decls⟩ := State.declare_ok done
    simp [guard] at good
    refine ⟨?_,size,?_⟩
    · simp [State.declare,guard,Option.bind_eq_some_iff] at done
      obtain ⟨_,_,_,_,rfl⟩ := done
      rfl
    intro d mem
    rw [decls] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · refine .inr ⟨rfl,lt,rfl,reg,ty,.inl ⟨good.1,?_⟩⟩
      intro mem
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
      apply good.2
      dsimp only at eq
      rw [← eq,Std.HashMap.mem_iff_isSome_getElem?,(lookup x.1 x.2).mpr hx]
      rfl
    exact .inl old
  · obtain ⟨size,_,decls⟩ := State.syntax_ok hit
    refine ⟨?_,size,fun _ mem => .inl (decls ▸ mem)⟩
    simp [State.syntaxRow,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,_,_,_,rfl⟩ := hit
    rfl

def scanAliases (h : Header) (aliases : Aliases) (rows : List String) : Option State := do
  let table ← types h
  let m ← aliasTable h aliases
  aliasScan table m rows

structure AliasDeclared (h : Header) (aliases : Aliases) (rows : List String)
    (d : Declaration) : Prop where
  earlier : d.atTy < d.address
  info : d.info = []
  registered : ∃ table, types h = some table ∧ table[d.name]? = some d.symbol
  source : ∃ line prior, rows[d.address]? = some line ∧
    scanAliases h aliases (rows.take d.address) = some prior ∧
    prior.inspect d.atTy = some (d.symbol.ty,d.symbol.binders) ∧ AliasRow aliases prior line d

private structure Scanned (h : Header) (aliases : Aliases) (rows : List String)
    (s : State) : Prop where
  size : s.nodes.size = rows.length
  unique : rows.Nodup
  seen : ∀ row ∈ rows, row ∈ s.seen
  declared : ∀ d ∈ s.decls, d.address < rows.length ∧ AliasDeclared h aliases rows d

private theorem aliasScan_ok {h : Header} {aliases : Aliases} {rows : List String}
    {m : ByName} {table : Symbols} {s : State}
    (lookup : types h = some table) (index : aliasTable h aliases = some m)
    (hit : aliasScan table m rows = some s) : Scanned h aliases rows s := by
  suffices ∀ (xs : List String) (t : State), aliasScan table m xs.reverse = some t →
      Scanned h aliases xs.reverse t by
    simpa using this rows.reverse s (by simpa using hit)
  intro xs
  induction xs with
  | nil =>
    intro t ok
    cases ok
    exact ⟨rfl,by simp,by simp,by simp⟩
  | cons row xs ih =>
    intro t ok
    rw [List.reverse_cons] at ok ⊢
    simp only [aliasScan,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure] at ok
    obtain ⟨prior,before,after⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨len,unique,seen,previous⟩ := ih prior before
    obtain ⟨fresh,add,size,current⟩ := aliasLine_ok index after
    constructor
    · simp [size,len]
    · refine List.nodup_append.mpr ⟨unique,by simp,?_⟩
      intro a ha b hb eq
      exact fresh (seen row (by rwa [eq.trans (List.mem_singleton.mp hb)] at ha))
    · intro a ha
      rw [add,Std.HashSet.mem_insert]
      rcases List.mem_append.mp ha with old|last
      · exact .inr (seen a old)
      exact .inl (beq_iff_eq.mpr (List.mem_singleton.mp last).symm)
    · intro d mem
      rcases current d mem with old | ⟨atSlot,lt,info,reg,ty,source⟩
      · obtain ⟨bound,decl⟩ := previous _ old
        obtain ⟨line,st,atLine,scanned,kind,entry⟩ := decl.source
        exact ⟨by simp only [List.length_append,List.length_singleton]; omega,
          decl.earlier,decl.info,decl.registered,line,st,
          by rw [List.getElem?_append_left bound]; exact atLine,
          by rw [List.take_append_of_le_length (Nat.le_of_lt bound)]; exact scanned,
          kind,entry⟩
      · rw [len] at atSlot
        refine ⟨by simp [atSlot],lt,info,⟨table,lookup,reg⟩,row,prior,by simp [atSlot],?_,ty,source⟩
        rw [atSlot,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
        exact Option.bind_eq_some_iff.mpr ⟨table,lookup,
          Option.bind_eq_some_iff.mpr ⟨m,index,before⟩⟩

-- Trace just the caller's dependencies, keeping the graph's original
-- addresses. Variables may also occur inside a goal or an alias body.
def callerRows (rows : List String) (order : Array Visit) (term : Nat) :
    Option (Array TermRow) := do
  let source := rows.toArray
  let mut out := Array.replicate source.size TermRow.omitted
  let mut live := Std.HashSet.ofList [term+1]
  for offset in [:source.size] do
    let i := source.size - 1 - offset
    if live.contains (i+1) then
      let fields := (← source[i]?).splitOn " "
      match fields with
      | ["var",_] | ["lam",_] | ["fst",_] | ["snd",_] | ["app",_,_] | ["pair",_,_] =>
        out := out.setIfInBounds i (.syntaxRow fields)
        for j in (← order[i]?).children do live := live.insert j
      | _ => failure
  return out

structure AliasRead (h : Header) (aliases : Aliases) (dag : String)
    (inspected : Graph) (g : EventText.Graph) : Prop where
  empty : h.objects = [] ∧ h.data = []
  distinct : (aliases.map Prod.fst).Nodup
  eligible : (aliases.map Prod.fst) ⊆ aliasNames h
  name : inspected.name = h.name
  goal : inspected.goal = h.target.dataRaw
  binders : inspected.binders = visibility h.target
  termBinders : inspected.termBinders = []
  expanded : g.expand 256 g.root = some inspected.term
  objects : g.objects = []
  footer : ∃ rows a b s projected,
    split dag = some (rows,["bind",h.name,toString a,toString b]) ∧
    rows.length ≤ 16384 ∧ rows.Nodup ∧ scanAliases h aliases rows = some s ∧
    postorder s.order [a+1,b+1] = true ∧
    s.inspect a = some (inspected.goal,inspected.binders) ∧
    s.inspect b = some (inspected.term,[]) ∧
    inspected.declarations = s.decls.reverse ∧
    (∀ d ∈ inspected.declarations, AliasDeclared h aliases rows d) ∧
    callerRows rows s.order b = some projected ∧
    termGraph h projected [] (b+1) = some g ∧ g.root = b+1

private theorem canonical {text : String} {i : Nat} (hit : number text = some i) :
    text = toString i := by
  simp [number,guard,Option.bind_eq_some_iff] at hit
  exact hit.2.2

private def requireAlias (p : Prop) [Decidable p] : Option (PLift p) :=
  if ok : p then some ⟨ok⟩ else none

private def parseAliases (h : Header) (aliases : Aliases) (dag : String) :
    Option {out : Graph × EventText.Graph // AliasRead h aliases dag out.1 out.2} := do
  let ⟨(rows,footer),splitAt⟩ ← (split dag).attach
  let ["bind",who,goal,term] := footer | failure
  let ⟨allowed⟩ ← requireAlias (h.objects.isEmpty ∧ h.data.isEmpty ∧ who = h.name ∧
    LFSyntax.constantName who ∧ rows.length ≤ 16384)
  let ⟨table,registered⟩ ← (types h).attach
  let ⟨m,index⟩ ← (aliasTable h aliases).attach
  let ⟨s,done⟩ ← (aliasScan table m rows).attach
  let ⟨a,ga⟩ ← (number goal).attach
  let ⟨b,gb⟩ ← (number term).attach
  let ⟨order⟩ ← requireAlias (postorder s.order [a+1,b+1])
  let ⟨target⟩ ← requireAlias (s.inspect a = some (h.target.dataRaw,visibility h.target))
  let ⟨(value,tags),atTerm⟩ ← (s.inspect b).attach
  let ⟨noTags⟩ ← requireAlias (tags = [])
  let ⟨projected,kept⟩ ← (callerRows rows s.order b).attach
  let ⟨g,read⟩ ← (termGraph h projected [] (b+1)).attach
  let ⟨checked⟩ ← requireAlias (g.root = b+1 ∧ g.objects = [] ∧ g.expand 256 g.root = some value)
  let actual : Graph := ⟨who,h.target.dataRaw,visibility h.target,value,tags,s.decls.reverse⟩
  have scanned := aliasScan_ok registered index done
  have names := aliasTable_ok index
  return ⟨(actual,g),by
    obtain ⟨objects,data,rfl,_,bound⟩ := allowed
    obtain rfl := noTags
    exact ⟨by simpa using And.intro objects data,names.1,names.2.1,rfl,rfl,rfl,rfl,
      checked.2.2,checked.2.1,rows,a,b,s,projected,
      by rw [← canonical ga,← canonical gb]; exact splitAt,bound,scanned.unique,
      Option.bind_eq_some_iff.mpr ⟨table,registered,Option.bind_eq_some_iff.mpr ⟨m,index,done⟩⟩,
      order,target,atTerm,rfl,fun d mem => (scanned.declared d (List.mem_reverse.mp mem)).2,
      kept,read,checked.1⟩⟩

def readAliases (h : Header) (aliases : Aliases) (dag : String) :
    Option (Graph × EventText.Graph) :=
  (parseAliases h aliases dag).map Subtype.val

theorem readAliases_ok {h : Header} {aliases : Aliases} {dag : String}
    {inspected : Graph} {g : EventText.Graph} (hit : readAliases h aliases dag = some (inspected,g)) :
    AliasRead h aliases dag inspected g := by
  obtain ⟨⟨_,ok⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ok

#print axioms readAliases
#print axioms readAliases_ok
end No.EventText.Subject
