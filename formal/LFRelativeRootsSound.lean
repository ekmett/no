import LFRelativeRoots

/- Bindings do not increment the syntax address. Earlier declarations
   and root offsets are recovered at their actual points in the scan. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)
open EventText (number postorder)
open EventText.Subject (State Declaration Symbol)
open Roots

variable {s : Schedule} {table : SymbolTable} {st out : Buffer} {text dag name : String} {item : Item}
  {i a b : Nat} {sym : Symbol} {r : Root} {d : Declaration} {next : State}

-- The two submitted addresses are checked before the next source
-- slot is opened. Binder visibility is part of the original goal.
structure Bound (s : Schedule) (st : Buffer) (item : Item) (r : Root) : Prop where
  due : ∃ rest, st.pending = r.ordinal :: rest
  exact : (∃ e : Entry, s.decls[r.ordinal]? = some e ∧ item.annotation = none ∧
    item.text.splitOn " " = ["bind",e.name,toString r.goal,toString r.value] ∧
    st.graph.inspect r.goal = some (r.actual,e.binders) ∧ r.actual = e.ty) ∨
    (∃ q : Query, s.decls.length ≤ r.ordinal ∧ s.queries[r.ordinal-s.decls.length]? = some q ∧
      item.annotation = some q.pattern ∧
      item.text.splitOn " " = ["check",toString r.goal,toString r.value] ∧
      st.graph.inspect r.goal = some (r.actual,[]) ∧ (q.arity = 0 → r.actual = q.goal))
  body : ∃ tags, st.graph.inspect r.value = some (r.term,tags) ∧ consumeTags r.term tags = some []
  closed : Syntax.closedComparisons s.decls.toArray r.ordinal r.actual ∧
    Syntax.closedComparisons s.decls.toArray r.ordinal r.term
  size : r.frontier = st.graph.nodes.size
  boundary : r.frontier = max (frontier st) (max (r.goal+1) (r.value+1))

def Spelling (s : Schedule) (st : Buffer) (text : String) (d : Declaration) :=
  (text.splitOn " " = ["const",d.name,toString d.atTy] ∧ d.name ≠ "void" ∧
    ∀ j, d.symbol.head = .atom (j+3) → j ∉ s.targets) ∨
  ∃ b < d.address, text.splitOn " " = ["def",d.name,toString d.atTy,toString b] ∧
    ((d.name = "void" ∧ st.graph.inspect b = some (voidBody,["pi"])) ∨
      ∃ prior ∈ st.previous, d.symbol.head = .atom (prior.ordinal+3) ∧
        prior.goal = d.atTy ∧ prior.value = b)

structure Registered (s : Schedule) (table : SymbolTable) (st : Buffer)
    (text : String) (d : Declaration) : Prop where
  address : d.address = st.graph.nodes.size
  symbol : (withComparisons table)[d.name]? = some d.symbol
  active : ∃ i rest, st.pending = i::rest ∧ ∀ j, d.symbol.head = .atom (j+3) → j < min i s.decls.length
  metadata : d.info = []
  earlier : d.atTy < d.address
  checked : st.graph.inspect d.atTy = some (d.symbol.ty,d.symbol.binders)
  origin : Spelling s st text d

private theorem digits (num : number text = some i) : text = toString i := by
  simp [number,guard,Option.bind_eq_some_iff] at num
  exact num.2.2

private theorem closed {more : List Nat} {x y : String}
    (due : st.pending = i :: more) (mark : item.annotation = none)
    (row : item.text.splitOn " " = ["bind",name,x,y])
    (ax : number x = some a) (by' : number y = some b)
    (hit : close (context s table) st i name a b = some r) :
    r.ordinal = i ∧ Bound s st item r := by
  simp [close,finish,context,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨e,here,⟨rfl,_⟩,lim,actual,shape,root,⟨rfl,same⟩,t,tags,val,check,closed,rfl⟩ := hit
  exact ⟨rfl,⟨more,due⟩,.inl ⟨e,here,mark,by simp [row,digits ax,digits by'],root,same⟩,
    ⟨tags,val,check⟩,closed,rfl,by simpa using lim⟩

private theorem answered {more : List Nat} {line x y : String}
    (due : st.pending = i :: more) (mark : item.annotation = some line)
    (row : item.text.splitOn " " = ["check",x,y])
    (ax : number x = some a) (by' : number y = some b)
    (hit : answer (context s table) st i line a b = some r) :
    r.ordinal = i ∧ Bound s st item r := by
  simp [answer,finish,context,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨late,q,here,rfl,lim,actual,shape,root,⟨rfl,same⟩,t,tags,val,check,closed,rfl⟩ := hit
  exact ⟨rfl,⟨more,due⟩,.inr ⟨q,late,here,mark,by simp [row,digits ax,digits by'],root,same⟩,
    ⟨tags,val,check⟩,closed,rfl,by simpa using lim⟩

private theorem change (hit : step (context s table) st item = some out) :
    (∃ i more r, st.pending = i::more ∧ r.ordinal = i ∧ Bound s st item r ∧
      ∃ left, out = remember st r more left item.annotation.isNone) ∨
    (∃ i more g, st.pending = i::more ∧ item.annotation = none ∧
      node (context s table) st (min i s.decls.length) item.text = some g ∧
      ∃ left, out = {st with graph := g, remaining := left}) := by
  unfold step at hit
  split at hit <;> try contradiction
  rename_i i more due
  obtain ⟨left,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit
  · rename_i name x y mark row
    obtain ⟨a,ax,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨b,by',hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨r,made,done⟩ := Option.bind_eq_some_iff.mp hit
    have h := closed due mark row ax by' made
    exact .inl ⟨_,_,r,due,h.1,h.2,left,by rw [mark]; exact (Option.some.inj done).symm⟩
  · rename_i line x y mark row
    obtain ⟨a,ax,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨b,by',hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨r,made,done⟩ := Option.bind_eq_some_iff.mp hit
    have h := answered due mark row ax by' made
    exact .inl ⟨_,_,r,due,h.1,h.2,left,by rw [mark]; exact (Option.some.inj done).symm⟩
  · rename_i mark _
    obtain ⟨g,read,done⟩ := Option.bind_eq_some_iff.mp hit
    exact .inr ⟨_,_,g,due,mark,by simpa [context] using read,left,(Option.some.inj done).symm⟩
  · contradiction

private def indices (st : Buffer) := st.previous.reverse.map Root.ordinal ++ st.pending

private theorem indices_step (hit : step (context s table) st item = some out) :
    indices out = indices st := by
  rcases change hit with ⟨i,more,r,due,eq,_,_,rfl⟩|⟨_,_,_,_,_,_,_,rfl⟩
  · simp [indices,due,eq,remember]
  rfl

private theorem indices_fold {lines : List Item}
    (ok : lines.foldlM (step (context s table)) st = some out) :
    indices out = indices st := by
  induction lines generalizing st with
  | nil => cases ok; rfl
  | cons t ts ih =>
    obtain ⟨v,one,more⟩ := Option.bind_eq_some_iff.mp ok
    exact (ih more).trans (indices_step one)

theorem read_slots {roots : List Root} (ok : read s dag = some roots) :
    roots.map Root.ordinal = s.slots := by
  obtain ⟨v,ready,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp [readState,guard,Option.bind_eq_some_iff] at ready
  obtain ⟨lines,_,_,events,_,table,_,hit,empty,_⟩ := ready
  simpa [indices,empty] using indices_fold hit


-- Completing a query records its proof in the postorder but never
-- installs a source binding, even when several queries share a root.
theorem readState_no_query (hit : readState s dag = some out)
    (late : s.decls.length ≤ i) : out.known.val[i]? = none := by
  have keep (rows : List Item) (b : Buffer) (symbols : SymbolTable) (empty : b.known.val[i]? = none)
      (run : rows.foldlM (step (context s symbols)) b = some out) :
      out.known.val[i]? = none := by
    induction rows generalizing b with
    | nil => cases run; exact empty
    | cons item rest ih =>
      obtain ⟨mid,single,tail⟩ := Option.bind_eq_some_iff.mp run
      apply ih _ _ tail
      rcases change single with ⟨_,_,_,_,_,bound,_,rfl⟩ | ⟨_,_,_,_,_,_,_,rfl⟩
      · rcases bound.exact with ⟨e,slot,plain,_⟩ | ⟨_,_,_,mark,_⟩
        · have lt := (List.getElem?_eq_some_iff.mp slot).choose
          simp only [remember,plain,Option.isNone_none,if_true,Std.HashMap.getElem?_insert]
          split
          · rename_i eq
            have := beq_iff_eq.mp eq
            omega
          exact empty
        · simpa [remember,mark] using empty
      exact empty
  simp [readState,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,events,_,symbols,_,run,_⟩ := hit
  exact keep events {pending := s.slots} symbols (by simp) run

#print axioms readState_no_query

private theorem extra_def {deps : List Nat}
    (ok : extra (context s table) st sym name a (some b) = some deps) :
    b < st.graph.nodes.size ∧
      ((name = "void" ∧ st.graph.inspect b = some (voidBody,["pi"])) ∨
      ∃ prior ∈ st.previous, sym.head = .atom (prior.ordinal+3) ∧
        prior.goal = a ∧ prior.value = b) := by
  rw [extra] at ok
  obtain ⟨_,bound,ok⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨by simpa [guard] using bound,?_⟩
  split at ok
  next yes =>
    left
    exact ⟨yes,by simpa [guard] using (Option.bind_eq_some_iff.mp ok).choose_spec.1⟩
  next no =>
    right
    split at ok <;> try contradiction
    rename_i i shape
    obtain ⟨prior,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨mem,eq⟩ := st.known.property i prior h
    refine ⟨prior,mem,by rw [eq,shape],?_⟩
    simpa [guard] using (Option.bind_eq_some_iff.mp ok).choose_spec.1

private theorem declared {body : Option Nat} {more : List Nat}
    (due : st.pending = i::more)
    (row : text.splitOn " " = match body with
      | none => ["const",name,toString a]
      | some n => ["def",name,toString a,toString n])
    (ok : declare (context s table) st (min i s.decls.length) text name a body = some next) :
    next.nodes.size = st.graph.nodes.size+1 ∧
    ∃ d, next.decls = d::st.graph.decls ∧ Registered s table st text d := by
  unfold declare at ok
  obtain ⟨symbol,got,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,allowed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨deps,dep,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨size,_,_,actual,get,lt,inspected,eq⟩ := State.declare_ok ok
  cases Option.some.inj (get.symm.trans got)
  refine ⟨size,_,eq,rfl,get,⟨_,_,due,?_⟩,rfl,lt,inspected,?_⟩
  · intro j h
    change symbol.head = .atom (j+3) at h
    simpa [guard,earlier,h] using allowed
  cases body with
  | some n =>
    have info := extra_def dep
    exact .inr ⟨_,info.1,row,info.2⟩
  | none =>
    simp [extra,guard,Option.bind_eq_some_iff] at dep
    refine .inl ⟨row,dep.1.1,?_⟩
    intro j h
    change symbol.head = .atom (j+3) at h
    simpa [ordinary,h,context,Std.HashSet.contains_iff_mem] using dep.1.2

private theorem added {more : List Nat} (due : st.pending = i::more)
    (ok : node (context s table) st (min i s.decls.length) text = some next) :
    next.nodes.size = st.graph.nodes.size+1 ∧
      (next.decls = st.graph.decls ∨
       ∃ d, next.decls = d::st.graph.decls ∧ Registered s table st text d) := by
  unfold node at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · cases ok; exact ⟨Array.size_push _,.inl rfl⟩
  split at ok
  · rename_i name x row
    obtain ⟨j,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact (declared due (by rw [row,digits hit]) ok).imp id Or.inr
  · rename_i name x y row
    obtain ⟨j,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨k,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact (declared due (by rw [row,digits hit,digits read]) ok).imp id Or.inr
  · obtain ⟨size,_,same⟩ := State.syntax_ok ok
    exact ⟨size,.inl same⟩


variable {lines : List Item}

private theorem prefix_scan
    (run : lines.foldlM (step (context s table)) st = some out) :
    st.previous.reverse <+: out.previous.reverse ∧
    out.graph.nodes.size + out.previous.length =
      st.graph.nodes.size + st.previous.length + lines.length := by
  induction lines generalizing st with
  | nil => cases run; simp
  | cons text lines ih =>
    obtain ⟨v,one,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨pre,count⟩ := ih rest
    rcases change one with ⟨i,xs,r,_,_,_,_,rfl⟩|⟨i,xs,g,due,_,h,_,rfl⟩
    · refine ⟨List.IsPrefix.trans ?_ pre,?_⟩
      · simp [remember]
      · simp only [remember,List.length_cons] at count ⊢; omega
    obtain ⟨len,_⟩ := added due h
    exact ⟨pre,by simp only [List.length_cons,len] at count ⊢; omega⟩

-- Locate each accepted item in the input, with its actual reader
-- state immediately before that line and the later suffix still open.
private theorem origin {P : Buffer → Prop} {Q : Buffer → Item → Prop}
    (first : Buffer) (run : lines.foldlM (step (context s table)) first = some out)
    (each : ∀ u v line, step (context s table) u line = some v →
      P v → P u ∨ Q u line) (present : P out) :
    P first ∨ ∃ pre line more u, lines = pre ++ line::more ∧
      pre.foldlM (step (context s table)) first = some u ∧
      (line::more).foldlM (step (context s table)) u = some out ∧ Q u line := by
  induction lines generalizing first with
  | nil => cases run; exact .inl present
  | cons x xs ih =>
    obtain ⟨v,h,rest⟩ := Option.bind_eq_some_iff.mp run
    rcases ih v rest with prev|⟨pre,line,more,u,eq,before,after,ok⟩
    · rcases each first v x h prev with old|hit
      · exact .inl old
      · exact .inr ⟨[],x,xs,first,rfl,rfl,run,hit⟩
    · exact .inr ⟨x::pre,line,more,u,by simp [eq],Option.bind_eq_some_iff.mpr ⟨v,h,before⟩,after,ok⟩

structure AtLine (s : Schedule) (table : SymbolTable) (lines : List Item)
    (roots : List Root) (st : Buffer) (text : Item) : Prop where
  before : ∃ pre more, lines = pre ++ text::more ∧
    pre.foldlM (step (context s table)) {pending := s.slots} = some st ∧
    pre.length = st.graph.nodes.size + st.previous.length
  prior : st.previous.reverse <+: roots
  slots : st.previous.reverse.map Root.ordinal ++ st.pending = s.slots

private theorem located {P : Buffer → Prop} {Q : Buffer → Item → Prop}
    (run : lines.foldlM (step (context s table)) {pending := s.slots} = some out)
    (each : ∀ u v line, step (context s table) u line = some v →
      P v → P u ∨ Q u line)
    (absent : ¬ P {pending := s.slots}) (present : P out) :
    ∃ u line, AtLine s table lines out.previous.reverse u line ∧ Q u line := by
  obtain ⟨pre,line,more,u,eq,before,after,hit⟩ :=
    (origin _ run each present).resolve_left absent
  have len := (prefix_scan before).2
  exact ⟨u,line,⟨⟨pre,more,eq,before,by simpa using len.symm⟩,
    (prefix_scan after).1,by simpa [indices] using indices_fold before⟩,hit⟩


private theorem bound_at
    (run : lines.foldlM (step (context s table)) {pending := s.slots} = some out)
    (mem : r ∈ out.previous.reverse) :
    ∃ st text, AtLine s table lines out.previous.reverse st text ∧ Bound s st text r := by
  apply located (P := fun b => r ∈ b.previous) run _ (by simp) (List.mem_reverse.mp mem)
  intro u v line h member
  rcases change h with ⟨_,_,_,_,_,row,_,rfl⟩|⟨_,_,_,_,_,_,_,rfl⟩
  · rcases List.mem_cons.mp member with rfl|old
    · exact .inr row
    exact .inl old
  exact .inl member

private theorem registered_at
    (run : lines.foldlM (step (context s table)) {pending := s.slots} = some out)
    (mem : d ∈ out.graph.decls) :
    ∃ st text, AtLine s table lines out.previous.reverse st text ∧ text.annotation = none ∧ Registered s table st text.text d := by
  apply located (P := fun b => d ∈ b.graph.decls) run _ (by simp) mem
  intro u v line h member
  rcases change h with ⟨_,_,_,_,_,_,_,rfl⟩|⟨_,_,g,due,plain,read,_,rfl⟩
  · exact .inl member
  change d ∈ g.decls at member
  rcases (added due read).2 with eq|⟨_,eq,facts⟩
  · rw [eq] at member; exact .inl member
  rw [eq] at member
  rcases List.mem_cons.mp member with rfl|old
  · exact .inr ⟨plain,facts⟩
  exact .inl old

-- Render each annotated event back to its two physical lines,
-- in particular without permitting intervening syntax rows.
private theorem original {raw : List String} {rev : List Item}
    (hit : items raw rev = some lines) :
    lines.flatMap Item.lines = rev.reverse.flatMap Item.lines ++ raw := by
  induction raw,rev using items.induct with
  | case1 rev => simp [items] at hit; simp [← hit]
  | case2 line rev yes => simp [items,yes] at hit
  | case3 line rev yes check rest ih =>
    rw [items,if_pos yes] at hit
    simpa only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc,
      Item.lines,List.cons_append,List.nil_append] using ih hit
  | case4 line more rev no ih =>
    have step : items more (⟨line,none⟩::rev) = some lines := by
      cases more <;> rw [items,if_neg no] at hit <;> exact hit
    simpa only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc,
      Item.lines,List.cons_append,List.nil_append] using ih step

structure Authenticated (s : Schedule) (dag : String) (roots : List Root) : Prop where
  slots : roots.map Root.ordinal = s.slots
  some : roots ≠ []
  rows : ∃ raw lines table st,
    EventText.tableBody "NO-LF-1" dag 262144 = .some raw ∧ raw.length ≤ 16384 ∧
    items raw [] = .some lines ∧ lines.flatMap Item.lines = raw ∧
    dictionary (source s) = .some table ∧
    lines.foldlM (step (context s table)) {pending := s.slots} = .some st ∧
    st.previous.reverse = roots ∧ st.pending = [] ∧
    st.graph.nodes.size + roots.length = lines.length ∧
    postorder st.graph.order (order roots) ∧
    (∀ r ∈ roots, ∃ prior item, AtLine s table lines roots prior item ∧ Bound s prior item r) ∧
    (∀ d ∈ st.graph.decls, ∃ prior item, AtLine s table lines roots prior item ∧
      item.annotation = none ∧ Registered s table prior item.text d)

theorem authenticated {roots : List Root} (ok : read s dag = some roots) :
    Authenticated s dag roots := by
  have slots := read_slots ok
  obtain ⟨v,ready,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp [readState,guard,Option.bind_eq_some_iff] at ready
  obtain ⟨raw,input,⟨size,many,_⟩,lines,paired,table,known,hit,empty,schedule⟩ := ready
  refine ⟨slots,?_,raw,lines,table,v,input,size,paired,by simpa using original paired,
    known,hit,rfl,empty,?_,schedule,fun _ => bound_at hit,fun _ => registered_at hit⟩
  · intro absent
    rw [absent] at slots
    rcases many with count | queries
    · simp [←slots] at count
    · simp [Schedule.slots] at slots
      simp_all
  · simpa using (prefix_scan hit).2

-- A terminal query is checked in place. Recover the exact adjacent
-- lines and both inspected nodes at this query's position.
theorem Authenticated.answer {roots : List Root} {q : Query}
    (auth : Authenticated s dag roots) (requested : s.queries[i]? = .some q) :
    ∃ r, roots[s.targets.length+i]? = .some r ∧ r.ordinal = s.decls.length + i ∧
    ∃ raw pre check post st tags,
      EventText.tableBody "NO-LF-1" dag 262144 = .some raw ∧
      raw = pre ++ q.pattern :: check :: post ∧
      check.splitOn " " = ["check",toString r.goal,toString r.value] ∧
      (st : Buffer).graph.inspect r.goal = .some (r.actual,[]) ∧
      (q.arity = 0 → r.actual = q.goal) ∧
      st.graph.inspect r.value = .some (r.term,tags) ∧ consumeTags r.term tags = .some [] := by
  have present : (roots.map Root.ordinal)[s.targets.length+i]? = .some (s.decls.length+i) := by
    have lt := (List.getElem?_eq_some_iff.mp requested).choose
    rw [auth.slots,Schedule.slots,List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left,List.getElem?_range' lt,Nat.one_mul]
  rw [List.getElem?_map] at present
  obtain ⟨r,atRoot,slot⟩ := Option.map_eq_some_iff.mp present
  obtain ⟨raw,lines,table,st,input,_,_,same,_,_,_,_,_,_,all,_⟩ := auth.rows
  obtain ⟨prior,item,atLine,bound⟩ := all r (List.mem_of_getElem? atRoot)
  obtain ⟨pre,post,eq,_⟩ := atLine.before
  obtain ⟨tags,val,rest⟩ := bound.body
  rcases bound.exact with ⟨e,hit,_⟩ | ⟨q',_,hit,annotation,check,goal,ground⟩
  · have := (List.getElem?_eq_some_iff.mp hit).choose
    omega
  rw [slot,Nat.add_sub_cancel_left] at hit
  cases Option.some.inj (requested.symm.trans hit)
  refine ⟨r,atRoot,slot,raw,pre.flatMap Item.lines,item.text,post.flatMap Item.lines,prior,tags,
    input,?_,check,goal,ground,val,rest⟩
  rw [←same,eq,List.flatMap_append,List.flatMap_cons]
  simp [Item.lines,annotation]

#print axioms Authenticated.answer

-- Comparison constants retain both written arrow tags at an earlier
-- type address. In particular, neither may be supplied as a definition.
theorem Registered.at_comparison {op : Raw} (row : Registered s table st text d)
    (name : (d.name = "lt" ∧ op = .lt) ∨ (d.name = "ne" ∧ op = .ne)) :
    d.symbol.head = op ∧ d.atTy < d.address ∧
      st.graph.inspect d.atTy = some (Eliminators.comparisonType,["arrow","arrow"]) ∧
      text.splitOn " " = ["const",d.name,toString d.atTy] := by
  have reg := row.symbol
  have symbol : d.symbol = comparison op := by
    rcases name with ⟨lt,rfl⟩ | ⟨ne,rfl⟩
    · simp only [withComparisons,lt,Std.HashMap.getElem?_insert] at reg
      exact (Option.some.inj reg).symm
    · simp only [withComparisons,ne,Std.HashMap.getElem?_insert] at reg
      exact (Option.some.inj reg).symm
  refine ⟨by rw [symbol]; rfl,row.earlier,by rw [row.checked,symbol]; rfl,?_⟩
  rcases row.origin with ⟨line,_⟩ | ⟨_,_,_,link⟩
  · exact line
  rcases link with ⟨void,_⟩ | ⟨_,_,eq,_⟩
  · simp [void] at name
  rw [symbol] at eq
  rcases name with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> contradiction

-- The syntax table and postorder checker both see a leaf. There
-- is no graph-supplied type, child address or declaration to trust.
theorem decide_leaf {ctx : Roots.Context} (ok : node ctx st i "decide" = some next) :
    next.nodes[st.graph.nodes.size]? = some ⟨.decide,1,1⟩ ∧
    next.order[st.graph.order.size]? = some ⟨[],true⟩ ∧ next.decls = st.graph.decls := by
  simp [node,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rfl⟩ := ok
  simp [decision]

#print axioms Registered.at_comparison
#print axioms decide_leaf

-- The declaration index is a mixed source slot. It need not equal
-- the graph address occupied by a const or def row.
theorem Registered.at_user (known : dictionary (source s) = some table)
    (row : Registered s table st text d) {slot : Nat}
    (head : d.symbol.head = .atom (slot+3)) :
    s.decls[slot]? = some ⟨d.name,d.symbol.ty,d.symbol.binders⟩ ∧
    ∃ i more, st.pending = i::more ∧ slot < i := by
  obtain ⟨i,more,h,lt⟩ := row.active
  refine ⟨?_,i,more,h,Nat.lt_of_lt_of_le (lt slot head) (Nat.min_le_left ..)⟩
  have reg := row.symbol
  simp only [withComparisons,Std.HashMap.getElem?_insert] at reg
  split at reg
  · rw [← Option.some.inj reg] at head; contradiction
  split at reg
  · rw [← Option.some.inj reg] at head; contradiction
  have mem := (LFRelative.lookup_iff known _ _).mp reg
  rcases List.mem_append.mp mem with base|user
  · simp [builtinSymbols,intTy,voidTy,widen] at base
    rcases base with ⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩ <;> simp [eq] at head <;> omega
  obtain ⟨⟨e,j⟩,found,pair⟩ := List.mem_map.mp user
  obtain ⟨name,symbol⟩ := Prod.mk.inj pair
  rw [← symbol] at head
  have same : j = slot := Nat.add_right_cancel (Raw.atom.inj head)
  subst j
  rw [← name,← symbol]
  exact List.mem_zipIdx_iff_getElem?.mp found

theorem Registered.previous_root (known : dictionary (source s) = some table)
    (row : Registered s table st text d) {slot : Nat}
    (head : d.symbol.head = .atom (slot+3)) (synth : slot ∈ s.targets) :
    ∃ prior ∈ st.previous, prior.ordinal = slot ∧ prior.goal = d.atTy ∧
      prior.value < d.address ∧
      text.splitOn " " = ["def",d.name,toString prior.goal,toString prior.value] := by
  rcases row.origin with ⟨_,_,plain⟩|⟨body,lt,spelling,link⟩
  · exact False.elim (plain _ head synth)
  rcases link with ⟨void,_⟩|⟨prior,mem,eq,ty,value⟩
  · have reg := row.symbol
    simp [void,withComparisons,Std.HashMap.getElem?_insert] at reg
    have special : table["void"]? = some ⟨voidTy,.universe,[]⟩ :=
      (LFRelative.lookup_iff known _ _).mpr (by simp [Source.symbols,builtinSymbols])
    rw [Option.some.inj (reg.symm.trans special)] at head
    simp [voidTy] at head
  exact ⟨prior,mem,Nat.add_right_cancel (Raw.atom.inj (eq.symm.trans head)),
    ty,by rwa [value],by rwa [ty,value]⟩

#print axioms read_slots
#print axioms authenticated
#print axioms Registered.at_user
#print axioms Registered.previous_root
end No.LFRelative.Sequence
