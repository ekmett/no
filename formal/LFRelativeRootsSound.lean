import LFRelativeRoots

/- Bindings do not increment the syntax address. Earlier declarations
   and root offsets are recovered at their actual points in the scan. -/
namespace No.LFRelative.Sequence
set_option autoImplicit false
open Explicit (Raw)
open EventText (number postorder)
open EventText.Subject (State Declaration Symbol)
open Roots

variable {s : Schedule} {table : SymbolTable} {st out : Buffer} {text dag name : String}
  {i a b : Nat} {sym : Symbol} {r : Root} {d : Declaration} {next : State}

-- The two submitted addresses are checked before the next source
-- slot is opened. Binder visibility is part of the original goal.
structure Bound (s : Schedule) (st : Buffer) (text : String) (r : Root) : Prop where
  due : ∃ rest, st.pending = r.ordinal :: rest
  exact : ∃ e : Entry, s.decls[r.ordinal]? = some e ∧
    text.splitOn " " = ["bind",e.name,toString r.goal,toString r.value] ∧
    st.graph.inspect r.goal = some (e.ty,e.binders)
  body : ∃ tags, st.graph.inspect r.value = some (r.term,tags) ∧ consumeTags r.term tags = some []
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
  symbol : table[d.name]? = some d.symbol
  active : ∃ i rest, st.pending = i::rest ∧ ∀ j, d.symbol.head = .atom (j+3) → j < i
  metadata : d.info = []
  earlier : d.atTy < d.address
  checked : st.graph.inspect d.atTy = some (d.symbol.ty,d.symbol.binders)
  origin : Spelling s st text d

private theorem digits (num : number text = some i) : text = toString i := by
  simp [number,guard,Option.bind_eq_some_iff] at num
  exact num.2.2

private theorem closed {more : List Nat} {x y : String}
    (due : st.pending = i :: more) (row : text.splitOn " " = ["bind",name,x,y])
    (ax : number x = some a) (by' : number y = some b)
    (hit : close (context s table) st i name a b = some r) :
    r.ordinal = i ∧ Bound s st text r := by
  simp [close,context,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨e,here,⟨rfl,_⟩,lim,root,t,tags,val,check,rfl⟩ := hit
  exact ⟨rfl,⟨more,due⟩,⟨e,here,by simp [row,digits ax,digits by'],root⟩,
    ⟨tags,val,check⟩,rfl,by simpa using lim⟩

private theorem change (hit : step (context s table) st text = some out) :
    (∃ i more r, st.pending = i::more ∧ r.ordinal = i ∧ Bound s st text r ∧
      ∃ left, out = remember st r more left) ∨
    (∃ i more g, st.pending = i::more ∧ node (context s table) st i text = some g ∧
      ∃ left, out = {st with graph := g, remaining := left}) := by
  unfold step at hit
  split at hit <;> try contradiction
  rename_i i more due
  obtain ⟨left,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit
  · rename_i name x y row
    obtain ⟨a,ax,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨b,by',hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨r,made,done⟩ := Option.bind_eq_some_iff.mp hit
    have h := closed due row ax by' made
    exact .inl ⟨_,_,r,due,h.1,h.2,left,(Option.some.inj done).symm⟩
  · obtain ⟨g,read,done⟩ := Option.bind_eq_some_iff.mp hit
    exact .inr ⟨_,_,g,due,read,left,(Option.some.inj done).symm⟩

private def indices (st : Buffer) := st.previous.reverse.map Root.ordinal ++ st.pending

private theorem indices_step (hit : step (context s table) st text = some out) :
    indices out = indices st := by
  rcases change hit with ⟨i,more,r,due,eq,_,_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩
  · simp [indices,due,eq,remember]
  rfl

private theorem indices_fold {lines : List String}
    (ok : lines.foldlM (step (context s table)) st = some out) :
    indices out = indices st := by
  induction lines generalizing st with
  | nil => cases ok; rfl
  | cons t ts ih =>
    obtain ⟨v,one,more⟩ := Option.bind_eq_some_iff.mp ok
    exact (ih more).trans (indices_step one)

theorem read_slots {roots : List Root} (ok : read s dag = some roots) :
    roots.map Root.ordinal = s.targets := by
  obtain ⟨v,ready,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp [readState,guard,Option.bind_eq_some_iff] at ready
  obtain ⟨lines,_,_,table,_,hit,empty,_⟩ := ready
  simpa [indices,empty] using indices_fold hit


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
    (ok : declare (context s table) st i text name a body = some next) :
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
    (ok : node (context s table) st i text = some next) :
    next.nodes.size = st.graph.nodes.size+1 ∧
      (next.decls = st.graph.decls ∨
       ∃ d, next.decls = d::st.graph.decls ∧ Registered s table st text d) := by
  unfold node at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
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


variable {lines : List String}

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
    rcases change one with ⟨i,xs,r,_,_,_,_,rfl⟩|⟨i,xs,g,due,h,_,rfl⟩
    · refine ⟨List.IsPrefix.trans ?_ pre,?_⟩
      · simp [remember]
      · simp only [remember,List.length_cons] at count ⊢; omega
    obtain ⟨len,_⟩ := added due h
    exact ⟨pre,by simp only [List.length_cons,len] at count ⊢; omega⟩

-- Locate each accepted item in the input, with its actual reader
-- state immediately before that line and the later suffix still open.
private theorem origin {P : Buffer → Prop} {Q : Buffer → String → Prop}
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

structure AtLine (s : Schedule) (table : SymbolTable) (lines : List String)
    (roots : List Root) (st : Buffer) (text : String) : Prop where
  before : ∃ pre more, lines = pre ++ text::more ∧
    pre.foldlM (step (context s table)) {pending := s.targets} = some st ∧
    pre.length = st.graph.nodes.size + st.previous.length
  prior : st.previous.reverse <+: roots
  slots : st.previous.reverse.map Root.ordinal ++ st.pending = s.targets

private theorem located {P : Buffer → Prop} {Q : Buffer → String → Prop}
    (run : lines.foldlM (step (context s table)) {pending := s.targets} = some out)
    (each : ∀ u v line, step (context s table) u line = some v →
      P v → P u ∨ Q u line)
    (absent : ¬ P {pending := s.targets}) (present : P out) :
    ∃ u line, AtLine s table lines out.previous.reverse u line ∧ Q u line := by
  obtain ⟨pre,line,more,u,eq,before,after,hit⟩ :=
    (origin _ run each present).resolve_left absent
  have len := (prefix_scan before).2
  exact ⟨u,line,⟨⟨pre,more,eq,before,by simpa using len.symm⟩,
    (prefix_scan after).1,by simpa [indices] using indices_fold before⟩,hit⟩


private theorem bound_at
    (run : lines.foldlM (step (context s table)) {pending := s.targets} = some out)
    (mem : r ∈ out.previous.reverse) :
    ∃ st text, AtLine s table lines out.previous.reverse st text ∧ Bound s st text r := by
  apply located (P := fun b => r ∈ b.previous) run _ (by simp) (List.mem_reverse.mp mem)
  intro u v line h member
  rcases change h with ⟨_,_,_,_,_,row,_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩
  · rcases List.mem_cons.mp member with rfl|old
    · exact .inr row
    exact .inl old
  exact .inl member

private theorem registered_at
    (run : lines.foldlM (step (context s table)) {pending := s.targets} = some out)
    (mem : d ∈ out.graph.decls) :
    ∃ st text, AtLine s table lines out.previous.reverse st text ∧ Registered s table st text d := by
  apply located (P := fun b => d ∈ b.graph.decls) run _ (by simp) mem
  intro u v line h member
  rcases change h with ⟨_,_,_,_,_,_,_,rfl⟩|⟨_,_,g,due,read,_,rfl⟩
  · exact .inl member
  change d ∈ g.decls at member
  rcases (added due read).2 with eq|⟨_,eq,facts⟩
  · rw [eq] at member; exact .inl member
  rw [eq] at member
  rcases List.mem_cons.mp member with rfl|old
  · exact .inr facts
  exact .inl old

structure Authenticated (s : Schedule) (dag : String) (roots : List Root) : Prop where
  slots : roots.map Root.ordinal = s.targets
  many : 2 ≤ roots.length
  rows : ∃ lines table st,
    EventText.tableBody "NO-LF-1" dag 262144 = some lines ∧ lines.length ≤ 16384 ∧
    dictionary (source s) = some table ∧
    lines.foldlM (step (context s table)) {pending := s.targets} = some st ∧
    st.previous.reverse = roots ∧ st.pending = [] ∧
    st.graph.nodes.size + roots.length = lines.length ∧
    postorder st.graph.order (order roots) ∧
    (∀ r ∈ roots, ∃ prior text, AtLine s table lines roots prior text ∧ Bound s prior text r) ∧
    (∀ d ∈ st.graph.decls, ∃ prior text, AtLine s table lines roots prior text ∧
      Registered s table prior text d)

theorem authenticated {roots : List Root} (ok : read s dag = some roots) :
    Authenticated s dag roots := by
  have slots := read_slots ok
  obtain ⟨v,ready,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp [readState,guard,Option.bind_eq_some_iff] at ready
  obtain ⟨lines,input,⟨size,many,_⟩,table,known,hit,empty,schedule⟩ := ready
  refine ⟨slots,?_,lines,table,v,input,size,known,hit,rfl,empty,?_,schedule,fun _ => bound_at hit,
    fun _ => registered_at hit⟩
  · simpa [← slots] using many
  · simpa using (prefix_scan hit).2


-- The declaration index is a mixed source slot. It need not equal
-- the graph address occupied by a const or def row.
theorem Registered.at_user (known : dictionary (source s) = some table)
    (row : Registered s table st text d) {slot : Nat}
    (head : d.symbol.head = .atom (slot+3)) :
    s.decls[slot]? = some ⟨d.name,d.symbol.ty,d.symbol.binders⟩ ∧
    ∃ i more, st.pending = i::more ∧ slot < i := by
  obtain ⟨i,more,h,lt⟩ := row.active
  refine ⟨?_,i,more,h,lt slot head⟩
  have mem := (LFRelative.lookup_iff known _ _).mp row.symbol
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
    rw [void] at reg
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
