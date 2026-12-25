import ForestSlots
import WordForest
import AffineListeners

/- A compact union inserts both original positions before walking.
   In the original-ID semantics absent positions already denote
   singletons. The insertions commute with both signed lookups. -/
namespace No.WordPool.Links.Slots
open SharedCalc.Pooled AffineView Views

variable {t : Table} {m : Nodes} {i j k l : Nat} {h : Hash} {s u : Store}
  {fuel : Nat} {sign : Bool} {v : Word}

private theorem installed {m : Nodes} {k} (existsKey : (m k).isSome) : ensure m k = m := by
  obtain ⟨n,seen⟩ := Option.isSome_iff_exists.mp existsKey
  funext i
  by_cases eq : i = k <;> simp [ensure,get,eq,seen]

private theorem commute (m : Nodes) (i j) :
    ensure (ensure m i) j = ensure (ensure m j) i := by
  funext z
  by_cases x : z = i <;> by_cases y : z = j <;> simp_all [ensure,get]

private theorem lookup_key (ok : Mirrors t m)
    (call : Links.find h s m fuel i = some (j,sign,v,u)) :
    ensure m i = ensure m j := by
  cases hit : t.index i with
  | none =>
    have miss : m i = none := by simpa [hit] using (ok.keys i).symm
    rw [Links.find,Links.walk.eq_def] at call
    simp [get,miss,singleton] at call
    rw [call.1]
  | some k =>
    obtain ⟨_,loc,_⟩ := walk_ok ok hit call
    rw [installed (ok.present hit),installed (ok.present loc)]

private theorem lookup_same (m : Nodes) (a : Nat) :
    Links.find h s (ensure m a) fuel i = Links.find h s m fuel i := by
  suffices aux : ∀ flag x, Links.walk h (ensure m a) fuel i s flag x =
      Links.walk h m fuel i s flag x from aux ..
  induction fuel generalizing s i with
  | zero =>
    intro b w
    conv => lhs; rw [Links.walk.eq_def]
    conv => rhs; rw [Links.walk.eq_def]
    simp
  | succ n ih =>
    intro b w
    conv => lhs; rw [Links.walk.eq_def]
    conv => rhs; rw [Links.walk.eq_def]
    simp only [get_ensure,ih]

def resolve (h : Hash) (s : Store) (t : Table) (fuel : Nat) (l : Link) := do
  let (i,a) := insert t l.x
  let (j,b) := insert a l.y
  let (x,f,p,u) ← walk h b fuel i s false (single 0)
  let (y,g,q,v) ← walk h b fuel j u false (single 0)
  let (inv,c) ← inverse h v f p
  let (flip,shift,d) ← compose h c f l.reflected inv l.offset
  let (refl,word,r) ← compose h d flip g shift q
  return (b,Link.mk x y refl word,r)

structure Ends (t : Table) (edge localEdge : Link) : Prop where
  left : t.index edge.x = some localEdge.x
  right : t.index edge.y = some localEdge.y
  reflected : localEdge.reflected = edge.reflected
  offset : localEdge.offset = edge.offset

variable {link edge actual : Link}

theorem resolve_ok (ok : Mirrors t m) (call : Links.resolve h s m fuel link = some (edge,u)) :
    ∃ next actual, resolve h s t fuel link = some (next,actual,u) ∧ Ends next edge actual ∧
      Mirrors next (ensure (ensure m edge.x) edge.y) := by
  rw [Links.resolve] at call
  obtain ⟨⟨x,f,p,first⟩,left,call⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨⟨y,g,q,second⟩,right,call⟩ := Option.bind_eq_some_iff.mp call
  have old := lookup_key ok left
  have old' := lookup_key ok right
  have same : ensure (ensure m x) y = ensure (ensure m link.x) link.y := by
    rw [← old,commute m link.x,← old',commute]
  have firstKey := insert_ok ok link.x
  cases one : insert t link.x with
  | mk i after =>
    rw [one] at firstKey
    obtain ⟨a,_,firstOk⟩ := firstKey
    have secondKey := insert_ok firstOk link.y
    cases two : insert after link.y with
    | mk j both =>
      rw [two] at secondKey
      obtain ⟨b,carries,complete⟩ := secondKey
      obtain ⟨r,rx,readFirst⟩ := walk_ok complete (carries _ _ a)
        (show Links.find h s _ fuel _ = some (x,f,p,first) by rw [lookup_same,lookup_same];exact left)
      obtain ⟨z,zy,readSecond⟩ := walk_ok complete b
        (show Links.find h first _ fuel _ = some (y,g,q,second) by rw [lookup_same,lookup_same];exact right)
      obtain ⟨⟨inv,third⟩,back,call⟩ := Option.bind_eq_some_iff.mp call
      obtain ⟨⟨flip,shift,fourth⟩,through,call⟩ := Option.bind_eq_some_iff.mp call
      obtain ⟨⟨refl,word,last⟩,final,done⟩ := Option.bind_eq_some_iff.mp call
      cases done
      exact ⟨both,⟨r,z,refl,word⟩,
        by simp [resolve,one,two,readFirst,readSecond,back,through,final],
        ⟨rx,zy,rfl,rfl⟩,by rw [show
          ensure (ensure m (Link.mk x y refl word).x) (Link.mk x y refl word).y =
            ensure (ensure m link.x) link.y from same];exact complete⟩

structure State where
  table : Table
  pins : List Project.Pin

structure Agrees (t : State) (original : Tree) : Prop where
  slots : Mirrors t.table original.nodes
  pins : t.pins = original.pins

def start : State := ⟨empty,[]⟩

theorem start_ok : Agrees start Links.empty := ⟨initial,rfl⟩

-- On a closing reflection the observed pin uses the original root,
-- not its slot number. Size comparison never changes a tied direction.
def merge (h : Hash) (s : Store) (t : Table) (pins : List Project.Pin) (e : Link) :
    Option (Report × State × Store) := do
  let left ← t.cells[e.x]?
  let right ← t.cells[e.y]?
  if e.x = e.y then
    let (fixed,u) ← cycle h s pins ⟨left.id,right.id,e.reflected,e.offset⟩
    match fixed with
    | none => return (.error (),⟨t,pins⟩,u)
    | some ps => return (.ok none,⟨t,ps⟩,u)
  let (turned,u) ← orient h s e (decide (right.node.size < left.node.size))
  let (child,next) ← attach t turned.x turned.y turned.reflected turned.offset
  return (.ok (some child),⟨next,pins⟩,u)

private theorem turned {next} {swap : Bool} (ends : Ends t edge actual)
    (call : orient h s edge swap = some (next,u)) :
    ∃ l, orient h s actual swap = some (l,u) ∧ Ends t next l ∧
      (edge.x ≠ edge.y → next.x ≠ next.y) := by
  cases swap
  · simp [orient] at call
    obtain ⟨rfl,rfl⟩ := call
    exact ⟨_,rfl,ends,id⟩
  · cases flip : inverse h s edge.reflected edge.offset with
    | none => simp [orient,flip] at call
    | some r =>
      obtain ⟨v,t'⟩ := r
      simp [orient,flip] at call
      obtain ⟨rfl,rfl⟩ := call
      exact ⟨⟨actual.y,actual.x,actual.reflected,v⟩,by
        simp [orient,ends.reflected,ends.offset,flip],
        ⟨ends.right,ends.left,ends.reflected,rfl⟩,Ne.symm⟩

variable {tree fresh : Tree} {report : Report} {state : State}

theorem merge_ok (ok : Mirrors t (prepare tree edge.x edge.y).nodes)
    (ends : Ends t edge actual)
    (call : Links.merge h s tree edge = some (report,fresh,u)) :
    ∃ next, merge h s t tree.pins actual = some (report,next,u) ∧ Agrees next fresh := by
  obtain ⟨l,_,left⟩ := ok.content _ _ ends.left
  obtain ⟨r,_,right⟩ := ok.content _ _ ends.right
  have equal := ok.equal ends.left ends.right
  rw [Links.merge] at call
  rw [merge,left,right]
  simp only [bind,Option.bind,equal,ends.reflected,ends.offset]
  by_cases same : edge.x = edge.y
  · rw [if_pos same] at call ⊢
    cases step : cycle h s tree.pins edge with
    | none => simp [step] at call
    | some fixed =>
      obtain ⟨pins,t'⟩ := fixed
      cases pins <;> simp [step] at call <;> obtain ⟨rfl,rfl,rfl⟩ := call <;>
        exact ⟨_,rfl,ok,rfl⟩
  · rw [if_neg same] at call ⊢
    cases orientated : orient h s edge (reverse (prepare tree edge.x edge.y).nodes edge.x edge.y) with
    | none => simp [orientated] at call
    | some pair =>
      obtain ⟨updated,v⟩ := pair
      simp [orientated] at call
      obtain ⟨rfl,rfl,rfl⟩ := call
      obtain ⟨other,selected,labels,distinct⟩ := turned ends orientated
      obtain ⟨next,joined,_,mirror⟩ :=
        attach_ok ok labels.left labels.right (distinct same) updated.reflected updated.offset
      rw [← labels.reflected,← labels.offset] at joined
      refine ⟨⟨next,tree.pins⟩,?_,mirror,rfl⟩
      unfold reverse at selected
      simp [translated,selected,joined]

def relate (h : Hash) (s : Store) (state : State) (fuel : Nat) (link : Link) := do
  let (next,l,u) ← resolve h s state.table fuel link
  merge h u next state.pins l

theorem relate_ok (ok : Agrees state tree)
    (call : Links.relate h s tree fuel link = some (report,fresh,u)) :
    ∃ next, relate h s state fuel link = some (report,next,u) ∧ Agrees next fresh := by
  rw [Links.relate] at call
  obtain ⟨⟨edge,t⟩,before,after⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨tab,actual,read,ends,slots⟩ := resolve_ok ok.slots before
  obtain ⟨next,merged,view⟩ := merge_ok slots ends after
  exact ⟨next,by simp [relate,read,ok.pins,merged],view⟩

-- Keep the full slot layout private while preserving the final key
-- domain, the rejection point, every saved pin and the exact word store.
def run (h : Hash) (fuel : Nat) :
    Store → State → List Link → Option (Option State × Store)
  | s,state,[] => some (some state,s)
  | s,state,l::ls => do
    let (report,next,t) ← relate h s state fuel l
    match report with
    | .error _ => return (none,t)
    | .ok _ => run h fuel t next ls

def Compared : Option State → Option Tree → Prop
  | none,none => True
  | some t,some original => Agrees t original
  | _,_ => False

theorem run_ok (ok : Agrees state tree) {links result}
    (call : Links.run h fuel s tree links = some (result,u)) :
    ∃ out, run h fuel s state links = some (out,u) ∧ Compared out result := by
  induction links generalizing state tree s with
  | nil => cases call;exact ⟨_,rfl,ok⟩
  | cons l ls ih =>
    rw [Links.run] at call
    obtain ⟨⟨report,fresh,t⟩,first,rest⟩ := Option.bind_eq_some_iff.mp call
    obtain ⟨next,linked,ready⟩ := relate_ok ok first
    cases report with
    | error =>
      cases rest
      exact ⟨none,by simp [run,linked],trivial⟩
    | ok =>
      obtain ⟨out,done,matchRows⟩ := ih ready rest
      exact ⟨out,by simp [run,linked,done],matchRows⟩

theorem execute (live : History h s) {ls} {es : List Equation} {ids : List Nat}
    (distinct : ids.Nodup) (room : s.values.size + es.length * allowance ids ≤ radix)
    (ports : ∀ i, i ∈ ids ↔ ∃ p ∈ es, i = p.x ∨ i = p.y) (loaded : Loaded s ls es) :
    let steps := chosen ids Projection.initial es
    ∃ out ref t, run h ids.length.log2 s start ls = some (out,t) ∧ Compared out ref ∧
      Growth h s t (es.length * allowance ids) ∧ Finished t ids (Projection.build steps) ref := by
  obtain ⟨_,_,ref,t,old,growth,final⟩ := Links.execute live distinct room ports loaded
  obtain ⟨out,current,same⟩ := run_ok start_ok old
  exact ⟨out,ref,t,current,same,growth,final⟩

def query (h : Hash) (t : Table) (fuel : Nat) :
    Store → List Nat → Option (Project.Coordinates × Store)
  | s,[] => some (⟨id,fun _ => false,fun _ => single 0⟩,s)
  | s,i::tail => do
    let (r,b,w,p) ← find h s t fuel i
    let (rest,q) ← query h t fuel p tail
    return (⟨fun j => if j = i then r else rest.root j,
      fun j => if j = i then b else rest.reflected j,
      fun j => if j = i then w else rest.offset j⟩,q)

theorem query_ok (ok : Mirrors t m) {ids c}
    (call : Links.query h m fuel s ids = some (c,u)) :
    query h t fuel s ids = some (c,u) := by
  induction ids generalizing s c with
  | nil => exact call
  | cons i rest ih =>
    rw [Links.query] at call
    obtain ⟨⟨r,b,w,p⟩,first,next⟩ := Option.bind_eq_some_iff.mp call
    obtain ⟨⟨tail,q⟩,done,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    simp [query,find_ok ok first,ih done]


-- The array grows in insertion order and the domain scan uses sorted
-- IDs. They enumerate the same positions, even with repeated operands.
theorem positions (ok : Agrees state tree) {ids} (unique : ids.Nodup)
    (present : Indexed tree ids) :
    (state.table.cells.toList.map Cell.id).Perm ids := by
  let xs := state.table.cells.toList.map Cell.id
  have lookup (i k : Nat) : xs[k]? = some i ↔ state.table.index i = some k := by
    simp only [xs,List.getElem?_map,Array.getElem?_toList,ok.slots.back]
  have distinct : xs.Nodup := by
    rw [List.Nodup,List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    have left := (lookup _ i).mp (List.getElem?_eq_getElem hi)
    have right := (lookup _ j).mp (List.getElem?_eq_getElem hj)
    rw [eq] at left
    exact (Nat.ne_of_lt lt) (Option.some.inj (left.symm.trans right))
  have member (i) : i ∈ xs ↔ i ∈ ids := by
    rw [List.mem_iff_getElem?,← present,← ok.slots.keys,Option.isSome_iff_exists]
    exact exists_congr (lookup i)
  apply List.perm_iff_count.mpr
  intro i
  rw [List.Nodup.count distinct,List.Nodup.count unique]
  simp only [member]

-- Feed the compact lookup results and the original-order pins straight
-- into the live collector. Exclusions keep their own ordering and IDs.
theorem projected {steps ids} (cover : Projection.Covers ids steps)
    (ok : Agrees state tree) (model : Describes s ids tree (Projection.build steps))
    (live : History h s) {d rx} (inputs : Project.Sources s rx d ids)
    (room : s.values.size + ids.length*ids.length.log2 + Project.slots d ids +
      2*state.pins.length ≤ radix) :
    let st := Projection.build steps
    ∃ wire p out u, query h state.table ids.length.log2 s ids =
        some (Project.locations st.forest wire,p) ∧
      Project.Located p wire st.forest ids ∧
      Project.rootDomains h p (Project.locations st.forest wire) ids rx state.pins = some (out,u) ∧
      Project.Matches u out (Projection.project false st ids d) ∧
      Growth h s u (ids.length*ids.length.log2 + (Project.slots d ids + 2*state.pins.length)) := by
  rw [ok.pins] at room ⊢
  obtain ⟨wire,p,out,u,call,seen,done,terms,more⟩ := Links.projected cover model live inputs room
  exact ⟨wire,p,out,u,query_ok ok.slots call,seen,done,terms,more⟩

-- A displaced child reports its original parent and the exact signed
-- tag consumed by Trail::relate. The queue's port labels stay separate
-- from both node indices.
def wake (h : Hash) (s : Store) (t : Table) (child : Nat) (flip : Bool) (w : Word) := do
  let i ← t.index child
  let cell ← t.cells[i]?
  let parent ← t.cells[cell.node.parent]?
  let (tag,offset,u) ← compose h s flip cell.node.reflected w cell.node.offset
  return (parent.id,tag,offset,u)

theorem wake_ok {e : Equation} (ok : Mirrors t m)
    (left : t.index e.x = some k) (right : t.index e.y = some l) (different : e.x ≠ e.y)
    (live : History h s) (room : s.values.size < radix) {q : Projection.Queue} {f ws}
    (listens : Projection.Installed f q ws) (owner : q.root = e.x) {delta w}
    (edge : Centered.Live s delta e.view.offset) (tag : Centered.Live s w q.tag.offset) :
    let moved := q.link e
    ∃ next offset u, attach t k l e.view.reflected delta = some (e.x,next) ∧
      wake h s next e.x q.tag.reflected w = some (moved.root,moved.tag.reflected,offset,u) ∧
      Centered.Live u offset moved.tag.offset ∧ Growth h s u 1 ∧
      Projection.Installed (f.join e) moved ws := by
  obtain ⟨next,call,ids,mirror⟩ := attach_ok ok left right different e.view.reflected delta
  obtain ⟨offset,u,made,held,grow⟩ := compose_ok live room tag edge
  have located : next.index e.x = some k := ids ▸ left
  obtain ⟨p,atParent,cell⟩ := mirror.content _ _ located
  have eq : p = l := by
    simp [get,Links.attach,ids] at atParent
    exact Option.some.inj (atParent.symm.trans right)
  subst p
  obtain ⟨_,_,parent⟩ := mirror.content _ _ (show next.index e.y = some l by rw [ids];exact right)
  refine ⟨next,offset,u,call,?_,?_,grow,listens.link e⟩
  · simp [wake,located,cell,translated,get,Links.attach,parent,made,
      Projection.Queue.link,different,owner]
  · simpa [Projection.Queue.link,different,owner] using held

#print axioms resolve_ok
#print axioms merge_ok
#print axioms relate_ok
#print axioms run_ok
#print axioms execute
#print axioms query_ok
#print axioms positions
#print axioms projected
#print axioms wake_ok
end No.WordPool.Links.Slots
