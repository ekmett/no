import SlotUndo

/- The reversible observer experiment under cfg(test). Undo stores
   head changes and IDs, never copies of whole component lists. The
   caller restores the integer arena after undoing the forest. -/
namespace No.WordPool.Links.Trail
open SharedCalc.Pooled Centered

inductive Reader
  | listener (slot : Nat)
  | pair (slot : Nat)

structure Head where
  list : Reader
  reflected : Bool
  offset : Word

structure Core where
  table : Slots.Table
  heads : Nat → Option Head

inductive Undo
  | insert (id : Nat)
  | link (id : Nat)
  | readers (id : Nat) (prior : Option Head)

structure State where
  core : Core
  pins : List Project.Pin
  pairs : List (Head × Head)
  listeners : Nat
  log : List Undo

def initial : State := ⟨⟨Slots.empty,fun _ => none⟩,[],[],0,[]⟩
def State.forest (s : State) : Slots.State := ⟨s.core.table,s.pins⟩

structure Mark where
  log : Nat
  fixed : Nat
  pairs : Nat
  listeners : Nat

def mark (s : State) : Mark := ⟨s.log.length,s.pins.length,s.pairs.length,s.listeners⟩

private def store (a : Core) (id : Nat) (next : Option Head) :=
  {a with heads := fun i => if i = id then next else a.heads i}

private def pop (a : Core) : Undo → Option Core
  | .insert x => (Slots.erase a.table x).map fun t => {a with table := t}
  | .link x => (Slots.detach a.table x).map fun t => {a with table := t}
  | .readers x prior => some (store a x prior)

def rollback (s : State) (m : Mark) : Option State := do
  let n := s.log.length - m.log
  let core ← (s.log.take n).foldlM pop s.core
  return ⟨core,s.pins.take m.fixed,s.pairs.take m.pairs,m.listeners,s.log.drop n⟩

-- New journal entries are kept newest first. Pins and pairs grow in
-- encounter order, since they have physical listener and pair indices.
structure Extends (a b : State) : Prop where
  core : ∃ edits, b.log = edits ++ a.log ∧ edits.foldlM pop b.core = some a.core
  saved : ∃ more, b.pins = a.pins ++ more
  pairs : ∃ more, b.pairs = a.pairs ++ more
  listeners : a.listeners ≤ b.listeners

variable {a b c : State} {h : Hash} {s t : Store} {fuel : Nat}

theorem Extends.trans (first : Extends a b) (second : Extends b c) : Extends a c := by
  obtain ⟨xs,one,restore⟩ := first.core
  obtain ⟨ys,two,later⟩ := second.core
  obtain ⟨ps,old⟩ := first.saved
  obtain ⟨qs,now⟩ := second.saved
  obtain ⟨left,prior⟩ := first.pairs
  obtain ⟨right,last⟩ := second.pairs
  exact ⟨⟨ys ++ xs,by simp [two,one],by simp [List.foldlM_append,later,restore]⟩,
    ⟨ps++qs,by simp [now,old]⟩,⟨left++right,by simp [last,prior]⟩,
    Nat.le_trans first.listeners second.listeners⟩

theorem Extends.restore (change : Extends a b) : rollback b (mark a) = some a := by
  obtain ⟨xs,eq,undo⟩ := change.core
  obtain ⟨ps,fixed⟩ := change.saved
  obtain ⟨qs,pairs⟩ := change.pairs
  simp [rollback,mark,eq,undo,fixed,pairs]

private def replace (a : State) (root : Nat) (next : Option Head) :=
  State.mk (store a.core root next) a.pins a.pairs a.listeners
    (.readers root (a.core.heads root)::a.log)

private theorem replaced (a : State) (root : Nat) (next : Option Head) :
    Extends a (replace a root next) := by
  have back : store (store a.core root next) root (a.core.heads root) = a.core := by
    have same : (fun i => if i = root then a.core.heads root else
        if i = root then next else a.core.heads i) = a.core.heads := by
      funext i;by_cases hit : i = root <;> simp [hit]
    simp [store,same]
  exact ⟨⟨[.readers root (a.core.heads root)],rfl,
    by simp [replace,List.foldlM_cons,pop,back]⟩,⟨[],by simp [replace]⟩,
    ⟨[],by simp [replace]⟩,Nat.le_refl _⟩

def append (a : State) (root : Nat) (fresh : Head) :=
  match a.core.heads root with
  | none => replace a root (some fresh)
  | some old =>
    let joined := replace a root (some ⟨.pair a.pairs.length,false,single 0⟩)
    {joined with pairs := a.pairs ++ [(old,fresh)]}

theorem appended (a : State) (root : Nat) (fresh : Head) : Extends a (append a root fresh) := by
  rw [append]
  split
  · exact replaced ..
  · next old _ =>
    have update := replaced a root (some ⟨.pair a.pairs.length,false,single 0⟩)
    exact ⟨update.core,update.saved,⟨[(old,fresh)],rfl⟩,update.listeners⟩

def register (h : Hash) (fuel : Nat) (a : State) (s : Store) (wire : Nat)
    (reflected : Bool) (offset : Word) : Option (State × Store) := do
  let (root,flip,z,u) ← Slots.find h s a.core.table fuel wire
  let (tag,w,t) ← Views.compose h u reflected flip offset z
  let next := append a root ⟨.listener a.listeners,tag,w⟩
  return ({next with listeners := a.listeners+1},t)

theorem registered {wire reflected offset} (ok : Slots.Ready a.core.table)
    (call : register h fuel a s wire reflected offset = some (b,t)) :
    Slots.Ready b.core.table ∧ Extends a b := by
  rw [register] at call
  obtain ⟨⟨root,flip,z,u⟩,_,rest⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨⟨tag,w,v⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have changed := appended a root ⟨.listener a.listeners,tag,w⟩
  refine ⟨?_,changed.core,changed.saved,changed.pairs,Nat.le_succ _⟩
  simp only [append]
  split <;> exact ok

def inserts (t : Slots.Table) (e : Link) : List Undo :=
  (if e.x != e.y && (t.index e.y).isNone then [.insert e.y] else []) ++
  (if (t.index e.x).isNone then [.insert e.x] else [])

def linked : Report → List Undo
  | .ok (some i) => [.link i]
  | _ => []

def install (a : State) (e : Link) (result : Report) (next : Slots.State) :=
  State.mk {a.core with table := next.table} next.pins a.pairs a.listeners
    ((linked result ++ inserts a.core.table e) ++ a.log)

private theorem reversed (a : State) (e : Link) (result : Report) (next : Slots.State)
    (restore : ((Slots.unlink next.table result).bind
      (Slots.popIf (e.x != e.y && (a.core.table.index e.y).isNone) e.y)).bind
      (Slots.popIf (a.core.table.index e.x).isNone e.x) = some a.core.table) :
    (linked result ++ inserts a.core.table e).foldlM pop
      {a.core with table := next.table} = some a.core := by
  have mapped (word : Slots.Table) :
      (inserts a.core.table e).foldlM pop {a.core with table := word} =
      (((Slots.popIf (e.x != e.y && (a.core.table.index e.y).isNone) e.y word).bind
        (Slots.popIf (a.core.table.index e.x).isNone e.x)).map fun old =>
          {a.core with table := old}) := by
    rw [inserts]
    generalize (e.x != e.y && (a.core.table.index e.y).isNone) = y
    generalize (a.core.table.index e.x).isNone = x
    cases x <;> cases y <;> cases step : Slots.erase word e.y <;>
      simp [pop,Slots.popIf,step]
  match result with
  | .error _ | .ok none =>
    change (inserts a.core.table e).foldlM pop {a.core with table := next.table} = _
    rw [mapped]
    exact congrArg (Option.map fun table => {a.core with table}) restore
  | .ok (some i) =>
    cases step : Slots.detach next.table i with
    | none => simp [Slots.unlink,step] at restore
    | some table =>
      simp only [Slots.unlink,step,Option.bind_some] at restore
      simp only [linked,List.singleton_append,List.foldlM_cons,pop,step,Option.map_some,
        bind,Option.bind]
      rw [mapped]
      exact congrArg (Option.map fun table => {a.core with table}) restore


private theorem staged {e report forest} (ok : Slots.Ready a.core.table)
    (run : Slots.relate h s a.forest fuel e = some (report,forest,t)) :
    Slots.Ready forest.table ∧ Extends a (install a e report forest) := by
  obtain ⟨ready,pins,undo⟩ := Slots.related ok run
  exact ⟨ready,⟨_,rfl,reversed a e report forest undo⟩,pins,⟨[],by simp [install]⟩,Nat.le_refl _⟩

-- Log the removal at the child before appending its relocated head.
-- Unwinding must restore the recipient's old list first.
def relocate (h : Hash) (s : Store) (a : State) (child : Nat) :
    Option (State × Store) := do
  let some head := a.core.heads child | return (a,s)
  let detached := replace a child none
  let (parent,flip,v,u) ← Slots.wake h s a.core.table child head.reflected head.offset
  return (append detached parent ⟨head.list,flip,v⟩,u)

private theorem stayed (a : State) : Extends a a :=
  ⟨⟨[],rfl,rfl⟩,⟨[],by simp⟩,⟨[],by simp⟩,Nat.le_refl _⟩

private theorem relocated {child} (run : relocate h s a child = some (b,t)) :
    b.core.table = a.core.table ∧ Extends a b := by
  cases head : a.core.heads child with
  | none =>
    simp [relocate,head] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨rfl,stayed a⟩
  | some reader =>
    rw [relocate,head] at run
    obtain ⟨⟨parent,flip,v,u⟩,_,result⟩ := Option.bind_eq_some_iff.mp run
    cases result
    exact ⟨by rw [append];split <;> rfl,
      (replaced a child none).trans (appended _ _ _)⟩

def relate (h : Hash) (fuel : Nat) (s : Store) (a : State) (e : Link) :
    Option (Report × State × Store) := do
  let (result,next,t) ← Slots.relate h s a.forest fuel e
  let recorded := install a e result next
  match result with
  | .ok (some child) =>
    let (updated,u) ← relocate h t recorded child
    return (result,updated,u)
  | _ => return (result,recorded,t)

theorem related {report e} (ok : Slots.Ready a.core.table)
    (run : relate h fuel s a e = some (report,b,t)) :
    Slots.Ready b.core.table ∧ Extends a b := by
  rw [relate] at run
  obtain ⟨⟨status,fresh,u⟩,call,remaining⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ready,earlier⟩ := staged ok call
  match status with
  | .error _ | .ok none => cases remaining;exact ⟨ready,earlier⟩
  | .ok (some child) =>
    obtain ⟨⟨next,v⟩,moved,done⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨table,after⟩ := relocated moved
    cases done
    exact ⟨table.symm ▸ (show Slots.Ready (install a e (.ok (some child)) fresh).core.table
      from ready),earlier.trans after⟩

-- A tag is live when its signed offset still belongs to this pool.
-- The table supplies the other offsets through its path invariant.
def Available (s : Store) (a : State) :=
  ∀ i head, a.core.heads i = some head → ∃ x, Live s head.offset x

theorem Available.kept (ok : Available s a) (old : Preserves s.values t.values) :
    Available t a := by
  intro i head present
  obtain ⟨x,got⟩ := ok _ _ present
  exact ⟨x,got.kept old⟩

private theorem updated (ok : Available s a) (root : Nat) {head}
    (fresh : ∀ h ∈ head, ∃ x, Live s (Head.offset h) x) :
    Available s (replace a root head) := by
  intro i r present
  by_cases hit : i = root
  · exact fresh r (by simpa [store,replace,hit,Option.mem_def] using present)
  · exact ok _ _ (by simpa [store,replace,hit] using present : a.core.heads i = some r)

private theorem joined (ok : Available s a) (root : Nat) {head : Head} {x}
    (fresh : Live s head.offset x) : Available s (append a root head) := by
  rw [append]
  split
  · exact updated ok root (by intro h hit;cases hit;exact ⟨_,fresh⟩)
  · exact updated ok root (by intro h hit;cases hit;exact ⟨_,literal s 0⟩)

-- The incoming tag and the child edge can have either sign. Looking
-- up a listener can allocate at most one word for the composed offset.
private theorem moved (tags : Available s a) (live : History h s) (room : s.values.size < radix)
    {child} (current : ∀ i c, a.core.table.index child = some i →
      a.core.table.cells[i]? = some c → ∃ n, Live s (Slots.Cell.node c).offset n)
    (call : relocate h s a child = some (b,t)) :
    Growth h s t 1 ∧ Available t b := by
  rw [relocate] at call
  cases present : a.core.heads child with
  | none =>
    simp [present] at call
    obtain ⟨rfl,rfl⟩ := call
    exact ⟨Growth.refl live _,tags⟩
  | some head =>
    rw [present] at call
    obtain ⟨⟨parent,flip,v,u⟩,read,done⟩ := Option.bind_eq_some_iff.mp call
    cases done
    rw [Slots.wake] at read
    obtain ⟨i,whereAt,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨cell,entry,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨orient,w,store⟩,action,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨n,first⟩ := tags _ _ present
    obtain ⟨shift,second⟩ := current i cell whereAt entry
    obtain ⟨offset,p,combined,held,grow⟩ := Views.compose_ok
      (f:=⟨head.reflected,n⟩) (g:=⟨cell.node.reflected,shift⟩) live room first second
    cases eq
    obtain ⟨_,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (action.symm.trans combined))
    exact ⟨grow,joined (updated (tags.kept grow.same) child (by simp)) _ held⟩

private theorem active {tree : Tree} {f : AffineView.Forest} {ids : List Nat} {i}
    (ready : Slots.Ready a.core.table) (same : Slots.Agrees a.forest tree)
    (tracks : Tracks s tree.nodes f ids) (member : i ∈ ids)
    (slot c) (whereAt : a.core.table.index i = some slot) (entry : a.core.table.cells[slot]? = some c) :
    ∃ n, Live s (Slots.Cell.node c).offset n := by
  have issue {i k view depth} (path : Path s tree.nodes i k view depth) :
      (get tree.nodes i).parent = i ∨ ∃ n, Live s (get tree.nodes i).offset n := by
    cases path with
    | root stop => exact .inl stop
    | edge _ held _ => exact .inr ⟨_,held⟩
  obtain ⟨_,path,_⟩ := tracks.path i member
  obtain ⟨parent,belongs,record⟩ := same.slots.content _ _ whereAt
  obtain rfl := Option.some.inj (entry.symm.trans record)
  rcases issue path with fixed|known
  · have own : parent = slot := (same.slots.equal belongs whereAt).mpr fixed
    have shape := (ready.root _ _ record own).2
    rw [shape]
    exact ⟨_,literal s 0⟩
  · exact known

theorem register_growth {tree : Tree} {ids : List Nat} {f : AffineView.Forest}
    (same : Slots.Agrees a.forest tree) (tracks : Tracks s tree.nodes f ids)
    (live : History h s) (room : s.values.size + ids.length.log2 + 1 ≤ radix)
    (tags : Available s a) {i} (id : i ∈ ids) {view : AffineView.View} {w}
    (offset : Live s w view.offset)
    (call : register h ids.length.log2 a s i view.reflected w = some (b,t)) :
    Growth h s t (ids.length.log2+1) ∧ Available t b := by
  obtain ⟨word,u,n,before,held,one,_,depth⟩ := tracks.read live (by omega) id
  have read := Slots.find_ok same.slots before
  simp only [State.forest] at read
  have count := one.limit
  obtain ⟨tag,v,composed,value,two⟩ :=
    Views.compose_ok one.live (by omega) (offset.kept one.same) held
  simp only [register,read,composed,bind,Option.bind,pure] at call
  cases call
  have more := one.compose two
  exact ⟨⟨more.live,more.same,more.monotone,Nat.le_trans more.limit (by omega),more.rewind⟩,
    joined (tags.kept more.same) (f.root i) (head:=⟨.listener a.listeners,
      (view.comp (f.view i)).reflected,tag⟩) value⟩

-- The complete call, including a failure report, now recovers the
-- matching arena growth from the walk and the actual registered tag.
theorem link_growth {tree : Tree} {ids : List Nat} {stage : AffineView.Projection.State}
    (ready : Slots.Ready a.core.table) (same : Slots.Agrees a.forest tree)
    (model : Describes s ids tree stage) (stable : AffineView.Projection.Stable stage.forest ids)
    (live : History h s) (room : s.values.size + allowance ids + 1 ≤ radix)
    (tags : Available s a) {e : AffineView.Equation} {offset report}
    (x : e.x ∈ ids) (y : e.y ∈ ids) (shift : Live s offset e.view.offset)
    (call : relate h ids.length.log2 s a (encode e offset) = some (report,b,t)) :
    Growth h s t (allowance ids + 1) ∧ Available t b := by
  obtain ⟨status,fresh,u,old,grow,final⟩ := Links.relate_ok model stable live (by omega) x y shift
  obtain ⟨slots,done,matched⟩ := Slots.relate_ok same old
  have next := (Slots.related ready done).1
  have limit := grow.limit
  have previous : Available u (install a (encode e offset) status slots) := tags.kept grow.same
  rw [relate] at call
  obtain ⟨info,first,tail⟩ := Option.bind_eq_some_iff.mp call
  obtain rfl := Option.some.inj (first.symm.trans done)
  match status with
  | .error _ | .ok none =>
    cases tail
    exact ⟨⟨grow.live,grow.same,grow.monotone,by omega,grow.rewind⟩,previous⟩
  | .ok (some child) =>
    obtain ⟨⟨updated,v⟩,action,ends⟩ := Option.bind_eq_some_iff.mp tail
    cases ends
    have member : child ∈ ids := by
      have eq := final.1
      split at eq <;> try contradiction
      cases eq
      unfold induced
      simp only [AffineView.Equation.orient]
      split <;> first | exact (stable _ x).1 | exact (stable _ y).1
    have carrier : Slots.Agrees (install a (encode e offset) (.ok (some child)) slots).forest fresh :=
      matched
    obtain ⟨extra,visible⟩ := moved previous grow.live (by omega)
      (active next carrier final.2.tracks member) action
    exact ⟨grow.compose extra,visible⟩

-- The caller owns the arena mark. Once the old live prefix is
-- restored the same IDs, addresses, lookup signs, observer pairs
-- and fixed coordinates are observable again, even after rejection.
def restore (h : Hash) (now : State) (pool : Store) (m : Mark) (keep : Nat) := do
  let prior ← rollback now m
  return (prior,pool.rewind h keep)

theorem restored {n} (suffix : Extends a b) (allocation : Growth h s t n) :
    restore h b t (mark a) s.values.size = some (a,s) := by
  simp [restore,suffix.restore,allocation.restore]

theorem lookup {n} (suffix : Extends a b) (allocation : Growth h s t n) (fuel i) :
    ((restore h b t (mark a) s.values.size).bind fun (state,pool) =>
      Slots.find h pool state.core.table fuel i) = Slots.find h s a.core.table fuel i := by
  rw [restored suffix allocation]
  rfl

#print axioms Extends.trans
#print axioms Extends.restore
#print axioms appended
#print axioms registered
#print axioms related
#print axioms register_growth
#print axioms link_growth
#print axioms restored
#print axioms lookup
end No.WordPool.Links.Trail
