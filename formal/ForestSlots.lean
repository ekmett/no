import WordFind

/- Original IDs index a compact array of forest nodes. The only
   integer changed by the physical representation is a parent pointer.
   Missing IDs still behave as singletons, without allocating a cell. -/
namespace No.WordPool.Links.Slots

structure Cell where
  id : Nat
  node : Node

structure Table where
  index : Nat → Option Nat
  cells : Array Cell

def empty : Table := ⟨fun _ => none,#[]⟩

def translated (n : Node) (slot : Nat) := {n with parent := slot}

structure Mirrors (t : Table) (m : Nodes) : Prop where
  keys : ∀ i, (t.index i).isSome = (m i).isSome
  back : ∀ i k, t.index i = some k ↔ t.cells[k]?.map Cell.id = some i
  content : ∀ i k, t.index i = some k →
    ∃ parent, t.index (get m i).parent = some parent ∧
      t.cells[k]? = some ⟨i,translated (get m i) parent⟩

variable {t : Table} {m : Nodes} {i j k l : Nat}

theorem initial : Mirrors empty (fun _ => none) :=
  ⟨fun _ => rfl,by simp [empty],by simp [empty]⟩

theorem Mirrors.present (ok : Mirrors t m) (hit : t.index i = some k) :
    (m i).isSome := by rw [← ok.keys i,hit];rfl

theorem Mirrors.equal (ok : Mirrors t m) (a : t.index i = some k) (b : t.index j = some l) :
    k = l ↔ i = j := by
  have first := (ok.back _ _).mp a
  have second := (ok.back _ _).mp b
  constructor
  · intro eq;subst l;exact Option.some.inj (first.symm.trans second)
  · intro eq;subst j;exact Option.some.inj (a.symm.trans b)

theorem Mirrors.bound (ok : Mirrors t m) (a : t.index i = some k) : k < t.cells.size := by
  obtain ⟨_,_,hit⟩ := ok.content i k a
  exact (Array.getElem?_eq_some_iff.mp hit).choose

def insert (t : Table) (i : Nat) : Nat × Table :=
  match t.index i with
  | some k => (k,t)
  | none =>
    let k := t.cells.size
    (k,⟨fun j => if j = i then some k else t.index j,t.cells.push ⟨i,singleton k⟩⟩)

private theorem inserted (ok : Mirrors t m) (miss : t.index i = none) :
    let k := t.cells.size
    Mirrors ⟨fun j => if j = i then some k else t.index j,t.cells.push ⟨i,singleton k⟩⟩ (ensure m i) := by
  have absent : m i = none := by
    have h := (ok.keys i).symm
    simpa [miss] using h
  constructor
  · intro j;by_cases eq : j = i <;> simp [ensure,eq,ok.keys]
  · intro j pos
    by_cases cell : pos = t.cells.size
    · subst pos
      have fitting (id) : t.index id ≠ some t.cells.size := fun h =>
        Nat.lt_irrefl _ (ok.bound h)
      by_cases eq : j = i <;> simp [eq,fitting,Ne.symm]
    · by_cases eq : j = i
      · subst j
        simp [miss,Array.getElem?_push,cell,Ne.symm cell,← ok.back]
      · simp [eq,Array.getElem?_push,cell,ok.back]
  · intro j pos read
    by_cases eq : j = i
    · subst j
      simp only [if_true,Option.some.injEq] at read
      subst pos
      exact ⟨t.cells.size,by simp [get,ensure,absent,singleton],by
        simp [get,ensure,absent,singleton,translated]⟩
    · simp only [if_neg eq] at read
      obtain ⟨parent,seen,data⟩ := ok.content j pos read
      have different : (get m j).parent ≠ i := by intro e;rw [e,miss] at seen;contradiction
      exact ⟨parent,by simp [different,seen],by
        simp [Array.getElem?_push,Nat.ne_of_lt (ok.bound read),data]⟩

theorem insert_ok (ok : Mirrors t m) (i : Nat) :
    let (k,u) := insert t i
    u.index i = some k ∧ (∀ j l, t.index j = some l → u.index j = some l) ∧
    Mirrors u (ensure m i) := by
  rw [insert]
  cases read : t.index i with
  | some k =>
    have same : ensure m i = m := by
      obtain ⟨entry,seen⟩ := Option.isSome_iff_exists.mp (ok.present read)
      funext j;by_cases eq : j = i <;> simp [ensure,get,eq,seen]
    exact ⟨read,fun _ _ h => h,same.symm ▸ ok⟩
  | none =>
    refine ⟨by simp,?_,inserted ok read⟩
    intro j l old
    have diff : j ≠ i := by intro eq;subst j;rw [read] at old;contradiction
    simp [diff,old]

-- Update the winner's size, then install the edge at the child.
-- Descendants and all original IDs remain in the same array slots.
def attach (t : Table) (x y : Nat) (reflected : Bool) (offset : Word) :
    Option (Nat × Table) := do
  let a ← t.cells[x]?
  let b ← t.cells[y]?
  let first := t.cells.setIfInBounds y
    {b with node := {b.node with size := b.node.size + a.node.size}}
  let second := first.setIfInBounds x
    {a with node := {a.node with parent := y,reflected,offset}}
  return (a.id,{t with cells := second})

theorem attach_ok (ok : Mirrors t m) (left : t.index i = some k) (right : t.index j = some l)
    (different : i ≠ j) (sign : Bool) (delta : Word) :
    ∃ next, attach t k l sign delta = some (i,next) ∧ next.index = t.index ∧
      Mirrors next (Links.attach m i j sign delta) := by
  obtain ⟨p,pi,ai⟩ := ok.content i k left
  obtain ⟨q,qj,bj⟩ := ok.content j l right
  let child : Cell := ⟨i,{get m i with parent := l, reflected := sign,offset := delta}⟩
  let parent : Cell := ⟨j,{get m j with parent := q,size := (get m j).size+(get m i).size}⟩
  let next : Table := ⟨t.index,(t.cells.setIfInBounds l parent).setIfInBounds k child⟩
  have atIndex (z : Nat) :
      next.cells[z]? = if k=z then some child else if l=z then some parent else t.cells[z]? := by
    simp only [next,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,
      if_pos (ok.bound left),if_pos (ok.bound right)]
  refine ⟨next,by simp [attach,ai,bj,translated,next,child,parent],rfl,?_,?_,?_⟩
  · intro id
    by_cases x : id = i
    · subst id;simp [next,left,Links.attach]
    by_cases y : id = j
    · subst id;simp [next,right,Links.attach,Ne.symm different]
    simp [next,Links.attach,x,y,ok.keys]
  · intro id pos
    rw [atIndex]
    change t.index id = some pos ↔ _
    rw [ok.back]
    by_cases x : k = pos
    · subst pos;simp [ai,child]
    by_cases y : l = pos
    · subst pos;simp [bj,parent,x]
    simp [x,y]
  · intro id pos key
    change t.index id = some pos at key
    change ∃ a, t.index _ = some a ∧ _
    rw [atIndex]
    by_cases x : id = i
    · subst id
      obtain rfl := Option.some.inj (key.symm.trans left)
      exact ⟨l,by simpa [get,Links.attach] using right,by simp [get,Links.attach,child,translated]⟩
    have a : k ≠ pos := mt (ok.equal left key).mp (Ne.symm x)
    by_cases y : id = j
    · subst id
      obtain rfl := Option.some.inj (key.symm.trans right)
      exact ⟨q,by simpa [get,Links.attach,x] using qj,
        by simp [get,Links.attach,parent,translated,a,x]⟩
    have b : l ≠ pos := mt (ok.equal right key).mp (Ne.symm y)
    obtain ⟨r,prev,original⟩ := ok.content id pos key
    exact ⟨r,by simpa [get,Links.attach,x,y] using prev,by
      simpa [get,Links.attach,x,y,a,b] using original⟩

-- Read only array slots after the initial lookup. The integer in a
-- returned slot is its original wire, irrespective of insertion order.
def walk (h : Hash) (t : Table) (fuel k : Nat) (s : Store) (reflected : Bool) (offset : Word) :
    Option (Nat × Bool × Word × Store) := do
  let cell ← t.cells[k]?
  if cell.node.parent = k then return (k,reflected,offset,s)
  let n+1 := fuel | none
  let (next,w,u) ← Views.compose h s reflected cell.node.reflected offset cell.node.offset
  walk h t n cell.node.parent u next w

variable {h : Hash} {fuel : Nat} {s u : Store} {flip sign : Bool} {a v : Word}

theorem walk_ok (ok : Mirrors t m) (located : t.index i = some k)
    (prior : Links.walk h m fuel i s flip a = some (j,sign,v,u)) :
    ∃ l, t.index j = some l ∧ walk h t fuel k s flip a = some (l,sign,v,u) := by
  induction fuel generalizing s i k flip a with
  | zero =>
    obtain ⟨p,pe,cell⟩ := ok.content i k located
    have same := ok.equal pe located
    rw [Links.walk.eq_def] at prior
    by_cases stop : (get m i).parent = i
    · simp [stop] at prior
      obtain ⟨rfl,rfl,rfl,rfl⟩ := prior
      exact ⟨k,located,by rw [walk.eq_def];simp [cell,translated,same.mpr stop]⟩
    · simp [stop] at prior
  | succ fuel ih =>
    obtain ⟨p,pe,cell⟩ := ok.content i k located
    have same := ok.equal pe located
    rw [Links.walk.eq_def] at prior
    by_cases stop : (get m i).parent = i
    · simp [stop] at prior
      obtain ⟨rfl,rfl,rfl,rfl⟩ := prior
      exact ⟨k,located,by rw [walk.eq_def];simp [cell,translated,same.mpr stop]⟩
    · cases step : Views.compose h s flip (get m i).reflected a (get m i).offset with
      | none => simp [stop,step] at prior
      | some data =>
        obtain ⟨b,w,r⟩ := data
        simp [stop,step] at prior
        obtain ⟨root,key,call⟩ := ih pe prior
        exact ⟨root,key,by rw [walk.eq_def];simp [cell,translated,mt same.mp stop,step,call]⟩

def find (h : Hash) (s : Store) (t : Table) (fuel i : Nat) : Option (Nat × Bool × Word × Store) := do
  let some k := t.index i | return (i,false,single 0,s)
  let (root,reflected,offset,u) ← walk h t fuel k s false (single 0)
  let cell ← t.cells[root]?
  return (cell.id,reflected,offset,u)

theorem find_ok (ok : Mirrors t m)
    (prior : Links.find h s m fuel i = some (j,sign,v,u)) :
    find h s t fuel i = some (j,sign,v,u) := by
  cases hit : t.index i with
  | none =>
    have miss : m i = none := by simpa [hit] using (ok.keys i).symm
    have same : Links.find h s m fuel i = some (i,false,single 0,s) := by
      rw [Links.find,Links.walk.eq_def];simp [get,miss,singleton]
    rw [same] at prior
    simpa [find,hit] using prior
  | some k =>
    obtain ⟨l,loc,call⟩ := walk_ok ok hit prior
    obtain ⟨_,_,entry⟩ := ok.content j l loc
    simp [find,hit,call,entry]

#print axioms initial
#print axioms insert_ok
#print axioms attach_ok
#print axioms walk_ok
#print axioms find_ok
end No.WordPool.Links.Slots
