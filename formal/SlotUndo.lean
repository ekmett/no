import ForestJoin

/- Test-only reversible affine trial. A child keeps its former size.
   Later edits are unwound first, so resetting its own edge and
   subtracting that saved size suffices to undo the parent update. -/
namespace No.WordPool.Links.Slots

structure Ready (t : Table) : Prop where
  unique : ∀ (i : Nat) (c : Cell), t.cells[i]? = some c → t.index c.id = some i
  root : ∀ (i : Nat) (c : Cell), t.cells[i]? = some c → c.node.parent = i →
    c.node.reflected = false ∧ c.node.offset = single 0

theorem ready_empty : Ready empty := ⟨by simp [empty],by simp [empty]⟩

def erase (t : Table) (x : Nat) : Option Table := do
  let k ← t.index x
  let cell ← t.cells.back?
  guard (cell.id = x ∧ k = t.cells.pop.size)
  return ⟨fun i => if i = x then none else t.index i,t.cells.pop⟩

variable {t u : Table} {x y k l : Nat} {a b : Cell}

theorem Ready.insert (ok : Ready t) (x : Nat) :
    let fresh := Slots.insert t x
    Ready fresh.2 ∧ (∀ j ≠ x, fresh.2.index j = t.index j) ∧
      (if t.index x = none then erase fresh.2 x = some t else fresh.2 = t) := by
  rw [Slots.insert]
  cases found : t.index x with
  | some k => exact ⟨ok,fun _ _ => rfl,by simp⟩
  | none =>
    have same : (fun i => if i = x then none else
        if i = x then some t.cells.size else t.index i) = t.index := by
      funext i
      by_cases eq : i = x <;> simp [eq,found]
    refine ⟨⟨?_,?_⟩,fun j ne => by simp [ne],?_⟩
    · intro i c atIndex
      simp only [Array.getElem?_push] at atIndex
      split at atIndex
      · next endPos => cases atIndex;simp [endPos]
      · have old := ok.unique _ _ atIndex
        have ne : c.id ≠ x := by intro eq;rw [eq,found] at old;contradiction
        simp [ne,old]
    · intro i c atIndex
      simp only [Array.getElem?_push] at atIndex
      split at atIndex
      · cases atIndex;exact fun _ => ⟨rfl,rfl⟩
      · exact ok.root _ _ atIndex
    · simp only [if_true,erase,Array.back?_push,Array.pop_push,bind,Option.bind,
        and_self,guard,pure,same]

def detach (t : Table) (x : Nat) : Option Table := do
  let i ← t.index x
  let child ← t.cells[i]?
  let j := child.node.parent
  let parent ← t.cells[j]?
  guard (child.node.size ≤ parent.node.size)
  let entries := t.cells.setIfInBounds i
    {child with node := {child.node with parent := i,reflected := false,offset := single 0}}
  let original := entries.setIfInBounds j
    {parent with node := {parent.node with size := parent.node.size - child.node.size}}
  return {t with cells := original}

private theorem untied (old : Ready t) (child : t.cells[k]? = some a)
    (parent : t.cells[l]? = some b) (root : a.node.parent = k) (diff : k ≠ l)
    (flip : Bool) (shift : Word) :
    let small := {a with node := {a.node with parent := l,reflected := flip,offset := shift}}
    let large := {b with node := {b.node with size := b.node.size+a.node.size}}
    let cells := (t.cells.setIfInBounds l large).setIfInBounds k small
    let now := {t with cells}
    Ready now ∧ detach now a.id = some t := by
  intro small large cells now
  have i := (Array.getElem?_eq_some_iff.mp child).choose
  have j := (Array.getElem?_eq_some_iff.mp parent).choose
  have atIndex (pos) : cells[pos]? = if k = pos then some small
      else if l = pos then some large else t.cells[pos]? := by
    simp only [cells,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,if_pos i,if_pos j]
  have length : cells.size = t.cells.size := by simp [cells]
  have index : now.index = t.index := rfl
  have data : now.cells = cells := rfl
  constructor
  · constructor
    · intro z c read
      rw [data,atIndex] at read
      rw [index]
      split at read
      · next eq => cases read;rw [← eq];exact old.unique k a child
      · split at read
        · next eq => cases read;rw [← eq];exact old.unique l b parent
        · exact old.unique _ _ read
    · intro z c read
      rw [data,atIndex] at read
      split at read
      · next eq => cases read;simp [small,← eq,Ne.symm diff]
      · split at read
        · next eq => cases read;rw [← eq];exact old.root l b parent
        · exact old.root _ _ read
  · have restored : ((cells.setIfInBounds k a).setIfInBounds l b) = t.cells := by
      apply Array.ext_getElem?
      intro pos
      simp only [Array.getElem?_setIfInBounds,Array.size_setIfInBounds,length,if_pos i,if_pos j,
        atIndex]
      by_cases first : k=pos
      · subst pos;simp [child,Ne.symm diff]
      · by_cases second : l=pos
        · subst pos;simp [parent]
        · simp [first,second]
    have back : {small with node := {small.node with parent := k,reflected := false,offset := single 0}} = a := by
      obtain ⟨orientation,value⟩ := old.root _ _ child root
      simp [small,← root,← orientation,← value]
    have shrunk : {large with node := {large.node with size := large.node.size-small.node.size}} = b := by
      simp [small,large]
    have turn : small.node.parent = l := rfl
    have enough : small.node.size ≤ large.node.size := Nat.le_add_left ..
    rw [detach]
    simp only [index,data,old.unique _ _ child,atIndex,if_true,turn,if_neg diff,guard,
      if_pos enough,bind,Option.bind,pure,back,shrunk,restored]

theorem detach_ok (ok : Ready t) (child : t.cells[k]? = some a)
    (root : a.node.parent = k) (diff : k ≠ l) {flip shift}
    (call : attach t k l flip shift = some (x,u)) :
    Ready u ∧ detach u x = some t := by
  rw [attach,child] at call
  cases parent : t.cells[l]? with
  | none => simp [parent] at call
  | some b =>
    simp [parent] at call
    obtain ⟨rfl,rfl⟩ := call
    exact untied ok child parent root diff flip shift

def Top (t : Table) (k : Nat) :=
  ∃ c : Cell, t.cells[k]? = some c ∧ c.node.parent = k

variable {h : Hash} {fuel : Nat} {s v : Store} {flip sign : Bool} {w z : Word}

theorem walk_top (call : walk h t fuel k s flip w = some (l,sign,z,v)) : Top t l := by
  induction fuel generalizing k s flip w with
  | zero =>
    rw [walk.eq_def] at call
    cases read : t.cells[k]? with
    | none => simp [read] at call
    | some c =>
      simp [read] at call
      obtain ⟨root,rfl,_⟩ := call
      exact ⟨c,read,root⟩
  | succ n ih =>
    rw [walk.eq_def] at call
    cases read : t.cells[k]? with
    | none => simp [read] at call
    | some c =>
      by_cases root : c.node.parent = k
      · simp [read,root] at call
        obtain ⟨rfl,_⟩ := call
        exact ⟨c,read,root⟩
      · cases step : Views.compose h s flip c.node.reflected w c.node.offset with
        | none => simp [read,root,step] at call
        | some data =>
          obtain ⟨_,_,_⟩ := data
          simp [read,root,step] at call
          exact ih call

def popIf (missing : Bool) (x : Nat) (t : Table) :=
  if missing then erase t x else some t

private theorem inserted_top (ok : Ready t) {l : Link} :
    let (_,one) := insert t l.x
    let (_,both) := insert one l.y
    Ready both ∧ (popIf (l.x != l.y && (t.index l.y).isNone) l.y both).bind
      (popIf (t.index l.x).isNone l.x) = some t := by
  obtain ⟨first,stay,restore⟩ := ok.insert l.x
  obtain ⟨both,_,undo⟩ := first.insert l.y
  have existing : (insert t l.x).2.index l.x ≠ none := by
    rw [insert]
    cases found : t.index l.x <;> simp [found]
  have condition : (l.x != l.y && (t.index l.y).isNone) = ((insert t l.x).2.index l.y).isNone := by
    by_cases same : l.x = l.y
    · rw [← same];simp;exact Option.isSome_iff_ne_none.mpr existing
    · simp [same,stay _ (Ne.symm same)]
  have reverse_one {base after : Table} {i : Nat}
      (inv : if base.index i = none then erase after i = some base else after = base) :
      popIf (base.index i).isNone i after = some base := by
    by_cases present : base.index i = none <;> simp [popIf,present] at inv ⊢ <;> assumption
  dsimp only
  exact ⟨both,by rw [condition,reverse_one undo];exact reverse_one restore⟩

theorem resolved {l e : Link} (ok : Ready t)
    (call : resolve h s t fuel l = some (u,e,v)) :
    Ready u ∧ Top u e.x ∧ Top u e.y ∧
      (popIf (l.x != l.y && (t.index l.y).isNone) l.y u).bind
        (popIf (t.index l.x).isNone l.x) = some t := by
  have insertions := inserted_top (l:=l) ok
  simp only [resolve] at call
  obtain ⟨⟨x,_,_,_⟩,left,rest⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨⟨y,_,_,_⟩,right,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,endStep⟩ := Option.bind_eq_some_iff.mp rest
  cases endStep
  exact ⟨insertions.1,walk_top left,walk_top right,insertions.2⟩

def unlink (t : Table) : Report → Option Table
  | .ok (some child) => detach t child
  | _ => some t

theorem merged {e : Link} {report out pins} (ok : Ready t) (x : Top t e.x) (y : Top t e.y)
    (call : merge h s t pins e = some (report,out,v)) :
    Ready out.table ∧ unlink out.table report = some t ∧ ∃ suffix, out.pins = pins ++ suffix := by
  obtain ⟨a,first,root⟩ := x
  obtain ⟨b,last,top⟩ := y
  simp only [merge,first,last,bind,Option.bind] at call
  by_cases same : e.x = e.y
  · rw [if_pos same] at call
    cases outcome : cycle h s pins ⟨a.id,b.id,e.reflected,e.offset⟩ with
    | none => simp [outcome] at call
    | some info =>
      obtain ⟨saved,store⟩ := info
      cases saved with
      | none =>
        simp [outcome] at call
        obtain ⟨rfl,rfl,rfl⟩ := call
        exact ⟨ok,rfl,[],by simp⟩
      | some ps =>
        simp [outcome] at call
        obtain ⟨rfl,rfl,rfl⟩ := call
        refine ⟨ok,rfl,?_⟩
        cases sign : e.reflected with
        | false =>
          by_cases sameOffset : e.offset = single 0 <;> simp [cycle,sign,sameOffset] at outcome
          exact ⟨[],by simp [outcome.1]⟩
        | true =>
          cases div : Arithmetic.divide Binary.wide h s e.offset (single 2) with
          | none => simp [cycle,sign,div] at outcome
          | some result =>
            obtain ⟨n,rem,_⟩ := result
            by_cases exact : rem = single 0 <;> simp [cycle,sign,div,exact] at outcome
            exact ⟨[(a.id,n)],outcome.1.symm⟩
  · rw [if_neg same] at call
    cases turn : orient h s e (decide (b.node.size < a.node.size)) with
    | none => simp [turn] at call
    | some oriented =>
      obtain ⟨edge,store⟩ := oriented
      cases attached : attach t edge.x edge.y edge.reflected edge.offset with
      | none => simp [turn,attached] at call
      | some updated =>
        obtain ⟨child,next⟩ := updated
        simp [turn,attached] at call
        obtain ⟨rfl,rfl,rfl⟩ := call
        have direction : edge.x = e.x ∧ edge.y = e.y ∨ edge.x = e.y ∧ edge.y = e.x := by
          simp only [orient] at turn
          split at turn
          · simp [Option.bind_eq_some_iff] at turn
            obtain ⟨_,_,_,rfl,_⟩ := turn
            exact .inr ⟨rfl,rfl⟩
          · cases turn;exact .inl ⟨rfl,rfl⟩
        have reversible : Ready next ∧ detach next child = some t := by
          rcases direction with ⟨left,right⟩|⟨left,right⟩ <;> rw [left,right] at attached
          · exact detach_ok ok first root same attached
          · exact detach_ok ok last top (Ne.symm same) attached
        exact ⟨reversible.1,reversible.2,[],by simp⟩

-- The link record is popped before either insertion. The second
-- endpoint has one record only when it was missing and distinct.
theorem related {tree out : State} {link report} (ok : Ready tree.table)
    (call : relate h s tree fuel link = some (report,out,v)) :
    Ready out.table ∧ (∃ suffix, out.pins = tree.pins ++ suffix) ∧
    ((unlink out.table report).bind (popIf (link.x != link.y && (tree.table.index link.y).isNone) link.y)).bind
      (popIf (tree.table.index link.x).isNone link.x) = some tree.table := by
  rw [relate] at call
  obtain ⟨⟨t,e,u⟩,done,run⟩ := Option.bind_eq_some_iff.mp call
  obtain ⟨active,a,b,earlier⟩ := resolved ok done
  obtain ⟨final,one,pins⟩ := merged active a b run
  rw [one]
  exact ⟨final,pins,earlier⟩

#print axioms Ready.insert
#print axioms detach_ok
#print axioms walk_top
#print axioms resolved
#print axioms merged
#print axioms related
end No.WordPool.Links.Slots
