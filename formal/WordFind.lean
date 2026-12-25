import WordViews
import ComponentSizes

/- The parent-pointer walk of the affine forest. A stored edge takes
   the parent value to the child value. A missing position still reads
   as a singleton, and looking it up does not install a new entry. -/
namespace No.WordPool.Links
open AffineView SharedCalc.Pooled Centered Views

structure Node where
  parent : Nat
  reflected : Bool
  offset : Word
  size : Nat

abbrev Nodes := Nat → Option Node

def singleton (i : Nat) : Node := ⟨i,false,single 0,1⟩

def get (m : Nodes) (i : Nat) := (m i).getD (singleton i)

inductive Path (s : Store) (m : Nodes) : Nat → Nat → View → Nat → Prop
  | root {i} (stop : (get m i).parent = i) : Path s m i i View.identity 0
  | edge {i k shift v n} (take : (get m i).parent ≠ i)
      (offset : Live s (get m i).offset shift)
      (parent : Path s m (get m i).parent k v n) :
      Path s m i k ((View.mk (get m i).reflected shift).comp v) (n+1)

variable {h : Hash} {s t : Store} {m : Nodes} {i k n : Nat} {v : View}

theorem Path.kept (p : Path s m i k v n) (old : Preserves s.values t.values) :
    Path t m i k v n := by
  induction p with
  | root stop => exact .root stop
  | edge take held _ ih => exact .edge take (held.kept old) ih

theorem Path.terminal (p : Path s m i k v n) : (get m k).parent = k := by
  induction p with
  | root stop => exact stop
  | edge _ _ _ ih => exact ih

-- The fuel only totalizes the model for arbitrary inputs. Valid
-- forests supply it from the number of positions, never a word value.
def walk (h : Hash) (m : Nodes) (fuel i : Nat) (s : Store) (reflected : Bool) (shift : Word) :
    Option (Nat × Bool × Word × Store) := do
  let node := get m i
  if node.parent = i then return (i,reflected,shift,s)
  let n+1 := fuel | none
  let (next,w,t) ← compose h s reflected node.reflected shift node.offset
  walk h m n node.parent t next w

theorem Path.walk_ok (p : Path s m i k v n) (live : History h s)
    (room : s.values.size+n ≤ radix) {fuel} (enough : n ≤ fuel)
    {a : View} {w} (offset : Live s w a.offset) :
    ∃ y t, walk h m fuel i s a.reflected w = some (k,(a.comp v).reflected,y,t) ∧
      Live t y (a.comp v).offset ∧ Growth h s t n := by
  induction n generalizing s i v a w fuel with
  | zero =>
    cases p
    rename_i stop
    rw [View.comp_right]
    exact ⟨w,s,by cases fuel <;> rw [walk] <;> simp [stop],offset,Growth.refl live _⟩
  | succ n ih =>
    cases p
    rename_i shift v take held parent
    obtain _|fuel := fuel
    · omega
    let link : View := ⟨(get m i).reflected,shift⟩
    obtain ⟨y,t,first,edge,more⟩ := compose_ok (g:=link) live (by omega) offset held
    have size := more.limit
    obtain ⟨z,u,last,result,next⟩ :=
      ih (parent.kept more.same) more.live (by omega) (fuel:=fuel) (by omega) edge
    rw [View.comp_assoc] at last result
    refine ⟨z,u,?_,result,by rw [Nat.add_comm];exact more.compose next⟩
    rw [walk]
    simp only [take,if_false,bind,Option.bind]
    change compose h s a.reflected (get m i).reflected w (get m i).offset = _ at first
    rw [first]
    exact last

def find (h : Hash) (s : Store) (m : Nodes) (fuel i : Nat) :=
  walk h m fuel i s false (single 0)

theorem Path.find_ok (p : Path s m i k v n) (live : History h s)
    (room : s.values.size+n ≤ radix) {fuel} (enough : n ≤ fuel) :
    ∃ y t, find h s m fuel i = some (k,v.reflected,y,t) ∧
      Live t y v.offset ∧ Growth h s t n := by
  have ok := p.walk_ok live room enough (a:=View.identity) (literal s 0)
  rw [View.comp_left] at ok
  exact ok

-- Materializing an absent singleton changes only key presence.
def ensure (m : Nodes) (i : Nat) : Nodes :=
  fun j => if j = i then some (get m j) else m j

@[simp] theorem get_ensure (m : Nodes) (i j : Nat) :
    get (ensure m i) j = get m j := by
  by_cases eq : j = i <;> simp [get,ensure,eq]

theorem Path.ensure (p : Path s m i k v n) (a : Nat) :
    Path s (Links.ensure m a) i k v n := by
  induction p with
  | root stop => exact .root (by simpa)
  | @edge i k shift v n take held _ ih =>
    have next := Path.edge (s:=s) (m:=Links.ensure m a) (i:=i) (k:=k) (shift:=shift)
      (v:=v) (n:=n) (by simpa) (by simpa) (by simpa)
    simpa using next

def attach (m : Nodes) (x y : Nat) (reflected : Bool) (offset : Word) : Nodes :=
  fun j =>
    if j = x then some {get m x with parent := y,reflected,offset}
    else if j = y then some {get m y with size := (get m y).size + (get m x).size}
    else m j

variable {x y : Nat} {w : Word} {e : View}

private theorem child (m : Nodes) (x y : Nat) (b : Bool) (w : Word) :
    get (attach m x y b w) x = {get m x with parent := y,reflected := b,offset := w} := by
  simp [get,attach]

private theorem winner (m : Nodes) (b : Bool) (w : Word) (diff : x ≠ y) :
    get (attach m x y b w) y = {get m y with size := (get m y).size + (get m x).size} := by
  simp [get,attach,Ne.symm diff]

private theorem unchanged (m : Nodes) (b : Bool) (w : Word) (a : i ≠ x) (c : i ≠ y) :
    get (attach m x y b w) i = get m i := by
  simp [get,attach,a,c]

theorem Path.attach (p : Path s m i k v n) (a : (get m x).parent = x)
    (b : (get m y).parent = y) (diff : x ≠ y) (offset : Live s w e.offset) :
    Path s (Links.attach m x y e.reflected w) i (if k = x then y else k)
      (if k = x then v.comp e else v) (if k = x then n+1 else n) := by
  induction p with
  | @root i stop =>
    by_cases hit : i = x
    · subst i
      simp only [if_true,View.comp_left]
      have joined := Path.edge (s:=s) (m:=Links.attach m x y e.reflected w) (i:=x) (k:=y)
        (shift:=e.offset) (v:=View.identity) (n:=0)
        (by simpa [child] using Ne.symm diff) (by simpa [child] using offset)
        (by rw [child];exact .root (by rw [winner _ _ _ diff];exact b))
      simpa only [child,View.comp_right] using joined
    simp only [if_neg hit]
    apply Path.root
    by_cases peer : i = y
    · subst i;rw [winner _ _ _ diff];exact b
    · rw [unchanged _ _ _ hit peer];exact stop
  | @edge i k shift v n take held _ ih =>
    have left : i ≠ x := by rintro rfl;contradiction
    have right : i ≠ y := by rintro rfl;contradiction
    have keep := unchanged m e.reflected w left right
    have joined := Path.edge (s:=s) (m:=Links.attach m x y e.reflected w) (i:=i)
      (shift:=shift) (by rwa [keep]) (by rwa [keep]) (by rw [keep];exact ih)
    by_cases moved : k = x <;> simpa [moved,keep,View.comp_assoc] using joined

-- Sizes count original positions. Along a path of length n, the
-- component at the top contains at least 2^n such positions.
structure Tracks (s : Store) (m : Nodes) (f : Forest) (ids : List Nat) : Prop where
  path : ∀ i ∈ ids, ∃ n, Path s m i (f.root i) (f.view i) n ∧ 2^n ≤ f.size ids (f.root i)
  count : ∀ i ∈ ids, f.root i = i → (get m i).size = f.size ids i

variable {f : Forest} {ids : List Nat}

theorem Tracks.initial (distinct : ids.Nodup) : Tracks s (fun _ => none) start ids := by
  constructor
  · intro i hit
    exact ⟨0,.root rfl,by change 1 ≤ start.size ids i;simp [Forest.size_start distinct hit]⟩
  · intro i hit _
    rw [Forest.size_start distinct hit]
    rfl

theorem Tracks.kept (ok : Tracks s m f ids) (old : Preserves s.values t.values) :
    Tracks t m f ids := by
  refine ⟨?_,ok.count⟩
  intro i hit
  obtain ⟨n,p,bound⟩ := ok.path i hit
  exact ⟨n,p.kept old,bound⟩

theorem Tracks.ensure (ok : Tracks s m f ids) (i : Nat) :
    Tracks s (Links.ensure m i) f ids := by
  constructor
  · intro j hit
    obtain ⟨n,p,bound⟩ := ok.path j hit
    exact ⟨n,p.ensure i,bound⟩
  · intro j hit key
    rw [get_ensure]
    exact ok.count j hit key

theorem Tracks.terminal (ok : Tracks s m f ids) (hit : i ∈ ids) (root : f.root i = i) :
    (get m i).parent = i := by
  obtain ⟨n,p,_⟩ := ok.path i hit
  simpa [root] using p.terminal

theorem Tracks.read (ok : Tracks s m f ids) (live : History h s)
    (room : s.values.size + ids.length.log2 ≤ radix) (hit : i ∈ ids) :
    ∃ w t n, find h s m ids.length.log2 i = some (f.root i,(f.view i).reflected,w,t) ∧
      Live t w (f.view i).offset ∧ Growth h s t n ∧
      n ≤ (f.size ids (f.root i)).log2 ∧ n ≤ ids.length.log2 := by
  obtain ⟨n,p,weight⟩ := ok.path i hit
  have positive := f.size_pos hit
  have cap := f.size_le ids (f.root i)
  have within := (Nat.le_log2 (by omega : ids.length ≠ 0)).mpr (Nat.le_trans weight cap)
  obtain ⟨w,t,call,held,grow⟩ := p.find_ok live (by omega) within
  exact ⟨w,t,n,call,held,grow,(Nat.le_log2 (by omega)).mpr weight,within⟩

-- A size addition cannot overflow if the supplied list of original
-- positions fits the host counter. The old child size is retained.
theorem Tracks.sum_bound (ok : Tracks s m f ids) {edge : Equation}
    (x : edge.x ∈ ids) (y : edge.y ∈ ids) (left : f.root edge.x = edge.x)
    (right : f.root edge.y = edge.y) (diff : edge.x ≠ edge.y) :
    (get m edge.y).size + (get m edge.x).size ≤ ids.length := by
  rw [ok.count _ x left,ok.count _ y right,Nat.add_comm]
  exact Forest.sum_le diff f ids

theorem Tracks.attach (ok : Tracks s m f ids) {edge : Equation}
    (x : edge.x ∈ ids) (y : edge.y ∈ ids) (left : f.root edge.x = edge.x)
    (right : f.root edge.y = edge.y) (diff : edge.x ≠ edge.y)
    (small : (get m edge.x).size ≤ (get m edge.y).size) (offset : Live s w edge.view.offset) :
    Tracks s (Links.attach m edge.x edge.y edge.view.reflected w) (f.attach edge) ids := by
  rw [ok.count _ x left,ok.count _ y right] at small
  constructor
  · intro i hit
    obtain ⟨n,p,weight⟩ := ok.path i hit
    have path := p.attach (ok.terminal x left) (ok.terminal y right) diff offset
    by_cases moved : f.root i = edge.x
    · rw [moved] at weight
      have double := Forest.size_double diff f ids small
      refine ⟨n+1,by simpa [Forest.attach,moved] using path,?_⟩
      have now : (f.attach edge).root i = edge.y := by simp [Forest.attach,moved]
      rw [now,Nat.pow_succ]
      omega
    · refine ⟨n,by simpa [Forest.attach,moved] using path,?_⟩
      have same : (f.attach edge).root i = f.root i := by simp [Forest.attach,moved]
      rw [same,Forest.size_attach diff,if_neg moved]
      split
      · next winner => rw [winner] at weight;omega
      · exact weight
  · intro i hit root
    have old : f.root i = i := by
      simp only [Forest.attach] at root
      split at root
      · next moved => subst i;exact right
      · exact root
    have ne : i ≠ edge.x := by
      intro eq
      subst i
      simp [Forest.attach,left,Ne.symm diff] at root
    rw [Forest.size_attach diff,if_neg ne]
    by_cases top : i = edge.y
    · subst i
      rw [winner _ _ _ diff,if_pos rfl,← ok.count _ x left,← ok.count _ y right]
      exact Nat.add_comm _ _
    · rw [unchanged _ _ _ ne top,if_neg top,ok.count i hit old]

#print axioms Path.walk_ok
#print axioms Path.find_ok
#print axioms Path.attach
#print axioms Tracks.initial
#print axioms Tracks.read
#print axioms Tracks.sum_bound
#print axioms Tracks.attach
end No.WordPool.Links
