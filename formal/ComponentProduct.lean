import AnswerSupport

/- Independent argument tables carry original source addresses. A join
   chooses one row from each table, restoring only the requested inputs.
   Computed fields and the final statement check remain at the caller. -/
namespace No.AnswerSupport
open SignedText

theorem selects {xs ys : List Int} (len : xs.length = ys.length) (mask : List Bool) :
    select mask xs = select mask ys ↔
    ∀ i : Nat, mask[i]? = some true → xs[i]? = ys[i]? := by
  induction mask generalizing xs ys with
  | nil => simp [select]
  | cons b mask ih =>
    cases xs <;> cases ys <;> simp at len
    · simp [select]
    rename_i x xs y ys
    have prev := ih len
    unfold select at prev
    have step {p : Nat → Prop} : (∀ i, p i) ↔ p 0 ∧ ∀ i, p (i+1) :=
      ⟨fun h => ⟨h 0,fun i => h _⟩,fun h n => by cases n; exact h.1; exact h.2 _⟩
    rw [step]
    cases b <;> simp [select,prev]

namespace Components
abbrev Seed := List Int

-- A candidate may still fail a test. Coverage and distinctness concern
-- only the mask. This keeps the unsplit reconstruction proof applicable.
structure Table (q : Query) (mask : List Bool) (rows : List Seed) : Prop where
  distinct : (rows.map (select mask)).Nodup
  width : ∀ r ∈ rows, r.length = q.args.size
  cover : ∀ r : Seed, Statement q r.toArray →
    ∃ s ∈ rows, select mask s = select mask r

variable {q : Query} {m : List Bool} {ks : List Nat} {k : Nat}
  {f : Nat → Nat} {xs ys : List Seed}

def columns (f : Nat → Nat) (ks : List Nat) (m : List Bool) :=
  m.zipIdx.map fun (v,i) => v && ks.contains (f i)

@[simp] theorem column {i : Nat} :
    (columns f ks m)[i]? = some true ↔ m[i]? = some true ∧ f i ∈ ks := by
  cases hit : m[i]? <;> simp [columns,List.getElem?_zipIdx,hit]

private def merge (n : Nat) (f : Nat → Nat) (k : Nat) (x y : Seed) : Seed :=
  let left := x.toArray
  let right := y.toArray
  (List.range n).map fun i => (if f i == k then left else right)[i]?.getD 0

@[simp] private theorem merged_length (n f k x y) : (merge n f k x y).length = n := by
  simp [merge]

private theorem at_merge {n : Nat} {x y : Seed} (lx : x.length = n) (ly : y.length = n) (i) :
    (merge n f k x y)[i]? = if f i = k then x[i]? else y[i]? := by
  by_cases bound : i < n
  · have l : i < x.length := by omega
    have r : i < y.length := by omega
    by_cases own : f i = k <;>
      simp [merge,List.getElem?_map,List.getElem?_range bound,own,l,r]
  · simp only [List.getElem?_eq_none (i:=i) (l:=merge n f k x y) (by simp; omega),
      List.getElem?_eq_none (i:=i) (l:=x) (by omega),List.getElem?_eq_none (i:=i) (l:=y) (by omega),ite_self]

-- Equality at the joined input positions recovers both original
-- selections, even if their coordinates were interleaved or repeated.
private theorem separates {n : Nat} {x y a b : Seed} (fresh : k ∉ ks)
    (lx : x.length = n) (ly : y.length = n) (la : a.length = n) (lb : b.length = n)
    (eq : select (columns f (k::ks) m) (merge n f k x y) =
      select (columns f (k::ks) m) (merge n f k a b)) :
    select (columns f [k] m) x = select (columns f [k] m) a ∧
    select (columns f ks m) y = select (columns f ks m) b := by
  have same := (selects (by simp) _).mp eq
  constructor
  · apply (selects (lx.trans la.symm) _).mpr
    intro i hi
    obtain ⟨kept,h⟩ := column.mp hi
    have owner := List.mem_singleton.mp h
    simpa [at_merge lx ly,at_merge la lb,owner] using
      same i (column.mpr ⟨kept,List.mem_cons.mpr (.inl owner)⟩)
  · apply (selects (ly.trans lb.symm) _).mpr
    intro i hi
    obtain ⟨kept,h⟩ := column.mp hi
    have diff : f i ≠ k := fun e => fresh (e ▸ h)
    simpa [at_merge lx ly,at_merge la lb,diff] using
      same i (column.mpr ⟨kept,List.mem_cons.mpr (.inr h)⟩)

def cross (n : Nat) (f : Nat → Nat) (k : Nat) (xs ys : List Seed) :=
  xs.flatMap fun x => ys.map (merge n f k x)

theorem size (n f k xs ys) : (cross n f k xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    change (ys.map (merge n f k x) ++ cross n f k xs ys).length = _
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem Table.join (fresh : k ∉ ks)
    (left : Table q (columns f [k] m) xs) (right : Table q (columns f ks m) ys) :
    Table q (columns f (k::ks) m) (cross q.args.size f k xs ys) := by
  constructor
  · have a := left.distinct
    have b := right.distinct
    simp only [List.Nodup,List.pairwise_map] at a b ⊢
    rw [cross,List.pairwise_flatMap]
    constructor
    · intro x hx
      rw [List.pairwise_map]
      apply b.imp_of_mem
      intro y z hy hz diff same
      exact diff (separates fresh (left.width x hx) (right.width y hy)
        (left.width x hx) (right.width z hz) same).2
    · apply a.imp_of_mem
      intro x u hx hu diff _ leftRow _ rightRow same
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp leftRow
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp rightRow
      exact diff (separates fresh (left.width x hx) (right.width y hy)
        (left.width u hu) (right.width z hz) same).1
  · intro row hit
    obtain ⟨_,_,more⟩ := List.mem_flatMap.mp hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp more
    simp
  · intro row h
    have len : q.args.size = row.length := by simpa using h.1
    obtain ⟨x,hx,a⟩ := left.cover row h
    obtain ⟨y,hy,b⟩ := right.cover row h
    have lx := left.width x hx
    have ly := right.width y hy
    refine ⟨merge q.args.size f k x y,List.mem_flatMap.mpr
      ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,?_⟩
    apply (selects (by rw [merged_length,len]) _).mpr
    intro i hi
    obtain ⟨keep,key⟩ := column.mp hi
    rw [at_merge lx ly]
    split
    · rename_i here
      exact (selects (lx.trans len) _).mp a i (column.mpr ⟨keep,List.mem_singleton.mpr here⟩)
    · rename_i absent
      exact (selects (ly.trans len) _).mp b i (column.mpr ⟨keep,(List.mem_cons.mp key).resolve_left absent⟩)

theorem Table.empty (left : Table q m []) (other : List Bool) : Table q other [] := by
  refine ⟨by simp,by simp,?_⟩
  intro row h
  obtain ⟨_,bad,_⟩ := left.cover row h
  contradiction

#print axioms Table.join
end Components
end No.AnswerSupport
