import WeightedDraw

/- The ordered class map stores arrival ordinals. The evidence array
   keeps a payload only on first insertion. Terminal failures have
   separate mass but do not allocate a key or evidence slot. -/
namespace No.WeightedTable

open AnswerSupport Exposure SignedText
open AnswerShuffle (Key)

structure Evidence (α : Type) where
  classes : Std.TreeMap Key Nat
  saved : Array α

namespace Evidence

variable {α : Type} {key : α → Key} {s : Evidence α}
    {k : Key} {a : α} {i : Nat}

def empty : Evidence α := ⟨∅,#[]⟩

def insert (key : α → Key) (s : Evidence α) (a : α) :=
  let k := key a
  if k ∈ s.classes then s
  else ⟨s.classes.insert k s.classes.size,s.saved.push a⟩

def get (s : Evidence α) (k : Key) := s.classes[k]?.bind (s.saved[·]?)

structure Valid (key : α → Key) (s : Evidence α) : Prop where
  size : s.saved.size = s.classes.size
  back : ∀ i a, s.saved[i]? = some a → s.classes[key a]? = some i
  forward : ∀ k i, s.classes[k]? = some i → ∃ a, s.saved[i]? = some a ∧ key a = k

theorem initial (key : α → Key) : Valid key empty := by
  constructor <;> simp [empty]

theorem Valid.found (ok : Valid key s) (hit : s.classes[k]? = some i) :
    ∃ a, s.get k = some a ∧ s.saved[i]? = some a ∧ key a = k := by
  obtain ⟨a,mem,eq⟩ := ok.forward _ _ hit
  exact ⟨a,by simp [get,hit,mem],mem,eq⟩

theorem Valid.insert (ok : Valid key s) (a) : Valid key (s.insert key a) := by
  rw [Evidence.insert]
  split
  · exact ok
  next fresh =>
    have same := ok.size
    have absent : ¬ s.classes.contains (key a) := mt Std.TreeMap.contains_iff_mem.mp fresh
    have old {j : Nat} {b : α} (stored : s.saved[j]? = some b) : key a ≠ key b := by
      intro eq
      apply fresh
      rw [eq,Std.TreeMap.mem_iff_isSome_getElem?,ok.back _ _ stored]
      rfl
    constructor
    · simp [Std.TreeMap.size_insert,absent,same]
    · intro j b stored
      rw [Array.getElem?_push] at stored
      rw [Std.TreeMap.getElem?_insert]
      simp only [Std.compare_eq_iff_eq]
      split at stored
      next added =>
        cases stored
        rw [if_pos rfl,added,same]
      next => rw [if_neg (old stored),ok.back _ _ stored]
    · intro k i hit
      simp only [Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq] at hit
      split at hit
      next eq =>
        cases hit
        exact ⟨a,by rw [←same,Array.getElem?_push_eq],eq⟩
      next =>
        obtain ⟨b,stored,eq⟩ := ok.forward _ _ hit
        have less := (Array.getElem?_eq_some_iff.mp stored).choose
        exact ⟨b,by rw [Array.getElem?_push,if_neg (Nat.ne_of_lt less),stored],eq⟩

theorem Valid.insert_get (ok : Valid key s) (a k) :
    (s.insert key a).get k = (s.get k).or (if key a = k then some a else none) := by
  by_cases eq : key a = k
  · subst k
    by_cases hit : key a ∈ s.classes
    · obtain ⟨i,idx⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp hit)
      obtain ⟨_,seen,_⟩ := ok.found idx
      simp [Evidence.insert,hit,seen]
    · simp [Evidence.insert,hit,get,←ok.size]
  · by_cases hit : key a ∈ s.classes
    · simp [Evidence.insert,eq,hit]
    · simp only [Evidence.insert,if_neg hit,get,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq,
        if_neg eq,Option.or_none]
      cases here : s.classes[k]? with
      | none => rfl
      | some j =>
        obtain ⟨b,stored,_⟩ := ok.forward k j here
        rw [Option.bind_some,Option.bind_some,Array.getElem?_push,
          if_neg (Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp stored).choose)]

def observe (key : α → Key) (s : Evidence α) (p : Path α) :=
  match p.answer with
  | none => s
  | some a => s.insert key a

theorem Valid.observe (ok : Valid key s) (p) : Valid key (s.observe key p) := by
  cases h : p.answer with
  | none => simpa [Evidence.observe,h] using ok
  | some a => simpa [Evidence.observe,h] using ok.insert a

theorem Valid.gather (ok : Valid key s) (xs : List (Path α)) :
    Valid key (xs.foldl (Evidence.observe key) s) := by
  induction xs generalizing s with
  | nil => exact ok
  | cons p xs ih => exact ih (ok.observe p)

theorem persists (hit : s.classes[k]? = some i) (key : α → Key) (xs : List (Path α)) :
    (xs.foldl (observe key) s).classes[k]? = some i := by
  induction xs generalizing s with
  | nil => exact hit
  | cons p xs ih =>
    rw [List.foldl_cons]
    apply ih
    cases chosen : p.answer with
    | none => exact (by simpa [observe,chosen] using hit)
    | some a =>
      simp only [observe,chosen,insert]
      split
      · exact hit
      next miss =>
        have ne : key a ≠ k := fun eq => miss (by
          rw [eq,Std.TreeMap.mem_iff_isSome_getElem?,hit];rfl)
        simp only [Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq,if_neg ne,hit]

end Evidence

variable {α : Type} (d : Application) (row : α → Key)

def evidence (xs : List (Path α)) : Evidence α :=
  xs.foldl (Evidence.observe (classKey d row)) .empty

theorem valid (xs) : Evidence.Valid (classKey d row) (evidence d row xs) :=
  (Evidence.initial _).gather _

theorem first (xs : List (Path α)) (k : Key) :
    (evidence d row xs).get k = (bucket d row xs k).head?.bind Path.answer := by
  have follow {s} (ok : Evidence.Valid (classKey d row) s) :
      (xs.foldl (Evidence.observe (classKey d row)) s).get k =
        (s.get k).or ((bucket d row xs k).head?.bind Path.answer) := by
    induction xs generalizing s with
    | nil => simp [bucket,wins]
    | cons p xs ih =>
      rw [List.foldl_cons,ih (ok.observe p)]
      cases hit : p.answer with
      | none => simp [Evidence.observe,hit,bucket,wins]
      | some a =>
        simp only [Evidence.observe,hit,ok.insert_get,Option.or_assoc]
        unfold classKey
        by_cases here : select (display d) (row a) = k <;>
          simp [here,bucket,wins,hit,shown,value]
  simpa [evidence,Evidence.empty,Evidence.get] using follow (Evidence.initial _)

theorem occupied (xs) (k : Key) :
    k ∈ (evidence d row xs).classes ↔ ∃ p, p ∈ bucket d row xs k := by
  rw [Std.TreeMap.mem_iff_isSome_getElem?,Option.isSome_iff_exists]
  constructor
  · rintro ⟨i,hit⟩
    obtain ⟨a,get,_⟩ := (valid d row xs).found hit
    rw [first] at get
    obtain ⟨p,mem,_⟩ := Option.bind_eq_some_iff.mp get
    exact ⟨p,List.mem_of_head? mem⟩
  · rintro ⟨p,mem⟩
    cases eq : bucket d row xs k with
    | nil => rw [eq] at mem; contradiction
    | cons h rest =>
      obtain ⟨_,a,hit,_⟩ := bucket_iff.mp (show h ∈ bucket d row xs k by rw [eq];simp)
      have kept : (evidence d row xs).get k = some a := by simp [first,eq,hit]
      obtain ⟨i,found,_⟩ := Option.bind_eq_some_iff.mp kept
      exact ⟨i,found⟩

-- The class slot is the number of distinct classes already seen,
-- independent of all later arrivals (including a repeat of this proof).
theorem arrival {p : Path α} {a} (hit : p.answer = some a)
    {prior : List (Path α)} (fresh : bucket d row prior (classKey d row a) = [])
    (later : List (Path α)) :
    let before := evidence d row prior
    let final := evidence d row (prior ++ p::later)
    final.classes[classKey d row a]? = some before.classes.size ∧
      final.saved[before.classes.size]? = some a := by
  intro before final
  let k := classKey d row a
  have miss : k ∉ before.classes := by
    intro mem
    obtain ⟨q,here⟩ := (occupied d row prior k).mp mem
    change bucket d row prior k = [] at fresh
    rw [fresh] at here
    contradiction
  have slot : (before.observe (classKey d row) p).classes[k]? = some before.classes.size := by
    simp [Evidence.observe,Evidence.insert,hit,k] at miss ⊢
    simp [miss]
  have pinned : final.classes[k]? = some before.classes.size := by
    rw [show final = later.foldl (Evidence.observe (classKey d row))
      (before.observe (classKey d row) p) by simp [final,before,evidence]]
    exact Evidence.persists slot _ _
  refine ⟨pinned,?_⟩
  obtain ⟨b,lookup,cell,_⟩ := (valid d row (prior ++ p::later)).found pinned
  have firstHit := first d row (prior ++ p::later) k
  have shownAt : shown d row p = k := by simp [shown,value,hit,k,classKey]
  change bucket d row prior k = [] at fresh
  unfold bucket wins at fresh firstHit
  rw [lookup] at firstHit
  simp [List.filter_append,hit,shownAt,fresh] at firstHit
  rwa [firstHit] at cell

private theorem ascending {x y : Key} (lt : compare x y = .lt) : x ≤ y := by
  induction x generalizing y with
  | nil => simp
  | cons a xs ih =>
    cases y with
    | nil => simp at lt
    | cons b ys =>
      rw [List.compare_cons_cons] at lt
      rw [List.cons_le_cons_iff]
      cases order : compare a b with
      | lt => exact .inl (Int.compare_eq_lt.mp order)
      | eq =>
        rw [order,Ordering.eq_then] at lt
        exact .inr ⟨by simpa using order,ih lt⟩
      | gt => simp [order] at lt

variable {d row} {xs : List (Path α)} {depth : Nat}

theorem ranks {text all} (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) :
    (evidence d row xs).classes.keys = (publicDeck d row xs).keys := by
  have sorted : (evidence d row xs).classes.keys.Pairwise (· ≤ ·) :=
    Std.TreeMap.ordered_keys.imp fun h => ascending h
  obtain ⟨distinct,order⟩ := index_order d (rows row xs) (fun _ => true)
  apply List.Perm.eq_of_sorted (fun _ _ _ _ => List.le_antisymm) sorted order
  apply List.perm_iff_count.mpr
  intro k
  have same : k ∈ (evidence d row xs).classes.keys ↔ k ∈ (index d (rows row xs) (fun _ => true)).keys :=
    (Std.TreeMap.mem_keys.trans (occupied d row xs k)).trans (present parsed ok k).symm
  simp only [Std.TreeMap.nodup_keys.count,distinct.count,same]

#print axioms Evidence.Valid.insert
#print axioms Evidence.persists
#print axioms valid
#print axioms first
#print axioms occupied
#print axioms arrival
#print axioms ranks
end No.WeightedTable
