import ModuleRevision

/- Sharing an installation failure with another document in the same
   resolved graph. Slots are zero-based, while b counts files through
   the failure. req is a table indexed by module identity. -/
namespace No.Revision.Failure

def slot (fs : List File) (i : Id) := (names fs).idxOf i

structure Summary where
  need : Nat
  covered : Nat

def start : Summary := ⟨0,0⟩

def Summary.require (s : Summary) (n : Nat) :=
  if s.covered < n then max s.need n else s.need

def advance (fs : List File) (b : Nat) (req : Id → Nat) (s : Summary) (i : Id) : Summary :=
  ⟨s.require (req i), max s.covered (min (slot fs i + 1) b)⟩

def scan (fs : List File) (b : Nat) (req : Id → Nat) (todo : List Id) (s := start) :=
  todo.foldl (advance fs b req) s

-- Each equation reads only entries for earlier slots. The last
-- requirement leaves room to append this file at its original slot.
def Table (fs : List File) (b : Nat) (req : Id → Nat) :=
  ∀ f ∈ fs, req f.1 = (scan fs b req f.2.header.imports).require (min (slot fs f.1) b)

variable {read : Loader} {entry : Header} {fs : List File} {b p i : Nat}
  {req : Id → Nat} {s : Summary} {todo : List Id} {f : File} {done : List File}

-- Fold in postorder. A slot map and mutable array can implement the
-- same equations with one update per file and one read per edge.
private def update (fs : List File) (b : Nat) (req : Id → Nat) (f : File) :=
  let need := (scan fs b req f.2.header.imports).require (min (slot fs f.1) b)
  fun j => if j = f.1 then need else req j

def requirements (fs : List File) (b : Nat) :=
  fs.foldl (update fs b) (fun _ => 0)

private theorem unchanged {post : List File} (absent : i ∉ names post) :
    (post.foldl (update fs b) req) i = req i := by
  induction post generalizing req with
  | nil => rfl
  | cons f post ih =>
    simp only [names,List.map_cons,List.mem_cons,not_or] at absent
    rw [List.foldl_cons,ih absent.2]
    simp [update,absent.1]

private theorem scan_eq {other : Id → Nat} (same : ∀ i ∈ todo, req i = other i) :
    scan fs b req todo s = scan fs b other todo s := by
  induction todo generalizing s with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp same
    have eq : advance fs b req s i = advance fs b other s i := by simp [advance,first]
    simp only [scan,List.foldl_cons,eq]
    exact ih rest

theorem requirements_table (order : Ordered read entry fs) (b : Nat) :
    Table fs b (requirements fs b) := by
  intro f mem
  obtain ⟨pre,post,eq,before⟩ := order.earlier f mem
  have nd := order.unique
  rw [eq,names,List.map_append,List.map_cons,List.nodup_append] at nd
  let prior := pre.foldl (update fs b) (fun _ => 0)
  have split : requirements fs b = (f :: post).foldl (update fs b) prior := by
    unfold requirements
    conv => lhs; arg 3; rw [eq]
    rw [List.foldl_append]
  have same : ∀ i ∈ f.2.header.imports, requirements fs b i = prior i := by
    intro i edge
    rw [split,unchanged]
    exact fun h => nd.2.2 i (before edge) i h rfl
  rw [scan_eq same,split,List.foldl_cons,unchanged (List.nodup_cons.mp nd.2.1).1]
  simp [update]

private theorem required {n : Nat} :
    s.require n ≤ p ↔ s.need ≤ p ∧ n ≤ max p s.covered := by
  unfold Summary.require
  split <;> omega

private theorem initial (ok : (scan fs b req todo s).need ≤ p) : s.need ≤ p := by
  induction todo generalizing s with
  | nil => exact ok
  | cons i is ih => exact (required.mp (ih ok)).1

private theorem coverage {limit : Nat} (base : s.covered ≤ limit)
    (below : ∀ i ∈ todo, slot fs i < limit) : (scan fs b req todo s).covered ≤ limit := by
  induction todo generalizing s with
  | nil => exact base
  | cons i is ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp below
    exact ih (s := advance fs b req s i) (by simp only [advance]; omega) later

private theorem position (order : Ordered read entry fs)
    {pre post} (eq : fs = pre ++ f :: post) : slot fs f.1 = pre.length := by
  have nd := order.unique
  rw [eq,names,List.map_append,List.nodup_append] at nd
  have absent : f.1 ∉ names pre := fun h => nd.2.2 _ h _ (by simp) rfl
  unfold names at absent
  rw [slot,eq,names,List.map_append,List.idxOf_append,if_neg absent]
  simp

private theorem earlier (order : Ordered read entry fs) (mem : f ∈ fs)
    {j} (dep : j ∈ f.2.header.imports) : j ∈ names fs ∧ slot fs j < slot fs f.1 := by
  obtain ⟨pre,post,eq,before⟩ := order.earlier f mem
  have first := before dep
  unfold names at first
  rw [position order eq,slot,eq,names,List.map_append,List.idxOf_append,if_pos first]
  exact ⟨List.mem_append.mpr (.inl first),by simpa [names] using List.idxOf_lt_length_of_mem first⟩

-- Before b we have exactly the indicated prefix. Once b is reached
-- all later appends can be ignored.
private def Tracks (fs : List File) (b p : Nat) (done : List File) :=
  if p < b then done = fs.take p else fs.take b <+: done

private theorem seen (active : p < b) (same : Tracks fs b p done) :
    i ∈ names done ↔ slot fs i < p ∧ i ∈ names fs := by
  rw [Tracks,if_pos active] at same
  rw [same]
  have split : names fs = names (fs.take p) ++ names (fs.drop p) := by
    simp [names]
  rw [slot,split,List.idxOf_append]
  have len : (names (fs.take p)).length = min p (names fs).length := by simp [names]
  by_cases h : i ∈ names (fs.take p)
  · have lt := List.idxOf_lt_length_of_mem h
    simp only [h,if_true,List.mem_append,true_or,and_true,true_iff]
    omega
  · rw [if_neg h]
    constructor
    · exact fun h' => (h h').elim
    · rintro ⟨lt,mem⟩
      rw [← split] at mem
      have bound := List.idxOf_lt_length_of_mem mem
      rw [split,List.idxOf_append,if_neg h] at bound
      rw [← split] at bound
      omega

private theorem complete (order : Ordered read entry fs) (mem : f ∈ fs)
    (incoming : Tracks fs b p done) (fresh : f.1 ∉ names done)
    {next : List File} {q : Nat} (children : Tracks fs b q next)
    (enough : min (slot fs f.1) b ≤ q) (bound : q ≤ max p (slot fs f.1)) (mono : p ≤ q) :
    Tracks fs b (max p (min (slot fs f.1 + 1) b)) (next ++ [f]) := by
  by_cases full : b ≤ q
  · rw [Tracks,if_neg (by omega)] at children ⊢
    exact children.trans (List.prefix_append ..)
  have missing : p ≤ slot fs f.1 := by
    apply Nat.le_of_not_gt
    intro h
    exact fresh ((seen (by omega) incoming).mpr ⟨by omega,List.mem_map_of_mem mem⟩)
  have eq : q = slot fs f.1 := by omega
  rw [Tracks,if_pos (by omega),eq] at children
  have finish : max p (min (slot fs f.1 + 1) b) = slot fs f.1 + 1 := by omega
  obtain ⟨pre,post,split⟩ := List.mem_iff_append.mp mem
  have hit : next ++ [f] = fs.take (slot fs f.1 + 1) := by
    rw [children,position order split,split,List.take_left,List.take_succ]
    simp
  rw [finish,hit,Tracks]
  split
  · rfl
  · rw [show slot fs f.1 + 1 = b by omega]
    exact ⟨[],by simp⟩

-- Every pending import and all its possible predecessors are available.
-- Removing an ancestor from the free list preserves this invariant.
private def Ready (fs : List File) (free : List Id) (i : Id) :=
  i ∈ names fs ∧ ∀ j ∈ names fs, slot fs j ≤ slot fs i → j ∈ free

private theorem visit_scan (order : Ordered read entry fs) (table : Table fs b req)
    {free : List Id} (ready : ∀ i ∈ todo, Ready fs free i)
    (ok : (scan fs b req todo s).need ≤ p)
    (incoming : Tracks fs b (max p s.covered) done) :
    ∃ out, visit read free todo done = some out ∧
      Tracks fs b (max p (scan fs b req todo s).covered) out := by
  fun_induction visit read free todo done generalizing s p with
  | case1 => exact ⟨_,rfl,incoming⟩
  | case2 free done i is known rest =>
    apply rest (s := advance fs b req s i) (List.forall_mem_cons.mp ready).2 ok
    simp only [advance]
    by_cases active : max p s.covered < b
    · have lt := ((seen active incoming).mp known).1
      rwa [show max p (max s.covered (min (slot fs i + 1) b)) = max p s.covered by omega]
    · rw [Tracks,if_neg active] at incoming
      rwa [Tracks,if_neg (by omega)]
  | case3 free done i is absent yes children siblings =>
    obtain ⟨⟨present,available⟩,rest⟩ := List.forall_mem_cons.mp ready
    obtain ⟨⟨name,body⟩,mem,eq⟩ := List.mem_map.mp present
    change name = i at eq
    subst name
    have needed : req i ≤ max p s.covered :=
      (required.mp (initial (s := advance fs b req s i) (todo := is) ok)).2
    rw [table _ mem] at needed
    obtain ⟨first,enough⟩ := required.mp needed
    obtain ⟨next,run,same⟩ := children body (s := start) (p := max p s.covered)
      (by
        intro j edge
        obtain ⟨inside,lt⟩ := earlier order mem edge
        change slot fs j < slot fs i at lt
        refine ⟨inside,fun k hk le => List.mem_filter.mpr ⟨available k hk (by omega),?_⟩⟩
        simp only [bne_iff_ne]
        intro eq
        subst k
        omega) first (by simpa [start] using incoming)
    have limit := coverage (s := start) (req := req) (b := b)
      (limit := slot fs i) (todo := body.header.imports) (Nat.zero_le _)
      (fun _ dep => (earlier order mem dep).2)
    have appended := complete order mem incoming absent same enough
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _,Nat.le_trans limit (Nat.le_max_right _ _)⟩)
      (Nat.le_max_left _ _)
    have hit : read i = some body := order.source _ mem
    obtain ⟨out,result,agrees⟩ := siblings body next (s := advance fs b req s i) rest ok
      (by simp only [advance,← Nat.max_assoc]; exact appended)
    exact ⟨out,Option.bind_eq_some_iff.mpr ⟨body,hit,
      Option.bind_eq_some_iff.mpr ⟨next,run,result⟩⟩,agrees⟩
  | case4 free done i is absent no =>
    obtain ⟨⟨inside,available⟩,_⟩ := List.forall_mem_cons.mp ready
    exact (no (available _ inside (Nat.le_refl _))).elim

-- Visit just the imports of the candidate. Its own body is checked as
-- an entry elsewhere and cannot serve as the failing imported file.
theorem document_prefix (order : Ordered read entry fs) (table : Table fs b req)
    (mem : f ∈ fs) (later : b ≤ slot fs f.1) (reuse : req f.1 = 0)
    {free : List Id} (available : ∀ j ∈ names fs, slot fs j < slot fs f.1 → j ∈ free) :
    ∃ docs, visit read free f.2.header.imports [] = some docs ∧ fs.take b <+: docs := by
  have ok : req f.1 ≤ 0 := Nat.le_of_eq reuse
  rw [table f mem] at ok
  obtain ⟨first,enough⟩ := required.mp ok
  obtain ⟨docs,run,same⟩ := visit_scan order table (done := []) (free := free)
    (by
      intro j edge
      obtain ⟨inside,lt⟩ := earlier order mem edge
      exact ⟨inside,fun k hk le => available k hk (Nat.lt_of_le_of_lt le lt)⟩)
    first (by simp [Tracks,start]; exact Or.inl)
  rw [Tracks,if_neg (by omega)] at same
  exact ⟨docs,run,same⟩

variable {α σ : Type} {c : Checker α σ} {mode : Mode}
  {init before : Snapshot α σ} {bad : File}

-- The snapshot includes the remaining budget and the entire history.
structure FailsAt (c : Checker α σ) (mode : Mode) (init : Snapshot α σ)
    (fs : List File) (i : Nat) (bad : File) (before : Snapshot α σ) : Prop where
  file : fs[i]? = some bad
  installed : install c mode init (fs.take i) = some before
  failed : step c mode before bad = none

theorem FailsAt.transfer (failure : FailsAt c mode init fs i bad before) {docs}
    (same : fs.take (i+1) <+: docs) :
    FailsAt c mode init docs i bad before ∧ install c mode init docs = none := by
  obtain ⟨rest,rfl⟩ := same
  have eq : fs.take (i+1) ++ rest = fs.take i ++ bad :: rest := by
    rw [List.take_succ,failure.file,List.append_assoc]
    rfl
  rw [eq]
  have len : (fs.take i).length = i := List.length_take_of_le
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp failure.file).choose)
  constructor
  · refine ⟨?_,?_,failure.failed⟩
    · rw [List.getElem?_append_right (Nat.le_of_eq len),len,Nat.sub_self]
      rfl
    · rw [List.take_left' len,failure.installed]
  · rw [install_append,failure.installed]
    change install c mode before (bad :: rest) = none
    rw [install,failure.failed]
    rfl

theorem document_failure (order : Ordered read entry fs)
    (failure : FailsAt c mode init fs i bad before)
    (mem : f ∈ fs) (later : i < slot fs f.1)
    (reuse : requirements fs (i+1) f.1 = 0)
    {free : List Id} (available : ∀ j ∈ names fs, slot fs j < slot fs f.1 → j ∈ free) :
    ∃ docs, visit read free f.2.header.imports [] = some docs ∧
      FailsAt c mode init docs i bad before ∧ install c mode init docs = none := by
  obtain ⟨docs,run,same⟩ := document_prefix order (requirements_table order _) mem later reuse available
  exact ⟨docs,run,failure.transfer same⟩

-- A resolved manifest already supplies the required free names. Switch
-- the entry to a file from its postorder, keeping the same source map.
theorem resolve_failure {parse old m} (cache : Parsed parse old)
    (graph : resolve parse old m = some fs)
    (failure : FailsAt c mode init fs i bad before)
    (mem : f ∈ fs) (later : i < slot fs f.1)
    (reuse : requirements fs (i+1) f.1 = 0) :
    ∃ docs, resolve parse [] {m with root := f.1, entry := f.2.header} = some docs ∧
      FailsAt c mode init docs i bad before ∧ install c mode init docs = none := by
  have order := (resolved cache graph).1
  apply document_failure order failure mem later reuse
    (free := (m.files.map Prod.fst).filter (· != f.1))
  intro j present lt
  apply List.mem_filter.mpr
  constructor
  · obtain ⟨⟨name,body⟩,file,eq⟩ := List.mem_map.mp present
    change name = j at eq
    subst name
    have hit : load parse [] m j = some body := order.source _ file
    obtain ⟨src,found,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨pre,post,split,_⟩ := List.lookup_eq_some_iff.mp found
    simp [split]
  · simp only [bne_iff_ne]
    intro eq
    subst j
    exact Nat.lt_irrefl _ lt

#print axioms requirements_table
#print axioms document_prefix
#print axioms FailsAt.transfer
#print axioms document_failure
#print axioms resolve_failure

-- With a failure at slot 1, [1,2] can share it while [2,1] cannot.
-- Module 6 revisits 1 through 3, then imports 4 after the failing step.
#guard Id.run do
  let file : Id → List Id → File := fun i deps => (i,⟨i,⟨deps,[]⟩⟩)
  let fs := [file 1 [], file 2 [], file 3 [1,2], file 4 [2,1],
             file 5 [1], file 6 [1,3,4]]
  return (names fs).map (requirements fs 2) == [0,1,0,1,2,0]

end No.Revision.Failure
