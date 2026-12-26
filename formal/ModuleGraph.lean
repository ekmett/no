import Std

/- Ordered import resolution on decoded headers. Module and source
   identifiers are interned by exact equality. A source identifier
   denotes the complete file, including private declarations. -/
namespace No.Revision

abbrev Id := Nat
abbrev Source := Nat

structure Header where
  imports : List Id
  opens : List Id := []
  deriving DecidableEq, Repr

structure Body where
  text : Source
  header : Header
  deriving DecidableEq, Repr

abbrev File := Id × Body
abbrev Loader := Id → Option Body
abbrev Parser := Id → Source → Option Header

structure Manifest where
  entry : Header
  root : Id
  files : List (Id × Source)

def Parsed (parse : Parser) (files : List File) :=
  ∀ f ∈ files, parse f.1 f.2.text = some f.2.header

-- Always read the new source. Only its header can be recycled here.
def load (parse : Parser) (old : List File) (m : Manifest) (i : Id) : Option Body := do
  let src ← m.files.lookup i
  if let some f := old.lookup i then
    if f.text = src then return f
  return ⟨src,← parse i src⟩

theorem load_eq {parse old} (ok : Parsed parse old) (m : Manifest) :
    load parse old m = load parse [] m := by
  funext i
  simp only [load,List.lookup_nil]
  cases h : old.lookup i with
  | none => rfl
  | some f =>
    obtain ⟨pre,post,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have checked := ok (i,f) (by simp [eq])
    cases m.files.lookup i with
    | none => rfl
    | some src =>
      dsimp only at checked
      by_cases hit : f.text = src
      · subst src; simp [checked]
      · simp [hit]

def names (fs : List File) := fs.map Prod.fst

-- Only the current chain is unavailable. Completed imports are tested
-- first so diamonds share a single identity. The measure is the count
-- of names outside the path followed by the number of pending siblings.
private def without (i : Id) (xs : List Id) := xs.filter (· != i)

def visit (read : Loader) (free todo : List Id) (done : List File) : Option (List File) :=
  match todo with
  | [] => some done
  | i::is =>
    if i ∈ names done then visit read free is done
    else if _h : i ∈ free then do
      let f ← read i
      let next ← visit read (without i free) f.header.imports done
      visit read free is (next ++ [(i,f)])
    else none
termination_by (free.length, todo.length)
decreasing_by
  all_goals simp_wf
  all_goals try exact Prod.Lex.right _ (Nat.lt_succ_self _)
  apply Prod.Lex.left
  exact (List.length_filter_lt_length_iff_exists (p:=fun x => x != i)).mpr ⟨i,_h,by simp⟩

def resolve (parse : Parser) (old : List File) (m : Manifest) :=
  visit (load parse old m) ((m.files.map Prod.fst).filter (· != m.root)) m.entry.imports []

-- A deep path retains every caller's free set until the child returns.
-- Erase persistently so these versions share their unchanged subtrees.
-- Completed names, unlike the path, grow monotonically across siblings.
private abbrev Ready := List File × Std.HashSet Id

private def walk (read : Loader) (free : Std.TreeSet Id) (todo : List Id) (done : Ready) :
    Option Ready :=
  match todo with
  | [] => some done
  | i::is =>
    if i ∈ done.2 then walk read free is done
    else if _h : i ∈ free then do
      let f ← read i
      let next ← walk read (free.erase i) f.header.imports done
      walk read free is ((i,f)::next.1,next.2.insert i)
    else none
termination_by (free.size, todo.length)
decreasing_by
  all_goals simp_wf
  all_goals try exact Prod.Lex.right _ (Nat.lt_succ_self _)
  apply Prod.Lex.left
  have h := Std.TreeSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨i,_h⟩
  rw [Std.TreeSet.isEmpty_eq_size_eq_zero] at h
  rw [Std.TreeSet.size_erase,if_pos (Std.TreeSet.mem_iff_contains.mp _h)]
  simp at h
  omega

-- A completed walk records exactly the reversed postorder and its names.
-- Failures agree even for duplicate entries and invalid source graphs.
private inductive Same : Option (List File) → Option Ready → Prop where
  | none : Same none none
  | some (fs : List File) (seen : Std.HashSet Id) (ok : ∀ i, i ∈ seen ↔ i ∈ names fs) :
      Same (some fs) (some (fs.reverse,seen))

private theorem walk_ok (read : Loader) (free todo : List Id) (done : List File)
    (path : Std.TreeSet Id) (seen : Std.HashSet Id)
    (avail : ∀ i, i ∈ path ↔ i ∈ free) (known : ∀ i, i ∈ seen ↔ i ∈ names done) :
    Same (visit read free todo done) (walk read path todo (done.reverse,seen)) := by
  fun_induction visit read free todo done generalizing path seen with
  | case1 => rw [walk]; exact .some _ _ known
  | case2 free start i is old rest =>
    rw [walk,if_pos ((known i).mpr old)]
    exact rest _ _ avail known
  | case3 free start i is absent yes children siblings =>
    rw [walk,if_neg (mt (known i).mp absent),dif_pos ((avail i).mpr yes)]
    cases read i with
    | none => exact .none
    | some f =>
      have child := children f (path.erase i) seen (by
        intro j
        simp [Std.TreeSet.mem_erase,avail,without,ne_comm,and_comm]) known
      simp only [Bind.bind,Option.bind]
      generalize visit read _ _ _ = slow, walk read _ _ _ = fast at child ⊢
      cases child with
      | none => exact .none
      | some fs checked mem =>
        have next := siblings f fs path (checked.insert i) avail (by
          intro j
          rw [Std.HashSet.mem_insert,mem]
          simp [names,or_comm,eq_comm (a:=i)])
        simpa using next
  | case4 free start i is absent no =>
    rw [walk,if_neg (mt (known i).mp absent),dif_neg (mt (avail i).mp no)]
    exact .none

private def indexedVisit (read : Loader) (free todo : List Id) (done : List File) :=
  (walk read (.ofList free) todo (done.reverse,.ofList (names done))).map (·.1.reverse)

private theorem visit_eq : visit = indexedVisit := by
  funext read free todo done
  unfold indexedVisit
  have same := walk_ok read free todo done (.ofList free) (.ofList (names done))
    (by simp [Std.TreeSet.mem_ofList]) (by simp [Std.HashSet.mem_ofList])
  generalize visit read _ _ _ = slow, walk read _ _ _ = fast at same ⊢
  cases same <;> simp

-- A manifest may contain duplicate keys. Inserting earlier rows last
-- preserves the leftmost match, including in a stale header cache.
private def lookupTable {α : Type} (xs : List (Id × α)) : Std.HashMap Id α :=
  xs.foldr (fun row m => m.insert row.1 row.2) {}

private theorem table_eq {α : Type} (xs : List (Id × α)) (i : Id) :
    (lookupTable xs)[i]? = xs.lookup i := by
  induction xs with
  | nil => simp [lookupTable]
  | cons row xs ih =>
    obtain ⟨j,v⟩ := row
    change ((lookupTable xs).insert j v)[i]? = _
    rw [Std.HashMap.getElem?_insert,List.lookup_cons,ih]
    rw [BEq.comm (a:=j)]
    cases (i == j) <;> rfl

-- Build both indexes once per resolution, outside the loader closure.
private def indexedResolve (parse : Parser) (old : List File) (m : Manifest) :=
  let files := lookupTable m.files
  let prior := lookupTable old
  let read : Loader := fun i => do
    let src ← files[i]?
    if let some f := prior[i]? then
      if f.text = src then return f
    return ⟨src,← parse i src⟩
  indexedVisit read ((m.files.map Prod.fst).filter (· != m.root)) m.entry.imports []

@[csimp] private theorem resolve_indexed : resolve = indexedResolve := by
  funext parse old m
  rw [resolve,visit_eq]
  simp only [indexedResolve,table_eq]
  rfl

#print axioms resolve_indexed

theorem resolve_eq {parse old} (ok : Parsed parse old) (m : Manifest) :
    resolve parse old m = resolve parse [] m := by rw [resolve,load_eq ok]; rfl

inductive Reach (read : Loader) (entry : Header) : Id → Prop where
  | root {i} : i ∈ entry.imports → Reach read entry i
  | dep {i f j} : Reach read entry i → read i = some f →
      j ∈ f.header.imports → Reach read entry j

structure Ordered (read : Loader) (entry : Header) (fs : List File) : Prop where
  unique : (names fs).Nodup
  source : ∀ f ∈ fs, read f.1 = some f.2
  needed : ∀ i ∈ names fs, Reach read entry i
  earlier : ∀ f ∈ fs, ∃ pre post, fs = pre ++ f::post ∧ f.2.header.imports ⊆ names pre

private theorem empty (read entry) : Ordered read entry [] := by
  constructor <;> simp [names]

private theorem push {read entry fs i f} (done : Ordered read entry fs)
    (hit : read i = some f) (use : Reach read entry i) (new : i ∉ names fs)
    (deps : f.header.imports ⊆ names fs) : Ordered read entry (fs ++ [(i,f)]) := by
  constructor
  · rw [names,List.map_append,List.nodup_append]
    refine ⟨done.unique,by simp,?_⟩
    intro a ha b hb eq
    have : b = i := by simpa using hb
    exact new ((eq.trans this) ▸ ha)
  · exact List.forall_mem_append.mpr ⟨done.source,by simp [hit]⟩
  · rw [names,List.map_append]
    exact List.forall_mem_append.mpr ⟨done.needed,by simp [use]⟩
  · intro x hx
    rcases List.mem_append.mp hx with before | last
    · obtain ⟨pre,post,eq,ok⟩ := done.earlier x before
      exact ⟨pre,post ++ [(i,f)],by simp [eq],ok⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨fs,[],rfl,deps⟩

private theorem visit_ok {read entry free todo start fs}
    (result : visit read free todo start = some fs)
    (init : Ordered read entry start) (reach : ∀ i ∈ todo, Reach read entry i) :
    Ordered read entry fs ∧ todo ⊆ names fs ∧ names start ⊆ names fs ∧
    ∀ i ∈ names fs, i ∈ names start ∨ i ∈ free := by
  fun_induction visit read free todo start generalizing fs with
  | case1 =>
    cases result
    exact ⟨init,by simp,List.Subset.refl _,fun _ mem => .inl mem⟩
  | case2 free start i is known rest =>
    obtain ⟨valid,siblings,old,available⟩ := rest result init (List.forall_mem_cons.mp reach).2
    exact ⟨valid,List.cons_subset.mpr ⟨old known,siblings⟩,old,available⟩
  | case3 free start i is absent yes children siblings =>
    obtain ⟨f,readFile,more⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨next,first,rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨needed,later⟩ := List.forall_mem_cons.mp reach
    obtain ⟨valid,deps,old,below⟩ := children f first init
      (fun _ mem => Reach.dep needed readFile mem)
    have fresh : i ∉ names next := by
      intro mem
      have := (below _ mem).resolve_left absent
      simp [without] at this
    obtain ⟨checked,seen,prior,available⟩ := siblings f next rest
      (push valid readFile needed fresh deps) later
    have append : names (next ++ [(i,f)]) = names next ++ [i] := by simp [names]
    rw [append] at prior available
    refine ⟨checked,List.cons_subset.mpr ⟨prior (by simp),seen⟩,?_,?_⟩
    · exact fun _ h => prior (List.mem_append.mpr (.inl (old h)))
    intro j mem
    rcases available _ mem with prev | ok
    · rcases List.mem_append.mp prev with dep | own
      · exact (below _ dep).imp_right fun h => (List.mem_filter.mp h).1
      · exact .inr ((List.mem_singleton.mp own).symm ▸ yes)
    · exact .inr ok
  | case4 => contradiction

theorem resolved {parse old m fs} (cache : Parsed parse old)
    (ok : resolve parse old m = some fs) :
    Ordered (load parse [] m) m.entry fs ∧ Parsed parse fs ∧ m.root ∉ names fs ∧
    ∀ i, i ∈ names fs ↔ Reach (load parse [] m) m.entry i := by
  rw [resolve_eq cache,resolve] at ok
  obtain ⟨order,roots,_,available⟩ := visit_ok ok (empty _ m.entry) (fun _ h => .root h)
  refine ⟨order,?_,?_,fun i => ⟨order.needed i,?_⟩⟩
  · intro f mem
    have fresh := order.source f mem
    simp [load,Option.bind_eq_some_iff] at fresh
    grind
  · intro h
    simpa [names] using available _ h
  · intro h
    induction h with
    | root mem => exact roots mem
    | dep _ reads dep ih =>
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ih
      have same := Option.some.inj ((order.source _ hf).symm.trans reads)
      subst_vars
      obtain ⟨pre,post,eq,earlier⟩ := order.earlier f hf
      rw [eq,names,List.map_append]
      exact List.mem_append.mpr (.inl (earlier dep))

private theorem Ordered.deps {read entry fs} (order : Ordered read entry fs)
    {base f} (pref : base <+: fs) (present : f ∈ base) :
    f.2.header.imports ⊆ names base := by
  obtain ⟨pre,tail,eq,deps⟩ := order.earlier f (pref.subset present)
  have start : pre <+: fs := ⟨f::tail,eq.symm⟩
  rcases List.prefix_or_prefix_of_prefix start pref with yes|no
  · exact deps.trans (List.map_subset _ yes.subset)
  have nd := order.unique
  rw [eq,names,List.map_append,List.nodup_append] at nd
  exact False.elim (nd.2.2 _ (List.mem_map_of_mem (no.subset present)) f.1 (by simp) rfl)

-- A retained importer retains all private dependencies, even those
-- whose names cannot appear in the entry's source.
theorem Ordered.closed {read entry fs} (order : Ordered read entry fs)
    {base f} (pref : base <+: fs) (present : f ∈ base)
    {i} (dep : Reach read f.2.header i) : i ∈ names base := by
  induction dep with
  | root mem => exact order.deps pref present mem
  | dep _ reads edge ih =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ih
    have same := Option.some.inj ((order.source _ (pref.subset hx)).symm.trans reads)
    subst_vars
    exact order.deps pref hx edge

theorem changed {read read' h h' fs fs' base f i}
    (before : Ordered read h fs) (after : Ordered read' h' fs')
    (left : base <+: fs) (right : base <+: fs')
    (dep : Reach read f.2.header i) (edit : read i ≠ read' i) : f ∉ base := by
  intro mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (before.closed left mem dep)
  exact edit ((before.source _ (left.subset hx)).trans (after.source _ (right.subset hx)).symm)

#print axioms resolve_eq
#print axioms resolved
#print axioms changed

abbrev Exports := List (Id × List Id)
abbrev Qualified := Id × Id

structure Scope where
  qualified : List Qualified
  opened : List Qualified
  deriving DecidableEq, Repr

-- A concrete source reader uses exact spellings instead of interned IDs.
section
variable {α : Type} [DecidableEq α]

def exposeNames (ready : List (α × List α)) (ids : List α) :=
  ids.flatMap fun i => ((ready.lookup i).getD []).map (i,·)

def bindNames (ready : List (α × List α)) (reserved imports opens : List α) :
    Option (List (α × α) × List (α × α)) := do
  guard (imports.Nodup ∧ opens.Nodup)
  guard (imports.all (fun i => (ready.lookup i).isSome) ∧ opens.all (· ∈ imports))
  let short := exposeNames ready opens
  guard ((short.map Prod.snd).Nodup ∧ short.all fun x => x.2 ∉ reserved)
  return ⟨exposeNames ready imports,short⟩

private theorem exposed (ready : List (α × List α)) (ids i n) :
    (i,n) ∈ exposeNames ready ids ↔ i ∈ ids ∧ n ∈ (ready.lookup i).getD [] := by
  simp [exposeNames]

theorem boundNames {ready : List (α × List α)} {reserved imports opens scope}
    (accepted : bindNames ready reserved imports opens = some scope) :
    (∀ i n, (i,n) ∈ scope.1 ↔ i ∈ imports ∧ n ∈ (ready.lookup i).getD []) ∧
    (∀ i n, (i,n) ∈ scope.2 ↔ i ∈ opens ∧ n ∈ (ready.lookup i).getD []) ∧
    scope.2 ⊆ scope.1 ∧ (scope.2.map Prod.snd).Nodup ∧
    (∀ x ∈ scope.2, x.2 ∉ reserved) := by
  simp [bindNames,guard,Option.bind_eq_some_iff,List.all_eq_true] at accepted
  obtain ⟨_,⟨_,direct⟩,⟨separate,safe⟩,rfl⟩ := accepted
  refine ⟨exposed _ _,exposed _ _,?_,separate,?_⟩
  · intro x mem
    obtain ⟨i,n⟩ := x
    obtain ⟨op,has⟩ := (exposed ..).mp mem
    exact (exposed ..).mpr ⟨direct i op,has⟩
  · simpa using safe

end

def expose (ready : Exports) (ids : List Id) := exposeNames ready ids

def bind (ready : Exports) (reserved : List Id) (h : Header) : Option Scope :=
  (bindNames ready reserved h.imports h.opens).map (fun q => ⟨q.1,q.2⟩)

theorem visible {ready reserved h scope} (accepted : bind ready reserved h = some scope) :
    (∀ i n, (i,n) ∈ scope.qualified ↔ i ∈ h.imports ∧ n ∈ (ready.lookup i).getD []) ∧
    (∀ i n, (i,n) ∈ scope.opened ↔ i ∈ h.opens ∧ n ∈ (ready.lookup i).getD []) ∧
    scope.opened ⊆ scope.qualified ∧ (scope.opened.map Prod.snd).Nodup ∧
    (∀ x ∈ scope.opened, x.2 ∉ reserved) := by
  obtain ⟨_,ok,rfl⟩ := Option.map_eq_some_iff.mp accepted
  exact boundNames ok

#print axioms visible

-- A diamond shares its dependency. A new import of the entry or an
-- unknown file fails. A newly ambiguous open cannot reuse its old scope.
#guard Id.run do
  let parse : Parser := fun _ src => some ⟨if src = 0 then [] else [src],[]⟩
  let m : Manifest := ⟨⟨[2,3],[]⟩,9,[(1,0),(2,1),(3,1)]⟩
  let some files := resolve parse [] m | return false
  return names files == [1,2,3] &&
    (resolve parse files {m with files := [(1,9),(2,1),(3,1)]}).isNone &&
    (resolve parse files {m with files := [(1,3),(2,1),(3,1)]}).isNone &&
    (resolve parse files {m with files := [(2,1),(3,1)]}).isNone &&
    (bind [(2,[4]),(3,[4])] [] ⟨[2,3],[2,3]⟩).isNone

end No.Revision
