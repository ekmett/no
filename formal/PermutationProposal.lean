import PermutationTuples
import PermutationCheck

/- Propose a caller from the source rows. Components are joined by
   reindexing the smaller side. A cycle compares two existing alignments
   and leaves both intact. Public plan construction never calls this. -/
namespace No.PermutationRelation
set_option autoImplicit false
open Pattern
open Std (TreeMap)

inductive Issue where
  | bookkeeping
  | replay
  deriving BEq

inductive Outcome {α : Type} (rs : List (Row α)) (ts : List Observation) where
  | found (js : List (List Nat)) (ok : Valid rs ts js)
  | impossible (proof : ∀ js, ¬ Valid rs ts js)
  | unsupported
  | exhausted
  | inconclusive (reason : Issue)

namespace Proposal

variable {α : Type} {rs : List (Row α)} {ts : List Observation}

private inductive Stop (rs : List (Row α)) (ts : List Observation) where
  | conflict (no : ∀ js, ¬ Valid rs ts js)
  | failed

private theorem allowed_at {js : List (List Nat)} {r : Row α} {i : Nat}
    (ok : Allowed rs js) (here : rs[i]? = some r) :
    ∃ xs, js[i]? = some xs ∧ r.Allows xs := by
  induction ok generalizing i with
  | nil => contradiction
  | cons first _ ih =>
    cases i
    · cases here; exact ⟨_,rfl,first⟩
    exact ih here

-- Erased proof coordinates. Under a hypothetical solution the root's
-- actual order induces one common move on every row in its component.
private def rootOrder (js : List (List Nat)) (root : Nat) := js[root]?.getD []

private def steps (js : List (List Nat)) (root : Nat) :=
  let xs := rootOrder js root
  (Exchange.align (List.range xs.length) xs).getD []

private structure Coherent (js : List (List Nat)) (root idx : Nat) (c : Aligned α) : Prop where
  perm : c.slots.Perm (List.range (rootOrder js root).length)
  order : js[idx]? = some (Exchange.move (steps js root) c.slots)
  allowed : c.row.Allows (Exchange.move (steps js root) c.slots)

private structure Member (rs : List (Row α)) (ts : List Observation) where
  root : Nat
  idx : Nat
  data : Aligned α
  ok : ∀ js, Valid rs ts js → Coherent js root idx data

private structure Component (rs : List (Row α)) (ts : List Observation) where
  root : Nat
  count : Nat
  rows : List (Member rs ts)
  common : ∀ m ∈ rows, m.root = root

private structure Groups (rs : List (Row α)) (ts : List Observation) where
  members : TreeMap Nat (Member rs ts) := ∅
  parts : TreeMap Nat (Component rs ts) := ∅

private def single (r : Row α) (i : Nat) (here : rs[i]? = some r) : Member rs ts :=
  ⟨i,i,⟨r,List.range r.supply.length⟩,by
    intro js ok
    obtain ⟨xs,hit,allowed⟩ := allowed_at ok.1 here
    have len : xs.length = r.supply.length := by simpa using allowed.1.2.length_eq
    obtain ⟨moves,found⟩ := Option.isSome_iff_exists.mp (Exchange.align_iff.mpr allowed.1.2.symm)
    have root : rootOrder js i = xs := by simp [rootOrder,hit]
    constructor
    · rw [root,len]
    · simp [steps,root,len,found,Exchange.aligned found,hit]
    · simpa [steps,root,len,found,Exchange.aligned found] using allowed⟩

private def start (rs : List (Row α)) (ts : List Observation) : Groups rs ts :=
  rs.zipIdx.attach.foldl (init := {}) fun g p =>
    let m : Member rs ts := single p.val.1 p.val.2 (List.mem_zipIdx_iff_getElem?.mp p.property)
    ⟨g.members.insert m.idx m,g.parts.insert m.root ⟨m.root,1,[m],by simp⟩⟩

private structure Side (rs : List (Row α)) (ts : List Observation) (e : Endpoint) where
  part : Component rs ts
  labels : List (Option Nat)
  width : ∀ js, Valid rs ts js → labels.length = (rootOrder js part.root).length
  read : ∀ js, Valid rs ts js → ∀ x, js[e.row]? = some x →
    Permutation.addresses e.labels x = Exchange.move (steps js part.root) labels

private def side (g : Groups rs ts) (e : Endpoint) : Option (Side rs ts e) := do
  let m ← g.members[e.row]?
  let p ← g.parts[m.root]?
  if aligned : m.idx = e.row ∧ m.root = p.root then
    return ⟨p,Permutation.addresses e.labels m.data.slots,by
      intro js ok
      simpa [Permutation.addresses,aligned.2] using (m.ok js ok).perm.length_eq,by
      intro js ok x hit
      rw [← aligned.1,(m.ok js ok).order] at hit
      cases hit
      rw [Permutation.addresses,Permutation.addresses,← aligned.2,Exchange.move_map]⟩
  none

private theorem relabel {as : List (Option Nat)} (unique : as.Nodup) (ys : List Nat)
    (len : as.length = ys.length) : ∃ f : Option Nat → Nat, as.map f = ys := by
  induction as generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a as ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
      obtain ⟨f,rfl⟩ := ih rest ys (by simpa using len)
      refine ⟨fun k => if k = a then y else f k,?_⟩
      simp only [List.map_cons,if_true,List.cons.injEq,true_and]
      apply List.map_congr_left
      intro k h
      have ne : k ≠ a := fun eq => fresh (eq ▸ h)
      simp [ne]

private theorem input_move (c : Aligned α) (moves : List Nat) (n : Nat)
    (len : c.slots.length = n) :
    c.inputs (Exchange.move moves (List.range n)) = Exchange.move moves c.slots := by
  unfold Aligned.inputs
  rw [← Exchange.move_map]
  congr 1
  apply List.ext_getElem (by simp [len])
  intro i _ h
  simp [List.getElem?_eq_getElem h]

variable {a b : Endpoint}

-- Full support matters here. Agreement on a list of distinct addresses
-- determines the move on every vector of the same length.
private def transfer (l : Side rs ts a) (r : Side rs ts b)
    (same : ∀ js, Valid rs ts js → Exchange.move (steps js l.part.root) l.labels =
        Exchange.move (steps js r.part.root) r.labels)
    (unique : l.labels.Nodup) (ns : List Nat) (aligned : Exchange.move ns l.labels = r.labels)
    (m : Member rs ts) (mem : m ∈ l.part.rows) (positions : List Nat)
    (made : positions = Exchange.move ns (List.range l.labels.length)) : Member rs ts :=
  ⟨r.part.root,m.idx,{m.data with slots := m.data.inputs positions},by
    intro js ok
    have old := m.ok js ok
    rw [l.part.common m mem] at old
    have len : m.data.slots.length = l.labels.length := by
      simpa [l.width js ok] using old.perm.length_eq
    have widths := (Exchange.perm ns l.labels).length_eq
    rw [aligned,l.width js ok,r.width js ok] at widths
    obtain ⟨f,h⟩ := relabel unique m.data.slots len.symm
    have transport := congrArg (List.map f) (same js ok)
    rw [← aligned,← Exchange.move_map,← Exchange.move_map,← Exchange.move_map,h] at transport
    have changed := input_move m.data ns _ len
    simp only [made,changed]
    constructor
    · rw [← widths]
      exact (Exchange.perm ns _).symm.trans old.perm
    · rw [← transport]; exact old.order
    · rw [← transport]; exact old.allowed⟩

private def join (g : Groups rs ts) (small : Side rs ts a) (large : Side rs ts b)
    (same : ∀ js, Valid rs ts js → Exchange.move (steps js small.part.root) small.labels =
      Exchange.move (steps js large.part.root) large.labels) :
    Except (Stop rs ts) (Groups rs ts) := do
  if unique : small.labels.Nodup then
    match hit : Exchange.align small.labels large.labels with
    | none => throw (.conflict (by
        intro js ok
        have perm := Exchange.perm (steps js small.part.root) small.labels
        rw [same js ok] at perm
        have found := Exchange.align_iff.mpr
          (perm.trans (Exchange.perm (steps js large.part.root) _).symm)
        rw [hit] at found; contradiction))
    | some ns =>
      let positions := Exchange.move ns (List.range small.labels.length)
      let moved := small.part.rows.attach.map fun m =>
        transfer small large same unique ns (Exchange.aligned hit) m.val m.property positions rfl
      let members := moved.foldl (fun acc m => acc.insert m.idx m) g.members
      let merged : Component rs ts :=
        ⟨large.part.root,small.part.count+large.part.count,moved ++ large.part.rows,by
          intro m mem
          rcases List.mem_append.mp mem with movedHere|stayed
          · obtain ⟨_,_,rfl⟩ := List.mem_map.mp movedHere
            rfl
          exact large.part.common _ stayed⟩
      return ⟨members,(g.parts.erase small.part.root).insert large.part.root merged⟩
  throw .failed

private def connect (g : Groups rs ts) (t : { t // t ∈ ts }) :
    Except (Stop rs ts) (Groups rs ts) := do
  let some l := side g t.val.left | throw .failed
  let some r := side g t.val.right | throw .failed
  have same : ∀ js, Valid rs ts js → Exchange.move (steps js l.part.root) l.labels =
      Exchange.move (steps js r.part.root) r.labels := by
    intro js ok
    obtain ⟨x,y,left,right,eq⟩ := ok.2 t.val t.property
    rwa [← l.read js ok x left,← r.read js ok y right]
  if linked : l.part.root = r.part.root then
    if agree : l.labels = r.labels then return g
    else throw (.conflict (by
      intro js ok
      have eq := same js ok
      rw [linked] at eq
      apply agree
      simpa using congrArg (Exchange.undo (steps js r.part.root)) eq))
  if l.part.count ≤ r.part.count then join g l r same
  else join g r l (fun js ok => (same js ok).symm)

private theorem Coherent.fits {js root idx c} (ok : Coherent (α := α) js root idx c) :
    c.Fits (rootOrder js root).length := by
  have len : (Exchange.move (steps js root) c.slots).length = (rootOrder js root).length := by
    rw [← (Exchange.perm _ c.slots).length_eq,ok.perm.length_eq,List.length_range]
  obtain ⟨⟨typed,all⟩,pin⟩ := ok.allowed
  refine ⟨ok.perm,?_,typed.length_eq.symm.trans len,?_⟩
  · simpa [len] using all.length_eq.symm
  intro p h
  rwa [← pin p h]

private theorem aligned_solution (p : Component rs ts) {js : List (List Nat)} (ok : Valid rs ts js) :
    let n := (rootOrder js p.root).length
    let cs := p.rows.map Member.data
    (∀ c ∈ cs, c.Fits n) ∧ ∃ xs, Aligned.Solution n cs xs := by
  have coherent (m : Member rs ts) (mem : m ∈ p.rows) :
      Coherent js p.root m.idx m.data := p.common m mem ▸ m.ok js ok
  constructor
  · intro c mem
    obtain ⟨m,h,rfl⟩ := List.mem_map.mp mem
    exact (coherent m h).fits
  let n := (rootOrder js p.root).length
  let moves := steps js p.root
  refine ⟨_,(Exchange.perm moves (List.range n)).symm,?_⟩
  intro c mem
  obtain ⟨m,h,rfl⟩ := List.mem_map.mp mem
  have inv := coherent m h
  have len : m.data.slots.length = n := by simpa [n] using inv.perm.length_eq
  rw [input_move _ _ _ len]
  exact inv.allowed

private abbrev Orders := TreeMap Nat (List Nat)

private def fill [DecidableEq α] (done : Orders) (p : Component rs ts) :
    Except (Stop rs ts) Orders := do
  match cells : p.rows with
  | [] => throw .failed
  | first::_ =>
    match hit : Aligned.propose first.data.slots.length (p.rows.map Member.data) with
    | none => throw (.conflict (by
        intro js ok
        obtain ⟨fit,solution⟩ := aligned_solution p ok
        have all := (Aligned.propose_iff fit).mpr solution
        have h := fit first.data (by simp [cells])
        rw [h.1.length_eq,List.length_range] at hit
        rw [hit] at all; contradiction))
    | some order =>
      return p.rows.foldl (fun m row => m.insert row.idx (row.data.inputs order)) done

private def choose [DecidableEq α] (rs : List (Row α)) (ts : List Observation) :
    Except (Stop rs ts) (List (List Nat)) := do
  let groups ← ts.attach.foldlM connect (start rs ts)
  let chosen ← groups.parts.toList.foldlM (fun done p => fill done p.2) (∅ : Orders)
  let some orders := (List.range rs.length).mapM (fun i => chosen[i]?) | throw .failed
  return orders


-- The first pass checks lengths before any alignment or tuple
-- comparison. The quadratic terms pay for erase-and-match and the
-- repeated scans of the same endpoints. A width-n component of r
-- rows contributes r*n² label comparisons in the worst case.
private def square (n : Nat) := (n+1)*(n+1)

private def charge (rs : List (Row α)) (ts : List Observation) : Option Nat := do
  guard (rs.length ≤ 4096 ∧ ts.length ≤ 16384)
  let sizes := rs.map (fun r => r.supply.length)
  guard (sizes.sum ≤ 4096)
  let mut work := 0
  for r in rs do
    let n := r.supply.length
    guard (n ≤ 256 ∧ r.demand.length = n)
    if let some p := r.pin then guard (p.length = n)
    work := work + 8*square n + 12*(n+1)
  let widths := sizes.toArray
  let mut refs := 0
  for t in ts do
    for e in [t.left,t.right] do
      let n ← widths[e.row]?
      guard (e.labels.length = n)
      refs := refs + n
      guard (refs ≤ 32768)
      work := work + 4*square n
  return work

-- A component owns its original input rows. The secondary lookup
-- agrees with every listed member, so overlaps cannot disagree.
private def width (rs : List (Row α)) (k : Nat) :=
  (rs[k]?.map (fun r => r.supply.length)).getD 0

private def Sized (rs : List (Row α)) :=
  ∀ r ∈ rs, r.demand.length = r.supply.length ∧
    ∀ p, r.pin = some p → p.length = r.supply.length

private structure Cover (g : Groups rs ts) : Prop where
  rows : ∀ i r, rs[i]? = some r → ∃ (p : Component rs ts) (m : Member rs ts),
    g.parts[p.root]? = some p ∧ m ∈ p.rows ∧ m.idx = i ∧ m.data.row = r
  parts : ∀ (k : Nat) (p : Component rs ts), g.parts[k]? = some p → p.root = k ∧ p.rows ≠ [] ∧
    ∀ m ∈ p.rows, g.members[m.idx]? = some m ∧ m.data.Fits (width rs p.root)

private theorem fold_view {A B C : Type} (l : List A) (step : B → A → B) (init : B)
    (view : B → C) (key : A → Nat) (value : A → C) (i : Nat)
    (update : ∀ b a, view (step b a) = if key a = i then value a else view b) :
    (∃ a ∈ l, key a = i ∧ view (l.foldl step init) = value a) ∨
    (∀ a ∈ l, key a ≠ i) ∧ view (l.foldl step init) = view init := by
  induction l generalizing init with
  | nil => exact .inr ⟨by simp,rfl⟩
  | cons a l ih =>
    rcases ih (step init a) with ⟨x,h,e,v⟩|⟨fresh,h⟩
    · exact .inl ⟨x,List.mem_cons_of_mem _ h,e,v⟩
    rw [update] at h
    split at h
    next eq => exact .inl ⟨a,List.mem_cons_self,eq,h⟩
    next ne => exact .inr ⟨List.forall_mem_cons.mpr ⟨ne,fresh⟩,h⟩

private def seed (x : {p : Row α × Nat // p ∈ rs.zipIdx}) : Member rs ts :=
  single x.val.1 x.val.2 (List.mem_zipIdx_iff_getElem?.mp x.property)

private def singleton (m : Member rs ts) : Component rs ts := ⟨m.root,1,[m],by simp⟩

private theorem seeded (rs : List (Row α)) (ts : List Observation) (i : Nat) :
    (∃ x : {p : Row α × Nat // p ∈ rs.zipIdx}, x.val.2 = i ∧
      (start rs ts).members[i]? = some (seed x) ∧
      (start rs ts).parts[i]? = some (singleton (seed x))) ∨
    rs[i]? = none ∧ (start rs ts).parts[i]? = none := by
  let add : Groups rs ts → {p : Row α × Nat // p ∈ rs.zipIdx} → Groups rs ts :=
    fun g x => ⟨g.members.insert x.val.2 (seed x),g.parts.insert x.val.2 (singleton (seed x))⟩
  have res := fold_view rs.zipIdx.attach add {} (fun g => (g.members[i]?,g.parts[i]?))
    (fun x => x.val.2) (fun x => (some (seed x),some (singleton (seed x)))) i (by
      intro g x
      simp [add,TreeMap.getElem?_insert]
      split <;> rfl)
  rcases res with ⟨x,_,e,h⟩|⟨absent,h⟩
  · exact .inl ⟨x,e,Prod.mk.inj h⟩
  right
  refine ⟨?_,(Prod.mk.inj h).2⟩
  cases hit : rs[i]? with
  | none => rfl
  | some r =>
    let x : {p : Row α × Nat // p ∈ rs.zipIdx} := ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr hit⟩
    exact False.elim (absent x (List.mem_attach _ _) rfl)

private theorem initial (sized : Sized rs) : Cover (start rs ts) := by
  constructor
  · intro i r hit
    rcases seeded rs ts i with ⟨x,e,_,p⟩|⟨h,_⟩
    · subst i
      have eq := Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp x.property).symm.trans hit)
      exact ⟨singleton (seed x),seed x,p,List.mem_cons_self,rfl,eq⟩
    rw [h] at hit; contradiction
  intro i p hit
  rcases seeded rs ts i with ⟨x,e,mem,h⟩|⟨_,h⟩
  · subst i
    cases Option.some.inj (h.symm.trans hit)
    refine ⟨rfl,by simp [singleton],?_⟩
    intro m hm
    cases List.mem_singleton.mp hm
    have here := List.mem_zipIdx_iff_getElem?.mp x.property
    obtain ⟨dem,pin⟩ := sized _ (List.mem_of_getElem? here)
    exact ⟨mem,by simp [Aligned.Fits,width,singleton,seed,single,here,dem]; exact pin⟩
  rw [h] at hit; contradiction


variable {g h : Groups rs ts} {p q : Component rs ts} {m : Member rs ts}

private def Listed (g : Groups rs ts) (m : Member rs ts) :=
  ∃ p : Component rs ts, g.parts[p.root]? = some p ∧ m ∈ p.rows

private theorem Cover.read (c : Cover g) (mem : Listed g m) :
    g.members[m.idx]? = some m := by
  obtain ⟨p,h,here⟩ := mem
  exact ((c.parts _ _ h).2.2 m here).1

private theorem Cover.same (c : Cover g) {u v : Member rs ts} (hu : Listed g u)
    (hv : Listed g v) (eq : u.idx = v.idx) : u = v := by
  have x := c.read hu
  rw [eq] at x
  exact Option.some.inj (x.symm.trans (c.read hv))

-- Reindex a single component without changing source identities.
private structure Shift (root : Nat) (ns : List Nat) (x y : Member rs ts) : Prop where
  id : y.idx = x.idx
  dest : y.root = root
  source : y.data.row = x.data.row
  slots : y.data.slots = Exchange.move ns x.data.slots

private structure Merge (g h : Groups rs ts) (p q : Component rs ts) (ns : List Nat) where
  fresh : Component rs ts
  moved : List (Member rs ts)
  fromP : g.parts[p.root]? = some p
  fromQ : g.parts[q.root]? = some q
  ne : p.root ≠ q.root
  eq : width rs p.root = width rs q.root
  dest : fresh.root = q.root
  rows : fresh.rows = moved ++ q.rows
  forward : ∀ x ∈ p.rows, ∃ y ∈ moved, Shift q.root ns x y
  backward : ∀ y ∈ moved, ∃ x ∈ p.rows, Shift q.root ns x y
  members : h.members = moved.foldl (fun acc m => acc.insert m.idx m) g.members
  parts : h.parts = (g.parts.erase p.root).insert q.root fresh

variable {ns : List Nat}

private theorem Merge.fresh_hit (a : Merge g h p q ns) :
    h.parts[a.fresh.root]? = some a.fresh := by
  rw [a.parts,a.dest,TreeMap.getElem?_insert_self]

private theorem Merge.other (a : Merge g h p q ns) {i : Nat}
    (hp : p.root ≠ i) (hq : q.root ≠ i) : h.parts[i]? = g.parts[i]? := by
  simp [a.parts,TreeMap.getElem?_insert,TreeMap.getElem?_erase,hp,hq]

private theorem Merge.send (a : Merge g h p q ns) (mem : Listed g m) :
    ∃ y, Listed h y ∧
      if m.root = p.root then Shift q.root ns m y else y = m := by
  obtain ⟨b,hit,inside⟩ := mem
  have root := b.common m inside
  rw [root]
  by_cases hp : p.root = b.root
  · rw [← hp] at hit
    cases Option.some.inj (a.fromP.symm.trans hit)
    obtain ⟨y,member,ok⟩ := a.forward _ inside
    exact ⟨y,⟨_,a.fresh_hit,by rw [a.rows]; exact List.mem_append_left _ member⟩,by simpa⟩
  refine ⟨m,?_,by simp [Ne.symm hp]⟩
  by_cases hq : q.root = b.root
  · rw [← hq] at hit
    cases Option.some.inj (a.fromQ.symm.trans hit)
    exact ⟨_,a.fresh_hit,by rw [a.rows]; exact List.mem_append_right _ inside⟩
  exact ⟨b,by rw [a.other hp hq,hit],inside⟩

private theorem Merge.lookup (a : Merge g h p q ns) (i : Nat) :
    (∃ y ∈ a.moved, y.idx = i ∧ h.members[i]? = some y) ∨
    (∀ y ∈ a.moved, y.idx ≠ i) ∧ h.members[i]? = g.members[i]? := by
  rw [a.members]
  apply fold_view a.moved _ g.members (fun t => t[i]?) Member.idx some
  intros; simp [TreeMap.getElem?_insert]

private theorem Merge.unmoved (a : Merge g h p q ns) (c : Cover g) (mem : Listed g m)
    (keep : m.root ≠ p.root) : h.members[m.idx]? = some m := by
  rcases a.lookup m.idx with ⟨y,hy,eq,_⟩|⟨_,look⟩
  · obtain ⟨x,hx,shift⟩ := a.backward _ hy
    cases c.same mem ⟨_,a.fromP,hx⟩ (eq.symm.trans shift.id)
    exact False.elim (keep (p.common m hx))
  exact look.trans (c.read mem)

private theorem Shift.unique {u v : Member rs ts} {i : Nat}
    (hu : Shift i ns m u) (hv : Shift i ns m v) : u = v := by
  have idx := hu.id.trans hv.id.symm
  have root := hu.dest.trans hv.dest.symm
  have source := hu.source.trans hv.source.symm
  have slots := hu.slots.trans hv.slots.symm
  rcases u with ⟨_,_,⟨_,_⟩,_⟩
  rcases v with ⟨_,_,⟨_,_⟩,_⟩
  simp only at idx root source slots
  cases idx; cases root; cases source; cases slots; rfl

private theorem Merge.moved_hit (a : Merge g h p q ns) (c : Cover g) (member : m ∈ a.moved) :
    h.members[m.idx]? = some m ∧ m.data.Fits (width rs a.fresh.root) := by
  obtain ⟨x,hx,one⟩ := a.backward _ member
  constructor
  · rcases a.lookup m.idx with ⟨y,hy,eq,look⟩|⟨absent,_⟩
    · obtain ⟨z,hz,two⟩ := a.backward _ hy
      cases c.same ⟨_,a.fromP,hx⟩ ⟨_,a.fromP,hz⟩ (one.id.symm.trans (eq.symm.trans two.id))
      exact look.trans (congrArg some (two.unique one))
    exact False.elim (absent _ member rfl)
  obtain ⟨perm,rest⟩ := ((c.parts _ _ a.fromP).2.2 _ hx).2
  rw [a.dest,← a.eq,Aligned.Fits,one.source,one.slots]
  exact ⟨(Exchange.perm ns _).symm.trans perm,rest⟩

private theorem Merge.cover (a : Merge g h p q ns) (c : Cover g) : Cover h := by
  constructor
  · intro i r hit
    obtain ⟨b,x,look,mem,idx,data⟩ := c.rows i r hit
    obtain ⟨y,⟨d,found,inside⟩,moved⟩ := a.send ⟨b,look,mem⟩
    refine ⟨d,y,found,inside,?_⟩
    split at moved
    · exact ⟨moved.id.trans idx,moved.source.trans data⟩
    · cases moved; exact ⟨idx,data⟩
  intro i b hit
  by_cases hq : q.root = i
  · subst i
    rw [a.parts,TreeMap.getElem?_insert_self] at hit
    cases hit
    obtain ⟨_,nonempty,info⟩ := c.parts _ _ a.fromQ
    refine ⟨a.dest,by simp [a.rows,nonempty],?_⟩
    intro y hy
    rw [a.rows] at hy
    rcases List.mem_append.mp hy with moving|fixed
    · exact a.moved_hit c moving
    rw [a.dest]
    exact ⟨a.unmoved c ⟨_,a.fromQ,fixed⟩ (by rw [q.common _ fixed]; exact Ne.symm a.ne),
      (info _ fixed).2⟩
  by_cases hp : p.root = i
  · simp [a.parts,hq,hp] at hit
  rw [a.other hp hq] at hit
  obtain ⟨root,nonempty,info⟩ := c.parts _ _ hit
  subst i
  exact ⟨rfl,nonempty,fun y hy =>
    ⟨a.unmoved c ⟨b,hit,hy⟩ (by rw [b.common _ hy]; exact Ne.symm hp),(info _ hy).2⟩⟩


private structure Ready (g : Groups rs ts) {e : Endpoint} (s : Side rs ts e) : Prop where
  present : g.parts[s.part.root]? = some s.part
  inside : ∃ m ∈ s.part.rows, m.idx = e.row ∧
    s.labels = Permutation.addresses e.labels m.data.slots
  size : s.labels.length = width rs s.part.root
  distinct : s.labels.Nodup

private theorem ready (c : Cover g) (fit : a.Fits rs) :
    ∃ l, side g a = some l ∧ Ready g l := by
  obtain ⟨r,hit,len,nd⟩ := fit
  obtain ⟨p,m,look,mem,idx,data⟩ := c.rows _ _ hit
  obtain ⟨get,ord,supply,_⟩ := (c.parts _ _ look).2.2 _ mem
  have root := p.common m mem
  rw [idx] at get
  unfold side
  simp [get,idx,root,look]
  refine ⟨look,⟨m,mem,idx,rfl⟩,?_,?_⟩
  · simpa [Permutation.addresses] using ord.length_eq
  have sz : a.labels.length = width rs p.root := len.trans (data ▸ supply)
  have many := ord.map (fun i => a.labels[i]?)
  have all : (List.range (width rs p.root)).map (fun i => a.labels[i]?) = a.labels.map some := by
    apply List.ext_getElem (by simp [sz])
    intro i _ h
    simp [List.getElem?_eq_getElem (show i < a.labels.length by simpa using h)]
  rw [all] at many
  apply many.nodup_iff.mpr
  simpa [List.Nodup,List.pairwise_map] using nd


private def Ensures {A : Type} (res : Except (Stop rs ts) A) (P : A → Prop) :=
  match res with
  | .ok x => P x
  | .error (.conflict _) => True
  | .error .failed => False

variable {l : Side rs ts a} {r : Side rs ts b}

private theorem joined {P : Groups rs ts → Prop} (c : Cover g)
    (hl : Ready g l) (hr : Ready g r) (ne : l.part.root ≠ r.part.root)
    (same : ∀ js, Valid rs ts js → Exchange.move (steps js l.part.root) l.labels =
        Exchange.move (steps js r.part.root) r.labels)
    (done : ∀ h ns, Merge g h l.part r.part ns → Exchange.move ns l.labels = r.labels → P h) :
    Ensures (join g l r same) P := by
  unfold join
  rw [dif_pos hl.distinct]
  split
  · trivial
  next ns hit =>
    have eq := Exchange.aligned hit
    have sizes := (Exchange.perm ns l.labels).length_eq
    rw [eq,hl.size,hr.size] at sizes
    simp only [pure,Except.pure,Ensures]
    apply done _ ns _ eq
    refine ⟨_,_,hl.present,hr.present,ne,sizes,?_,?_,?_,?_,rfl,rfl⟩
    · rfl
    · rfl
    · intro x mem
      have len : x.data.slots.length = l.labels.length := by
        rw [hl.size]
        simpa using ((c.parts _ _ hl.present).2.2 x mem).2.1.length_eq
      refine ⟨_,List.mem_map.mpr ⟨⟨x,mem⟩,List.mem_attach _ _,rfl⟩,rfl,rfl,rfl,?_⟩
      exact input_move x.data ns _ len
    · intro y mem
      obtain ⟨⟨x,hx⟩,_,rfl⟩ := List.mem_map.mp mem
      have len : x.data.slots.length = l.labels.length := by
        rw [hl.size]
        simpa using ((c.parts _ _ hl.present).2.2 x hx).2.1.length_eq
      exact ⟨x,hx,rfl,rfl,rfl,input_move x.data ns _ len⟩


private def Linked (g : Groups rs ts) (a b : Endpoint) : Prop :=
  ∃ x y, Listed g x ∧ Listed g y ∧ x.idx = a.row ∧ y.idx = b.row ∧ x.root = y.root ∧
    Permutation.addresses a.labels x.data.slots = Permutation.addresses b.labels y.data.slots

private theorem Linked.symm (link : Linked g a b) : Linked g b a := by
  obtain ⟨x,y,h,k,i,j,r,e⟩ := link
  exact ⟨y,x,k,h,j,i,r.symm,e.symm⟩

private theorem Merge.retain (m : Merge g h p q ns) (link : Linked g a b) : Linked h a b := by
  obtain ⟨x,y,hx,hy,i,j,root,agree⟩ := link
  obtain ⟨u,hu,s⟩ := m.send hx
  obtain ⟨v,hv,t⟩ := m.send hy
  rw [root] at s
  by_cases move : y.root = p.root
  · rw [if_pos move] at s t
    refine ⟨u,v,hu,hv,s.id.trans i,t.id.trans j,s.dest.trans t.dest.symm,?_⟩
    unfold Permutation.addresses at *
    rw [s.slots,t.slots,← Exchange.move_map,← Exchange.move_map,agree]
  rw [if_neg move] at s t
  cases s; cases t
  exact ⟨_,_,hu,hv,i,j,root,agree⟩

private theorem Merge.add (m : Merge g h l.part r.part ns)
    (hl : Ready g l) (hr : Ready g r) (eq : Exchange.move ns l.labels = r.labels) :
    Linked h a b := by
  obtain ⟨x,hx,i,u⟩ := hl.inside
  obtain ⟨y,hy,j,v⟩ := hr.inside
  obtain ⟨z,hz,s⟩ := m.forward _ hx
  refine ⟨z,y,⟨_,m.fresh_hit,by rw [m.rows]; exact List.mem_append_left _ hz⟩,
    ⟨_,m.fresh_hit,by rw [m.rows]; exact List.mem_append_right _ hy⟩,s.id.trans i,j,
    s.dest.trans (r.part.common _ hy).symm,?_⟩
  rw [s.slots,← v,← eq,u,Permutation.addresses,Permutation.addresses,Exchange.move_map]

private def Progress (g : Groups rs ts) (t : Observation) (h : Groups rs ts) :=
  Cover h ∧ Linked h t.left t.right ∧ ∀ a b, Linked g a b → Linked h a b

private theorem connected (c : Cover g) (t : { t // t ∈ ts })
    (left : t.val.left.Fits rs) (right : t.val.right.Fits rs) :
    Ensures (connect g t) (Progress g t.val) := by
  obtain ⟨l,lh,hl⟩ := ready c left
  obtain ⟨r,rh,hr⟩ := ready c right
  unfold connect
  rw [lh,rh]
  dsimp only
  split
  next linked =>
    split
    next agree =>
      obtain ⟨x,hx,i,u⟩ := hl.inside
      obtain ⟨y,hy,j,v⟩ := hr.inside
      refine ⟨c,⟨x,y,⟨_,hl.present,hx⟩,⟨_,hr.present,hy⟩,i,j,?_,?_⟩,fun _ _ old => old⟩
      · rw [l.part.common _ hx,r.part.common _ hy,linked]
      · rw [← u,← v,agree]
    · trivial
  next different =>
    split
    · apply joined c hl hr different
      exact fun _ _ m eq => ⟨m.cover c,m.add hl hr eq,fun _ _ => m.retain⟩
    · apply joined c hr hl (Ne.symm different)
      exact fun _ _ m eq => ⟨m.cover c,(m.add hr hl eq).symm,fun _ _ => m.retain⟩


private def Graph (g : Groups rs ts) := Cover g ∧ ∀ t ∈ ts, Linked g t.left t.right

private theorem partition (sized : Sized rs)
    (fits : ∀ t ∈ ts, t.left.Fits rs ∧ t.right.Fits rs) :
    Ensures (ts.attach.foldlM connect (start rs ts)) Graph := by
  suffices fold : ∀ (todo : List {t // t ∈ ts}) (g : Groups rs ts), Cover g →
      (∀ t ∈ ts, t ∈ todo.map Subtype.val ∨ Linked g t.left t.right) →
      Ensures (todo.foldlM connect g) Graph by
    exact fold _ _ (initial sized) (fun _ h => .inl (by simpa using h))
  intro todo
  induction todo with
  | nil =>
    intro g c prior
    exact ⟨c,fun t ht => (prior t ht).resolve_left (by simp)⟩
  | cons t todo ih =>
    intro g c prior
    obtain ⟨l,r⟩ := fits _ t.property
    have next := connected c t l r
    rw [List.foldlM_cons]
    cases act : connect g t with
    | error err => cases err <;> simp [act,Ensures,bind,Except.bind] at next ⊢
    | ok h =>
      rw [act] at next
      obtain ⟨d,added,rest⟩ := next
      apply ih h d
      intro u hu
      rcases prior u hu with more|old
      · rcases List.mem_cons.mp more with eq|mem
        · subst u; exact .inr added
        · exact .inl mem
      exact .inr (rest _ _ old)

#print axioms partition

private def Realizes (p : Component rs ts) (v : Orders) :=
  ∃ moves, ∀ m ∈ p.rows, v[m.idx]? = some (Exchange.move moves m.data.slots) ∧
    m.data.row.Allows (Exchange.move moves m.data.slots)

private def Filled (g : Groups rs ts) (v : Orders) :=
  ∀ (k : Nat) (p : Component rs ts), g.parts[k]? = some p → Realizes p v

private def emit (rows : List (Member rs ts)) (v : Orders) (xs : List Nat) : Orders :=
  rows.foldl (fun m row => m.insert row.idx (row.data.inputs xs)) v

private theorem emitted (rows : List (Member rs ts)) (v : Orders) (xs : List Nat) (i : Nat) :
    (∃ m ∈ rows, m.idx = i ∧ (emit rows v xs)[i]? = some (m.data.inputs xs)) ∨
    (∀ m ∈ rows, m.idx ≠ i) ∧ (emit rows v xs)[i]? = v[i]? := by
  unfold emit
  apply fold_view rows _ v (fun t => t[i]?) Member.idx (fun m => some (m.data.inputs xs))
  intros; simp [TreeMap.getElem?_insert]

private theorem selected (c : Cover g) (hp : g.parts[p.root]? = some p)
    (v : Orders) {xs : List Nat}
    (sol : Aligned.Solution (width rs p.root) (p.rows.map Member.data) xs) :
    Realizes p (emit p.rows v xs) := by
  obtain ⟨moves,hit⟩ := Option.isSome_iff_exists.mp (Exchange.align_iff.mpr sol.1.symm)
  refine ⟨moves,?_⟩
  intro m hm
  have perm := ((c.parts _ _ hp).2.2 m hm).2.1
  have eq := input_move m.data moves _ (by simpa using perm.length_eq :
    m.data.slots.length = width rs p.root)
  rw [Exchange.aligned hit] at eq
  rw [← eq]
  refine ⟨?_,sol.2 _ (List.mem_map_of_mem hm)⟩
  rcases emitted p.rows v xs m.idx with ⟨y,hy,same,found⟩|⟨absent,_⟩
  · cases c.same ⟨_,hp,hm⟩ ⟨_,hp,hy⟩ same.symm
    exact found
  exact False.elim (absent _ hm rfl)

private theorem preserved (c : Cover g) (hp : g.parts[p.root]? = some p)
    (hq : g.parts[q.root]? = some q) {v : Orders} {xs : List Nat}
    (now : Realizes p (emit p.rows v xs)) (prior : Realizes q v) :
    Realizes q (emit p.rows v xs) := by
  by_cases eq : p.root = q.root
  · rw [eq] at hp
    cases Option.some.inj (hp.symm.trans hq)
    exact now
  obtain ⟨moves,ok⟩ := prior
  refine ⟨moves,?_⟩
  intro m hm
  rcases emitted p.rows v xs m.idx with ⟨x,hx,same,_⟩|⟨_,stay⟩
  · cases c.same ⟨_,hq,hm⟩ ⟨_,hp,hx⟩ same.symm
    exact False.elim (eq ((p.common m hx).symm.trans (q.common m hm)))
  rw [stay]
  exact ok m hm

private theorem filled_one [DecidableEq α] (c : Cover g) (hp : g.parts[p.root]? = some p)
    (v : Orders) :
    Ensures (fill v p) fun u => Realizes p u ∧ ∀ q : Component rs ts,
      g.parts[q.root]? = some q → Realizes q v → Realizes q u := by
  obtain ⟨_,nonempty,info⟩ := c.parts _ _ hp
  unfold fill
  split
  · contradiction
  next first rest eq =>
    have size := (info first (by simp [eq])).2.1.length_eq
    split
    · trivial
    next xs hit =>
      rw [size,List.length_range] at hit
      have fit : ∀ a ∈ p.rows.map Member.data, a.Fits (width rs p.root) := by
        intro a h
        obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
        exact (info m hm).2
      have done := selected c hp v (Aligned.proposed fit hit)
      exact ⟨done,fun _ h => preserved c hp h done⟩


private theorem filled_all [DecidableEq α] (c : Cover g) :
    Ensures (g.parts.toList.foldlM (fun v pair => fill v pair.2) (∅ : Orders)) (Filled g) := by
  suffices fold : ∀ (todo : List (Nat × Component rs ts)) v,
      (∀ pair ∈ todo, g.parts[pair.1]? = some pair.2) →
      (∀ (i : Nat) (q : Component rs ts), g.parts[i]? = some q →
        (i,q) ∈ todo ∨ Realizes q v) →
      Ensures (todo.foldlM (fun u pair => fill u pair.2) v) (Filled g) by
    apply fold
    · rintro ⟨i,q⟩ h
      exact TreeMap.mem_toList_iff_getElem?_eq_some.mp h
    · exact fun _ _ h => .inl (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h)
  intro todo
  induction todo with
  | nil =>
    intro v _ all
    exact fun i p hp => (all i p hp).resolve_left (by simp)
  | cons pair todo ih =>
    intro v drawn prior
    obtain ⟨hp,more⟩ := List.forall_mem_cons.mp drawn
    have step := filled_one c (p := pair.2) (by rwa [(c.parts _ _ hp).1]) v
    rw [List.foldlM_cons]
    cases act : fill v pair.2 with
    | error err => cases err <;> simp [act,Ensures,bind,Except.bind] at step ⊢
    | ok u =>
      rw [act] at step
      obtain ⟨done,keep⟩ := step
      apply ih u more
      intro i q hq
      rcases prior i q hq with yet|old
      · rcases List.mem_cons.mp yet with eq|mem
        · subst pair
          exact .inr done
        · exact .inl mem
      exact .inr (keep _ (by rwa [(c.parts _ _ hq).1]) old)

private theorem allowed_of_reads {js : List (List Nat)}
    (len : js.length = rs.length)
    (rows : ∀ (i : Nat) (r : Row α), rs[i]? = some r →
      ∃ x, js[i]? = some x ∧ r.Allows x) : Allowed rs js := by
  induction rs generalizing js with
  | nil => cases js <;> first | contradiction | exact .nil
  | cons r rs ih =>
    cases js with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨y,h,ok⟩ := rows 0 r rfl
      cases h
      exact .cons ok (ih (Nat.succ.inj len) fun i => rows (i+1))

private theorem readback {v : Orders} (c : Cover g) (full : Filled g v) :
    ∃ js, (List.range rs.length).mapM (fun i => v[i]?) = some js ∧ Allowed rs js ∧
      ∀ i : Nat, i < rs.length → js[i]? = v[i]? := by
  have pick (i : Nat) (r : Row α) (hit : rs[i]? = some r) :
      ∃ x, v[i]? = some x ∧ r.Allows x := by
    obtain ⟨p,m,cell,mem,idx,data⟩ := c.rows _ _ hit
    obtain ⟨_,holds⟩ := full _ _ cell
    rw [← idx,← data]
    exact ⟨_,holds m mem⟩
  let read := fun i : Nat => v[i]?.getD []
  let js := (List.range rs.length).map read
  have atRow (i : Nat) (inside : i < rs.length) : v[i]? = some (read i) := by
    obtain ⟨x,h,_⟩ := pick i _ (List.getElem?_eq_getElem inside)
    simp [read,h]
  have same (i : Nat) (inside : i < rs.length) : js[i]? = v[i]? := by
    simp [js,atRow i inside,List.getElem?_range inside]
  refine ⟨js,?_,allowed_of_reads (by simp [js]) ?_,same⟩
  · suffices ∀ is : List Nat, (∀ i ∈ is, i < rs.length) →
        is.mapM (fun i => v[i]?) = some (is.map read) from this _ (by simp)
    intro is
    induction is with
    | nil => intro _; rfl
    | cons i is ih =>
      intro h
      obtain ⟨first,more⟩ := List.forall_mem_cons.mp h
      simp [List.mapM_cons,atRow i first,ih more]
  intro i r h
  rw [same _ (List.getElem?_eq_some_iff.mp h).choose]
  exact pick _ _ h


private theorem consistent {v : Orders} {js : List (List Nat)}
    (full : Filled g v) (same : ∀ i : Nat, i < rs.length → js[i]? = v[i]?)
    (t : Observation) (bound : t.left.Fits rs ∧ t.right.Fits rs)
    (link : Linked g t.left t.right) : t.Agrees js := by
  obtain ⟨x,y,⟨p,hp,hx⟩,⟨q,hq,hy⟩,i,j,root,agree⟩ := link
  have eq := (p.common _ hx).symm.trans (root.trans (q.common _ hy))
  rw [← eq] at hq
  cases Option.some.inj (hp.symm.trans hq)
  obtain ⟨moves,h⟩ := full _ _ hp
  obtain ⟨_,left,_⟩ := bound.1
  obtain ⟨_,right,_⟩ := bound.2
  unfold Observation.Agrees
  rw [same _ (List.getElem?_eq_some_iff.mp left).choose,
    same _ (List.getElem?_eq_some_iff.mp right).choose,← i,← j]
  refine ⟨_,_,(h x hx).1,(h y hy).1,?_⟩
  unfold Permutation.addresses at *
  rw [← Exchange.move_map,← Exchange.move_map,agree]

private theorem chosen [DecidableEq α] (sized : Sized rs)
    (fits : ∀ t ∈ ts, t.left.Fits rs ∧ t.right.Fits rs) :
    Ensures (choose rs ts) (Valid rs ts) := by
  have shapes := partition sized fits
  unfold choose
  cases act : ts.attach.foldlM connect (start rs ts) with
  | error err => cases err <;> simp [act,Ensures,bind,Except.bind] at shapes ⊢
  | ok g =>
    rw [act] at shapes
    obtain ⟨c,links⟩ := shapes
    have ready := filled_all c
    simp only [bind,Except.bind]
    cases hit : g.parts.toList.foldlM (fun v pair => fill v pair.2) (∅ : Orders) with
    | error err => cases err <;> simp [hit,Ensures] at ready ⊢
    | ok v =>
      rw [hit] at ready
      obtain ⟨js,found,ok,same⟩ := readback c ready
      simp only [found]
      exact ⟨ok,fun t mem => consistent ready same t (fits _ mem) (links _ mem)⟩

#print axioms chosen

end Proposal
open Proposal

-- The source determines component coordinates before any choice of
-- caller. Every valid caller acts by a single order on each component.
structure Alignment {α : Type} (rs : List (Row α)) (ts : List Observation) where
  parts : List (List (Nat × Aligned α))
  coherent : ∀ js, Valid rs ts js → ∀ part ∈ parts, ∃ xs : List Nat,
    xs.Perm (List.range xs.length) ∧ ∀ ij ∈ part, js[ij.1]? = some (ij.2.inputs xs)

private def expose {α : Type} {rs : List (Row α)} {ts : List Observation}
    (g : Groups rs ts) : Alignment rs ts :=
  ⟨g.parts.toList.map (fun entry => entry.2.rows.map (fun m => (m.idx,m.data))),by
    intro js ok part mem
    obtain ⟨⟨_,p⟩,_,rfl⟩ := List.mem_map.mp mem
    let n := (rootOrder js p.root).length
    let moves := steps js p.root
    have perm := Exchange.perm moves (List.range n)
    refine ⟨Exchange.move moves (List.range n),?_,?_⟩
    · rw [← perm.length_eq,List.length_range]
      exact perm.symm
    intro ij hit
    obtain ⟨m,here,rfl⟩ := List.mem_map.mp hit
    have h := m.ok js ok
    rw [p.common m here] at h
    have len : m.data.slots.length = n := by simpa [n] using h.perm.length_eq
    exact h.order.trans (congrArg some (input_move m.data moves n len).symm)⟩

def alignment {α : Type} (rs : List (Row α)) (ts : List Observation)
    (fuel : Nat := 50000000) : Option (Alignment rs ts) := do
  guard ((← charge rs ts) ≤ fuel)
  guard (ts.all fun t => decide (t.left.labels.Nodup ∧ t.right.labels.Nodup))
  return expose (← (ts.attach.foldlM connect (start rs ts)).toOption)

#print axioms alignment

def solve {α : Type} [DecidableEq α] (rs : List (Row α)) (ts : List Observation)
    (fuel : Nat := 50000000) : Outcome rs ts :=
  match charge rs ts with
  | none => .unsupported
  | some work =>
    if work > fuel then .exhausted
    else if !ts.all (fun t => decide (t.left.labels.Nodup ∧ t.right.labels.Nodup)) then
      .unsupported
    else
      match choose rs ts with
      | .error (.conflict no) => .impossible no
      | .error .failed => .inconclusive .bookkeeping
      | .ok js =>
        if pass : check rs ts js then .found js (check_iff.mp pass)
        else .inconclusive .replay

-- The cost function includes the size guards, all pins and every
-- endpoint reference. Its result is independent of the graph fold.
def proposalCost {α : Type} (rs : List (Row α)) (ts : List Observation) :=
  charge rs ts

structure Admissible {α : Type} (rs : List (Row α)) (ts : List Observation) (fuel : Nat) : Prop where
  sizes : ∀ r ∈ rs, r.demand.length = r.supply.length ∧
    ∀ p, r.pin = some p → p.length = r.supply.length
  endpoints : ∀ t ∈ ts, t.left.Fits rs ∧ t.right.Fits rs
  budget : ∃ cost, proposalCost rs ts = some cost ∧ cost ≤ fuel

variable {α : Type} {rs : List (Row α)} {ts : List Observation} {fuel : Nat}

private theorem Admissible.distinct (ok : Admissible rs ts fuel) :
    ts.all (fun t => decide (t.left.labels.Nodup ∧ t.right.labels.Nodup)) := by
  rw [List.all_eq_true]
  intro t h
  obtain ⟨⟨_,_,_,l⟩,⟨_,_,_,r⟩⟩ := ok.endpoints _ h
  exact decide_eq_true ⟨l,r⟩

-- Structural alignment alone never needs to find a caller. If one
-- exists it cannot be lost to a failed lookup or an invalid merge.
theorem alignment_exists (ok : Admissible rs ts fuel) {js} (valid : Valid rs ts js) :
    (alignment rs ts fuel).isSome := by
  obtain ⟨cost,charged,within⟩ := ok.budget
  unfold proposalCost at charged
  have shape := partition ok.sizes ok.endpoints
  unfold alignment
  simp only [charged,Option.bind_eq_bind,Option.bind_some,guard,within,ok.distinct,
    ↓reduceIte,pure]
  cases act : ts.attach.foldlM connect (start rs ts) with
  | error err =>
    cases err with
    | failed => rw [act] at shape; exact False.elim shape
    | conflict no => exact False.elim (no _ valid)
  | ok g => rfl

variable [DecidableEq α]

theorem solve_total (ok : Admissible rs ts fuel) :
    (∃ js proof, solve rs ts fuel = .found js proof) ∨
    (∃ no, solve rs ts fuel = .impossible no) := by
  obtain ⟨cost,charged,within⟩ := ok.budget
  unfold proposalCost at charged
  have selected := chosen ok.sizes ok.endpoints
  unfold solve
  rw [charged]
  simp only [if_neg (Nat.not_lt.mpr within),ok.distinct,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  cases act : choose rs ts with
  | error err =>
    cases err with
    | failed => rw [act] at selected; exact False.elim selected
    | conflict no => exact .inr ⟨no,rfl⟩
  | ok js =>
    rw [act] at selected
    have pass := check_iff.mpr (show Valid rs ts js from selected)
    exact .inl ⟨js,selected,by simp [pass]⟩

theorem solve_iff (ok : Admissible rs ts fuel) :
    (∃ js proof, solve rs ts fuel = .found js proof) ↔ ∃ js, Valid rs ts js := by
  refine ⟨fun ⟨js,h,_⟩ => ⟨js,h⟩,?_⟩
  rintro ⟨js,valid⟩
  rcases solve_total ok with found|⟨no,_⟩
  · exact found
  · exact False.elim (no _ valid)

#print axioms alignment_exists
#print axioms solve_total
#print axioms solve_iff

namespace Controls

private def arc (i j : Nat) : Observation := ⟨⟨i,[9,3,7]⟩,⟨j,[7,9,3]⟩⟩
private def flat : Row Nat := ⟨[0,0,0],[0,0,0],none⟩
private def rows : List (Row Nat) :=
  [⟨[5,5,9],[5,9,5],some [1,2,0]⟩,⟨[9,5,5],[5,9,5],none⟩,flat,flat]

-- Merge two components using nonidentity address maps. The single
-- pin fixes all four original source orders.
#guard match solve rows [arc 0 1,arc 2 3,arc 1 2] with
  | .found js _ => js == [[1,2,0],[2,0,1],[0,1,2],[1,2,0]]
  | _ => false

#guard match solve (List.replicate 3 flat) [arc 0 1,arc 1 2,arc 2 0] with
  | .found _ _ => true
  | _ => false

#guard match solve [flat,flat] [arc 0 1,arc 1 0] with
  | .impossible _ => true
  | _ => false

#guard match solve [flat] [arc 0 0] with
  | .impossible _ => true
  | _ => false

#guard match solve [flat] [⟨⟨0,[3,3,9]⟩,⟨0,[3,3,9]⟩⟩] with
  | .unsupported => true
  | _ => false

#guard match solve [{flat with pin := some [0,0,2]}] [] with
  | .impossible _ => true
  | _ => false

#guard match solve (List.replicate 64 flat) [] with
  | .found _ _ => true
  | _ => false

#guard match solve [flat,flat] (List.replicate 100 (arc 0 1)) 1000 with
  | .exhausted => true
  | _ => false

-- Both rows fit separately. Mismatched supports, incompatible columns,
-- and conflicting full pins each refute the joint order.
#guard match solve [flat,flat] [⟨⟨0,[9,3,7]⟩,⟨1,[9,3,2^200]⟩⟩] with
  | .impossible _ => true
  | _ => false

#guard match solve [⟨[0,1],[0,1],none⟩,⟨[0,1],[1,0],none⟩]
    [⟨⟨0,[5,9]⟩,⟨1,[5,9]⟩⟩] with
  | .impossible _ => true
  | _ => false

#guard match solve (List.replicate 2 {flat with pin := some [1,2,0]}) [arc 0 1] with
  | .impossible _ => true
  | _ => false

end Controls

#print axioms solve
end No.PermutationRelation
