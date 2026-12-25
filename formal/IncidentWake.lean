import Incidence

/- A notification reads the source occurrences of one wire. Only
   original producers can write. Every other relation is an obligation,
   including definitions whose destination was already bound. -/
namespace No.Separator.Wake
open Record Incidence Producer

-- Reconstruction also runs without a separator. It only needs valid
-- source addresses and a notification edge for every actual port.
structure Wiring (p : Plan) (fs : Graph) (back : Links) : Prop where
  scope : Scoped p
  ports : ∀ f ∈ fs, ∀ i ∈ f.ports, i < p.slots.length
  reads : ∀ (k : Nat) (f : Factor), fs[k]? = some f → ∀ i ∈ f.ports, k ∈ back[i]?.getD []

variable {p : Plan} {fs : Graph} {back : Links} {w i : Nat}
  {ids todo : List Nat} {ds qs es : List Producer} {e : Producer}

theorem wiring (checked : valid p w fs back = true) : Wiring p fs back := by
  have bounds := (valid_iff.mp checked).2.2.2.1
  refine ⟨scope checked,bounds,?_⟩
  intro k f h x read
  have id := bounds f (List.mem_of_getElem? h) x read
  exact ((reverse_links checked id).2 k).mpr ⟨f,h,read⟩

theorem producer_iff : e ∈ producers fs ↔ Factor.define e true ∈ fs := by
  rw [producers,List.mem_filterMap]
  constructor
  · rintro ⟨f,h,yes⟩
    split at yes
    · cases yes; exact h
    · contradiction
  · exact fun h => ⟨_,h,rfl⟩

def readers (fs : Graph) (back : Links) (i : Nat) :=
  producers ((back[i]?.getD []).filterMap fun k => fs[k]?)

theorem notified (graph : Wiring p fs back)
    (source : e ∈ producers fs) (port : e.x = i ∨ e.y = i) :
    e ∈ readers fs back i := by
  obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp (producer_iff.mp source)
  have read : i ∈ (Factor.define e true).ports := by simp [Factor.ports]; grind
  exact producer_iff.mpr (List.mem_filterMap.mpr ⟨k,graph.reads k _ h i read,h⟩)

-- A result can only be written once. Post its notification immediately
-- and expose it to the rest of this scan.
structure Batch where
  writes : List Producer
  pending : List Producer

def Batch.new (b : Batch) := (b.writes.map Producer.z).reverse

def scan (p : Plan) (ids : List Nat) (pending : List Producer) : List Producer → Batch
  | [] => ⟨[],pending⟩
  | d::rest =>
    if d ∈ pending ∧ Ready p ids d then
      let b := scan p (d.z::ids) (pending.erase d) rest
      ⟨d::b.writes,b.pending⟩
    else scan p ids pending rest

private theorem fresh (ok : Chain p ids ds) :
    (ds.map Producer.z).Nodup ∧ ∀ d ∈ ds, ¬Known p ids d.z := by
  induction ok with
  | nil => simp
  | @cons ids e ds ready _ ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨⟨?_,ih.1⟩,List.forall_mem_cons.mpr ⟨ready.2.1,?_⟩⟩
    · intro hit
      obtain ⟨d,mem,h⟩ := List.mem_map.mp hit
      exact ih.2 d mem (.inl (List.mem_cons.mpr (.inl h)))
    · exact fun d h old => ih.2 d h (old.imp (List.mem_cons_of_mem _) id)

structure Scanned (p : Plan) (ids : List Nat) (pending seen : List Producer) (b : Batch) : Prop where
  split : pending.Perm (b.writes ++ b.pending)
  ordered : Chain p ids b.writes
  cleared : (pending.map Producer.z).Nodup → ∀ d ∈ b.pending, d ∈ seen → ¬Ready p ids d

theorem scanned (seen : List Producer) :
    Scanned p ids ds seen (scan p ids ds seen) := by
  induction seen generalizing ds ids with
  | nil => exact ⟨.refl _,.nil,fun _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons d seen ih =>
    rw [scan]
    split
    · rename_i enabled
      have perm := List.perm_cons_erase enabled.1
      have next := ih (ids:=d.z::ids) (ds:=ds.erase d)
      refine ⟨perm.trans (next.split.cons d),.cons enabled.2 next.ordered,?_⟩
      intro unique a mem hit ready
      have distinct := (perm.map Producer.z).nodup_iff.mp unique
      rw [List.map_cons,List.nodup_cons] at distinct
      have present := next.split.mem_iff.mpr (List.mem_append_right _ mem)
      have diff : a.z ≠ d.z := fun eq => distinct.1 (eq ▸ List.mem_map_of_mem present)
      have ne : a ≠ d := fun eq => diff (congrArg Producer.z eq)
      apply next.cleared distinct.2 a mem ((List.mem_cons.mp hit).resolve_left ne)
      simp only [Ready,Known,List.mem_cons] at ready ⊢
      grind
    · rename_i skip
      have next := ih (ids:=ids) (ds:=ds)
      refine ⟨next.split,next.ordered,?_⟩
      intro unique a mem hit ready
      rcases List.mem_cons.mp hit with rfl | tail
      · exact skip ⟨next.split.mem_iff.mpr (List.mem_append_right _ mem),ready⟩
      · exact next.cleared unique a mem tail ready

-- Every original wire is either supplied or the target of a pending
-- producer. The queue itself may be in any order satisfying Live.
structure Work (p : Plan) (fs : Graph) (ids todo : List Nat) (ds : List Producer) : Prop where
  live : Live p ids todo ds
  source : ds ⊆ producers fs
  cover : ∀ i, Known p ids i ∨ i ∈ ds.map Producer.z

def tickets (p : Plan) (fs : Graph) := initial p (choices p (producers fs))

theorem beginWork (graph : Wiring p fs back) (ordered : schedule p (producers fs) = some qs)
    (perm : todo.Perm (tickets p fs)) :
    Work p fs (choices p (producers fs)) todo (producers fs) := by
  have first := start graph.scope ordered
  refine ⟨⟨first.possible,?_⟩,fun _ h => h,?_⟩
  · exact fun e h ready => (first.covered e h ready).imp perm.mem_iff.mpr perm.mem_iff.mpr
  intro x
  simp only [Known,choice_iff]
  grind

def poll (p : Plan) (fs : Graph) (back : Links) (ids : List Nat) (ds : List Producer) (i : Nat) :=
  scan p ids ds (readers fs back i)

theorem transition (graph : Wiring p fs back) (work : Work p fs ids (i::todo) ds) :
    let b := poll p fs back ids ds i
    Scanned p ids ds (readers fs back i) b ∧
    Work p fs (b.new ++ ids) (b.new ++ todo) b.pending := by
  intro b
  obtain ⟨trace,perm,chain⟩ := work.live.possible
  have nd := (perm.map Producer.z).nodup_iff.mpr (fresh chain).1
  have batch : Scanned p ids ds (readers fs back i) b := scanned _
  have sub : b.pending ⊆ producers fs := fun _ h =>
    work.source (batch.split.mem_iff.mpr (List.mem_append_right _ h))
  refine ⟨batch,work.live.poll batch.split (fun d h port =>
    batch.cleared nd d h (notified graph (sub h) port)),sub,?_⟩
  intro x
  have old := work.cover x
  rw [(batch.split.map Producer.z).mem_iff,List.map_append,List.mem_append] at old
  simp only [Known,Batch.new,List.mem_append,List.mem_reverse] at old ⊢
  grind

def drive (p : Plan) (fs : Graph) (back : Links) (ids : List Nat) (ds : List Producer) :
    List Nat → Nat → Option (List Producer)
  | [], _ => if ds.isEmpty then some [] else none
  | _::_, 0 => none
  | i::todo, steps+1 => do
    let b := poll p fs back ids ds i
    let rest ← drive p fs back (b.new ++ ids) b.pending (b.new ++ todo) steps
    return b.writes ++ rest

private theorem append (head : Chain p ids ds)
    (tail : Chain p ((ds.map Producer.z).reverse ++ ids) es) : Chain p ids (ds ++ es) := by
  induction head with
  | nil => exact tail
  | cons ready _ ih =>
    exact .cons ready (ih (by simpa using tail))

-- The producer count pays for every new notification. Each pop
-- decreases the sum by exactly one, including empty scans.
private theorem room {fuel : Nat} {b : Batch} (enough : (i::todo).length + ds.length ≤ fuel+1)
    (split : ds.Perm (b.writes ++ b.pending)) :
    (b.new ++ todo).length + b.pending.length ≤ fuel := by
  have len := split.length_eq
  simp only [Batch.new,List.length_append,List.length_reverse,List.length_map,List.length_cons]
    at enough len ⊢
  omega

theorem finish {fuel : Nat} (graph : Wiring p fs back) (work : Work p fs ids todo ds)
    (enough : todo.length + ds.length ≤ fuel) :
    ∃ order, drive p fs back ids ds todo fuel = some order ∧
      Chain p ids order ∧ order.Perm ds := by
  induction fuel generalizing todo ids ds with
  | zero =>
    have nil : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    rw [work.live.finished]
    exact ⟨[],rfl,.nil,.refl _⟩
  | succ fuel ih =>
    cases todo with
    | nil =>
      rw [work.live.finished]
      exact ⟨[],rfl,.nil,.refl _⟩
    | cons i todo =>
      let b := poll p fs back ids ds i
      obtain ⟨scan,next⟩ := transition graph work
      obtain ⟨order,run,chain,seen⟩ := ih next (room enough scan.split)
      refine ⟨b.writes ++ order,?_,append scan.ordered chain,
        (seen.append_left _).trans scan.split.symm⟩
      rw [drive]
      simp only [run]
      rfl

-- Success itself certifies the schedule, without assuming that some
-- other traversal of the producer list had already succeeded.
theorem drive_ok {fuel} (done : drive p fs back ids ds todo fuel = some qs) :
    Chain p ids qs ∧ qs.Perm ds := by
  induction fuel generalizing ids ds todo qs with
  | zero =>
    cases todo <;> simp [drive] at done
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨.nil,.refl _⟩
  | succ fuel ih =>
    cases todo with
    | nil =>
      simp [drive] at done
      obtain ⟨rfl,rfl⟩ := done
      exact ⟨.nil,.refl _⟩
    | cons i todo =>
      rw [drive] at done
      obtain ⟨order,run,eq⟩ := Option.bind_eq_some_iff.mp done
      cases eq
      obtain ⟨chain,perm⟩ := ih run
      have batch := scanned (p:=p) (ids:=ids) (ds:=ds) (readers fs back i)
      exact ⟨append batch.ordered chain,(perm.append_left _).trans batch.split.symm⟩

def run (p : Plan) (fs : Graph) (back : Links) (todo : List Nat) :=
  let ds := producers fs
  let ids := choices p ds
  drive p fs back ids ds todo (todo.length + ds.length)

theorem run_ok (done : run p fs back todo = some qs) :
    schedule p qs = some qs ∧ qs.Perm (producers fs) := by
  obtain ⟨chain,perm⟩ := drive_ok done
  exact ⟨by rw [schedule,choices_perm p perm]; exact chain.accepts,perm⟩

theorem run_iff (graph : Wiring p fs back) (perm : todo.Perm (tickets p fs)) :
    (∃ order, run p fs back todo = some order) ↔ (∃ order, schedule p (producers fs) = some order) := by
  constructor
  · rintro ⟨order,done⟩
    obtain ⟨ready,perm⟩ := run_ok done
    exact reorder ready perm.symm
  · rintro ⟨order,done⟩
    obtain ⟨trace,yes,_⟩ := finish graph (beginWork graph done perm) (Nat.le_refl _)
    exact ⟨trace,yes⟩

-- A scheduled check need not be a producer. An occurrence is available
-- if its wire is polled with every original port already assigned. This
-- follows the same scans as drive without retaining their history.
def available (p : Plan) (fs : Graph) (back : Links) (k : Nat) (f : Factor)
    (ids : List Nat) (ds : List Producer) : List Nat → Nat → Prop
  | [], _ => False
  | _::_, 0 => False
  | i::todo, steps+1 =>
    k ∈ back[i]?.getD [] ∧ (∀ x ∈ f.ports, Known p ids x) ∨
    let b := poll p fs back ids ds i
    available p fs back k f (b.new ++ ids) b.pending (b.new ++ todo) steps

private def Waiting (p : Plan) (ids todo : List Nat) (f : Factor) :=
  (∀ x ∈ f.ports, Known p ids x) → ∃ x ∈ f.ports, x ∈ todo

private theorem waiting {f : Factor} (old : Waiting p ids (i::todo) f)
    (miss : ¬(i ∈ f.ports ∧ ∀ x ∈ f.ports, Known p ids x)) (new : List Nat) :
    Waiting p (new ++ ids) (new ++ todo) f := by
  intro ready
  by_cases recent : ∃ x ∈ f.ports, x ∈ new
  · obtain ⟨x,h,hit⟩ := recent
    exact ⟨x,h,List.mem_append_left _ hit⟩
  have before (x : Nat) (h : x ∈ f.ports) : Known p ids x := by
    have absent : x ∉ new := fun hit => recent ⟨x,h,hit⟩
    simpa [Known,absent] using ready x h
  obtain ⟨x,h,seen⟩ := old before
  have ne : x ≠ i := fun eq => miss ⟨eq ▸ h,before⟩
  exact ⟨x,h,List.mem_append_right _ ((List.mem_cons.mp seen).resolve_left ne)⟩

private theorem eventual {fuel k} {f : Factor} (graph : Wiring p fs back)
    (work : Work p fs ids todo ds) (enough : todo.length + ds.length ≤ fuel)
    (source : fs[k]? = some f) (wait : Waiting p ids todo f) :
    available p fs back k f ids ds todo fuel := by
  induction fuel generalizing ids todo ds with
  | zero =>
    have empty : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    obtain ⟨_,_,h⟩ := wait fun x => fun _ => (work.cover x).resolve_right
      (by simp [work.live.finished])
    contradiction
  | succ fuel ih =>
    cases todo with
    | nil =>
      obtain ⟨_,_,h⟩ := wait fun x => fun _ => (work.cover x).resolve_right
        (by simp [work.live.finished])
      contradiction
    | cons i todo =>
      rw [available]
      by_cases now : i ∈ f.ports ∧ ∀ x ∈ f.ports, Known p ids x
      · exact .inl ⟨graph.reads k f source i now.1,now.2⟩
      obtain ⟨batch,next⟩ := transition graph work
      exact .inr (ih next (room enough batch.split) (waiting wait now _))

theorem all_reads {k} {f : Factor} (graph : Wiring p fs back) (done : run p fs back todo = some qs)
    (perm : todo.Perm (tickets p fs)) (source : fs[k]? = some f) :
    let ds := producers fs
    let ids := choices p ds
    available p fs back k f ids ds todo (todo.length + ds.length) := by
  obtain ⟨order,h⟩ := (run_iff graph perm).mp ⟨qs,done⟩
  apply eventual graph (beginWork graph h perm) (Nat.le_refl _) source
  intro ready
  have somePort : f.ports ≠ [] := by cases f <;> simp [Factor.ports]
  obtain ⟨x,port⟩ := List.exists_mem_of_ne_nil _ somePort
  have inside := graph.ports f (List.mem_of_getElem? source) x port
  exact ⟨x,port,perm.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr inside,decide_eq_true (ready x port)⟩)⟩

theorem replay_checked {pins : Pins} {v seed : Values}
    (graph : Wiring p fs back) (done : run p fs back todo = some qs)
    (checked : Checked p pins v)
    (seeded : ∀ x, Known p (choices p (producers fs)) x → seed x = v x) :
    Producer.replay p.width qs seed = some v := by
  obtain ⟨queue,perm⟩ := run_ok done
  apply replay_ok queue checked graph.scope
  rwa [choices_perm p perm]

-- Running the producer order again through schedule is the identity.
-- Therefore compact tables prepared from the original declaration
-- order retain their shape when replayed in notification order.
open Stored

theorem records {budget} {pins : Pins} {keys : List Nat}
    (checked : valid p w fs back = true) (done : run p fs back todo = some qs)
    (keysFound : scanKeys (cut checked) pins budget = some keys)
    {tables : Fin keys.length → Block p w fs → Table}
    {rows : ∀ k j, Fin (tables k j).count → Values}
    (valid : ∀ k j, Represents (cut checked) (choices p (producers fs)) j (keys.get k) pins
      (tables k j) (rows k j)) :
    Exact (Valid p pins)
      (fun c : (k : Fin keys.length) × Position (tables k) =>
        (rebuild (cut checked) qs (keys.get c.1) pins (tables c.1) c.2).map (record p)) := by
  obtain ⟨queue,perm⟩ := run_ok done
  apply published (scope checked) queue keysFound (rows:=rows)
  rwa [choices_perm p perm]

-- The first addition reads a square produced later in the same scan
-- of wire 1. Its second opportunity comes from wire 2. A successful
-- schedule still has to pass the final strict comparison.
#guard
  let a : Producer := ⟨.add,2,1,0⟩
  let b : Producer := ⟨.mul,1,1,2⟩
  let fs : Graph := [.define a true,.define b true,.less 0 3,.domain 1]
  let p : Plan := ⟨3,[none,none,none,some 5],fs.flatMap Factor.emit⟩
  let back : Links := [[0,2],[0,1,3],[0,1],[2]]
  let d : Cut p 1 := ⟨0,fun _ => 0,fun _ => p.gates,by simp [List.finRange],
    by intro j _ _ _ _; exact .inl (Subsingleton.elim ..)⟩
  let rows := fun s x =>
    (traversePart d 0 [2] (inputs d 0 s [(1,x)]) 64).map fun vs =>
      ((pack [] vs).count,(pack [] vs).data)
  let check := fun order s x =>
    (rebuild d order s [(1,x)] (fun _ => ⟨[],1,[]⟩) (fun _ => 0)).map (record p)
  let first := run p fs back [1,3]
  first == some [b,a] && run p fs back [3,1] == first &&
  run p fs (back.set 1 [3,1,0]) [1,3] == first &&
  (run p fs (back.set 2 [1]) [1,3]).isNone &&
  (drive p fs back [1] [a,b] [1,3] 3).isNone &&
  rows 2 1 == some (1,[]) && rows 6 2 == some (0,[]) &&
  first.bind (fun order => check order 2 1) == some [2,1,1] &&
  (first.bind (fun order => check order 6 2)).isNone

#guard
  let p : Plan := ⟨2,[none,some 3],[]⟩
  run p [] [[],[]] [1,0] == some [] && run ⟨0,[],[]⟩ [] [] [] == some []

#print axioms wiring
#print axioms notified
#print axioms scanned
#print axioms transition
#print axioms finish
#print axioms run_ok
#print axioms run_iff
#print axioms all_reads
#print axioms replay_checked
#print axioms records
end No.Separator.Wake
