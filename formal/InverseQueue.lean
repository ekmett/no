import LiveSecants
import ReaderIndex
import DirectedBounds
import ProbeWork

/- Defining equations use the original incidence stack. A blocked
   inverse waits separately until all ordinary readers have run. -/
namespace No.DirectedBounds.InverseQueue
open Separator (Producer)
open Separator.Incidence (buildIndex posted posted_eq posted_work mem_subscribers)
open AnswerSupport.Live (wake scheduled)

structure Queue where
  known : Std.HashSet Nat
  todo : List Nat
  waiting : List (Nat × Nat)
  late : Bool

def start (eqs : Array Producer) (known : Std.HashSet Nat) : Queue :=
  ⟨known,(List.range eqs.size).reverse,[],false⟩

def listeners (eqs : Array Producer) := posted (buildIndex ports eqs.toList)

def Single (seen : Std.HashSet Nat) (e : Producer) (k : Nat) :=
  k ∈ ports e ∧ ∀ i ∈ ports e, i = k ∨ i ∈ seen

-- A still-unassigned target is the only possible cause of a wake.
-- The same position therefore cannot be parked twice.
structure Valid (eqs : Array Producer) (s : Queue) : Prop where
  ready : s.todo.Nodup
  pending : (s.waiting.map Prod.fst).Nodup
  registered : ∀ j k, (j,k) ∈ s.waiting →
    (∃ e, eqs[j]? = some e ∧ Single s.known e k) ∧ (j ∈ s.todo → k ∈ s.known)

theorem initial (eqs known) : Valid eqs (start eqs known) :=
  ⟨(List.reverse_perm _).nodup_iff.mpr List.nodup_range,.nil,by simp [start]⟩

variable {s u v : Queue} {eqs : Array Producer} {j k : Nat}

theorem Valid.capacity (good : Valid eqs s) : s.waiting.length ≤ eqs.size := by
  have all : s.waiting.map Prod.fst ⊆ List.range eqs.size := by
    intro j hit
    obtain ⟨⟨p,x⟩,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨e,read,_⟩ := (good.registered _ _ mem).1
    exact List.mem_range.mpr (Array.getElem?_eq_some_iff.mp read).choose
  simpa using RunProfiles.size_le good.pending all

def reserve (eqs : Array Producer) (s : Queue) :=
  s.todo.length + (if s.late then s.waiting.length else eqs.size)

-- Drop stale targets without consuming a visit or asking for a
-- minimum. The first surviving target starts the late phase.
def take (s : Queue) : Option (Nat × Queue) :=
  match s.todo with
  | j::js => some (j,{s with todo := js})
  | [] => match s.waiting.dropWhile (fun p => s.known.contains p.2) with
    | [] => none
    | (j,_)::xs => some (j,{s with late := true, waiting := xs})

theorem priority (head : s.todo = j::js) :
    take s = some (j,{s with todo := js}) := by simp [take,head]

private theorem skipped (xs : List (Nat × Nat)) :
    xs.dropWhile (fun p => s.known.contains p.2) = [] ↔ ∀ p ∈ xs, p.2 ∈ s.known := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    cases h : s.known.contains p.2 <;> simp [List.dropWhile,h,ih,←Std.HashSet.contains_iff_mem]

theorem quiet : take s = none ↔ s.todo = [] ∧ ∀ p ∈ s.waiting, p.2 ∈ s.known := by
  rw [←skipped]
  cases head : s.todo with
  | cons => simp [take,head]
  | nil =>
    cases waiting : s.waiting.dropWhile (fun p => s.known.contains p.2) <;>
      simp [take,head,waiting]

theorem resumed (idle : s.todo = []) (hit : take s = some (j,u)) :
    u.late = true ∧ ∃ stale k, s.waiting = stale ++ (j,k)::u.waiting ∧
      (∀ p ∈ stale, p.2 ∈ s.known) ∧ k ∉ s.known := by
  let done := fun p : Nat × Nat => s.known.contains p.2
  have split := List.takeWhile_append_dropWhile (l:=s.waiting) (p:=done)
  have fresh := List.head?_dropWhile_not done s.waiting
  unfold take at hit
  rw [idle] at hit
  cases h : s.waiting.dropWhile done with
  | nil => simp [show s.waiting.dropWhile (fun p => s.known.contains p.2) = [] from h] at hit
  | cons p rest =>
    obtain ⟨i,k⟩ := p
    change (match s.waiting.dropWhile done with
      | [] => none
      | (pos,_)::tail => some (pos,{s with todo := [], waiting := tail, late := true})) = _ at hit
    rw [h] at hit split fresh
    cases hit
    refine ⟨rfl,s.waiting.takeWhile done,k,split.symm,?_,?_⟩
    · intro p mem
      have prior := List.all_eq_true.mp (List.all_takeWhile (p:=done)) p mem
      simpa [done] using prior
    · simpa [done,←Std.HashSet.contains_iff_mem] using fresh

structure Picked (eqs : Array Producer) (s : Queue) (j : Nat) (u : Queue) : Prop where
  valid : Valid eqs u
  same : u.known = s.known
  paid : reserve eqs u + 1 ≤ reserve eqs s
  first : u.late = false → j ∈ s.todo ∧ j ∉ u.todo ∧ u.waiting = s.waiting

theorem picked (good : Valid eqs s) (hit : take s = some (j,u)) :
    Picked eqs s j u := by
  unfold take at hit
  cases top : s.todo with
  | cons p ps =>
    rw [top] at hit
    cases hit
    have nd := List.nodup_cons.mp (top ▸ good.ready : (j::ps).Nodup)
    refine ⟨⟨nd.2,good.pending,?_⟩,rfl,?_,?_⟩
    · intro i a h
      obtain ⟨edge,present⟩ := good.registered _ _ h
      exact ⟨edge,fun later => present (by rw [top]; exact List.mem_cons_of_mem _ later)⟩
    · simp [reserve,top]; omega
    · exact fun _ => ⟨by simp [top],nd.1,rfl⟩
  | nil =>
    rw [top] at hit
    have sub := List.dropWhile_sublist (p := fun p : Nat × Nat => s.known.contains p.2)
      (l := s.waiting)
    cases live : s.waiting.dropWhile (fun p => s.known.contains p.2) with
    | nil => simp [live] at hit
    | cons p tail =>
      rcases p with ⟨i,a⟩
      simp only [live] at hit
      cases hit
      rw [live] at sub
      have len := sub.length_le
      rw [List.length_cons] at len
      refine ⟨⟨.nil,List.nodup_cons.mp ((sub.map _).nodup good.pending) |>.2,?_⟩,rfl,?_,by simp⟩
      · intro k d h
        exact ⟨(good.registered _ _ (sub.subset (List.mem_cons_of_mem _ h))).1,by simp⟩
      · have := good.capacity
        simp [reserve,top]; split <;> omega

-- Posting an inverse leaves the ordinary stack untouched. Since
-- the popped position was pending, any older such record would
-- already have its sole missing operand.
theorem park (good : Valid eqs s) (pick : Picked eqs s j u) (early : u.late = false)
    (fresh : k ∉ u.known) {e} (pos : eqs[j]? = some e) (alone : Single u.known e k) :
    Valid eqs {u with waiting := (j,k)::u.waiting} := by
  obtain ⟨was,cleared,old⟩ := pick.first early
  refine ⟨pick.valid.ready,List.nodup_cons.mpr ⟨?_,pick.valid.pending⟩,?_⟩
  · intro repeated
    obtain ⟨⟨i,d⟩,mem,eq⟩ := List.mem_map.mp repeated
    change i = j at eq
    subst i
    rw [old] at mem
    obtain ⟨⟨f,read,_,all⟩,posted⟩ := good.registered _ _ mem
    cases Option.some.inj (read.symm.trans pos)
    rw [pick.same] at fresh
    cases (all _ alone.1).resolve_right fresh
    exact fresh (posted was)
  · intro i d mem
    rcases List.mem_cons.mp mem with h|h
    · cases h
      exact ⟨⟨_,pos,alone⟩,fun h => (cleared h).elim⟩
    · exact pick.valid.registered _ _ h

def assign (eqs : Array Producer) (s : Queue) (k : Nat) : Queue :=
  {s with known := s.known.insert k, todo := wake (listeners eqs) s.todo [k]}

theorem assigned (good : Valid eqs s) (fresh : k ∉ s.known) :
    Valid eqs (assign eqs s k) ∧
      reserve eqs (assign eqs s k) ≤ reserve eqs s + (listeners eqs k).length := by
  obtain ⟨unique,here⟩ := scheduled good.ready (listeners eqs) [k]
  simp only [List.mem_singleton,exists_eq_left] at here
  refine ⟨⟨unique,good.pending,?_⟩,?_⟩
  · intro i d mem
    obtain ⟨⟨e,read,port,alone⟩,prior⟩ := good.registered _ _ mem
    refine ⟨⟨e,read,port,?_⟩,?_⟩
    · intro a h
      exact (alone _ h).imp_right fun seen => by simp [assign,seen]
    · intro live
      rcases (here i).mp live with first|second
      · simp [assign,prior first]
      · rw [listeners,posted_eq,mem_subscribers] at second
        obtain ⟨f,found,touch⟩ := second
        rw [Array.getElem?_toList,read] at found
        cases Option.some.inj found
        cases (alone _ touch).resolve_right fresh
        simp [assign]
  · have length := RunProfiles.size_le unique
      (show wake (listeners eqs) s.todo [k] ⊆ s.todo ++ listeners eqs k from
        fun _ h => List.mem_append.mpr ((here _).mp h))
    simp only [List.length_append] at length
    simp only [reserve,assign]
    omega

inductive Action where
  | skip
  | defer (target : Nat)
  | write (target : Nat)
  deriving Repr, DecidableEq

def Action.wire : Action → Option Nat
  | .write i => some i
  | _ => none

def posts (eqs : Array Producer) (i : Nat) := (listeners eqs i).length

-- Resolve one already selected visit. Only an ordinary-phase
-- inverse with a unique missing slot may reserve a later visit.
def act (eqs : Array Producer) (s : Queue) (j : Nat) : Action → Option Queue
  | .skip => some s
  | .write i => if i ∈ s.known then none else some (assign eqs s i)
  | .defer i => do
    let e ← eqs[j]?
    guard (s.late = false ∧ i ∉ s.known ∧ i ∈ ports e ∧
      (ports e).all (fun x => x == i || s.known.contains x))
    return {s with waiting := (j,i)::s.waiting}

variable {a : Action}

private theorem applied (good : Valid eqs s) (pick : Picked eqs s j u)
    (result : act eqs u j a = some v) :
    Valid eqs v ∧
    (∀ k, k ∈ s.known → k ∈ v.known) ∧
    (∀ k, a.wire = some k → k ∉ s.known ∧ k ∈ v.known) ∧
    reserve eqs v + 1 ≤ reserve eqs s + (a.wire.map (posts eqs)).getD 0 := by
  have paid := pick.paid
  cases a with
  | skip =>
    cases result
    exact ⟨pick.valid,fun _ h => by rwa [pick.same],by simp [Action.wire],paid⟩
  | write i =>
    simp only [act] at result
    split at result <;> try contradiction
    next fresh =>
      cases result
      obtain ⟨valid,bound⟩ := assigned pick.valid fresh
      refine ⟨valid,fun _ h => by simp [assign,pick.same,h],?_,?_⟩
      · intro k hit
        cases hit
        exact ⟨by rwa [←pick.same],by simp [assign]⟩
      · simp [Action.wire,posts]; omega
  | defer i =>
    simp [act,guard,Option.bind_eq_some_iff] at result
    obtain ⟨e,pos,⟨early,fresh,here,inputs⟩,rfl⟩ := result
    have single : Single u.known e i := by
      refine ⟨here,fun x mem => ?_⟩
      by_cases h : x = i
      · exact .inl h
      · exact .inr (inputs x mem h)
    refine ⟨park good pick early fresh pos single,
      fun _ h => by simp [pick.same,h],by simp [Action.wire],?_⟩
    simpa [reserve,early,Action.wire] using paid

inductive Visits (eqs : Array Producer) : Queue → List Action → Queue → Prop where
  | nil {s} : Visits eqs s [] s
  | cons {s u v w j a rest} : take s = some (j,u) → act eqs u j a = some v →
      Visits eqs v rest w → Visits eqs s (a::rest) w

variable {events : List Action}

private theorem accounted (good : Valid eqs s) (run : Visits eqs s events u) :
    Valid eqs u ∧
    (∀ i ∈ events.filterMap Action.wire, i ∉ s.known) ∧
    (events.filterMap Action.wire).Nodup ∧
    events.length + reserve eqs u ≤
      reserve eqs s + ((events.filterMap Action.wire).map (posts eqs)).sum := by
  induction run with
  | nil => simp [good]
  | @cons s u v w j a rest next apply _ ih =>
    obtain ⟨ready,mono,new,first⟩ := applied good (picked good next) apply
    obtain ⟨valid,prior,unique,more⟩ := ih ready
    have later : ∀ i ∈ rest.filterMap Action.wire, i ∉ s.known :=
      fun i hit old => prior _ hit (mono _ old)
    cases hit : a.wire with
    | none =>
      simp only [List.filterMap_cons,hit,List.length_cons] at first ⊢
      refine ⟨valid,later,unique,?_⟩
      simp at first
      omega
    | some i =>
      have absent : i ∉ rest.filterMap Action.wire :=
        fun mem => prior _ mem (new i hit).2
      simp only [List.filterMap_cons,hit,List.length_cons] at first ⊢
      refine ⟨valid,List.forall_mem_cons.mpr ⟨(new i hit).1,later⟩,
        List.nodup_cons.mpr ⟨absent,unique⟩,?_⟩
      simp at first
      simp only [List.map_cons,List.sum_cons]
      omega

-- One initial visit and one late visit per original position, plus
-- at most one fresh wake for each of the three port occurrences.
theorem visits {known} (run : Visits eqs (start eqs known) events u) :
    events.length + reserve eqs u ≤ 5*eqs.size := by
  obtain ⟨_,_,fresh,limit⟩ := accounted (initial ..) run
  have posted := posted_work ports eqs.toList fresh
  have slots (xs : List Producer) : (xs.map fun e => (ports e).length).sum = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      rw [List.map_cons,List.sum_cons,ih]
      simp [ports]; omega
  rw [slots,Array.length_toList] at posted
  change ((events.filterMap Action.wire).map (posts eqs)).sum ≤ _ at posted
  simp [reserve,start] at limit
  unfold reserve
  omega

-- The bound can be used directly as fuel. Reaching the last
-- possible visit leaves no unfinished job.
theorem drained {known} (run : Visits eqs (start eqs known) events u)
    (full : events.length = 5*eqs.size) : take u = none := by
  cases hit : take u with
  | none => rfl
  | some next =>
    obtain ⟨j,q⟩ := next
    have valid := (accounted (initial ..) run).1
    have := (picked valid hit).paid
    have := visits run
    omega

#print axioms drained
#print axioms resumed
#print axioms quiet
#print axioms assigned
#print axioms visits
end No.DirectedBounds.InverseQueue
