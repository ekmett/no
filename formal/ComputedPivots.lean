import AffinePivots
import SourceComponents

/- From the parsed signed application to independent affine classes.
   A source slot always retains its origin. Only free origins receive
   a rank digit or a derived value. Display re-inserts every pin and
   every alias, including those in the private input suffix. -/
namespace No.ComputedPivots
open SignedText AffineView
open AffineView.Projection
open AnswerSupport (Fact)
open Rectangle (Key Box display)

def ids (d : Application) :=
  (d.args.toList.filter fun a => a.value.isNone).map Arg.origin

theorem free_iff {d : Application} {i} :
    i ∈ ids d ↔ ∃ a ∈ d.args, a.value = none ∧ a.origin = i := by
  simp [ids,List.mem_map,List.mem_filter,and_assoc]

def row (d : Application) (w : Assignment) := (display d.args.toList w).toArray

def spine (d : Application) := d.args.toList.take d.arity

theorem shown (d w) : (d.shown (row d w)).toList = display (spine d) w := by
  simp [row,spine,Application.shown,display,List.extract]

private theorem at_slot {d : Application} {i : Nat} {a} (hit : d.args[i]? = some a)
    (w : Assignment) :
    (row d w)[i]? = some (a.value.getD (w a.origin)) := by
  simp [row,display,hit]

private theorem read_free {d : Application} (scope : d.query.Scoped) (w : Assignment)
    {i : Nat} (live : i ∈ ids d) : (row d w)[i]?.getD 0 = w i := by
  obtain ⟨a,h,free,rfl⟩ := free_iff.mp live
  obtain ⟨b,hit,id,pin⟩ := scope.origin a h
  simp [at_slot (d := d) hit,id,pin,free]

private theorem restore {d : Application} {a} (stmt : Statement d.query a) :
    row d (fun i => a[i]?.getD 0) = a := by
  have size : d.args.size = a.size := stmt.1
  apply Array.ext (by simp [row,display,size])
  intro i _ hi
  have inside : i < d.args.size := by omega
  have mem : (d.args[i],a[i]) ∈ d.args.zip a :=
    Array.mem_of_getElem (i := i) (h := by simp; omega) Array.getElem_zip
  obtain ⟨_,alias,pin⟩ := stmt.2.1 _ mem
  dsimp only at alias pin
  rcases pin with free | fixed <;> simp [row,display, *]

-- A natural occurrence constrains its actual origin regardless of
-- whether that origin first appeared in a visible or a hidden field.
private def lower (a : Arg) : List Fact :=
  if a.natural && a.value.isNone then [.limit a.origin ⟨some 0,none,[]⟩] else []

def natural (d : Application) := d.args.toList.flatMap lower

private theorem natural_iff {d : Application} {w : Assignment} :
    (∀ e ∈ natural d, e.holds w) ↔
      ∀ a ∈ d.args, a.natural = true → a.value = none → 0 ≤ w a.origin := by
  simp only [natural,List.mem_flatMap,Array.mem_toList_iff,lower]
  constructor
  · intro ok a h nat free
    have := ok (.limit a.origin ⟨some 0,none,[]⟩) ⟨a,h,by simp [nat,free]⟩
    simpa [Fact.holds,Domain.allows] using this
  · rintro ok e ⟨a,h,he⟩
    split at he
    · next g =>
      simp at g he
      subst e
      simpa [Fact.holds,Domain.allows] using ok a h g.1 g.2
    · contradiction

def pins (d : Application) :=
  d.args.all fun a => !a.natural || a.value.all fun n => decide (0 ≤ n)

private theorem signs {d : Application} {a} (stmt : Statement d.query a) :
    ∀ e ∈ natural d, e.holds (fun i => a[i]?.getD 0) := by
  apply natural_iff.mpr
  intro arg h nat _
  obtain ⟨i,hi,hg⟩ := Array.mem_iff_getElem.mp h
  have hj : i < a.size := stmt.1 ▸ hi
  subst arg
  have mem : (d.args[i],a[i]) ∈ d.args.zip a :=
    Array.mem_of_getElem (i := i) (h := by simp; omega) Array.getElem_zip
  obtain ⟨ok,hit,_⟩ := stmt.2.1 _ mem
  simpa [show a[d.args[i].origin]? = some a[i] from hit] using ok nat

private theorem bindings {d : Application} {w : Assignment} (scope : d.query.Scoped)
    (fixed : pins d) (nat : ∀ e ∈ natural d, e.holds w) : Bindings d.args (row d w) := by
  rintro ⟨a,z⟩ mem
  obtain ⟨i,hi⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨slot,hz⟩ := Array.getElem?_zip_eq_some.mp hi
  rw [at_slot slot] at hz
  dsimp only at slot hz ⊢
  cases hz
  have h := Array.mem_of_getElem? slot
  obtain ⟨b,hit,id,pin⟩ := scope.origin a h
  refine ⟨?_,by simp [at_slot (d := d) hit,id,pin],by cases val : a.value <;> simp⟩
  intro n
  cases val : a.value with
  | none => simpa [val] using natural_iff.mp nat a h n val
  | some z =>
    have ok := Array.all_eq_true_iff_forall_mem.mp fixed a h
    simpa [n,val] using ok

-- The checked indices include all ports of every link and restriction.
-- No implicit origin or omitted literal creates a new variable.
def fields : Fact → List Nat
  | .link e => [e.x,e.y]
  | .limit i _ => [i]

def steps (fs : List Fact) : List Step :=
  fs.filterMap fun
    | .link e => some (e,false)
    | _ => none

def domain (i : Nat) : List Fact → Domain
  | [] => .unrestricted
  | .limit j d :: fs => if i = j then d.intersect (domain i fs) else domain i fs
  | .link _ :: fs => domain i fs

def Checked (d : Application) (fs : List Fact) :=
  ∀ e ∈ fs, ∀ i ∈ fields e, i ∈ ids d

private theorem covers {d fs} (ok : Checked d fs) : Covers (ids d) (steps fs) := by
  intro p hp
  obtain ⟨e,h,he⟩ := List.mem_filterMap.mp hp
  have atPort := ok e h
  cases e <;> simp [fields] at he atPort
  subst p
  exact atPort

private theorem facts_iff {d fs} (ok : Checked d fs) (w : Assignment) :
    AffinePivots.Satisfies (steps fs) (ids d) (fun i => domain i fs) w ↔
    ∀ e ∈ fs, e.holds w := by
  unfold AffinePivots.Satisfies
  induction fs with
  | nil => simp [steps,domain]
  | cons e fs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [List.forall_mem_cons,← ih tail]
    cases e with
    | link e =>
      simp [steps,domain,Fact.holds,and_assoc]
    | limit j dom =>
      have h : j ∈ ids d := head j (by simp [fields])
      have holds : (∀ i ∈ ids d, (domain i (.limit j dom :: fs)).allows (w i)) ↔
          dom.allows (w j) ∧ ∀ i ∈ ids d, (domain i fs).allows (w i) := by
        have atSlot (i : Nat) : (domain i (.limit j dom :: fs)).allows (w i) ↔
            (i = j → dom.allows (w j)) ∧ (domain i fs).allows (w i) := by
          by_cases h : i = j <;> simp [domain,h,Domain.intersect_iff]
        simp only [atSlot]
        exact ⟨fun p => ⟨(p j h).1 rfl,fun i m => (p i m).2⟩,
          fun p i m => ⟨fun _ => p.1,p.2 i m⟩⟩
      rw [holds]
      simp [steps,Fact.holds,and_left_comm]

private theorem valid_row {d fs w} (scope : d.query.Scoped)
    (fixed : pins d) (raw : AnswerSupport.affineFacts d.query = some fs)
    (ok : Checked d (natural d ++ fs))
    (valid : AffinePivots.Satisfies (steps (natural d ++ fs)) (ids d)
      (fun i => domain i (natural d ++ fs)) w) : Statement d.query (row d w) := by
  obtain ⟨nat,rest⟩ := List.forall_mem_append.mp ((facts_iff ok w).mp valid)
  have size : d.query.args.size = (row d w).size := by simp [Application.query,row,display]
  have bound := bindings scope fixed nat
  refine ⟨size,bound,(AnswerSupport.affineFacts_iff size bound raw).mp ?_⟩
  intro e h
  have live := ok e (List.mem_append_right _ h)
  have hw := rest e h
  cases e with
  | link e =>
    simp only [Fact.holds,AffineView.Equation.holds,
      read_free scope w (live e.x (by simp [fields])),
      read_free scope w (live e.y (by simp [fields]))]
    exact hw
  | limit i lim =>
    simp only [Fact.holds,read_free scope w (live i (by simp [fields]))]
    exact hw

-- Complete in the original coordinates, including the hidden suffix.
theorem realizes_iff {src all d fs a} (parsed : Application.parse src all = some d)
    (fixed : pins d) (raw : AnswerSupport.affineFacts d.query = some fs)
    (ok : Checked d (natural d ++ fs)) :
    d.Realizes a ↔ ∃ w, AffinePivots.Satisfies (steps (natural d ++ fs)) (ids d)
      (fun i => domain i (natural d ++ fs)) w ∧ row d w = a := by
  rw [← Application.realizes_iff parsed]
  constructor
  · intro stmt
    refine ⟨_,(facts_iff ok _).mpr ?_,restore stmt⟩
    exact List.forall_mem_append.mpr ⟨signs stmt,
      (AnswerSupport.affineFacts_iff stmt.1 stmt.2.1 raw).mpr stmt.2.2⟩
  · rintro ⟨w,valid,rfl⟩
    exact valid_row (Application.wellScoped (Application.legal parsed).2) fixed raw ok valid

-- Fail closed if any origin is untracked, a private coordinate
-- has no public pivot, or a root window lacks an endpoint.
def compile (d : Application) : Option (Forest × Box) := do
  guard (pins d)
  let fs ← AnswerSupport.affineFacts d.query
  let es := natural d ++ fs
  guard (∀ e ∈ es, ∀ i ∈ fields e, i ∈ ids d)
  let s := build (steps es)
  let t ← Projection.project false s (ids d) (fun i => domain i es)
  let roots := (Rectangle.pivots s.forest.root [] (spine d)).map s.forest.root
  guard (∀ i ∈ ids d, s.forest.root i ∈ roots)
  return (s.forest,← AffinePivots.axes s.forest t (spine d))

theorem compiled {src all d f box} (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) :
    ∃ es t, f = (build (steps es)).forest ∧ Covers (ids d) (steps es) ∧
      Projection.project false (build (steps es)) (ids d) (fun i => domain i es) = some t ∧
      AffinePivots.Visible f (spine d) (ids d) ∧ AffinePivots.axes f t (spine d) = some box ∧
      ∀ a, d.Realizes a ↔ ∃ w,
        AffinePivots.Satisfies (steps es) (ids d) (fun i => domain i es) w ∧ row d w = a := by
  simp [compile,guard,Option.bind_eq_some_iff,-List.mem_append,-List.mem_map] at built
  obtain ⟨fixed,fs,hit,live,t,projected,visible,bounded,eq⟩ := built
  subst f
  exact ⟨_,t,rfl,covers live,projected,visible,bounded,fun _ => realizes_iff parsed fixed hit live⟩

-- Charge comparison operands to their original representative. Fixed
-- columns and ground tests go to a common fallback. They introduce
-- neither a new axis nor a new source variable.
open AnswerSupport.Components (Partition Independent ports keys)

def partition (d : Application) (f : Forest) : Partition :=
  let fallback := f.root ((ids d).headD 0)
  ⟨fun i => match d.args[i]? with
    | some a => if a.value.isNone then f.root a.origin else fallback
    | none => fallback,
   fun t => f.root ((ports d.query t).headD ((ids d).headD 0))⟩

def separate (d : Application) (f : Forest) : Bool :=
  let p := partition d f
  let ks := keys d.query p
  d.query.atoms.all fun t =>
    ks.contains (p.tag t) && (ports d.query t).all fun i => p.owner i == p.tag t

theorem owner (d : Application) (f : Forest) :
    ∀ (i : Nat) a, d.args[i]? = some a → a.value = none →
      (partition d f).owner i = f.root a.origin := by
  intro i a hit free
  simp [partition,hit,free]

theorem independent {src all d f} (parsed : Application.parse src all = some d)
    (checked : separate d f) : Independent d.query (partition d f) := by
  have scope := Application.wellScoped (Application.legal parsed).2
  simp only [separate,Array.all_eq_true_iff_forall_mem,Bool.and_eq_true,
    List.contains_iff_mem,List.all_eq_true,beq_iff_eq] at checked
  refine ⟨?_,fun ht hi => (checked _ ht).2 _ hi,fun _ ht => (checked _ ht).1⟩
  intro i a hit
  obtain ⟨b,h,id,pin⟩ := scope.origin a (Array.mem_of_getElem? hit)
  change d.args[i]? = some a at hit
  change d.args[a.origin]? = some b at h
  simp [partition,hit,h,pin,id]

theorem represented {src all d f box} (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (vs) (ok : d.Realizes vs) :
    ∃ r, (display d.query.args.toList (f.lift r)).toArray = vs := by
  obtain ⟨es,t,rfl,cover,_,_,_,valid⟩ := compiled parsed built
  obtain ⟨w,hw,rfl⟩ := (valid _).mp ok
  obtain ⟨_,r,_,_,rfl⟩ := (reconstruct cover _ _).mp hw
  exact ⟨r,rfl⟩

theorem canonical {src all d f box} (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) {table : List Key}
    (sorted : table.Pairwise (· < ·)) (exact : ∀ k, k ∈ table ↔
      ∃ a, d.Realizes a ∧ (d.shown a).toList = k) :
    table.length = Rectangle.width box ∧
      ∀ i, AffinePivots.select f (spine d) box i = table[i]? := by
  obtain ⟨es,t,rfl,cover,proj,vis,axes,ok⟩ := compiled parsed built
  apply AffinePivots.canonical cover proj vis axes sorted
  intro k
  rw [exact]
  constructor
  · rintro ⟨a,real,rfl⟩
    obtain ⟨w,valid,rfl⟩ := (ok a).mp real
    exact ⟨w,valid,(shown d w).symm⟩
  · rintro ⟨w,valid,rfl⟩
    exact ⟨_,(ok _).mpr ⟨w,valid,rfl⟩,shown d w⟩

-- Binding the free origins fixes every source slot, including literals
-- and repeated occurrences in the private input list.
private theorem same_row {d : Application} {v w} (same : (ids d).map v = (ids d).map w) :
    row d v = row d w := by
  unfold row display
  apply congrArg List.toArray
  apply List.map_congr_left
  intro a h
  cases pin : a.value with
  | some _ => rfl
  | none =>
    exact List.map_inj_left.mp same _ (free_iff.mpr ⟨a,Array.mem_toList_iff.mp h,pin,rfl⟩)

def recover (d : Application) (f : Forest) (box : Box) (k : Key) : Option (Array Int) := do
  let i ← AffinePivots.rank f (spine d) box k
  return row d (← AffinePivots.issue f (spine d) box i)

theorem recover_iff {src all d f box} (parsed : Application.parse src all = some d)
    (built : compile d = some (f,box)) (k a) :
    recover d f box k = some a ↔ d.Realizes a ∧ (d.shown a).toList = k := by
  obtain ⟨es,t,rfl,cover,proj,vis,axes,ok⟩ := compiled parsed built
  simp [recover,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨i,pos,w,hit,rfl⟩
    have inside := hit
    rw [AffinePivots.issue,Rectangle.select_eq (AffinePivots.axes_ok axes).1] at inside
    obtain ⟨_,atIndex,_⟩ := Option.map_eq_some_iff.mp inside
    have bound := (List.getElem?_eq_some_iff.mp atIndex).choose
    rw [Rectangle.length] at bound
    obtain ⟨u,read,valid⟩ := (AffinePivots.issue_ok cover proj vis axes i).mp bound
    cases read.symm.trans hit
    have key := (AffinePivots.rank_iff axes _ _).mp pos
    rw [AffinePivots.select,hit,Option.map_some,Option.some.injEq] at key
    exact ⟨(ok _).mpr ⟨_,valid,rfl⟩,(shown _ _).trans key⟩
  · rintro ⟨real,rfl⟩
    obtain ⟨w,valid,rfl⟩ := (ok a).mp real
    rw [shown]
    obtain ⟨i,pos⟩ := AffinePivots.solution_rank cover proj vis axes valid
    obtain ⟨v,hit,eq⟩ := Option.map_eq_some_iff.mp
      (AffinePivots.witness cover vis axes valid pos)
    exact ⟨i,pos,v,hit,same_row eq⟩

-- Two interleaved classes. Roots a and b determine four hidden inputs
-- in source order. Excluding d = 3 removes b = 7 before ranking.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> int -> int -> type = a b c d => " ++
    "lt -6 a & lt a 6 & lt -7 b & lt b 13 & not (ne (int_add a c) 9) & " ++
    "not (ne (sub b d) 4) & ne d 3. " ++
    "%query all p (sub 1 X) (int_add Y 2) (int_add U 3) (sub 2 V).") true | return false
  let some (f,box) := compile d | return false
  return separate d f && !separate d start && Rectangle.width box == 198 &&
    AffinePivots.select f (spine d) box 103 == some [0,8,9,4] &&
    recover d f box [0,8,9,4] == some #[0,8,9,4,1,6,6,-2] &&
    (recover d f box [0,7,9,3]).isNone && (recover d f box [0,8,8,4]).isNone

-- The direct natural and its widened copy share an origin. The hidden
-- occurrence of X in arithmetic must return to it too. The literal pin
-- discharges a ground guard without occupying a digit.
#guard Id.run do
  let some d := Application.parse ("q : nat -> int -> int -> int -> int -> type = a b c d e => " ++
    "lt a 3 & lt -1 d & lt d 2 & lt e 4. " ++
    "%query q X (of_nat X) (int_add (of_nat X) 1) (sub 4 Y) 3.") | return false
  let some (f,box) := compile d | return false
  return separate d f && Rectangle.width box == 6 &&
    recover d f box [2,2,3,1,3] == some #[2,2,3,1,3,2,3] &&
    (recover d f box [2,1,3,1,3]).isNone && (recover d f box [2,2,3,1,4]).isNone

-- A three-way equation can identify many private completions. An
-- unresolved atom can never be dropped to manufacture a unique inverse.
#guard Id.run do
  let some d := Application.parse
    "p : nat -> type = z => lt z 8. %query p (add X Y)." | return false
  return (compile d).isNone

#print axioms realizes_iff
#print axioms compiled
#print axioms independent
#print axioms represented
#print axioms canonical
#print axioms recover_iff

end No.ComputedPivots
