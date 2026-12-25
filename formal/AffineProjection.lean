import AffineView

/- The affine projection works with explicit facts only. Keep one
   entry per representative even if no coordinate contributes a bound.
   Exclusions retain their multiplicity and the order of the scan. -/
namespace No.AffineView

def Domain.unrestricted : Domain := ⟨none,none,[]⟩

def Domain.constrains (d : Domain) :=
  d.low.isSome || d.high.isSome || !d.excluded.isEmpty

def Domain.intersect (l r : Domain) : Domain :=
  ⟨Option.merge max l.low r.low, Option.merge min l.high r.high,
    l.excluded ++ r.excluded⟩

private theorem skipped {d : Domain} (h : d.constrains = false) : d = .unrestricted := by
  obtain ⟨l,u,xs⟩ := d
  cases l <;> cases u <;> cases xs <;> first | rfl | contradiction

@[simp] theorem Domain.full (x : Int) : unrestricted.allows x := by
  simp [unrestricted,allows]

@[simp] theorem Domain.no_change (d : Domain) : d.intersect .unrestricted = d := by
  obtain ⟨l,u,xs⟩ := d
  cases l <;> cases u <;> simp [intersect,unrestricted,Option.merge]

@[simp] theorem Domain.no_image (v : View) :
    unrestricted.pull v = unrestricted := by
  cases h : v.reflected <;> simp [unrestricted,pull,h]

theorem Domain.intersect_iff (l r : Domain) (x : Int) :
    (l.intersect r).allows x ↔ l.allows x ∧ r.allows x := by
  have low : (∀ a ∈ Option.merge max l.low r.low, a ≤ x) ↔
      (∀ a ∈ l.low, a ≤ x) ∧ ∀ a ∈ r.low, a ≤ x := by
    cases l.low <;> cases r.low <;> simp [Option.merge] <;> omega
  have high : (∀ a ∈ Option.merge min l.high r.high, x ≤ a) ↔
      (∀ a ∈ l.high, x ≤ a) ∧ ∀ a ∈ r.high, x ≤ a := by
    cases l.high <;> cases r.high <;> simp [Option.merge] <;> omega
  simp only [intersect,allows,low,high,List.mem_append,not_or]
  grind

def Domain.image (d : Domain) (v : View) := d.pull v.inverse

theorem Domain.image_iff (d : Domain) (v : View) (x : Int) :
    (d.image v).allows x ↔ d.allows (v.inverse.eval x) := Domain.transport ..

namespace Projection
abbrev Table := Nat → Option Domain

def read (t : Table) (k : Nat) := (t k).getD Domain.unrestricted

def narrow (t : Table) (k : Nat) (d : Domain) : Table :=
  fun j => if j = k then some ((read t k).intersect d) else t j

-- The dense scan is the reference implementation. A free non-root
-- contributes nothing. A free root still needs a key for later pins.
def visit (dense : Bool) (f : Forest) (d : Nat → Domain) (t : Table) (i : Nat) : Table :=
  if dense || (d i).constrains then
    narrow t (f.root i) ((d i).pull (f.view i))
  else if f.root i = i then narrow t i .unrestricted else t

def collect (dense : Bool) (f : Forest) (d : Nat → Domain) (ids : List Nat) : Table :=
  ids.foldl (visit dense f d) fun _ => none

private theorem read_narrow (t k d j) :
    read (narrow t k d) j = if j = k then (read t j).intersect d else read t j := by
  by_cases e : j = k <;> simp [read,narrow,e]

private theorem read_visit (dense f d t i j) :
    read (visit dense f d t i) j =
      if j = f.root i then (read t j).intersect ((d i).pull (f.view i)) else read t j := by
  unfold visit
  split
  · exact read_narrow ..
  next miss =>
    have free := skipped (d:=d i) (by cases dense <;> simp_all)
    split <;> simp [read_narrow,free]

private theorem contents (f d ids) {left right : Table} (same : read left = read right) :
    read (List.foldl (visit false f d) left ids) =
      read (List.foldl (visit true f d) right ids) := by
  induction ids generalizing left right with
  | nil => exact same
  | cons i ids ih =>
    apply ih
    funext j
    rw [read_visit,read_visit,same]

private theorem keys (dense f d ids t k) :
    (List.foldl (visit dense f d) t ids k).isSome ↔
      (t k).isSome ∨ ∃ i ∈ ids, f.root i = k ∧
        (dense = true ∨ (d i).constrains = true ∨ f.root i = i) := by
  induction ids generalizing t with
  | nil => simp
  | cons i ids ih =>
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    suffices h : (visit dense f d t i k).isSome ↔
        (t k).isSome ∨ f.root i = k ∧
          (dense = true ∨ (d i).constrains = true ∨ f.root i = i) by
      rw [h,or_assoc]
    simp only [visit,Bool.or_eq_true]
    split
    · unfold narrow; split <;> simp <;> grind
    · split
      · unfold narrow; split <;> simp <;> grind
      · grind

def Stable (f : Forest) (ids : List Nat) :=
  ∀ i ∈ ids, f.root i ∈ ids ∧ f.root (f.root i) = f.root i ∧ f.view (f.root i) = ⟨false,0⟩

theorem representative {f ids} (stable : Stable f ids) (dense d k) :
    (collect dense f d ids k).isSome ↔ k ∈ ids ∧ f.root k = k := by
  simp only [collect,keys,Option.isSome_none,Bool.false_eq_true,false_or]
  constructor
  · rintro ⟨i,mem,rfl,_⟩
    exact ⟨(stable i mem).1,(stable i mem).2.1⟩
  · exact fun ⟨mem,root⟩ => ⟨k,mem,root,.inr (.inr root)⟩

theorem selective {f ids} (stable : Stable f ids) (d) :
    collect false f d ids = collect true f d ids := by
  have h : read (collect false f d ids) = read (collect true f d ids) :=
    contents f d ids rfl
  funext k
  have key := (representative stable false d k).trans (representative stable true d k).symm
  have val := congrFun h k
  unfold read at val
  generalize collect false f d ids k = x, collect true f d ids k = y at key val ⊢
  cases x <;> cases y <;> simp_all

def Permits (t : Table) (r : Assignment) := ∀ k, (read t k).allows (r k)

-- The source constraints and saved fixed points both intersect one
-- chosen root at a time. Prove their common accumulation law once.
private theorem accumulate {α : Type} (step : Table → α → Table) (root : α → Nat)
    (domain : α → Domain)
    (write : ∀ t i j, read (step t i) j =
      if j = root i then (read t j).intersect (domain i) else read t j)
    (t : Table) (xs : List α) (r : Assignment) :
    Permits (xs.foldl step t) r ↔ Permits t r ∧ ∀ i ∈ xs, (domain i).allows (r (root i)) := by
  induction xs generalizing t with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons,ih,List.forall_mem_cons,← and_assoc]
    apply and_congr_left'
    simp only [Permits,write]
    constructor
    · intro hit
      have atRoot := hit (root i)
      rw [if_pos rfl,Domain.intersect_iff] at atRoot
      refine ⟨fun k => ?_,atRoot.2⟩
      by_cases eq : k = root i
      · exact eq.symm ▸ atRoot.1
      · simpa [eq] using hit k
    · rintro ⟨ok,allowed⟩ k
      split
      next eq => subst k; exact (Domain.intersect_iff ..).mpr ⟨ok _,allowed⟩
      · exact ok _

theorem collect_iff (dense f d ids r) :
    Permits (collect dense f d ids) r ↔ ∀ i ∈ ids, (d i).allows (f.lift r i) := by
  rw [collect,accumulate _ f.root (fun i => (d i).pull (f.view i)) (read_visit dense f d)]
  simp [Permits,read,Domain.transport,Forest.lift]

-- A reflection can fix a representative before it acquires another
-- parent. Record the pair at its old coordinate and look it up again
-- after all the links. An inconsistent cycle rejects the whole scan.
abbrev Pins := Option (List (Nat × Int))

private def remember (pins : Pins) (i : Nat) (v : View) : Pins :=
  if v.reflected then
    if v.offset % 2 = 0 then pins.map ((i,v.offset / 2) :: ·) else none
  else if v.offset = 0 then pins else none

def Satisfied (pins : Pins) (w : Assignment) :=
  ∃ ps, pins = some ps ∧ ∀ p ∈ ps, w p.1 = p.2

private theorem remember_iff (pins i v w) :
    Satisfied (remember pins i v) w ↔ Satisfied pins w ∧ v.fixed (w i) := by
  unfold remember View.fixed
  split
  · split <;> cases pins <;> simp_all [Satisfied,and_comm,-Prod.forall]
  · split <;> simp_all [Satisfied]

structure State where
  forest : Forest
  pins : Pins

def initial : State := ⟨start,some []⟩

def State.link (s : State) (e : Equation) : State :=
  ⟨s.forest.join e, if e.x = e.y then remember s.pins e.x e.view else s.pins⟩

abbrev Step := Equation × Bool

def advance (s : State) (input : Step) :=
  s.link ((s.forest.edgeAt input.1).orient input.2)

def build (steps : List Step) := steps.foldl advance initial

def Covers (ids : List Nat) (steps : List Step) :=
  ∀ p ∈ steps, p.1.x ∈ ids ∧ p.1.y ∈ ids

structure Ready (s : State) (ids : List Nat) : Prop where
  stable : Stable s.forest ids
  known : ∀ ps, s.pins = some ps → ∀ p ∈ ps, p.1 ∈ ids
  exactPins : ∀ r, s.forest.cycles r ↔ Satisfied s.pins (s.forest.lift r)

private def Root (f : Forest) (ids : List Nat) (i : Nat) :=
  i ∈ ids ∧ f.root i = i ∧ f.view i = ⟨false,0⟩

private theorem Ready.link {s ids} (ok : Ready s ids) (e : Equation)
    (y : Root s.forest ids e.y) : Ready (s.link e) ids := by
  by_cases eq : e.x = e.y
  · simp only [State.link,Forest.join,eq,if_true]
    refine ⟨ok.stable,?_,?_⟩
    · intro ps hit p mem
      unfold remember at hit
      split at hit <;> split at hit <;> try contradiction
      · obtain ⟨old,prev,rfl⟩ := Option.map_eq_some_iff.mp hit
        rcases List.mem_cons.mp mem with rfl | rest
        · exact y.1
        · exact ok.known _ prev _ rest
      · exact ok.known _ hit _ mem
    · intro r
      change s.forest.cycles r ∧ e.view.fixed (r e.y) ↔
        Satisfied (remember s.pins e.y e.view) (s.forest.lift r)
      rw [remember_iff,ok.exactPins]
      have root : s.forest.lift r e.y = r e.y := by
        simp [Forest.lift,y.2.1,y.2.2,View.eval]
      rw [root]
  · simp only [State.link,Forest.join,if_neg eq]
    refine ⟨?_,ok.known,?_⟩
    · intro i mem
      obtain ⟨hit,root,identity⟩ := ok.stable i mem
      by_cases a : s.forest.root i = e.x
      · simp [Forest.attach,a,y.1,y.2.1,y.2.2,Ne.symm eq]
      · simp [Forest.attach,a,hit,root,identity]
    · intro r
      rw [Forest.attach_lift]
      exact ok.exactPins (e.extend r)

theorem ready {ids steps} (cover : Covers ids steps) : Ready (build steps) ids := by
  suffices aux : ∀ s, Ready s ids → Ready (steps.foldl advance s) ids by
    exact aux initial ⟨fun _ h => ⟨h,rfl,rfl⟩,by simp [initial],by simp [initial,start,Satisfied]⟩
  induction steps with
  | nil => exact fun _ h => h
  | cons p steps ih =>
    intro s ok
    obtain ⟨x,y⟩ := cover p List.mem_cons_self
    have a : Root s.forest ids (s.forest.root p.1.x) := ok.stable _ x
    have b : Root s.forest ids (s.forest.root p.1.y) := ok.stable _ y
    apply ih (fun t mem => cover t (List.mem_cons_of_mem _ mem))
    unfold advance Equation.orient
    split
    · exact ok.link _ a
    · exact ok.link _ b

theorem built (steps) : (build steps).forest = steps.foldl insert start := by
  suffices aux : ∀ s, (List.foldl advance s steps).forest = steps.foldl insert s.forest from
    aux initial
  induction steps with
  | nil => exact fun _ => rfl
  | cons p steps ih => exact fun s => ih (advance s p)

def point (n : Int) : Domain := ⟨some n,some n,[]⟩

def fixAt (f : Forest) (t : Table) (p : Nat × Int) : Table :=
  narrow t (f.root p.1) (point ((f.view p.1).inverse.eval p.2))

private theorem fix_iff (f : Forest) (t : Table) (ps : List (Nat × Int)) (r : Assignment) :
    Permits (ps.foldl (fixAt f) t) r ↔
      Permits t r ∧ ∀ p ∈ ps, f.lift r p.1 = p.2 := by
  have fixed (n x : Int) : (point n).allows x ↔ n = x := by
    simp [point,Domain.allows]; omega
  rw [accumulate (fixAt f) (fun p => f.root p.1)
    (fun p => point ((f.view p.1).inverse.eval p.2)) (fun _ _ _ => read_narrow ..)]
  simp only [fixed,View.inv_eq,Forest.lift]
  simp only [eq_comm]

-- A crossed pair of endpoints is an immediate contradiction. The
-- reverse implication is intentionally absent: holes can also exhaust
-- a window. Membership always checks the exclusions themselves.
def ordered (d : Domain) : Bool :=
  match d.low, d.high with
  | some l, some h => decide (l ≤ h)
  | _, _ => true

private theorem ordered_of_permits {t r} (ok : Permits t r) (ids : List Nat) :
    ids.all (fun i => ordered (read t i)) = true := by
  apply List.all_eq_true.mpr
  intro i _
  obtain ⟨l,h,_⟩ := ok i
  unfold ordered
  split
  next a b ha hb => exact decide_eq_true (Int.le_trans (l _ ha) (h _ hb))
  · rfl

def project (dense : Bool) (s : State) (ids : List Nat) (d : Nat → Domain) : Option Table := do
  let pins ← s.pins
  let t := pins.foldl (fixAt s.forest) (collect dense s.forest d ids)
  guard (ids.all fun i => ordered (read t i))
  return t

theorem Ready.equal {s ids} (ok : Ready s ids) (d) :
    project false s ids d = project true s ids d := by
  simp only [project,selective ok.stable]

-- Every pin has an existing key before it is applied. This also
-- covers a component for which all source coordinates were free.
theorem Ready.pin_key {s ids ps} (ok : Ready s ids) (pins : s.pins = some ps)
    (p) (hit : p ∈ ps) (d) :
    (collect false s.forest d ids (s.forest.root p.1)).isSome := by
  have root := ok.stable p.1 (ok.known ps pins p hit)
  exact (representative ok.stable _ _ _).mpr ⟨root.1,root.2.1⟩

-- Applying a fixed point only narrows an existing representative.
-- Hence no omitted coordinates need a guessed completion after projection.
theorem Ready.key {s ids t d} (ok : Ready s ids)
    (built : project false s ids d = some t) {k} (hit : (t k).isSome) :
    k ∈ ids ∧ s.forest.root k = k := by
  cases pins : s.pins with
  | none => simp [project,pins] at built
  | some ps =>
    simp [project,pins,guard,Option.bind_eq_some_iff] at built
    obtain ⟨test,rfl⟩ := built
    apply (representative ok.stable false d k).mp
    generalize init : collect false s.forest d ids = start at hit ⊢
    have prior : ∀ p ∈ ps, (start (s.forest.root p.1)).isSome := by
      intro p hp
      rw [← init]
      exact ok.pin_key pins p hp d
    clear init pins test
    induction ps generalizing start with
    | nil => exact hit
    | cons p ps ih =>
      rw [List.foldl_cons] at hit
      have h := ih _ hit (by
        intro q mem
        simp only [fixAt,narrow]
        split
        · rfl
        · exact prior _ (List.mem_cons_of_mem _ mem))
      simp only [fixAt,narrow] at h
      split at h
      · next eq => rw [eq]; exact prior _ (by simp)
      · exact h

theorem Ready.permits {s ids} (ok : Ready s ids) (dense d r) :
    (∃ t, project dense s ids d = some t ∧ Permits t r) ↔
      s.forest.cycles r ∧ ∀ i ∈ ids, (d i).allows (s.forest.lift r i) := by
  rw [ok.exactPins]
  cases eq : s.pins with
  | none => simp [project,Satisfied,eq]
  | some ps =>
    let t := ps.foldl (fixAt s.forest) (collect dense s.forest d ids)
    have well : Permits t r ↔ Satisfied s.pins (s.forest.lift r) ∧
        ∀ i ∈ ids, (d i).allows (s.forest.lift r i) := by
      rw [fix_iff,collect_iff]
      simp [Satisfied,eq,and_comm]
    rw [eq] at well
    rw [← well]
    simp [project,eq,guard,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨_,⟨_,rfl⟩,valid⟩; exact valid
    · exact fun valid => ⟨t,⟨List.all_eq_true.mp (ordered_of_permits valid ids),rfl⟩,valid⟩

-- The recovered assignment is exactly the original one. This keeps
-- every independent factor and the public witness in its own coordinates.
theorem reconstruct {steps ids} (cover : Covers ids steps) (d : Nat → Domain) (w : Assignment) :
    (∀ p ∈ steps, p.1.holds w) ∧ (∀ i ∈ ids, (d i).allows (w i)) ↔
      ∃ t r, project false (build steps) ids d = some t ∧ Permits t r ∧
        (build steps).forest.lift r = w := by
  have ok := ready cover
  have initial : start.represents w :=
    ⟨w,trivial,by funext; simp [start,Forest.lift,View.eval]⟩
  have rep : (build steps).forest.represents w ↔ ∀ p ∈ steps, p.1.holds w := by
    rw [built,build_iff,and_iff_right initial]
  rw [← rep]
  constructor
  · rintro ⟨⟨r,cycles,rfl⟩,fields⟩
    obtain ⟨t,found,valid⟩ := (ok.permits false d r).mpr ⟨cycles,fields⟩
    exact ⟨t,r,found,valid,rfl⟩
  · rintro ⟨t,r,found,valid,rfl⟩
    obtain ⟨cycles,fields⟩ := (ok.permits false d r).mp ⟨t,found,valid⟩
    exact ⟨⟨r,cycles,rfl⟩,fields⟩

#print axioms Domain.intersect_iff
#print axioms representative
#print axioms selective
#print axioms ready
#print axioms Ready.equal
#print axioms Ready.pin_key
#print axioms Ready.key
#print axioms Ready.permits
#print axioms reconstruct

end Projection
end No.AffineView
