import StoredColumns

/- The cut deletes only the separator and permanent literals. A batch
   pin remains a vertex. One original factor may emit zero or two gates,
   so recover connectivity on the source occurrences before flattening. -/
namespace No.Separator.Incidence
open Record

inductive Factor where
  | domain (x : Nat)
  | between (l h x : Nat)
  | equal (x y : Nat)
  | different (x y : Nat)
  | less (x y : Nat)
  | atMost (x y : Nat)
  -- True when Source::Result on the destination names this occurrence.
  | define (e : Producer) (produces : Bool)
  deriving DecidableEq

def Factor.ports : Factor → List Nat
  | .domain x => [x]
  | .between l h x => [l,h,x]
  | .equal x y | .different x y | .less x y | .atMost x y => [x,y]
  | .define e _ => [e.x,e.y,e.z]

def Factor.emit : Factor → List Gate
  | .domain _ => []
  | .between l h x => [.le l x,.le x h]
  | .equal x y => [.eq x y]
  | .different x y => [.ne x y]
  | .less x y => [.lt x y]
  | .atMost x y => [.le x y]
  | .define e _ => [e.gate]

theorem Factor.reads {f : Factor} {g i} (hit : g ∈ f.emit) (read : i ∈ g.reads) :
    i ∈ f.ports := by
  cases f with
  | domain => contradiction
  | between => simp [emit,ports] at hit ⊢; rcases hit with rfl|rfl <;>
      simp [Gate.reads] at read <;> grind
  | define e _ =>
    simp [emit] at hit
    subst g
    cases h : e.op <;> simp [ports,Producer.gate,h,Gate.reads] at read ⊢ <;> grind
  | equal | different | less | atMost =>
    simp [emit] at hit; subst g; exact read

-- Natural slots use an integer test for subtraction. A negative
-- intermediate cannot agree with any natural result, including zero.
def Factor.holds (v : Values) : Factor → Prop
  | .domain _ => True
  | .between l h x => v l ≤ v x ∧ v x ≤ v h
  | .equal x y => v x = v y
  | .different x y => v x ≠ v y
  | .less x y => v x < v y
  | .atMost x y => v x ≤ v y
  | .define e _ => match e.op with
    | .add => v e.x + v e.y = v e.z
    | .sub => (v e.x : Int) - v e.y = v e.z
    | .mul => v e.x * v e.y = v e.z

theorem Factor.emit_iff (f : Factor) (v : Values) : Accept f.emit v ↔ f.holds v := by
  cases f with
  | define e _ =>
    cases h : e.op <;> simp [Accept,emit,holds,h,Producer.gate,Gate.holds]
    omega
  | _ => simp [Accept,emit,holds,Gate.holds]

abbrev Graph := List Factor

def producers (fs : Graph) : List Producer :=
  fs.filterMap fun f => match f with
    | .define e true => some e
    | _ => none

abbrev Local (p : Plan) (cut i : Nat) := p.slots[i]? = some none ∧ i ≠ cut

def active (p : Plan) (w : Nat) (f : Factor) :=
  f.ports.filter fun i => decide (Local p w i)

variable {p : Plan} {w i j : Nat} {fs : Graph} {f : Factor}

theorem mem_active : i ∈ active p w f ↔ i ∈ f.ports ∧ Local p w i := by
  simp [active]

private theorem inside (live : Local p w i) : i < p.slots.length :=
  (List.getElem?_eq_some_iff.mp live.1).choose

-- Every hop from wire to wire crosses one original factor.
inductive Path (p : Plan) (w : Nat) (fs : Graph) : Nat → Nat → Prop where
  | stay {i} : Local p w i → Path p w fs i i
  | hop {f i j} : f ∈ fs → i ∈ active p w f → j ∈ active p w f → Path p w fs i j
  | trans {i k j} : Path p w fs i k → Path p w fs k j → Path p w fs i j

theorem Path.extend {gs : Graph} (link : Path p w fs i j) (more : fs ⊆ gs) :
    Path p w gs i j := by
  induction link with
  | stay h => exact .stay h
  | hop h a b => exact .hop (more h) a b
  | trans _ _ a b => exact .trans a b

-- This reference relabels the classes incident on a factor. The
-- implementation can discover the same relation by a stack walk.
private def identify (touch : List Nat) (i : Nat) :=
  if i ∈ touch then touch.headD 0 else i

private theorem identify_iff (xs : List Nat) (x y : Nat) :
    identify xs x = identify xs y ↔ x = y ∨ x ∈ xs ∧ y ∈ xs := by
  cases xs with
  | nil => simp [identify]
  | cons z zs =>
    have : z ∈ z::zs := List.mem_cons_self
    simp only [identify,List.headD_cons]
    grind

private def lookup (a : Array Nat) (i : Nat) := a[i]?.getD i

private def labels (p : Plan) (w : Nat) : Graph → Array Nat
  | [] => (List.range p.slots.length).toArray
  | f::fs =>
    let a := labels p w fs
    let touched := (active p w f).map (lookup a)
    a.map (identify touched)

private theorem size (p : Plan) (w : Nat) (fs : Graph) :
    (labels p w fs).size = p.slots.length := by
  induction fs <;> simp_all [labels]

def label (p : Plan) (w : Nat) (fs : Graph) := lookup (labels p w fs)

private theorem update (f : Factor) (fs : Graph) (live : Local p w i) :
    label p w (f::fs) i = identify ((active p w f).map (label p w fs)) (label p w fs i) := by
  have h : i < (labels p w fs).size := by rw [size]; exact inside live
  simp [label,lookup,labels,h]

private theorem same_factor {g : Factor} (hit : g ∈ fs)
    (a : i ∈ active p w g) (b : j ∈ active p w g) :
    label p w fs i = label p w fs j := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    rw [update f fs (mem_active.mp a).2,update f fs (mem_active.mp b).2,identify_iff]
    rcases List.mem_cons.mp hit with rfl | tail
    · exact .inr ⟨List.mem_map_of_mem a,List.mem_map_of_mem b⟩
    · exact .inl (ih tail)

theorem Path.agree (link : Path p w fs i j) : label p w fs i = label p w fs j := by
  induction link with
  | stay => rfl
  | hop h a b => exact same_factor h a b
  | trans _ _ a b => exact a.trans b

theorem label_iff (x : Local p w i) (y : Local p w j) :
    label p w fs i = label p w fs j ↔ Path p w fs i j := by
  refine ⟨?_,Path.agree⟩
  induction fs generalizing i j with
  | nil =>
    have a := inside x
    have b := inside y
    simp [label,labels,lookup,a,b]
    rintro rfl
    exact .stay x
  | cons f fs ih =>
    rw [update f fs x,update f fs y,identify_iff]
    have more : fs ⊆ f::fs := fun _ h => List.mem_cons_of_mem _ h
    rintro (same | ⟨left,right⟩)
    · exact (ih x y same).extend more
    obtain ⟨a,la,eq⟩ := List.mem_map.mp left
    obtain ⟨b,lb,match'⟩ := List.mem_map.mp right
    exact ((ih x (mem_active.mp la).2 eq.symm).extend more).trans
      ((Path.hop List.mem_cons_self la lb).trans ((ih (mem_active.mp lb).2 y match').extend more))

-- Assign consecutive component IDs to the names actually used. The
-- last position is reserved for factors with no local port.
private def distinct : List Nat → List Nat
  | [] => []
  | x::xs =>
    let ys := distinct xs
    if x ∈ ys then ys else x::ys

private theorem mem_distinct {xs : List Nat} : i ∈ distinct xs ↔ i ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [distinct,List.mem_cons]
    split <;> grind

private theorem distinct_nodup (xs : List Nat) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [distinct]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

private theorem position {xs : List Nat} (nd : xs.Nodup) (k : Fin xs.length) :
    xs.idxOf (xs.get k) = k.val := by
  induction xs with
  | nil => exact Fin.elim0 k
  | cons x xs ih =>
    obtain ⟨k,h⟩ := k
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    cases k with
    | zero => simp
    | succ k =>
      let m : Fin xs.length := ⟨k,Nat.lt_of_succ_lt_succ h⟩
      have ne : x ≠ xs.get m := fun eq => miss (eq ▸ xs.get_mem m)
      rw [List.get_cons_succ,List.idxOf_cons]
      change (bif x == xs.get m then 0 else xs.idxOf (xs.get m) + 1) = k+1
      rw [beq_eq_false_iff_ne.mpr ne,ih nd m]
      rfl

def groups (p : Plan) (w : Nat) (fs : Graph) :=
  let names := labels p w fs
  distinct (((List.range p.slots.length).filter fun x => decide (Local p w x)).map (lookup names))

private theorem used {k : Nat} :
    k ∈ groups p w fs ↔ ∃ x, Local p w x ∧ label p w fs x = k := by
  simp only [groups,mem_distinct,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun ⟨x,h,e⟩ => ⟨x,h.2,e⟩,fun ⟨x,h,e⟩ => ⟨x,⟨inside h,h⟩,e⟩⟩

abbrev Block (p : Plan) (w : Nat) (fs : Graph) := Fin ((groups p w fs).length+1)

def guardId (p : Plan) (w : Nat) (fs : Graph) : Block p w fs :=
  Fin.last (groups p w fs).length

def owner (p : Plan) (w : Nat) (fs : Graph) (id : Nat) : Block p w fs :=
  if Local p w id then
    ⟨(groups p w fs).idxOf (label p w fs id),Nat.lt_succ_of_le List.idxOf_le_length⟩
  else guardId p w fs

theorem owner_iff (a : Local p w i) (b : Local p w j) :
    owner p w fs i = owner p w fs j ↔ Path p w fs i j := by
  rw [← label_iff a b]
  have nd : (groups p w fs).Nodup := distinct_nodup _
  obtain ⟨r,left⟩ := List.mem_iff_get.mp (used (fs:=fs) |>.mpr ⟨i,a,rfl⟩)
  obtain ⟨s,right⟩ := List.mem_iff_get.mp (used (fs:=fs) |>.mpr ⟨j,b,rfl⟩)
  constructor
  · intro eq
    have h := congrArg Fin.val eq
    simp only [owner,if_pos a,if_pos b,← left,← right,position nd] at h
    rw [← left,← right,Fin.ext h]
  · intro eq
    unfold owner
    apply Fin.ext
    simp only [if_pos a,if_pos b,eq]

theorem guard_iff : owner p w fs i = guardId p w fs ↔ ¬Local p w i := by
  unfold owner
  split
  · rename_i live
    have lt := List.idxOf_lt_length_of_mem (used (fs:=fs) |>.mpr ⟨i,live,rfl⟩)
    exact ⟨fun h => (Nat.ne_of_lt lt (congrArg Fin.val h)).elim,fun bad => (bad live).elim⟩
  · exact ⟨fun _ => by assumption,fun _ => rfl⟩

theorem inhabited (k : Block p w fs) (localId : k ≠ guardId p w fs) :
    ∃ i, Local p w i ∧ owner p w fs i = k := by
  have lt : k.val < (groups p w fs).length := by
    have ne : k.val ≠ (groups p w fs).length := fun h => localId (Fin.ext h)
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) ne
  let r : Fin (groups p w fs).length := ⟨k.val,lt⟩
  obtain ⟨i,live,name⟩ := used.mp ((groups p w fs).get_mem r)
  refine ⟨i,live,Fin.ext ?_⟩
  simp only [owner,if_pos live,name]
  exact position (distinct_nodup _) r

-- A factor with no private reads is tested on the cut and literals.
def tag (p : Plan) (w : Nat) (fs : Graph) (f : Factor) :=
  ((active p w f).head?.map (owner p w fs)).getD (guardId p w fs)

theorem own_factor (hit : f ∈ fs) (read : i ∈ active p w f) :
    owner p w fs i = tag p w fs f := by
  unfold tag
  cases h : active p w f with
  | nil => rw [h] at read; contradiction
  | cons x xs =>
    have first : x ∈ active p w f := by rw [h]; exact List.mem_cons_self
    exact (owner_iff (mem_active.mp read).2 (mem_active.mp first).2).mpr (.hop hit read first)

theorem guard_factor (hit : f ∈ fs) : tag p w fs f = guardId p w fs ↔ active p w f = [] := by
  constructor
  · intro eq
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    exact (guard_iff.mp ((own_factor hit h).trans eq)) (mem_active.mp h).2
  · intro h; simp [tag,h]

def bucket (p : Plan) (w : Nat) (fs : Graph) (b : Block p w fs) :=
  fs.filter fun g => tag p w fs g == b

private theorem gather {α β : Type} [DecidableEq α] (key : β → α) (ks : List α)
    (unique : ks.Nodup) (items : List β) (cover : ∀ f ∈ items, key f ∈ ks) :
    (ks.flatMap fun k => items.filter fun f => key f == k).Perm items := by
  induction ks generalizing items with
  | nil =>
    have empty : items = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun f h => List.not_mem_nil (cover f h))
    simp [empty]
  | cons k ks ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp unique
    let rest := items.filter fun f => !(key f == k)
    have right := ih nd rest (by
      intro f h
      simp [rest] at h
      exact (List.mem_cons.mp (cover f h.1)).resolve_left h.2)
    have eq : (ks.flatMap fun k => items.filter fun f => key f == k) =
        (ks.flatMap fun k => rest.filter fun f => key f == k) := by
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro s hs
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro f _
      by_cases h : key f = k
      · have ne : k ≠ s := fun same => miss (same ▸ hs)
        simp [h,ne]
      · simp [h]
    rw [List.flatMap_cons,eq]
    exact (right.append_left _).trans (List.filter_append_perm _ _)

private theorem in_range {n : Nat} (k : Fin n) : k ∈ List.finRange n :=
  List.mem_iff_getElem.mpr ⟨k.val,by simp,by simp⟩

private theorem once (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  apply Nat.ne_of_lt lt
  simpa using congrArg Fin.val eq

-- Count source occurrences before lowering. This includes unary
-- domain checks which emit nothing and repeated identical guards.
theorem occurrence_cover (p : Plan) (w : Nat) (fs : Graph) :
    ((List.finRange ((groups p w fs).length+1)).flatMap (bucket p w fs)).Perm fs :=
  gather (tag p w fs) _ (once _) fs (fun _ _ => in_range _)

-- Reverse links name occurrences. A repeated port, such as both
-- arguments of a square, contributes only once at its occurrence.
def incident (fs : Graph) (i : Nat) :=
  (List.range fs.length).filter fun k => fs[k]?.any fun f => decide (i ∈ f.ports)

theorem mem_incident {k : Nat} :
    k ∈ incident fs i ↔ ∃ f, fs[k]? = some f ∧ i ∈ f.ports := by
  simp only [incident,List.mem_filter,List.mem_range]
  cases eq : fs[k]? with
  | none => simp
  | some g =>
    have lt := (List.getElem?_eq_some_iff.mp eq).choose
    simp [lt]

def neighbors (p : Plan) (w : Nat) (fs : Graph) :=
  fs.flatMap fun g => if w ∈ g.ports then active p w g else []

theorem near : i ∈ neighbors p w fs ↔
    Local p w i ∧ ∃ f ∈ fs, w ∈ f.ports ∧ i ∈ f.ports := by
  rw [neighbors,List.mem_flatMap]
  constructor
  · rintro ⟨g,h,mem⟩
    split at mem
    · exact ⟨(mem_active.mp mem).2,g,h,by assumption,(mem_active.mp mem).1⟩
    · contradiction
  · rintro ⟨live,g,h,touch,mem⟩
    exact ⟨g,h,by rw [if_pos touch]; exact mem_active.mpr ⟨mem,live⟩⟩

-- Private components may exist far from the separator. At least two
-- distinct components must actually touch it.
def separates (p : Plan) (w : Nat) (fs : Graph) : Bool :=
  let names := labels p w fs
  let near := neighbors p w fs
  near.any fun x => near.any fun y => lookup names x != lookup names y

theorem separates_iff : separates p w fs = true ↔
    ∃ a ∈ neighbors p w fs, ∃ b ∈ neighbors p w fs, ¬Path p w fs a b := by
  simp only [separates,List.any_eq_true,bne_iff_ne]
  exact ⟨fun ⟨a,h,b,k,u⟩ => ⟨a,h,b,k,fun link => u link.agree⟩,
    fun ⟨a,h,b,k,u⟩ => ⟨a,h,b,k,fun e => u ((label_iff (near.mp h).1 (near.mp k).1).mp e)⟩⟩

abbrev Links := List (List Nat)

def valid (p : Plan) (w : Nat) (fs : Graph) (back : Links) :=
  decide (p.slots[w]? = some none ∧ (fs.flatMap Factor.emit).Perm p.gates ∧
    back.length = p.slots.length) &&
  fs.all (fun g => g.ports.all fun x => x < p.slots.length) &&
  (List.range p.slots.length).all (fun x =>
    decide ((back[x]?.getD []).Perm (incident fs x) ∧ (Local p w x → incident fs x ≠ []))) &&
  separates p w fs

variable {back : Links}

theorem valid_iff : valid p w fs back = true ↔
    p.slots[w]? = some none ∧ (fs.flatMap Factor.emit).Perm p.gates ∧
    back.length = p.slots.length ∧ (∀ f ∈ fs, ∀ i ∈ f.ports, i < p.slots.length) ∧
    (∀ i < p.slots.length, (back[i]?.getD []).Perm (incident fs i) ∧
      (Local p w i → incident fs i ≠ [])) ∧
    ∃ a ∈ neighbors p w fs, ∃ b ∈ neighbors p w fs, ¬Path p w fs a b := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    separates_iff,and_assoc]

theorem reverse_links (checked : valid p w fs back = true) (id : i < p.slots.length) :
    (back[i]?.getD []).Nodup ∧
    ∀ k, k ∈ back[i]?.getD [] ↔ ∃ g, fs[k]? = some g ∧ i ∈ g.ports := by
  have perm := ((valid_iff.mp checked).2.2.2.2.1 i id).1
  exact ⟨perm.nodup_iff.mpr (List.Pairwise.filter _ List.nodup_range),
    fun _ => perm.mem_iff.trans mem_incident⟩

theorem scope (checked : valid p w fs back = true) : Scoped p := by
  obtain ⟨_,emit,_,inside,_⟩ := valid_iff.mp checked
  intro g hg i hi
  obtain ⟨f,mem,h⟩ := List.mem_flatMap.mp (emit.mem_iff.mpr hg)
  exact inside f mem i (Factor.reads h hi)

def cut (checked : valid p w fs back = true) : Cut p ((groups p w fs).length+1) where
  wire := w
  owner := owner p w fs
  part b := (bucket p w fs b).flatMap Factor.emit
  cover := by
    have h := (occurrence_cover p w fs).flatMap_right Factor.emit
    rw [List.flatMap_assoc] at h
    exact h.trans (valid_iff.mp checked).2.1
  ports := by
    intro b g hit x read
    obtain ⟨f,h,eg⟩ := List.mem_flatMap.mp hit
    obtain ⟨mem,key⟩ := List.mem_filter.mp h
    by_cases live : Local p w x
    · exact .inl ((own_factor mem (mem_active.mpr ⟨Factor.reads eg read,live⟩)).trans
        (eq_of_beq key))
    · by_cases same : x = w
      · exact .inr (.inl same)
      · exact .inr (.inr fun slot => live ⟨slot,same⟩)

-- Enumerate through actual source ports. Duplicates disappear by wire
-- identity, independent of whether a port contributes an emitted gate.
def wires (p : Plan) (w : Nat) (fs : Graph) (b : Block p w fs) :=
  distinct ((bucket p w fs b).flatMap (active p w))

theorem mem_wires (checked : valid p w fs back = true) (b : Block p w fs) :
    i ∈ wires p w fs b ↔ Local p w i ∧ owner p w fs i = b := by
  rw [wires,mem_distinct,List.mem_flatMap]
  constructor
  · rintro ⟨g,h,read⟩
    obtain ⟨mem,key⟩ := List.mem_filter.mp h
    exact ⟨(mem_active.mp read).2,(own_factor mem read).trans (eq_of_beq key)⟩
  · rintro ⟨live,eq⟩
    have nonempty := ((valid_iff.mp checked).2.2.2.2.1 i (inside live)).2 live
    obtain ⟨k,hit⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨g,lookup,used⟩ := mem_incident.mp hit
    have mem := List.mem_of_getElem? lookup
    have read := mem_active.mpr ⟨used,live⟩
    exact ⟨g,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr ((own_factor mem read).symm.trans eq)⟩,read⟩

theorem mem_columns (checked : valid p w fs back = true) (b : Block p w fs) (pins : Pins) :
    i ∈ Stored.columns (cut checked) (Producer.choices p (producers fs)) b pins ↔
      i ∈ wires p w fs b ∧ i ∉ (producers fs).map Producer.z ∧ i ∉ pins.map Prod.fst := by
  simp only [Stored.columns,List.mem_filter,decide_eq_true_eq,Producer.choice_iff,
    mem_wires checked,cut,Local]
  grind

theorem guard_columns (checked : valid p w fs back = true) (pins : Pins) :
    Stored.columns (cut checked) (Producer.choices p (producers fs)) (guardId p w fs) pins = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i mem
  obtain ⟨live,guard⟩ := (mem_wires checked _).mp ((mem_columns checked _ pins).mp mem).1
  exact guard_iff.mp guard live

theorem block_iff (checked : valid p w fs back = true) (b : Block p w fs) (v : Values) :
    Accept ((cut checked).part b) v ↔ ∀ f ∈ bucket p w fs b, f.holds v := by
  constructor
  · intro ok f hit
    exact (f.emit_iff v).mp (fun g h => ok g (List.mem_flatMap.mpr ⟨f,hit,h⟩))
  · intro ok g h
    obtain ⟨f,hit,mem⟩ := List.mem_flatMap.mp h
    exact (f.emit_iff v).mpr (ok f hit) g mem

-- Rust evaluates the guards by substituting the separator for every
-- nonliteral port. Only the guard block uses this shortcut.
def permits (p : Plan) (w : Nat) (fs : Graph) (s : Nat) :=
  ((bucket p w fs (guardId p w fs)).flatMap Factor.emit).all
    (test fun i => p.slots[i]?.join.getD s)

theorem permits_iff (checked : valid p w fs back = true) {v : Values} (fits : Fits p v) :
    permits p w fs (v w) = true ↔ ∀ f ∈ bucket p w fs (guardId p w fs), f.holds v := by
  rw [← block_iff checked]
  have agree (g : Gate) (hg : g ∈ (cut checked).part (guardId p w fs)) :
      ∀ x ∈ g.reads, p.slots[x]?.join.getD (v w) = v x := by
    intro x h
    by_cases eq : x = w
    · simp [eq,(valid_iff.mp checked).1]
    have fixed : p.slots[x]? ≠ some none := by
      intro slot
      rcases (cut checked).ports _ g hg x h with owned | sep | literal
      · exact guard_iff.mp owned ⟨slot,eq⟩
      · exact eq sep
      · exact literal slot
    have inside := scope checked g ((cut checked).cover.mem_iff.mp
      (List.mem_flatMap.mpr ⟨_,in_range _,hg⟩)) x h
    rw [(fits x).2 fixed]
    have hit := List.getElem?_eq_getElem inside
    cases e : p.slots[x] <;> simp [e] at hit <;> simp_all
  simp only [permits,List.all_eq_true,test_iff]
  exact ⟨fun ok g h => (congr_gate g (agree g h)).mp (ok g h),
    fun ok g h => (congr_gate g (agree g h)).mpr (ok g h)⟩

open Stored

theorem piece (checked : valid p w fs back = true) (b : Block p w fs) (pins : Pins) (s : Nat) :
    let d := cut checked
    let ids := Producer.choices p (producers fs)
    ∃ limit, ∃ t : Table, (∃ row, Represents d ids b s pins t row) ∧
      ∀ fuel ≥ limit, (traversePart d b (wires p w fs b) (inputs d b s pins) fuel).map
        (pack (columns d ids b pins)) = some t := by
  apply Stored.piece (.refl _)
  exact fun x h own other _ => (mem_wires checked b).mpr ⟨⟨h,other⟩,own⟩

-- Even a non-guard piece can lose its last column when a pin is added.
-- An empty payload must distinguish a failed test from one successful row.
theorem no_columns {s : Nat} {pins : Pins} {b : Block p w fs} {trace : List Producer}
    {t : Table} {row : Fin t.count → Values} (checked : valid p w fs back = true)
    (queue : Producer.schedule p (producers fs) = some trace)
    (table : Represents (cut checked) (Producer.choices p (producers fs)) b s pins t row)
    (empty : t.ids = []) : t.count ≤ 1 := by
  have same : ∀ a b, t.read a = t.read b := by
    intro a b
    rw [table.content,table.content,empty]
    rfl
  by_cases bound : t.count ≤ 1
  · exact bound
  have h : 1 < t.count := Nat.lt_of_not_le bound
  have eq := (table.stored queue).unique (same ⟨0,by omega⟩ ⟨1,h⟩)
  have bad : 0 = 1 := congrArg Fin.val eq
  contradiction

-- The only inputs to this theorem are the incidence check, producer
-- schedule, key scan and the completed local searches. No partition
-- witness, ambient gate scoping or chosen ownership is assumed.
theorem records {pins : Pins} {trace : List Producer} {keys : List Nat} {budget : Nat}
    (checked : valid p w fs back = true)
    (queue : Producer.schedule p (producers fs) = some trace)
    (scan : scanKeys (cut checked) pins budget = some keys)
    {orders : Fin keys.length → Block p w fs → List Nat}
    {limits : Fin keys.length → Block p w fs → Nat}
    {rows : Fin keys.length → Block p w fs → List Values}
    (done : ∀ k b, traversePart (cut checked) b (orders k b)
      (inputs (cut checked) b (keys.get k) pins) (limits k b) = some (rows k b)) :
    let d := cut checked
    let cs := fun b => columns d (Producer.choices p (producers fs)) b pins
    Exact (Valid p pins)
      (fun c : (k : Fin keys.length) × Cursor (fun b => (rows k b).length) =>
        (rebuild d (producers fs) (keys.get c.1) pins
          (fun b => pack (cs b) (rows c.1 b)) c.2).map (record p)) :=
  traversal_records (scope checked) queue scan (fun _ => .refl _) done

-- The between occurrence joins wires 1 and 2 across a computed cut.
-- Wire 4 is entirely private. The last equation merely checks its
-- pre-bound output. Both identical guard occurrences must survive.
#guard
  let fs : Graph := [.between 1 2 0,.between 5 6 0,.between 5 6 0,.domain 4,
    .define ⟨.mul,3,3,0⟩ true,.define ⟨.mul,1,5,1⟩ false]
  let back : Links := [[4,0,1,2],[0,5],[0],[4],[3],[1,2,5],[1,2]]
  let p : Plan := ⟨2,[none,none,none,none,none,some 1,some 3],fs.flatMap Factor.emit⟩
  let check := valid p 0 fs
  let names := owner p 0 fs
  let flat := [.atMost 1 0,.atMost 0 2] ++ fs.drop 1
  check back && names 1 == names 2 && names 1 != names 3 && names 4 != names 3 &&
  names 4 != guardId p 0 fs && (bucket p 0 fs (guardId p 0 fs)).length == 2 &&
  permits p 0 fs 1 && !(permits p 0 fs 0) &&
  flat.flatMap Factor.emit == p.gates && owner p 0 flat 1 != owner p 0 flat 2 &&
  producers fs == [⟨.mul,3,3,0⟩] && (Producer.schedule p (producers fs)).isSome &&
  !(check (back.set 3 [4,4])) && !(check (back.set 4 [])) && !(check (back.set 6 [1,7])) &&
  !(valid p 5 fs back) && !(valid p 1 fs back) &&
  !(valid { p with gates := p.gates.drop 2 } 0 fs back) &&
  !(valid p 0 (fs ++ [.domain 7]) back) &&
  !(valid p 0 (fs.set 3 (.domain 5)) ((back.set 4 []).set 5 [1,2,3,5]))

#print axioms label_iff
#print axioms owner_iff
#print axioms inhabited
#print axioms guard_factor
#print axioms occurrence_cover
#print axioms reverse_links
#print axioms valid_iff
#print axioms mem_wires
#print axioms mem_columns
#print axioms guard_columns
#print axioms block_iff
#print axioms permits_iff
#print axioms piece
#print axioms no_columns
#print axioms records
end No.Separator.Incidence
