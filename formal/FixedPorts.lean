import Incidence

/- A partition may rely on a set of supplied coordinates. Treat them
   as literals while checking connectivity and visiting each piece,
   then emit the record in the original declaration layout. -/
namespace No.Separator.FixedPorts
open Record Stored Incidence

def condition (p : Plan) (shared : List Nat) (pins : Pins) : Plan :=
  { p with slots := p.slots.mapIdx fun i slot =>
    if i ∈ shared then pins.lookup i else slot }

def ready (p : Plan) (shared : List Nat) (pins : Pins) :=
  shared.all fun i => decide (p.slots[i]? = some none) && (pins.lookup i).isSome

variable {p : Plan} {shared : List Nat} {pins more : Pins} {i w : Nat}
  {fs : Graph} {back : Links}

private theorem slot (p : Plan) (ids : List Nat) (ps : Pins) (i : Nat) :
    (condition p ids ps).slots[i]? =
      p.slots[i]?.map (fun old => if i ∈ ids then ps.lookup i else old) := by
  simp [condition,List.getElem?_mapIdx]

theorem supplied (ok : ready p shared pins) (member : i ∈ shared) :
    p.slots[i]? = some none ∧ ∃ x, (i,x) ∈ pins ∧ (condition p shared pins).slots[i]? = some (some x) := by
  obtain ⟨original,present⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i member)
  have original := of_decide_eq_true original
  obtain ⟨x,found⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨_,_,order,_⟩ := List.lookup_eq_some_iff.mp found
  exact ⟨original,x,by simp [order],by rw [slot]; simp [original,member,found]⟩

theorem private_iff (ok : ready p shared pins) (i : Nat) :
    (condition p shared pins).slots[i]? = some none ↔ p.slots[i]? = some none ∧ i ∉ shared := by
  by_cases mem : i ∈ shared
  · obtain ⟨_,_,_,eq⟩ := supplied ok mem
    simp [eq,mem]
  · simp [slot,mem]

theorem fits_iff (ok : ready p shared pins) (v : Values) (fixed : Pinned pins v) :
    Fits (condition p shared pins) v ↔ Fits p v := by
  constructor
  · intro fits i
    refine ⟨(fits i).1,fun known => ?_⟩
    have miss : i ∉ shared := fun h => known (supplied ok h).1
    have same := (fits i).2 (by simpa [slot,miss] using known)
    simpa [slot,miss] using same
  · intro fits i
    refine ⟨(fits i).1,fun known => ?_⟩
    by_cases mem : i ∈ shared
    · obtain ⟨_,x,hit,eq⟩ := supplied ok mem
      rw [eq]; exact fixed _ hit
    · simpa [slot,mem] using (fits i).2 (by simpa [slot,mem] using known)

-- The reason continues to name only the original factors and pins it
-- read. Rebinding any other coordinate need not invalidate the proof.
theorem replay {gs req test} (ok : ready p shared pins)
    (proof : Conditional p gs req i test) (live : req ⊆ pins) :
    Conditional (condition p shared pins) gs pins i test := by
  intro v fits accepted fixed
  exact proof v ((fits_iff ok v fixed).mp fits) accepted (fun q h => fixed q (live h))

-- Actual values can change. The presence of the same shared coordinates
-- suffices for exactly the same path test on the same factor occurrences.
private theorem locals (ok : ready p shared pins) (next : ready p shared more) (w : Nat) :
    Local (condition p shared pins) w = Local (condition p shared more) w := by
  funext i
  simp [Local,private_iff ok,private_iff next]

theorem reads (ok : ready p shared pins) (next : ready p shared more) (w : Nat) :
    active (condition p shared pins) w = active (condition p shared more) w := by
  funext f
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp [private_iff ok,private_iff next]

theorem stable (ok : ready p shared pins) (next : ready p shared more) :
    valid (condition p shared pins) w fs back = valid (condition p shared more) w fs back := by
  have paths : Path (condition p shared pins) w fs = Path (condition p shared more) w fs := by
    unfold Path
    rw [locals ok next,reads ok next]
  apply Bool.eq_iff_iff.mpr
  simp only [valid_iff,near,paths,Local,private_iff ok,private_iff next]
  simp [condition]

private theorem labels (ok : ready p shared pins) (next : ready p shared more)
    (w : Nat) (fs : Graph) :
    label (condition p shared pins) w fs = label (condition p shared more) w fs := by
  let a := condition p shared pins
  let b := condition p shared more
  have width : a.slots.length = b.slots.length := by simp [a,b,condition]
  change lookup (classes a.slots.length (active a w) fs) =
    lookup (classes b.slots.length (active b w) fs)
  rw [width,reads ok next]

theorem same_groups (ok : ready p shared pins) (next : ready p shared more)
    (w : Nat) (fs : Graph) :
    groups (condition p shared pins) w fs = groups (condition p shared more) w fs := by
  let a := condition p shared pins
  let b := condition p shared more
  have width : a.slots.length = b.slots.length := by simp [a,b,condition]
  have flags : (fun i => decide (Local a w i)) = (fun i => decide (Local b w i)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [a,b,private_iff ok,private_iff next]
  change distinct (((List.range a.slots.length).filter fun i => decide (Local a w i)).map (label a w fs)) =
    distinct (((List.range b.slots.length).filter fun i => decide (Local b w i)).map (label b w fs))
  rw [width,flags,labels ok next]

-- The component of every original factor position stays fixed.
-- Equal occurrences need not be distinguished by comparing their values.
theorem same_bucket (ok : ready p shared pins) (next : ready p shared more)
    (w : Nat) (fs : Graph) (f : Factor) :
    (tag (condition p shared pins) w fs f).val = (tag (condition p shared more) w fs f).val := by
  let a := condition p shared pins
  let b := condition p shared more
  have named : label a w fs = label b w fs := labels ok next w fs
  have same : groups a w fs = groups b w fs := same_groups ok next w fs
  change (tag a w fs f).val = (tag b w fs f).val
  rw [tag,tag,reads ok next]
  cases (active b w f).head? with
  | none => simp [guardId,same]
  | some i =>
    change (owner a w fs i).val = (owner b w fs i).val
    have eq : Local a w i ↔ Local b w i := Iff.of_eq (congrFun (locals ok next w) _)
    by_cases activeSlot : Local a w i
    · rw [owner,owner,if_pos activeSlot,if_pos (eq.mp activeSlot)]
      simp [same,named]
    · rw [owner,owner,if_neg activeSlot,if_neg (mt eq.mpr activeSlot)]
      simp [guardId,same]

-- The packed tables and the guard bucket use the conditioned plan.
-- Reconstruct every original private wire once, even if its supplied
-- value was observed in several pieces and is absent from their rows.
theorem original {trace : List Producer} {keys : List Nat} {budget : Nat}
    (ok : ready p shared pins)
    (checked : valid (condition p shared pins) w fs back)
    (queue : Producer.schedule (condition p shared pins) (producers fs) = some trace)
    (scan : scanKeys (cut checked) pins budget = some keys)
    {orders : Fin keys.length → Block (condition p shared pins) w fs → List Nat}
    {limits : Fin keys.length → Block (condition p shared pins) w fs → Nat}
    {rows : Fin keys.length → Block (condition p shared pins) w fs → List Values}
    (done : ∀ k b, traversePart (cut checked) b (orders k b)
      (inputs (cut checked) b (keys.get k) pins) (limits k b) = some (rows k b)) :
    let d := cut checked
    let cs := fun b => columns d (Producer.choices (condition p shared pins) (producers fs)) b pins
    Exact (Valid p pins)
      (fun c : (k : Fin keys.length) × Cursor (fun b => (rows k b).length) =>
        (rebuild d (producers fs) (keys.get c.1) pins
          (fun b => pack (cs b) (rows c.1 b)) c.2).map (record p)) := by
  intro d cs
  have full : Scoped p := by simpa [Scoped,condition] using scope checked
  have same : Checked (condition p shared pins) pins = Checked p pins := by
    funext v
    apply propext
    rw [Checked,Checked,checked_iff full,checked_iff (scope checked)]
    exact and_congr_left fun h => and_congr (fits_iff ok v h) (Iff.rfl)
  have exact := traversal_exact (scope checked) scan done
  rw [same] at exact
  have tables (k : Fin keys.length) (b) :=
    traversed (ids:=Producer.choices (condition p shared pins) (producers fs))
      (List.Perm.refl _) (done k b)
  dsimp only [cs,d]
  simp only [rebuild_eq (scope checked) queue (tables _),Option.map_some]
  exact exact_records exact

-- Without wire 3 supplied, the two inequalities keep 1 and 2
-- connected after deleting 0. Changing only its value retains the
-- split but changes the guard tested at the same cut key.
#guard
  let fs : Graph := [.equal 1 0,.less 1 3,.equal 2 0,.less 2 3,.different 0 3]
  let p : Plan := ⟨4,[none,none,none,none],fs.flatMap Factor.emit⟩
  let links := (List.range 4).map (incident fs)
  let atValue := fun v => condition p [3] [(3,v)]
  ready p [3] [(3,2)] && !ready p [3] [(2,2)] &&
    !valid p 0 fs links && valid (atValue 2) 0 fs links && valid (atValue 3) 0 fs links &&
    !permits (atValue 2) 0 fs 2 && permits (atValue 3) 0 fs 2

#print axioms same_groups
#print axioms same_bucket
#print axioms original
#print axioms supplied
#print axioms fits_iff
#print axioms stable
#print axioms replay
end No.Separator.FixedPorts
