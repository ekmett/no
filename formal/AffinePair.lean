import AffineComparison

/- Two distinct signed roots r and t can occur as both r+t and r-t.
   Eliminate t without choosing a value or widening an odd endpoint.
   The closed interval projection is exact. With holes the remaining
   tests are the original guards on the displaced intervals for t. -/
namespace No.AffineView.Pair

def hull (d : Domain) : Domain := ⟨d.low,d.high,[]⟩

def neg (d : Domain) : Domain := ⟨d.high.map (-·),d.low.map (-·),[]⟩

def plus (a b : Domain) : Domain := hull (ScalarBounds.image .add false a b)

def project (own peer sum delta : Domain) : Domain :=
  ((own.intersect (plus sum (neg peer))).intersect (plus delta peer)).intersect
    (plus sum delta).half

def fiber (peer sum delta : Domain) (x : Int) : Domain :=
  peer.intersect ((sum.pull ⟨false,x⟩).intersect (delta.pull ⟨true,x⟩))

theorem fiber_iff (peer sum delta : Domain) (x y : Int) :
    (fiber peer sum delta x).allows y ↔
      peer.allows y ∧ sum.allows (x+y) ∧ delta.allows (x-y) := by
  simp [fiber,Domain.intersect_iff,Domain.transport,View.eval,Int.add_comm]

def before (a b : Domain) := ∀ l ∈ a.low, ∀ h ∈ b.high, l ≤ h
def valid (d : Domain) := before d d

theorem valid_iff (d : Domain) : valid d ↔ ∃ x, (hull d).allows x := by
  cases l : d.low <;> cases h : d.high <;>
    simp [valid,before,hull,Domain.allows,l,h]
  · exact ⟨_,Int.le_refl _⟩
  · exact ⟨_,Int.le_refl _⟩
  · exact ⟨fun le => ⟨_,Int.le_refl _,le⟩,fun ⟨_,a,b⟩ => Int.le_trans a b⟩

private theorem intersect_left (a b c : Domain) :
    before (a.intersect b) c ↔ before a c ∧ before b c := by
  cases x : a.low <;> cases y : b.low <;> cases z : c.high <;>
    simp [before,Domain.intersect,Option.merge,x,y,z] <;> omega

private theorem intersect_right (a b c : Domain) :
    before a (b.intersect c) ↔ before a b ∧ before a c := by
  cases x : a.low <;> cases y : b.high <;> cases z : c.high <;>
    simp [before,Domain.intersect,Option.merge,x,y,z] <;> omega

private theorem valid_pull (a : Domain) (f : View) : valid (a.pull f) ↔ valid a := by
  cases b : f.reflected <;> cases l : a.low <;> cases h : a.high <;>
    simp [valid,before,Domain.pull,View.inverse,View.eval,b,l,h] <;> omega

private theorem plus_iff (a b : Domain) (x : Int) : (plus a b).allows x ↔
    (∀ l ∈ a.low, ∀ k ∈ b.low, l+k ≤ x) ∧
    (∀ h ∈ a.high, ∀ k ∈ b.high, x ≤ h+k) := by
  change ((∀ z ∈ (a.low.bind fun l => b.low.map (l+·)), z ≤ x) ∧
    (∀ z ∈ (a.high.bind fun h => b.high.map (h+·)), x ≤ z) ∧ x ∉ ([] : List Int)) ↔ _
  simp only [List.not_mem_nil,not_false_eq_true,and_true]
  apply and_congr
  · cases a.low <;> cases b.low <;> simp
  · cases a.high <;> cases b.high <;> simp

private theorem sum_peer (a b : Domain) (x : Int) :
    (plus a (neg b)).allows x ↔ before (a.pull ⟨false,x⟩) b ∧ before b (a.pull ⟨false,x⟩) := by
  rw [plus_iff]
  apply and_congr
  · cases l : a.low <;> cases h : b.high <;>
      simp [before,neg,Domain.pull,View.eval,View.inverse,l,h] <;> omega
  · cases h : a.high <;> cases l : b.low <;>
      simp [before,neg,Domain.pull,View.eval,View.inverse,h,l] <;> omega

private theorem difference_peer (a b : Domain) (x : Int) :
    (plus a b).allows x ↔ before b (a.pull ⟨true,x⟩) ∧ before (a.pull ⟨true,x⟩) b := by
  rw [plus_iff]
  apply and_congr
  · cases l : a.low <;> cases m : b.low <;>
      simp [before,Domain.pull,View.eval,View.inverse,l,m] <;> omega
  · cases h : a.high <;> cases m : b.high <;>
      simp [before,Domain.pull,View.eval,View.inverse,h,m] <;> omega

private theorem combined (a b : Domain) (x : Int) :
    (plus a b).half.allows x ↔
      before (a.pull ⟨false,x⟩) (b.pull ⟨true,x⟩) ∧ before (b.pull ⟨true,x⟩) (a.pull ⟨false,x⟩) := by
  rw [Domain.half_iff,plus_iff]
  apply and_congr
  · cases l : a.low <;> cases m : b.low <;>
      simp [before,Domain.pull,View.eval,View.inverse,l,m] <;> omega
  · cases h : a.high <;> cases m : b.high <;>
      simp [before,Domain.pull,View.eval,View.inverse,h,m] <;> omega

-- Every lower endpoint in the fiber must be below every upper endpoint.
-- The diagonal tests check consistency of the three input intervals.
-- The six cross tests are exactly the three projected intervals.
theorem project_iff (own : Domain) {peer sum delta : Domain}
    (yok : valid peer) (sok : valid sum) (dok : valid delta) (x : Int) :
    (project own peer sum delta).allows x ↔
      own.allows x ∧ ∃ y, (hull (fiber peer sum delta x)).allows y := by
  rw [← valid_iff]
  simp only [project,Domain.intersect_iff,sum_peer,difference_peer delta peer,combined,fiber,
    valid,intersect_left,intersect_right]
  have a := (valid_pull _ ⟨false,x⟩).mpr sok
  have b := (valid_pull _ ⟨true,x⟩).mpr dok
  unfold valid at a b yok
  grind

theorem complete (own peer sum delta : Domain) (x y : Int) :
    (project own peer sum delta).allows x ∧ (fiber peer sum delta x).allows y ↔
      own.allows x ∧ peer.allows y ∧ sum.allows (x+y) ∧ delta.allows (x-y) := by
  have bound {d : Domain} {z : Int} (h : d.allows z) : (hull d).allows z :=
    ⟨h.1,h.2.1,by simp [hull]⟩
  rw [fiber_iff]
  constructor
  · rintro ⟨hx,h⟩
    simp only [project,Domain.intersect_iff] at hx
    exact ⟨hx.1.1.1,h⟩
  · rintro ⟨hx,h⟩
    have ok {d : Domain} {z : Int} (a : d.allows z) : valid d := (valid_iff d).mpr ⟨z,bound a⟩
    exact ⟨(project_iff own (ok h.1) (ok h.2.1) (ok h.2.2) x).mpr
      ⟨hx,y,bound ((fiber_iff ..).mpr h)⟩,h⟩

private theorem own_ok {a b s d : Domain} {x : Int} (h : (project a b s d).allows x) :
    a.allows x := by
  simp only [project,Domain.intersect_iff] at h
  exact h.1.1.1

theorem both (a b s d : Domain) (x y : Int) :
    (project a b s d).allows x ∧ (project b a s (neg d)).allows y ∧
      s.allows (x+y) ∧ d.allows (x-y) ↔
    a.allows x ∧ b.allows y ∧ s.allows (x+y) ∧ d.allows (x-y) := by
  constructor
  · rintro ⟨hx,hy,rest⟩
    exact ⟨own_ok hx,own_ok hy,rest⟩
  · rintro ⟨hx,hy,hs,hd⟩
    have reverse : (neg d).allows (y-x) := by
      cases l : d.low <;> cases h : d.high <;>
        simp [neg,Domain.allows,l,h] at hd ⊢ <;> omega
    exact ⟨((complete ..).mpr ⟨hx,hy,hs,hd⟩).1,
      ((complete ..).mpr ⟨hy,hx,Int.add_comm x y ▸ hs,reverse⟩).1,hs,hd⟩

-- Drop no assignment to the original ports. Other pairs can intersect
-- further restrictions on the same coordinate without changing this law.
theorem original (f : Forest) (cs : List Comparison) (r : Assignment)
    (holds : ∀ c ∈ cs, c.holds (f.lift r)) (i j : Nat) {a b : Domain}
    (hi : a.allows (r i)) (hj : b.allows (r j)) :
    let gaps := cs.foldl (Comparison.addPair f) (fun _ => .unrestricted)
    let s := gaps ⟨i,j,true⟩
    let d := gaps ⟨i,j,false⟩
    (project a b s d).allows (r i) ∧ (project b a s (neg d)).allows (r j) := by
  have valid := (Comparison.all_pairs f cs (fun _ => .unrestricted) r).mpr
    ⟨fun _ => Domain.full _,holds⟩
  have hs := valid ⟨i,j,true⟩
  have hd := valid ⟨i,j,false⟩
  simp [Comparison.gapValue] at hs hd
  have ok := (both ..).mpr ⟨hi,hj,hs,hd⟩
  exact ⟨ok.1,ok.2.1⟩

theorem parity (s d x : Int) :
    (project .unrestricted .unrestricted (Projection.point s) (Projection.point d)).allows x ↔
    (s+d)%2 = 0 ∧ x = (s+d)/2 := by
  simp only [project,Domain.intersect_iff,Domain.half_iff,plus_iff,Domain.full]
  simp [Projection.point,Domain.unrestricted,neg]
  omega

-- With a single signed comparison, projecting a lower (upper) bound
-- reads just the matching endpoint of the peer, after reflection.
theorem single (a b d : Domain) (sum : Bool) (x : Int) :
    let peer := if sum then neg b else b
    let s := if sum then d else Domain.unrestricted
    let delta := if sum then Domain.unrestricted else d
    (project a b s delta).allows x ↔
      a.allows x ∧ (∀ l ∈ d.low, ∀ y ∈ peer.low, l+y ≤ x) ∧
        (∀ h ∈ d.high, ∀ y ∈ peer.high, x ≤ h+y) := by
  cases sum <;>
    simp only [project,Domain.intersect_iff,Domain.half_iff,plus_iff] <;>
    simp [Domain.unrestricted,neg]

#print axioms project_iff
#print axioms both
#print axioms original
#print axioms parity
#print axioms single

end No.AffineView.Pair
