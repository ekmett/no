import RangePreference

/- An address for an entire finite request trace. All cells in a
   valid uniform or weighted menu have positive width. A single replay
   might have committed to some later choices already, so retain all
   possible addresses for every intermediate cell. -/
namespace No.RangeBound.Address
set_option autoImplicit false
open Window (Bits scan)
open Preference

def Legal (rs : List Request) := ∀ r ∈ rs, r.valid ∧ r.index < r.count

private def Full (w : Window) := w.a = w.low ∧ w.b = w.high

private theorem full_settle {w : Window} (f : Full w) (k : Nat) :
    Full (w.settle k) ∧ (w.settle k).depth ≤ w.depth + k := by
  induction k generalizing w with
  | zero => exact ⟨f,Nat.le_refl _⟩
  | succ k ih =>
    rw [Window.settle]
    cases w.shift with
    | none => exact ⟨f,Nat.le_add_right _ _⟩
    | some base =>
      have g : Full (w.move base) := by simp [Full,Window.move,f.1,f.2]
      obtain ⟨ok,le⟩ := ih g
      rw [Window.depth_move] at le
      exact ⟨ok,by dsimp; omega⟩

variable {past : List Request} {w v : Window} {r : Request} {input : Bits}

private theorem force (hit : replay input past = some ⟨v,input,[]⟩) (valid : r.valid)
    (many : r.count ≠ 1) {x : Nat} (here : Contains v x)
    (slot : r.index < r.count ∧ r.boundary v r.index ≤ x ∧ x < r.boundary v (r.index+1)) :
    ∃ t, Same v t ∧ Contains t x ∧
      Exact [] (past ++ [r]) { t with
        low := r.boundary v r.index, high := r.boundary v (r.index+1) }.renormalize := by
  have ok := replayed hit
  obtain ⟨more,chosen,used,point⟩ := finish ok.range (r.partition valid ok.room) here slot
  exact ⟨_,scan_same _ _ _ _,point,input ++ more,List.nil_prefix,by
    rw [replay,List.foldlM_append]
    have ext := replay_more hit more
    unfold replay at ext
    rw [ext]
    simp [extend,Cursor.take,valid,many,chosen,used,Window.Read.state,Window.Read.target]⟩

private theorem child (c : Covered [] past w) (f : Full w)
    (valid : r.valid) (inside : r.index < r.count) :
    ∃ t, Covered [] (past ++ [r]) t ∧ Full t ∧ t.depth ≤ w.depth + 32 := by
  by_cases one : r.count = 1
  · have z : r.index = 0 := by omega
    refine ⟨w,⟨c.bounds,c.room,?_⟩,f,by omega⟩
    intro x h
    obtain ⟨v,s,point,bs,p,hit⟩ := c.cover x h
    refine ⟨v,s,point,bs,p,?_⟩
    rw [replay,List.foldlM_append]
    unfold replay at hit
    simp [hit,Cursor.take,valid,one,z]
  have part := r.partition valid c.room
  let a := r.boundary w r.index
  let b := r.boundary w (r.index+1)
  have low : w.low ≤ a := by
    dsimp [a]
    by_cases e : r.index = 0
    · rw [e,part.first]; exact Nat.le_refl _
    have := part.strict (show 0 < r.index by omega) (Nat.le_of_lt inside)
    rw [part.first] at this
    omega
  have high : b ≤ w.high := by
    dsimp [b]
    by_cases e : r.index+1 = r.count
    · rw [e,part.last]; exact Nat.le_refl _
    have := part.strict (show r.index+1 < r.count by omega) (Nat.le_refl _)
    rw [part.last] at this
    omega
  let t := {w with low := a, high := b, a := a, b := b}
  have fit : Bounds t :=
    ⟨Nat.le_refl _,part.rises _ inside,Nat.le_refl _,Nat.le_trans high c.bounds.2.2.2⟩
  have cov : Covers t (fun u => Exact [] (past ++ [r]) (u.settle 32)) := by
    intro x h
    change a ≤ x ∧ x < b at h
    have orig : Contains w x := by unfold Contains; rw [f.1,f.2]; omega
    obtain ⟨v,s,point,_,_,hit⟩ := c.cover x orig
    have eq : r.boundary v = r.boundary w := by unfold Request.boundary; rw [s.1,s.2.1]
    obtain ⟨u,su,kept,addr⟩ := force hit valid one point (by rw [eq]; exact ⟨inside,h⟩)
    rw [eq] at addr
    exact ⟨{u with low := a, high := b},⟨rfl,rfl,s.2.2.1.trans su.2.2.1,s.2.2.2.trans su.2.2.2⟩,kept,addr⟩
  obtain ⟨ok,cover⟩ := rescale 32 (P := Exact [] (past ++ [r])) fit cov
  obtain ⟨_,s,_,_,_,hit⟩ := cover _ ⟨Nat.le_refl _,ok.2.1⟩
  refine ⟨_,⟨ok,?_,cover⟩,full_settle (w:=t) ⟨rfl,rfl⟩ 32⟩
  rw [s.1,s.2.1]
  exact (replayed hit).room

private theorem follow (c : Covered [] past w) (f : Full w)
    {rs : List Request} (legal : Legal rs) :
    ∃ t, Covered [] (past ++ rs) t ∧ t.depth ≤ w.depth + 32*rs.length := by
  induction rs generalizing past w with
  | nil => exact ⟨w,by simpa using c,by simp⟩
  | cons r rs ih =>
    obtain ⟨ok,h⟩ := legal r (by simp)
    obtain ⟨v,c',f',le⟩ := child c f ok h
    obtain ⟨t,d,bound⟩ := ih c' f' (fun i m => legal i (by simp [m]))
    refine ⟨t,by simpa using d,?_⟩
    rw [List.length_cons]
    omega

theorem address {rs : List Request} (legal : Legal rs) :
    ∃ (input : Bits) (v : Window), input.length ≤ 32*(rs.length+1) ∧
      ∀ tail : Bits, replay (input ++ tail) rs = some ⟨v,input,tail⟩ := by
  have root : Covered [] [] Window.root :=
    ⟨Window.start.bounds,by decide,fun _ h => ⟨_,⟨rfl,rfl,rfl,rfl⟩,h,[],List.prefix_rfl,rfl⟩⟩
  obtain ⟨w,c,bound⟩ := follow root ⟨rfl,rfl⟩ legal
  obtain ⟨v,s,_,bs,_,hit⟩ := c.cover _ ⟨Nat.le_refl _,c.bounds.2.1⟩
  rw [List.nil_append] at hit
  have len : bs.length ≤ v.depth := (replayed hit).range.room
  change w.depth ≤ 32 + _ at bound
  rw [Window.depth,s.2.2.1,s.2.2.2] at bound
  refine ⟨bs,v,?_,fun tail => replay_more hit tail⟩
  unfold Window.depth at len
  omega

-- A zero-weight predecessor still has its reserved unit cell.
-- A singleton and two binary requests follow it before the suffix.
#guard Id.run do
  let bits := List.replicate 32 false ++ [true,false,true]
  let rs : List Request := [⟨2,[0,1],0⟩,⟨1,[],0⟩,⟨2,[],1⟩,⟨2,[],0⟩]
  let some s := replay bits rs | return false
  return s.used.length == 34 && s.rest == [true]

#print axioms address
end No.RangeBound.Address
