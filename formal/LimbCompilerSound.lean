import LimbCompiler
import LimbEmitBounds
import LimbEmitSound
import LimbLayoutSound
import PlanLayout

/- The digit and complement bank determines a logical assignment. The gate
   blocks then determine the complete scratch region. Both directions use
   the same offsets and each block reads the original physical record. -/

namespace No
set_option autoImplicit false
open Record (Plan Slots Binds values)
open LimbDigits
open LimbLayout

private theorem bounds_inside (w N : Nat) (room : 6 ≤ N) (slots : Slots) (i b : Nat)
    (aBound : i+slots.length*count w ≤ N) (bBound : b+slots.count none*count w ≤ N) :
    ∀ g ∈ bounds w slots i b, ∀ j ∈ g.reads, j < N := by
  induction slots generalizing i b with
  | nil => simp [bounds]
  | cons x slots ih =>
    simp only [List.length_cons,Nat.succ_mul] at aBound
    cases x with
    | some k =>
      simp at bBound
      exact ih (i+count w) b (by omega) bBound
    | none =>
      simp [Nat.succ_mul] at bBound
      intro g mem j read
      rcases List.mem_append.mp mem with dig | rest
      · obtain ⟨t,lt,rfl⟩ := List.mem_map.mp dig
        replace lt := List.mem_range.mp lt
        simp [Gate.reads] at read
        split at read <;> omega
      · exact ih (i+count w) (b+count w) (by omega) (by omega) g rest j read

theorem LimbLayout.boundGates_inside (w : Nat) (slots : Slots) :
    ∀ g ∈ boundGates w slots, ∀ i ∈ g.reads, i < (front w slots).length := by
  rw [front_length]
  exact bounds_inside w _ (by omega) slots _ _ (by omega) (by omega)

namespace LimbCompiler

theorem cost_cons (m : Nat) (g : Gate) (gs : List Gate) :
    cost m (g::gs) = LimbEmit.cost m g + cost m gs := by simp [cost]

theorem scratch_length (m : Nat) (w : Values) (gs : List Gate) :
    (scratch m w gs).length = cost m gs := by
  induction gs with
  | nil => simp [scratch,cost]
  | cons g gs ih =>
    unfold scratch at *
    simp only [List.flatMap_cons,List.length_append,LimbEmit.aux_length,ih,cost_cons]

theorem blocks_inside {m i n : Nat} {gs : List Gate}
    (ring : ∀ g ∈ gs, Compare.Ring g) (start : 6+n*m ≤ i)
    (scope : ∀ g ∈ gs, ∀ j ∈ g.reads, j < n) :
    ∀ op ∈ blocks m i gs, ∀ j ∈ op.reads, j < i+cost m gs := by
  induction gs generalizing i with
  | nil => simp [blocks]
  | cons g gs ih =>
    simp only [List.forall_mem_cons] at ring scope
    rw [cost_cons,← Nat.add_assoc]
    intro op mem j hit
    rcases List.mem_append.mp mem with head | tail
    · exact Nat.lt_of_lt_of_le (LimbEmit.inside ring.1 start scope.1 op head j hit)
        (Nat.le_add_right _ _)
    · exact ih ring.2 (by omega) scope.2 op tail j hit

theorem scratch_fits {m : Nat} {w : Values} {gs : List Gate} (size : 1 ≤ m ∧ m ≤ 5)
    (ring : ∀ g ∈ gs, Compare.Ring g) : ∀ x ∈ scratch m w gs, x < 2^240 := by
  intro x hit
  obtain ⟨g,mem,aux⟩ := List.mem_flatMap.mp hit
  exact LimbEmit.fits size (ring _ mem) x aux

private theorem limbs {w : Nat} (size : 0 < w ∧ w ≤ 512) :
    1 ≤ count w ∧ count w ≤ 5 := ⟨positive size.1,count_le size.2⟩

theorem blocks_exact {w : Nat} {xs : List Nat} {v : Values} {gs : List Gate}
    (size : 0 < w ∧ w ≤ 512) (ring : ∀ g ∈ gs, Compare.Ring g)
    (scope : ∀ g ∈ gs, ∀ j ∈ g.reads, j < xs.length) (fit : ∀ x ∈ xs, x < 2^w)
    (agree : Matches w xs v) (i : Nat) :
    Accept (blocks (count w) i gs) v ↔
      Accept gs (values xs) ∧ Compare.Stores v i (scratch (count w) (values xs) gs) := by
  obtain ⟨zero,one,B,last,digits⟩ := agree
  have small (j) (lt : j < xs.length) : values xs j < base^count w := by
    simp only [values,List.getElem?_toArray,List.getElem?_eq_getElem lt,Option.getD_some]
    exact Nat.lt_of_lt_of_le (fit _ (List.getElem_mem lt)) two_le
  induction gs generalizing i with
  | nil => simp [blocks,scratch,Accept,Compare.Stores]
  | cons g gs ih =>
    simp only [List.forall_mem_cons] at ring scope
    rw [blocks,independent]
    refine (and_congr (LimbEmit.exact_iff (limbs size) ring.1 zero one B last
      (fun j hj => digits j (scope.1 j hj)) (fun j hj => small j (scope.1 j hj)))
      (ih ring.2 scope.2 _)).trans ?_
    simp only [scratch,List.flatMap_cons,Compare.stores_append,LimbEmit.aux_length,
      Accept,List.forall_mem_cons]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

private theorem stores {xs ys zs : List Nat} :
    let v := values (xs ++ ys ++ zs)
    Compare.Stores v 0 xs ∧ Compare.Stores v xs.length ys := by
  have actual (ws : List Nat) : Compare.Stores (values ws) 0 ws := by
    rw [Compare.stores_values]
    intro j hj
    simp [values,List.getElem?_eq_getElem hj]
  have all := actual (xs ++ ys ++ zs)
  rw [Compare.stores_append,Compare.stores_append,Nat.zero_add] at all
  exact all.1

theorem rawLayout_scope {r : Plan} (text : String)
    (ring : ∀ g ∈ r.gates, Compare.Ring g)
    (scope : ∀ g ∈ r.gates, ∀ j ∈ g.reads, j < r.slots.length) :
    ∀ g ∈ (rawLayout text r).gates, ∀ i ∈ g.reads, i < (rawLayout text r).slots.length := by
  have start : 6+r.slots.length * count r.width ≤ (front r.width r.slots).length := by
    rw [front_length]
    exact Nat.le_add_right _ _
  simp only [rawLayout,List.length_append,List.length_replicate]
  intro g mem i hit
  rcases List.mem_append.mp mem with head | tail
  · have := boundGates_inside _ _ g head i hit
    omega
  · have := blocks_inside ring start scope g tail i hit
    omega

open PermutationTape (bind_append variableCells public_bind)

theorem rawLayout_forward {text : String} {r : Plan} {ins xs : List Nat}
    (bound : text.utf8ByteSize ≤ 262144) (size : 0 < r.width ∧ r.width ≤ 512)
    (ring : ∀ g ∈ r.gates, Compare.Ring g)
    (bind : Binds r.slots ins xs) (fit : Record.InRange r xs) (ok : Accept r.gates (values xs)) :
    Record.check (rawLayout text r)
      (inputs r.width ins ++ scratch (count r.width) (values xs) r.gates) = true := by
  obtain ⟨bank,small,read⟩ := open_forward size bind fit.1
  let aux := scratch (count r.width) (values xs) r.gates
  have placement := bind_append (bind_append bank (variableCells aux))
    (public_bind (LimbSuffix.words text))
  rw [List.append_nil,show aux.length = _ from scratch_length _ _ _] at placement
  refine Record.check_iff.mpr ⟨_,placement,⟨?_,?_⟩,?_⟩
  · rw [List.forall_mem_append,List.forall_mem_append]
    exact ⟨⟨small,scratch_fits (limbs size) ring⟩,LimbSuffix.words_bound bound⟩
  · rw [placement.width]
    exact rawLayout_scope text ring (by rw [← bind.width]; exact fit.2)
  · obtain ⟨A,B⟩ := stores (xs := cells r.width xs ins) (ys := aux)
      (zs := LimbSuffix.words text)
    obtain ⟨protection,agree⟩ := read _ A
    rw [bank.width] at B
    exact (independent _).mpr ⟨protection,(blocks_exact size ring fit.2 fit.1 agree _).mpr ⟨ok,B⟩⟩

theorem rawLayout_backward {text : String} {r : Plan} {data : List Nat}
    (size : 0 < r.width ∧ r.width ≤ 512) (ring : ∀ g ∈ r.gates, Compare.Ring g)
    (scope : ∀ g ∈ r.gates, ∀ j ∈ g.reads, j < r.slots.length)
    (literals : ∀ k, some k ∈ r.slots → k < 2^r.width)
    (ok : Record.check (rawLayout text r) data = true) :
    ∃ ins xs, Binds r.slots ins xs ∧ Record.check r ins = true ∧
      data = inputs r.width ins ++ scratch (count r.width) (values xs) r.gates := by
  obtain ⟨ys,bind,_,accepted⟩ := Record.check_iff.mp ok
  let ws := front r.width r.slots
  let aux := data.drop (ws.count none)
  have fixed := public_bind (LimbSuffix.words text)
  have len : aux.length = cost (count r.width) r.gates := by
    have total := Compare.count bind
    have zero : (LimbSuffix.slots text).count none = 0 := (Compare.count fixed).symm
    simp only [rawLayout,List.count_append,zero,List.count_replicate] at total
    simp [aux,List.length_drop,ws,total]
  have bank : Binds ws (data.take (ws.count none)) (ys.take ws.length) := by
    simp only [rawLayout,List.append_assoc] at bind
    exact Compare.take_binding bind
  have placement := bind_append (bind_append bank (variableCells aux)) fixed
  rw [List.append_nil,len,show data.take (ws.count none) ++ aux = data from
    List.take_append_drop ..] at placement
  have same := bind.unique placement
  rw [same] at accepted
  obtain ⟨protection,checks⟩ := (independent _).mp accepted
  obtain ⟨A,B⟩ := stores (xs := ys.take ws.length) (ys := aux) (zs := LimbSuffix.words text)
  obtain ⟨ins,xs,bound,fit,agree,original⟩ := open_backward size literals bank _ A protection
  have reads : ∀ g ∈ r.gates, ∀ j ∈ g.reads, j < xs.length := by rw [bound.width]; exact scope
  obtain ⟨good,scr⟩ := (blocks_exact size ring reads fit agree _).mp checks
  rw [bank.width] at B
  have unique := Compare.unique B scr (len.trans (scratch_length _ _ _).symm)
  refine ⟨ins,xs,bound,Record.check_iff.mpr ⟨_,bound,⟨fit,reads⟩,good⟩,?_⟩
  rw [← original,← unique]
  exact (List.take_append_drop ..).symm

private theorem scratch_eq {x y : Values} {gs : List Gate} (m : Nat)
    (eq : ∀ g ∈ gs, ∀ j ∈ g.reads, x j = y j) :
    scratch m x gs = scratch m y gs := by
  unfold scratch
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp eq
    rw [List.flatMap_cons,List.flatMap_cons,ih tail]
    cases g <;> simp [Gate.reads] at here <;> simp [LimbEmit.aux] <;> rw [here.1,here.2.1]

open LimbSuffix (effective)

private theorem effective_size (text : String) {r : Plan} (size : 0 < r.width ∧ r.width ≤ 512) :
    0 < (effective text r).width ∧ (effective text r).width ≤ 512 :=
  ⟨LimbSuffix.effective_pos text size.1,Nat.le_trans (LimbSuffix.effective_width_le text r) size.2⟩

theorem layout_scope {r : Plan} (text : String)
    (ring : ∀ g ∈ r.gates, Compare.Ring g)
    (scope : ∀ g ∈ r.gates, ∀ j ∈ g.reads, j < r.slots.length) :
    ∀ g ∈ (layout text r).gates, ∀ i ∈ g.reads, i < (layout text r).slots.length := by
  have h := LimbSuffix.selected_keeps text r
  exact rawLayout_scope text (by rw [LimbSuffix.effective_gates]; exact ring) (h.scope scope)

theorem layout_forward {text : String} {r : Plan} {ins xs : List Nat}
    (bound : text.utf8ByteSize ≤ 262144) (size : 0 < r.width ∧ r.width ≤ 512)
    (ring : ∀ g ∈ r.gates, Compare.Ring g)
    (bind : Binds r.slots ins xs) (fit : Record.InRange r xs) (ok : Accept r.gates (values xs)) :
    Record.check (layout text r) (inputs (effective text r).width ins ++
      scratch (count (effective text r).width) (values xs) r.gates) = true := by
  have h := LimbSuffix.selected_keeps text r
  -- Only a checked prefix justifies the tighter bound on its cells.
  have prefixOk : Record.check (LimbSuffix.selected text r) ins = true := Record.check_iff.mpr
    ⟨_,h.take bind,h.range bind fit,h.accept bind fit ok⟩
  obtain ⟨ys,short,ready,accepted⟩ := Record.check_iff.mp
    ((LimbSuffix.effective_check text r ins).mp prefixOk)
  have pass := rawLayout_forward (r := effective text r) bound (effective_size text size)
    (by rw [LimbSuffix.effective_gates]; exact ring) short ready accepted
  rw [LimbSuffix.effective_gates,← scratch_eq _ (h.reads (bind.width ▸ fit.2) bind short)] at pass
  exact pass

theorem layout_backward {text : String} {r : Plan} {data : List Nat}
    (size : 0 < r.width ∧ r.width ≤ 512) (ring : ∀ g ∈ r.gates, Compare.Ring g)
    (scope : ∀ g ∈ r.gates, ∀ j ∈ g.reads, j < r.slots.length)
    (literals : ∀ k, some k ∈ r.slots → k < 2^r.width)
    (ok : Record.check (layout text r) data = true) :
    ∃ ins xs, Binds r.slots ins xs ∧ Record.check r ins = true ∧
      data = inputs (effective text r).width ins ++
        scratch (count (effective text r).width) (values xs) r.gates := by
  have h := LimbSuffix.selected_keeps text r
  obtain ⟨ins,ys,short,checked,eq⟩ := rawLayout_backward (r := effective text r)
    (text := text) (effective_size text size) (by rw [LimbSuffix.effective_gates]; exact ring)
    (h.scope scope) (LimbSuffix.effective_literals text literals) ok
  obtain ⟨xs,full⟩ := h.extend short
  have prefixOk := (LimbSuffix.effective_check text r ins).mpr checked
  refine ⟨ins,xs,full,(h.check_iff scope literals).mpr prefixOk,?_⟩
  rw [eq,LimbSuffix.effective_gates,scratch_eq _ (h.reads scope full short)]

variable {text : String} {p : Plan}

private theorem compiled_ring (p : Plan) :
    ∀ g ∈ (Compare.compile p).gates, Compare.Ring g :=
  Compare.ring p.slots.length (p.slots.length + 2) p.gates

private theorem encoded (t : Target text p) {ins full xs : List Nat}
    (expand : Compare.expand p ins = some full)
    (bind : Binds (Compare.compile p).slots full xs) :
    t.encode ins = some (inputs (effective text (Compare.compile p)).width full ++
      scratch (count (effective text (Compare.compile p)).width) (values xs) (Compare.compile p).gates) := by
  simp [Target.encode,expand,Record.fill_iff.mpr bind,t.chosen]

/-- Every valid source assignment produces a checked physical record. -/
theorem Target.total (t : Target text p) (_parsed : TextRecord.decodePlan text = some p)
    {xs : List Nat} (ok : Record.check p xs = true) :
    ∃ ys, t.encode xs = some ys ∧ Record.check t.plan ys = true := by
  obtain ⟨bound,size⟩ := LimbSuffix.admit_valid t.admitted
  obtain ⟨vs,bind,fit,_⟩ := Record.check_iff.mp ok
  have ready := Record.prepare_iff.mpr (And.intro bind fit)
  have pos : 0 < p.width := size.1
  have expanded := (Compare.compile_iff ready pos (Compare.witness (values vs) p.gates)).mpr
    ⟨ok,rfl⟩
  obtain ⟨_,assigned,ranges,good⟩ := Record.check_iff.mp expanded
  refine ⟨_,encoded t (Compare.expand_iff.mpr ⟨vs,ready,pos,ok,rfl⟩) assigned,?_⟩
  rw [t.built]
  exact layout_forward bound size (compiled_ring p) assigned ranges good

/-- Reflection recovers the entire record, including complement and carry cells.
    The comparison compiler then recovers the original private inputs. -/
theorem Target.reflect (t : Target text p) (parsed : TextRecord.decodePlan text = some p)
    {ys : List Nat} (ok : Record.check t.plan ys = true) :
    ∃ xs, Record.check p xs = true ∧ t.encode xs = some ys := by
  have size := (LimbSuffix.admit_valid t.admitted).2
  have rendered : TextRecord.decodePlan (Compare.render (Compare.compile p)) =
      some (Compare.compile p) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (LimbSuffix.admit_supported t.admitted)).2
  rw [t.built] at ok
  obtain ⟨full,_,bind,checked,rfl⟩ := layout_backward size (compiled_ring p)
    (TextRecord.decoded_scope rendered) (TextRecord.decoded_literal rendered) ok
  have expand := Compare.recover_expansion (TextRecord.decoded_scope parsed) size.1 checked
  obtain ⟨_,_,_,valid,_⟩ := Compare.expand_iff.mp expand
  exact ⟨_,valid,encoded t expand bind⟩

#print axioms cost_cons
#print axioms boundGates_inside
#print axioms blocks_inside
#print axioms scratch_fits
#print axioms scratch_length
#print axioms blocks_exact
#print axioms layout_scope
#print axioms layout_forward
#print axioms layout_backward
#print axioms Target.total
#print axioms Target.reflect
end LimbCompiler
end No
