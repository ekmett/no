import LFGround

/- The leading port requests the root. Every other request comes
   from a selected parent. Inactive sites consume their own address. -/
namespace No.LFRelative.Ground
open Select
set_option autoImplicit false

def decision (ss : Table) (p : Pick) (i : Nat) : Option Arm := do
  let s ← ss[i]?
  let some (j+1) := p.choices[i+1]? | none
  s.arms[j]?

structure Coherent (ss : Table) (p : Pick) : Prop where
  branch : p.branch = 0
  first : p.choices[0]? = some 0
  size : p.choices.length = ss.length + 1
  legal : ∀ i s, ss[i]? = some s → ∃ j, p.choices[i+1]? = some j ∧ j ≤ s.arms.length
  root : (decision ss p 0).isSome
  active : ∀ i s, ss[i]? = some s → i ≠ 0 →
    ((decision ss p i).isSome ↔ ∃ a, decision ss p s.parent = some a ∧ i ∈ a.kids)

variable {ss : Table} {p : Pick} {i : Nat} {s : Site} {a : Arm}

theorem decision_some :
    decision ss p i = some a ↔ ∃ t j, ss[i]? = some t ∧ p.choices[i+1]? = some (j+1) ∧
      t.arms[j]? = some a := by
  unfold decision
  cases h : ss[i]? with
  | none => simp
  | some s =>
    cases k : p.choices[i+1]? with
    | none => simp
    | some j => cases j <;> simp

variable {rs : List Rule} {level : Heights} {g j : Nat}

theorem decision_member (atSite : ss[i]? = some s) (picked : decision ss p i = some a) :
    a ∈ s.arms := by
  obtain ⟨u,_,h,_,hit⟩ := decision_some.mp picked
  cases Option.some.inj (h.symm.trans atSite)
  exact List.mem_of_getElem? hit

theorem decision_child (ok : Good rs level g ss) (picked : decision ss p i = some a)
    (kid : j ∈ a.kids) : ∃ v, ss[j]? = some v ∧ i < j ∧ v.parent = i := by
  obtain ⟨_,_,atSite,_,hit⟩ := decision_some.mp picked
  obtain ⟨v,hv,smaller,parent,_⟩ := ok.child atSite (List.mem_of_getElem? hit) kid
  exact ⟨v,hv,smaller,parent⟩

private theorem ordinal {xs : List Arm} (hit : a ∈ xs) : xs[xs.idxOf a]? = some a := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    by_cases eq : b = a
    · simp [eq]
    · have tail := ih ((List.mem_cons.mp hit).resolve_left (Ne.symm eq))
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,tail]

/-- A coherent partial choice of arms has a concrete ordinal at every site. -/
theorem choices {F : Nat → Option Arm}
    (legal : ∀ i a, F i = some a → ∃ s, ss[i]? = some s ∧ a ∈ s.arms)
    (root : (F 0).isSome) (act : ∀ i s, ss[i]? = some s → i ≠ 0 →
      ((F i).isSome ↔ ∃ a, F s.parent = some a ∧ i ∈ a.kids)) :
    ∃ p, Coherent ss p ∧ ∀ i, decision ss p i = F i := by
  let index := fun i : Nat => match ss[i]?, F i with
    | some t, some a => t.arms.idxOf a + 1
    | _,_ => 0
  let p : Pick := ⟨0,0::(List.range ss.length).map index⟩
  have value (i s) (h : ss[i]? = some s) : p.choices[i+1]? = some (index i) := by
    simp [p,List.getElem?_range (List.getElem?_eq_some_iff.mp h).choose]
  have mem (i : Nat) (s : Site) (a : Arm) (h : ss[i]? = some s) (hit : F i = some a) : a ∈ s.arms := by
    obtain ⟨_,atSite,found⟩ := legal i a hit
    cases Option.some.inj (h.symm.trans atSite)
    exact found
  have eq (i) : decision ss p i = F i := by
    cases atSite : ss[i]? with
    | none =>
      have off : F i = none := by
        cases e : F i with
        | none => rfl
        | some a => obtain ⟨_,h,_⟩ := legal i a e; simp [atSite] at h
      simp [decision,atSite,off]
    | some s =>
      cases hit : F i with
      | none => simp [decision,atSite,value i s atSite,index,hit]
      | some a =>
        exact decision_some.mpr
          ⟨s,_,atSite,by simp [value i s atSite,index,hit,atSite],ordinal (mem i s a atSite hit)⟩
  refine ⟨p,⟨rfl,rfl,by simp [p],?_,by rwa [eq],?_⟩,eq⟩
  · intro i s h
    refine ⟨_,value i s h,?_⟩
    cases hit : F i with
    | none => simp [index,h,hit]
    | some a =>
      simp only [index,h,hit]
      exact List.idxOf_lt_length_iff.mpr (mem i s a h hit)
  · simpa only [eq] using act

private theorem indexed {α : Type} (ps : List (List α)) (js : List Nat) (xs : List α) :
    selected ps js = some xs ↔ js.length = ps.length ∧ xs.length = ps.length ∧
      ∀ (k : Nat) (port : List α), ps[k]? = some port →
        ∃ j x, js[k]? = some j ∧ port[j]? = some x ∧ xs[k]? = some x := by
  induction ps generalizing js xs with
  | nil => cases js <;> cases xs <;> simp [selected]
  | cons port ps ih =>
    cases js with
    | nil => simp [selected]
    | cons j js =>
      cases xs with
      | nil => simp [selected,Option.bind_eq_some_iff]
      | cons x xs =>
        simp only [selected,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,List.cons.injEq,List.length_cons,Nat.succ.injEq]
        constructor
        · rintro ⟨_,hit,_,tail,rfl,rfl⟩
          obtain ⟨jl,xl,get⟩ := (ih js _).mp tail
          refine ⟨jl,xl,?_⟩
          rintro (_|i) row found
          · cases found
            exact ⟨_,_,rfl,hit,rfl⟩
          · exact get i row found
        · rintro ⟨jl,xl,get⟩
          obtain ⟨_,_,hj,hit,hx⟩ := get 0 port rfl
          cases hj; cases hx
          exact ⟨_,hit,_,(ih js xs).mpr ⟨jl,xl,fun i => get (i+1)⟩,rfl,rfl⟩

def pay (ss : Table) (p : Pick) (i : Nat) :=
  match decision ss p i with
  | none => [i]
  | some a => a.kids

section
variable (cost : Site → Arm → List Nat)

private def ports (ss : Table) :=
  [[0]] :: ss.zipIdx.map (fun (s,i) => [i] :: s.arms.map (cost s))

private theorem port (hit : ss[i]? = some s) :
    (ports cost ss)[i+1]? = some ([i] :: s.arms.map (cost s)) := by
  simp [ports,List.getElem?_zipIdx,hit]

variable (due : Nat → List Nat)
  (correct : ∀ i s, ss[i]? = some s →
    due i = match decision ss p i with | none => [i] | some a => cost s a)

include correct in
private theorem paid (hit : ss[i]? = some s) (digit : p.choices[i+1]? = some j)
    (small : j ≤ s.arms.length) :
    ([i] :: s.arms.map (cost s))[j]? = some (due i) := by
  rw [correct i s hit]
  cases j with
  | zero => simp [decision,hit,digit]
  | succ j =>
    rw [List.getElem?_cons_succ,List.getElem?_map]
    simp [decision,hit,digit,List.getElem?_eq_getElem (show j < s.arms.length from small)]

include correct in
private theorem picks {xs : List (List Nat)} :
    selected (ports cost ss) p.choices = some xs ↔
    p.choices[0]? = some 0 ∧ p.choices.length = ss.length+1 ∧
    (∀ i s, ss[i]? = some s → ∃ j, p.choices[i+1]? = some j ∧ j ≤ s.arms.length) ∧
    xs = [0] :: (List.range ss.length).map due := by
  have len : (ports cost ss).length = ss.length+1 := by simp [ports]
  rw [indexed,len]
  constructor
  · rintro ⟨size,xlen,next⟩
    obtain ⟨j,x,fst,hit,r⟩ := next 0 [[0]] rfl
    simp only [List.getElem?_singleton] at hit
    split at hit
    · rename_i z
      subst j
      cases hit
      have each (i : Nat) (s : Site) (h : ss[i]? = some s) :
          (∃ j, p.choices[i+1]? = some j ∧ j ≤ s.arms.length) ∧
          xs[i+1]? = some (due i) := by
        obtain ⟨j,y,digit,which,slot⟩ := next _ _ (port cost h)
        have inside : j ≤ s.arms.length := by
          have small := (List.getElem?_eq_some_iff.mp which).choose
          simp only [List.length_cons,List.length_map] at small
          omega
        exact ⟨⟨j,digit,inside⟩,slot.trans (which.symm.trans (paid cost due correct h digit inside))⟩
      refine ⟨fst,size,fun i s h => (each i s h).1,?_⟩
      apply List.ext_getElem?
      rintro (_|i)
      · exact r
      by_cases bound : i < ss.length
      · simpa [List.getElem?_range bound] using
          (each _ _ (List.getElem?_eq_getElem bound)).2
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]
    · contradiction
  · rintro ⟨fst,size,legal,rfl⟩
    refine ⟨size,by simp,?_⟩
    rintro (_|i) row known
    · cases known
      exact ⟨_,_,fst,rfl,rfl⟩
    have bound : i < ss.length := by
      have b := (List.getElem?_eq_some_iff.mp known).choose
      omega
    have atSite := List.getElem?_eq_getElem bound
    cases Option.some.inj (known.symm.trans (port cost atSite))
    obtain ⟨j,digit,small⟩ := legal _ _ atSite
    exact ⟨_,_,digit,paid cost due correct atSite digit small,by simp [List.getElem?_range bound]⟩

-- The choice ordinals are independent of the additional charges
-- carried by a selected arm.
include correct in
theorem valid_charges {n : Nat} :
    Valid n [[[0]] :: ss.zipIdx.map (fun (s,i) => [i] :: s.arms.map (cost s))] p ↔
    p.branch = 0 ∧ p.choices[0]? = some 0 ∧ p.choices.length = ss.length+1 ∧
    (∀ i s, ss[i]? = some s → ∃ j, p.choices[i+1]? = some j ∧ j ≤ s.arms.length) ∧
    (0 :: (List.range ss.length).flatMap due).Perm (List.range n) := by
  constructor
  · rintro ⟨rows,xs,slot,drawn,used⟩
    change [ports cost ss][p.branch]? = some rows at slot
    rw [List.getElem?_singleton] at slot
    split at slot
    · rename_i branch
      cases slot
      obtain ⟨first,size,legal,rfl⟩ := (picks cost due correct).mp drawn
      exact ⟨branch,first,size,legal,used⟩
    · contradiction
  · rintro ⟨branch,first,size,legal,used⟩
    exact ⟨ports cost ss,_,by rw [branch]; rfl,
      (picks cost due correct).mpr ⟨first,size,legal,rfl⟩,used⟩
end

theorem valid_activation :
    Valid ss.length (layout ss) p ↔
    p.branch = 0 ∧ p.choices[0]? = some 0 ∧ p.choices.length = ss.length+1 ∧
    (∀ i s, ss[i]? = some s → ∃ j, p.choices[i+1]? = some j ∧ j ≤ s.arms.length) ∧
    (0 :: (List.range ss.length).flatMap (pay ss p)).Perm (List.range ss.length) :=
  valid_charges (fun _ => Arm.kids) (pay ss p) (fun _ _ _ => rfl)

private def owner (ss : Table) (i : Nat) := (ss[i]?.map Site.parent).getD 0
private def Asked (ss : Table) (p : Pick) (i : Nat) :=
  ∃ a, decision ss p (owner ss i) = some a ∧ i ∈ a.kids

private theorem ask_bound (ok : Good rs level g ss) (request : Asked ss p i) :
    owner ss i < i ∧ i < ss.length := by
  obtain ⟨_,picked,kid⟩ := request
  obtain ⟨_,hit,smaller,_⟩ := decision_child ok picked kid
  exact ⟨smaller,(List.getElem?_eq_some_iff.mp hit).choose⟩

-- Good.child pins every incoming request to the declared parent.
-- Good.nodup makes the request contribute exactly one occurrence,
-- even when other alternatives of that parent share this child.
open Classical in
private theorem count_one (ok : Good rs level g ss) (p : Pick) (i j : Nat) :
    (pay ss p j).count i =
      (if j = i ∧ decision ss p i = none then 1 else 0) +
      (if j = owner ss i ∧ Asked ss p i then 1 else 0) := by
  cases act : decision ss p j with
  | none =>
    have notAsked : ¬ (j = owner ss i ∧ Asked ss p i) := by
      rintro ⟨same,_,h,_⟩
      rw [← same,act] at h
      contradiction
    rw [if_neg notAsked]
    by_cases hit : j = i
    · subst j; simp [pay,act]
    · simp [pay,act,hit]
  | some a =>
    obtain ⟨_,_,atSite,_,arm⟩ := decision_some.mp act
    have unique := ok.nodup atSite (List.mem_of_getElem? arm)
    have on : ¬ (j = i ∧ decision ss p i = none) := by
      rintro ⟨rfl,h⟩; simp [act] at h
    have iff : i ∈ a.kids ↔ j = owner ss i ∧ Asked ss p i := by
      constructor
      · intro kid
        obtain ⟨_,h,_,same⟩ := decision_child ok act kid
        simp only [Asked,owner,h,Option.map_some,Option.getD_some,same]
        exact ⟨trivial,a,act,kid⟩
      · rintro ⟨same,b,h,kid⟩
        rw [← same,act] at h
        cases h
        exact kid
    rw [pay,act,if_neg on,Nat.zero_add]
    simp only [unique.count,iff]

open Classical in
private theorem count_rows (ok : Good rs level g ss) (p : Pick) (i : Nat) (js : List Nat) :
    (js.flatMap (pay ss p)).count i =
      (if decision ss p i = none then js.count i else 0) +
      (if Asked ss p i then js.count (owner ss i) else 0) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons,List.count_append,ih,count_one ok]
    simp only [List.count_cons,beq_iff_eq]
    by_cases off : decision ss p i = none <;> by_cases ask : Asked ss p i <;>
      simp [off,ask] <;> omega

private theorem balanced (ok : Good rs level g ss) (p : Pick) (i : Nat) :
    (0 :: (List.range ss.length).flatMap (pay ss p)).count i = (List.range ss.length).count i ↔
    ((decision ss p i).isSome ↔ i = 0 ∨ Asked ss p i) := by
  classical
  have zero : 0 < ss.length := by
    obtain ⟨_,hit,_⟩ := ok.root
    exact (List.getElem?_eq_some_iff.mp hit).choose
  rw [List.count_cons,count_rows ok]
  by_cases asked : Asked ss p i
  · obtain ⟨lt,bound⟩ := ask_bound ok asked
    have nz : i ≠ 0 := by omega
    have small := Nat.lt_trans lt bound
    simp [asked,List.count_range,bound,small,Ne.symm nz,Option.isSome_iff_ne_none]
  by_cases bound : i < ss.length
  · by_cases z : i = 0
    · subst i
      simp [asked,List.count_range,zero,Option.isSome_iff_ne_none,Nat.add_comm]
    · simp [asked,List.count_range,bound,z,Ne.symm z,Option.isSome_iff_ne_none]
  · have off : decision ss p i = none := by
      simp [decision,List.getElem?_eq_none (Nat.le_of_not_gt bound)]
    have nz : i ≠ 0 := by omega
    simp [off,asked,List.count_range,bound,nz,Ne.symm nz]

/-- The selector pays exactly once per activation address precisely
    when the root and the requested children are the only live sites. -/
theorem valid_iff (ok : Good rs level g ss) :
    Valid ss.length (layout ss) p ↔ Coherent ss p := by
  rw [valid_activation]
  constructor
  · rintro ⟨branch,first,size,legal,used⟩
    have active (i) := (balanced ok p i).mp (List.perm_iff_count.mp used i)
    refine ⟨branch,first,size,legal,(active 0).mpr (.inl rfl),?_⟩
    intro i s hit nz
    simpa only [Asked,owner,hit,Option.map_some,Option.getD_some,nz,false_or] using active i
  · intro coh
    refine ⟨coh.branch,coh.first,coh.size,coh.legal,?_⟩
    apply List.perm_iff_count.mpr
    intro i
    apply (balanced ok p i).mpr
    by_cases z : i = 0
    · subst i; exact iff_of_true coh.root (.inl rfl)
    cases hit : ss[i]? with
    | none =>
      have absent : ¬Asked ss p i := by
        intro asked
        exact Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hit) (ask_bound ok asked).2
      simp [decision,hit,z,absent]
    | some s => simpa [Asked,owner,hit,z] using coh.active i s hit z

#print axioms decision_some
#print axioms decision_member
#print axioms decision_child
#print axioms choices
#print axioms valid_charges
#print axioms valid_activation
#print axioms valid_iff
end No.LFRelative.Ground
