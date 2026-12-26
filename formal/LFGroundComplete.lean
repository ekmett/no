import LFGroundCallerSound
import LFGroundProduct
import LFGroundCharges

/- Record the chosen arm at every occurrence in a derivation. Parent
   pointers make these assignments functional even when siblings need
   the same LF type. The argument order stays in the arm's child list. -/
namespace No.LFRelative.Ground
set_option autoImplicit false
open Explicit (Raw)
open Select (Pick)
open Open (Paid useAt used)

variable {rs : List Rule} {level : Heights} {g : Nat} {ss : Table}

private abbrev Assignments := List (Nat × Arm)

private structure Requests (ss : Table) (roots : List Nat) (xs : Assignments) : Prop where
  legal : ∀ e ∈ xs, ∃ s, ss[e.1]? = some s ∧ e.2 ∈ s.arms
  balance : (xs.map Prod.fst).Perm (roots ++ xs.flatMap (·.2.kids))

variable {xs ys : Assignments}

private theorem Requests.append {i : Nat} {js : List Nat}
    (left : Requests ss [i] xs) (right : Requests ss js ys) :
    Requests ss (i::js) (xs ++ ys) := by
  constructor
  · intro e mem
    exact (List.mem_append.mp mem).elim (left.legal e) (right.legal e)
  · rw [List.map_append,List.flatMap_append]
    apply (left.balance.append right.balance).trans
    simp only [List.cons_append,List.nil_append,List.perm_cons]
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

private theorem Requests.node {i : Nat} {s : Site} {a : Arm}
    (site : ss[i]? = some s) (arm : a ∈ s.arms) (kids : Requests ss a.kids xs) :
    Requests ss [i] ((i,a)::xs) := by
  constructor
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨s,site,arm⟩
    exact kids.legal _ later
  · exact kids.balance.cons i

-- Each occurrence of a child can be charged to its unique parent.
private theorem child_count (good : Good rs level g ss)
    (legal : ∀ e ∈ xs, ∃ s, ss[e.1]? = some s ∧ e.2 ∈ s.arms)
    {j : Nat} {s : Site} (site : ss[j]? = some s) :
    (xs.flatMap (·.2.kids)).count j ≤ (xs.map Prod.fst).count s.parent := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons e xs ih =>
    obtain ⟨⟨_,found,arm⟩,later⟩ := List.forall_mem_cons.mp legal
    have bound := ih later
    rw [List.flatMap_cons,List.count_append,List.map_cons,List.count_cons,Nat.add_comm]
    apply Nat.add_le_add bound
    by_cases mem : j ∈ e.2.kids
    · obtain ⟨_,hit,_,parent,_⟩ := good.child found arm mem
      cases Option.some.inj (hit.symm.trans site)
      rw [if_pos (beq_iff_eq.mpr parent.symm)]
      exact List.nodup_iff_count.mp (good.nodup found arm) j
    · rw [List.count_eq_zero_of_not_mem mem]
      exact Nat.zero_le _

private theorem Requests.unique (req : Requests ss [0] xs)
    (good : Good rs level g ss) : (xs.map Prod.fst).Nodup := by
  apply List.nodup_iff_count.mpr
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [req.balance.count_eq,List.count_append]
    by_cases mem : j ∈ xs.flatMap (·.2.kids)
    · obtain ⟨e,hit,child⟩ := List.mem_flatMap.mp mem
      obtain ⟨_,found,arm⟩ := req.legal e hit
      obtain ⟨s,site,lt,parent,_⟩ := good.child found arm child
      rw [List.count_eq_zero_of_not_mem (show j ∉ [0] by simp; omega),Nat.zero_add]
      exact Nat.le_trans (child_count good req.legal site) (ih s.parent (parent.symm ▸ lt))
    · rw [List.count_eq_zero_of_not_mem mem,Nat.add_zero]
      exact List.nodup_iff_count.mp (by simp) _

private theorem binding (nd : (xs.map Prod.fst).Nodup) {i : Nat} {a : Arm} :
    xs.lookup i = some a ↔ (i,a) ∈ xs := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨j,b⟩ := e
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    by_cases eq : i = j
    · subst j
      have absent : (i,a) ∉ xs := fun hit => fresh (List.mem_map.mpr ⟨(i,a),hit,rfl⟩)
      simp [absent,eq_comm]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,eq,ih rest]

private def Agrees (ss : Table) (xs : Assignments) (p : Pick) :=
  ∀ e ∈ xs, decision ss p e.1 = some e.2

private theorem Requests.choose (req : Requests ss [0] xs) (good : Good rs level g ss) :
    ∃ p, Coherent ss p ∧ Agrees ss xs p ∧ ∀ i, decision ss p i = xs.lookup i := by
  have nd := req.unique good
  have domain (i) : (xs.lookup i).isSome ↔ i ∈ [0] ++ xs.flatMap (·.2.kids) := by
    rw [← req.balance.mem_iff,Option.isSome_iff_exists,List.mem_map]
    constructor
    · rintro ⟨a,hit⟩
      exact ⟨(i,a),(binding nd).mp hit,rfl⟩
    · rintro ⟨⟨i,a⟩,hit,rfl⟩
      exact ⟨a,(binding nd).mpr hit⟩
  have legal : ∀ i a, xs.lookup i = some a → ∃ s, ss[i]? = some s ∧ a ∈ s.arms :=
    fun i a hit => req.legal (i,a) ((binding nd).mp hit)
  have root := (domain 0).mpr (by simp)
  have active : ∀ i s, ss[i]? = some s → i ≠ 0 →
      ((xs.lookup i).isSome ↔ ∃ a, xs.lookup s.parent = some a ∧ i ∈ a.kids) := by
    intro i s site nz
    rw [domain,List.mem_append,or_iff_right (by simpa using nz),List.mem_flatMap]
    constructor
    · rintro ⟨e,hit,child⟩
      obtain ⟨_,found,arm⟩ := req.legal e hit
      obtain ⟨_,read,_,parent,_⟩ := good.child found arm child
      cases Option.some.inj (read.symm.trans site)
      rw [parent]
      exact ⟨e.2,(binding nd).mpr hit,child⟩
    · rintro ⟨a,hit,child⟩
      exact ⟨(s.parent,a),(binding nd).mp hit,child⟩
  obtain ⟨p,coh,agree⟩ := choices legal root active
  exact ⟨p,coh,(fun e hit => (agree e.1).trans ((binding nd).mpr hit)),agree⟩

-- A list of premises has a common remaining budget. Some premises
-- may admit shorter witnesses, so retain their supplied derivations.
private def Forest (ss : Table) (level : Heights) (cut h : Nat) (ks : List Nat) (ts : List Raw)
    (reads : List Nat) : Prop :=
  (∀ k ∈ ks, 0 < level k ∧ level k ≤ h) ∧
  ∀ js : List Nat, js.mapM (fun j => ss[j]?.map Site.goal) = some ks →
    (∀ j ∈ js, ∃ s, ss[j]? = some s ∧ s.height = h) →
    ∃ xs, Requests ss js xs ∧ js.length = ts.length ∧
      ∀ p, Agrees ss xs p → (xs.map Prod.fst).flatMap (useAt cut ss p) = reads ∧
        ∀ j x, (j,x) ∈ js.zip ts → Build ss p j x

private theorem collect (good : Good rs level g ss) (ranks : Ranks rs level)
    {k h cut : Nat} {t : Raw} {reads : List Nat} (der : Paid rs cut k h t reads) :
    ∀ i s, ss[i]? = some s → s.goal = k → s.height = h →
      ∃ xs, Requests ss [i] xs ∧ ∀ p, Agrees ss xs p →
        (xs.map Prod.fst).flatMap (useAt cut ss p) = reads ∧ Build ss p i t := by
  induction der using Paid.rec
    (motive_2 := fun n ks ts us _ => Forest ss level cut n ks ts us) with
  | @node r h ts reads rule _ args =>
    intro i s site goal height
    have option : r ∈ options rs level s.goal s.height := by
      simp [options,viable,goal,height,rule]
      simpa only [Nat.lt_succ_iff] using args.1
    obtain ⟨a,arm,head,needs⟩ := good.complete site option
    have each : ∀ j ∈ a.kids, ∃ v, ss[j]? = some v ∧ v.height = h := by
      intro j mem
      obtain ⟨v,atSlot,_,_,depth⟩ := good.child site arm mem
      exact ⟨v,atSlot,Nat.succ.inj (depth.trans height)⟩
    obtain ⟨xs,req,len,sub⟩ := args.2 _ needs each
    refine ⟨_,req.node site arm,?_⟩
    intro p agreed
    obtain ⟨paid,each⟩ := sub p (fun e hit => agreed e (List.mem_cons_of_mem _ hit))
    have chosen : decision ss p i = some a := agreed (i,a) List.mem_cons_self
    rw [← head]
    exact ⟨by rw [List.map_cons,List.flatMap_cons,paid]; simp [useAt,site,chosen,goal],
      .node chosen len each⟩
  | nil =>
    refine ⟨by simp,?_⟩
    rintro (_|⟨j,js⟩) goals _
    · exact ⟨[],⟨by simp,.nil⟩,rfl,by simp⟩
    simp [Option.bind_eq_some_iff] at goals
  | @cons h k t ks ts as bs der _ first rest =>
    refine ⟨List.forall_mem_cons.mpr ⟨(ranks _ _).mp ⟨t,der.erase⟩,rest.1⟩,?_⟩
    rintro (_|⟨j,js⟩) goals each
    · simp at goals
    obtain ⟨⟨s,site,height⟩,heights⟩ := List.forall_mem_cons.mp each
    simp [site,Option.bind_eq_some_iff] at goals
    obtain ⟨xs,req,lhs⟩ := first j s site goals.2 height
    obtain ⟨ys,others,len,rhs⟩ := rest.2 js goals.1 heights
    refine ⟨_,req.append others,congrArg Nat.succ len,?_⟩
    intro p agree
    obtain ⟨paid,left⟩ := lhs p (fun e mem => agree e (List.mem_append_left _ mem))
    obtain ⟨more,right⟩ := rhs p (fun e mem => agree e (List.mem_append_right _ mem))
    refine ⟨by rw [List.map_append,List.flatMap_append,paid,more],?_⟩
    intro l x hit
    rcases List.mem_cons.mp hit with eq | later
    · cases eq; exact left
    · exact right l x later

-- Site order can differ from traversal order. Inactive sites contribute
-- no charge, and every active position occurs exactly once.
private theorem ledger {p : Pick} (cut : Nat) (req : Requests ss [0] xs)
    (good : Good rs level g ss) (same : ∀ i, decision ss p i = xs.lookup i) :
    ((xs.map Prod.fst).flatMap (useAt cut ss p)).Perm (used cut ss p) := by
  let active := fun i => (decision ss p i).isSome
  have skip (is : List Nat) :
      (is.filter active).flatMap (useAt cut ss p) = is.flatMap (useAt cut ss p) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      cases d : decision ss p i with
      | some a => simp [show active i = true by simp [active,d],ih]
      | none =>
        have empty : useAt cut ss p i = [] := by simp [useAt,d]
        simp [show active i = false by simp [active,d],ih,empty]
  unfold used
  rw [← skip (List.range ss.length)]
  apply List.Perm.flatMap_right
  apply List.perm_iff_count.mpr
  have nd := req.unique good
  intro i
  by_cases mem : i ∈ xs.map Prod.fst
  · have count := List.count_pos_iff.mpr mem
    have once := List.nodup_iff_count.mp nd i
    obtain ⟨⟨_,a⟩,seen,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,site,_⟩ := req.legal _ seen
    have on : active _ := Option.isSome_iff_exists.mpr ⟨a,
      (same _).trans ((binding nd).mpr seen)⟩
    rw [List.count_filter on,List.count_range,if_pos (List.getElem?_eq_some_iff.mp site).choose]
    exact Nat.le_antisymm once count
  · rw [List.count_eq_zero_of_not_mem mem,eq_comm,List.count_eq_zero]
    intro hit
    obtain ⟨a,picked⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hit).2
    rw [same] at picked
    exact mem (List.mem_map.mpr ⟨(i,a),(binding nd).mp picked,rfl⟩)

theorem Open.realize_paid {cut : Nat} {t : Raw} {reads : List Nat}
    (good : Good rs level g ss) (ranks : Ranks rs level) (der : Paid rs cut g (height ss) t reads) :
    ∃ p, Coherent ss p ∧ Build ss p 0 t ∧ reads.Perm (used cut ss p) := by
  obtain ⟨s,site,goal,height⟩ := good.root
  obtain ⟨xs,req,build⟩ := collect good ranks der 0 s site goal height
  obtain ⟨p,coh,agree,same⟩ := req.choose good
  obtain ⟨charges,typed⟩ := build p agree
  exact ⟨p,coh,typed,charges ▸ ledger cut req good same⟩

theorem realize {t : Raw} (good : Good rs level g ss) (ranks : Ranks rs level)
    (der : Derives rs g (height ss) t) : ∃ p, Coherent ss p ∧ Build ss p 0 t := by
  obtain ⟨_,paid⟩ := Open.paid_of_derives 0 der
  obtain ⟨p,coh,build,_⟩ := Open.realize_paid good ranks paid
  exact ⟨p,coh,build⟩

theorem encoded_pick {t : Raw} (good : Good rs level g ss) (ranks : Ranks rs level)
    (der : Derives rs g (height ss) t) :
    ∃ p, Select.Valid ss.length (layout ss) p ∧ encode ss t = some p ∧ decode ss p = some t := by
  obtain ⟨p,coh,h⟩ := realize good ranks der
  exact ⟨p,(valid_iff good).mpr coh,h.encode good coh,h.decode good⟩

theorem complete_pick {t : Raw} (good : Good rs level g ss) (ranks : Ranks rs level)
    (der : Derives rs g (height ss) t) :
    ∃ p, Select.Valid ss.length (layout ss) p ∧ decode ss p = some t := by
  obtain ⟨p,valid,_,decoded⟩ := encoded_pick good ranks der
  exact ⟨p,valid,decoded⟩

#print axioms Open.realize_paid
#print axioms realize
#print axioms encoded_pick
#print axioms complete_pick
end No.LFRelative.Ground
