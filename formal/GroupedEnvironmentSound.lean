import GroupedEnvironment
import ClassBundleSound
import FoundationClass

namespace No.ClassEvaluation.Grouped
set_option autoImplicit false
open EventText (objectKey DataBlock Form)
open EventText.ModuleClassAssembly.Grouped (Assembly)
open EventText.Classes (RegisteredEntry unpackFor)
open EventText.Classes.Grouped (Bundle Block hiddenKey)
open ModuleClassDeclarations.Grouped (Certificate)
open Explicit (Raw)
open Eliminators (Prefix Forward Family Rule)

variable {b : Bundle} {a : Assembly}

private theorem ordinary {i} (hi : objectKey b.header.objects.length ≤ i) :
    (environment b).body i = none := by
  have outside : ¬ i/3 < b.header.objects.length := by unfold objectKey at hi; omega
  simp [environment,outside]

theorem installed (b : Bundle) :
    Foundation.Installed (keys b) (Foundation.extend (keys b) (environment b)) := by
  intro op
  cases op <;> simp [Foundation.extend,keys,Foundation.Keys.key,objectKey,Foundation.decl] <;> grind

private theorem kept (b : Bundle) (i : Nat) (t : Raw) (hit : (environment b).body i = some t) :
    (Foundation.extend (keys b) (environment b)).body i = some t := by
  have no (op : Foundation.Op) : i ≠ (keys b).key op := by
    intro eq
    rw [eq,ordinary] at hit
    · contradiction
    · cases op <;> simp [keys,Foundation.Keys.key,objectKey] <;> omega
  exact (if_neg (no .eq)).trans ((if_neg (no .refl)).trans
    ((if_neg (no .refine)).trans ((if_neg (no .pack)).trans hit)))

theorem forward {t u : Raw} (h : Forward (environment b) t u) :
    Forward (Foundation.extend (keys b) (environment b)) t u :=
  forward_extend (kept b) (fun _ _ _ h => h) rfl h

private theorem subsets (b : Bundle) :
    ((rows b).map Prod.fst).Sublist b.positions := by
  have data (ds : List DataBlock) :
      (ds.map DataBlock.caseSlot).Sublist (ds.flatMap fun d =>
        d.caseSlot :: List.range' d.first d.ctors.length) := by
    induction ds with
    | nil => exact .slnil
    | cons d ds ih =>
      simp only [List.map_cons,List.flatMap_cons,List.cons_append]
      exact .cons₂ _ (ih.trans (List.sublist_append_right ..))
  have blocks (ds : List Block) (i : Nat) :
      (ds.zipIdx i).map (fun x => x.1.unpack) = ds.map Block.unpack := by
    induction ds generalizing i with
    | nil => rfl
    | cons d ds ih => simp [List.zipIdx_cons,ih]
  simp only [rows,List.map_append,List.map_map,Function.comp_def,blocks,Bundle.positions]
  exact ((data _).append (List.Sublist.refl _)).append (List.Sublist.refl _)

private theorem range (c : Certificate a) :
    (a.bundle.positions).Perm (List.range a.bundle.header.objects.length) := by
  rw [← c.coverage]
  exact (List.mergeSort_perm ..).symm

private theorem lookup {entries : List (Nat × Role)} {i : Nat} {r : Role}
    (nd : (entries.map Prod.fst).Nodup) (mem : (i,r) ∈ entries) : entries.lookup i = some r := by
  induction entries with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨j,b⟩ := e
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with eq | later
    · cases eq; simp
    have ne : i ≠ j := fun eq => nd.1 (eq ▸ List.mem_map_of_mem (f:=Prod.fst) later)
    simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih nd.2 later

private theorem location (c : Certificate a) {j : Nat} {r : Role}
    (mem : (j,r) ∈ rows a.bundle) :
    j < a.bundle.header.objects.length ∧
    (ClassDispatch.Catalog.slotIndex (rows a.bundle))[j]? = some r := by
  have nd := (range c).symm.nodup List.nodup_range
  have hit := (subsets a.bundle).subset (List.mem_map_of_mem (f:=Prod.fst) mem)
  rw [ClassDispatch.Catalog.slotIndex_eq]
  exact ⟨List.mem_range.mp ((range c).mem_iff.mp hit),lookup (nd.sublist (subsets _)) mem⟩

theorem body_installed (c : Certificate a) {j t} (mem : (j,t) ∈ a.bundle.entries) :
    (environment a.bundle).body (objectKey j) = some t := by
  have member : (j,Role.body (some t)) ∈ rows a.bundle :=
    List.mem_append_right _ (List.mem_map_of_mem mem)
  obtain ⟨bound,hit⟩ := location c member
  simp [environment,show objectKey j % 3 = 2 by unfold objectKey;omega,
    show objectKey j / 3 = j by unfold objectKey;omega,bound,hit]

private theorem remainder (j : Nat) : objectKey j % 3 = 2 := by unfold objectKey; omega
private theorem ordinal (j : Nat) : objectKey j / 3 = j := by unfold objectKey; omega

theorem unpack_installed (c : Certificate a) {j d} (mem : a.bundle.classes[j]? = some d) :
    (environment a.bundle).body (objectKey d.unpack) = unpack a.bundle d j ∧
    (environment a.bundle).elim (hiddenKey a.bundle j) = some (d.block.family,.dependent) ∧
    (environment a.bundle).rank (hiddenKey a.bundle j) = objectKey d.unpack - 1 := by
  have member : (d.unpack,Role.body (unpack a.bundle d j)) ∈ rows a.bundle :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(d,j),List.mem_zipIdx_iff_getElem?.mpr mem,rfl⟩))
  obtain ⟨bound,hit⟩ := location c member
  simp [environment,hiddenKey,remainder,ordinal,bound,hit,mem]

theorem simple_installed (c : Certificate a) {d} (mem : d ∈ a.bundle.header.data) :
    (environment a.bundle).elim (objectKey d.caseSlot) = some (d.family,.simple) := by
  have member : (d.caseSlot,Role.simple d) ∈ rows a.bundle :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mem))
  obtain ⟨bound,hit⟩ := location c member
  simp [environment,remainder,ordinal,bound,Nat.not_le.mpr bound,hit]

private theorem row {i : Nat} {r : Role}
    (hit : (ClassDispatch.Catalog.slotIndex (rows b))[i]? = some r) : (i,r) ∈ rows b := by
  rw [ClassDispatch.Catalog.slotIndex_eq] at hit
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  simp [eq]

theorem body_source (c : Certificate a) {key t}
    (hit : (environment a.bundle).body key = some t) :
    let b := a.bundle
    ∃ i, key = objectKey i ∧ i < b.header.objects.length ∧
      (((i,t) ∈ b.entries ∧ Nonempty (RegisteredEntry b.header c.declarations (i,t))) ∨
       ∃ (j : Nat), ∃ d name fields ctor, b.classes[j]? = some d ∧ i = d.unpack ∧
         d.block.ctors = [(name,.all true (.arr false .one fields ctor))] ∧
         t = unpackFor (hiddenKey b j) fields) := by
  simp only [environment,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨r,slot,eq⟩ := hit
  split at slot <;> try contradiction
  rename_i bound
  refine ⟨key/3,by unfold objectKey; omega,bound.2,?_⟩
  have member := row slot
  simp only [rows,List.mem_append,List.mem_map] at member
  rcases member with (⟨_,_,found⟩|⟨⟨d,j⟩,mem,found⟩)|⟨⟨i,v⟩,mem,found⟩
  · cases (Prod.mk.inj found).2; contradiction
  · obtain ⟨name,body⟩ := Prod.mk.inj found
    subst r
    change unpack a.bundle d j = some t at eq
    unfold unpack at eq
    split at eq <;> try contradiction
    cases eq
    exact .inr ⟨_,_,_,_,_,List.mem_zipIdx_iff_getElem?.mp mem,name.symm,by assumption,rfl⟩
  · cases found
    cases eq
    obtain ⟨b,_⟩ := c.bodies _ mem
    exact .inl ⟨mem,⟨b⟩⟩

theorem elim_source {k : Nat} {f : Family} {m : Rule}
    (hit : (environment b).elim k = some (f,m)) :
    (∃ (i : Nat), ∃ d, b.classes[i]? = some d ∧ k = hiddenKey b i ∧
      f = d.block.family ∧ m = .dependent) ∨
    (∃ d ∈ b.header.data, k = objectKey d.caseSlot ∧ f = d.family ∧ m = .simple) := by
  simp only [environment,List.getElem?_toArray] at hit
  split at hit
  · rename_i d found
    cases hit
    split at found <;> try contradiction
    exact .inl ⟨_,d,found,by unfold hiddenKey objectKey; omega,rfl,rfl⟩
  · obtain ⟨r,h,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at h <;> try contradiction
    have mem := row h
    split at rest <;> try contradiction
    cases rest
    simp only [rows,List.mem_append,List.mem_map,Prod.mk.injEq,reduceCtorEq,and_false,
      exists_false,or_false] at mem
    obtain ⟨d,inside,eq,rowEq⟩ := mem
    cases rowEq
    exact .inr ⟨_,inside,by unfold objectKey; omega,rfl,rfl⟩

open EventText.Classes.Grouped (State Decl step install_ok instance_ok helper_ok register)

private def Shaped (d : Block) :=
  ∃ name fields ctor, d.block.ctors = [(name,Form.all true (.arr false .one fields ctor))]

private theorem shapes {h : EventText.Header} {s t : State} {ds : List Decl}
    (checked : ds.foldlM (step h) s = some t)
    (before : ∀ d ∈ s.blocks, Shaped d) : ∀ d ∈ t.blocks, Shaped d := by
  induction ds generalizing s with
  | nil => cases checked; exact before
  | cons d ds ih =>
    obtain ⟨m,first,rest⟩ := Option.bind_eq_some_iff.mp checked
    apply ih rest
    cases d with
    | operation =>
      obtain ⟨⟨row,atRow,_,_,_,⟨fields,_,made⟩,_⟩,_⟩ := install_ok first
      rw [atRow,List.forall_mem_cons]
      refine ⟨?_,before⟩
      dsimp only [EventText.Classes.makeBlockAt] at made
      split at made <;> try contradiction
      unfold Shaped
      rw [← Option.some.inj made]
      exact ⟨_,_,_,rfl⟩
    | instanceRow => rw [(instance_ok first).2.1]; exact before
    | helperRow => rw [(helper_ok first).2.1]; exact before

-- The constructor form needed by unpack comes from actual registration.
-- A fabricated bundle with a matching type alone need not have this form.
theorem generated (c : Certificate a) {h budget ds} {i : Nat} {d}
    (built : register h budget ds = some a.bundle)
    (hit : a.bundle.classes[i]? = some d) :
    ∃ fields, (environment a.bundle).body (objectKey d.unpack) =
      some (unpackFor (hiddenKey a.bundle i) fields) := by
  have formed : Shaped d := by
    have mem := List.mem_of_getElem? hit
    simp only [register,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at built
    obtain ⟨_,_,s,done,_,_,eq⟩ := built
    rw [← Option.some.inj eq] at mem
    exact shapes done (by simp) d (List.mem_reverse.mp mem)
  obtain ⟨_,fields,_,ctor⟩ := formed
  exact ⟨fields,by rw [(unpack_installed c hit).1,unpack,ctor];rfl⟩

#print axioms installed
#print axioms forward
#print axioms body_installed
#print axioms unpack_installed
#print axioms simple_installed
#print axioms body_source
#print axioms elim_source
#print axioms generated
end No.ClassEvaluation.Grouped
