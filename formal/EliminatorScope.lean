import Eliminators

/- Closure follows from the family kind and constructor telescopes.
   No scope check on the generated products is an input to this proof. -/
namespace No.Eliminators
open Explicit (Raw)

def Scoped (d : Nat) (t : Raw) := ∀ i, Ref.bound i ∈ refs 0 t → i < d

private theorem refs_step (d i : Nat) (t : Raw) :
    Ref.bound i ∈ refs (d+1) t ↔ Ref.bound (i+1) ∈ refs d t := by
  induction t generalizing d with
  | var j => simp only [refs]; split <;> split <;> simp <;> omega
  | _ => simp_all [refs]

private theorem Scoped.mono {d e t} (h : Scoped d t) (le : d ≤ e) : Scoped e t :=
  fun i m => Nat.lt_of_lt_of_le (h i m) le

@[simp] private theorem pi_iff {d q a b} :
    Scoped d (.pi q a b) ↔ Scoped d a ∧ Scoped (d+1) b := by
  simp only [Scoped, refs, List.mem_append,refs_step]
  constructor
  · intro h
    refine ⟨fun i m => h i (.inl m),?_⟩
    rintro (_|i) m
    · omega
    · exact Nat.succ_lt_succ (h i (.inr m))
  · rintro ⟨left,right⟩ i (m | m)
    · exact left i m
    · exact Nat.lt_of_succ_lt_succ (right _ m)

@[simp] private theorem var_iff {d i} : Scoped d (.var i) ↔ i < d := by simp [Scoped,refs]
@[simp] private theorem atom (d i) : Scoped d (.atom i) := by simp [Scoped,refs]
@[simp] private theorem sort (d) : Scoped d .universe := by simp [Scoped,refs]

private theorem Scoped.app {d a b} (ha : Scoped d a) (hb : Scoped d b) : Scoped d (.app a b) := by
  simpa [Scoped,refs,or_imp,forall_and] using And.intro ha hb

private theorem Scoped.apps {d h xs} (hh : Scoped d h) (hx : ∀ x ∈ xs, Scoped d x) :
    Scoped d (apps h xs) := by
  induction xs generalizing h with
  | nil => exact hh
  | cons x xs ih => exact ih (hh.app (hx _ (by simp))) (fun x m => hx x (by simp [m]))

private theorem vars {n skip d} (h : n+skip ≤ d) : ∀ x ∈ variables n skip, Scoped d x := by
  simp [variables]
  intros
  omega

private def Domains (d : Nat) (bs : Telescope) :=
  ∀ i (h : i < bs.length), Scoped (d+i) bs[i].2

@[simp] private theorem cons_iff {d b bs} :
    Domains d (b::bs) ↔ Scoped d b.2 ∧ Domains (d+1) bs := by
  constructor
  · intro h
    refine ⟨h 0 (by simp),fun i hi => ?_⟩
    simpa [Nat.add_assoc,Nat.add_comm 1 i] using h (i+1) (by simpa using hi)
  · rintro ⟨a,tail⟩ (_|i) hi
    · exact a
    · simpa [Nat.add_assoc,Nat.add_comm 1 i] using tail i (by simpa using hi)

private theorem domains {d t} (h : Scoped d t) : Domains d (telescope t).1 := by
  induction t generalizing d with
  | pi q a b _ ih =>
    exact cons_iff.mpr ⟨(pi_iff.mp h).1,ih (pi_iff.mp h).2⟩
  | _ => simp [telescope, Domains]

private theorem Domains.products {d bs r} (h : Domains d bs) (out : Scoped (d+bs.length) r) :
    Scoped d (products bs r) := by
  induction bs generalizing d with
  | nil => exact out
  | cons b bs ih =>
    obtain ⟨a,tail⟩ := cons_iff.mp h
    exact pi_iff.mpr ⟨a,ih tail (by simpa [Nat.add_assoc,Nat.add_comm 1 bs.length] using out)⟩

private theorem products_append (xs ys r) :
    products (xs ++ ys) r = products xs (products ys r) := by simp [products]

private def FieldsOK (f n : Nat) (bs : Telescope) :=
  ∀ b ∈ bs.zipIdx, fieldOK f n b.2 b.1.2 = true

private theorem fields {f n bs} (m d) (ok : FieldsOK f n bs) :
    Domains d ((bs.zipIdx.map (splitField m f)).map Prod.fst) := by
  intro i hi
  have ib : i < bs.length := by simpa using hi
  have hit := List.getElem_mem (show i < bs.zipIdx.length by simpa using ib)
  simp only [List.getElem_zipIdx,Nat.zero_add] at hit
  have h : fieldOK f n i bs[i].2 = true := ok _ hit
  have scope : Scoped i bs[i].2 := by
    unfold fieldOK at h
    cases e : direct f bs[i].2 with
    | none => exact (clean_iff.mp (show clean f i bs[i].2 = true by simpa [e] using h)).2
    | some xs =>
      obtain ⟨ys,eq,_,free⟩ := saturated e (by simpa [e] using h : indicesOK f n i xs = true)
      rw [eq]
      exact (atom _ _).apps (fun y mem => (free y mem).2)
  have keep (b) : (splitField m f b).1.2 = b.1.2 := by
    unfold splitField
    split <;> rfl
  simp only [List.getElem_map,List.getElem_zipIdx,keep]
  exact scope.mono (by omega)

private theorem hypotheses {f n bs} (m) (ok : FieldsOK f n bs) :
    let children := (bs.zipIdx.map (splitField m f)).filterMap Prod.snd
    Domains (n+2+bs.length)
      (children.zipIdx.map fun (c,j) => hypothesis n bs.length c j) := by
  intro children j hj
  have lt : j < children.length := by simpa using hj
  simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
  have mem := List.getElem_mem lt
  obtain ⟨r,mr,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨b,i⟩,bi,rfl⟩ := List.mem_map.mp mr
  have bound : i < bs.length := by simpa using (List.mem_zipIdx bi).2.1
  obtain ⟨_,_,_,xs,_,_,sp,free⟩ := child_indices (ok _ bi) eq bound j
  rw [← spine_eq (hypothesis n bs.length children[j] j).2,sp]
  apply Scoped.apps
  · exact var_iff.mpr (by omega)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y,ym,rfl⟩ := List.mem_map.mp hx
      exact (show Scoped (bs.length+j) _ from (free y ym).1.2).mono (by omega)
    · obtain rfl := List.mem_singleton.mp hx
      exact var_iff.mpr (by simp only; omega)

theorem scoped_arm {f n c} (m) (ok : ctorOK f n c.2 = true) :
    Scoped (n+2) (arm m f n c) := by
  have positive := (direct_only ok).1
  obtain ⟨xs,eq,_,free⟩ := positive
  have indices : (spine (telescope c.2).2).2 = xs := by rw [eq,spine_apps]; simp [spine]
  have hs : FieldsOK f n (telescope c.2).1 :=
    (show _ ∧ FieldsOK f n (telescope c.2).1 by
      simpa only [ctorOK,Bool.and_eq_true,FieldsOK,List.all_eq_true] using ok).2
  simp only [arm]
  rw [products_append]
  apply (fields m _ hs).products
  simp only [List.length_map,List.length_zipIdx]
  apply (hypotheses m hs).products
  simp only [List.length_map,List.length_zipIdx]
  split
  · exact var_iff.mpr (by omega)
  · apply Scoped.app
    · apply Scoped.apps
      · exact var_iff.mpr (by omega)
      · intro x hx
        obtain ⟨y,ym,rfl⟩ := List.mem_map.mp hx
        rw [indices] at ym
        exact (show Scoped _ _ from (independent_lift (free y ym) _).2).mono (by omega)
    · exact (atom _ _).apps (vars (by omega))

private theorem scoped_handlers {s : Family} (m)
    (ok : ∀ c ∈ s.ctors, ctorOK s.id s.indices.length c.2 = true) :
    Scoped (s.indices.length+2) (handlers s m) := by
  have all (xs : List Raw) (h : ∀ x ∈ xs, Scoped (s.indices.length+2) x) :
      Scoped (s.indices.length+2) (tuple xs) := by
    induction xs with
    | nil => exact sort _
    | cons a xs ih =>
      have left := h a (by simp)
      have right := ih (fun x m => h x (by simp [m]))
      cases xs with
      | nil => exact left
      | cons b bs =>
        simp only [tuple]
        simpa [Scoped,refs,or_imp,forall_and] using And.intro left right
  apply all
  intro a mem
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  exact scoped_arm m (ok c hc)

private theorem erased {s : Family} (kind : Scoped 0 s.kind) (d : Nat) :
    Domains d s.erased := by
  intro i hi
  have bound : i < s.indices.length := by simpa [Family.erased] using hi
  simp only [Family.erased,List.getElem_map]
  exact (domains kind i bound).mono (by omega)

private theorem subject (s : Family) : Scoped s.indices.length s.subject :=
  (atom _ _).apps (vars (by omega))

theorem scoped_motive {s : Family} (kind : Scoped 0 s.kind) (m) : Scoped 0 (motive s m) := by
  unfold motive motiveArgs
  split
  · exact sort _
  · rw [products_append]
    apply (erased kind 0).products
    simp only [Family.erased,List.length_map,Nat.zero_add]
    exact pi_iff.mpr ⟨subject s,sort _⟩

theorem generated_closed {s : Family} (kind : Scoped 0 s.kind)
    (ok : ∀ c ∈ s.ctors, ctorOK s.id s.indices.length c.2 = true) (m) :
    Scoped 0 (generated s m) := by
  unfold generated
  rw [List.append_assoc,products_append,products_append]
  apply pi_iff.mpr
  refine ⟨scoped_motive kind m,(erased kind 1).products ?_⟩
  simp only [Family.erased,List.length_map]
  refine pi_iff.mpr ⟨(subject s).mono (by omega),?_⟩
  refine pi_iff.mpr ⟨(scoped_handlers m ok).mono (by omega),?_⟩
  unfold result
  split
  · exact var_iff.mpr (by omega)
  · exact (Scoped.apps (var_iff.mpr (by omega)) (vars (by omega))).app (var_iff.mpr (by omega))

theorem checked_closed {s types} (h : validate s types = true) (m) : Scoped 0 (types m) := by
  obtain ⟨fresh,ok,generatedTy⟩ := admissible h
  rw [(generatedTy m).1]
  exact generated_closed fresh.2 ok m

#print axioms scoped_arm
#print axioms scoped_motive
#print axioms generated_closed
#print axioms checked_closed
end No.Eliminators
