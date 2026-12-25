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

theorem field_scoped {f n i a} (h : fieldOK f n i a = true) : Scoped i a := by
  unfold fieldOK at h
  cases e : direct f a with
  | none => exact (clean_iff.mp (show clean f i a = true by simpa [e] using h)).2
  | some xs =>
    obtain ⟨ys,eq,_,free⟩ := saturated e (by simpa [e] using h : indicesOK f n i xs = true)
    rw [eq]
    exact (atom _ _).apps (fun y mem => (free y mem).2)

private theorem fields {f n bs} (m d) (ok : FieldsOK f n bs) :
    Domains d ((bs.zipIdx.map (splitField m f)).map Prod.fst) := by
  intro i hi
  have ib : i < bs.length := by simpa using hi
  have hit := List.getElem_mem (show i < bs.zipIdx.length by simpa using ib)
  simp only [List.getElem_zipIdx,Nat.zero_add] at hit
  have h : fieldOK f n i bs[i].2 = true := ok _ hit
  have keep (b) : (splitField m f b).1.2 = b.1.2 := by
    unfold splitField
    split <;> rfl
  simp only [List.getElem_map,List.getElem_zipIdx,keep]
  exact (field_scoped h).mono (by omega)

-- Closure alone would let a handler mention the current subject or
-- its indices. Recursive calls must reuse it at different ones.
private def OnlyMotive (n d : Nat) (t : Raw) :=
  ∀ i, Ref.bound i ∈ refs d t → i = n+1

private theorem only_scoped {d t} (h : Scoped d t) (n) : OnlyMotive n d t := by
  intro i m
  have shift : ∀ k j, Ref.bound j ∈ refs k t → Ref.bound (j+k) ∈ refs 0 t := by
    intro k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih =>
      intro j mem
      rw [show j+(k+1) = (j+1)+k by omega]
      exact ih _ ((refs_step ..).mp mem)
  have := h _ (shift _ _ m)
  omega

private theorem only_apps {n d h xs} (head : OnlyMotive n d h)
    (args : ∀ x ∈ xs, Scoped d x) : OnlyMotive n d (apps h xs) := by
  induction xs generalizing h with
  | nil => exact head
  | cons x xs ih =>
    apply ih (h:=.app h x) _ (fun t m => args t (by simp [m]))
    simpa [OnlyMotive,refs,or_imp,forall_and] using
      And.intro head (only_scoped (args x (by simp)) n)

private theorem only_products {n d bs r}
    (domains : ∀ i (h : i < List.length bs), OnlyMotive n (d+i) bs[i].2)
    (body : OnlyMotive n (d+bs.length) r) : OnlyMotive n d (products bs r) := by
  induction bs generalizing d with
  | nil => exact body
  | cons b bs ih =>
    have head : OnlyMotive n d b.2 := domains 0 (by simp)
    have tail : OnlyMotive n (d+1) (products bs r) :=
      ih (fun i hi => by
        simpa [Nat.add_assoc,Nat.add_comm 1 i] using domains (i+1) (by simpa using hi))
        (by simpa [Nat.add_assoc,Nat.add_comm 1 bs.length] using body)
    change OnlyMotive n d (.pi b.1 b.2 (products bs r))
    simpa [OnlyMotive,refs,or_imp,forall_and] using And.intro head tail

private theorem only_var (n d : Nat) : OnlyMotive n d (.var (n+1+d)) := by
  simp [OnlyMotive,refs,show ¬n+1+d < d by omega]

private theorem only_hypotheses {f n bs} (m) (ok : FieldsOK f n bs) :
    let cs := (bs.zipIdx.map (splitField m f)).filterMap Prod.snd
    ∀ j (h : j < cs.length), OnlyMotive n (bs.length+j) (hypothesis n bs.length cs[j] j).2 := by
  intro cs j hj
  obtain ⟨_,mr,eq⟩ := List.mem_filterMap.mp (List.getElem_mem hj)
  obtain ⟨⟨⟨q,a⟩,i⟩,bi,rfl⟩ := List.mem_map.mp mr
  have bound : i < bs.length := by simpa using (List.mem_zipIdx bi).2.1
  obtain ⟨_,_,_,_,_,_,sp,free⟩ := child_indices (ok _ bi) eq bound j
  rw [← spine_eq (hypothesis n bs.length cs[j] j).2,sp]
  apply only_apps
  · simpa [Nat.add_assoc] using only_var n (bs.length+j)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y,ym,rfl⟩ := List.mem_map.mp hx
      exact (free y ym).1.2
    · obtain rfl := List.mem_singleton.mp hx
      exact var_iff.mpr (by simp only; omega)

private theorem only_arm {f n c} (m) (ok : ctorOK f n c.2 = true) :
    OnlyMotive n 0 (arm m f n c) := by
  obtain ⟨xs,eq,_,free⟩ := (direct_only ok).1
  have indices : (spine (telescope c.2).2).2 = xs := by rw [eq,spine_apps]; simp [spine]
  have hs : FieldsOK f n (telescope c.2).1 :=
    (show _ ∧ FieldsOK f n (telescope c.2).1 by
      simpa only [ctorOK,Bool.and_eq_true,FieldsOK,List.all_eq_true] using ok).2
  simp only [arm]
  rw [products_append]
  apply only_products (fun i hi => only_scoped (fields m 0 hs i hi) n)
  simp only [List.length_map,List.length_zipIdx,Nat.zero_add]
  apply only_products
  · intro j hj
    simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    exact only_hypotheses m hs j (by simpa using hj)
  · simp only [List.length_map,List.length_zipIdx]
    rw [Nat.add_assoc]
    split
    · exact only_var _ _
    · have append (h : Raw) (args : List Raw) (v : Raw) :
          Raw.app (apps h args) v = apps h (args ++ [v]) := by simp [apps]
      rw [append]
      apply only_apps (only_var _ _)
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        rw [indices] at hy
        exact (independent_lift (free y hy) _).2
      · obtain rfl := List.mem_singleton.mp hx
        exact (atom _ _).apps (vars (by omega))

theorem handler_refs {s : Family} (m) (ok : ∀ c ∈ s.ctors, ctorOK s.id s.indices.length c.2 = true)
    (i : Nat) (mem : Ref.bound i ∈ refs 0 (handlers s m)) : i = s.indices.length+1 := by
  have all (xs : List Raw) (h : ∀ x ∈ xs, OnlyMotive s.indices.length 0 x) :
      OnlyMotive s.indices.length 0 (tuple xs) := by
    induction xs with
    | nil => simp [OnlyMotive,tuple,refs]
    | cons a xs ih =>
      have left := h a (by simp)
      have right := ih (fun x m => h x (by simp [m]))
      cases xs with
      | nil => exact left
      | cons b bs =>
        simp only [tuple]
        simpa [OnlyMotive,refs,or_imp,forall_and] using And.intro left right
  refine all _ ?_ i mem
  intro a hit
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hit
  exact only_arm m (ok c hc)

theorem scoped_arm {f n c} (m) (ok : ctorOK f n c.2 = true) :
    Scoped (n+2) (arm m f n c) := by
  intro i mem
  rw [only_arm m ok i mem]
  omega

private theorem scoped_handlers {s : Family} (m)
    (ok : ∀ c ∈ s.ctors, ctorOK s.id s.indices.length c.2 = true) :
    Scoped (s.indices.length+2) (handlers s m) := by
  intro i mem
  rw [handler_refs m ok i mem]
  omega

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

#print axioms handler_refs
#print axioms scoped_arm
#print axioms scoped_motive
#print axioms generated_closed
#print axioms checked_closed
end No.Eliminators
