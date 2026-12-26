import ProtectedCausal
import ProtectedCounts

/- A single finite population before the field and point have been
   chosen. Repetitions of a selection in the candidate list are legal.
   Only the marginal at a selected field is used by a branch. -/
namespace No.ProtectedTapes
open Classical ProtectedCausal
open NativeProjection (Selection)
open ProtectedSetup (Limits Chosen script)
open ProtectedPrefix (Prefix layout)
open ProtectedPrivacy (run)
open LinkedComplete (Field)
open ProverBytes.Draw (copiesOf)
open SaltedBatch.Schedule (positive_flat)
noncomputable section
set_option exponentiation.threshold 520

section
variable {I A : Type} {B : I → Type}

private theorem repeat_perm {xs ys : List A} {m : Nat} (h : xs.Perm (copiesOf m ys)) (n : Nat) :
    (copiesOf n xs).Perm (copiesOf (n*m) ys) := by
  apply List.perm_iff_count.mpr
  intro x
  have count (k : Nat) (a : List A) : (copiesOf k a).count x = k * a.count x := by
    rw [copiesOf,List.count_flatten,List.map_replicate,List.sum_replicate_nat]
  rw [count,List.perm_iff_count.mp h,count,count,Nat.mul_assoc]

private def set (f : ∀ i, B i) (i : I) (x : B i) (j : I) : B j :=
  if e : i = j then e ▸ x else f j

private theorem get_set (f : ∀ i, B i) (i : I) (x : B i) : set f i x i = x :=
  dif_pos rfl

private theorem other (f : ∀ i, B i) {i j : I} (x : B i) (ne : i ≠ j) : set f i x j = f j :=
  dif_neg ne

-- Extend a table by an independent draw. A projection onto a different
-- coordinate gains exactly one copy for every value of that draw.
private theorem tables (xs : ∀ i, List (B i)) (positive : ∀ i, 0 < (xs i).length)
    (fields : List I) :
    ∃ ts : List (∀ i, B i), 0 < ts.length ∧ ∀ j ∈ fields, ∃ m, 0 < m ∧
      (ts.map (fun f => f j)).Perm (copiesOf m (xs j)) := by
  induction fields with
  | nil =>
    let initial := fun i => (List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (positive i))).choose
    exact ⟨[initial],by simp,by simp⟩
  | cons i fields ih =>
    obtain ⟨ts,pos,project⟩ := ih
    refine ⟨(xs i).flatMap fun x => ts.map (fun f => set f i x),
      positive_flat (positive i) (fun _ => by rwa [List.length_map]),?_⟩
    intro j mem
    by_cases eq : i = j
    · subst j
      refine ⟨ts.length,pos,?_⟩
      simp only [List.map_flatMap,List.map_map,Function.comp_def,get_set]
      simpa [List.flatMap_def,List.map_const',copiesOf] using
        MaskedView.swap (xs i) ts (fun x _ => x)
    · obtain ⟨m,mpos,perm⟩ := project j ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      refine ⟨(xs i).length*m,Nat.mul_pos (positive i) mpos,?_⟩
      simp only [List.map_flatMap,List.map_map,Function.comp_def,other _ _ eq]
      rw [List.flatMap_def,List.map_const']
      exact repeat_perm perm _
end

variable {P : Record.Plan} {sel : Selection} {u : Field sel} (lim : Limits P)

private abbrev Common (P : Record.Plan) :=
  {bs // bs ∈ LateMask.raw 3} × ProtectedSelection.PriorDraw P 2048 × EarlyMask P

private abbrev Native (P : Record.Plan) (s : Selection) :=
  ((layout P).late s).Coins × NativeMask P s

private noncomputable def common (ok : Chosen P sel u) : List (Common P) :=
  let rand := ProtectedRandom.draws (script lim ok)
  (LateMask.raw 3).attach.flatMap fun bs =>
    rand.coins.flatMap fun c => rand.masks.map fun m => (bs,c,m)

private noncomputable def native (ok : Chosen P sel u) : List (Native P sel) :=
  let p := script lim ok
  p.draws.flatMap fun d => p.vectors.map (d,·)

private theorem same_space {A : Type} {a b : List A} (x : a.Nodup) (y : b.Nodup)
    (u : ∀ t, t ∈ a) (v : ∀ t, t ∈ b) : a.Perm b := by
  apply List.perm_iff_count.mpr
  intro t
  rw [x.count,y.count,if_pos (u t),if_pos (v t)]

-- The script includes its late field and point. Its two early
-- populations nonetheless enumerate the same spaces without repeats.
private theorem same_common (ok : Chosen P sel u) {s : Selection} {v : Field s}
    (other : Chosen P s v) : (common lim ok).Perm (common lim other) := by
  let l := ProtectedRandom.draws (script lim ok)
  let r := ProtectedRandom.draws (script lim other)
  have left : l.coins.Perm r.coins := same_space l.once r.once l.full r.full
  have right : l.masks.Perm r.masks := same_space l.unique r.unique l.all r.all
  unfold common
  apply GoldView.Script.groups
  intro bs _
  apply (left.flatMap_right (fun c => l.masks.map fun m => (bs,c,m))).trans
  apply GoldView.Script.groups
  intro c _
  exact right.map _

private theorem same_native (ok : Chosen P sel u) {v : Field sel}
    (other : Chosen P sel v) : native lim ok = native lim other := by
  rfl

private theorem common_live (ok : Chosen P sel u) : 0 < (common lim ok).length := by
  let r := ProtectedRandom.draws (script lim ok)
  have positive : 0 < (LateMask.raw 3).attach.length := by
    rw [List.length_attach,LateMask.raw_size]; exact Nat.pow_pos (Nat.two_pow_pos _)
  have coins := List.length_pos_of_mem (r.full (fun _ _ => 0))
  have mask := List.length_pos_of_mem (r.all
    ⟨fun _ => 0,⟨_,Polynomial.const _ 0,fun _ _ => rfl⟩,fun _ _ => rfl⟩)
  exact positive_flat positive fun _ => positive_flat coins fun _ =>
    (List.length_map ..).symm ▸ mask

private theorem native_live (ok : Chosen P sel u) : 0 < (native lim ok).length := by
  let p := script lim ok
  have reserve := List.length_pos_of_mem
    ((FrameView.reserves_uniform p.late.s p.late.layout.valid rfl).2 (fun _ => 0))
  have mask := List.length_pos_of_mem ((MaskSampler.exact_space sel.field
    p.late.cosets.domain).2.2 ⟨fun _ => 0,⟨_,Polynomial.const _ 0,fun _ _ => rfl⟩,fun _ _ => rfl⟩)
  exact positive_flat reserve fun _ => by rwa [List.length_map]

private def pack (f : (s : Selection) → Native P s) (z : Common P) : Tape P :=
  ⟨z.1.val,z.1.property,z.2.1,fun s => (f s).1,fun s => (f s).2,z.2.2⟩

private def join (ok : Chosen P sel u) (n : Native P sel) (z : Common P) :
    (script lim ok).Input :=
  (n.1,z.1.val,n.2,z.2.1,z.2.2)

-- Swap the native mask and the three-word draw to match exactly the
-- order of the original input population.
private theorem shuffle {D B M C E : Type}
    (ds : List D) (bs : List B) (ms : List M) (cs : List C) (es : List E) :
    ((ds.flatMap fun d => ms.map (d,·)).flatMap fun n =>
      (bs.attach.flatMap fun b => cs.flatMap fun c => es.map fun e => (b,c,e)).map
        fun z => (n.1,z.1.val,n.2,z.2.1,z.2.2)).Perm
    (ds.flatMap fun d => bs.flatMap fun b => ms.flatMap fun m =>
        cs.flatMap fun c => es.map fun e => (d,b,m,c,e)) := by
  simp only [List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
  apply GoldView.Script.groups
  intro d _
  let f := fun (m : M) (b : B) => cs.flatMap fun c => es.map fun e => (d,b,m,c,e)
  have swap := (MaskedView.swap ms bs f).flatten
  have forget (m) : (bs.attach.flatMap fun b => f m b.val) = bs.flatMap (f m) := by
    rw [List.flatMap_def,List.flatMap_def,List.attach_map_val (f:=f m)]
  change (ms.flatMap fun m => bs.attach.flatMap fun b => f m b.val).Perm
    (bs.flatMap fun b => ms.flatMap fun m => f m b)
  simp only [forget]
  simpa only [List.flatMap_def,List.flatten_flatten,List.map_map,Function.comp_def] using swap

private theorem order (ok : Chosen P sel u) :
    ((native lim ok).flatMap fun n => (common lim ok).map (join lim ok n)).Perm
      ((script lim ok).inputs (ProtectedRandom.draws (script lim ok)) (LateMask.raw 3)) :=
  let p := script lim ok
  let r := ProtectedRandom.draws p
  shuffle p.draws (LateMask.raw 3) p.vectors r.coins r.masks

-- An unreachable selection cannot affect a projection. Give it
-- a single legal default so the private table remains total.
private noncomputable def choices (s : Selection) : List (Native P s) :=
  if h : ∃ v, Chosen P s v then native lim h.choose_spec
  else [(fun _ => 0,⟨fun _ => 0,⟨_,Polynomial.const _ 0,fun _ _ => rfl⟩,fun _ _ => rfl⟩)]

private theorem live (s : Selection) : 0 < (choices lim s).length := by
  rw [choices]
  split
  · exact native_live lim _
  · exact Nat.zero_lt_one

private theorem selected (ok : Chosen P sel u) :
    choices lim sel = native lim ok := by
  rw [choices,dif_pos (show ∃ v, Chosen P sel v from ⟨u,ok⟩)]
  exact same_native lim _ ok

private theorem repeat_same {A : Type} {xs ys : List A} (m : Nat) (h : xs.Perm ys) :
    (copiesOf m xs).Perm (copiesOf m ys) := by
  apply List.perm_iff_count.mpr
  intro a
  simp only [copiesOf,List.count_flatten,List.map_replicate,List.sum_replicate_nat,
    List.perm_iff_count.mp h]

private theorem projected (ok : Chosen P sel u) {shared : List (Common P)}
    (matchEarly : shared.Perm (common lim ok))
    {ts : List ((s : Selection) → Native P s)} {m : Nat}
    (matchLate : (ts.map (fun f => f sel)).Perm (copiesOf m (choices lim sel))) :
    ((ts.flatMap fun f => shared.map (pack f)).map fun t => t.input lim ok).Perm
      (copiesOf m ((script lim ok).inputs (ProtectedRandom.draws (script lim ok)) (LateMask.raw 3))) := by
  rw [selected lim ok] at matchLate
  have left := ProtectedCounts.lift_copies (fun n => shared.map (join lim ok n)) matchLate
  rw [List.flatMap_map] at left
  rw [List.map_flatMap]
  apply List.Perm.trans _ (left.trans (repeat_same m (List.Perm.trans _ (order lim ok))))
  · apply GoldView.Script.groups
    intro f _
    rw [List.map_map]
    exact List.Perm.refl _
  · apply GoldView.Script.groups
    exact fun n _ => matchEarly.map _

/-- The field list is fixed before reading any labels, and no witness
    enters the construction. Each branch retains exactly its own
    uniform input population, with unused choices as a common factor. -/
theorem exists_tapes (p : Prefix) {P : Record.Plan} (lim : Limits P) (fields : List Selection) :
    ∃ ts : List (Tape P), 0 < ts.length ∧
      ∀ sel ∈ fields, ∀ (u : Field sel) (ok : Chosen P sel u), ∃ m, 0 < m ∧
        (ts.map (fun t => t.input lim ok)).Perm
          (copiesOf m ((run p lim ok).c.p.inputs (run p lim ok).c.rand (LateMask.raw 3))) := by
  by_cases possible : ∃ s, ∃ v, Chosen P s v
  · obtain ⟨s,v,chosen⟩ := possible
    obtain ⟨ts,pos,project⟩ := tables (choices lim) (live lim) fields
    refine ⟨ts.flatMap fun f => (common lim chosen).map (pack f),
      positive_flat pos (fun _ => by rw [List.length_map]; exact common_live lim chosen),?_⟩
    intro sel mem u ok
    obtain ⟨m,good,agree⟩ := project sel mem
    exact ⟨m,good,projected lim ok (same_common lim chosen ok) agree⟩
  · refine ⟨[Classical.choice (available P)],Nat.zero_lt_one,?_⟩
    intro sel _ u ok
    exact False.elim (possible ⟨sel,u,ok⟩)

#print axioms exists_tapes
end
end No.ProtectedTapes
