import NativeWorld
import CoverPermutation

/- An exact finite-coordinate representation of the manifest product.
   Its public joint law bounds every complete stream after conditioning
   on the other streams. Together with the cardinality of the pool
   this also characterizes the individual tapes. -/
namespace No.NativeWorld
open Classical NativeRaw Encoding Distance
noncomputable section
set_option exponentiation.threshold 520

private theorem extensional {A : Type} {xs ys : List A} (a : xs.Nodup) (b : ys.Nodup)
    (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro i
  by_cases h : i ∈ xs
  · have := List.nodup_iff_count.mp a i
    have := List.nodup_iff_count.mp b i
    have := List.count_pos_iff.mpr h
    have := List.count_pos_iff.mpr ((same i).mp h)
    omega
  rw [List.count_eq_zero.mpr h,List.count_eq_zero.mpr (mt (same i).mpr h)]

private def slots (s : Support) (h : Nat) :=
  s.flatMap fun a => (List.range (max h 64)).map fun i => (a.1,a.2,i)

private theorem column_size (s : Support) (h : Nat) :
    (keys s h).length = s.eraseDups.length * max h 64 := by
  have ok : (slots s.eraseDups h).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact List.pairwise_map.mpr (List.nodup_range.imp fun ne eq => ne (Prod.mk.inj
        (Prod.mk.inj eq).2).2)
    · apply (Permutation.nodup_eraseDups s).imp
      intro a b ne x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      intro eq
      exact ne (Prod.ext (Prod.mk.inj eq).1 (Prod.mk.inj (Prod.mk.inj eq).2).1)
  have perm : (keys s h).Perm (slots s.eraseDups h) := by
    apply extensional (Permutation.nodup_eraseDups _) ok
    rintro ⟨g,m,i⟩
    simp only [slots,List.mem_flatMap,List.mem_map,List.mem_range,
      Permutation.mem_eraseDups]
  rw [perm.length_eq]
  simp [slots,List.length_flatMap,List.map_const',List.sum_replicate_nat]

variable {s : Support} {h : Nat}

private def matchesAll (h : Nat) (names : Support) (z x : Tape) :=
  ∀ a ∈ names, blocks x a.1 a.2 (max h 64) = blocks z a.1 a.2 (max h 64)

private theorem row_count (z : Tape) (names : Support) (nd : names.Nodup) (sub : names ⊆ s) :
    ((2^256)^(max h 64))^names.length * count (pool s h) (matchesAll h names z) ≤
      (pool s h).length := by
  induction names with
  | nil =>
    rw [← filter_count]
    simpa using List.length_filter_le (fun x => decide (matchesAll h [] z x)) (pool s h)
  | cons name names ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    let pred := fun x => decide (matchesAll h names z x)
    have blind : Blind hashes (pool s h) ((pool s h).filter pred) name.1 name.2 0 := by
      refine ⟨pred,rfl,?_⟩
      intro x y eq
      have same (a) (mem : a ∈ names) :
          blocks x a.1 a.2 (max h 64) = blocks y a.1 a.2 (max h 64) := by
        rw [← full,← full]
        exact eq _ _ _ (.inl (fun e => fresh ((show a = name from e) ▸ mem)))
      unfold pred matchesAll
      apply decide_eq_decide.mpr
      exact forall_congr' fun a => forall_congr' fun ha => by rw [same a ha]
    have step := joint (sub (a:=name) List.mem_cons_self) (Nat.le_refl _) blind
      (blocks z name.1 name.2 (max h 64))
    have jump : (2^256)^(max h 64) * count (pool s h) (matchesAll h (name::names) z) ≤
        count (pool s h) (matchesAll h names z) := by
      apply Nat.le_trans _ (by simpa [pred,filter_count] using step)
      apply Nat.mul_le_mul_left
      rw [← filter_count,← filter_count,List.filter_filter]
      apply Nat.le_of_eq
      apply congrArg List.length
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp [matchesAll]
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ jump) (ih nd (fun _ hit => sub (List.mem_cons_of_mem _ hit)))

theorem pool_nodup (s : Support) (h : Nat) : (pool s h).Nodup := by
  apply List.nodup_iff_count.mpr
  intro z
  have lim := row_count (h:=h) z s.eraseDups (Permutation.nodup_eraseDups s)
    (s:=s) (fun _ mem => Permutation.mem_eraseDups.mp mem)
  rw [← Nat.pow_mul,Nat.mul_comm (max h 64),← column_size,← size] at lim
  apply Nat.le_of_mul_le_mul_left _ (live s h)
  rw [Nat.mul_one]
  apply Nat.le_trans _ lim
  apply Nat.mul_le_mul_left
  have eq : (pool s h).count z = count (pool s h) (fun x => x = z) := by
    rw [List.count_eq_countP,List.countP_eq_length_filter,← filter_count]
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    exact Bool.eq_iff_iff.mpr (by simp)
  rw [eq]
  exact mono fun _ _ hit => by cases hit; exact fun _ _ => rfl

theorem supported {x : Tape} (mem : x ∈ pool s h) :
    ∀ a, a ∉ keys s h → x a = 0 := by
  rintro ⟨g,m,j⟩ outside
  exact zero mem (by rw [key_iff] at outside; grind)

private theorem draw_mem (n : Nat) (xs : List Block) (size : xs.length = n) :
    xs ∈ Sampling.draws (List.finRange (2^256)) n := by
  have all (x : Block) : x ∈ List.finRange (2^256) :=
    List.mem_iff_getElem.mpr ⟨x.val,by simp,by rw [List.getElem_finRange]; rfl⟩
  generalize List.finRange (2^256) = alphabet at all ⊢
  subst n
  induction xs with
  | nil => exact List.mem_cons_self
  | cons x xs ih => exact List.mem_flatMap.mpr ⟨x,all _,List.mem_map.mpr ⟨xs,ih,rfl⟩⟩

theorem pool_member {x : Tape} : x ∈ pool s h ↔ ∀ a, a ∉ keys s h → x a = 0 := by
  refine ⟨supported,?_⟩
  intro off
  let observe := fun t : Tape => (keys s h).map t
  have inject {t u : Tape} (t0 : ∀ a, a ∉ keys s h → t a = 0)
      (u0 : ∀ a, a ∉ keys s h → u a = 0) (same : observe t = observe u) : t = u := by
    funext a
    by_cases ha : a ∈ keys s h
    · exact List.map_inj_left.mp same a ha
    rw [t0 a ha,u0 a ha]
  have perm : ((pool s h).map observe).Perm
      (Sampling.draws (List.finRange (2^256)) (keys s h).length) := by
    apply AnswerSupport.perm_of_cover
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem
        (fun {_ _} ha hb ne eq => ne (inject (supported ha) (supported hb) eq)) (pool_nodup s h)
    · rw [List.length_map,size,Sampling.total,List.length_finRange]
    intro ys hit
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hit
    exact draw_mem _ _ (List.length_map ..)
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr (draw_mem _ (observe x) (List.length_map ..)))
  exact inject (supported ht) off eq ▸ ht

#print axioms pool_nodup
#print axioms pool_member
end
end No.NativeWorld
