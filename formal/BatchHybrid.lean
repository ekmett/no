import FrameView
import MaskedView

/- A release may share a fixed observer with all the other releases.
   Change one independent coordinate at a time, preserving multiplicity. -/
namespace No.BatchHybrid
open LateMask (Close)
open Distance (count)
variable {I A B : Type}

def product : List (List A) → List (List A)
  | [] => [[]]
  | xs::xss => xs.flatMap fun x => (product xss).map (x :: ·)

inductive Picks (xs : I → List A) : List I → List A → Prop
  | nil : Picks xs [] []
  | cons {i is a as} (hit : a ∈ xs i) (tail : Picks xs is as) : Picks xs (i::is) (a::as)

theorem mem {is : List I} {xs : I → List A} {as : List A} :
    as ∈ product (is.map xs) ↔ Picks xs is as := by
  induction is generalizing as with
  | nil =>
    simp only [List.map_nil,product,List.mem_singleton]
    exact ⟨fun h => h ▸ .nil, fun h => by cases h; rfl⟩
  | cons i is ih =>
    simp only [List.map_cons,product,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨x,h,y,k,rfl⟩
      exact .cons h (ih.mp k)
    · intro z
      cases z with
      | cons h k => exact ⟨_,h,_,ih.mpr k,rfl⟩

theorem positive {xss : List (List A)} (live : ∀ xs ∈ xss, 0 < xs.length) :
    0 < (product xss).length := by
  induction xss with
  | nil => simp [product]
  | cons xs xss ih =>
    have h := Nat.mul_pos (live xs (by simp)) (ih fun x hx => live x (by simp [hx]))
    simpa [product,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm] using h

theorem positive_map {is : List I} {xs : I → List A} (live : ∀ i ∈ is, 0 < (xs i).length) :
    0 < (product (is.map xs)).length := by
  apply positive
  intro x h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact live i hi

theorem map_product (rows : I → List A) (f : A → B) (is : List I) :
    (product (is.map rows)).map (List.map f) =
      product (is.map fun i => (rows i).map f) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,product,List.map_flatMap,← ih,List.flatMap_map,List.map_map,
      Function.comp_def]

set_option exponentiation.threshold 520

private theorem chain {us vs ws : List A} {q t : Nat} (mid : 0 < vs.length)
    (first : Close 1 q us vs) (second : Close 1 t vs ws) : Close 1 (q+t) us ws := by
  intro P
  apply Nat.le_of_mul_le_mul_left _ mid
  have a := Nat.mul_le_mul_left ws.length (first P)
  have b := Nat.mul_le_mul_left us.length (second P)
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm,
    Nat.mul_left_comm] at a b ⊢
  omega

-- Averaging pointwise inequalities over an unchanged population costs no extra error.
private theorem average (cs : List I) (xs ys : List A) (f : I → A → B) {q : Nat}
    (law : ∀ i ∈ cs, Close 1 q (xs.map (f i)) (ys.map (f i))) :
    Close 1 q (cs.flatMap fun i => xs.map (f i)) (cs.flatMap fun i => ys.map (f i)) := by
  intro P
  have total :
      LateMask.B * (ys.length * count (cs.flatMap fun i => xs.map (f i)) P) ≤
      LateMask.B * (xs.length * count (cs.flatMap fun i => ys.map (f i)) P) +
      q * xs.length * ys.length * cs.length := by
    induction cs with
    | nil => simp [count,Distance.total]
    | cons i cs ih =>
      have head := law i List.mem_cons_self P
      simp only [List.length_map,Nat.one_mul] at head
      have tail := ih fun j h => law j (List.mem_cons_of_mem _ h)
      rw [List.flatMap_cons,List.flatMap_cons,Proximity.count_append,Proximity.count_append,
        List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      omega
  have h := Nat.mul_le_mul_left cs.length total
  rw [Nat.mul_add] at h
  simpa only [List.length_flatMap,List.map_map,Function.comp_def,List.length_map,
    List.map_const',List.sum_replicate_nat,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm] using h

private theorem head_step (xs ys : List A) (rs : List (List A)) (run : List A → B)
    {q : Nat} (law : ∀ r ∈ rs, Close 1 q (xs.map fun a => run (a::r))
      (ys.map fun a => run (a::r))) :
    Close 1 q (xs.flatMap fun a => rs.map fun r => run (a::r))
      (ys.flatMap fun a => rs.map fun r => run (a::r)) := by
  have h := average rs xs ys (fun r a => run (a::r)) law
  have swap (as : List A) := MaskedView.swap rs as (fun r a => run (a::r))
  exact FrameView.permute (FrameView.permute h.symm (swap xs)).symm (swap ys)

/-- Hold the observer fixed, even when it consults the same oracle in several
    coordinates. A one-position bound must hold with every attainable prefix
    of replacement draws and suffix of original draws held fixed. -/
theorem hybrid (is : List I) (xs ys : I → List A) (run : List A → B) {q : Nat}
    (live : ∀ i ∈ is, 0 < (xs i).length ∧ 0 < (ys i).length)
    (step : ∀ before i after, is = before ++ i::after →
      ∀ l ∈ product (before.map ys), ∀ r ∈ product (after.map xs),
        Close 1 q ((xs i).map fun a => run (l ++ a::r))
          ((ys i).map fun a => run (l ++ a::r))) :
    Close 1 (is.length*q) ((product (is.map xs)).map run) ((product (is.map ys)).map run) := by
  induction is generalizing run with
  | nil =>
    intro P
    exact Nat.le_add_right _ _
  | cons i is ih =>
    have rest := fun j hj => live j (List.mem_cons_of_mem i hj)
    have mid := positive_map (is:=is) (xs:=xs) fun j h => (rest j h).1
    have first := head_step (xs i) (ys i) (product (is.map xs)) run
      (step [] i is rfl [] (by simp [product]))
    have second : Close 1 (is.length*q)
        ((ys i).flatMap fun a => (product (is.map xs)).map fun r => run (a::r))
        ((ys i).flatMap fun a => (product (is.map ys)).map fun r => run (a::r)) := by
      apply average (ys i) (product (is.map xs)) (product (is.map ys)) (fun a r => run (a::r))
      intro a ha
      apply ih _ rest
      intro before j after eq l hl r hr
      have pre : a::l ∈ product ((i::before).map ys) :=
        mem.mpr (.cons ha (mem.mp hl))
      exact step (i::before) j after (by simp [eq]) (a::l) pre r hr
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp only [List.map_cons,product,List.map_flatMap,List.map_map,Function.comp_def]
    apply chain _ first second
    simpa [List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm] using
      Nat.mul_pos (live i List.mem_cons_self).2 mid

#print axioms mem
#print axioms positive
#print axioms map_product
#print axioms hybrid
end No.BatchHybrid
