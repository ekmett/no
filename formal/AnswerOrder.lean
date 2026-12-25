import AnswerSupport
import AffineView

/- A finite source of equally likely permutations. At each step choose
   any remaining key, without replacement. Rejected keys occupy positions
   in the ambient permutation but contribute no output. -/
namespace No.AnswerOrder
variable {α : Type} [DecidableEq α]

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

private theorem positive (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private def paths : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun x => (paths n (xs.erase x)).map (x :: ·)

def orders (xs : List α) := paths xs.length xs

private theorem step {xs : List α} {n} (len : xs.length = n+1) :
    orders xs = xs.flatMap fun x => (orders (xs.erase x)).map (x :: ·) := by
  unfold orders
  rw [len,paths,List.flatMap,List.flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  simp [List.length_erase_of_mem hx,len]

theorem permutations {xs : List α} (distinct : xs.Nodup) :
    (orders xs).Nodup ∧ ∀ ys, ys ∈ orders xs ↔ ys.Perm xs := by
  generalize len : xs.length = n
  induction n generalizing xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    simp [orders,paths]
  | succ n ih =>
    have next (x) (h : x ∈ xs) := ih (distinct.erase x) (by simp [List.length_erase_of_mem h,len])
    rw [step len]
    constructor
    · rw [List.Nodup,List.pairwise_flatMap]
      constructor
      · intro x h
        rw [List.pairwise_map]
        exact (next x h).1.imp (by simp)
      · exact distinct.imp (by simp; grind)
    · intro ys
      cases ys with
      | nil => simp [List.nil_perm]; grind
      | cons y ys =>
        simp only [List.mem_flatMap,List.mem_map,List.cons.injEq,List.cons_perm_iff_perm_erase]
        exact ⟨by
          rintro ⟨x,hx,zs,hzs,rfl,rfl⟩
          exact ⟨hx,((next x hx).2 _).mp hzs⟩,
          fun ⟨hy,perm⟩ => ⟨y,hy,ys,((next y hy).2 _).mpr perm,rfl,rfl⟩⟩

omit [DecidableEq α] in
private theorem sum_const {xs : List α} {f : α → Nat} {k}
    (same : ∀ x ∈ xs, f x = k) : (xs.map f).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [same x (by simp),ih (by simp_all),Nat.succ_mul,Nat.add_comm]

theorem size (xs : List α) : (orders xs).length = factorial xs.length := by
  generalize len : xs.length = n
  induction n generalizing xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    rfl
  | succ n ih =>
    rw [step len,List.length_flatMap,factorial,← len]
    exact sum_const (fun x h => by simp [ih (xs.erase x) (by simp [List.length_erase_of_mem h,len])])

omit [DecidableEq α] in
private theorem scale (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map f).sum * k = (xs.map fun x => f x * k).sum := by
  induction xs <;> simp_all [Nat.add_mul]

-- Combine the unique branch emitting the requested head with all the
-- branches whose first draw is rejected. Other branches contribute zero.
private theorem combine {xs : List α} {p : α → Bool} {f : α → Nat} {a k}
    (distinct : xs.Nodup) (head : a ∈ xs.filter p)
    (hit : f a = (xs.filter p).length * k)
    (miss : ∀ x ∈ xs, p x = true → a ≠ x → f x = 0)
    (skip : ∀ x ∈ xs, p x = false → f x = k) :
    (xs.map f).sum = xs.length * k := by
  have split := List.filter_append_perm p xs
  have front := List.perm_cons_erase head
  have fresh := (List.nodup_cons.mp (front.nodup (distinct.filter p))).1
  rw [← (split.map f).sum_nat,List.map_append,List.sum_append_nat,← split.length_eq,
    List.length_append,Nat.add_mul]
  congr 1
  · rw [(front.map f).sum_nat,List.map_cons,List.sum_cons,hit]
    have zero : (((xs.filter p).erase a).map f).sum = 0 := by
      rw [sum_const (k:=0) _,Nat.mul_zero]
      intro x hx
      obtain ⟨h,t⟩ := List.mem_filter.mp (List.mem_of_mem_erase hx)
      exact miss x h t (by rintro rfl; exact fresh hx)
    rw [zero,Nat.add_zero]
  · apply sum_const
    simp
    exact skip

def ways (xs : List α) (p : α → Bool) (seen : List α) :=
  (orders xs).countP fun order => seen.isPrefixOf (order.filter p)

/-- Among n! ambient orders with m accepted keys, a prescribed prefix
    leaving r accepted keys unreported occurs n! r! / m! times. -/
theorem prefix_count {xs seen rest : List α} {p : α → Bool}
    (distinct : xs.Nodup) (valid : (seen ++ rest).Perm (xs.filter p)) :
    ways xs p seen * factorial (xs.filter p).length =
      factorial xs.length * factorial rest.length := by
  generalize len : xs.length = n
  induction n generalizing xs seen with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    simp at valid
    obtain ⟨rfl,rfl⟩ := valid
    rfl
  | succ n ih =>
    cases seen with
    | nil =>
      simp only [List.nil_append] at valid
      rw [ways,List.countP_eq_length.mpr (by simp),size,len,valid.length_eq]
    | cons a seen =>
      rw [List.cons_append] at valid
      have head := (List.cons_perm_iff_perm_erase.mp valid).1
      have next (x) (h : x ∈ xs) {ys : List α}
          (perm : (ys ++ rest).Perm ((xs.erase x).filter p)) :=
        ih (distinct.erase x) perm (by simp [List.length_erase_of_mem h,len])
      rw [ways,step len,List.countP_flatMap,scale,factorial,Nat.mul_assoc,← len]
      apply combine distinct head
      · obtain ⟨ha,pa⟩ := List.mem_filter.mp head
        have link := (List.perm_cons_erase ha).filter p
        rw [List.filter_cons_of_pos pa] at link
        have sub := next a ha (valid.trans link).cons_inv
        simp only [Function.comp_def,List.countP_map,List.filter_cons_of_pos pa,List.isPrefixOf,
          beq_self_eq_true,Bool.true_and,link.length_eq,List.length_cons,factorial]
        rw [← sub, Nat.mul_left_comm, ways]
      · intro x _ px ne
        rw [Nat.mul_eq_zero]
        left
        simp [Function.comp_def,List.filter_cons_of_pos px,List.isPrefixOf,List.countP_eq_zero,ne]
      · intro x hx px
        have link := (List.perm_cons_erase hx).filter p
        rw [List.filter_cons_of_neg (by simp [px])] at link
        have sub := next x hx (ys:=a::seen) (valid.trans link)
        simp only [Function.comp_def,List.countP_map,link.length_eq,
          List.filter_cons_of_neg (p:=p) (a:=x) (by simp [px])]
        exact sub

theorem feasible {xs seen : List α} {p : α → Bool} (distinct : xs.Nodup) :
    0 < ways xs p seen ↔ ∃ rest, (seen ++ rest).Perm (xs.filter p) := by
  constructor
  · intro yes
    obtain ⟨order,h,pref⟩ := List.countP_pos_iff.mp yes
    obtain ⟨rest,eq⟩ := List.isPrefixOf_iff_prefix.mp pref
    exact ⟨rest,eq.symm ▸ (((permutations distinct).2 order).mp h).filter p⟩
  · rintro ⟨rest,valid⟩
    have pos := Nat.mul_pos (positive xs.length) (positive rest.length)
    rw [← prefix_count distinct valid] at pos
    exact Nat.pos_of_mul_pos_right pos

-- Taking the entire accepted order as prefix gives equal counts for
-- every such order, including the empty order if no key is accepted.
theorem order_count {xs ys : List α} {p : α → Bool}
    (distinct : xs.Nodup) (ok : ys.Perm (xs.filter p)) :
    (orders xs).countP (fun order => order.filter p == ys) * factorial ys.length =
      factorial xs.length := by
  have eq : (orders xs).countP (fun order => order.filter p == ys) = ways xs p ys := by
    apply List.countP_congr
    intro order h
    rw [beq_iff_eq,List.isPrefixOf_iff_prefix]
    have agree := (((permutations distinct).2 order).mp h).filter p
    exact ⟨by rintro rfl; exact List.prefix_refl _,
      fun pref => (pref.eq_of_length (ok.trans agree.symm).length_eq).symm⟩
  rw [eq,ok.length_eq]
  simpa [factorial] using prefix_count distinct (seen:=ys) (rest:=[]) (by simpa using ok)

/-- Conditional on any feasible prefix, each remaining key occurs next
    in one out of every rest.length equally weighted continuations. -/
theorem next_key {xs seen rest : List α} {p : α → Bool} {x : α}
    (distinct : xs.Nodup) (valid : (seen ++ rest).Perm (xs.filter p)) (live : x ∈ rest) :
    0 < ways xs p seen ∧
    ways xs p seen = rest.length * ways xs p (seen ++ [x]) := by
  have first := List.perm_cons_erase live
  have more : ((seen ++ [x]) ++ rest.erase x).Perm (xs.filter p) := by
    rw [List.append_assoc,List.singleton_append]
    exact (first.symm.append_left _).trans valid
  have before := prefix_count distinct valid
  have after := prefix_count distinct more
  constructor
  · exact (feasible distinct).mpr ⟨rest,valid⟩
  · apply Nat.mul_right_cancel (positive (xs.filter p).length)
    rw [before, Nat.mul_assoc, after,first.length_eq,List.length_cons,factorial,Nat.mul_left_comm]

-- A membership test only needs to agree with existential projection on
-- the ambient keys. The projected rows may themselves contain duplicates.
theorem projected {q rows} (ok : AnswerSupport.enumerate q = some rows)
    (observe : List Int → α) {xs : List α} {p : α → Bool}
    (distinct : xs.Nodup) (cover : ∀ row ∈ rows, observe row ∈ xs)
    (test : ∀ x ∈ xs, p x = true ↔ x ∈ rows.map observe) :
    (xs.filter p).Nodup ∧
    (∀ x, x ∈ xs.filter p ↔ ∃ row, SignedText.Statement q row.toArray ∧ observe row = x) ∧
    ∀ seen rest, (seen ++ rest).Perm (xs.filter p) →
      ways xs p seen * factorial (xs.filter p).length =
        factorial xs.length * factorial rest.length := by
  refine ⟨distinct.filter _,?_,fun _ _ valid => prefix_count distinct valid⟩
  intro x
  rw [← AnswerSupport.projected ok observe,List.mem_filter]
  constructor
  · exact fun ⟨hx,yes⟩ => (test x hx).mp yes
  · intro yes
    have hx : x ∈ xs := by
      obtain ⟨row,hit,rfl⟩ := List.mem_map.mp yes
      exact cover row hit
    exact ⟨hx,(test x hx).mpr yes⟩

-- A finite reference implementation. Deduplicate the observable keys
-- before shuffling, then accept iff some *whole* row is a witness.
section
variable [Hashable α]

def keys (rows : List (List Int)) (observe : List Int → α) :=
  (Std.HashSet.ofList (rows.map observe)).toList

def accepts (q : SignedText.Query) (rows : List (List Int)) (observe : List Int → α) (x : α) :=
  rows.any fun row => observe row == x && decide (SignedText.Statement q row.toArray)

theorem source {q rows} (ok : AnswerSupport.candidates q = some rows)
    (observe : List Int → α) :
    let xs := keys rows observe
    let p := accepts q rows observe
    (xs.filter p).Nodup ∧
    (∀ x, x ∈ xs.filter p ↔ ∃ row, SignedText.Statement q row.toArray ∧ observe row = x) ∧
    ∀ seen rest, (seen ++ rest).Perm (xs.filter p) →
      ways xs p seen * factorial (xs.filter p).length =
        factorial xs.length * factorial rest.length := by
  have checked : AnswerSupport.enumerate q =
      some (rows.filter fun row => decide (SignedText.Statement q row.toArray)) := by
    simp [AnswerSupport.enumerate,ok]
  apply projected checked observe
  · exact Std.HashSet.distinct_toList.imp (by simp)
  · intro row h
    simpa [keys,Std.HashSet.mem_ofList] using List.mem_map_of_mem (f := observe)
      (List.mem_filter.mp h).1
  · intro x _
    simp [accepts,List.mem_map]
    grind

end

-- With one bit per original argument, only visible axes participate
-- in the permutation. A draw returns an independently checked completion.
theorem visible_next {q mask allow p} (ok : AnswerSupport.visible q mask allow = some p)
    {seen rest key} (valid : (seen ++ rest).Perm (p.keys.filter p.accepts))
    (live : key ∈ rest) :
    (∃ i, p.key? i = some key ∧ ∀ j, p.key? j = some key → j = i) ∧
    (∃ row, p.witness key = some row ∧ SignedText.Statement q row.toArray ∧
      allow row.toArray = true ∧ AnswerSupport.select mask row = key) ∧
    0 < ways p.keys p.accepts seen ∧
    ways p.keys p.accepts seen = rest.length * ways p.keys p.accepts (seen ++ [key]) := by
  have mem := valid.mem_iff.mp (List.mem_append_right seen live)
  obtain ⟨row,hit⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp mem).2
  obtain ⟨i,rank⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp mem).1
  rw [← AnswerSupport.Projection.key_eq] at rank
  exact ⟨⟨i,rank,fun _ eq => AnswerSupport.rank_unique ok eq rank⟩,
    ⟨row,hit,AnswerSupport.witness_ok ok hit⟩,
    next_key (AnswerSupport.visible_exact ok).1 valid live⟩

#print axioms visible_next
#print axioms source
#print axioms permutations
#print axioms size
#print axioms prefix_count
#print axioms feasible
#print axioms order_count
#print axioms next_key
#print axioms projected
end No.AnswerOrder

/- In one projected group the anchor stays an original signed coordinate.
   The other coordinates are stored by their offsets from that anchor.
   Different clauses may give different offsets and overlap completely. -/
namespace No.AnswerOrder.Axis
open AffineView

abbrev Point (n : Nat) := Int × (Fin n → Int)
variable {n : Nat} (flip : Fin n → Bool)

def encode (key : Point n) : Point n :=
  (key.1, fun i => if flip i then key.2 i + key.1 else key.2 i - key.1)

def decode (point : Point n) : Point n :=
  (point.1, fun i => (View.mk (flip i) (point.2 i)).eval point.1)

@[simp] theorem decode_encode (x : Point n) : decode flip (encode flip x) = x := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases h : flip i <;> simp [decode,encode,View.eval,h] <;> omega

@[simp] theorem encode_decode (x : Point n) : encode flip (decode flip x) = x := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases h : flip i <;> simp [decode,encode,View.eval,h] <;> omega

def offsets (anchor : View) (members : Fin n → View) :=
  fun i => if flip i then (members i).offset + anchor.offset else (members i).offset - anchor.offset

theorem coordinate (a : View) (m : Fin n → View) (r : Int)
    (signs : ∀ i, flip i = ((m i).reflected != a.reflected)) :
    encode flip (a.eval r, fun i => (m i).eval r) = (a.eval r, offsets flip a m) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases h : a.reflected <;> cases g : (m i).reflected <;>
    simp [encode,offsets,View.eval,signs,h,g] <;> omega

-- Each offset vector has a single lane. Its merged anchor runs must
-- cover all contributing clauses without ranking an anchor twice.
abbrev Lane (n : Nat) := (Fin n → Int) × List Int

def points (lanes : List (Lane n)) :=
  lanes.flatMap fun lane => lane.2.map fun x => decode flip (x,lane.1)

theorem distinct {lanes : List (Lane n)} (separate : (lanes.map Prod.fst).Nodup)
    (merged : ∀ lane ∈ lanes, lane.2.Nodup) : (points flip lanes).Nodup := by
  have injective : Function.Injective (decode flip) := by
    intro x y eq
    simpa using congrArg (encode flip) eq
  rw [points,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro lane mem
    rw [List.pairwise_map]
    exact (merged lane mem).imp (fun ne eq => ne (congrArg Prod.fst (injective eq)))
  · rw [List.Nodup,List.pairwise_map] at separate
    apply separate.imp
    intro a b ne x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.snd (injective eq))

-- Each checked source row needs one contributing forest. Different
-- private derivations can map to the same key. Membership checks the
-- original tuple, while the permutation ranges over the smaller list.
open scoped Classical in
theorem projected {q rows} (ok : AnswerSupport.enumerate q = some rows)
    (observe : List Int → Point n)
    {lanes : List (Lane n)} (separate : (lanes.map Prod.fst).Nodup)
    (merged : ∀ lane ∈ lanes, lane.2.Nodup)
    (witness : ∀ row ∈ rows, ∃ (a : View) (m : Fin n → View) (r : Int) (xs : List Int),
        observe row = (a.eval r, fun i => (m i).eval r) ∧
        (∀ i, flip i = ((m i).reflected != a.reflected)) ∧
        (offsets flip a m,xs) ∈ lanes ∧ a.eval r ∈ xs)
    {p : Point n → Bool}
    (test : ∀ x ∈ points flip lanes, p x = true ↔ x ∈ rows.map observe) :
    let xs := points flip lanes
    (xs.filter p).Nodup ∧
    (∀ x, x ∈ xs.filter p ↔ ∃ row, SignedText.Statement q row.toArray ∧ observe row = x) ∧
    ∀ seen rest, (seen ++ rest).Perm (xs.filter p) →
      ways xs p seen * factorial (xs.filter p).length =
        factorial xs.length * factorial rest.length := by
  refine No.AnswerOrder.projected ok observe (distinct flip separate merged) ?_ test
  intro row h
  obtain ⟨a,m,r,xs,eq,signs,mem,hit⟩ := witness row h
  apply List.mem_flatMap.mpr
  refine ⟨_,mem,List.mem_map.mpr ⟨_,hit,?_⟩⟩
  change decode flip (a.eval r, offsets flip a m) = _
  rw [← coordinate flip a m r signs,decode_encode,eq]

#print axioms encode_decode
#print axioms decode_encode
#print axioms coordinate
#print axioms distinct
#print axioms projected
end No.AnswerOrder.Axis
