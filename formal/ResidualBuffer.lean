import ResidualCredit
import SwapRemove

/- Sparse signed residuals on original wire IDs. Equality of two
   projected roots never changes the source occurrence to expand. -/
namespace No.Separator.Forms

abbrev Pair := Int × Int

def plus (a b : Pair) := (a.1+b.1,a.2+b.2)

def scaled (a : Pair) (k : Int) := (a.1*k,a.2*k)

def total (xs : List (Nat × Pair)) (v : Nat → Int) : Pair :=
  xs.foldr (fun p acc => plus (scaled p.2 (v p.1)) acc) (0,0)

structure Rows where
  constant : Pair
  columns : List (Nat × Pair)

def Rows.eval (r : Rows) (v : Nat → Int) := plus r.constant (total r.columns v)

def Rows.Holds (r : Rows) (v : Nat → Int) := r.eval v = (0,0)

@[simp] theorem plus_zero (a : Pair) : plus a (0,0) = a := by simp [plus]
@[simp] theorem zero_plus (a : Pair) : plus (0,0) a = a := by simp [plus]
@[simp] theorem zero_scaled (k : Int) : scaled (0,0) k = (0,0) := by simp [scaled]

theorem total_cons (i a xs v) :
    total ((i,a)::xs) v = plus (scaled a (v i)) (total xs v) := rfl

theorem total_snoc (xs i a v) :
    total (xs ++ [(i,a)]) v = plus (total xs v) (scaled a (v i)) := by
  induction xs with
  | nil => simp [total]
  | cons p ps ih =>
    obtain ⟨j,b⟩ := p
    rw [List.cons_append,total_cons,ih,total_cons]
    simp [plus,Int.add_assoc]

def fitsPair (a : Pair) : Bool :=
  decide (-2^127 ≤ a.1 ∧ a.1 < 2^127 ∧ -2^127 ≤ a.2 ∧ a.2 < 2^127)

-- The pending and final vectors each keep their own reserved capacity.
-- The allocator may decline. A failed add or reserve discards the trial.
structure Buffer where
  entries : List (Nat × Pair)
  capacity : Nat

def Buffer.empty : Buffer := ⟨[],0⟩

private inductive Update
  | overflow
  | missing
  | replaced (entries : List (Nat × Pair))

private def update (i : Nat) (a : Pair) : List (Nat × Pair) → Update
  | [] => .missing
  | (j,b)::xs =>
    if j = i then
      if fitsPair (plus b a) then .replaced ((j,plus b a)::xs) else .overflow
    else match update i a xs with
    | .replaced tail => .replaced ((j,b)::tail)
    | other => other

private theorem updated {xs ys i a} (hit : update i a xs = .replaced ys) (v) :
    total ys v = plus (total xs v) (scaled a (v i)) := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨j,b⟩ := pair
    rw [update] at hit
    split at hit
    · next same =>
      split at hit <;> try contradiction
      cases hit
      subst j
      rw [total_cons,total_cons]
      simp [plus,scaled,Int.add_mul];omega
    · cases carried : update i a xs <;> rw [carried] at hit <;> try contradiction
      cases hit
      rw [total_cons,total_cons,ih carried]
      simp [plus,Int.add_assoc]

abbrev Reserve := Nat → Option Nat

private def append (grow : Reserve) (b : Buffer) (i : Nat) (a : Pair) (n : Nat) :
    Attempt Buffer :=
  let add := fun cap => Buffer.mk (b.entries ++ [(i,a)]) cap
  if b.entries.length = b.capacity then
    debit n (b.entries.length+1) fun left =>
      match grow b.entries.length with
      | some cap => if b.entries.length < cap then .ok (add cap,left) else .error left
      | none => .error left
  else .ok (add b.capacity,n)

def addTerm (grow : Reserve) (b : Buffer) (i : Nat) (a : Pair) (n : Nat) : Attempt Buffer :=
  if a = (0,0) then .ok (b,n) else
  debit n (b.entries.length+2) fun left =>
    match update i a b.entries with
    | .overflow => .error left
    | .missing => append grow b i a left
    | .replaced xs => .ok ({b with entries := xs},left)

variable {grow : Reserve} {b : Buffer} {i : Nat} {a : Pair} {n : Nat}

private theorem append_ok (v : Nat → Int) :
    Paid n (append grow b i a n) (fun out =>
      total out.entries v = plus (total b.entries v) (scaled a (v i))) := by
  rw [append]
  dsimp only
  split
  · apply debit_ok
    intro left _
    split
    · split
      · exact delivered _ (total_snoc ..)
      · exact declined ..
    · exact declined ..
  · exact delivered _ (total_snoc ..)

theorem addTerm_ok (v : Nat → Int) :
    Paid n (addTerm grow b i a n) (fun out =>
      total out.entries v = plus (total b.entries v) (scaled a (v i))) := by
  rw [addTerm]
  split
  · next zero => exact delivered _ (by simp [zero])
  · apply debit_ok
    intro left _
    cases hit : update i a b.entries with
    | overflow => exact declined ..
    | missing => exact append_ok v
    | replaced xs => exact delivered _ (updated hit v)

theorem scan_paid (active : a ≠ (0,0)) (grow : Reserve) (b : Buffer) (i n : Nat) :
    balance (addTerm grow b i a n) ≤ n-(b.entries.length+2) := by
  rw [addTerm,if_neg active]
  apply debit_spent
  intro left _
  cases hit : update i a b.entries with
  | overflow | replaced => exact Nat.le_refl _
  | missing => exact (append_ok (grow:=grow) (b:=b) (i:=i) (a:=a) (n:=left) Int.ofNat).limit

theorem allocation_paid (active : a ≠ (0,0)) (absent : ∀ p ∈ b.entries, p.1 ≠ i)
    (full : b.entries.length = b.capacity) (grow : Reserve) (n : Nat) :
    balance (addTerm grow b i a n) ≤ n-(b.entries.length+2)-(b.entries.length+1) := by
  have miss {xs : List (Nat × Pair)} (none : ∀ p ∈ xs, p.1 ≠ i) :
      update i a xs = .missing := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨j,c⟩ := p
      have ne : j ≠ i := none _ List.mem_cons_self
      simp [update,ne,ih (fun q h => none q (List.mem_cons_of_mem _ h))]
  rw [addTerm,if_neg active,debit,miss absent,pay]
  by_cases paid : b.entries.length+2 ≤ n
  · rw [if_pos paid]
    dsimp only
    rw [append]
    dsimp only
    rw [if_pos full]
    apply debit_spent
    intro left _
    split
    · split <;> exact Nat.le_refl _
    · exact Nat.le_refl _
  · rw [if_neg paid]
    exact Nat.zero_le _

def UniqueBelow (level : Nat → Nat) (bound : Nat) (b : Buffer) : Prop :=
  (b.entries.map Prod.fst).Nodup ∧ ∀ k ∈ b.entries.map Prod.fst, level k ≤ bound

theorem UniqueBelow.includeTerm {level bound b i grow a n t rest}
    (old : UniqueBelow level bound b) (low : level i ≤ bound)
    (got : addTerm grow b i a n = .ok (t,rest)) :
    UniqueBelow level bound t := by
  have updatedKeys {xs ys} (hit : update i a xs = .replaced ys) :
      ys.map Prod.fst = xs.map Prod.fst := by
    induction xs generalizing ys with
    | nil => contradiction
    | cons x xs ih =>
      obtain ⟨j,c⟩ := x
      rw [update] at hit
      split at hit
      · split at hit <;> first | contradiction | cases hit;rfl
      · cases h : update i a xs <;> rw [h] at hit <;> try contradiction
        cases hit
        simp [ih h]
  have absent {xs} (hit : update i a xs = .missing) : i ∉ xs.map Prod.fst := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨j,c⟩ := x
      rw [update] at hit
      split at hit
      · split at hit <;> contradiction
      · next ne =>
        cases h : update i a xs <;> rw [h] at hit <;> try contradiction
        simp [Ne.symm ne,ih h]
  rw [addTerm] at got
  split at got
  · cases got;exact old
  rw [debit] at got
  split at got <;> try contradiction
  cases h : update i a b.entries <;> rw [h] at got
  · contradiction
  · have extended (cap) : UniqueBelow level bound ⟨b.entries ++ [(i,a)],cap⟩ := by
      simp only [UniqueBelow,List.map_append,List.map_cons,List.map_nil,List.nodup_append,
        List.forall_mem_append,List.forall_mem_cons]
      refine ⟨⟨old.1,by simp,?_⟩,old.2,low,by simp⟩
      intro j mem
      refine ⟨?_,by simp⟩
      intro eq
      subst j;exact absent h mem
    unfold append at got
    dsimp only at got
    split at got
    · rw [debit] at got
      repeat' first | contradiction | split at got
      cases got
      exact extended _
    · cases got;exact extended _
  · cases got
    unfold UniqueBelow at *
    rwa [updatedKeys h]

#print axioms addTerm_ok
#print axioms scan_paid
#print axioms allocation_paid
#print axioms UniqueBelow.includeTerm
end No.Separator.Forms

/- Expand the newest writer. Equal keys select the last occurrence
   in the current vector, including after earlier swaps. -/
namespace No.Separator.Forms

private abbrev Row := Nat × Pair

-- Some 0 already outranks every wire without a writer.
def level (priority : Nat → Option Nat) (i : Nat) :=
  ((priority i).map Nat.succ).getD 0

private def best (priority : Nat → Option Nat) (x : Row) : List Row → Nat × Nat
  | [] => (0,level priority x.1)
  | y::ys =>
    let (j,key) := best priority y ys
    let now := level priority x.1
    if key < now then (0,now) else (j+1,key)

def pick (priority : Nat → Option Nat) (xs : List (Nat × Pair)) :
    Option ((Nat × Pair) × List (Nat × Pair)) := do
  let x::tail := xs | none
  let (chosen,rest) ← SwapRemove.remove xs.toArray (best priority x tail).1
  return (chosen,rest.toList)

variable {priority : Nat → Option Nat} {xs rest : List (Nat × Pair)} {i : Nat} {a : Pair}

private theorem best_at (priority : Nat → Option Nat) (x : Row) (xs : List Row) :
    ∃ before z after, x::xs = before ++ z::after ∧
      best priority x xs = (before.length,level priority z.1) ∧
      (∀ q ∈ before, level priority q.1 ≤ level priority z.1) ∧
      ∀ q ∈ after, level priority q.1 < level priority z.1 := by
  induction xs generalizing x with
  | nil => exact ⟨[],x,[],rfl,rfl,by simp⟩
  | cons y ys ih =>
    obtain ⟨pre,z,post,split,bestTail,weak,strict⟩ := ih y
    rw [best,bestTail]
    dsimp only
    split
    · next wins =>
      refine ⟨[],x,y::ys,rfl,rfl,by simp,?_⟩
      rw [split,List.forall_mem_append,List.forall_mem_cons]
      exact ⟨fun q h => Nat.lt_of_le_of_lt (weak q h) wins,wins,
        fun q h => Nat.lt_trans (strict q h) wins⟩
    · next loses =>
      exact ⟨x::pre,z,post,by simp [split],rfl,
        List.forall_mem_cons.mpr ⟨Nat.le_of_not_lt loses,weak⟩,strict⟩

private theorem removed {ys : Array Row} {j : Nat} {z : Row} {zs : Array Row}
    (hit : SwapRemove.remove ys j = some (z,zs)) :
    ys[j]? = some z ∧ ys.toList.Perm (z::zs.toList) := by
  unfold SwapRemove.remove at hit
  split at hit <;> try contradiction
  next good =>
    cases hit
    refine ⟨Array.getElem?_eq_getElem good,?_⟩
    have last : ys.size-1 < ys.size := by omega
    let moved := ys.swap j (ys.size-1) good last
    have perm : ys.toList.Perm moved.toList :=
      (Array.perm_iff_toList_perm.mp (Array.swap_perm good last)).symm
    have size : moved.size = ys.size := by simp [moved]
    have back : moved.back! = ys[j] := by
      rw [Array.back!,size,getElem!_pos _ _ (by omega)]
      simp [moved]
    have push := Array.eq_push_pop_back!_of_size_ne_zero (xs:=moved) (by omega)
    rw [back] at push
    rw [push,Array.toList_push] at perm
    exact perm.trans (List.perm_append_comm (l₂:=[ys[j]]))

theorem transferred (hit : pick priority xs = some ((i,a),rest)) :
    xs.Perm ((i,a)::rest) ∧
    ∃ pre post, xs = pre ++ (i,a)::post ∧
      (∀ q ∈ pre, level priority q.1 ≤ level priority i) ∧
      ∀ q ∈ post, level priority q.1 < level priority i := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨pre,z,post,split,idx,weak,strict⟩ := best_at priority x xs
    rw [pick,idx] at hit
    obtain ⟨⟨_,tail⟩,removedAt,back⟩ := Option.bind_eq_some_iff.mp hit
    cases back
    obtain ⟨atSlot,perm⟩ := removed removedAt
    simp only [List.getElem?_toArray,split,List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at atSlot
    subst z
    exact ⟨perm,pre,post,split,weak,strict⟩

theorem pick_total (hit : pick priority xs = some ((i,a),rest)) (v : Nat → Int) :
    total xs v = plus (scaled a (v i)) (total rest v) := by
  have same {ys zs} (perm : List.Perm ys zs) : total ys v = total zs v := by
    induction perm with
    | nil => rfl
    | cons q _ ih => rw [total_cons,total_cons,ih]
    | swap p q _ =>
      obtain ⟨_,_⟩ := p
      obtain ⟨_,_⟩ := q
      simp only [total_cons,plus,Prod.mk.injEq]
      omega
    | trans _ _ left right => exact left.trans right
  exact same (transferred hit).1

-- The last two writers tie at index zero. The last element has no
-- writer, so it fills the vacated middle position.
#guard Id.run do
  let key := fun i : Nat => if i < 2 then some 0 else none
  let xs := [(0,(1,0)),(1,(0,1)),(2,(-1,1)),(3,(0,-1))]
  return pick key xs == some ((1,(0,1)),[(0,(1,0)),(3,(0,-1)),(2,(-1,1))]) &&
    pick (fun _ => none) xs == some ((3,(0,-1)),xs.take 3)

#print axioms pick_total
#print axioms transferred
end No.Separator.Forms
