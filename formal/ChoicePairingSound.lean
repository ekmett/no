import ChoicePairing
import ChoiceExact
namespace No.ChoiceRelation.Pairing
set_option autoImplicit false
open ChoiceTape (Within)
variable {v : View} {c : Code} {ns js : List Nat} {i j n k d : Nat}

private theorem row_at (bounds : Within ns js) (size : ns[i]? = some n) :
    ∃ j, js[i]? = some j ∧ j < n := by
  induction bounds generalizing i with
  | nil => contradiction
  | cons lt _ ih =>
    cases i with
    | zero => cases size; exact ⟨_,rfl,lt⟩
    | succ i => exact ih size

private theorem change_row (bounds : Within ns js) (size : ns[i]? = some n)
    (bound : j < k) : Within (ns.set i k) (js.set i j) := by
  induction bounds generalizing i with
  | nil => contradiction
  | cons lt tail ih =>
    cases i with
    | zero => exact .cons bound tail
    | succ i => exact .cons lt (ih size)

private theorem restore (seen : js[i]? = some j) : js.set i j = js := by
  apply List.ext_getElem?
  intro r
  rw [List.getElem?_set]
  split
  · subst r; rw [if_pos (List.getElem?_eq_some_iff.mp seen).choose, seen]
  · rfl

private theorem fresh (seen : js[i]? = some j) :
    (js.set i k ++ [d])[i]? = some k := by
  have lt := (List.getElem?_eq_some_iff.mp seen).choose
  simp [List.getElem?_append_left,lt]

private theorem tail (size : js.length = n) :
    (js.set i k ++ [d])[n]? = some d := by
  rw [List.getElem?_append_right (by simp [size])]
  simp [size]

private theorem certified (ok : check v c) :
    v.paid ∧ ∃ n, v.sizes[c.row]? = some n ∧ c.verify n ∧
    (∀ t ∈ v.tests, c.consistent n t.left ∧ c.consistent n t.right) ∧ (c.table v).paid := by
  unfold check at ok
  cases row : v.sizes[c.row]? <;> simp [row,List.all_eq_true] at ok ⊢
  grind

private theorem put_ok (ok : c.verify n) (lt : j < n) :
    (c.put j).1 < c.width ∧ (c.put j).2 < 3 ∧ c.active (c.put j).1 (c.put j).2 ∧
    c.get (c.put j).1 (c.put j).2 = j := by
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ (List.mem_range.mpr lt)
  simpa [Code.active,and_assoc] using yes

private theorem get_ok (ok : c.verify n) (bound : k < c.width) (bit : d < 3)
    (enabled : c.active k d) : c.get k d < n ∧ c.put (c.get k d) = (k,d) := by
  have yes := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _
    (List.mem_range.mpr bound)) _ (List.mem_range.mpr bit)
  simp [Code.active] at enabled
  simpa [enabled] using yes

private theorem activation (here : js[c.row]? = some k) (last : js[n]? = some d)
    (bit : d < 3) : (c.link n).Agrees js ↔ c.active k d := by
  have small : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases small with rfl|rfl|rfl <;>
    simp [Code.link,Observation.Agrees,Endpoint.lookup,here,last,Code.active]

private theorem observe {e : Endpoint} (fit : e.Fits v.sizes)
    (len : js.length = v.sizes.length) (seen : js[c.row]? = some j)
    (lt : j < n) (checked : c.consistent n e) :
    (c.reduce e).lookup (c.up js) = e.lookup js := by
  by_cases eq : e.row = c.row
  · simp only [Code.consistent,eq,if_pos] at checked
    have hit := List.all_eq_true.mp checked _ (List.mem_range.mpr lt)
    have atRow : (c.reduce e).row = c.row := by simp [Code.reduce,eq]
    simp only [Endpoint.lookup,atRow,eq,Code.up,seen,Option.getD_some,fresh seen]
    simpa using hit
  · have inside := (List.getElem?_eq_some_iff.mp fit).choose
    have first : e.row < (js.set c.row (c.put j).1).length := by simpa [len]
    simp [Code.reduce,eq,Endpoint.lookup,Code.up,seen,List.getElem?_append_left first,
      List.getElem?_set_ne (Ne.symm eq)]

-- The selected class preserves each actual endpoint reading. Nothing
-- requires distinct observations or different rows at the two ends.
private theorem tests (ok : check v c) (bounds : Within v.sizes js) :
    (∀ t ∈ (c.table v).tests, t.Agrees (c.up js)) ↔ ∀ t ∈ v.tests, t.Agrees js := by
  obtain ⟨paid,n,size,valid,same,_⟩ := certified ok
  obtain ⟨j,seen,lt⟩ := row_at bounds size
  obtain ⟨_,small,active,_⟩ := put_ok valid lt
  have link : (c.link v.sizes.length).Agrees (c.up js) := by
    simp only [Code.up,seen,Option.getD_some]
    exact (activation (fresh seen) (tail bounds.length_eq) small).mpr active
  simp only [Code.table,List.forall_mem_cons,link,true_and,List.forall_mem_map]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro mem
  have fit := (preflight_iff.mp paid).1.2 t mem
  simp only [Observation.Agrees,
    observe fit.1 bounds.length_eq seen lt (same t mem).1,
    observe fit.2 bounds.length_eq seen lt (same t mem).2]

theorem forward (ok : check v c) (valid : v.accepted js) :
    (c.table v).accepted (c.up js) ∧ c.down v.sizes.length (c.up js) = js := by
  obtain ⟨_,n,size,pairs,_⟩ := certified ok
  obtain ⟨j,seen,lt⟩ := row_at valid.1 size
  obtain ⟨bound,small,_,back⟩ := put_ok pairs lt
  refine ⟨⟨?_,(tests ok valid.1).mpr valid.2⟩,?_⟩
  · simp only [Code.table,Code.up,seen,Option.getD_some]
    exact (change_row valid.1 size bound).append (.cons small .nil)
  · have len := valid.1.length_eq
    have same : (js.set c.row (c.put j).1).length = v.sizes.length := by simp [len]
    simp only [Code.down,Code.up,seen,Option.getD_some,List.take_left' same,fresh seen,
      tail len,back,List.set_set,restore seen]

theorem backward (ok : check v c) (valid : (c.table v).accepted js) :
    v.accepted (c.down v.sizes.length js) ∧ c.up (c.down v.sizes.length js) = js := by
  obtain ⟨_,n,size,pairs,_⟩ := certified ok
  obtain ⟨xs,ds,rfl,bounds,digit⟩ := Within.append_iff.mp valid.1
  obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp (show ds.length = 1 from digit.length_eq)
  have small : d < 3 := by cases digit; assumption
  have len : xs.length = v.sizes.length := by simpa using bounds.length_eq
  have inside := (List.getElem?_eq_some_iff.mp size).choose
  have newSize : (v.sizes.set c.row c.width)[c.row]? = some c.width :=
    List.getElem?_set_self inside
  obtain ⟨k,seen,lt⟩ := row_at bounds newSize
  have head : (xs ++ [d])[c.row]? = some k := by
    rwa [List.getElem?_append_left (by omega)]
  have last : (xs ++ [d])[v.sizes.length]? = some d := by
    rw [List.getElem?_append_right (by omega)]; simp [len]
  have live := (activation head last small).mp (valid.2 _ List.mem_cons_self)
  obtain ⟨bound,undo⟩ := get_ok pairs lt small live
  have down : c.down v.sizes.length (xs ++ [d]) = xs.set c.row (c.get k d) := by
    simp only [Code.down,head,last,Option.getD_some,List.take_left' len]
  have prior : Within v.sizes (c.down v.sizes.length (xs ++ [d])) := by
    simpa only [List.set_set,restore size,down] using change_row bounds newSize bound
  have up : c.up (c.down v.sizes.length (xs ++ [d])) = xs ++ [d] := by
    have atRow := List.getElem?_set_self (l:=xs) (a:=c.get k d) (i:=c.row) (by omega)
    simp only [down,Code.up,atRow,Option.getD_some,undo,List.set_set,restore seen]
  exact ⟨⟨prior,(tests ok prior).mp (up.symm ▸ valid.2)⟩,up⟩

#print axioms forward
#print axioms backward

structure Exact (v : View) (p : Codebook) : Prop where
  encode : ∀ js, v.accepted js →
    p.physical.accepted (p.encode js) ∧ p.decode (p.encode js) = js
  decode : ∀ xs, p.physical.accepted xs →
    v.accepted (p.decode xs) ∧ p.encode (p.decode xs) = xs
  price : p.physical.price.1 ≤ v.price.1 ∧ p.physical.price.2 ≤ v.price.2
  paid : p.physical.paid ↔ v.paid

private theorem skip_exact (v : View) : Exact v (skip v) :=
  ⟨fun _ h => ⟨h,rfl⟩,fun _ h => ⟨h,rfl⟩,⟨Nat.le_refl _,Nat.le_refl _⟩,Iff.rfl⟩

private theorem prepend_exact {b : Codebook} (hit : step v i = some c)
    (saving : cheaper v (c.table v)) (tail : Exact (c.table v) b) :
    Exact v (prepend v c b) := by
  have paid : check v c := by
    simp [step,guard,Option.bind_eq_some_iff] at hit
    grind
  obtain ⟨before,_,_,_,_,after⟩ := certified paid
  simp [cheaper] at saving
  constructor
  · intro js active
    obtain ⟨ok,undo⟩ := forward paid active
    obtain ⟨held,back⟩ := tail.encode _ ok
    exact ⟨held,by simp only [prepend,Function.comp_apply,back,undo]⟩
  · intro xs active
    obtain ⟨ok,undo⟩ := tail.decode _ active
    obtain ⟨held,back⟩ := backward paid ok
    exact ⟨held,by simp only [prepend,Function.comp_apply,back,undo]⟩
  · exact ⟨Nat.le_trans tail.price.1 saving.1.1,Nat.le_trans tail.price.2 saving.1.2⟩
  · exact tail.paid.trans (iff_of_true after before)

theorem seek_exact (fuel credit : Nat) (v : View) (tried : List Nat) :
    Exact v (seek fuel credit v tried) := by
  induction fuel generalizing credit v tried with
  | zero => exact skip_exact v
  | succ fuel ih =>
    simp only [seek]
    split
    · exact skip_exact v
    split
    · exact skip_exact v
    split
    · exact ih ..
    split
    · exact prepend_exact (by assumption) (by assumption) (ih ..)
    · exact ih ..

theorem pack_exact (v : View) : Exact v (pack v) := by
  unfold pack
  split
  · exact seek_exact ..
  · exact skip_exact _

theorem pack_forward (ok : v.accepted js) :
    (pack v).physical.accepted ((pack v).encode js) ∧ (pack v).decode ((pack v).encode js) = js :=
  (pack_exact v).encode js ok

theorem pack_backward (ok : (pack v).physical.accepted js) :
    v.accepted ((pack v).decode js) ∧ (pack v).encode ((pack v).decode js) = js :=
  (pack_exact v).decode js ok

theorem pack_iff : v.accepted js ↔
    (pack v).physical.accepted ((pack v).encode js) ∧ (pack v).decode ((pack v).encode js) = js :=
  ⟨pack_forward,fun ⟨ok,eq⟩ => eq ▸ (pack_backward ok).1⟩

theorem pack_price (v : View) :
    (pack v).physical.price.1 ≤ v.price.1 ∧ (pack v).physical.price.2 ≤ v.price.2 :=
  (pack_exact v).price

theorem pack_paid : (pack v).physical.paid ↔ v.paid := (pack_exact v).paid

theorem pack_well (ok : (pack v).physical.paid) : WellFormed v.sizes v.tests :=
  (preflight_iff.mp (pack_paid.mp ok)).1

#print axioms pack_exact
#print axioms pack_forward
#print axioms pack_backward
#print axioms pack_iff
#print axioms pack_price
#print axioms pack_paid
#print axioms pack_well

-- Packing cannot turn a previously feasible plan into a capacity
-- failure, including when the caller appends a fixed public frame.
theorem pack_build {p : Tape} (old : build v.sizes v.tests = some p) :
    ∃ q, build (pack v).physical.sizes (pack v).physical.tests = some q ∧
      q.plan.slots.length ≤ p.plan.slots.length ∧ q.plan.gates.length ≤ p.plan.gates.length ∧
      ∀ js, (p.encode js).isSome ↔
        (q.encode ((pack v).encode js)).isSome ∧ (pack v).decode ((pack v).encode js) = js := by
  obtain ⟨wf,room,_⟩ := built old
  have paid := (pack_paid (v:=v)).mpr (room_preflight wf room)
  obtain ⟨slots,gates⟩ := pack_price v
  have fits : Room (pack v).physical.sizes (pack v).physical.tests :=
    ⟨Nat.le_trans slots room.1,Nat.le_trans gates room.2⟩
  obtain ⟨q,placed⟩ := Option.isSome_iff_exists.mp
    (build_iff.mpr ⟨(preflight_iff.mp paid).1,fits⟩)
  unfold View.price at slots gates
  rw [← size old,← size placed] at slots gates
  refine ⟨q,placed,slots,gates,fun js => ?_⟩
  rw [encode_iff old,encode_iff placed]
  exact pack_iff

theorem bit_limit (paid : v.paid) : (v.sizes.max?.getD 0).log2 + 1 ≤ 12 := by
  cases h : v.sizes.max? with
  | none => decide
  | some n =>
    have mem := List.max?_mem h
    have positive := (preflight_iff.mp paid).1.1 n mem
    have lt : n < 4096 := by
      have total := (preflight_iff.mp paid).2.2.2.1
      obtain ⟨left,right,parts⟩ := List.append_of_mem mem
      rw [parts,List.sum_append_nat,List.sum_cons] at total
      omega
    exact (Nat.log2_lt (k:=12) (Nat.ne_of_gt positive)).mpr lt

#print axioms pack_build
#print axioms bit_limit
-- Preserve both endpoints of a self-test. Pairs formed by looking at
-- only one endpoint would give a smaller table with the wrong callers.
#guard Id.run do
  let ns := [23]
  let a := List.replicate 23 0
  let b := (List.range 23).map (· % 2)
  let raw : View := ⟨ns,[⟨⟨0,a⟩,⟨0,b⟩⟩]⟩
  let wrong := group ⟨ns,[]⟩ 0 23
  if check raw wrong then return false
  let book := pack raw
  let v := book.physical
  let some t := build v.sizes v.tests | return false
  return v.price.1 < raw.price.1 && (List.range 23).all fun j =>
    let digits := book.encode [j]
    (t.encode digits).isSome == (j % 2 == 0) && book.decode digits == [j]

-- Equal labels at one endpoint do not permit a pair if another
-- endpoint distinguishes the positions. A singleton has no spare bit.
#guard Id.run do
  let ns := [17]
  let tied := Endpoint.mk 0 (List.replicate 17 0)
  let unique := Endpoint.mk 0 (List.range 17)
  let v : View := ⟨ns,[⟨tied,tied⟩,⟨unique,unique⟩]⟩
  if (step v 0).isSome then return false
  let one : View := ⟨ns,[]⟩
  let some c := step one 0 | return false
  let out := c.table one
  let some t := build out.sizes out.tests | return false
  let k := (c.put 16).1
  return (t.encode [k,0]).isSome && (t.encode [k,1]).isNone && (t.encode [k,2]).isNone

-- Fewer slots alone are insufficient if the gate count increases.
#guard Id.run do
  let labels := List.replicate 9 0 ++ [1,2]
  let v : View := ⟨[11,3],[⟨⟨0,labels⟩,⟨1,[0,1,2]⟩⟩]⟩
  let some c := step v 0 | return false
  let alt := (c.table v).price
  return alt.1 < v.price.1 && v.price.2 < alt.2 && (pack v).physical.price == v.price

end No.ChoiceRelation.Pairing
