import ChoiceResolved
import Std.Data.TreeSet.Lemmas

/- Read the selected values in source order. Opaque names are keys,
   references follow earlier answers, and zero names the owning slot. -/
namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open ChoiceTape (Within)

def Earlier (base : Nat) (rows : List Data) : Prop :=
  0 < base ∧ ∀ (i : Nat) (r : Data), rows[i]? = some r → ∀ v ∈ r.values, v < base+i

def Values (base : Nat) (rows : List Data) (js ks : List Nat) : Prop :=
  ks.length = rows.length ∧ ∀ (i : Nat) (r : Data) (j v : Nat),
    rows[i]? = some r → js[i]? = some j → r.values[j]? = some v →
      ks[i]? = some (result base ks i v)

private def terminals (base : Nat) (rows : List Data) :=
  rows.zipIdx.flatMap fun (r,i) => r.values.filterMap fun v =>
    if v = 0 then some (base+i) else if v < base then some v else none

def vocabulary (base : Nat) (rows : List Data) :=
  (Std.TreeSet.ofList (terminals base rows)).toList

private def step (base : Nat) (ks : Array Nat) (p : Data × Nat) :=
  let v := p.1.values[p.2]?.getD 0
  ks.push (if v = 0 then base+ks.size else if v < base then v else ks[v-base]?.getD 0)

def computed (base : Nat) (rows : List Data) (js : List Nat) : List Nat :=
  ((rows.zip js).foldl (step base) #[]).toList

variable {base i : Nat} {rows : List Data} {js ks : List Nat}

theorem distinct (base : Nat) (rows : List Data) : (vocabulary base rows).Nodup :=
  Std.TreeSet.distinct_toList.imp fun h eq => h (by rw [eq]; simp)

theorem selected (ok : Within (widths rows) js) (bound : i < rows.length) :
    ∃ r j v, rows[i]? = some r ∧ js[i]? = some j ∧ r.values[j]? = some v := by
  induction rows generalizing js i with
  | nil => contradiction
  | cons r rows ih =>
    cases ok with
    | cons lt rest =>
      cases i with
      | zero => exact ⟨_,_,_,rfl,rfl,List.getElem?_eq_getElem lt⟩
      | succ i => exact ih rest (Nat.lt_of_succ_lt_succ bound)

private theorem size (ps : List (Data × Nat)) (a : Array Nat) :
    (ps.foldl (step base) a).size = a.size + ps.length := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih => simp [ih,step]; omega

private theorem stable (ps : List (Data × Nat)) {a : Array Nat} (h : i < a.size) :
    (ps.foldl (step base) a)[i]? = a[i]? := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,ih (by simp [step]; omega)]
    simp only [step,Array.getElem?_push,if_neg (Nat.ne_of_lt h)]

private theorem prior_result {v : Nat} {xs ys : List Nat} (bound : v < base+i)
    (same : ∀ k < i, xs[k]? = ys[k]?) :
    result base xs i v = result base ys i v := by
  by_cases h : v < base
  · simp [result,key,h]
  · simp [result,key,h,same (v-base) (by omega)]

theorem computes (prior : Earlier base rows) (ok : Within (widths rows) js) :
    Values base rows js (computed base rows js) := by
  constructor
  · simp [computed,size,List.length_zip,ok.length_eq,widths]
  intro i r j v row digit value
  have pair : (rows.zip js)[i]? = some (r,j) := List.getElem?_zip_eq_some.mpr ⟨row,digit⟩
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp pair
  have parts := List.take_append_drop i (rows.zip js)
  rw [List.drop_eq_getElem_cons bound,eq] at parts
  let a := ((rows.zip js).take i).foldl (step base) #[]
  let tail := (rows.zip js).drop (i+1)
  have len : a.size = i := by simp [a,size,List.length_take_of_le (Nat.le_of_lt bound)]
  have form : computed base rows js = (tail.foldl (step base) (step base a (r,j))).toList := by
    unfold computed
    rw [← parts,List.foldl_append,List.foldl_cons]
  rw [form,prior_result (ys:=a.toList) (prior.2 i r row v (List.mem_of_getElem? value))]
  · rw [Array.getElem?_toList,stable _ (by simp [step,len])]
    simp only [step,value,Option.getD_some,Array.getElem?_push,len,if_true,result,key,Array.getElem?_toList]
  · intro k lt
    rw [Array.getElem?_toList,stable _ (by simp [step,len];omega)]
    simp [step,Array.getElem?_push,len,Nat.ne_of_lt lt]

theorem unique (prior : Earlier base rows) (ok : Within (widths rows) js)
    (spec : Values base rows js ks) : computed base rows js = ks := by
  have made := computes prior ok
  apply List.ext_getElem?
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases inside : i < rows.length
    · obtain ⟨r,j,v,row,digit,value⟩ := selected ok inside
      rw [made.2 i r j v row digit value,spec.2 i r j v row digit value,
        prior_result (prior.2 i r row v (List.mem_of_getElem? value)) ih]
    · rw [List.getElem?_eq_none (by rw [made.1]; omega),
        List.getElem?_eq_none (by rw [spec.1]; omega)]

theorem support (prior : Earlier base rows) (ok : Within (widths rows) js)
    (spec : Values base rows js ks) : ks ⊆ vocabulary base rows := by
  intro k mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  clear mem
  induction i using Nat.strongRecOn generalizing k with
  | ind i ih =>
    have inside : i < rows.length := spec.1 ▸ (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨r,j,v,row,digit,value⟩ := selected ok inside
    have listed := List.mem_of_getElem? value
    have lt := prior.2 i r row v listed
    have terminal : (if v = 0 then some (base+i) else if v < base then some v else none)
        = some k → k ∈ vocabulary base rows := by
      intro found
      rw [vocabulary,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem]
      exact List.mem_flatMap.mpr ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr row,
        List.mem_filterMap.mpr ⟨v,listed,found⟩⟩
    have eq := Option.some.inj ((spec.2 i r j v row digit value).symm.trans hit)
    by_cases ref : v < base
    · apply terminal
      by_cases z : v = 0 <;> simpa [result,key,ref,z] using eq
    · have pos := prior.1
      have earlier : v-base < i := by omega
      have bound : v-base < ks.length := by rw [spec.1]; omega
      have back := List.getElem?_eq_getElem bound
      apply ih _ earlier
      simpa [result,key,ref,Nat.ne_of_gt (by omega : 0 < v),back] using eq

#print axioms vocabulary
#print axioms computed
#print axioms computes
#print axioms unique
#print axioms support
#print axioms distinct
end No.ChoiceRelation.Resolved
