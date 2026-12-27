import ChoiceBlocks

namespace No.ChoiceRelation.Joint.Blocks
set_option autoImplicit false
open ChoiceTape (Within pack unpack count)

variable {ns js full sizes rs : List Nat} {mask keep : List Bool} {cs : Classes}
    {i k aux t : Nat}

theorem digits_empty (ok : Within ns js) : digits #[] ns i js = js := by
  induction ok generalizing i with
  | nil => rfl
  | cons _ _ ih => simp [digits,label,ih]

private theorem bounded (ok : Within ns js) : Within ns (digits cs ns i js) := by
  induction ok generalizing i with
  | nil => exact .nil
  | cons lt _ ih =>
    rw [digits]
    refine .cons ?_ ih
    unfold label
    split
    · exact Nat.mod_lt _ (Nat.zero_lt_of_lt lt)
    · exact lt

theorem links_at (ok : Within ns js)
    (seen : ∀ j < js.length, full[i+j]? = js[j]?) (last : full[aux]? = some k)
    (rank : rs[k]? = some t) :
    (∀ e ∈ links cs aux ns i rs, e.Agrees full) ↔ unpack ns t = digits cs ns i js := by
  induction ok generalizing i rs t with
  | nil => simp [links,unpack,digits]
  | @cons j n ns js lt _ ih =>
    have head : full[i]? = some j := by simpa using seen 0 (by simp)
    have tail (r : Nat) (h : r < js.length) : full[i+1+r]? = js[r]? := by
      rw [show i+1+r = i+(r+1) by omega]
      exact seen (r+1) (by simpa using h)
    rw [links,unpack,digits]
    split
    · subst n
      have zero : label cs i 1 j = 0 := by
        unfold label
        split
        · exact Nat.mod_one _
        · omega
      simp [ih tail rank,zero,Nat.mod_one]
    · have next : (rs.map (· / n))[k]? = some (t / n) := by simp [rank]
      rw [List.forall_mem_cons,ih tail next]
      simp [Observation.Agrees,Endpoint.lookup,head,last,rank,List.getElem?_range lt,eq_comm]

private theorem member : i ∈ support keep ↔ keep[i]? = some true := by
  simp [support]
  exact fun h => (List.getElem?_eq_some_iff.mp h).choose

theorem verified (hit : verify cs ns mask keep) (size : mask.length = count ns)
    (ok : Within ns js) : code cs ns js ∈ support keep ↔ mask[pack ns js]? = some true := by
  obtain ⟨lt,eq⟩ := ChoiceTape.unpack_pack ok
  rw [← size] at lt
  have read := List.getElem?_eq_getElem lt
  have mark := List.all_eq_true.mp hit _ (List.mk_mem_zipIdx_iff_getElem?.mpr read)
  simpa [member,eq,read] using congrArg (· = some true) (by
    simpa [eq] using (beq_iff_eq.mp mark) :
      keep[code cs ns js]? = some mask[pack ns js])

private theorem support_read (mem : i ∈ support keep) :
    (support keep)[(support keep).idxOf i]? = some i := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem)]
  exact congrArg some (eq_of_beq (List.findIdx_getElem (p:=(· == i))
    (w:=List.idxOf_lt_length_of_mem mem)))

private theorem index (read : (support keep)[k]? = some i) :
    k = (support keep).idxOf i := by
  have nd : (support keep).Nodup := List.Pairwise.filter _ List.nodup_range
  have picked := support_read (List.mem_of_getElem? read)
  exact Option.some.inj ((ChoiceTape.rank nd read).symm.trans (ChoiceTape.rank nd picked))

private theorem exact_digit (ok : Within ns js)
    (seen : ∀ j < js.length, full[0+j]? = js[j]?)
    (last : full[aux]? = some k)
    (hit : verify cs ns mask (canonical cs ns mask))
    (size : mask.length = count ns) :
    let row := support (canonical cs ns mask)
    (Within [row.length] [k] ∧ ∀ e ∈ links cs aux ns 0 row, e.Agrees full) ↔
      mask[pack ns js]? = some true ∧ k = row.idxOf (code cs ns js) := by
  intro row
  rw [← verified hit size ok]
  constructor
  · rintro ⟨fit,tests⟩
    have lt : k < row.length := by cases fit; assumption
    have rank : row[k]? = some row[k] := List.getElem?_eq_getElem lt
    have eq := (links_at ok seen last rank).mp tests
    have bound : row[k] < count ns := by
      have yes := member.mp (List.mem_of_getElem? rank)
      have low := (List.getElem?_eq_some_iff.mp yes).choose
      simpa [canonical,size] using low
    have same := (ChoiceTape.pack_unpack bound).2
    rw [eq] at same
    have read : row[k]? = some (code cs ns js) := by rw [code,same]; exact rank
    exact ⟨List.mem_of_getElem? read,index read⟩
  · rintro ⟨yes,rfl⟩
    refine ⟨.cons (List.idxOf_lt_length_of_mem yes) .nil,?_⟩
    rw [links_at ok seen last (support_read yes)]
    exact (ChoiceTape.unpack_pack (bounded ok)).2

theorem compact_exact {p : Partial.Reduction} {e : Ordered.Segment}
    (pre : ∀ js, Within p.sizes js → Within ns (js.take ns.length))
    (size : mask.length = count ns)
    (hit : compact p ns mask = some e) :
    e.Exact p.sizes p.sizes.length
      (fun js => mask[pack ns (js.take ns.length)]? = some true) := by
  simp [compact,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨checked,_,rfl⟩ := hit
  refine ⟨fun _ => rfl,?_⟩
  intro js pad xs tail ok offset len
  obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from len)
  let all := js ++ pad ++ [k] ++ tail
  have last : all[p.sizes.length]? = some k := by
    dsimp only [all]
    rw [List.append_assoc, List.getElem?_append_right (by simp [offset])]
    simp [offset]
  have seen (j : Nat) (small : j < (js.take ns.length).length) :
      all[0+j]? = (js.take ns.length)[j]? := by
    simp only [List.length_take] at small
    simp [all,List.getElem?_append_left,show j < ns.length by omega,show j < js.length by omega]
  simpa [segment,all] using
    exact_digit (pre js ok) seen last checked size

#print axioms links_at
#print axioms verified
#print axioms compact_exact
end No.ChoiceRelation.Joint.Blocks
