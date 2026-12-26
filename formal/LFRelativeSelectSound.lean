import LFRelativeSelect
import LFRelativeSelectComplete

/- The active branch accounts for every linear input exactly once.
   Recover all private words, including the balanced sum cells. -/
namespace No.LFRelative.Select
set_option autoImplicit false
open Record (Binds)
open PermutationTape (payload)
variable {n : Nat} {l : Layout} {b : Tape} {v : Values}
    {words cells : List Nat} {p : Pick}

private theorem words_at (v : Values) (i k : Nat) :
    payload v i (List.replicate k none) = (List.range' i k).map v := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,payload,ih,List.range'_succ,List.map_cons]

private theorem prefix_eq (one : v 0 = 1) (k : Nat) {i : Nat} (lt : i < 1+k) :
    Record.values (1 :: (List.range' 1 k).map v) i = v i := by
  cases i with
  | zero => simpa [Record.values] using one.symm
  | succ j =>
    have hi : j < k := by omega
    simp [Record.values,List.getElem?_range' hi,Nat.add_comm 1]

private theorem root (ws zs : List Nat) : Record.values (1 :: ws ++ zs) 0 = 1 := by
  simp [Record.values]

private theorem prefix_read (ws zs : List Nat) (k : Nat) (len : ws.length = k) :
    (List.range' 1 k).map (Record.values (1 :: ws ++ zs)) = ws := by
  subst k
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map,List.getElem_range']
  simp [Record.values,Nat.add_comm 1,List.getElem?_append_left hi,hi]

private theorem slot_size (l : Layout) : (slots l).length = 1+wireCount l := by
  simp [slots,Nat.add_comm]

theorem canonical (ok : build n l = some b) (one : v 0 = 1)
    (accept : Accept b.plan.gates v) :
    Valid n l (b.decode v) ∧ b.encode (b.decode v) = some (payload v 0 b.plan.slots) := by
  obtain ⟨m,pass,rfl⟩ := built ok
  have aligned := (Marginal.sound pass accept).1
  have active : Marginal.Aligned (choices l) v :=
    fun bs hit => aligned bs (choices_subset n l hit)
  obtain ⟨ports,reads,whereAt,selectedAt,used,encoded,small⟩ := reflected l v one active
  refine ⟨⟨_,_,whereAt,selectedAt,?_⟩,?_⟩
  · rw [used]; exact charged_once ok one small aligned
  · change _ = some (payload v 0 (slots l ++ m.slots))
    rw [PermutationTape.payload_append,slot_size,Nat.zero_add,Marginal.canonical pass accept]
    have emit := Marginal.congr pass (fun i h =>
      prefix_eq one (wireCount l) (Marginal.before pass i h))
    simp only [tape,slots,payload,words_at,encoded,Option.bind_eq_bind,Option.bind_some,emit]
    rfl

theorem sound (ok : build n l = some b)
    (ready : Record.prepare b.plan words = some cells)
    (checked : Record.check b.plan words = true) :
    Valid n l (b.decode (Record.values cells)) ∧
      b.encode (b.decode (Record.values cells)) = some words := by
  have bound := (Record.prepare_iff.mp ready).1
  obtain ⟨xs,bind,_,accepted⟩ := Record.check_iff.mp checked
  cases bound.unique bind
  have one : Record.values cells 0 = 1 := by
    apply bound.literal
    obtain ⟨_,_,rfl⟩ := built ok
    rfl
  have exactWords : payload (Record.values cells) 0 b.plan.slots = words :=
    PermutationTape.bound_words bound (fun j x hit => by simp [Record.values,hit])
  rw [← exactWords]
  exact canonical ok one accepted

#print axioms canonical
#print axioms sound
theorem complete (ok : build n l = some b) (valid : Valid n l p) :
    ∃ words cells, b.encode p = some words ∧ Record.prepare b.plan words = some cells ∧
      Record.check b.plan words = true ∧ b.decode (Record.values cells) = p := by
  obtain ⟨m,pass,rfl⟩ := built ok
  obtain ⟨ports,reads,branch,chosen,perm⟩ := valid
  obtain ⟨ws,encoded,len,run⟩ := realization l p branch chosen
  let extras := m.inputs (Record.values (1::ws))
  let full := (1::ws) ++ extras
  let v := Record.values full
  have head : v 0 = 1 := root ws extras
  have size : (1::ws).length = 1+wireCount l := by simp [len,Nat.add_comm]
  obtain ⟨active,unit,correct,read,small⟩ :=
    run v head (prefix_read ws extras (wireCount l) len)
  have same : extras = m.inputs v := by
    apply Marginal.congr pass
    intro k hit
    have hi := Marginal.before pass k hit
    rw [← size] at hi
    simp only [v,full,Record.values,List.getElem?_toArray,List.getElem?_append_left hi]
  rw [read] at perm
  obtain ⟨aligned,tiny⟩ := charge head small active unit perm
  obtain ⟨bind,bits⟩ := Marginal.bound pass tiny
  rw [← same] at bind bits
  have prefixBind : Binds (slots l) ws (1::ws) := by
    rw [slots,← len]
    exact .constant (PermutationTape.variableCells ws)
  have bound : Binds (tape l m).plan.slots (ws ++ extras) full :=
    PermutationTape.bind_append prefixBind bind
  have stored : Compare.Stores v (1+wireCount l) (m.inputs v) := by
    rw [← size,← same]
    simpa only [List.append_nil] using PermutationTape.stored (1::ws) extras []
  have accept := Marginal.complete pass aligned stored
  have ranges : Record.InRange (tape l m).plan full := by
    refine ⟨?_,?_⟩
    · intro x mem
      have bit : x ≤ 1 := by
        rcases List.mem_append.mp mem with early|late
        · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp early
          have reading := small k (size ▸ hk)
          simpa only [v,full,Record.values,List.getElem?_toArray,List.getElem?_append_left hk,
            List.getElem?_eq_getElem hk,Option.getD_some] using reading
        · exact bits _ late
      exact Nat.lt_of_le_of_lt bit (Nat.one_lt_two_pow (by rw [width ok]; decide))
    · rw [bound.width]
      exact (limits ok).2.2
  refine ⟨_,_,?_,Record.prepare_iff.mpr ⟨bound,ranges⟩,
    Record.check_iff.mpr ⟨_,bound,ranges,accept⟩,correct⟩
  simp only [tape,encoded,Option.bind_eq_bind,Option.bind_some]
  rfl

-- The public plan, accepted words and decoded choice agree in both
-- directions. Encoding by itself does not check resource usage.
theorem exact_iff (ok : build n l = some b) :
    (∃ cells, Record.prepare b.plan words = some cells ∧ Record.check b.plan words = true ∧
      b.decode (Record.values cells) = p) ↔
      Valid n l p ∧ b.encode p = some words := by
  constructor
  · rintro ⟨cells,ready,checked,rfl⟩
    exact sound ok ready checked
  · rintro ⟨valid,encoded⟩
    obtain ⟨_,cells,same,accept⟩ := complete ok valid
    cases Option.some.inj (encoded.symm.trans same)
    exact ⟨cells,accept⟩

#print axioms complete
#print axioms exact_iff
end No.LFRelative.Select
