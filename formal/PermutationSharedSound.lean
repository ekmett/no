import PermutationOrdinalSound
import PermutationProjection

/- A full public statement selects one arithmetic plan. Both routes
   decode the original ordered caller and recover every payload word.
   No satisfiability or successful search premise is used by readers. -/
namespace No.PermutationRelation.Shared
set_option autoImplicit false
open Record (values prepare)

variable {α : Type} [DecidableEq α] {rs : List (Row α)} {ts : List Observation}
  {js ks : List (List Nat)} {q : Tape} {post ws cells : List Nat}

theorem preflight_of_build (hit : build rs ts = some q) : preflight rs ts := by
  by_cases pre : preflight rs ts
  · exact pre
  simp [build,compact,PermutationRelation.build,guard,pre,Option.bind_eq_some_iff] at hit

theorem compact_exists (hit : compact rs ts = some q) : ∃ js, Valid rs ts js := by
  obtain ⟨_,_,coords,built,_⟩ := compacted hit
  obtain ⟨xs,ok⟩ := Ordinal.exists_orders built
  exact ⟨_,(coords.unpacked ok).1⟩

#print axioms compact_exists
#print axioms preflight_of_build

theorem selected (hit : build rs ts = some q) :
    PermutationRelation.build rs ts = some q ∨
    ∃ parts p, Coordinates rs ts parts ∧
      Ordinal.build (parts.map columns) = some p ∧
      q = adapter rs ts parts (table parts) p := by
  cases hc : compact rs ts with
  | none => exact .inl (by simpa [build,hc] using hit)
  | some x =>
    have eq : x = q := by simpa [build,hc] using hit
    subst x
    exact .inr (compacted hc)

theorem limits (hit : build rs ts = some q) :
    q.plan.width = 256 ∧ q.plan.slots.length ≤ 4096 ∧ q.plan.gates.length ≤ 16384 ∧
      ∀ g ∈ q.plan.gates, ∀ j ∈ g.reads, j < q.plan.slots.length := by
  rcases selected hit with old | ⟨_,p,_,built,rfl⟩
  · exact PermutationRelation.limits old
  exact Ordinal.limits (q:=p) built

theorem encode_iff (hit : build rs ts = some q) : (q.encode js).isSome ↔ Valid rs ts js := by
  rcases selected hit with old | ⟨parts,p,coords,built,rfl⟩
  · exact PermutationRelation.encode_iff old
  by_cases valid : Valid rs ts js
  · have enc := (Ordinal.encode_iff built).mpr (coords.packed valid).1
    simp [adapter,guard,check_iff.mpr valid,valid,enc]
  · have bad : ¬ check rs ts js := fun ok => valid (check_iff.mp ok)
    simp [adapter,guard,bad,valid]

theorem framed_sound (hit : build rs ts = some q)
    (ready : prepare (framed q post) ws = some cells)
    (ok : Record.check (framed q post) ws = true) :
    Valid rs ts (q.decode (values cells)) ∧ q.encode (q.decode (values cells)) = some ws := by
  rcases selected hit with old | ⟨parts,p,coords,built,rfl⟩
  · exact PermutationRelation.framed_sound old ready ok
  obtain ⟨roots,enc⟩ := Ordinal.framed_sound (post:=post) built ready ok
  obtain ⟨valid,same⟩ := coords.unpacked roots
  exact ⟨valid,by simp [adapter,guard,check_iff.mpr valid,same,enc]⟩

theorem framed_complete (hit : build rs ts = some q) (small : ∀ k ∈ post, k < 2^256)
    (valid : Valid rs ts js) :
    ∃ ws cells, q.encode js = some ws ∧ prepare (framed q post) ws = some cells ∧
      Record.check (framed q post) ws = true ∧ q.decode (values cells) = js := by
  rcases selected hit with old | ⟨parts,p,coords,built,rfl⟩
  · exact PermutationRelation.framed_complete old small valid
  obtain ⟨roots,same⟩ := coords.packed valid
  obtain ⟨w,x,enc,ready,checks,out⟩ := Ordinal.framed_complete built small roots
  exact ⟨w,x,by simp [adapter,guard,check_iff.mpr valid,enc],ready,checks,
    by simp [adapter,out,same]⟩

theorem framed_exact_iff (hit : build rs ts = some q) (small : ∀ k ∈ post, k < 2^256) :
    q.encode js = some ws ↔ ∃ cells,
      prepare (framed q post) ws = some cells ∧
      Record.check (framed q post) ws = true ∧ q.decode (values cells) = js := by
  constructor
  · intro enc
    have valid := (encode_iff hit).mp (Option.isSome_iff_exists.mpr ⟨_,enc⟩)
    obtain ⟨_,xs,known,ready,checked,read⟩ := framed_complete hit small valid
    cases Option.some.inj (known.symm.trans enc)
    exact ⟨_,ready,checked,read⟩
  · rintro ⟨_,ready,checked,rfl⟩
    exact (framed_sound hit ready checked).2

theorem exact_iff (hit : build rs ts = some q) :
    q.encode js = some ws ↔ ∃ cells, prepare q.plan ws = some cells ∧
      Record.check q.plan ws = true ∧ q.decode (values cells) = js := by
  simpa [framed] using framed_exact_iff (js:=js) (ws:=ws) (post:=[]) hit (by simp)

theorem sound (hit : build rs ts = some q) (ready : prepare q.plan ws = some cells)
    (ok : Record.check q.plan ws = true) :
    Valid rs ts (q.decode (values cells)) ∧ q.encode (q.decode (values cells)) = some ws := by
  exact framed_sound (post:=[]) hit (by simpa [framed] using ready) (by simpa [framed] using ok)

-- Readers need no successful proposal, including for inconsistent cycles.
theorem framed_exists_iff (hit : build rs ts = some q) (small : ∀ k ∈ post, k < 2^256) :
    (∃ words, Record.check (framed q post) words = true) ↔ ∃ orders, Valid rs ts orders := by
  constructor
  · rintro ⟨words,checked⟩
    obtain ⟨cells,bind,range,_⟩ := Record.check_iff.mp checked
    exact ⟨_,(framed_sound hit (Record.prepare_iff.mpr ⟨bind,range⟩) checked).1⟩
  · rintro ⟨orders,valid⟩
    obtain ⟨words,_,_,_,checked,_⟩ := framed_complete hit small valid
    exact ⟨words,checked⟩

#print axioms framed_exists_iff

private theorem no_inputs {p : Record.Plan} (fixed : none ∉ p.slots)
    (ok : Record.check p ws = true) : ws = [] := by
  obtain ⟨_,binding,_⟩ := Record.check_iff.mp ok
  suffices ∀ ss ds vals, Record.Binds ss ds vals → none ∉ ss → ds = [] from
    this _ _ _ binding fixed
  intro _ _ _ binding
  induction binding with
  | nil => exact fun _ => rfl
  | constant _ ih => simpa using ih
  | variableSlot => simp

theorem public_iff (hit : build rs ts = some q) (fixed : none ∉ q.plan.slots) :
    Record.check q.plan [] = true ↔ ∃ orders, Valid rs ts orders := by
  have e := framed_exists_iff (post:=[]) hit (by simp)
  simp only [framed,List.map_nil,List.append_nil] at e
  rw [← e]
  constructor
  · exact fun ok => ⟨[],ok⟩
  · rintro ⟨data,ok⟩
    rwa [← no_inputs fixed ok]

theorem public_unique (hit : build rs ts = some q) (fixed : none ∉ q.plan.slots)
    (x : Valid rs ts js) (y : Valid rs ts ks) : js = ks := by
  have each {orders} (valid : Valid rs ts orders) : q.encode orders = some [] := by
    obtain ⟨data,enc⟩ := Option.isSome_iff_exists.mp ((encode_iff hit).mpr valid)
    obtain ⟨_,_,ok,_⟩ := (exact_iff hit).mp enc
    rwa [← no_inputs fixed ok]
  obtain ⟨_,a,_,rfl⟩ := (exact_iff hit).mp (each x)
  obtain ⟨_,b,_,rfl⟩ := (exact_iff hit).mp (each y)
  cases Option.some.inj (a.symm.trans b)
  rfl

#print axioms limits
#print axioms encode_iff
#print axioms framed_sound
#print axioms framed_complete
#print axioms framed_exact_iff
#print axioms public_iff
#print axioms public_unique
end No.PermutationRelation.Shared
