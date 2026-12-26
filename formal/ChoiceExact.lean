import ChoiceFit

/- Exact replay fixes each original ordinal and all intermediate sums.
   Several observations may share a selector but no observation chooses
   it independently of the others. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open Record (Binds values)
open UnitFlow (emit scratch cost)
open ChoiceTape (Within)
open Compare (Stores)

variable {ns js words cells : List Nat} {ts : List Observation} {v : Values}
    {b : Marginal.Block} {p : Tape}

private theorem range_iff : inRange ns js ↔ Within ns js := by
  induction ns generalizing js with
  | nil =>
    cases js <;> constructor <;> intro h <;> cases h <;> constructor
  | cons n ns ih =>
    cases js with
    | nil => constructor <;> intro h <;> cases h
    | cons j js =>
      rw [inRange,Bool.and_eq_true,decide_eq_true_eq,ih]
      exact ⟨fun h => .cons h.1 h.2,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩

private theorem agrees_iff (t : Observation) :
    agrees js.toArray t ↔ t.Agrees js := by
  have eq (x : Endpoint) : x.index js.toArray = x.lookup js := by
    simp [Endpoint.index,Endpoint.lookup]
  unfold agrees Observation.Agrees
  rw [eq]
  cases hit : t.left.lookup js <;> simp [eq]

private def wordsFor (ns : List Nat) (b : Marginal.Block) (js : List Nat) :=
  let ws := bits ns js
  let v := values (1::ws)
  ws ++ scratch v (rows 1 ns) ++ b.inputs v

private theorem encoding (cs : List Clause) :
    (tape ns ts cs b).encode js = some words ↔ Valid ns ts js ∧ wordsFor ns b js = words := by
  simp [tape,guard,Option.bind_eq_some_iff,List.all_eq_true,range_iff,agrees_iff,Valid,wordsFor,and_assoc]

private theorem prefix_eq (one : v 0 = 1) (picks : Within ns js)
    (held : Stores v 1 (bits ns js)) :
    ∀ k < 1+ns.sum, v k = values (1::bits ns js) k := by
  rintro (_|k) hk
  · simpa [values] using one
  have inside : k < (bits ns js).length := by rw [bits_length picks]; omega
  simpa [Nat.add_comm 1,values,inside] using (Compare.stores_values ..).mp held k inside

private theorem stored_iff (ok : WellFormed ns ts)
    (placed : Marginal.build (banks (clauses ns ts)) (offset ns) = some b)
    (one : v 0 = 1) (picks : Within ns js) (held : Stores v 1 (bits ns js)) :
    Stores v 1 (wordsFor ns b js) ↔
      Stores v (1+ns.sum) (scratch v (rows 1 ns)) ∧ Stores v (offset ns) (b.inputs v) := by
  let z := values (1::bits ns js)
  have same := prefix_eq one picks held
  have first : scratch v (rows 1 ns) = scratch z (rows 1 ns) := by
    unfold scratch
    rw [List.flatMap_def,List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left ?_)
    intro row hr
    exact congrArg BalancedSum.sums
      (List.map_congr_left fun k hk => same k ((row_range 1 ns row hr).2 k hk))
  have last : b.inputs v = b.inputs z :=
    Marginal.congr placed fun k hk => same k (inputs_before (prior ok) k hk)
  change Stores v 1 (bits ns js ++ scratch z (rows 1 ns) ++ b.inputs z) ↔ _
  rw [Compare.stores_append,Compare.stores_append,← first,← last,List.length_append,
    UnitFlow.scratch_length,bits_length picks,← Nat.add_assoc]
  simp only [held,true_and,offset]

private theorem gates (ok : WellFormed ns ts)
    (placed : Marginal.build (banks (clauses ns ts)) (offset ns) = some b) (one : v 0 = 1) :
    Accept (tape ns ts (clauses ns ts) b).plan.gates v ∧ decode v 1 ns = js ↔
      Valid ns ts js ∧ Stores v 1 (wordsFor ns b js) := by
  simp only [tape,independent,UnitFlow.emit_iff,Nat.zero_add,
    Marginal.exact_iff placed]
  constructor
  · rintro ⟨⟨⟨⟨units,aux⟩,direct⟩,shared,last⟩,picked⟩
    obtain ⟨valid,held⟩ := (rows_iff one).mp ⟨units,picked⟩
    exact ⟨(observed ok valid held).1.mp (aligned_iff.mp ⟨direct,shared⟩),
      (stored_iff ok placed one valid held).mpr ⟨aux,last⟩⟩
  · rintro ⟨valid,encoded⟩
    have held : Stores v 1 (bits ns js) := by
      rw [wordsFor,Compare.stores_append,Compare.stores_append] at encoded
      exact encoded.1.1
    obtain ⟨units,picked⟩ := (rows_iff one).mpr ⟨valid.1,held⟩
    obtain ⟨direct,shared⟩ := aligned_iff.mpr ((observed ok valid.1 held).1.mpr valid)
    obtain ⟨aux,last⟩ := (stored_iff ok placed one valid.1 held).mp encoded
    exact ⟨⟨⟨⟨units,aux⟩,direct⟩,shared,last⟩,picked⟩

private theorem binding (ok : WellFormed ns ts)
    (placed : Marginal.build (banks (clauses ns ts)) (offset ns) = some b)
    (valid : Valid ns ts js) :
    let data := wordsFor ns b js
    Binds (front ns ++ b.slots) data (1::data) ∧ ∀ x ∈ data, x ≤ 1 := by
  let raw := bits ns js
  let z := values (1::raw)
  have one : z 0 = 1 := by simp [z,values]
  have stored : Stores z 1 raw := by simpa [z] using PermutationTape.stored [1] raw []
  have unit := ((rows_iff one).mpr ⟨valid.1,stored⟩).1
  have small : ∀ x ∈ scratch z (rows 1 ns), x ≤ 1 := by
    simp only [scratch,List.forall_mem_flatMap]
    intro r hr x hx
    have h := BalancedSum.sums_bound _ x hx
    rw [unit _ hr,(row_range _ _ _ hr).1,one] at h
    exact h
  obtain ⟨tail,rest⟩ := Marginal.bound placed (bank_small (observed ok valid.1 stored).2)
  constructor
  · have selectors := PermutationTape.variableCells raw
    have aux := PermutationTape.variableCells (scratch z (rows 1 ns))
    rw [show raw.length = ns.sum from bits_length valid.1] at selectors
    rw [UnitFlow.scratch_length] at aux
    exact PermutationTape.bind_append (.constant (PermutationTape.bind_append selectors aux)) tail
  exact List.forall_mem_append.mpr
    ⟨List.forall_mem_append.mpr ⟨bits_small valid.1,small⟩,rest⟩

theorem encode_iff (hit : build ns ts = some p) :
    (p.encode js).isSome ↔ Valid ns ts js := by
  obtain ⟨_,_,_,_,rfl⟩ := built hit
  simp only [Option.isSome_iff_exists,encoding]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

theorem canonical (hit : build ns ts = some p) (one : v 0 = 1)
    (accepted : Accept p.plan.gates v) :
    Valid ns ts (p.decode v) ∧ p.encode (p.decode v) =
      some (PermutationTape.payload v 0 p.plan.slots) := by
  obtain ⟨ok,_,b,placed,rfl⟩ := built hit
  obtain ⟨valid,stored⟩ := (gates ok placed one).mp ⟨accepted,rfl⟩
  have bound := (binding ok placed valid).1
  have read : Stores v 0 (1::wordsFor ns b (decode v 1 ns)) := ⟨one,stored⟩
  refine ⟨valid,(encoding _).mpr ⟨valid,?_⟩⟩
  symm
  apply PermutationTape.bound_words bound
  intro j x pos
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp pos
  exact (Compare.stores_values ..).mp read _ lt

theorem sound (hit : build ns ts = some p) (ready : Record.prepare p.plan words = some cells)
    (ok : Record.check p.plan words = true) :
    Valid ns ts (p.decode (values cells)) ∧ p.encode (p.decode (values cells)) = some words := by
  obtain ⟨ys,bind,_,pass⟩ := Record.check_iff.mp ok
  cases bind.unique (Record.prepare_iff.mp ready).1
  have unit : p.plan.slots[0]? = some (some 1) := by
    obtain ⟨_,_,_,_,rfl⟩ := built hit
    rfl
  have exactWords := PermutationTape.bound_words (v:=values cells) (start:=0)
    bind (fun i x h => by simp [values,h])
  have both := canonical hit (bind.literal unit) pass
  rwa [exactWords] at both

theorem realize (hit : build ns ts = some p) (valid : Valid ns ts js) :
    ∃ words, p.encode js = some words ∧ Binds p.plan.slots words (1::words) ∧
      (∀ x ∈ words, x ≤ 1) ∧
      ∀ v, Stores v 0 (1::words) → Accept p.plan.gates v ∧ p.decode v = js := by
  obtain ⟨ok,_,b,placed,rfl⟩ := built hit
  obtain ⟨bound,small⟩ := binding ok placed valid
  exact ⟨_,(encoding _).mpr ⟨valid,rfl⟩,bound,small,
    fun _ store => (gates ok placed store.1).mpr ⟨valid,store.2⟩⟩

theorem complete (hit : build ns ts = some p) (valid : Valid ns ts js) :
    ∃ words cells, p.encode js = some words ∧ Record.prepare p.plan words = some cells ∧
      Record.check p.plan words = true ∧ p.decode (values cells) = js ∧
      ∀ x ∈ cells, x ≤ 1 := by
  have width : p.plan.width = 256 := by obtain ⟨_,_,_,_,rfl⟩ := built hit; rfl
  obtain ⟨ws,enc,bind,small,real⟩ := realize hit valid
  have tiny : ∀ x ∈ 1::ws, x ≤ 1 := List.forall_mem_cons.mpr ⟨Nat.le_refl _,small⟩
  have range : Record.InRange p.plan (1::ws) := by
    rw [Record.InRange,width,bind.width]
    exact ⟨fun x h => Nat.lt_of_le_of_lt (tiny x h) (by decide),(limits hit).2.2⟩
  have store : Stores (values (1::ws)) 0 (1::ws) := by
    simpa using PermutationTape.stored [] (1::ws) []
  obtain ⟨pass,read⟩ := real _ store
  exact ⟨_,_,enc,Record.prepare_iff.mpr ⟨bind,range⟩,
    Record.check_iff.mpr ⟨_,bind,range,pass⟩,read,tiny⟩

theorem exact_iff (hit : build ns ts = some p) :
    p.encode js = some words ↔ ∃ cells, Record.prepare p.plan words = some cells ∧
      Record.check p.plan words = true ∧ p.decode (values cells) = js := by
  constructor
  · intro enc
    have valid := (encode_iff hit).mp (Option.isSome_iff_exists.mpr ⟨_,enc⟩)
    obtain ⟨_,cells,known,ready,checked,read,_⟩ := complete hit valid
    cases Option.some.inj (known.symm.trans enc)
    exact ⟨_,ready,checked,read⟩
  · rintro ⟨_,ready,checked,rfl⟩
    exact (sound hit ready checked).2

theorem satisfiable_iff (hit : build ns ts = some p) :
    (∃ ws, Record.check p.plan ws) ↔ ∃ js, Valid ns ts js := by
  constructor
  · rintro ⟨ws,accepted⟩
    obtain ⟨_,bind,ranges,_⟩ := Record.check_iff.mp accepted
    exact ⟨_,(sound hit (Record.prepare_iff.mpr ⟨bind,ranges⟩) accepted).1⟩
  · rintro ⟨_,valid⟩
    obtain ⟨ws,_,_,_,checked,_⟩ := complete hit valid
    exact ⟨ws,checked⟩

#print axioms encode_iff
#print axioms canonical
#print axioms sound
#print axioms complete
#print axioms exact_iff
#print axioms satisfiable_iff
end No.ChoiceRelation
