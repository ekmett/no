import BoundaryPlan
import PlanText

/- Only the retained private slots cross the boundary, in declaration order.
   The public plan alone determines the omissions. Replay uses bounded naturals
   and rejects overflow before the next step can consume the result. -/
namespace No.Boundary
open Record AffineTape

private def read (cells : Array Nat) : Values := fun i => cells[i]?.getD 0

private def run (limit : Nat) : List Def → Array Nat → Option (Array Nat)
  | [], cells => some cells
  | d :: ds, cells =>
    let v := d.result (read cells)
    if h : d.z < cells.size ∧ v < limit then
      run limit ds (cells.set d.z v h.1)
    else none

private theorem read_set (cells : Array Nat) (d : Def) (h : d.z < cells.size) :
    read (cells.set d.z (d.result (read cells)) h) = write d (read cells) := by
  funext i
  by_cases hit : d.z = i
  · subst i; simp [write, read]
  · simp [write, read, hit, Ne.symm hit]

private theorem run_replay {limit ds cells result}
    (ok : run limit ds cells = some result) :
    read result = replay ds (read cells) := by
  induction ds generalizing cells with
  | nil => simp [run] at ok; rw [← ok]; rfl
  | cons d ds ih =>
    simp only [run] at ok
    split at ok
    · rename_i h
      rw [ih ok]
      rw [read_set]
      rfl
    · contradiction

-- Inverse of filling the original slots, including their public constants.
private def variables : Slots → List Nat → Option (List Nat)
  | [], [] => some []
  | some k :: ws, x :: xs => if k = x then variables ws xs else none
  | none :: ws, x :: xs => (variables ws xs).map (x :: ·)
  | _, _ => none

private theorem variables_binds {ws xs full} (ok : variables ws xs = some full) :
    Binds ws full xs := by
  induction ws generalizing xs full with
  | nil =>
    cases xs <;> simp [variables] at ok
    subst full
    exact .nil
  | cons slot ws ih =>
    cases xs with
    | nil => cases slot <;> simp [variables] at ok
    | cons x xs =>
      cases slot with
      | none =>
        obtain ⟨_,yes,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact .variableSlot (ih yes)
      | some k =>
        simp only [variables] at ok
        split at ok
        · subst k; exact .constant (ih ok)
        · contradiction

private theorem binds_variables {ws full xs} (h : Binds ws full xs) :
    variables ws xs = some full := by
  induction h <;> simp_all [variables]

-- The caller checks all original gates and ranges on the reconstructed
-- vector through exactly the same path as a supplied full assignment.
def reconstruct (p : Plan) (payload : List Nat) : Option (List Nat) := do
  let ds := definitions .opening p
  let seed ← fill (mask p.slots ds) payload
  let cells ← run (2^p.width) ds seed.toArray
  variables p.slots cells.toList

theorem reconstructed {p payload full}
    (h : reconstruct p payload = some full) :
    ∃ seed xs, Binds (mask p.slots (definitions .opening p)) payload seed ∧
      Binds p.slots full xs ∧ values xs = replay (definitions .opening p) (values seed) := by
  simp [reconstruct, Option.bind_eq_some_iff] at h
  obtain ⟨seed,init,cells,ran,vars⟩ := h
  refine ⟨seed,cells.toList,fill_iff.mp init,variables_binds vars,?_⟩
  simpa only [read, values, Array.toArray_toList] using run_replay ran

-- Rebuild the input vector for either pass from the declaration-order
-- emission. In particular, the public opening need not supply any of
-- the nonlinear cuts that the affine reverse pass must still observe.
theorem restored (mode : Purpose) {p data full xs}
    (decoded : reconstruct p data = some full) (ready : prepare p full = some xs) :
    ∃ seed, fill (mask p.slots (definitions mode p)) (inputs mode p xs) = some seed ∧
      values xs = replay (definitions mode p) (values seed) := by
  obtain ⟨_,ys,_,bound,ran⟩ := reconstructed decoded
  have bind := (prepare_iff.mp ready).1
  rw [bound.unique bind] at ran
  obtain ⟨seed,init,kept⟩ := seed_exists mode bind
  refine ⟨seed,fill_iff.mpr init,(replay_iff (ordered mode p) _ _).mp ⟨kept,?_⟩⟩
  have accepted := ((replay_iff (ordered .opening p) _ _).mpr ran).2
  cases mode with
  | opening => exact accepted
  | affine => exact fun g hg => accepted g ((affine_sublist p).subset hg)

-- Ordered destinations cannot be overwritten. If each final value fits,
-- all the corresponding intermediate width checks must also pass.
private theorem run_complete {ds : List Def} {cells : Array Nat} {limit : Nat}
    (ord : Ordered ds) (bound : ∀ d ∈ ds, d.z < cells.size ∧ replay ds (read cells) d.z < limit) :
    ∃ out, run limit ds cells = some out ∧ out.size = cells.size := by
  induction ds generalizing cells with
  | nil => exact ⟨cells,rfl,rfl⟩
  | cons d ds ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp bound
    let c := cells.set d.z (d.result (read cells)) first.1
    have later : replay ds (read c) = replay (d :: ds) (read cells) := by
      unfold c
      rw [read_set]
      rfl
    have h := ((replay_iff ord.2.2.2 (write d (read cells)) _).mpr rfl).1 d.z ord.1
    have fits : d.result (read cells) < limit := by
      have fit : replay ds (write d (read cells)) d.z < limit := first.2
      rw [h] at fit
      simpa [write] using fit
    obtain ⟨out,ran,same⟩ := ih (cells := c) ord.2.2.2 (by simpa [later,c] using tail)
    exact ⟨out, by rw [run,dif_pos ⟨first.1,fits⟩]; exact ran, by simpa [c] using same⟩

-- A caller with a stricter omission policy can use the same bounded
-- forward loop without testing any remaining row.
def materialize (limit : Nat) (ds : List Def) (seed : List Nat) :=
  (run limit ds seed.toArray).map Array.toList

theorem materialize_eq {limit ds seed} (ord : Ordered ds)
    (bound : ∀ d ∈ ds, d.z < List.length seed ∧ replay ds (values seed) d.z < limit) :
    materialize limit ds seed = some ((List.range seed.length).map (replay ds (values seed))) := by
  obtain ⟨out,ran,same⟩ := run_complete (cells:=seed.toArray) (limit:=limit) ord
    (by simpa only [read,values,List.size_toArray] using bound)
  rw [materialize,ran,Option.map_some]
  apply congrArg some
  apply List.ext_getElem
  · simp [same]
  · intro i hi hj
    have h := congrFun (run_replay ran) i
    rw [List.getElem_map,List.getElem_range]
    simp at hi
    change out[i] = _
    change read out i = replay ds (values seed) i at h
    simpa [read,hi] using h

-- Every accepted assignment can be sent using just its retained slots.
theorem roundtrip {p : Plan} {full xs} (prepared : prepare p full = some xs)
    (valid : check p full = true) :
    reconstruct p (pack p xs) = some full := by
  obtain ⟨bind,ranges⟩ := prepare_iff.mp prepared
  obtain ⟨seed,init,agree⟩ := seed_exists .opening bind
  have replayed := (record_iff prepared (ordered .opening p)
    (show Covers (definitions .opening p) p.gates p.gates from
      fun g => ⟨Or.inr, fun h => h.elim (included .opening p g) id⟩) agree).mp valid |>.1
  have len : seed.length = xs.length := by simpa [mask,bind.width] using init.width
  have safe : ∀ d ∈ definitions .opening p, d.z < seed.toArray.size ∧
      replay (definitions .opening p) (read seed.toArray) d.z < 2^p.width := by
    intro d hd
    have inBounds := private_slot .opening p d.z (List.mem_map_of_mem hd)
    have inside : d.z < xs.length := by
      rw [bind.width]; exact List.getElem?_eq_some_iff.mp inBounds |>.choose
    refine ⟨by simpa [len] using inside, ?_⟩
    change replay (definitions .opening p) (values seed) d.z < _
    rw [← replayed]
    simpa [values,inside] using ranges.1 _ (List.getElem_mem inside)
  obtain ⟨out,ran,same⟩ := run_complete (ordered .opening p) safe
  have eq : out.toList = xs := by
    apply List.ext_getElem
    · simp [same,len]
    · intro i hi hx
      have h : read out i = values xs i := congrFun ((run_replay ran).trans replayed.symm) _
      simp at hi
      simpa [read,values,hi,hx] using h
  have inverse := binds_variables bind
  simp [reconstruct,fill_iff.mpr init,ran,eq,inverse]

theorem inputs_eq {slots xs ys a b} (hx : Binds slots a xs) (hy : Binds slots b ys)
    (same : ∀ i : Nat, slots[i]? = some none → values xs i = values ys i) : a = b := by
  induction hx generalizing ys b with
  | nil => cases hy; rfl
  | constant _ ih =>
    cases hy with
    | constant rest =>
      apply ih rest
      intro i hi
      simpa [values] using same (i+1) hi
  | variableSlot _ ih =>
    cases hy with
    | variableSlot rest =>
      congr 1
      · simpa [values] using same 0 rfl
      · apply ih rest
        intro i hi
        simpa [values] using same (i+1) hi

-- For a checked record there is exactly one vector of retained values.
theorem unique_payload {p full xs} (prepared : prepare p full = some xs)
    (valid : check p full = true) (data : List Nat) :
    reconstruct p data = some full ↔ data = pack p xs := by
  refine ⟨?_,fun eq => eq.symm ▸ roundtrip prepared valid⟩
  intro ok
  obtain ⟨seed,ys,init,other,ran⟩ := reconstructed ok
  have bound := (prepare_iff.mp prepared).1
  obtain ⟨first,start,agree⟩ := seed_exists .opening bound
  rw [other.unique bound] at ran
  have kept := ((replay_iff (ordered .opening p) _ _).mpr ran).1
  apply inputs_eq init start
  intro i hi
  have input : i ∉ (definitions .opening p).map Def.z := by
    intro h
    simp [mask,private_slot .opening p i h] at hi
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    exact hi d hd rfl
  exact (kept i input).symm.trans (agree i input)

open TextRecord

-- Spaces separate fields, including empty ones. Only the very last
-- character may be discarded, and only if it is LF. Decimal validation
-- rejects interior newlines just like every other non-digit.
private def splitFields : List Char → String → List String → List String
  | [], word, done => (word::done).reverse
  | c::cs, word, done =>
    if c = '\n' ∧ cs = [] then (word::done).reverse
    else if c = ' ' then splitFields cs "" (word::done)
    else splitFields cs (word.push c) done

def compactFields (text : String) : Option (List String) := do
  let "$boundary" :: tokens := splitFields text.data "" [] | failure
  return tokens

private def spaced (xs : List String) := xs.flatMap fun x => ' ' :: x.data

private theorem split_eq (cs : List Char) (word done) :
    ∃ last, (last = [] ∨ last = ['\n']) ∧
      spaced done.reverse ++ (' ' :: word.data) ++ cs =
        spaced (splitFields cs word done) ++ last := by
  induction cs generalizing word done with
  | nil => exact ⟨[],.inl rfl,by simp [splitFields,spaced]⟩
  | cons c cs ih =>
    rw [splitFields]
    split
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨_,.inr rfl,by simp [spaced]⟩
    split
    · next h =>
      subst c
      simpa [spaced] using ih "" (word::done)
    · simpa using ih (word.push c) done

theorem compactFields_spelling {text tokens} (fields : compactFields text = some tokens) :
    ∃ last, (last = [] ∨ last = ['\n']) ∧
      text.data = "$boundary".data ++ (tokens.flatMap fun t => ' ' :: t.data) ++ last := by
  have split := split_eq text.data "" []
  unfold compactFields at fields
  generalize h : splitFields text.data "" [] = xs at fields split
  split at fields <;> try contradiction
  cases fields
  simpa [spaced] using split

private theorem word_eq (cs : List Char) (tail word done)
    (valid : ∀ c ∈ cs, c ≠ ' ' ∧ c ≠ '\n') :
    splitFields (cs ++ tail) word done = splitFields tail (word ++ String.mk cs) done := by
  induction cs generalizing word with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨⟨space,lf⟩,rest⟩ := List.forall_mem_cons.mp valid
    simp only [List.cons_append,splitFields,space,lf,false_and,if_false]
    rw [ih _ rest]
    congr 1
    apply String.ext
    simp

private theorem spaced_eq {xs : List String} {last : List Char} (word done)
    (valid : ∀ s ∈ xs, ∀ c ∈ s.data, c ≠ ' ' ∧ c ≠ '\n')
    (ending : last = [] ∨ last = ['\n']) :
    splitFields (spaced xs ++ last) word done = (word::done).reverse ++ xs := by
  induction xs generalizing word done with
  | nil => rcases ending with rfl | rfl <;> simp [spaced,splitFields]
  | cons x xs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp valid
    change splitFields ((' ' :: x.data ++ spaced xs) ++ last) word done = _
    rw [List.append_assoc,List.cons_append,splitFields]
    simp only [Char.reduceEq,false_and,if_false,if_true,word_eq _ _ _ _ h]
    simpa using ih x (word::done) t

theorem compactFields_eq {text : String} {tokens : List String}
    (valid : ∀ s ∈ tokens, ∀ c ∈ s.data, c ≠ ' ' ∧ c ≠ '\n') :
    compactFields text = some tokens ↔ ∃ last, (last = [] ∨ last = ['\n']) ∧
      text.data = "$boundary".data ++ (tokens.flatMap fun t => ' ' :: t.data) ++ last := by
  refine ⟨compactFields_spelling,?_⟩
  rintro ⟨last,ending,h⟩
  change text.data = "$boundary".data ++ spaced tokens ++ last at h
  rw [List.append_assoc] at h
  unfold compactFields
  rw [h,word_eq _ _ _ _ (by decide)]
  rw [spaced_eq _ _ valid ending]
  rfl

def record (p : Plan) (text : String) : Option (List Nat) := do
  match compactFields text with
  | some tokens =>
    let inputs ← tokens.mapM number
    guard (tokens = inputs.map toString)
    reconstruct p inputs
  | none =>
    let [line] := lines text | failure
    decodeValues line

#print axioms compactFields_eq
#print axioms reconstructed
#print axioms restored
#print axioms materialize_eq
#print axioms roundtrip
#print axioms unique_payload
end No.Boundary
