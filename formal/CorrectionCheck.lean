import SparseSweep

/- Revalidate retained corrections against a checked current assignment
   in one field. Match each saved gate number in order, then evaluate
   the line using that gate's actual operands. Omitted corrections leave
   the ordinary retained product available. -/
namespace No.CorrectionCheck
open Record Boundary ResidualSweep SparseSweep FusedSweep
open AffineTape (Def)
open SlotSweep (Colors)
variable {F : Type}
section
variable [Add F] [Mul F] [DecidableEq F]

def matchesLine (v : Nat → F) (a : Nat × Event) (entry : Note F) :=
  a.1 == entry.1 && a.2.product.any (fun d => decide (Predicts v d entry.2))

-- The Rust callback advances only on a valid match. Once a gate
-- has passed, a mismatched entry cannot match any subsequent gate.
def step (v : Nat → F) : List (Note F) → Nat × Event → List (Note F)
  | [],_ => []
  | m::ms,a => if matchesLine v a m then ms else m::ms

private theorem split (v : Nat → F) (input : List (Note F)) (i t) :
    ∃ m : Option (Line F), input = (m.map (i,·)).toList ++ step v input (i,t) ∧
      ∀ l, m = some l → ∃ d, t.product = some d ∧ Predicts v d l := by
  cases input with
  | nil => exact ⟨none,rfl,by simp⟩
  | cons a ms =>
    obtain ⟨k,m⟩ := a
    rw [step]
    split
    · rename_i matched
      simp [matchesLine,Option.any_eq_true] at matched
      obtain ⟨rfl,d,hd,good⟩ := matched
      exact ⟨some m,rfl,fun l h => ⟨d,hd,by cases h; exact good⟩⟩
    · exact ⟨none,rfl,by simp⟩

private theorem skip (v : Nat → F) (a : Nat × Event) (xs : List (Note F)) :
    (step v xs a).Sublist xs := by
  cases xs with
  | nil => exact .slnil
  | cons x xs =>
    rw [step]
    split
    · exact .cons _ (.refl _)
    · exact .refl _

private theorem monotone (v : Nat → F) (a : Nat × Event) {xs ys : List (Note F)}
    (sub : xs.Sublist ys) : (step v xs a).Sublist (step v ys a) := by
  cases sub with
  | slnil => exact .slnil
  | cons x sub =>
    conv => rhs; rw [step]
    split
    · exact (skip ..).trans sub
    · exact (skip ..).trans (sub.cons _)
  | cons₂ x sub =>
    rw [step,step]
    split
    · exact sub
    · exact sub.cons₂ _

private theorem same_entries {xs : List α} {f g : α → Option β}
    (agree : ∀ i ∈ xs, f i = g i) : xs.filterMap f = xs.filterMap g := by
  simpa [List.filterMap_map] using congrArg (List.filterMap id) (List.map_congr_left agree)

-- A table is a proof witness only. The checker never allocates it.
-- Product destinations are fresh, so setting a line here cannot
-- overwrite a different occurrence later in the same timeline.
private theorem checked {v : Nat → F} {ms ids es}
    (len : List.length ids = List.length es)
    (unique : ((es.filterMap Event.product).map Def.z).Nodup)
    (done : (ids.zip es).foldl (step v) ms = []) :
    ∃ lines, (∀ t ∈ es, Agrees v lines t) ∧
      (ids.zip es).filterMap (indexed lines) = ms := by
  induction es generalizing ids ms with
  | nil =>
    simp at done
    exact ⟨fun _ => none,by simp,by simp [done]⟩
  | cons t es ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      rw [List.zip_cons_cons,List.foldl_cons] at done
      obtain ⟨m,read,good⟩ := split v ms i t
      have apart : ∀ d, t.product = some d → d.z ∉ (es.filterMap Event.product).map Def.z := by
        intro d found
        rw [List.filterMap_cons,found] at unique
        exact (List.nodup_cons.mp unique).1
      have distinct : ((es.filterMap Event.product).map Def.z).Nodup := by
        cases found : t.product <;> simp only [List.filterMap_cons,found,List.map_cons,List.nodup_cons] at unique
        · exact unique
        · exact unique.2
      obtain ⟨later,valid,render⟩ := ih (by simpa using len) distinct done
      let lines := fun d : Def => if t.product.map Def.z = some d.z then m else later d
      have unchanged {s d} (inside : s ∈ es) (atRow : s.product = some d) : lines d = later d := by
        apply if_neg
        intro found
        obtain ⟨g,hit,eq⟩ := Option.map_eq_some_iff.mp found
        exact apart g hit (eq.symm ▸ List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_,inside,atRow⟩))
      have head : t.product.bind lines = m := by
        cases h : t.product with
        | none =>
          cases m with
          | none => rfl
          | some l => obtain ⟨_,eq,_⟩ := good l rfl; rw [h] at eq; contradiction
        | some d => simp [lines,h]
      refine ⟨lines,List.forall_mem_cons.mpr ⟨?_,?_⟩,?_⟩
      · intro d hd l hl
        have eq : m = some l := by rw [← head,hd]; exact hl
        obtain ⟨g,hg,pred⟩ := good l eq
        cases Option.some.inj (hd.symm.trans hg)
        exact pred
      · intro s inside d hd l hl
        rw [unchanged inside hd] at hl
        exact valid s inside d hd l hl
      · have same : (ids.zip es).filterMap (indexed lines) =
            (ids.zip es).filterMap (indexed later) := by
          apply same_entries
          intro a ha
          have mem := List.of_mem_zip ha
          cases h : a.2.product with
          | none => simp [indexed,h]
          | some d => simp [indexed,h,unchanged mem.2 h]
        rw [List.zip_cons_cons,List.filterMap_cons,same,render]
        simp only [indexed,head]
        cases m <;> exact read.symm

-- Conversely any subset of predictions at fresh products passes.
private theorem accepts {v : Nat → F} {ids es lines}
    (len : List.length ids = List.length es) (order : ids.Pairwise (· < ·))
    (valid : ∀ t ∈ es, Agrees v lines t) :
    (ids.zip es).foldl (step v) ((ids.zip es).filterMap (indexed lines)) = [] := by
  induction es generalizing ids with
  | nil => simp
  | cons t es ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨here,later⟩ := List.forall_mem_cons.mp valid
      obtain ⟨small,tail⟩ := List.pairwise_cons.mp order
      let saved := (ids.zip es).filterMap (indexed lines)
      have next : step v ((indexed lines (i,t)).toList ++ saved) (i,t) = saved := by
        unfold indexed
        cases hit : t.product.bind lines with
        | some m =>
          obtain ⟨d,found,tag⟩ := Option.bind_eq_some_iff.mp hit
          simp [step,matchesLine,found,here d found m tag]
        | none =>
          cases h : saved with
          | nil => rfl
          | cons m ms =>
            have first : m ∈ saved := h.symm ▸ List.mem_cons_self
            obtain ⟨a,mem,read⟩ := List.mem_filterMap.mp first
            obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp read
            simp [step,matchesLine,Nat.ne_of_lt (small a.1 (List.of_mem_zip mem).1)]
      have output : ((i::ids).zip (t::es)).filterMap (indexed lines) =
          (indexed lines (i,t)).toList ++ saved := by
        rw [List.zip_cons_cons,List.filterMap_cons]
        cases indexed lines (i,t) <;> rfl
      rw [output,List.zip_cons_cons,List.foldl_cons,next]
      exact ih (by simpa using len) tail later

-- The continuation consumes notes from oldest to newest during the
-- normal current-value traversal. Any leftover note rejects the log.
abbrev Scan (F : Type) := List (Note F) → List (Note F)

def observe (a : Nat × Event) (v : Nat → F) (next : Scan F) : Scan F :=
  fun entries => next (step v entries a)

def checkLines [OfNat F 0] (p : Plan) (c : Colors) (cast : Nat → F) (buffer : List Nat)
    (entries : List (Note F)) : Bool :=
  (CurrentSweep.fold p c cast buffer .x observe id).any
    (fun run => (run entries).isEmpty)

private theorem observed (rows : List (Nat × Event)) (v : Nat → F) (entries : List (Note F)) :
    (rows.foldr (fun a => observe a v) id) entries = rows.foldl (step v) entries := by
  induction rows generalizing entries with
  | nil => rfl
  | cons a rows ih =>
    rw [List.foldr_cons,List.foldl_cons,observe]
    exact ih _

end

variable [Lean.Grind.Field F] [DecidableEq F]

-- The live callback has the same values as the full checked record
-- on all three relevant wires. No reads of unallocated slots are needed.
theorem check_eq {p c scratch data xs q} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs) (entries : List (Note F)) :
    let rows := (CurrentSweep.indices p.gates).zip (timeline p.slots.toArray .x p.gates ∅ [])
    checkLines p c e.cast (tapeInputs p data xs) entries = true ↔
      rows.foldl (step (e.cast ∘ values xs)) entries = [] := by
  have fold := CurrentSweep.fold_eq e safe exactOk ok .x observe id (by
    intro i t rule w same
    funext next input
    unfold observe
    cases input with
    | nil => rfl
    | cons m ms =>
      obtain ⟨k,m⟩ := m
      cases cut : t.product with
      | none => simp [step,matchesLine,cut]
      | some d =>
        obtain ⟨_,x,y,z,_⟩ := rule.cut _ cut
        simp [step,matchesLine,cut,Predicts,same _ x,same _ y,same _ z])
  simp [checkLines,fold,observed]

-- Omission keeps the ordinary product contribution. In particular,
-- a checker need not retain every correction that it could use.
theorem empty {p c scratch data xs q} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs) :
    checkLines p c e.cast (tapeInputs p data xs) [] = true := by
  apply (check_eq e safe exactOk ok []).mpr
  generalize (CurrentSweep.indices p.gates).zip _ = rows
  induction rows with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem discard {p c scratch data xs q entries kept} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs)
    (accepted : checkLines p c e.cast (tapeInputs p data xs) entries = true)
    (sub : kept.Sublist entries) :
    checkLines p c e.cast (tapeInputs p data xs) kept = true := by
  have subset (v : Nat → F) (rows : List (Nat × Event)) {xs ys : List (Note F)}
      (some : xs.Sublist ys) :
      (rows.foldl (step v) xs).Sublist (rows.foldl (step v) ys) := by
    induction rows generalizing xs ys with
    | nil => exact some
    | cons a rows ih => exact ih (monotone v a some)
  have done := (check_eq e safe exactOk ok entries).mp accepted
  have small := subset (e.cast ∘ values xs)
    ((CurrentSweep.indices p.gates).zip (timeline p.slots.toArray .x p.gates ∅ [])) sub
  rw [done] at small
  exact (check_eq e safe exactOk ok kept).mpr (List.sublist_nil.mp small)

theorem check_iff {p c scratch data xs q} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs) (entries : List (Note F)) :
    let es := timeline p.slots.toArray .x p.gates ∅ []
    checkLines p c e.cast (tapeInputs p data xs) entries = true ↔
      ∃ lines, (∀ t ∈ es, Agrees (e.cast ∘ values xs) lines t) ∧
        ((CurrentSweep.indices p.gates).zip es).filterMap (indexed lines) = entries := by
  obtain ⟨len,order,_⟩ := CurrentSweep.positions p.slots.toArray .x p.gates ∅ [] 0
  have unique : (cutOrder p).Nodup := List.nodup_range.filter _
  have eq := check_eq e safe exactOk ok entries
  dsimp only at eq ⊢
  rw [eq]
  constructor
  · exact checked len ((product_permutation p .x).nodup unique)
  · rintro ⟨lines,valid,rfl⟩
    exact accepts len order valid

omit [Lean.Grind.Field F] [DecidableEq F] in
private theorem recorded (lines : Def → Option (Line F)) (ids es) :
    (((List.zip ids es).filterMap (indexed lines)).map Prod.fst).Sublist ids := by
  induction ids generalizing es with
  | nil => exact .slnil
  | cons i ids ih =>
    cases es with
    | nil => simp
    | cons t es =>
      rw [List.zip_cons_cons,List.filterMap_cons]
      unfold indexed
      cases t.product.bind lines
      · exact (ih es).cons i
      · exact (ih es).cons₂ i

private theorem lookup {slots gs seen live j start i t d}
    (hit : (i,t) ∈ (CurrentSweep.indices gs start).zip (timeline slots j gs seen live))
    (cut : t.product = some d) :
    (Gate.mul d.x d.y d.z,i) ∈ gs.zipIdx start := by
  induction gs generalizing seen live start with
  | nil => contradiction
  | cons g gs ih =>
    rw [CurrentSweep.indices,List.zipIdx_cons,List.filterMap_cons,timeline] at hit
    dsimp only at hit
    rw [List.zipIdx_cons]
    cases row : Wiring.layout g with
    | none =>
      rw [row] at hit
      simp only [Option.map_none] at hit
      exact List.mem_cons_of_mem _ (ih hit)
    | some r =>
      rw [row] at hit
      simp only [Option.map_some,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at hit
      rcases hit with ⟨rfl,rfl⟩|tail
      · have eq := origin cut
        have prod : d.op = .mul := by
          cases a : select .affine slots seen g <;> simp [event,a] at cut
          exact product_op cut a
        rw [← eq]
        simp [Def.gate,prod]
      · exact List.mem_cons_of_mem _ (ih tail)

-- Every retained line is tied to a product at its original gate number.
-- Strict ordering excludes repeated and out-of-order entries.
theorem keys {p c scratch data xs q entries} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs)
    (verified : checkLines p c e.cast (tapeInputs p data xs) entries = true) :
    (entries.map Prod.fst).Pairwise (· < ·) ∧
      ∀ m ∈ entries, ∃ d : Def, p.gates[m.1]? = some (.mul d.x d.y d.z) ∧
        Predicts (e.cast ∘ values xs) d m.2 := by
  obtain ⟨lines,valid,rfl⟩ := (check_iff e safe exactOk ok entries).mp verified
  exact ⟨(CurrentSweep.positions p.slots.toArray .x p.gates ∅ [] 0).2.1.sublist (recorded ..),by
    intro m mem
    obtain ⟨⟨i,t⟩,hit,head⟩ := List.mem_filterMap.mp mem
    obtain ⟨l,active,rfl⟩ := Option.map_eq_some_iff.mp head
    obtain ⟨d,cut,got⟩ := Option.bind_eq_some_iff.mp active
    exact ⟨d,List.mk_mem_zipIdx_iff_getElem?.mp (lookup hit cut),
      valid t (List.of_mem_zip hit).2 d cut l got⟩⟩

-- Newly generated lines always pass validation. The predicate also
-- allows dropping arbitrary notes and using older predictions that
-- remain correct at this assignment.
theorem generated {p c scratch prev now xs ys q} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (old : ExactSweep.replayExact p scratch prev = some xs)
    (current : ExactSweep.replayExact p scratch now = some ys) :
    ∃ a, SparseSweep.replay p c e.cast (tapeInputs p prev xs) (tapeInputs p now ys) .x =
        some a ∧ checkLines p c e.cast (tapeInputs p now ys) a.notes = true := by
  obtain ⟨_,_,left,valid₀⟩ := (ExactSweep.replay_iff exactOk).mp old
  obtain ⟨_,_,right,valid₁⟩ := (ExactSweep.replay_iff exactOk).mp current
  obtain ⟨a,got,correct,_⟩ := SparseSweep.checked e safe exactOk old current
  exact ⟨a,got,(check_iff e safe exactOk current _).mpr
    ⟨_,FusedSweep.generated e left right valid₀ valid₁ .x,correct.2.2.symm⟩⟩

omit [DecidableEq F] in
private theorem columns (v : Nat → F) (lines) (slots j gs seen live) :
    (∀ t ∈ timeline slots j gs seen live, Agrees v lines t) ↔
      ∀ t ∈ timeline slots .x gs seen live, Agrees v lines t := by
  induction gs generalizing seen live with
  | nil => rfl
  | cons g gs ih =>
    rw [timeline,timeline]
    cases h : Wiring.layout g with
    | none => exact ih _ _
    | some r =>
      rw [List.forall_mem_cons,List.forall_mem_cons]
      exact and_congr Iff.rfl (ih _ _)

-- The same successful check serves all columns and both row layouts
-- for this endpoint and field. No previous record is a hypothesis.
theorem reuse {p c scratch data xs q entries} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs)
    (validated : checkLines p c e.cast (tapeInputs p data xs) entries = true)
    (mode : Mode) (j : Extraction.Slot) {ws ts}
    (pairs : pair mode (timeline p.slots.toArray j p.gates ∅ []) ws = some ts) :
    let v := e.cast ∘ values xs
    let out := SparseSweep.reverse c mode p.slots.length v ((CurrentSweep.indices p.gates).zip ts)
      entries.reverse
    out.2 = [] ∧ out.1.data = Array.replicate c.peak 0 ∧ out.1.bias = direct mode p j v ws := by
  obtain ⟨_,_,ready,current⟩ := (ExactSweep.replay_iff exactOk).mp ok
  obtain ⟨lines,valid,render⟩ := (check_iff e safe exactOk ok entries).mp validated
  obtain ⟨len,order,_⟩ := CurrentSweep.positions p.slots.toArray j p.gates ∅ [] 0
  have shape := paired pairs
  rw [← shape,List.length_map] at len
  have done := consume c mode p.slots.length (e.cast ∘ values xs) lines
    (prior:=[]) len order (by simp)
  dsimp only at render done ⊢
  rw [shape,shared_lines,render,List.append_nil] at done
  rw [done]
  exact ⟨rfl,SlotSweep.corrected mode e safe ready current
    ((columns _ _ _ j _ _ _).mpr valid) pairs⟩

#print axioms check_eq
#print axioms empty
#print axioms discard
#print axioms check_iff
#print axioms keys
#print axioms generated
#print axioms reuse
end No.CorrectionCheck
