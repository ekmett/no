import PublicPropagate

/- A closed gate includes its destination and every operand. A known
   result alone cannot justify dropping a constraint on hidden inputs. -/
namespace No.PublicReduce
open Record
open PublicValues (Pins specialize)

private def closed (slots : Array (Option Nat)) (g : Gate) : Bool :=
  g.reads.all fun i => (slots[i]?.join).isSome

private def part (Q : Plan) (known : Bool) : Plan :=
  let fixed := closed Q.slots.toArray
  { Q with gates := Q.gates.filter fun g => fixed g == known }

-- Keep all remaining gates in order, without reallocating a single wire.
def plan (P : Plan) (more : Pins) : Plan := part (specialize P more) false

def zeros (Q : Plan) : List Nat := List.replicate (Q.slots.count none) 0

variable {Q P : Plan} {more : Pins} {xs ys : List Nat}

private theorem member {g : Gate} {b : Bool} :
    g ∈ (part Q b).gates ↔ g ∈ Q.gates ∧ closed Q.slots.toArray g = b := by
  simp [part]

private theorem kept {g : Gate} :
    g ∈ (plan P more).gates ↔ g ∈ P.gates ∧
      ∃ i ∈ g.reads, ((specialize P more).slots[i]?).join = none := by
  rw [plan,member]
  simp [closed,specialize]

private theorem fixed {g : Gate} {slots : Slots} {v w : List Nat}
    (a : Binds slots xs v) (b : Binds slots ys w) (all : closed slots.toArray g = true) :
    g.holds (values v) ↔ g.holds (values w) := by
  apply congr_gate
  intro i hi
  have h := List.all_eq_true.mp all i hi
  simp only [List.getElem?_toArray,Option.isSome_iff_exists] at h
  obtain ⟨x,h⟩ := h
  have atSlot : slots[i]? = some (some x) := by
    cases eq : slots[i]? <;> simp [eq] at h ⊢
    exact h
  exact (a.literal atSlot).trans (b.literal atSlot).symm

-- The zero-filled slots are never read by a closed gate.
private theorem zero_fill {slots : Slots} {ws : List Nat} {w : Nat}
    (bound : Binds slots xs ws) (small : ∀ x ∈ ws, x < 2^w) :
    ∃ zs, Binds slots (List.replicate (slots.count none) 0) zs ∧ ∀ x ∈ zs, x < 2^w := by
  induction bound with
  | nil => exact ⟨[],.nil,by simp⟩
  | constant h ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp small
    obtain ⟨zs,hz,ok⟩ := ih tail
    simp only [List.count_cons]
    exact ⟨_,.constant hz,List.forall_mem_cons.mpr ⟨head,ok⟩⟩
  | variableSlot h ih =>
    obtain ⟨zs,hz,ok⟩ := ih (List.forall_mem_cons.mp small).2
    simp only [List.count_cons_self,List.replicate_succ]
    exact ⟨_,.variableSlot hz,List.forall_mem_cons.mpr ⟨Nat.two_pow_pos _,ok⟩⟩

-- Validate every literal and every physical address before filtering.
-- The zeros supply no information about a proposed private assignment.
private def passes (Q : Plan) : Bool :=
  match prepare Q (zeros Q) with
  | none => false
  | some ws => (part Q true).gates.all (test (values ws))

def reduce (P : Plan) : Option Pins := do
  let more ← PublicPropagate.infer P
  guard (passes (specialize P more))
  return more

def render (P : Plan) (more : Pins) : Option String := do
  guard (P.width ≤ 512 ∧ P.slots.length ≤ 4096 ∧ P.gates.length ≤ 16384 ∧ more.length ≤ P.slots.length)
  let R := plan P more
  guard (R.gates ≠ [])
  let text := Compare.render R
  guard (TextRecord.decodePlan text = some R ∧ Compare.supported R = true)
  return text

theorem render_ok {text : String} (sent : render P more = some text) :
    (plan P more).gates ≠ [] ∧ text = Compare.render (plan P more) ∧
    TextRecord.decodePlan text = some (plan P more) ∧ Compare.supported (plan P more) = true := by
  simp [render,guard,Option.bind_eq_some_iff] at sent
  obtain ⟨_,live,ok,rfl⟩ := sent
  exact ⟨live,rfl,ok⟩

private theorem passes_iff :
    passes Q = true ↔ ∃ ws, Binds Q.slots (zeros Q) ws ∧ InRange Q ws ∧
      Accept (part Q true).gates (values ws) := by
  simp only [← and_assoc,← prepare_iff]
  cases h : prepare Q (zeros Q) <;> simp [passes,h,Accept,List.all_eq_true,test_iff]

private theorem passes_of (yes : Record.check Q xs = true) : passes Q = true := by
  obtain ⟨v,a,small,r⟩ := Record.check_iff.mp yes
  obtain ⟨w,b,fit⟩ := zero_fill a small.1
  refine passes_iff.mpr ⟨w,b,⟨fit,?_⟩,?_⟩
  · intro g hg i hi
    rw [b.width,← a.width]
    exact small.2 g hg i hi
  · intro g hg
    obtain ⟨used,all⟩ := member.mp hg
    exact (fixed a b all).mp (r g used)

private theorem split_iff (yes : passes Q = true) :
    Record.check (part Q false) ys = true ↔ Record.check Q ys = true := by
  constructor
  · intro left
    obtain ⟨v,a,small,passed⟩ := passes_iff.mp yes
    obtain ⟨w,b,range,rest⟩ := Record.check_iff.mp left
    refine Record.check_iff.mpr ⟨w,b,⟨range.1,?_⟩,?_⟩
    · have eq : v.length = w.length := a.width.trans b.width.symm
      rw [← eq]
      exact small.2
    · intro g hg
      cases k : closed Q.slots.toArray g with
      | false => exact rest g (member.mpr ⟨hg,k⟩)
      | true => exact (fixed a b k).mp (passed g (member.mpr ⟨hg,k⟩))
  · intro right
    obtain ⟨v,a,small,passed⟩ := Record.check_iff.mp right
    exact Record.check_iff.mpr ⟨v,a,⟨small.1,fun g hg => small.2 g (member.mp hg).1⟩,
      fun g hg => passed g (member.mp hg).1⟩

private theorem reduce_iff :
    reduce P = some more ↔ PublicPropagate.infer P = some more ∧ passes (specialize P more) = true := by
  simp [reduce,guard,Option.bind_eq_some_iff]

-- Every residual gate reads at least one unfixed word. This includes
-- all mixed equalities, comparisons, aliases and repeated writers.
theorem retained (hit : reduce P = some more) {g : Gate} :
    g ∈ (plan P more).gates ↔ g ∈ P.gates ∧
      ∃ i ∈ g.reads, (plan P more).slots[i]? = some none := by
  rw [kept]
  apply and_congr_right
  intro used
  obtain ⟨w,b,range,_⟩ := passes_iff.mp (reduce_iff.mp hit).2
  apply exists_congr
  intro i
  apply and_congr_right
  intro read
  have bound := range.2 g used i read
  rw [b.width] at bound
  change _ ↔ (specialize P more).slots[i]? = some none
  simp [bound]

theorem empty (hit : reduce P = some more)
    (absent : (plan P more).slots.any Option.isNone = false) : (plan P more).gates = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro g hg
  obtain ⟨_,i,_,openSlot⟩ := (retained hit).mp hg
  exact Bool.noConfusion (absent.symm.trans
    (List.any_eq_true.mpr ⟨none,List.mem_of_getElem? openSlot,rfl⟩))

theorem inferred (hit : reduce P = some more) : PublicPropagate.infer P = some more :=
  (reduce_iff.mp hit).1

theorem valid (hit : reduce P = some more) : PublicValues.Valid P more :=
  PublicPropagate.valid (inferred hit)

-- No residual gate means every remaining coordinate is unconstrained.
-- This is a claim of satisfiability, never a claim to have seen a record.
theorem free (hit : reduce P = some more) (none : (plan P more).gates = [])
    {ws : List Nat} (prep : prepare (plan P more) ys = some ws) :
    Record.check (specialize P more) ys = true := by
  apply (split_iff (reduce_iff.mp hit).2).mp
  change Record.check (plan P more) ys = true
  simp [Record.check,prep,none]

theorem zero (hit : reduce P = some more) (none : (plan P more).gates = []) :
    Record.check (plan P more) (zeros (plan P more)) = true := by
  obtain ⟨w,b,range,_⟩ := passes_iff.mp (reduce_iff.mp hit).2
  exact Record.check_iff.mpr ⟨w,b,⟨range.1,by simp [none]⟩,by simp [Accept,none]⟩

theorem project_iff (hit : reduce P = some more) :
    PublicValues.project P more xs = some ys ↔
      PublicValues.restore P more ys = some xs ∧ Record.check (plan P more) ys = true := by
  rw [PublicValues.project_iff (valid hit),plan,split_iff (reduce_iff.mp hit).2]

theorem projected (hit : reduce P = some more) (proj : PublicValues.project P more xs = some ys) :
    ys.length + more.length = xs.length ∧
    ∃ ws, prepare P xs = some ws ∧ prepare (plan P more) ys = some ws := by
  obtain ⟨count,w,source,target⟩ := PublicValues.projected (valid hit) proj
  obtain ⟨bind,ok⟩ := prepare_iff.mp target
  exact ⟨count,w,source,prepare_iff.mpr ⟨bind,ok.1,fun g hg => ok.2 g ((retained hit).mp hg).1⟩⟩

theorem check_iff (hit : reduce P = some more) :
    Record.check (plan P more) ys = true ↔
      ∃ xs, PublicValues.restore P more ys = some xs ∧ Record.check P xs = true := by
  rw [plan,split_iff (reduce_iff.mp hit).2,PublicValues.check_iff (valid hit)]
  refine exists_congr fun xs => ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
  rintro ⟨restored,yes⟩
  have proj := (PublicValues.roundtrip (valid hit)).mpr restored
  exact ⟨restored,(PublicValues.project_some (valid hit)).mp (Option.isSome_iff_exists.mpr ⟨_,proj⟩)⟩

theorem direct (hit : reduce P = some more) (none : (plan P more).gates = []) :
    ∃ xs, Record.check P xs = true := by
  obtain ⟨xs,_,yes⟩ := (check_iff hit).mp (zero hit none)
  exact ⟨xs,yes⟩

private theorem projectable (got : PublicPropagate.infer P = some more)
    (pass : Record.check P xs = true) : ∃ ys, PublicValues.project P more xs = some ys := by
  obtain ⟨w,b,r,_⟩ := Record.check_iff.mp pass
  have prep := prepare_iff.mpr ⟨b,r⟩
  exact Option.isSome_iff_exists.mp ((PublicValues.project_some (PublicPropagate.valid got)).mpr
    ⟨pass,w,prep,PublicPropagate.matches_of got prep pass⟩)

theorem project_some (hit : reduce P = some more) :
    (PublicValues.project P more xs).isSome = true ↔ Record.check P xs = true :=
  ⟨fun ok => ((PublicValues.project_some (valid hit)).mp ok).1,
   fun yes => Option.isSome_iff_exists.mpr (projectable (inferred hit) yes)⟩

theorem exact (hit : reduce P = some more) :
    (∃ xs, Record.check P xs = true) ↔ ∃ ys, Record.check (plan P more) ys = true := by
  constructor
  · rintro ⟨xs,yes⟩
    obtain ⟨ys,proj⟩ := projectable (inferred hit) yes
    exact ⟨ys,((project_iff hit).mp proj).2⟩
  · rintro ⟨ys,yes⟩
    obtain ⟨xs,_,ok⟩ := (check_iff hit).mp yes
    exact ⟨xs,ok⟩

theorem complete (pass : Record.check P xs = true) : ∃ more, reduce P = some more := by
  obtain ⟨more,got⟩ := PublicPropagate.complete pass
  obtain ⟨ys,proj⟩ := projectable got pass
  exact ⟨more,reduce_iff.mpr ⟨got,passes_of
    (((PublicValues.project_iff (PublicPropagate.valid got)).mp proj).2)⟩⟩

-- A fixed result leaves both of its hidden operands, their repeated
-- comparison and the unused slot in the original relative order.
#guard Id.run do
  let p : Plan := ⟨16,[some 3,none,none,none,none],
    [.ne 1 3,.add 1 3 2,.mul 0 0 2,.le 0 2,.ne 1 3]⟩
  let some more := reduce p | return false
  let q := plan p more
  return more == [(2,9)] && decide (q.gates = [.ne 1 3,.add 1 3 2,.ne 1 3]) &&
    (render p more).isSome && PublicValues.project p more [2,9,7,40] == some [2,7,40] &&
    PublicValues.restore p more [2,7,40] == some [2,9,7,40] &&
    Record.check q [1,8,17] && !(Record.check q [1,7,17]) &&
    (reduce {p with gates := .lt 2 0 :: p.gates}).isNone

-- A free slot after the final closed check does not require a file.
#guard Id.run do
  let p : Plan := ⟨16,[none,some 2,none],[.eq 0 1,.le 0 1]⟩
  let some more := reduce p | return false
  let q := plan p more
  return q.gates.isEmpty && (render p more).isNone &&
    Record.check q [0] && Record.check q [65535] && !(Record.check q [65536]) &&
    (reduce ⟨16,[some 2,some 3],[.lt 0 1]⟩).isSome &&
    (reduce ⟨16,[some 2,some 3],[.lt 1 0]⟩).isNone &&
    (reduce ⟨16,[some 65536],[]⟩).isNone && (reduce ⟨16,[none],[.le 0 1]⟩).isNone

#print axioms retained
#print axioms render_ok
#print axioms projected
#print axioms check_iff
#print axioms direct
#print axioms free
#print axioms exact
#print axioms complete
end No.PublicReduce
