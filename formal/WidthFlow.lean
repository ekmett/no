import GateIndex
import WidthFacts

/- Every improvement wakes all incident gates, including the gate
   that proposed the change. Only the first strict improvement is
   taken on a visit. The queue stops when no work remains. -/
namespace No.WidthFlow
open Record (Plan)

abbrev Index := GateIndex.Index
def index (p : Plan) : Index := GateIndex.build Gate.reads p

theorem indexed {p : Plan} {j i : Nat} {g : Gate}
    (gate : p.gates[j]? = some g) (inside : i < p.slots.length)
    (trigger : i ∈ g.reads) : j ∈ (index p)[i]?.getD [] :=
  GateIndex.indexed gate inside trigger

theorem storage (p : Plan) : (index p).size = p.slots.length ∧
    (index p).toList.flatten.length ≤ 3 * p.gates.length :=
  GateIndex.storage p (fun g => by cases g <;> simp [Gate.reads])

-- Count each remaining rank unit once per incidence. Learning
-- positivity spends one unit even when the bit bound stays fixed.
def reserve := GateIndex.reserve Fact.rank

def budget (dep : Index) (cells : Array Fact) (todo : List Nat) :=
  todo.length + reserve dep.toList cells.toList

theorem cheaper {slots : FirstFailure.Cells} {gates : Array Gate}
    {dep : Index} {cells : Array Fact} {j i : Nat} {rest : List Nat} {t : Fact}
    (step : gates[j]?.bind (candidate slots cells) = some (i,t)) :
    budget dep (cells.setIfInBounds i t) (dep[i]?.getD [] ++ rest) <
      budget dep cells (j :: rest) := by
  obtain ⟨g,_,hit⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨f,pos,less⟩ := progress hit
  have used := GateIndex.pay Fact.rank dep.toList cells.toList i (by simpa using pos) less
  rw [Array.getElem?_toList] at used
  simp only [budget,reserve,Array.toList_setIfInBounds,List.length_append,List.length_cons]
  omega

def run (slots : FirstFailure.Cells) (gates : Array Gate) (dep : Index)
    (cells : Array Fact) (todo : List Nat) : Array Fact :=
  match todo with
  | [] => cells
  | j::rest =>
    match _step : gates[j]?.bind (candidate slots cells) with
    | none => run slots gates dep cells rest
    | some (i,t) =>
      run slots gates dep (cells.setIfInBounds i t) (dep[i]?.getD [] ++ rest)
termination_by budget dep cells todo
decreasing_by
  · simp [budget]
  · exact cheaper _step

-- One visit per popped gate, counting idle visits and duplicate IDs.
inductive Visits (slots : FirstFailure.Cells) (gates : Array Gate) (dep : Index) :
    Array Fact → List Nat → Array Fact → Nat → Prop where
  | done (a : Array Fact) : Visits slots gates dep a [] a 0
  | skip {a : Array Fact} {j rest out n}
      (idle : gates[j]?.bind (candidate slots a) = none)
      (tail : Visits slots gates dep a rest out n) :
      Visits slots gates dep a (j::rest) out (n+1)
  | write {a : Array Fact} {j rest out n i t}
      (step : gates[j]?.bind (candidate slots a) = some (i,t))
      (tail : Visits slots gates dep (a.setIfInBounds i t) (dep[i]?.getD [] ++ rest) out n) :
      Visits slots gates dep a (j::rest) out (n+1)

variable {slots : FirstFailure.Cells} {gates : Array Gate} {dep : Index}
    {cells out : Array Fact} {todo : List Nat} {n : Nat}

theorem trace (slots : FirstFailure.Cells) (gates : Array Gate) (dep : Index)
    (cells : Array Fact) (todo : List Nat) :
    ∃ n, Visits slots gates dep cells todo (run slots gates dep cells todo) n := by
  induction cells,todo using run.induct slots gates dep with
  | case1 => rw [run]; exact ⟨_,.done _⟩
  | case2 a j rest idle ih =>
    obtain ⟨_,tail⟩ := ih
    rw [run,idle]
    exact ⟨_,.skip idle tail⟩
  | case3 a j rest i t step ih =>
    obtain ⟨_,tail⟩ := ih
    rw [run,step]
    exact ⟨_,.write step tail⟩

theorem Visits.charged (record : Visits slots gates dep cells todo out n) :
    n ≤ budget dep cells todo := by
  induction record with
  | done => exact Nat.zero_le _
  | skip _ _ ih => simp only [budget,List.length_cons] at *; omega
  | write step _ ih => exact Nat.lt_of_le_of_lt ih (cheaper step)

theorem Visits.bound {p : Plan} (small : ∀ f ∈ cells, f.rank ≤ p.width + 1)
    (record : Visits p.slots.toArray p.gates.toArray (index p) cells
      (List.range p.gates.length) out n) :
    n ≤ p.gates.length * (1 + 3 * (p.width + 1)) := by
  apply Nat.le_trans record.charged
  rw [budget,List.length_range,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,
    Nat.mul_comm p.gates.length 3]
  exact Nat.add_le_add_left
    (Nat.le_trans (GateIndex.reserve_le Fact.rank _ _ _ (by simpa using small))
      (Nat.mul_le_mul_right _ (storage p).2)) _

theorem bounded (p : Plan) (cells : Array Fact) (small : ∀ f ∈ cells, f.rank ≤ p.width + 1) :
    ∃ n ≤ p.gates.length * (1 + 3 * (p.width + 1)),
      Visits p.slots.toArray p.gates.toArray (index p) cells (List.range p.gates.length)
        (run p.slots.toArray p.gates.toArray (index p) cells (List.range p.gates.length)) n := by
  obtain ⟨n,record⟩ := trace p.slots.toArray p.gates.toArray (index p) cells
    (List.range p.gates.length)
  exact ⟨n,record.bound small,record⟩

-- Share incidence lists. Suspend a nonempty suffix when descending
-- into another wire's list, then resume it in the original order.
private def suspend (todo : List Nat) (later : List (List Nat)) :=
  if todo.isEmpty then later else todo :: later

private theorem suspend_eq (todo : List Nat) (later : List (List Nat)) :
    (suspend todo later).flatten = todo ++ later.flatten := by
  cases todo <;> simp [suspend]

private def visit (slots : FirstFailure.Cells) (gates : Array Gate) (dep : Index)
    (cells : Array Fact) (todo : List Nat) (later : List (List Nat)) : Array Fact :=
  match todo, later with
  | [], [] => cells
  | [], next::tail => visit slots gates dep cells next tail
  | j::rest, todo' =>
    match _step : gates[j]?.bind (candidate slots cells) with
    | none => visit slots gates dep cells rest todo'
    | some (i,t) =>
      visit slots gates dep (cells.setIfInBounds i t) (dep[i]?.getD []) (suspend rest todo')
termination_by (budget dep cells (todo ++ later.flatten),later.length)
decreasing_by
  · simp only [List.flatten_cons,List.nil_append]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    simp [budget]
  · apply Prod.Lex.left
    rw [suspend_eq,List.cons_append]
    exact cheaper _step

private theorem visit_eq (slots : FirstFailure.Cells) (gates : Array Gate) (dep : Index)
    (cells : Array Fact) (todo : List Nat) (later : List (List Nat)) :
    visit slots gates dep cells todo later = run slots gates dep cells (todo ++ later.flatten) := by
  induction cells,todo,later using visit.induct slots gates dep with
  | case1 => rw [visit]; simp [run]
  | case2 _ _ _ ih => rw [visit,ih]; simp
  | case3 _ _ _ _ idle ih => rw [visit,idle,List.cons_append,run,idle]; exact ih
  | case4 _ _ _ _ _ _ step ih =>
    rw [visit,step,List.cons_append,run,step]
    rw [suspend_eq] at ih
    exact ih

private def runStack (slots : FirstFailure.Cells) (gates : Array Gate) (dep : Index)
    (cells : Array Fact) (todo : List Nat) :=
  visit slots gates dep cells todo []

@[csimp] theorem run_eq : @run = @runStack := by
  funext slots gates dep cells todo
  simp [runStack,visit_eq]

#print axioms run_eq
#print axioms indexed
#print axioms storage
#print axioms Visits.bound
#print axioms bounded
end No.WidthFlow

/- A changed wire awakens every gate that might need another visit.
   On exit no gate can improve a variable. Among all closed fact
   tables refining the seed, this one makes the weakest assertions. -/
namespace No.WidthFlow
open Record (Plan)

def solve (p : Plan) (a : Array Fact) :=
  run p.slots.toArray p.gates.toArray (index p) a (List.range p.gates.length)

def Closed (p : Plan) (a : Nat → Fact) := ∀ g ∈ p.gates, Obeys p.slots.toArray a g

variable {p : Plan} {a : Array Fact} {v : Values}

private theorem invariant (P : Array Fact → Prop) (initial : P a)
    (step : ∀ b g, g ∈ p.gates → ∀ i t,
      candidate p.slots.toArray b g = some (i,t) → P b → P (b.setIfInBounds i t)) :
    P (solve p a) := by
  suffices ∀ b todo, P b → P (run p.slots.toArray p.gates.toArray (index p) b todo)
    from this _ _ initial
  intro b todo
  induction b,todo using run.induct p.slots.toArray p.gates.toArray (index p) with
  | case1 => rw [run]; exact id
  | case2 _ _ _ idle ih => rw [run,idle]; exact ih
  | case3 b _ _ i t found ih =>
    rw [run,found]
    obtain ⟨g,atGate,hit⟩ := Option.bind_eq_some_iff.mp found
    rw [List.getElem?_toArray] at atGate
    exact fun ok => ih (step b g (List.mem_of_getElem? atGate) i t hit ok)

private theorem at_step {b : Array Fact} {i : Nat} {t : Fact} {g : Gate}
    (hit : candidate p.slots.toArray b g = some (i,t)) :
    p.slots.toArray[i]? = some none ∧ ∃ f, (i,f) ∈ proposals (read b) g ∧
      read (b.setIfInBounds i t) i = (read b i).meet f := by
  obtain ⟨free,old,f,got,mem,rfl,_⟩ := changed hit
  refine ⟨free,f,mem,?_⟩
  simp only [read,Array.getElem?_setIfInBounds_self,got,if_pos
    (Array.getElem?_eq_some_iff.mp got).choose,Option.getD_some]

theorem sound (valid : Accept p.gates v) (seed : ∀ i, (read a i).Holds (v i)) :
    ∀ i, (read (solve p a) i).Holds (v i) := by
  apply invariant (fun b => ∀ i, (read b i).Holds (v i)) seed
  intro b g mem i t hit h j
  by_cases same : i = j
  · subst j
    obtain ⟨_,f,pick,eq⟩ := at_step hit
    have extra := proposals_ok h (valid _ mem) pick
    have own := h i
    rw [eq]
    constructor
    · rcases Nat.le_total (read b i).bits f.bits with le|le <;>
        simp [Fact.meet,le,Nat.min_eq_left,Nat.min_eq_right,own.1,extra.1]
    · exact fun yes => (Bool.or_eq_true_iff.mp yes).elim own.2 extra.2
  · rw [read,Array.getElem?_setIfInBounds_ne same]
    exact h j

theorem refines (p : Plan) (a : Array Fact) :
    ∀ i, (read (solve p a) i).Refines (read a i) := by
  apply invariant (fun b => ∀ i, (read b i).Refines (read a i)) (fun _ => Fact.Refines.refl _)
  intro b g _ i t hit h j
  by_cases same : i = j
  · subst j
    obtain ⟨_,_,_,eq⟩ := at_step hit
    rw [eq]
    exact (Fact.strengthen ..).trans (h i)
  · rw [read,Array.getElem?_setIfInBounds_ne same]
    exact h j

theorem least {c : Nat → Fact} (stable : Closed p c)
    (seed : ∀ i, (c i).Refines (read a i)) :
    ∀ i, (c i).Refines (read (solve p a) i) := by
  apply invariant (fun b => ∀ i, (c i).Refines (read b i)) seed
  intro b g mem i t hit h j
  by_cases same : i = j
  · subst j
    obtain ⟨free,_,pick,eq⟩ := at_step hit
    rw [eq]
    exact (h i).meet (preserved h (stable g mem) _ pick free)
  · rw [read,Array.getElem?_setIfInBounds_ne same]
    exact h j

private def Covered (p : Plan) (cells : Array Fact) (todo : List Nat) :=
  ∀ j g, p.gates.toArray[j]? = some g → j ∈ todo ∨ Obeys p.slots.toArray (read cells) g

private theorem drain (p : Plan) (cells : Array Fact) (todo : List Nat)
    (size : cells.size = p.slots.toArray.size) (waiting : Covered p cells todo) :
    let final := run p.slots.toArray p.gates.toArray (index p) cells todo
    final.size = cells.size ∧ Closed p (read final) := by
  induction cells,todo using run.induct p.slots.toArray p.gates.toArray (index p) with
  | case1 cells =>
    rw [run]
    refine ⟨rfl,?_⟩
    intro g mem
    obtain ⟨j,atGate⟩ := List.mem_iff_getElem?.mp mem
    exact (waiting j g (by simpa)).resolve_left (by simp)
  | case2 a j rest idle ih =>
    rw [run,idle]
    apply ih size
    intro k g atGate
    rcases waiting k g atGate with seen | done
    · rcases List.mem_cons.mp seen with rfl | later
      · rw [atGate,Option.bind_some] at idle
        exact .inr ((obeys_iff size).mpr idle)
      · exact .inl later
    · exact .inr done
  | case3 a j rest i t found ih =>
    rw [run,found]
    obtain ⟨g,atGate,hit⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨free,_,prop,_⟩ := at_step hit
    have inside : i < p.slots.length := by
      simpa using (Array.getElem?_eq_some_iff.mp free).choose
    have keep : Covered p (a.setIfInBounds i t) ((index p)[i]?.getD [] ++ rest) := by
      intro k w atW
      by_cases touch : i ∈ w.reads
      · exact .inl (List.mem_append_left _ (indexed (by simpa using atW) inside touch))
      rcases waiting k w atW with seen|done
      · rcases List.mem_cons.mp seen with rfl|later
        · cases Option.some.inj (atGate.symm.trans atW)
          exact False.elim (touch (target prop))
        · exact .inl (List.mem_append_right _ later)
      · exact .inr (away touch done)
    simpa only [Array.size_setIfInBounds] using ih (by simpa) keep

theorem terminal (p : Plan) (size : a.size = p.slots.toArray.size) :
    (solve p a).size = a.size ∧ Closed p (read (solve p a)) := by
  apply drain p a (List.range p.gates.length) size
  intro j g atGate
  exact .inl (List.mem_range.mpr (by simpa using (Array.getElem?_eq_some_iff.mp atGate).choose))

#print axioms sound
#print axioms refines
#print axioms least
#print axioms terminal
end No.WidthFlow
