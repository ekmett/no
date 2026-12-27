import EventProof
import PermutationTape

/- A fixed annotated event flow determines every nonliteral input.
   This computes the only possible input list, without deciding
   whether typing, usage or the plan's range checks will accept it. -/
namespace No.EventProof
set_option autoImplicit false
open Usage (Flow)
open Record (values)
open Compare (Stores)
open PermutationTape (payload payload_append)

private def result (x : UseCount.Pair) (tail : List Nat) :=
  (x, x.weight :: x.count :: tail)

private def layout : Flow → UseCount.Pair × List Nat
  | .skip | .erased _ | .blocked => result ⟨0,0⟩ []
  | .read i => result ⟨2^i,1⟩ []
  | .many b => layout b
  | .seq l r =>
    let (x,xs) := layout l
    let (y,ys) := layout r
    result ⟨x.weight+y.weight,x.count+y.count⟩ (ys ++ xs)
  | .alt l r =>
    let (x,xs) := layout l
    result x ((layout r).2 ++ xs)
  | .bind b =>
    let (x,xs) := layout b
    let w := (x.weight-1)/2
    result ⟨w,x.count-1⟩ ((w+w) :: xs)

def assignment (f : Flow) := (layout f).2

private theorem summary {f : Flow} {x : UseCount.Pair} (ok : UseCount.Cert f x) :
    (layout f).1 = x := by
  induction ok with
  | skip | erased | read => rfl
  | many _ ih => exact ih
  | seq _ _ left right =>
    change UseCount.Pair.mk ((layout _).1.weight + (layout _).1.weight)
      ((layout _).1.count + (layout _).1.count) = _
    rw [left,right]
  | alt _ _ left _ => exact left
  | @bind _ p _ ih =>
    cases p
    simp [layout,result,ih]
    omega

theorem assignment_length (f : Flow) : (assignment f).length = cells f := by
  induction f <;> simp [assignment,layout,result,cells] at * <;> omega

private theorem writes {v : Values} {i : Nat} {x : UseCount.Pair} {xs : List Nat}
    (eq : x = ⟨v i,v (i+1)⟩) (rest : Stores v (i+2) xs) :
    Stores v i (x.weight :: x.count :: xs) := by
  rw [eq]
  exact ⟨rfl,rfl,rest⟩

private theorem computed {v : Values} {f : Flow} {i : Nat}
    (zero : v 0 = 0) (one : v 1 = 1)
    (pow : ∀ j < powers f, v (j+1) = 2^j) (ok : Accept (gates f i) v) :
    Stores v i (assignment f) := by
  have head := summary (compiled zero one pow ok)
  induction f generalizing i with
  | skip | read | erased | blocked =>
    exact writes (v:=v) (i:=i) (xs:=[]) head trivial
  | many b ih =>
    simp only [gates,independent] at ok
    exact ih pow ok.2 head
  | seq l r left right | alt l r left right =>
    simp only [gates,independent] at ok
    simp only [powers] at pow
    have pl := fun j (_ : j < powers l) => pow j (by omega)
    have pr := fun j (_ : j < powers r) => pow j (by omega)
    have a := left pl ok.1.2 (summary (compiled zero one pl ok.1.2))
    have b := right pr ok.2 (summary (compiled zero one pr ok.2))
    refine writes (v:=v) (i:=i) (xs:=assignment r ++ assignment l) head ?_
    refine (Compare.stores_append ..).mpr ⟨b,?_⟩
    rwa [assignment_length]
  | bind b ih =>
    simp only [gates,independent] at ok
    have done := ih pow ok.2 (summary (compiled zero one pow ok.2))
    change Stores v i ((layout (.bind b)).1.weight :: (layout (.bind b)).1.count ::
      ((layout (.bind b)).1.weight + (layout (.bind b)).1.weight) :: assignment b)
    rw [head]
    simp [Accept,Gate.holds] at ok
    exact ⟨rfl,rfl,ok.1.1.symm,done⟩


private theorem extract {v : Values} {i : Nat} {xs : List Nat}
    (held : Stores v i xs) :
    payload v i (List.replicate xs.length none) = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,payload,held.1,ih held.2]

private theorem fixed (v : Values) (i : Nat) (tags : List (Nat × Nat)) :
    payload v i (EventTyping.literals tags) = [] := by
  induction tags generalizing i with
  | nil => rfl
  | cons p rest ih =>
    cases p
    rw [EventTyping.literals,payload,payload,ih]

variable {dag source tape : String} {inputs xs ys : List Nat}

theorem assignment_eq {f : Flow} {tags : EventTyping.Tags}
    (ok : Record.check (compile dag f tags) inputs) : inputs = assignment f := by
  obtain ⟨vs,bind,_,pass⟩ := Record.check_iff.mp ok
  let v := values vs
  let n := max 1 (powers f)
  have zero : v 0 = 0 := bind.literal rfl
  have power (j : Nat) (lt : j < n) : v (j+1) = 2^j := by
    apply bind.literal
    simp only [compile,List.cons_append,List.getElem?_cons_succ,List.append_assoc]
    rw [List.getElem?_append_left (by simpa using lt)]
    simp [show j < max 1 (powers f) from lt]
  have one : v 1 = 1 := power 0 (by unfold n; omega)
  simp only [compile,independent] at pass
  have stored := computed (f:=f) (i:=n+1) zero one
    (fun j h => power j (by unfold n; omega)) pass.1.2
  have data := extract stored
  rw [assignment_length] at data
  have read := PermutationTape.bound_words (v:=v) (start:=0) bind
    (by intro j x h; simp [v,values,h])
  have powersFixed (i : Nat) :
      payload v i ((List.range n).map (fun j => some (2^j))) = [] := by
    simpa [Function.comp_def] using
      PermutationTape.public_payload v i ((List.range n).map (fun j => 2^j))
  unfold n at powersFixed
  rw [← read]
  simp only [compile,payload_append,payload,Compare.publicWords,PermutationTape.public_payload,
    fixed,powersFixed,List.length_map,List.length_range,List.nil_append,List.append_nil]
  rw [Nat.zero_add,Nat.add_comm 1]
  exact data


theorem Judgment.assignment_eq (j : Judgment)
    (ok : Record.check (j.tape dag) inputs) : inputs = assignment j.flow :=
  EventProof.assignment_eq ok

theorem Judgment.satisfiable_iff (j : Judgment) :
    (∃ inputs, Record.check (j.tape dag) inputs) ↔
      Record.check (j.tape dag) (assignment j.flow) := by
  constructor
  · rintro ⟨inputs,ok⟩
    rwa [← j.assignment_eq ok]
  · exact fun ok => ⟨_,ok⟩

-- The public reader and annotation pass need no event rows.
def candidate (dag source : String) : Option (List Nat) := do
  let j ← interpret (← EventText.header source) dag
  return assignment j.flow

variable {p : Record.Plan}

theorem plan_assignment (built : planText dag source = some tape)
    (decoded : TextRecord.decodePlan tape = some p) (ok : Record.check p inputs) :
    candidate dag source = some inputs := by
  obtain ⟨h,j,header,read,_,plan⟩ := emitted built
  cases Option.some.inj (plan.symm.trans decoded)
  simp [candidate,header,read,j.assignment_eq ok]

theorem plan_unique (built : planText dag source = some tape)
    (decoded : TextRecord.decodePlan tape = some p)
    (left : Record.check p xs) (right : Record.check p ys) : xs = ys :=
  Option.some.inj ((plan_assignment built decoded left).symm.trans
    (plan_assignment built decoded right))

-- The integer cells, including the fixed slots, are determined too.
theorem checked_unique (built : planText dag source = some tape)
    (decoded : TextRecord.decodePlan tape = some p) {a b : Array Nat}
    (left : Record.checkedValues p xs = some a)
    (right : Record.checkedValues p ys = some b) : xs = ys ∧ a = b := by
  obtain ⟨_,one,ok,rfl⟩ := Record.checkedValues_iff.mp left
  obtain ⟨_,two,pass,rfl⟩ := Record.checkedValues_iff.mp right
  cases plan_unique built decoded ok pass
  exact ⟨rfl,congrArg List.toArray (Option.some.inj (one.symm.trans two))⟩

theorem linked_assignment {record : String} (ok : linkText dag source tape record) :
    ∃ p inputs, TextRecord.decodePlan tape = some p ∧
      Boundary.record p record = some inputs ∧ candidate dag source = some inputs ∧
      Record.check p inputs := by
  obtain ⟨h,j,words,header,read,plan,opened,pass,_⟩ := text_evidence ok
  exact ⟨_,_,plan,opened,by simp [candidate,header,read,j.assignment_eq pass],pass⟩

-- The inner bind's doubled weight is two. Sequence children occupy
-- the right-hand cells first, then the left-hand cells.
#guard Id.run do
  let f := Flow.bind (.bind (.seq (.read 0) (.read 1)))
  let p := compile "" f ∅
  let words := assignment f
  return words == [0,0,0,1,1,2,3,2,2,1,1,1] &&
    Record.check p words && !Record.check p (words.set 5 1)

-- Many shares its child's pair. A false flow need not accept its
-- computed candidate, even though it has the correct slot count.
#guard Id.run do
  let f := Flow.alt (.bind (.read 0)) (.erased .blocked)
  let g := Flow.many f
  return assignment g == assignment f && Record.check (compile "" g ∅) (assignment g) &&
    !Record.check (compile "" .blocked ∅) (assignment .blocked)

#print axioms assignment_length
#print axioms assignment_eq
#print axioms Judgment.assignment_eq
#print axioms Judgment.satisfiable_iff
#print axioms plan_assignment
#print axioms plan_unique
#print axioms checked_unique
#print axioms linked_assignment
end No.EventProof
