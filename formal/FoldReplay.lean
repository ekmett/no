import FoldRun

/- Execute a checked free-sort schedule. Instantiate calls left to right,
   then fill each parameter at its original level from the final substitution.
   A premise contributes its own proof, even if two answers coincide. -/
namespace No.Coverage.Schedule.Fold
open RuleTree (Tree Term Spine encode)
open RuleTree.Replay (inputTree render)

private def Keeps (s t : Sub) := ∀ i, Closed (s i) → t i = s i

private theorem Keeps.trans {r s t} (h : Keeps r s) (k : Keeps s t) : Keeps r t := by
  intro i hi
  rw [k i (by rw [h i hi]; exact hi),h i hi]

private theorem extended (s u) : Keeps s (extend s u) := by
  intro i closed
  unfold extend
  split
  · rename_i eq
    simp [Closed,eq,vars] at closed
  · rfl

private theorem Keeps.term {s t} (h : Keeps s t) (x : P) (closed : Closed (act s x)) :
    act t x = act s x := by
  induction x with
  | var i => exact h i closed
  | symbol => rfl
  | app f x l r =>
    obtain ⟨left,right⟩ := List.append_eq_nil_iff.mp closed
    rw [act,act,l left,r right]

private theorem Keeps.row {s t} (h : Keeps s t) (xs : Row)
    (closed : ∀ x ∈ request s xs, Closed x) : request t xs = request s xs :=
  List.map_congr_left fun x mem => h.term x (closed _ (List.mem_map_of_mem mem))

private theorem charged {ns x h n k} (ok : charge ns x h n = .ok k) : Closed x := by
  induction x generalizing h n k with
  | var => cases h <;> contradiction
  | symbol => rfl
  | app f x l r =>
    cases h with
    | zero => contradiction
    | succ h =>
      simp [charge,bind_ok,spend_ok] at ok
      obtain ⟨_,_,_,paid,rest⟩ := ok
      exact List.append_eq_nil_iff.mpr ⟨l paid,r rest⟩

private theorem paid {ns xs n k} (ok : pay ns xs n = .ok k) :
    ∀ x ∈ xs, Closed x := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    rw [pay,bind_ok] at ok
    obtain ⟨_,head,tail⟩ := ok
    exact List.forall_mem_cons.mpr ⟨charged head,ih tail⟩

private def Fits (d : Program) (policy : Policy) (q : OrderedPlan) (r : Clause) (s : Sub)
    (start : Nat) (slots : List Slot) (args : Spine) :=
  args.length = slots.length ∧ ∀ i b, slots[i]? = some b →
    ∃ a, args[i]? = some a ∧ Placed d.group d.parameter policy q r s (start+i) b a

private theorem Fits.cons {d : Program} {policy q r s start slots args b a}
    (head : Placed d.group d.parameter policy q r s start b a)
    (tail : Fits d policy q r s (start+1) slots args) :
    Fits d policy q r s start (b::slots) (a::args) := by
  refine ⟨by simp [tail.1],?_⟩
  intro i x hit
  cases i with
  | zero => have := Option.some.inj hit; subst x; exact ⟨a,rfl,head⟩
  | succ i =>
    have eq : start + i.succ = start + 1 + i := by omega
    rw [eq]
    exact tail.2 i x hit

private def Sound (d : Program) (policy : Policy) (recur : Recur) :=
  ∀ f xs n w, recur f xs n = .ok w →
    (∀ x ∈ xs, Closed x) ∧ Closed w.value ∧ Execution d.group d.parameter policy f xs w.value w.proof

private theorem filled (q : OrderedPlan) (r : Clause) {d policy recur slots i s n a}
    (ih : Sound d policy recur) (ok : fill d recur slots i s n = .ok a) :
    Keeps s a.sub ∧ Fits d policy q r a.sub i slots a.args := by
  induction slots generalizing i s n a with
  | nil => cases ok; exact ⟨fun _ _ => rfl,rfl,by simp⟩
  | cons b slots tail =>
    cases b with
    | param h =>
      simp only [fill,bind_ok,pure_ok,require_ok] at ok
      obtain ⟨frame,more,_,_,_,given,rfl⟩ := ok
      obtain ⟨keeps,rest⟩ := tail more
      exact ⟨keeps,Fits.cons ⟨rfl,given⟩ rest⟩
    | premise f xs y =>
      simp only [fill,bind_ok,require_ok] at ok
      obtain ⟨w,step,args,_,next⟩ := ok
      split at next
      · rename_i eq
        simp only [pure_bind,bind_ok,pure_ok] at next
        obtain ⟨frame,more,rfl⟩ := next
        obtain ⟨closedX,closedY,proof⟩ := ih _ _ _ _ step
        obtain ⟨later,rest⟩ := tail more
        have keeps := (extended _ _).trans later
        rw [←eq] at closedY
        refine ⟨keeps,Fits.cons ⟨rfl,?_⟩ rest⟩
        change Execution d.group d.parameter policy f (request frame.sub xs) (act frame.sub y) w.proof
        rw [keeps.row xs closedX,later.term y closedY,eq]
        exact proof
      · contradiction

def Respects (d : Program) (policy : Policy) :=
  ∀ q ∈ d.group.members, ∀ xs r args, select xs q.clauses = some (r,args) → policy q r xs

private theorem sound (d : Program) {policy} (order : Respects d policy) (depth slots : Nat) :
    Sound d policy (derive d depth slots) := by
  induction depth generalizing slots with
  | zero => intro _ _ _ _ ok; contradiction
  | succ depth ih =>
    intro f xs n w ok
    simp only [derive,bind_ok,require_ok,pure_ok] at ok
    obtain ⟨q,found,k,payment,⟨r,args⟩,choice,_,_,_,_,a,done,_,out,rfl⟩ := ok
    have selected := order _ (List.mem_of_find?_eq_some found) _ _ _ choice
    obtain ⟨pre,rule,post,all,hit,_⟩ := List.findSome?_eq_some_iff.mp choice
    obtain ⟨u,matched,e⟩ := Option.map_eq_some_iff.mp hit
    cases e
    have owner : r ∈ q.clauses := by rw [all]; simp
    have family : q.family = f := by simpa using List.find?_some found
    have actual : request (assignment args) r.inputs = xs := fit_ok matched
    have given := paid payment
    obtain ⟨keeps,len,placed⟩ := filled q r (ih _) done
    refine ⟨given,charged out,?_⟩
    have same := keeps.row r.inputs (by rw [actual]; exact given)
    rw [←family,←same.trans actual]
    refine Execution.fromSlots (List.mem_of_find?_eq_some found) owner ?_ len ?_
    · rwa [same,actual]
    intro i b slot
    simpa using placed i b slot

theorem producedWith {d : Program} {policy xs w} (order : Respects d policy)
    (ok : produce d xs = some w) :
    Execution d.group d.parameter policy d.group.root xs w.value w.proof := by
  simp [produce,option_ok,run,bind_ok] at ok
  obtain ⟨n,_,step⟩ := ok
  exact (sound d order 256 2048 d.group.root xs n w step).2.2

theorem produced {d : Program} {xs w} (ok : produce d xs = some w) :
    Derivation d.group d.parameter d.group.root xs w.value w.proof :=
  producedWith (policy:=anyClause) (fun _ _ _ _ _ _ => trivial) ok

private def Checked.program (d : Checked) : Program := ⟨d.group,d.names,emit d.names⟩

def proofText (family : String) (args : Spine) (answer proof : Term) : String :=
  let goal := Term.app family (args ++ [(false,answer)])
  "%check " ++ render proof ++ " : " ++ render goal ++ "."

def statement (d : Checked) (args : List Term) (answer proof : Term) : String :=
  proofText d.group.root (args.map fun t => (false,t)) answer proof

-- Both input readers use the same ordered, bounded interpreter.
-- Only return a certificate after the answer itself has been printed.
def printRun (d : Program) (xs : Row) (args : Spine) : Attempt String := do
  let w ← run d xs
  let answer ← require (d.emit w.value)
  return proofText d.group.root args answer w.proof

theorem print_ok {d xs args text} : printRun d xs args = .ok text ↔
    ∃ w, produce d xs = some w ∧ ∃ answer, d.emit w.value = some answer ∧
      text = proofText d.group.root args answer w.proof := by
  simp only [printRun,bind_ok,require_ok,pure_ok,produce,option_ok]
  simp only [eq_comm (a:=text)]

private def prepare (d : Checked) (inputs : List String) : Option (List Term) := do
  guard (inputs.length ≤ 16)
  let ts ← inputs.mapM (inputTree d.sig)
  let args := ts.map encode
  guard (args.map render = inputs)
  return args

private def start (d : Checked) (inputs : List String) : Attempt String := do
  let args ← require (prepare d inputs)
  printRun d.program (args.map (Ground.quoteTerm d.names)) (args.map fun t => (false,t))

def issue (d : Checked) (inputs : List String) := (start d inputs).toOption

-- Every printed parameter is a typed tree, including those recovered
-- from earlier answers. Keep the particular proof selected on overlap.
theorem issued {d : Checked} {inputs text} (ok : issue d inputs = some text) :
    ∃ ts : List (Tree d.sig), ∃ y : Tree d.sig, ∃ t,
      (ts.map encode).map render = inputs ∧
      Grounded d d.group.root (row d ts) (quoteTree d y) t ∧
      text = statement d (ts.map encode) (encode y) t := by
  simp only [issue,option_ok,start,bind_ok,require_ok,print_ok] at ok
  obtain ⟨args,ready,w,result,answer,output,rfl⟩ := ok
  simp [prepare,guard,Option.bind_eq_some_iff,-List.map_map] at ready
  obtain ⟨_,ts,_,requested,rfl⟩ := ready
  have deriv : Trace d d.group.root (row d ts) w.value w.proof := produced result
  obtain ⟨value,grounded⟩ := deriv.typed (given d ts)
  obtain ⟨y,eq,term⟩ := object value
  rw [eq] at grounded
  cases Option.some.inj (output.symm.trans term)
  exact ⟨ts,y,w.proof,requested,grounded,rfl⟩

def attempt (src : String) (inputs : List String) : Attempt String := do
  let d ← require (check src)
  start d inputs

def certificate (src : String) (inputs : List String) := (attempt src inputs).toOption

theorem certified {src inputs text} (ok : certificate src inputs = some text) :
    ∃ d, check src = some d ∧ ∃ ts : List (Tree d.sig), ∃ y : Tree d.sig, ∃ t,
      (ts.map encode).map render = inputs ∧
      Grounded d d.group.root (row d ts) (quoteTree d y) t ∧
      Group.Derives d.group d.group.root (row d ts) (quoteTree d y) ∧
      text = statement d (ts.map encode) (encode y) t := by
  simp only [certificate,option_ok,attempt,bind_ok,require_ok] at ok
  obtain ⟨d,checked,ok⟩ := ok
  obtain ⟨ts,y,t,requested,grounded,result⟩ := issued (d:=d) (inputs:=inputs) (option_ok.mpr ok)
  exact ⟨d,checked,ts,y,t,requested,grounded,grounded.scheduled,result⟩

#print axioms produced
#print axioms issued
#print axioms certified
end No.Coverage.Schedule.Fold
