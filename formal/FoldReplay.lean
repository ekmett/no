import FoldGround

/- Execute a checked free-sort schedule. Instantiate calls left to right,
   then fill each parameter at its original level from the final substitution.
   A premise contributes its own proof, even if two answers coincide. -/
namespace No.Coverage.Schedule.Fold
open RuleTree (Tree Term Spine encode)
open RuleTree.Replay (inputTree render)

-- The same schedule interpreter serves both free trees and typed
-- constructor telescopes. Only printing an object uses the signature.
structure Program where
  group : Group
  names : List String
  emit : P → Option Term

def Program.parameter (d : Program) : Parameter := fun _ _ s i t => d.emit (s i) = some t

structure Witness where
  value : P
  proof : Term
  left : Nat

private structure Frame where
  sub : Sub
  args : Spine
  left : Nat

-- Charge expanded syntax, including repeated uses of shared subtrees,
-- before encoding it. An unresolved parameter cannot pay for an input.
private def charge (ns : List String) : P → Nat → Nat → Option Nat
  | .symbol i,_+1,n => do
    let name ← ns[i/2]?
    let cost := name.utf8ByteSize + 3
    guard (cost ≤ n)
    return n-cost
  | .app f x,h+1,n => do
    guard (3 ≤ n)
    let k ← charge ns f h (n-3)
    charge ns x h k
  | _,_,_ => none

private def pay (ns : List String) : Row → Nat → Option Nat
  | [],n => some n
  | x :: xs,n => do
    let k ← charge ns x 256 n
    pay ns xs k

-- Matching a returned pattern may bind a previously unknown parameter.
-- Earlier assignments remain fixed, including repeated pattern variables.
private def extend (s u : Sub) : Sub := fun i =>
  match s i with
  | .var _ => u i
  | known => known

private abbrev Recur := String → Row → Nat → Option Witness

private def fill (d : Program) (recur : Recur) :
    List Slot → Nat → Sub → Nat → Option Frame
  | [],_,s,n => some ⟨s,[],n⟩
  | .param hidden :: rest,i,s,n => do
    let a ← fill d recur rest (i+1) s n
    let left ← charge d.names (a.sub i) 256 a.left
    let t ← d.emit (a.sub i)
    return ⟨a.sub,(hidden,t)::a.args,left⟩
  | .premise family xs y :: rest,i,s,n => do
    let w ← recur family (request s xs) n
    let args ← fit [w.value] [y]
    let u := extend s (assignment args)
    guard (act u y = w.value)
    let a ← fill d recur rest (i+1) u w.left
    return ⟨a.sub,(false,w.proof)::a.args,a.left⟩

-- Clause choice follows declaration order. Depth limits pending calls
-- and their open telescope slots. Siblings share one expansion budget.
private def derive (d : Program) : Nat → Nat → Recur
  | 0,_,_,_,_ => none
  | depth+1,slots,f,xs,n => do
    let q ← d.group.members.find? (·.family == f)
    let n ← pay d.names xs n
    let (r,args) ← q.clauses.findSome? fun r => (fit xs r.inputs).map (r,·)
    let cost := r.name.utf8ByteSize + 3 * (r.slots.length + 1)
    guard (cost ≤ n ∧ r.slots.length ≤ slots)
    let a ← fill d (derive d depth (slots-r.slots.length)) r.slots 0 (assignment args) (n-cost)
    let value := act a.sub r.result
    let left ← charge d.names value 256 a.left
    return ⟨value,.app r.name a.args,left⟩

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

private theorem charged {ns x h n k} (ok : charge ns x h n = some k) : Closed x := by
  induction x generalizing h n k with
  | var => cases h <;> contradiction
  | symbol => rfl
  | app f x l r =>
    cases h with
    | zero => contradiction
    | succ h =>
      simp [charge,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,paid,rest⟩ := ok
      exact List.append_eq_nil_iff.mpr ⟨l paid,r rest⟩

private theorem paid {ns xs n k} (ok : pay ns xs n = some k) :
    ∀ x ∈ xs, Closed x := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨_,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    exact List.forall_mem_cons.mpr ⟨charged head,ih tail⟩

private def Fits (d : Program) (q : OrderedPlan) (r : Clause) (s : Sub)
    (start : Nat) (slots : List Slot) (args : Spine) :=
  args.length = slots.length ∧ ∀ i b, slots[i]? = some b →
    ∃ a, args[i]? = some a ∧ Placed d.group d.parameter q r s (start+i) b a

private theorem Fits.cons {d : Program} {q r s start slots args b a}
    (head : Placed d.group d.parameter q r s start b a)
    (tail : Fits d q r s (start+1) slots args) :
    Fits d q r s start (b::slots) (a::args) := by
  refine ⟨by simp [tail.1],?_⟩
  intro i x hit
  cases i with
  | zero => have := Option.some.inj hit; subst x; exact ⟨a,rfl,head⟩
  | succ i =>
    have eq : start + i.succ = start + 1 + i := by omega
    rw [eq]
    exact tail.2 i x hit

private def Sound (d : Program) (recur : Recur) :=
  ∀ f xs n w, recur f xs n = some w →
    (∀ x ∈ xs, Closed x) ∧ Closed w.value ∧ Derivation d.group d.parameter f xs w.value w.proof

private theorem filled (q : OrderedPlan) (r : Clause) {d recur slots i s n a}
    (ih : Sound d recur) (ok : fill d recur slots i s n = some a) :
    Keeps s a.sub ∧ Fits d q r a.sub i slots a.args := by
  induction slots generalizing i s n a with
  | nil => cases ok; exact ⟨fun _ _ => rfl,rfl,by simp⟩
  | cons b slots tail =>
    cases b with
    | param h =>
      simp [fill,Option.bind_eq_some_iff] at ok
      obtain ⟨frame,more,_,_,_,given,rfl⟩ := ok
      obtain ⟨keeps,rest⟩ := tail more
      exact ⟨keeps,Fits.cons ⟨rfl,given⟩ rest⟩
    | premise f xs y =>
      simp [fill,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨w,step,args,_,eq,frame,more,rfl⟩ := ok
      obtain ⟨closedX,closedY,proof⟩ := ih _ _ _ _ step
      obtain ⟨later,rest⟩ := tail more
      have keeps := (extended _ _).trans later
      rw [←eq] at closedY
      refine ⟨keeps,Fits.cons ⟨rfl,?_⟩ rest⟩
      change Derivation d.group d.parameter f (request frame.sub xs) (act frame.sub y) w.proof
      rw [keeps.row xs closedX,later.term y closedY,eq]
      exact proof

private theorem sound (d : Program) (depth slots : Nat) : Sound d (derive d depth slots) := by
  induction depth generalizing slots with
  | zero => intro _ _ _ _ ok; contradiction
  | succ depth ih =>
    intro f xs n w ok
    simp [derive,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨q,found,k,payment,r,args,choice,_,a,done,_,out,rfl⟩ := ok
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
    refine Derivation.fromSlots (List.mem_of_find?_eq_some found) owner len ?_
    intro i b slot
    simpa using placed i b slot

-- Charge the root label and certificate delimiters separately from the
-- clauses. Reserve a space before the answer and room for a space and
-- braces around every input.
def produce (d : Program) (xs : Row) : Option Witness := do
  let overhead := d.group.root.utf8ByteSize + "%check  : ( ).".utf8ByteSize + 3 * xs.length
  guard (overhead ≤ 262144)
  derive d 256 2048 d.group.root xs (262144-overhead)

theorem produced {d : Program} {xs w} (ok : produce d xs = some w) :
    Derivation d.group d.parameter d.group.root xs w.value w.proof := by
  simp [produce,guard,Option.bind_eq_some_iff] at ok
  exact (sound d 256 2048 d.group.root xs _ w ok.2).2.2

private def Checked.program (d : Checked) : Program := ⟨d.group,d.names,emit d.names⟩

def proofText (family : String) (args : Spine) (answer proof : Term) : String :=
  let goal := Term.app family (args ++ [(false,answer)])
  "%check " ++ render proof ++ " : " ++ render goal ++ "."

def statement (d : Checked) (args : List Term) (answer proof : Term) : String :=
  proofText d.group.root (args.map fun t => (false,t)) answer proof

def issue (d : Checked) (inputs : List String) : Option String := do
  guard (inputs.length ≤ 16)
  let ts ← inputs.mapM (inputTree d.sig)
  let args := ts.map encode
  guard (args.map render = inputs)
  let w ← produce d.program (args.map (Ground.quoteTerm d.names))
  let answer ← emit d.names w.value
  return statement d args answer w.proof

-- Every printed parameter is a typed tree, including those recovered
-- from earlier answers. Keep the particular proof selected on overlap.
theorem issued {d : Checked} {inputs text} (ok : issue d inputs = some text) :
    ∃ ts : List (Tree d.sig), ∃ y : Tree d.sig, ∃ t,
      (ts.map encode).map render = inputs ∧
      Grounded d d.group.root (row d ts) (quoteTree d y) t ∧
      text = statement d (ts.map encode) (encode y) t := by
  simp [issue,guard,Option.bind_eq_some_iff,-List.map_map] at ok
  obtain ⟨_,ts,_,requested,w,result,answer,output,rfl⟩ := ok
  have deriv : Trace d d.group.root (row d ts) w.value w.proof := produced result
  obtain ⟨value,grounded⟩ := deriv.typed (given d ts)
  obtain ⟨y,eq,term⟩ := object value
  rw [eq] at grounded
  cases Option.some.inj (output.symm.trans term)
  exact ⟨ts,y,w.proof,requested,grounded,rfl⟩

def certificate (src : String) (inputs : List String) : Option String := do
  let d ← check src
  issue d inputs

theorem certified {src inputs text} (ok : certificate src inputs = some text) :
    ∃ d, check src = some d ∧ ∃ ts : List (Tree d.sig), ∃ y : Tree d.sig, ∃ t,
      (ts.map encode).map render = inputs ∧
      Grounded d d.group.root (row d ts) (quoteTree d y) t ∧
      Group.Derives d.group d.group.root (row d ts) (quoteTree d y) ∧
      text = statement d (ts.map encode) (encode y) t := by
  simp [certificate,Option.bind_eq_some_iff] at ok
  obtain ⟨d,checked,ok⟩ := ok
  obtain ⟨ts,y,t,requested,grounded,result⟩ := issued ok
  exact ⟨d,checked,ts,y,t,requested,grounded,grounded.scheduled,result⟩

#print axioms produced
#print axioms issued
#print axioms certified
end No.Coverage.Schedule.Fold
