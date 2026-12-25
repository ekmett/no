import ResidualBuilder

/- The comparison phase has one balance across the batch. Planning
   can see counts of supplied arguments. Only a call may read values
   from its own validated, original-wire binding array. -/
namespace No.Separator.Forms.Cases
open WordPool Record AffineView Quotient Projection

abbrev Nodes := Array Node
abbrev Pins := Nat → Option Word

-- Read a contiguous class, stopping before the next root. The same
-- loop reads presence during planning and actual words during replay.
private def find {α : Type} (nodes : Nodes) (root : Nat) (read : Nat → Option α) :
    Nat → Nat → Nat → Attempt (Option (Node × α))
  | 0,_,n => .error n
  | fuel+1,j,n =>
    match nodes[j]? with
    | none => .ok (none,n)
    | some x =>
      debit n 1 fun left =>
      if x.label.root ≠ root then .ok (none,left) else
      match read x.wire with
      | some value => .ok (some (x,value),left)
      | none => find nodes root read fuel (j+1) left

private theorem find_ok {α : Type} (nodes : Nodes) (root : Nat) (read : Nat → Option α)
    (fuel j n : Nat) :
    Paid n (find nodes root read fuel j n) (fun out => ∀ x a, out = some (x,a) →
      ∃ k : Nat, nodes[k]? = some x ∧ x.label.root = root ∧ read x.wire = some a) := by
  induction fuel generalizing j n with
  | zero => exact declined ..
  | succ fuel ih =>
    rw [find]
    split
    · exact delivered _ (by simp)
    · next x slot =>
      apply debit_ok
      intro left _
      split
      · exact delivered _ (by simp)
      · next same =>
        split
        · next a hit =>
          apply delivered
          rintro _ _ eq
          cases eq
          exact ⟨j,slot,by omega,hit⟩
        · exact ih ..

def dense (nodes : Nodes) (v : Values) (j : Nat) :=
  (nodes[j]?.map fun x => signed v x.wire).getD 0

private def nominate (c : Cache) (counts : Nat → Nat) (i n : Nat) : Attempt Bool :=
  match c.get i with
  | none => .error n
  | some _ =>
    chain (find c.nodes i (fun k => if counts k > 0 then some () else none)
      (n+1) (c.index i) n) fun result left => .ok (result.isSome,left)

def policy (c : Cache) (counts : Nat → Nat) (cases : Nat) (reserve : Nat → Bool) :
    Policy := ⟨cases,reserve,c.index,nominate c counts⟩

variable {c : Cache} {counts : Nat → Nat} {cases : Nat} {reserve : Nat → Bool}

theorem funded (c : Cache) (counts : Nat → Nat) (cases : Nat) (reserve : Nat → Bool) :
    (policy c counts cases reserve).Paid := by
  intro i n
  have ok : Paid n (nominate c counts i n) (fun _ => True) := by
    rw [nominate]
    split
    · exact declined ..
    · exact (find_ok ..).thenDo (fun _ _ _ _ => delivered _ trivial)
  exact ok.limit

theorem routed (v : Values) :
    (policy c counts cases reserve).Routes (signed v) (dense c.nodes v) := by
  intro i n left hit
  change nominate c counts i n = _ at hit
  unfold nominate at hit
  split at hit
  · contradiction
  next x got =>
    obtain ⟨slot,same⟩ := Option.filter_eq_some_iff.mp got
    simp [policy,dense,slot,beq_iff_eq.mp same]

structure Current where
  pool : Store
  pins : Pins

-- The pool may have changed since planning. Every successful label
-- is interpreted against the original assignment and this call's pins.
def Matches (call : Current) (v : Values) :=
  (∃ h, History h call.pool) ∧
  ∀ i w, call.pins i = some w → Centered.Live call.pool w (signed v i)

def Labels (nodes : Nodes) (g : Input) :=
  ∀ {j : Nat} {x}, nodes[j]? = some x → Tracks g x.wire x.label.root x.label.view

def pin (nodes : Nodes) (call : Current) (j n : Nat) : Attempt Int :=
  match nodes[j]? with
  | none => .error n
  | some root =>
    chain (find nodes root.wire call.pins (n+1) j n) fun result left =>
      match result with
      | none => .error left
      | some (x,w) =>
        debit left 1 fun rest =>
        chain (integer call.pool w rest) fun value last =>
          let y := x.label.view.inverse.eval value
          if fits y then .ok (y,last) else .error last

variable {nodes : Nodes} {g : Input} {n j : Nat} {call : Current}

theorem pin_ok (labels : Labels nodes g) :
    Paid n (pin nodes call j n) (fun y => ∀ {h v}, Valid h g v → Matches call v →
      y = dense nodes v j) := by
  rw [pin]
  split
  · exact declined ..
  · next root slot =>
    refine (find_ok ..).thenDo ?_
    intro result found left _
    split
    · exact declined ..
    · next x w =>
      obtain ⟨_,idx,same,read⟩ := found _ _ rfl
      apply debit_ok
      intro rest _
      have got : Paid rest (integer call.pool w rest)
          (fun z => ∃ u, integer call.pool w rest = .ok (z,u)) :=
        ⟨integer_le ..,fun eq => ⟨_,eq⟩⟩
      refine got.thenDo ?_
      rintro value ⟨_,exactValue⟩ last _
      dsimp only
      split
      · apply delivered
        rintro h v ok ⟨⟨_,live⟩,bound⟩
        rw [integer_ok live (bound _ _ read) exactValue]
        have link := labels idx ok
        rw [same] at link
        simpa [dense,slot] using (View.inv_eq _ _ _).mpr link
      · exact declined ..

private def accumulate (nodes : Nodes) (call : Current) :
    List (Nat × Int) → Int → Nat → Attempt Int
  | [],sum,n => .ok (sum,n)
  | (i,k)::xs,sum,n =>
    chain (pin nodes call i n) fun z left =>
      if fits (k*z) ∧ fits (sum+k*z) then accumulate nodes call xs (sum+k*z) left
      else .error left

private theorem accumulate_ok (labels : Labels nodes g) (terms : List (Nat × Int))
    (sum : Int) (n : Nat) :
    Paid n (accumulate nodes call terms sum n)
      (fun out => ∀ {h v}, Valid h g v → Matches call v →
        out = sum + sumTerms terms (dense nodes v)) := by
  induction terms generalizing sum n with
  | nil => exact delivered _ (fun _ _ => by simp [sumTerms])
  | cons item xs ih =>
    obtain ⟨i,k⟩ := item
    rw [accumulate]
    refine (pin_ok labels).thenDo ?_
    intro z exactValue left _
    split
    · apply (ih _ _).relax (Nat.le_refl _)
      intro out kept h v ok matched
      rw [kept ok matched,exactValue ok matched,sumTerms_cons,Int.add_assoc]
    · exact declined ..

def rejects (nodes : Nodes) (call : Current) (d : Condition) (n : Nat) : Attempt Bool :=
  debit n (1+3*d.terms.length) fun left =>
    chain (accumulate nodes call d.terms d.offset left) fun sum rest =>
      .ok (decide (¬ d.divisor ∣ sum),rest)

theorem rejects_ok (labels : Labels nodes g) {d : Condition} :
    Paid n (rejects nodes call d n) (fun bad => ∀ {h v}, Valid h g v → Matches call v →
      d.holds (dense nodes v) → bad ≠ true) := by
  apply debit_ok
  intro left _
  refine (accumulate_ok labels ..).thenDo ?_
  intro sum exactValue rest _
  apply delivered
  intro h v ok matched holds
  rw [exactValue ok matched]
  simp [show d.divisor ∣ d.offset + sumTerms d.terms (dense nodes v) from holds]

-- Only the dense nodes, integer condition and remaining allowances
-- survive planning. An unsuccessful read spends a call too.
inductive Filter where
  | direct
  | empty
  | pending (nodes : Nodes) (d : Condition) (credit calls : Nat)

def Filter.credit : Filter → Nat
  | .pending _ _ n _ => n
  | _ => 0

def Filter.calls : Filter → Nat
  | .pending _ _ _ m => m
  | _ => 0

def Safe (g : Input) : Filter → Prop
  | .direct => True
  | .empty => ∀ {h v}, ¬Valid h g v
  | .pending ns d _ _ => Labels ns g ∧
      ∀ {h v}, Valid h g v → d.holds (dense ns v)

structure Step where
  filter : Filter
  rejected : Bool
  spent : Nat
  attempts : Nat

def applyCase (call : Current) : Filter → Step
  | .direct => ⟨.direct,false,0,0⟩
  | .empty => ⟨.empty,true,0,0⟩
  | .pending ns d n 0 => ⟨.pending ns d n 0,false,0,0⟩
  | .pending ns d n (m+1) =>
    let result := rejects ns call d n
    let left := balance result
    ⟨.pending ns d left m,result.toOption.any Prod.fst,n-left,1⟩

def Preserved (g : Input) (call : Current) (rejected : Bool) :=
  ∀ {h v}, Valid h g v → Matches call v → rejected ≠ true

theorem step_ok {f : Filter} (safe : Safe g f) (call : Current) :
    let step := applyCase call f
    Safe g step.filter ∧ Preserved g call step.rejected ∧
      step.spent + step.filter.credit = f.credit ∧
      step.attempts + step.filter.calls = f.calls := by
  cases f with
  | direct => exact ⟨safe,fun _ _ => Bool.false_ne_true,rfl,rfl⟩
  | empty => exact ⟨safe,fun ok _ => (safe ok).elim,rfl,rfl⟩
  | pending ns d n calls =>
    cases calls with
    | zero => exact ⟨safe,fun _ _ => Bool.false_ne_true,by simp [applyCase,Filter.credit],rfl⟩
    | succ m =>
      have checked := rejects_ok (n:=n) (d:=d) (call:=call) safe.1
      refine ⟨safe,?_,?_,by simp [applyCase,Filter.calls,Nat.add_comm]⟩
      · intro h v ok matched
        simp only [applyCase]
        cases hit : rejects ns call d n with
        | error => exact Bool.false_ne_true
        | ok result =>
          obtain ⟨bad,left⟩ := result
          exact checked.done hit ok matched (safe.2 ok)
      · exact Nat.sub_add_cancel checked.limit

structure Replay where
  final : Filter
  answers : List Bool
  spent : Nat
  attempts : Nat

def replay : List Current → Filter → Replay
  | [],f => ⟨f,[],0,0⟩
  | c::cs,f =>
    let step := applyCase c f
    let tail := replay cs step.filter
    ⟨tail.final,step.rejected::tail.answers,step.spent+tail.spent,step.attempts+tail.attempts⟩

def AllSafe (g : Input) : List Current → List Bool → Prop
  | [],[] => True
  | c::cs,b::bs => Preserved g c b ∧ AllSafe g cs bs
  | _,_ => False

theorem replay_ok {f : Filter} (safe : Safe g f) (calls : List Current) :
    let out := replay calls f
    AllSafe g calls out.answers ∧
      out.spent + out.final.credit = f.credit ∧
      out.attempts + out.final.calls = f.calls := by
  induction calls generalizing f with
  | nil => exact ⟨True.intro,Nat.zero_add _,Nat.zero_add _⟩
  | cons c cs ih =>
    obtain ⟨next,ok,ticks,slots⟩ := step_ok safe c
    obtain ⟨tail,cost,count⟩ := ih next
    simp only [replay]
    exact ⟨⟨ok,tail⟩,by rw [Nat.add_assoc,cost,ticks],by rw [Nat.add_assoc,count,slots]⟩

structure Plan where
  filter : Filter
  expansion : Credit
  support : Nat
  compared : Nat

def retain (nodes : Nodes) (calls : Nat) : Attempt Decision → Filter
  | .error _ | .ok (.direct,_) => .direct
  | .ok (.empty,_) => .empty
  | .ok (.cases d,left) => .pending nodes d left calls

def prepare (counts : Nat → Nat) (cases : Nat) (reserve : Nat → Bool)
    (exp : Outcome (Rows × Cache)) : Plan :=
  match exp.answer with
  | none => ⟨.direct,exp.credit,0,0⟩
  | some (rows,c) =>
    let width := rows.columns.length
    let budget := min (16*(width+2)) exp.credit.remaining
    let result := Projection.check (policy c counts cases reserve) (bounds c) rows budget
    ⟨retain c.nodes cases result,exp.credit,width,budget - balance result⟩

structure ValidPlan (g : Input) (budget cases : Nat) (plan : Plan) : Prop where
  expansion : Funded budget plan.expansion
  safe : Safe g plan.filter
  global : plan.compared + plan.filter.credit ≤ plan.expansion.remaining
  localCap : plan.compared + plan.filter.credit ≤ 16*(plan.support+2)
  calls : plan.filter.calls ≤ cases

theorem prepare_ok {b : InputBounds} {adj : Incident} {exp : Outcome (Rows × Cache)}
    (valid : Checked n exp (Observed g (walk g b adj))) (counts : Nat → Nat) (cases : Nat)
    (reserve : Nat → Bool) : ValidPlan g n cases (prepare counts cases reserve exp) := by
  rw [prepare]
  cases hit : exp.answer with
  | none => exact ⟨valid.cost,True.intro,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | some out =>
    obtain ⟨rows,c⟩ := out
    obtain ⟨ready,_,holds⟩ := valid.success hit
    change Ready g c at ready
    let budget := min (16*(rows.columns.length+2)) exp.credit.remaining
    have ok := check_ok (funded c counts cases reserve) (bounds c) rows budget
    have limited := ok.limit
    change balance _ ≤ min _ _ at limited
    dsimp only
    cases result : Projection.check (policy c counts cases reserve) (bounds c) rows
        (min (16*(rows.columns.length+2)) exp.credit.remaining) with
    | error left =>
      refine ⟨valid.cost,True.intro,?_,?_,Nat.zero_le _⟩ <;>
        simp only [retain,Filter.credit] <;> omega
    | ok pair =>
      obtain ⟨d,left⟩ := pair
      have accept {h v} (witness : Valid h g v) : Acceptable (dense c.nodes v) d :=
        ok.done result (signed v) (dense c.nodes v) (routed v)
          (fun _ {_ _} found => bounds_ok ready witness _ _ found) (holds witness)
      unfold budget at limited
      rw [result] at limited
      simp only [balance] at limited
      cases d with
      | direct =>
        refine ⟨valid.cost,True.intro,?_,?_,Nat.zero_le _⟩ <;>
          simp only [retain,Filter.credit,balance] <;> omega
      | empty =>
        refine ⟨valid.cost,fun ok => accept ok,?_,?_,Nat.zero_le _⟩ <;>
          simp only [retain,Filter.credit,balance] <;> omega
      | cases d =>
        refine ⟨valid.cost,⟨fun slot => (ready slot).1.1,fun w => accept w⟩,
          ?_,?_,Nat.le_refl _⟩ <;> simp only [retain,Filter.credit,balance] <;> omega

structure Request where
  trial : Candidate
  counts : Nat → Nat
  cases : Nat
  reserve : Nat → Bool

def plan (s : Builder.State) (b : InputBounds) (dfs : Nat → Nat) (request : Request) :=
  let t := request.trial
  prepare request.counts request.cases request.reserve
    (expand s.input (walk s.input b (Builder.readers s)) (initial dfs)
      t.first t.last (16*t.chargedVertices))

variable {s : Builder.State} {pool : Store} {grow : Reserve} {edits : List Builder.Edit}
  {b : InputBounds}

-- Successful construction derives the writer order. This permits
-- arbitrary batches, including a changed, shorter or longer pin list.
theorem batch_ok (lowered : Builder.lower pool grow edits = some s)
    (cover : Quotient.Covers s.input b) (dfs : Nat → Nat) (request : Request)
    (calls : List Current) :
    let p := plan s b dfs request
    let out := replay calls p.filter
    AllSafe s.input calls out.answers ∧ out.attempts ≤ request.cases ∧
      p.compared + out.spent ≤ 16*(p.support+2) ∧
      p.expansion.rowWork + p.expansion.unitWork + p.compared + out.spent ≤
        16*request.trial.chargedVertices := by
  have check : ValidPlan s.input (16*request.trial.chargedVertices) request.cases
      (plan s b dfs request) :=
    prepare_ok (expand_ok (Builder.ordered lowered) (reliable cover) (initial_ready _ _) ..) _ _ _
  obtain ⟨safe,cost,count⟩ := replay_ok check.safe calls
  have bill := check.expansion.global
  have bound := check.global
  have cap := check.localCap
  have attempts := check.calls
  dsimp only
  exact ⟨safe,by omega,by omega,by omega⟩


-- Use the same reflected H/D class and two unbounded multipliers as
-- shared_residues_follow_live_pins_without_operand_bounds. In original
-- coordinates X+Y+6A=8 and X+Y+6U+H=11 require H=3 modulo six.
private def w (k : UInt64) : Word := [k,0,0,0]

private def exampleEdits : List Builder.Edit :=
  (List.range 8).map (Builder.Edit.localWire 0) ++ [
    .literal (w 0), .literal (w 12), .guard (.between 8 9 0), .guard (.between 8 9 1),
    .literal (w 2), .literal (w 3), .guard (.between 10 11 6),
    .define 0 13 false .sub (.num (w 6)) (.var 6), .guard (.equal 7 13),
    .define 0 15 false .add (.num (w 1)) (.var 0), .guard (.equal 4 15),
    .define 0 16 false .sub (.num (w 12)) (.var 1), .guard (.equal 5 16),
    .define 0 17 false .mul (.num (w 6)) (.var 2),
    .define 0 18 false .add (.var 0) (.var 17),
    .define 0 20 false .sub (.num (w 8)) (.var 1), .guard (.equal 18 20),
    .define 0 21 false .mul (.num (w 6)) (.var 3),
    .define 0 22 false .add (.var 4) (.var 21),
    .define 0 23 false .sub (.var 5) (.var 6), .guard (.equal 22 23)]

private def examplePlan (reserve : Nat → Bool) (cases : Nat) : Option Plan := do
  let s ← Builder.lower .empty (fun n => some (max 4 (2*n))) exampleEdits
  let b : InputBounds := fun i => match s.input.source i with
    | .literal a => some (a,a)
    | _ => match i with
      | 0 | 1 => some (w 0,w 12)
      | 6 => some (w 2,w 3)
      | _ => none
  return plan s b (fun _ => 0)
    ⟨⟨12,16,34⟩,fun i => if i = 6 then 2 else if i = 7 then 1 else 0,cases,reserve⟩

private def bind (i : Nat) (x : UInt64) : Current :=
  ⟨.empty,fun j => if i = j then some (w x) else none⟩


#guard Id.run do
  let some p := examplePlan (fun _ => true) 3 | return false
  let .pending nodes condition _ _ := p.filter | return false
  let calls := [bind 7 4,bind 6 3,bind 6 2,bind 7 4]
  let out := replay calls p.filter
  let missing := replay [⟨.empty,fun _ => none⟩,bind 6 2] p.filter
  let short := replay calls (.pending nodes condition 1 3)
  let some refused := examplePlan (fun _ => false) 3 | return false
  let some unpinned := examplePlan (fun _ => true) 0 | return false
  return out.answers == [true,false,true,false] && out.attempts == 3 &&
    missing.answers == [false,true] && missing.attempts == 2 &&
    short.answers == [false,false,false,false] && short.spent == 1 &&
    refused.filter.calls == 0 && unpinned.filter.calls == 0

-- No remaining multiple means exact equality. Overflow while
-- substituting a valid wire is a refusal, never a contradiction.
#guard Id.run do
  let ns : Nodes := #[⟨0,⟨0,View.identity⟩,none⟩]
  let exactSum : Condition := ⟨3,0,[(0,-1)]⟩
  let large : Condition := ⟨0,0,[(0,2^126)]⟩
  let live := replay [bind 0 3,bind 0 2] (.pending ns exactSum 24 2)
  let overflow := applyCase (bind 0 2) (.pending ns large 24 1)
  return live.answers == [false,true] && !overflow.rejected && overflow.attempts == 1

#print axioms batch_ok
#print axioms step_ok
#print axioms replay_ok

end No.Separator.Forms.Cases
