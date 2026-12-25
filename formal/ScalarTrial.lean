import ClaimElab
import ProofVisit
import QuadraticAdmission

/- The fixed decide reader over the primitive scalar declaration.
   Proof elaboration and checking demand the same normalized target.
   There are no holes or registered projections in this fragment. -/
namespace No.ScalarTrial
open SignedText AnswerPhases ReplayTrace
open QuadraticProduct (Deck)
open WordPool

structure Labels where
  check : Nat
  reduce : Nat
  infer : Nat
  descend : Nat
  term : Nat
  rewrite : Nat

-- The elaborator sees a bare decide with an expected type. No
-- subsequent constraint can mention a metavariable or demand a cast.
def proof (d : Application) (m : Labels) (ambient : Bool) :=
  if ClaimElab.enabled d ambient then
    m.term :: ProofHead.target d.family m.reduce m.rewrite
  else []

private def elaborated (d : Application) (m : Labels) (ambient : Bool) (base : Shape) : Shape :=
  { base with
    proofElab := [⟨0,.fixed⟩]
    sites := fun p i v => if p = .proofElab then proof d m ambient else base.sites p i v }

def Labels.proof (m : Labels) : ProofVisit.Labels := ⟨m.check,m.reduce,m.rewrite⟩

private def empty : Shape := ⟨[],[],[],[],fun _ _ _ => []⟩

private def checks (d : Application) (m : Labels) := ProofVisit.shape d m.proof empty

private def install (d : Application) (m : Labels) (ambient : Bool) (base : Shape) : Shape :=
  ClaimVisit.shape d ⟨m.check,m.reduce,m.infer,m.descend⟩
    (ClaimElab.shape d ⟨m.term,m.reduce⟩ ambient (elaborated d m ambient base))

def shape (d : Application) (m : Labels) (ambient : Bool) :=
  install d m ambient (checks d m)

variable {d : Application} {m : Labels} {ambient : Bool} {p : Program}
  {width source : String} {q : Problem} {c : Deck} {vs : Array Int}
  {h : Hash} {s : Store} {a : LiteralSpine.Arena} {ofNat family : Nat}

-- Both phases enter the same closed target, with one application
-- descent per contraction and substitutions in telescope order.
-- Skipping elaboration leaves the full proof check in place.
theorem entrance {all} (parsed : Application.parse source all = some d)
    (args : Nat → FamilyRewrite.Closed) (vs : Array Int) (m : Labels) (ambient : Bool) :
    ∃ t head, FamilyRewrite.body d.family (fun i => (args i).val) = some t ∧ t.loose = 0 ∧
      ProofHead.normalize d.family args m.reduce m.rewrite = some (t,head) ∧
      proof d m ambient = (if ClaimElab.enabled d ambient then m.term :: head else []) ∧
      ∃ n, ProofVisit.word d vs m.proof = m.check :: head ++ List.replicate n m.reduce := by
  obtain ⟨t,body,closed,entered⟩ :=
    ProofHead.entered (Application.legal parsed).1 args m.reduce m.rewrite
  refine ⟨t,_,body,closed,entered,rfl,?_⟩
  rw [ProofVisit.word]
  exact ⟨_,rfl⟩

-- Compose the complete matching trace, the entrance to decide,
-- the checked body and key extraction in their actual visit order.
private theorem suffix {all} (parsed : Application.parse source all = some d)
    (built : AnswerPhases.compile d (shape d m ambient) = some p)
    (vs : Array Int) :
    let rate := sites (shape d m ambient)
    ∃ work, setup d = some work ∧
      trace rate p.after vs = trace rate (matchFields d ++ work) vs ++
        (proof d m ambient).map (.proofElab,·) ++ trace rate (ProofVisit.code d ++ keyCode d) vs := by
  simp only [AnswerPhases.compile,Option.bind_eq_bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,_,_,prior,seen,body,checked,work,setupOk,endOk⟩ := built
  cases endOk
  have fixed : prior = [⟨.proofElab,0,[]⟩] := Option.some.inj (seen.symm.trans rfl)
  have full : body = ProofVisit.code d := Option.some.inj
    (checked.symm.trans (ProofVisit.prepared parsed m.proof empty))
  refine ⟨work,setupOk,?_⟩
  rw [fixed,full]
  simp only [trace_append,List.append_assoc]
  change _ ++ (_ ++ ((((proof d m ambient ++ []).map (fun t => (Phase.proofElab,t))) ++ []) ++ _)) = _
  simp

theorem ready {all} (parsed : Application.parse source all = some d)
    (m : Labels) (ambient : Bool) :
    ∃ p, AnswerPhases.compile d (shape d m ambient) = some p := by
  obtain ⟨_,_,xs,n,read,_⟩ := Application.parsed parsed
  have done : (checks d m).proofCheck.mapM (resolve (scope d) .proofCheck) =
      some (ProofVisit.code d) := ProofVisit.prepared parsed _ _
  simp [AnswerPhases.compile,shape,install,ClaimVisit.shape,ClaimElab.shape,
    elaborated,ClaimVisit.prepared,setup,read,done,resolve,guard]

-- The four additions to the visit model act on separate phases.
-- In particular, installing the claim costs never changes a proof site.
private theorem proof_last (d : Application) (m : Labels) (ambient : Bool) :
    shape d m ambient = ProofVisit.shape d m.proof (install d m ambient empty) := by
  simp only [shape,install,checks,ClaimVisit.shape,ClaimElab.shape,
    elaborated,ProofVisit.shape,Shape.mk.injEq,true_and]
  funext phase
  cases phase <;> rfl

-- One ordered trace, including slots charged repeatedly and the
-- suffix paid after the fixed decide term has been elaborated.
theorem visits {all} (parsed : Application.parse source all = some d)
    (built : AnswerPhases.compile d (shape d m ambient) = some p) (vs : Array Int) :
    let rate := sites (shape d m ambient)
    ∃ work, setup d = some work ∧
      ComputedReplay.ticks (shape d m ambient) p vs (InputCharge.visits d vs) =
        List.replicate 3 (.parse,0) ++
        (ClaimElab.cost d ⟨m.term,m.reduce⟩ ambient).map (.claimElab,·) ++
        trace rate (ClaimVisit.code d) vs ++
        (InputCharge.visits d vs).map (.inputs,·) ++
        trace rate (matchFields d ++ work) vs ++ (proof d m ambient).map (.proofElab,·) ++
        (ProofVisit.word d vs m.proof).map (.proofCheck,·) ++ trace rate (keyCode d) vs := by
  obtain ⟨work,known,back⟩ := suffix parsed built vs
  have front : trace (sites (shape d m ambient)) p.before vs =
      List.replicate 3 (.parse,0) ++
      (ClaimElab.cost d ⟨m.term,m.reduce⟩ ambient).map (.claimElab,·) ++
      trace (sites (shape d m ambient)) (ClaimVisit.code d) vs :=
    ClaimElab.before (m:=⟨m.term,m.reduce⟩) (ambient:=ambient)
      (labels:=⟨m.check,m.reduce,m.infer,m.descend⟩)
      (base:=elaborated d m ambient (checks d m)) built vs
  have check : trace (sites (shape d m ambient)) (ProofVisit.code d) vs =
      (ProofVisit.word d vs m.proof).map (.proofCheck,·) := by
    rw [proof_last,ProofVisit.charged_word]
  refine ⟨work,known,?_⟩
  dsimp only [ComputedReplay.ticks]
  rw [front,back,trace_append,trace_append,check]
  simp only [← List.append_assoc]

-- Derive the two fuel grants from one trial allowance. The input
-- reader consumes its own digits, and the final key owns its words.
def deliver (h : Hash) (s : Store) (a : LiteralSpine.Arena) (ofNat family : Nat)
    (q : Problem) (m : Labels) (ambient : Bool) (p : Program) (vs : Array Int) (limit : Nat) :=
  let d := q.call
  let model := shape d m ambient
  let total := ReplayBudget.cost d model p vs
  ClaimKey.publish h s a ofNat family d (certificate q vs)
    (limit - ClaimKey.beforeInput model p vs) (limit - (total - ClaimKey.keyCost model d vs))

def Issued (d : Application) (vs : Array Int) (s : Store)
    (result : Option (Store × Option (List AnswerKey.Part))) :=
  ∃ cells, AnswerKey.Typed (d.family.sorts.toList.map (!·)) cells ∧
    cells.map AnswerKey.Cell.value = (d.shown vs).toList ∧
    result = some (s,some (AnswerKey.encode cells))

theorem delivery (input : problem width source = some q)
    (real : q.call.Realizes vs) (live : History h s) (cache : Numeral.Cached s)
    (space : PooledClaim.Capacity s.values.size q.call)
    (registered : a[ofNat]? = some .widening)
    (declared : a[family]? = some (.family q.call.family.name))
    (built : AnswerPhases.compile q.call (shape q.call m ambient) = some p) (limit : Nat) :
    let bill := ReplayBudget.cost q.call (shape q.call m ambient) p vs
    let result := deliver h s a ofNat family q m ambient p vs limit
    (bill < limit ↔ Issued q.call vs s result) ∧
      (limit ≤ bill ↔ result = some (s,none)) := by
  have parsed := (problem_ok input).1
  obtain ⟨owned,returned,outcome⟩ := ClaimKey.published parsed (InputCharge.decoded input real)
    live cache space registered declared built limit
  rw [Application.rejoin] at returned
  rw [ComputedReplay.serialized input real,ComputedReplay.scheduled parsed built real] at outcome
  simp only [deliver,ReplayBudget.cost,returned]
  by_cases enough : (ComputedReplay.ticks (shape q.call m ambient) p vs
      (InputCharge.visits q.call vs)).length < limit
  · rw [meter,if_pos enough] at outcome
    obtain ⟨_,cells,typed,values,rfl⟩ := outcome
    simp only [enough,show ¬limit ≤ _ from Nat.not_le.mpr enough,false_iff,true_iff]
    exact ⟨⟨cells,typed,values,rfl⟩,by simp⟩
  · rw [meter,if_neg enough] at outcome
    change owned = none at outcome
    simp [enough,Nat.le_of_not_gt enough,outcome,Issued]

def measure (d : Application) (c : Deck) (m : Labels) (ambient : Bool) :
    Option (Nat × Nat) := do
  let model := shape d m ambient
  let p ← AnswerPhases.compile d model
  let i ← QuadraticProduct.peakRank d c model p
  return (i,QuadraticProduct.charge d c model p)

-- One attaining source rank witnesses failure for every insufficient
-- budget, including exact exhaustion. No probe order is prescribed.
theorem threshold {maxRows} (input : problem width source = some q)
    (made : QuadraticProduct.generate q.call maxRows = some c)
    (live : History h s) (cache : Numeral.Cached s)
    (space : PooledClaim.Capacity s.values.size q.call)
    (registered : a[ofNat]? = some .widening)
    (declared : a[family]? = some (.family q.call.family.name))
    (m : Labels) (ambient : Bool) :
    ∃ p i cost witness, AnswerPhases.compile q.call (shape q.call m ambient) = some p ∧
      measure q.call c m ambient = some (i,cost) ∧
      QuadraticProduct.issue q.call c i = some witness ∧ q.call.Realizes witness ∧
      ∀ limit, let trial := fun vs => deliver h s a ofNat family q m ambient p vs limit
               (cost < limit ↔ ∀ vs, q.call.Realizes vs → Issued q.call vs s (trial vs)) ∧
                 (limit ≤ cost ↔ trial witness = some (s,none)) := by
  have parsed := (problem_ok input).1
  have ok := QuadraticProduct.generated parsed made
  obtain ⟨p,built⟩ := ready parsed m ambient
  obtain ⟨i,witness,rank,_,issued,real,high,bound⟩ :=
    QuadraticProduct.peak_rank parsed ok (shape q.call m ambient) p
  refine ⟨p,i,QuadraticProduct.charge q.call c (shape q.call m ambient) p,witness,built,?_,issued,real,?_⟩
  · simp [measure,built,rank]
  intro limit
  have each := fun {vs} (valid : q.call.Realizes vs) =>
    delivery input valid live cache space registered declared built limit
  rw [← high]
  exact ⟨⟨fun fits vs valid => (each valid).1.mp (Nat.lt_of_le_of_lt (bound vs valid) fits),
    fun full => (each real).1.mpr (full _ real)⟩,(each real).2⟩

#print axioms entrance
#print axioms ready
#print axioms visits
#print axioms delivery
#print axioms threshold
end No.ScalarTrial
