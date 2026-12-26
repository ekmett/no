import GoldCRTReader
import SourceText

/- Transparent natural queries. The empty list is a placeholder for
   SourceText's record field. Verification never fills the private slots. -/
namespace No.GoldRelation
open GoldProtocol (Mode)
open SourceText (Problem)

def check (source planText : String) : Bool :=
  match SourceText.namedProblemWith source planText [] with
  | some (d,[],[]) => Source.certified d.query d.plan d.formula
  | _ => false

def verify (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (source planText : String) (proof : Encoding.Bytes) : Bool :=
  check source planText && GoldCRTReader.verify hash fuel m planText proof

structure Agrees (source planText : String) (d : Problem) : Prop where
  read : SourceText.problemWith source planText [] = some d
  certified : Source.certified d.query d.plan d.formula = true

variable {source planText : String} {d : Problem} {hash : NativeFri.Suite}
  {fuel : Nat} {m : Mode} {proof : Encoding.Bytes}

-- The slots include the original literal and alias layout. Check every
-- argument even if the family body does not use that parameter.
theorem Agrees.shape (a : Agrees source planText d) :
    TextRecord.decodePlan planText = some d.plan ∧
    (∃ slots, SourceText.parse source = some (d.name,d.query,slots,d.hidden) ∧
      d.plan.slots.take slots.length = slots) ∧
    (∀ arg ∈ d.query.args, SourceText.annotate d.plan arg ≠ none) ∧
    SourceText.resolve d.plan (Source.target d.query) = some d.formula ∧
    d.query.body.fits d.query.args.length ∧
    Source.target d.query = Source.proposition d.formula ∧
    Scalar.scope d.plan.slots d.formula ∧ Scalar.Covers d.plan d.formula := by
  obtain ⟨read,cert⟩ := a
  simp [SourceText.problemWith,guard,Option.bind_eq_some_iff] at read
  obtain ⟨name,q,slots,hidden,src,p,plan,pre,args,f,resolve,rfl⟩ := read
  simp only [Source.certified,Bool.and_eq_true,decide_eq_true_eq,Scalar.validate_iff] at cert
  exact ⟨plan,⟨slots,src,pre⟩,args,resolve,cert.1.1,cert.1.2,cert.2⟩

-- A successfully parsed mark requires public specialization, even
-- when the plan would certify the underlying existential formula.
def Marked (source : String) : Prop :=
  ∃ name q slots hidden marks names,
    SourceText.parseNamed source = some (name,q,slots,hidden,marks,names) ∧
      (marks ≠ [] ∨ names ≠ [])

theorem check_iff :
    check source planText = true ↔ (∃ d, Agrees source planText d) ∧ ¬Marked source := by
  constructor
  · unfold check
    cases hit : SourceText.namedProblemWith source planText [] with
    | none => simp
    | some pair =>
      obtain ⟨d,marks,names⟩ := pair
      cases marks
      · cases names with
        | nil =>
          obtain ⟨read,slots,parsed⟩ := SourceText.namedProblemWith_parse.mp hit
          intro yes
          refine ⟨⟨d,read,yes⟩,?_⟩
          rintro ⟨_,_,_,_,_,_,other,nonempty⟩
          cases Option.some.inj (parsed.symm.trans other)
          simp at nonempty
        | cons => simp
      · simp
  · rintro ⟨⟨d,a⟩,bare⟩
    obtain ⟨slots,read,_⟩ := a.shape.2.1
    obtain ⟨marks,names,found⟩ := SourceText.parseNamed_iff.mp read
    have empty : marks = [] ∧ names = [] :=
      Classical.byContradiction fun h => bare ⟨_,_,_,_,_,_,found,by grind⟩
    obtain ⟨rfl,rfl⟩ := empty
    have hit := SourceText.namedProblemWith_parse.mpr ⟨a.read,slots,found⟩
    rw [check,hit]
    exact a.certified

theorem unchanged (bare : ¬Marked source) :
    check source planText = (match SourceText.problemWith source planText [] with
      | none => false
      | some d => Source.certified d.query d.plan d.formula) := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff,and_iff_left bare]
  constructor
  · rintro ⟨d,a⟩
    rw [a.read]
    exact a.certified
  · split
    · simp
    next d h => exact fun cert => ⟨d,h,cert⟩

theorem verify_iff :
    verify hash fuel m source planText proof = true ↔
      ((∃ d, Agrees source planText d) ∧ ¬Marked source) ∧
      GoldCRTReader.verify hash fuel m planText proof = true := by
  rw [verify,Bool.and_eq_true,check_iff]

theorem Agrees.verify_eq (a : Agrees source planText d) (bare : ¬Marked source) :
    verify hash fuel m source planText proof = GoldCRTReader.verify hash fuel m planText proof := by
  rw [verify,check_iff.mpr ⟨⟨d,a⟩,bare⟩,Bool.true_and]

theorem marked (hit : Marked source) :
    verify hash fuel m source planText proof = false :=
  Bool.eq_false_iff.mpr fun pass => (verify_iff.mp pass).1.2 hit

-- One bounded tuple supplies the public literals, shared variables,
-- intermediate equalities and all substituted query arguments.
def Satisfied (d : Problem) : Prop :=
  ∃ inputs xs, Record.Binds d.plan.slots inputs xs ∧ Record.InRange d.plan xs ∧
    Scalar.intermediates (Record.values xs) d.formula ∧
    ∀ v R, Source.statement d.query (Record.values xs) v R

theorem Agrees.exact (a : Agrees source planText d) :
    Satisfied d ↔ ∃ inputs, Record.check d.plan inputs = true := by
  constructor
  · rintro ⟨inputs,xs,bound,ranges,coherent,stmt⟩
    have ready := Record.prepare_iff.mpr ⟨bound,ranges⟩
    exact ⟨inputs,(Source.exact a.certified ready (fun _ => False) (fun _ _ => False)).mpr
      ⟨coherent,stmt _ _⟩⟩
  · rintro ⟨inputs,yes⟩
    obtain ⟨xs,bound,ranges,_⟩ := Record.check_iff.mp yes
    have ready := Record.prepare_iff.mpr ⟨bound,ranges⟩
    have holds := fun v R => (Source.exact a.certified ready v R).mp yes
    exact ⟨inputs,xs,bound,ranges,(holds (fun _ => False) (fun _ _ => False)).1,
      fun v R => (holds v R).2⟩

-- The same bounded tuple grounds the source body and the decision
-- judgment. The verifier neither selects nor reveals a tuple.
theorem Agrees.ground (a : Agrees source planText d) (sat : Satisfied d) :
    ∃ inputs xs, Record.prepare d.plan inputs = some xs ∧
      Scalar.intermediates (Record.values xs) d.formula ∧
      (∀ v R, Index.holds v R (Record.values (Source.answer d.query xs)) d.query.body) ∧
      Quantitative.closed (Scalar.claim (Record.values xs) d.formula) .decide = true ∧
      Core.Has [] .decide (Scalar.claim (Record.values xs) d.formula) := by
  obtain ⟨inputs,xs,bound,ranges,coherent,stmt⟩ := sat
  have ready := Record.prepare_iff.mpr ⟨bound,ranges⟩
  have yes := (Source.exact a.certified ready (fun _ => False) (fun _ _ => False)).mpr
    ⟨coherent,stmt _ _⟩
  have closed := ((Certification.checked_iff ready
    (Bool.and_eq_true_iff.mp a.certified).2).mp yes).2
  exact ⟨inputs,xs,ready,coherent,fun v R => by rw [Source.quoted]; exact stmt v R,
    closed,Quantitative.derives closed⟩

-- Literals survive substitution and repeated references share one value.
theorem ports (q : Source.Query) (xs : List Nat) :
    (∀ i n : Nat, q.args[i]? = some (.lit n) → (Source.answer q xs)[i]? = some n) ∧
    (∀ i j : Nat, q.args[i]? = q.args[j]? → (Source.answer q xs)[i]? = (Source.answer q xs)[j]?) := by
  constructor
  · intro i n h
    rw [Source.answer,List.getElem?_map,h]
    rfl
  · intro i j h
    rw [Source.answer,List.getElem?_map,List.getElem?_map,h]

#print axioms ports
#print axioms verify_iff
#print axioms marked
#print axioms unchanged
#print axioms Agrees.verify_eq
#print axioms Agrees.shape
#print axioms Agrees.exact
#print axioms Agrees.ground
end No.GoldRelation
