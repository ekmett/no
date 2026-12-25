import Stlc

/- One-layer input splits generate equations between constructor
   indices. A branch may close by a rigid clash or by exhibiting a
   substitution for a rule, never by instantiating a case variable
   just to fit a rule. -/
namespace No.Coverage

inductive P where
  | var (i : Nat)
  | symbol (id : Nat)
  | app (f x : P)
  deriving DecidableEq

abbrev Sub := Nat → P
abbrev Row := List P
abbrev Equations := List (P × P)

def act (s : Sub) : P → P
  | .var i => s i
  | .symbol id => .symbol id
  | .app f x => .app (act s f) (act s x)

def bind (i : Nat) (p : P) : Sub := fun j => if j = i then p else .var j

def Satisfies (s : Sub) (eqs : Equations) :=
  ∀ e ∈ eqs, act s e.1 = act s e.2

def applyAll (s : Sub) (eqs : Equations) :=
  eqs.map (fun e => (act s e.1,act s e.2))

theorem compose (s t : Sub) (p : P) : act s (act t p) = act (act s ∘ t) p := by
  induction p <;> simp_all [act]

theorem fixed {s : Sub} {i t} (eq : s i = act s t) (p : P) :
    act s (act (bind i t) p) = act s p := by
  rw [compose]
  have same : act s ∘ bind i t = s := by
    funext j
    by_cases h : j = i <;> simp [bind,act,h,eq]
  rw [same]

-- The final substitution is finite. Arguments outside its domain stay
-- rigid. The witness must fit every input column simultaneously.
inductive Certificate where
  | matchRow (index : Nat) (args : List P)
  | clash
  | orient (rest : Certificate)
  | remove (rest : Certificate)
  | solve (rest : Certificate)
  | decompose (rest : Certificate)

def assignment (args : List P) : Sub := fun i => args[i]?.getD (.var i)

def check (rules : List Row) : Certificate → Row → Equations → Bool
  | .matchRow index args, input, _ =>
      rules[index]?.any fun row => decide (row.map (act (assignment args)) = input)
  | .clash, _, (.symbol i,.symbol j)::_ => i != j
  | .clash, _, (.symbol _,.app ..)::_ | .clash, _, (.app ..,.symbol _)::_ => true
  | .orient k, input, (x,y)::es => check rules k input ((y,x)::es)
  | .remove k, input, (x,y)::es => decide (x=y) && check rules k input es
  | .solve k, input, (.var i,p)::es =>
      check rules k (input.map (act (bind i p))) (applyAll (bind i p) es)
  | .decompose k, input, (.app f x,.app g y)::es =>
      check rules k input ((f,g)::(x,y)::es)
  | _,_,_ => false

theorem sound {rules c input eqs s}
    (h : check rules c input eqs = true) (sat : Satisfies s eqs) :
    ∃ row ∈ rules, ∃ t, row.map (act t) = input.map (act s) := by
  induction c generalizing input eqs with
  | matchRow i args =>
    cases hit : rules[i]? with
    | none => simp [check,hit] at h
    | some row =>
      have matchEq : row.map (act (assignment args)) = input := by simpa [check,hit] using h
      refine ⟨row,List.mem_of_getElem? hit,act s ∘ assignment args,?_⟩
      rw [← matchEq,List.map_map]
      simp only [Function.comp_def,compose]
  | clash =>
    rw [check.eq_def] at h
    split at h <;> try contradiction
    · have eq := sat _ (.head _)
      simp [act] at eq
      simp [eq] at h
    all_goals
      have eq := sat _ (.head _)
      simp [act] at eq
  | orient _ ih =>
    rw [check.eq_def] at h
    split at h <;> try contradiction
    · rename_i eq; cases eq
      apply ih h
      simp only [Satisfies,List.forall_mem_cons] at sat ⊢
      exact ⟨sat.1.symm,sat.2⟩
  | remove _ ih =>
    rw [check.eq_def] at h
    split at h <;> try contradiction
    · rename_i eq; cases eq
      exact ih (Bool.and_eq_true_iff.mp h).2 (fun e mem => sat e (.tail _ mem))
  | solve _ ih =>
    rw [check.eq_def] at h
    split at h <;> try contradiction
    · rename_i i p es same; cases same
      have eq : s i = act s p := sat _ (.head _)
      have rest : Satisfies s (applyAll (bind i p) es) := by
        intro e mem
        obtain ⟨old,member,rfl⟩ := List.mem_map.mp mem
        simp only [fixed eq]
        exact sat old (.tail _ member)
      simpa only [List.map_map,Function.comp_def,fixed eq] using ih h rest
  | decompose _ ih =>
    rw [check.eq_def] at h
    split at h <;> try contradiction
    · rename_i eq; cases eq
      apply ih h
      simp only [Satisfies,List.forall_mem_cons,act,P.app.injEq] at sat ⊢
      exact ⟨sat.1.1,sat.1.2,sat.2⟩

-- A first-order projection of the two input heads of pres. The
-- shared source index forces the syntax constructors to agree.
def heads : List Row :=
  [[.symbol 0,.symbol 3],[.symbol 1,.symbol 4],[.symbol 2,.symbol 5]]

def verifyPair (i j : Nat) :=
  let cert := if i = j then Certificate.matchRow i [] else .clash
  check heads cert [.symbol i,.symbol (j+3)] [(.symbol i,.symbol j)]

theorem nine : ((List.range 3).all fun i => (List.range 3).all fun j =>
    verifyPair i j) = true := by decide

-- Connect the projected indices to the actual derivations of Stlc.lean.
open No.Stlc

def evalHead {dest t v} : EvalAt dest t v → Nat
  | .hyp => 3
  | .lit => 0
  | .lam => 1
  | .app .. => 2

def typingHead {Γ t a} : Of Γ t a → Nat
  | .lit => 0
  | .lam _ => 1
  | .app .. => 2
  | .hyp _ => 3

-- A local leaf can only match the hypothesis at the same object.
-- The projected global matrix has exactly the other three cases.
theorem head_coverage {Γ dest m v a allow} (e : EvalAt dest m v) (d : Of Γ m a)
    (scope : e.Licensed allow) :
    evalHead e = typingHead d ∧
    ([.symbol (evalHead e),.symbol (typingHead d + 3)] ∈ heads ∨
     ∃ i, m = .var i ∧ v = .var (dest i) ∧ Γ[i]? = some a ∧ allow i) := by
  cases e <;> cases d <;> simp_all [evalHead,typingHead,heads,EvalAt.Licensed]

-- A repeated pattern variable cannot cover two unrelated input slots.
example : check [[.var 0,.var 0]] (.matchRow 0 [.var 1]) [.var 1,.var 2] [] =
    false := by decide
example : check [[.var 0,.var 0]] (.solve (.matchRow 0 [.var 2]))
    [.var 1,.var 2] [(.var 1,.var 2)] = true := by decide

#print axioms head_coverage
#print axioms nine
#print axioms sound
end No.Coverage
