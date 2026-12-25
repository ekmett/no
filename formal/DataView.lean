import ScheduleText
import EliminatorGraph
import MethodSubstitution

/- First-order matching under transparent data definitions. The
   checker compares LF terms by the existing Signature.agrees.
   The projected equation names only the slots that survived. -/
namespace No.Coverage.DataView
open Schedule Eliminators
open Explicit (Raw)
open EventText.Subject.Replay (substitute_beta exposed_atom)

-- The coverage grammar uses even keys for symbols and odd keys for
-- numerals. A symbol here names the exact graph declaration slot.
def raw : P → Raw
  | .symbol i => if i%2 = 0 then .atom (i/2) else .num (i/2)
  | .var i => .var i
  | .app f x => .app (raw f) (raw x)

private def lower : Raw → Option P
  | .atom i => some (.symbol (2*i))
  | .num i => some (.symbol (2*i+1))
  | .var i => some (.var i)
  | .app f x => return .app (← lower f) (← lower x)
  | _ => none

private theorem round_trip (p : P) : lower (raw p) = some p := by
  induction p with
  | symbol i =>
    rw [raw]
    split <;> simp only [lower,Option.some.injEq,P.symbol.injEq] <;> omega
  | _ => simp_all [raw,lower]

private theorem recovered {t : Raw} {p : P} (hit : lower t = some p) : t = raw p := by
  induction t generalizing p <;> simp only [lower,Option.some.injEq,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure] at hit <;> try contradiction
  all_goals first
    | subst p; simp [raw] <;> omega
    | obtain ⟨_,a,_,b,rfl⟩ := hit
      simp_all [raw]

-- Restrict both source and reduct to the original declaration prefix.
-- A variable-headed application or an unsupported reduct suspends.
def allowed (g : Graph.Table) (stop n : Nat) (rigid : Bool) : P → Bool
  | .var i => i < n
  | .symbol i => i%2 == 1 || (g.before stop (i/2)).any fun d =>
      !rigid || (d.body.isNone && d.info.isEmpty)
  | .app f x => (head f).isSome && allowed g stop n rigid f && allowed g stop n rigid x

private def data (g : Graph.Table) (stop n : Nat) (t : Raw) :=
  let σ := g.signature stop
  (lower (aliases σ.env σ.fuel t)).filter (allowed g stop n true)

def project (g : Graph.Table) (stop n : Nat) (p : P) :=
  if allowed g stop n false p then data g stop n (raw p) else none

def operands (g : Graph.Table) (stop : Nat) (args : List Raw) :=
  args.mapM (data g stop 0)

variable {g : Graph.Table} {stop : Nat} {a b p q : P} {args : List Raw} {vs : Row}

private theorem normalized (hit : operands g stop args = some vs) :
    args.map (aliases (g.signature stop).env (g.signature stop).fuel) = vs.map raw := by
  unfold operands at hit
  induction args generalizing vs with
  | nil => cases hit; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨_,first,_,tail,rfl⟩ := hit
    rw [List.map_cons,List.map_cons,ih tail]
    exact congrArg (List.cons · _) (recovered (Option.filter_eq_some_iff.mp first).1)

-- A neutral argument may be a suspended data case with a handler
-- tuple. Only a lambda in function position creates another redex.
def Nonlambda (xs : List Raw) := ∀ x ∈ xs, ∀ b, x ≠ .lam b

private theorem first_order (vs : Row) : Nonlambda (vs.map raw) := by
  intro t hit
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hit
  cases p <;> simp [raw] <;> split <;> simp

private theorem contract_inst {xs : List Raw} (safe : Nonlambda xs) (f x : Raw) :
    instantiate xs 0 (contract f x) =
    contract (instantiate xs 0 f) (instantiate xs 0 x) := by
  cases f with
  | lam b => exact substitute_beta xs x b 0 0
  | var i =>
    rw [show contract (.var i) x = .app (.var i) x from rfl]
    simp only [instantiate,Nat.not_lt_zero,↓reduceIte,Nat.sub_zero,lift_zero,Eliminators.read]
    cases atSlot : xs[i]? with
    | none => rfl
    | some t =>
      have inert := safe t (List.mem_of_getElem? atSlot)
      cases t <;> first | rfl | exact (inert _ rfl).elim
  | _ => rfl

theorem commute (scopeOK : g.scoped)
    (safe : Nonlambda (args.map (aliases (g.signature stop).env (g.signature stop).fuel)))
    (ok : allowed g stop args.length false a) :
    let σ := g.signature stop
    aliases σ.env σ.fuel (instantiate args 0 (raw a)) =
      instantiate (args.map (aliases σ.env σ.fuel)) 0 (aliases σ.env σ.fuel (raw a)) := by
  intro σ
  induction a with
  | var i =>
    have lt : i < args.length := by simpa [allowed] using ok
    simp [raw,instantiate,aliases,Eliminators.read,List.getElem?_eq_getElem lt]
  | symbol i =>
    rw [raw]
    split
    · exact ((exposed_atom (Graph.ordered scopeOK stop) σ.fuel (i/2)).instantiate_fixed _).symm
    · rfl
  | app f x l r =>
    simp only [allowed,Bool.and_eq_true] at ok
    rw [raw,instantiate,aliases,aliases,l ok.1.2,r ok.2,contract_inst safe]

private theorem substituted {rigid} (ok : allowed g stop vs.length rigid p) :
    instantiate (vs.map raw) 0 (raw p) = raw (act (assignment vs) p) := by
  induction p with
  | var i =>
    have lt : i < vs.length := by simpa [allowed] using ok
    simp [raw,act,assignment,instantiate,Eliminators.read,List.getElem?_eq_getElem lt]
  | symbol i => rw [act,raw]; split <;> rfl
  | app f x l r =>
    simp only [allowed,Bool.and_eq_true] at ok
    rw [act,raw,raw,instantiate,l ok.1.2,r ok.2]

theorem specialized (scopeOK : g.scoped)
    (inputs : operands g stop args = some vs)
    (ok : project g stop args.length a = some p) :
    let σ := g.signature stop
    aliases σ.env σ.fuel (instantiate args 0 (raw a)) = raw (act (assignment vs) p) := by
  intro σ
  rw [project] at ok
  split at ok
  · rename_i start
    obtain ⟨read,end_⟩ := Option.filter_eq_some_iff.mp ok
    have actual := normalized inputs
    have len : args.length = vs.length := by simpa using congrArg List.length actual
    have safe : Nonlambda (args.map (aliases σ.env σ.fuel)) := by
      rw [actual]
      exact first_order _
    rw [commute scopeOK safe start,recovered read,actual]
    exact substituted (g:=g) (stop:=stop) (rigid:=true) (len ▸ end_)
  · contradiction

private theorem injective : raw a = raw b ↔ a = b := by
  constructor
  · intro eq
    exact Option.some.inj ((round_trip a).symm.trans ((congrArg lower eq).trans (round_trip b)))
  · exact fun eq => congrArg raw eq

-- Source spellings may differ. Only the resulting first-order equation
-- constrains an actual valuation. A successful comparison also gives
-- both forward paths by Signature.common.
theorem equation (scopeOK : g.scoped)
    (inputs : operands g stop args = some vs)
    (left : project g stop args.length a = some p)
    (right : project g stop args.length b = some q) :
    (g.signature stop).agrees (instantiate args 0 (raw a)) (instantiate args 0 (raw b)) ↔
      Satisfies (assignment vs) [(p,q)] := by
  rw [Signature.agrees,specialized scopeOK inputs left,specialized scopeOK inputs right,injective]
  simp [Satisfies]

private theorem support {s t : Sub} :
    act s p = act t p ↔ Agree t s (vars p) := by
  refine ⟨?_,Schedule.agree⟩
  induction p with
  | var i => simp [Agree,vars,act]
  | symbol => simp [Agree,vars]
  | app f x l r =>
    simp only [act,P.app.injEq,Agree,vars,List.forall_mem_append]
    exact fun h => ⟨l h.1,r h.2⟩

-- The same transparent head can permute, duplicate or drop slots.
-- Precisely those retained in its exposed template must agree.
theorem arguments {other : List Raw} {ws : Row} (scopeOK : g.scoped)
    (inputs : operands g stop args = some vs)
    (more : operands g stop other = some ws)
    (same : args.length = other.length) (view : project g stop args.length a = some p) :
    (g.signature stop).agrees (instantiate args 0 (raw a)) (instantiate other 0 (raw a)) ↔
      Agree (assignment ws) (assignment vs) (vars p) := by
  rw [Signature.agrees,specialized scopeOK inputs view,
    specialized scopeOK more (same ▸ view),injective,support]

-- Only a proper occurrence in the projected tree increases its size.
private theorem grows {i : Nat} (occurs : i ∈ vars p) (s : Sub) :
    p = .var i ∨ sizeOf (s i) < sizeOf (act s p) := by
  induction p with
  | var j => exact .inl (by simp [vars] at occurs; rw [occurs])
  | symbol => contradiction
  | app f x l r =>
    right
    rw [act,P.app.sizeOf_spec]
    rcases List.mem_append.mp occurs with h|h
    · rcases l h with rfl|lt
      · simp only [act]; omega
      · omega
    · rcases r h with rfl|lt
      · simp only [act]; omega
      · omega

theorem cycle {i : Nat} (scopeOK : g.scoped)
    (inputs : operands g stop args = some vs)
    (inside : i < args.length) (view : project g stop args.length a = some p)
    (occurs : i ∈ vars p) (proper : p ≠ .var i) :
    ¬(g.signature stop).agrees (instantiate args 0 (.var i)) (instantiate args 0 (raw a)) := by
  have left : project g stop args.length (.var i) = some (.var i) := by
    simp [project,data,allowed,inside,raw,aliases,lower,Option.filter]
  intro same
  have eq : assignment vs i = act (assignment vs) p :=
    (equation scopeOK inputs left view).mp same _ List.mem_cons_self
  have lt := (grows occurs (assignment vs)).resolve_left proper
  rw [eq] at lt
  exact Nat.lt_irrefl _ lt

#print axioms commute
#print axioms specialized
#print axioms equation
#print axioms arguments
#print axioms cycle
end No.Coverage.DataView
