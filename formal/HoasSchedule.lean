import HoasSubstitution
import Schedule

/- The two computed inputs to presApp's final recursive call. The
   schedule supplies the spines. A separate interpretation supplies
   the canonical LF terms denoted by the opaque values at their leaves.
   No claim about arbitrary LF normalization or signature parsing. -/
namespace No.Stlc.Hoas
open No.Core No.Coverage
open No.Coverage.Schedule (Call request Agree observed learn vars Follows)

def applyLF : Raw → Raw → Raw
  | .abs f, x => beta f x
  | f, x => .call f x

def interpret (symbols : Nat → Raw) : P → Raw
  | .var _ => .invalid
  | .symbol i => symbols i
  | .app f x => applyLF (interpret symbols f) (interpret symbols x)

-- Read lexical positions from the ofLam match and the argument call.
-- Interleaving parameter declarations with premises changes the positions.
structure Fields where
  fn : Nat
  value : Nat
  body : Nat
  derivation : Nat
  target : P
  resultType : P
  evaluation : P
  deriving DecidableEq

def Fields.row (d : Fields) : Row :=
  [.app (.var d.fn) (.var d.value), d.target, d.resultType, d.evaluation,
    .app (.app (.var d.body) (.var d.value)) (.var d.derivation)]

private def named (names : List String) (label : String) : P → Bool
  | .symbol i => i % 2 == 0 && names[i/2]? == some label
  | _ => false

def link (names : List String) (first second third : Call) : Option Fields :=
  match first.inputs, first.result, second.inputs, second.result, third.inputs with
  | [_, .app lam f, .app (.app arr a) b, _, _],
    .app (.app (.app (.app ofLam a') (.var fn)) b') (.var body),
    [_,.var value,a'',_,_], .var derivation, [_,target,_,evaluation,_] =>
      let d := Fields.mk fn value body derivation target b evaluation
      if named names "lam" lam && named names "arr" arr && named names "ofLam" ofLam &&
          decide (a = a' ∧ b = b' ∧ a = a'' ∧ f = .var fn ∧ third.inputs = d.row)
        then some d else none
  | _,_,_,_,_ => none

theorem linked {names first second third d} (h : link names first second third = some d) :
    third.inputs = d.row ∧ d.fn ∈ vars first.result ∧ d.body ∈ vars first.result ∧
    d.value ∈ learn second.inputs ∧ second.result = .var d.derivation := by
  unfold link at h
  split at h
  · rename_i _ hit inputs result _
    dsimp only at h
    split at h
    · rename_i checked
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
      refine ⟨checked.2.2.2.2.2,?_⟩
      simp [hit,inputs,result,vars,learn]
    · contradiction
  · contradiction

-- The remaining three fields are forwarded. The schedule alone does
-- not assign an LF meaning to the result type or evaluation proof.
def Transports (symbols : Nat → Raw) (xs : Row) (d : Fields) (t : Sub)
    (child : Schedule.Input) :=
  ∃ source typing, xs =
      [source,act t d.target,act t d.resultType,act t d.evaluation,typing] ∧
    interpret symbols source = encode object child.m ∧
    interpret symbols typing = proof child.typing

-- s is the environment after matching ofLam. t extends it with the
-- answer to the second call. Scope and stability are exactly the two
-- Follows.call obligations at that point. No application is assumed
-- to denote its normal form. Only the opaque fields are interpreted.
theorem projected {names first second third d ks s t}
    (shape : link names first second third = some d)
    (known : ∀ i ∈ learn second.inputs, i ∈ observed ks first.result)
    (stable : Agree s t (observed ks first.result))
    {Γ f v a b w} (db : Of (a::Γ) f b) (dv : Of Γ v a) (e₃ : Eval (subst v f) w)
    (symbols : Nat → Raw)
    (fn : interpret symbols (s d.fn) = .abs (encode (liftIndex object) f))
    (arg : interpret symbols (s d.value) = encode object v)
    (body : interpret symbols (s d.body) = .abs (.abs (proof db)))
    (answer : interpret symbols (act t second.result) = proof dv) :
    Transports symbols (request t third.inputs) d t (Schedule.goal e₃ (db.apply dv)) := by
  obtain ⟨row,hasF,hasBody,hasV,hit⟩ := linked shape
  rw [hit,act] at answer
  rw [row]
  refine ⟨_,_,rfl,?_,?_⟩
  · change interpret symbols (.app (t d.fn) (t d.value)) = encode object (subst v f)
    rw [interpret,stable _ (List.mem_append_right _ hasF),stable _ (known _ hasV),
      fn,arg,beta_index]
    rfl
  · change interpret symbols (.app (.app (t d.body) (t d.value)) (t d.derivation)) =
      proof (db.apply dv)
    rw [interpret,interpret,stable _ (List.mem_append_right _ hasBody),stable _ (known _ hasV),
      body,arg,answer,proof_apply]
    rfl

private theorem next_call {p r root ks c cs s tree}
    (trace : Follows p r root ks (c::cs) s tree) :
    ∃ k, tree = .call (request s c.inputs) k ∧ (∀ i ∈ learn c.inputs, i ∈ ks) ∧
      ∀ y, ∃ t, Agree s t ks ∧ act t c.result = y.val ∧
        Follows p r root (observed ks c.result) cs t (k y) := by
  cases trace with
  | call scope _ next hit rest =>
    exact ⟨_,rfl,scope,fun y => ⟨next y,(hit y).1,(hit y).2,rest y⟩⟩

-- Follow the actual continuations of a covered clause. Every pair of
-- answers reaches the third request. At canonical answers the request
-- has the same input and proof as the typed STLC schedule.
theorem follows {p r root ks first second third s tree d}
    (trace : Follows p r root ks [first,second,third] s tree)
    (shape : link p.names first second third = some d)
    {Γ f v a b w} (db : Of (a::Γ) f b) (dv : Of Γ v a) (e₃ : Eval (subst v f) w)
    (symbols : Nat → Raw) :
    ∃ k₁, tree = .call (request s first.inputs) k₁ ∧
      ∀ y₁, ∃ u k₂, act u first.result = y₁.val ∧ k₁ y₁ = .call (request u second.inputs) k₂ ∧
      ∀ y₂, ∃ t k₃, act t second.result = y₂.val ∧ k₂ y₂ = .call (request t third.inputs) k₃ ∧
        (interpret symbols (u d.fn) = .abs (encode (liftIndex object) f) →
         interpret symbols (u d.value) = encode object v →
         interpret symbols (u d.body) = .abs (.abs (proof db)) →
         interpret symbols y₂.val = proof dv →
         Transports symbols (request t third.inputs) d t (Schedule.goal e₃ (db.apply dv))) := by
  obtain ⟨k₁,rfl,_,next₁⟩ := next_call trace
  refine ⟨k₁,rfl,fun y₁ => ?_⟩
  obtain ⟨u,_,match₁,trace₂⟩ := next₁ y₁
  obtain ⟨k₂,call₂,known,next₂⟩ := next_call trace₂
  refine ⟨u,k₂,match₁,call₂,fun y₂ => ?_⟩
  obtain ⟨t,stable,match₂,trace₃⟩ := next₂ y₂
  obtain ⟨k₃,call₃,_⟩ := next_call trace₃
  refine ⟨t,k₃,match₂,call₃,?_⟩
  intro fn arg body answer
  exact projected shape known stable db dv e₃ symbols fn arg body (by rw [match₂,answer])

-- Pick the actual first two answers from the executable schedule.
-- The same child as in projected has a canonical input, transports
-- e₃'s index and inherits the exact budget of the parent application.
theorem scheduled {Γ m n f v w a b}
    (e₁ : Eval m (.lam f)) (e₂ : Eval n v) (e₃ : Eval (subst v f) w)
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a) :
    let root := Schedule.goal (.app e₁ e₂ e₃) (.app d₁ d₂)
    let fuel := Schedule.rank root
    ∃ db : Of (a::Γ) f b, ∃ dv : Of Γ v a, ∃ dw : Of Γ w b,
      Totality.run Schedule.rules fuel (Schedule.goal e₁ d₁) = some (.lam db) ∧
      Totality.run Schedule.rules fuel (Schedule.goal e₂ d₂) = some dv ∧
      let child := Schedule.goal e₃ (db.apply dv)
      Totality.run Schedule.rules fuel child = some dw ∧
      Totality.run Schedule.rules (fuel+1) root = some dw ∧
      Typed Γ (encode object child.m) b (proof child.typing) ∧
      Run (encode object child.m) (encode object w) ∧
      Levels.exec (blocks .many Γ) (project .many (proof child.typing)) [] = some [] ∧
      ∀ s r, List.length s ≤ Γ.length →
        Levels.exec (blocks .one Γ) (project .one (proof (.app d₁ d₂))) (liveSet Γ s) = some r →
        Levels.exec (blocks .one Γ) (project .one (proof child.typing)) (liveSet Γ s) = some r := by
  intro root fuel
  obtain ⟨l,m,r⟩ := Descent.application e₁ e₂ e₃
  obtain ⟨df,fn,pf⟩ := Totality.total Schedule.ready Schedule.builds fuel (Schedule.goal e₁ d₁) l
  obtain ⟨dv,arg,pv⟩ := Totality.total Schedule.ready Schedule.builds fuel (Schedule.goal e₂ d₂) m
  change Of Γ (.lam f) (.arr a b) at df
  cases df with
  | lam db =>
    have typed := represents (db.apply dv)
    obtain ⟨dw,third,pw⟩ := Totality.total Schedule.ready Schedule.builds fuel
      (Schedule.goal e₃ (db.apply dv)) r
    refine ⟨db,dv,dw,fn,arg,third,?_,typed,forward object e₃,typed.unlimited,
      fun _ _ fit ok => third_residual e₁ e₂ d₁ d₂ db dv fit ok⟩
    have proof : Pres (.app e₁ e₂ e₃) (.app d₁ d₂) dw := .app pf pv pw
    exact (Schedule.agrees _ _ (Nat.lt_succ_self _)).trans
      (congrArg some (Pres.functional (preserve _ _).property proof))

-- Neither premise positions nor parameter levels are fixed. Vary the
-- two computed expressions independently, keeping all other fields.
example (i j k f v db dv : Nat) (m n w a b e₁ e₂ e₃ d₁ d₂ out src arg : P) :
    let first : Call := ⟨i,[m,.app (.symbol 4) (.var f),.app (.app (.symbol 0) a) b,e₁,d₁],
      .app (.app (.app (.app (.symbol 2) a) (.var f)) b) (.var db)⟩
    let second : Call := ⟨j,[n,.var v,a,e₂,d₂],.var dv⟩
    let third : Call := ⟨k,[src,w,b,e₃,arg],out⟩
    (link ["arr","ofLam","lam"] first second third).isSome = true ↔
      src = .app (.var f) (.var v) ∧ arg = .app (.app (.var db) (.var v)) (.var dv) := by
  simp [link,named,Fields.row]

-- A closed application can still be ill typed. Returning x rather than
-- h in the hypothetical derivation produces the value as its own proof.
example :
    let expr := P.app (.app (.symbol 0) (.symbol 1)) (.symbol 2)
    let atoms := cons (Raw.abs (.abs (.var 1))) (cons (literal 7) (fun _ => Raw.ofLit))
    Coverage.Schedule.Closed expr ∧ interpret atoms expr = literal 7 ∧
      ¬ Typed [] (literal 7) .base (interpret atoms expr) := by
  refine ⟨rfl,rfl,?_⟩
  change ¬ Typed [] (literal 7) .base (literal 7)
  intro h
  cases h

#print axioms linked
#print axioms projected
#print axioms follows
#print axioms scheduled
end No.Stlc.Hoas
