import DataStep

/- An object demanded by the evaluator cannot be buried in a checked
   index, type or motive. In a shared application the code view expands
   the same type prefix and index recorded by the checked graph. -/
namespace No.EventText
open Eliminators IndexEvents

-- An erased operand can share a graph cell with executable syntax.
-- Keep the shape evidence, so either object references or reductions
-- confined to term positions can be excluded by the same inversion.
inductive ErasedOperand : Explicit.Raw → (allowBinder : Bool := true) → Prop where
  | var : ErasedOperand (.var i) allow
  | index : ErasedOperand (indexRaw x) allow
  | form {a : Form} : ErasedOperand a.dataRaw allow
  | app : ErasedOperand f false → ErasedOperand x false → ErasedOperand (.app f x) allow
  | lam : ErasedOperand t true → ErasedOperand (.lam t) true

variable {h : Header} {dag : String} {g : Graph} {i k n : Nat}
  {t : Explicit.Raw} {f : Form}

theorem ErasedOperand.free {allow} (shape : ErasedOperand t allow) (k d : Nat) :
    Ref.global (objectKey k) ∉ refs d t := by
  induction shape generalizing d with
  | var => simp [refs]
  | index => exact ix_not_object _ k _
  | form => exact Form.not_object _ k _
  | app _ _ fn arg => exact fun hit => (List.mem_append.mp hit).elim (fn d) (arg d)
  | lam _ ih => exact ih (d+1)

theorem core_argument {s : Signature} {cs a}
    (read : (g.statement s).argument cs i = some a) (exp : g.expand n i = some t) :
    (∃ x, t = indexRaw x) ∨ ∃ f : Form, t = f.dataRaw := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Graph.expand] at exp
    cases src : g.code i with
    | some node =>
      cases node <;> simp [CheckEvents.Statement.argument,Graph.statement,src] at read
      rw [src] at exp
      cases exp
      exact .inl ⟨.var _,rfl⟩
    | none =>
      rw [src] at exp
      cases ix : g.index i with
      | some x =>
        rw [ix] at exp
        cases exp
        exact .inl ⟨_,rfl⟩
      | none =>
        rw [ix] at exp
        obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp exp
        exact .inr ⟨_,rfl⟩

theorem ErasedOperand.core_at {s : Signature} {cs a}
    (read : (g.statement s).argument cs i = some a) (exp : g.expand n i = some t) :
    ErasedOperand t := by
  rcases core_argument read exp with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact .index
  · exact .form

-- An arithmetic primitive has no code view as a partial function.
-- Both operands must belong to one natural syntax tree.
theorem Graph.no_partial (exp : g.expand n i = some t)
    (head : (spine t).1 = .add ∨ (spine t).1 = .mul) :
    2 ≤ (spine t).2.length := by
  induction n generalizing i t with
  | zero => contradiction
  | succ n ih =>
    rw [Graph.expand] at exp
    cases code : g.code i with
    | none =>
      rw [code] at exp
      cases ix : g.index i with
      | some x =>
        rw [ix] at exp
        cases exp
        cases x <;> simp [indexRaw,spine] at head ⊢
      | none =>
        rw [ix] at exp
        obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp exp
        exact (head.elim (type_head f).1 (type_head f).2).elim
    | some node =>
      cases node <;> simp [code,Option.bind_eq_some_iff] at exp
      all_goals try obtain rfl := exp; contradiction
      all_goals first | obtain ⟨_,_,_,_,_,_,rfl⟩ := exp | obtain ⟨_,_,_,_,rfl⟩ := exp | obtain ⟨_,_,rfl⟩ := exp
      all_goals simp [spine] at head
      rename_i fn _ _
      simp [spine]
      have := ih fn head
      omega

theorem Graph.index_node {x op} (exp : g.expand n i = some (indexRaw x)) (code : g.code i = some op) :
    ∃ j, x = .var j ∧ op = .var j := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Graph.expand,code] at exp
    cases x with
    | var =>
      cases op <;> simp [indexRaw,Option.bind_eq_some_iff] at exp
      exact ⟨_,rfl,congrArg _ exp⟩
    | lit => cases op <;> simp [indexRaw,Option.bind_eq_some_iff] at exp
    | add | mul =>
      cases op <;> simp [indexRaw,Option.bind_eq_some_iff] at exp
      all_goals
        obtain ⟨fn,_⟩ := exp
        first
        | exact (Nat.not_succ_le_self _ (Graph.no_partial fn (.inl rfl))).elim
        | exact (Nat.not_succ_le_self _ (Graph.no_partial fn (.inr rfl))).elim

theorem ErasedOperand.index_at {x} (graph : readGraph h dag = some g)
    (ix : g.index i = some x) (exp : g.expand n i = some t) (allow : Bool := true) : ErasedOperand t allow := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Graph.expand] at exp
    cases code : g.code i with
    | none =>
      rw [code,ix] at exp
      cases exp
      exact .index
    | some node =>
      obtain ⟨j,rfl⟩ := index_code graph ix code
      rw [code] at exp
      cases exp
      exact .var

theorem expanded_index {x} (graph : readGraph h dag = some g)
    (ix : g.index i = some x) (exp : g.expand n i = some t) :
    Ref.global (objectKey k) ∉ refs 0 t :=
  (ErasedOperand.index_at graph ix exp).free k 0

theorem ErasedOperand.type_at (graph : readGraph h dag = some g)
    (ty : g.typeForm i = some f) (exp : g.expand n i = some t) (allow : Bool := true) : ErasedOperand t allow := by
  induction n generalizing i f t allow with
  | zero => contradiction
  | succ n ih =>
    rw [Graph.expand] at exp
    cases code : g.code i with
    | none =>
      rw [code] at exp
      cases ix : g.index i with
      | some x =>
        rw [ix] at exp
        cases exp
        exact .index
      | none =>
        rw [ix,ty] at exp
        cases exp
        exact .form
    | some node =>
      rcases type_code graph ty code with ⟨j,rfl⟩ | ⟨a,b,u,x,rfl,left,right⟩
      · rw [code] at exp
        cases exp
        exact .var
      · simp [code,Option.bind_eq_some_iff] at exp
        obtain ⟨_,fn,_,arg,rfl⟩ := exp
        exact .app (ih left fn false) (ErasedOperand.index_at graph right arg false)

theorem expanded_type (graph : readGraph h dag = some g)
    (ty : g.typeForm i = some f) (exp : g.expand n i = some t) :
    Ref.global (objectKey k) ∉ refs 0 t :=
  (ErasedOperand.type_at graph ty exp).free k 0

private theorem ErasedOperand.under {width j} (graph : readGraph h dag = some g)
    (lams : peelLams g width i = some j) (ty : g.typeForm j = some f)
    (exp : g.expand n i = some t) : ErasedOperand t := by
  induction width generalizing i n t with
  | zero =>
    cases lams
    exact ErasedOperand.type_at graph ty exp
  | succ w ih =>
    rw [peelLams] at lams
    obtain ⟨node,code,lams⟩ := Option.bind_eq_some_iff.mp lams
    cases node <;> try contradiction
    cases n with
    | zero => contradiction
    | succ n =>
      simp [Graph.expand,code,Option.bind_eq_some_iff] at exp
      obtain ⟨_,body,rfl⟩ := exp
      exact .lam (ih lams body)

theorem ErasedOperand.motive_at {ks op width p} (graph : readGraph h dag = some g)
    (arg : motiveArg g ks op i width = some p) (exp : g.expand n i = some t) :
    ErasedOperand t := by
  obtain ⟨_,lams,body⟩ := motiveArg_iff.mp arg
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp body
  exact ErasedOperand.under graph lams read exp

theorem expanded_motive {ks op width p} (graph : readGraph h dag = some g)
    (arg : motiveArg g ks op i width = some p) (exp : g.expand n i = some t) :
    Ref.global (objectKey k) ∉ refs 0 t :=
  (ErasedOperand.motive_at graph arg exp).free k 0

#print axioms expanded_index
#print axioms expanded_type
#print axioms expanded_motive
end No.EventText
