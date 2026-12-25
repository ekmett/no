import DataStep

/- An object demanded by the evaluator cannot be buried in a checked
   index, type or motive. In a shared application the code view expands
   the same type prefix and index recorded by the checked graph. -/
namespace No.EventText
open Eliminators IndexEvents

variable {h : Header} {dag : String} {g : Graph} {i k n : Nat}
  {t : Explicit.Raw} {f : Form}

private theorem index_at {x} (graph : readGraph h dag = some g)
    (ix : g.index i = some x) (exp : g.expand n i = some t) (d : Nat) :
    Ref.global (objectKey k) ∉ refs d t := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Graph.expand] at exp
    cases code : g.code i with
    | none =>
      rw [code,ix] at exp
      cases exp
      exact ix_not_object x k d
    | some node =>
      obtain ⟨j,rfl⟩ := index_code graph ix code
      rw [code] at exp
      cases exp
      simp [refs]

theorem expanded_index {x} (graph : readGraph h dag = some g)
    (ix : g.index i = some x) (exp : g.expand n i = some t) :
    Ref.global (objectKey k) ∉ refs 0 t :=
  index_at graph ix exp 0

private theorem type_at (graph : readGraph h dag = some g)
    (ty : g.typeForm i = some f) (exp : g.expand n i = some t) (d : Nat) :
    Ref.global (objectKey k) ∉ refs d t := by
  induction n generalizing i f t with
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
        exact ix_not_object x k d
      | none =>
        rw [ix,ty] at exp
        cases exp
        exact f.not_object k d
    | some node =>
      rcases type_code graph ty code with ⟨j,rfl⟩ | ⟨a,b,u,x,rfl,left,right⟩
      · rw [code] at exp
        cases exp
        simp [refs]
      · simp [code,Option.bind_eq_some_iff] at exp
        obtain ⟨_,fn,_,arg,rfl⟩ := exp
        exact fun hit => (List.mem_append.mp hit).elim (ih left fn) (index_at graph right arg d)

theorem expanded_type (graph : readGraph h dag = some g)
    (ty : g.typeForm i = some f) (exp : g.expand n i = some t) :
    Ref.global (objectKey k) ∉ refs 0 t :=
  type_at graph ty exp 0

private theorem under {width j} (graph : readGraph h dag = some g)
    (lams : peelLams g width i = some j) (ty : g.typeForm j = some f)
    (exp : g.expand n i = some t) (d : Nat) : Ref.global (objectKey k) ∉ refs d t := by
  induction width generalizing i n t d with
  | zero =>
    cases lams
    exact type_at graph ty exp d
  | succ w ih =>
    rw [peelLams] at lams
    obtain ⟨node,code,lams⟩ := Option.bind_eq_some_iff.mp lams
    cases node <;> try contradiction
    cases n with
    | zero => contradiction
    | succ n =>
      simp [Graph.expand,code,Option.bind_eq_some_iff] at exp
      obtain ⟨_,body,rfl⟩ := exp
      exact ih lams body (d+1)

theorem expanded_motive {ks op width p} (graph : readGraph h dag = some g)
    (arg : motiveArg g ks op i width = some p) (exp : g.expand n i = some t) :
    Ref.global (objectKey k) ∉ refs 0 t := by
  obtain ⟨_,lams,body⟩ := motiveArg_iff.mp arg
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp body
  exact under graph lams read exp 0

#print axioms expanded_index
#print axioms expanded_type
#print axioms expanded_motive
end No.EventText
