import StackAir

/- Arrow-only traces can replace the per-slot bitsets by one live flag
   per slot and one push count for each linear input. Additive choice
   would invalidate the argument because it may duplicate a variable. -/
namespace No.Compact
open No.Core No.Stack No.Postfix No.Footprint No.Usage
open Classical
variable {F : Type} [Lean.Grind.Field F]

abbrev Thin (F : Type) := List (Ty × F)

noncomputable def view (F : Type) [Lean.Grind.Field F] (s : Machine) : Thin F :=
  s.map fun cell => (cell.1, StackAir.live cell.2)

def total : Machine → Counts
  | [] => zero
  | (_,x)::rest => merge x (total rest)

-- Each push records a singleton for a linear binder and zero otherwise.
-- The counter vector belongs to the trace as a whole.
inductive Walk (sig : Signature) : Thin F → List Op → Thin F → Counts → Prop where
  | done : Walk sig s [] s zero
  | push : s.length < 12 → sig.context[i]? = some a → AtomMask sig i m →
      Walk sig ((a,StackAir.live m)::s) ops endState c →
      Walk sig s (.push i::ops) endState (merge m c)
  | app {a b : Ty} {q : Kernel.Grade} {f x : F} {s ops endState c} :
      q ≠ .zero → (q = .many → x = 0) →
      Walk sig ((b,StackAir.join f x)::s) ops endState c →
      Walk sig ((.arr a b q,f)::(a,x)::s) (.apply::ops) endState c

theorem push_bound {sig : Signature} {s t : Thin F} {ops c}
    (trace : Walk sig s ops t c) (i : Nat) : c i ≤ ops.length := by
  induction trace with
  | done => exact Nat.le_refl 0
  | app _ _ _ ih => exact Nat.le_succ_of_le ih
  | push _ _ mask _ ih =>
    rw [List.length_cons,merge]
    cases mask with
    | many => simp [zero]; omega
    | linear => unfold Footprint.singleton; split <;> omega

private theorem commuted (x y z : Counts) : merge (merge x y) z = merge y (merge x z) := by
  funext i
  simp only [merge]
  omega

private theorem nil_of_zero {m : Counts} (h : (StackAir.live m : F) = 0) : m = zero := by
  unfold StackAir.live at h
  split at h
  · assumption
  · grind

/-- With final counts of at most one, any two distinct subterms present
    simultaneously must have disjoint linear dependencies. -/
theorem recover {sig : Signature} {s t : Thin F} {ops c}
    (trace : Walk sig s ops t c) {stack : Machine} (start : view F stack = s)
    (budget : ∀ i, merge (total stack) c i ≤ 1) :
    ∃ result, Trace sig stack ops result ∧ view F result = t ∧
      total result = merge (total stack) c := by
  induction trace generalizing stack with
  | done =>
    exact ⟨_, .stop, start, by funext i; simp [merge,zero]⟩
  | @push i a m s ops finish c room hit mask _ ih =>
    subst s
    have combined : merge (total ((a,m)::stack)) c = merge (total stack) (merge m c) :=
      commuted m (total stack) c
    obtain ⟨last,path,final,eq⟩ := ih (stack:=(a,m)::stack) rfl (combined.symm ▸ budget)
    have len : stack.length < 12 := by simpa [view] using room
    exact ⟨_,.more (.push len hit mask) path, final,eq.trans combined⟩
  | @app a b q f x s ops finish c positive many _ ih =>
    cases stack with
    | nil => contradiction
    | cons head stack =>
      obtain ⟨ft, fm⟩ := head
      cases stack with
      | nil => simp [view] at start
      | cons arg rest =>
        obtain ⟨xt, xm⟩ := arg
        simp only [view,List.map_cons,List.cons.injEq,Prod.mk.injEq] at start
        obtain ⟨⟨fTy,fEq⟩,⟨xTy,xEq⟩,es⟩ := start
        subst ft f xt x s
        have separate : disjoint fm xm := by
          intro i
          have bound := budget i
          simp only [merge,total] at bound
          omega
        have eq : total ((b,merge fm xm)::rest) =
            total ((.arr a b q,fm)::(a,xm)::rest) := by
          funext i
          simp only [total,merge,Nat.add_assoc]
        have next : view F ((b,merge fm xm)::rest) =
            (b,StackAir.join (StackAir.live fm) (StackAir.live xm)) :: view F rest := by
          simp only [view,List.map_cons,StackAir.join_live]
        obtain ⟨last,path,final,used⟩ := ih next (by rw [eq]; exact budget)
        rw [eq] at used
        refine ⟨last, .more ?_ path, final,used⟩
        cases q with
        | zero => contradiction
        | one => exact .linear separate
        | many =>
          have empty := nil_of_zero (many rfl)
          subst xm
          have ident : merge fm zero = fm := by funext i; simp [merge,zero]
          rw [ident]
          exact .many

theorem accept_of_full {sig : Signature} {ops} {flag : F}
    (trace : Walk sig [] ops [(sig.goal,flag)] (full (slots sig)))
    (grades : sig.grades.length = sig.context.length) (size : ops.length ≤ 65535) :
    Postfix.accept sig ops = true := by
  obtain ⟨last,path,shape,totalEq⟩ := recover trace (stack:=[]) rfl (by
    intro i
    simpa [merge,total,zero] using StackAir.full_bit (slots sig) i)
  cases last with
  | nil => contradiction
  | cons head rest =>
    obtain ⟨t,m⟩ := head
    simp only [view,List.map_cons,List.cons.injEq,Prod.mk.injEq,List.map_eq_nil_iff] at shape
    obtain ⟨⟨rfl,_⟩,rfl⟩ := shape
    have eq : m = full (slots sig) := by
      funext i
      simpa [total,merge,zero] using congrFun totalEq i
    subst m
    exact Stack.checked grades size path

inductive CounterTrace (sig : Signature) :
    Thin F → (Nat → F) → List Op → Thin F → (Nat → F) → Nat → Prop where
  | last : CounterTrace sig s p [] s p 0
  | idle : CounterTrace sig s p ops t finish n → CounterTrace sig s p ops t finish (n+1)
  | push : s.length < 12 → sig.context[i]? = some a → AtomMask sig i m →
      (∀ j, next j = p j + Selector.cast (m j)) →
      CounterTrace sig ((a,StackAir.live m)::s) next ops t finish n →
      CounterTrace sig s p (.push i::ops) t finish (n+1)
  | app {a b : Ty} {q : Kernel.Grade} {f x : F} {s p ops t finish n} :
      q ≠ .zero → (q = .many → x = 0) →
      CounterTrace sig ((b,StackAir.join f x)::s) p ops t finish n →
      CounterTrace sig ((.arr a b q,f)::(a,x)::s) p (.apply::ops) t finish (n+1)

private theorem cast_add (a b : Nat) :
    (Selector.cast (a+b) : F) = Selector.cast a + Selector.cast b := by
  induction b with
  | zero => rw [Nat.add_zero, Selector.cast.eq_1]; grind
  | succ b ih => rw [Nat.add_succ, Selector.cast.eq_2, ih, Selector.cast.eq_2 b]; grind

theorem counters {sig : Signature} {s t : Thin F} {p ops finish n}
    (trace : CounterTrace sig s p ops t finish n) :
    ops.length ≤ n ∧ ∃ m, Walk sig s ops t m ∧
      ∀ j, finish j = p j + Selector.cast (m j) := by
  induction trace with
  | last => exact ⟨Nat.le_refl _,zero,.done,by intro j; unfold zero; rw [Selector.cast]; grind⟩
  | idle _ ih => exact ⟨Nat.le_succ_of_le ih.1,ih.2⟩
  | push len hit mask add _ ih =>
    obtain ⟨size,m,steps,eq⟩ := ih
    refine ⟨Nat.succ_le_succ size,_,.push len hit mask steps,?_⟩
    intro j
    rw [eq,add,merge,cast_add]
    grind
  | app pos check _ ih =>
    obtain ⟨size,m,steps,eq⟩ := ih
    exact ⟨Nat.succ_le_succ size,m,.app pos check steps,eq⟩

theorem checked {sig : Signature} {ops n} {flag : F}
    (trace : CounterTrace sig [] (fun _ => 0) ops [(sig.goal,flag)]
      (fun i => Selector.cast (full (slots sig) i)) n)
    (grades : sig.grades.length = sig.context.length) (size : n ≤ 65535)
    (inject : ∀ i ≤ 65535, ∀ j ≤ 1, (Selector.cast i : F) = Selector.cast j → i=j) :
    Postfix.accept sig ops = true := by
  obtain ⟨limit,m,path,eq⟩ := counters trace
  have le := Nat.le_trans limit size
  have all : m = full (slots sig) := by
    funext i
    apply inject _ (Nat.le_trans (push_bound path i) le) _ (StackAir.full_bit _ i)
    have := eq i
    grind
  subst m
  exact accept_of_full path grades le

#print axioms counters
#print axioms checked
#print axioms push_bound
#print axioms recover
#print axioms accept_of_full
end No.Compact
