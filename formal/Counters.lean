import Compact
import StackSignals

/- Thin physical stack. Represent the absent per-slot bit columns by
   zeros. Actual push flags increment the global counters separately. -/
namespace No.Counters
open No.StackSignals No.StackAir No.Compact No.Postfix No.Core
open Classical
variable {F : Type} [Lean.Grind.Field F] {sig : Signature}

def bare (a : Signals F) := { a with leaf := {a.leaf with bit := fun _ => 0} }

def packThin (book : Codes sig F) (s : Thin F) :=
  s.map (fun e => (⟨book.id e.1,e.2,fun _ => 0⟩ : CellF F))

def At (book : Codes sig F) (s : Thin F) (v : Slots F) :=
  (∀ e ∈ s, e.1 ∈ sig.types) ∧ Represents (packThin book s) v

inductive Physical (book : Codes sig F) :
    Slots F → (Nat → F) → Slots F → (Nat → F) → Nat → Prop where
  | done : Physical book a p a p 0
  | step {row : List (Action sig × F)} {a b z : Slots F} {p next finish : Nat → F} {n : Nat} :
      Selected row →
      StackSignals.Valid (bare (combine book row)) a →
      Updates (bare (combine book row)) a b →
      (∀ i, next i = p i + (combine book row).leaf.bit i) →
      Physical book b next z finish n → Physical book a p z finish (n+1)

private theorem zero_add (x : F) : 0+x=x := by grind
private theorem add_zero (x : F) : x+0=x := by grind
private theorem sub_zero (x : F) : x-0=x := by grind
private theorem sub_self (x : F) : x-x=0 := by grind
attribute [local simp] add_zero zero_add sub_zero sub_self Lean.Grind.Semiring.one_mul
  Lean.Grind.Semiring.zero_mul

theorem decode {book : Codes sig F} {a z p finish n}
    (noPairs : ∀ x y, Ty.both x y ∉ sig.types)
    (tr : Physical book a p z finish n) {s : Thin F} (start : At book s a) :
    ∃ ops t, CounterTrace sig s p ops t finish n ∧ At book t z := by
  induction tr generalizing s with
  | done => exact ⟨[],s,.last,start⟩
  | @step row a b z p after finish n selected ok shift count _ ih =>
    obtain ⟨known,rep⟩ := start
    rcases resolve book selected with noOp | ⟨action,active⟩
    · rw [noOp] at shift count
      have same : after = p := by funext i; simpa [idle,empty] using count i
      subst after
      obtain ⟨ops,t,rest,endRep⟩ := ih (s:=s) ⟨known,unchanged rep shift⟩
      exact ⟨ops,t,.idle rest,endRep⟩
    rw [active] at ok shift count
    cases action with
    | pair _ _ mem _ _ | fst _ _ mem _ | snd _ _ mem _ =>
      exact False.elim (noPairs _ _ mem)
    | push i ty mask hit mem use =>
      have bottom : (a 11).tag = 0 := by simpa [bare,StackSignals.control] using ok.1
      have room : (packThin book s).length < 12 := by
        apply Nat.lt_of_not_ge
        intro full
        rw [rep.2 11 (by decide),slot,List.getElem?_eq_getElem full] at bottom
        exact rep.1.2 _ (List.getElem_mem full) bottom
      have len : s.length < 12 := by simpa [packThin] using room
      have link : At book ((ty,live mask)::s) b := by
        refine ⟨?_, ⟨⟨by simpa [packThin] using Nat.succ_le_succ len,?_⟩,?_⟩⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl|h
          · exact mem
          · exact known _ h
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|h
          · exact book.nonempty ty mem
          · exact rep.1.2 _ h
        · intro k hk
          cases k with
          | zero => rw [shift.1]; simp [top,bare,StackSignals.control,slot,packThin,encode]
          | succ j => exact (tail_push shift rfl rfl rfl rfl j hk).trans (rep.2 _ (by omega))
      obtain ⟨ops,t,rest,endRep⟩ := ih link
      exact ⟨_,t,.push len hit use count rest,endRep⟩
    | app x y q grade arrow dom cod =>
      have fn : (a 0).tag = book.id (.arr x y q) := by simpa [bare,StackSignals.control] using ok.2.1
      have arg : (a 1).tag = book.id x := by simpa [bare,StackSignals.control] using ok.2.2.1
      have same : after = p := by funext i; simpa [StackSignals.control,empty] using count i
      subst after
      have noDup : q = .many → (a 1).live = 0 := by
        intro eq
        simpa [bare,StackSignals.control,eq] using ok.2.2.2.1
      obtain ⟨xs, shape⟩ := first_two rep (arg ▸ book.nonempty _ dom)
      cases s with
      | nil => contradiction
      | cons t tail =>
        obtain ⟨ft,f⟩ := t
        cases tail with
        | nil => simp [packThin] at shape
        | cons t tail =>
          obtain ⟨atp,w⟩ := t
          have eq0 := rep.2 0 (by decide)
          have eq1 := rep.2 1 (by decide)
          rw [eq0] at fn
          rw [eq1] at arg noDup
          have fty := book.injective ft (known (ft,f) (by simp)) _ arrow fn
          have aty := book.injective atp (known (atp,w) (by simp)) _ dom arg
          subst ft atp
          have link : At book ((y,join f w)::tail) b := by
            refine ⟨?_,?_⟩
            · intro e he
              rcases List.mem_cons.mp he with rfl|h
              · exact cod
              · exact known _ (by simp [h])
            · simp only [packThin,List.map_cons] at rep ⊢
              apply emit_pop rep shift rfl (by simp [bare,StackSignals.control]) rfl (book.nonempty _ cod)
              simp [top,eq0,eq1,packThin,slot,bare,StackSignals.control,empty]
          obtain ⟨ops,t,rest,endRep⟩ := ih link
          exact ⟨_,t,.app grade noDup rest,endRep⟩

theorem accepted {book : Codes sig F} {a z n}
    (noPairs : ∀ x y, Ty.both x y ∉ sig.types)
    (trace : Physical book a (fun _ => 0) z
      (fun i => Selector.cast (Footprint.full (slots sig) i)) n)
    (header : sig.grades.length = sig.context.length) (goal : sig.goal ∈ sig.types)
    (size : n ≤ 65535)
    (inject : ∀ i ≤ 65535, ∀ j ≤ 1, (Selector.cast i : F) = Selector.cast j → i=j)
    (init : ∀ i, i < 12 → a i = empty)
    (target : (z 0).tag = book.id sig.goal) (bottom : (z 1).tag = 0) :
    ∃ ops, accept sig ops = true := by
  have start : At book [] a := ⟨by simp,⟨by simp [Well,packThin],fun i hi => init i hi⟩⟩
  obtain ⟨ops,t,path,known,rep⟩ := decode noPairs trace start
  refine ⟨ops,?_⟩
  cases t with
  | nil =>
    rw [rep.2 0 (by decide)] at target
    exact False.elim (book.nonempty _ goal target.symm)
  | cons head tail =>
    obtain ⟨ty,x⟩ := head
    rw [rep.2 0 (by decide)] at target
    have eq := book.injective ty (known (ty,x) (by simp)) _ goal target
    subst ty
    cases tail with
    | nil => exact Compact.checked path header size inject
    | cons e rest =>
      rw [rep.2 1 (by decide)] at bottom
      exact False.elim (book.nonempty e.1 (known e (by simp)) bottom)

#print axioms accepted
#print axioms decode
end No.Counters
