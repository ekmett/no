import LFRelativeEta
import LFRelativeConvert

/- Family expansion preserves the model's guard before conversion.
   The fresh variables are supplied as indices and the family head
   stays outside their scope. The argument list may be empty. -/
namespace No.LFRelative.Eta
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (apps variables instantiate lift read refs Ref)
open EventText (closeLams)

private theorem use_under (i n : Nat) (t : Raw) :
    indexUse i (closeLams n t) = indexUse (i+n) t := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [closeLams,indexUse,ih,show i+1+n = i+(n+1) by omega]

private theorem abstracted (n d : Nat) (t : Raw)
    (body : motive (d+n) t) (uses : ∀ i < n, indexUse i t) :
    motive d (closeLams n t) := by
  induction n generalizing d with
  | zero => exact body
  | succ n ih =>
    rw [closeLams,motive,Bool.and_eq_true,use_under,Nat.zero_add]
    exact ⟨uses n (by omega),ih _ (by rwa [show d+1+n = d+(n+1) by omega])
      (fun i hi => uses i (by omega))⟩

private theorem spine (xs : List Nat) (n : Nat) {h : Raw}
    (ok : motive n h ∧ ∀ i < n, indexUse i h) :
    let t := apps h (xs.map Raw.var)
    motive n t ∧ ∀ i < n, indexUse i t := by
  induction xs generalizing h with
  | nil => exact ok
  | cons x xs ih =>
    apply ih (h:=.app h (.var x))
    refine ⟨rfl,fun i hi => ?_⟩
    rw [indexUse,Bool.and_eq_true]
    refine ⟨ok.2 i hi,?_⟩
    by_cases eq : x = i <;> simp [indexUse,eq,Ne.symm]

theorem expanded {h : Raw} (lex : lexical h) (n : Nat) :
    safeEval (expand n h) ∧ safeType (expand n h) := by
  have head : motive n (lift n 0 h) ∧ ∀ i < n, indexUse i (lift n 0 h) := by
    cases h with
    | var j =>
      simp only [lift,Nat.not_lt_zero,if_false,motive,indexUse,decide_eq_true_eq,bne_iff_ne]
      constructor <;> intros <;> omega
    | atom => exact ⟨rfl,fun _ _ => rfl⟩
    | _ => contradiction
  have good : motive 0 (expand n h) := by
    have full := spine (List.range n).reverse n head
    exact abstracted n 0 _ (by rw [Nat.zero_add]; exact full.1) full.2
  cases n with
  | zero =>
    simp only [expand,variables,closeLams,apps,List.range_zero,List.reverse_nil,List.map_nil,
      List.foldl_nil,Eliminators.lift_zero]
    cases h <;> first | exact ⟨rfl,rfl⟩ | contradiction
  | succ => exact ⟨good,rfl⟩

private theorem shifted {h : Raw} (lex : lexical h) (n d : Nat) :
    safeEval (lift d 0 (expand n h)) ∧ safeType (lift d 0 (expand n h)) := by
  rw [lift_expand]
  apply expanded
  cases h with
  | var => simp [lift,lexical]
  | atom => exact lex
  | _ => contradiction

variable {base actual : List Raw}

private theorem preserve (t : Raw) (d pending : Nat)
    (rel : ∀ i, Ref.bound i ∈ refs d t →
      read base i = read actual i ∨
        ∃ n, lexical (read base i) ∧ read actual i = expand n (read base i) ∧
          scan (i+d) n pending t) :
    (safeEval (instantiate base d t) → safeEval (instantiate actual d t)) ∧
    (safeType (instantiate base d t) → safeType (instantiate actual d t)) := by
  induction t generalizing d pending with
  | var j =>
    by_cases localVar : j < d
    · simp [instantiate,localVar]
    rw [instantiate,instantiate,if_neg localVar,if_neg localVar]
    rcases rel (j-d) (by simp [refs,localVar]) with same|⟨n,head,same,_⟩
    · rw [same]; exact ⟨id,id⟩
    rw [same]
    exact ⟨fun _ => (shifted head n d).1,fun _ => (shifted head n d).2⟩
  | app f x hf hx =>
    have left := hf d (pending+1) (by
      intro i mem
      rcases rel i (List.mem_append_left _ mem) with same|⟨n,head,same,ok⟩
      · exact .inl same
      exact .inr ⟨n,head,same,(Bool.and_eq_true_iff.mp ok).1⟩)
    have right := hx d 0 (by
      intro i mem
      rcases rel i (List.mem_append_right _ mem) with same|⟨n,head,same,ok⟩
      · exact .inl same
      exact .inr ⟨n,head,same,(Bool.and_eq_true_iff.mp ok).2⟩)
    simp only [instantiate,safeEval,safeType,Bool.and_eq_true]
    exact ⟨And.imp left.1 right.1,And.imp left.1 right.1⟩
  | pi q a b ha hb =>
    have dom := ha d 0 (by
      intro i mem
      rcases rel i (List.mem_append_left _ mem) with same|⟨n,head,same,ok⟩
      · exact .inl same
      exact .inr ⟨n,head,same,(Bool.and_eq_true_iff.mp ok).1⟩)
    have cod := hb (d+1) 0 (by
      intro i mem
      rcases rel i (List.mem_append_right _ mem) with same|⟨n,head,same,ok⟩
      · exact .inl same
      exact .inr ⟨n,head,same,(Bool.and_eq_true_iff.mp ok).2⟩)
    simp only [instantiate,safeType,Bool.and_eq_true]
    exact ⟨fun _ => rfl,And.imp dom.2 cod.2⟩
  | lam b =>
    have same : instantiate base d (.lam b) = instantiate actual d (.lam b) := by
      apply Eliminators.agree
      intro i mem
      rcases rel i mem with same|⟨_,_,_,bad⟩
      · exact same
      contradiction
    rw [same]
    exact ⟨id,id⟩
  | _ => exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem Related.safe {t : Raw} (rel : Related t base actual)
    (ok : safeType (instantiate base 0 t)) : safeType (instantiate actual 0 t) :=
  (preserve t 0 0 rel).2 ok

#print axioms expanded
#print axioms Related.safe
end No.LFRelative.Eta
