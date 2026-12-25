import FoldRun

/- A successful execution has already fixed its clause and every
   returned witness. Providing additional resources preserves these
   choices, and leaves the entire extra expansion budget unspent. -/
namespace No.Coverage.Schedule.Fold

private theorem spend_more {r n k left} (hit : spend r n k = .ok left) (extra : Nat) :
    spend r (n + extra) k = .ok (left + extra) := by
  rw [spend_ok] at hit ⊢
  omega

theorem charge_more {ns x h n left} (hit : charge ns x h n = .ok left) (extraH extraN : Nat) :
    charge ns x (h + extraH) (n + extraN) = .ok (left + extraN) := by
  induction x generalizing h n left with
  | var => cases h <;> contradiction
  | symbol i =>
    cases h with
    | zero => contradiction
    | succ h =>
      rw [Nat.succ_add]
      simp only [charge,bind_ok] at hit ⊢
      obtain ⟨name,read,paid⟩ := hit
      exact ⟨name,read,spend_more paid _⟩
  | app f x l r =>
    cases h with
    | zero => contradiction
    | succ h =>
      rw [Nat.succ_add]
      simp only [charge,bind_ok] at hit ⊢
      obtain ⟨_,paid,_,lhs,rhs⟩ := hit
      exact ⟨_,spend_more paid extraN,_,l lhs,r rhs⟩

theorem pay_more {ns xs n left} (hit : pay ns xs n = .ok left) (extraN : Nat) :
    pay ns xs (n + extraN) = .ok (left + extraN) := by
  induction xs generalizing n with
  | nil => cases hit; rfl
  | cons x xs ih =>
    simp only [pay,bind_ok] at hit ⊢
    obtain ⟨_,first,rest⟩ := hit
    exact ⟨_,charge_more first 0 extraN,ih rest⟩

theorem fill_more {d recur more slots i s n a} (extra : Nat)
    (calls : ∀ {f xs n w}, recur f xs n = .ok w →
      more f xs (n + extra) = (.ok {w with left := w.left + extra} : Attempt Witness))
    (hit : fill d recur slots i s n = .ok a) :
    fill d more slots i s (n + extra) = .ok {a with left := a.left + extra} := by
  induction slots generalizing i s n a with
  | nil => cases hit; rfl
  | cons b slots ih =>
    cases b with
    | param h =>
      simp only [fill,bind_ok,pure_ok] at hit ⊢
      obtain ⟨_,rest,_,paid,_,emit,rfl⟩ := hit
      exact ⟨_,ih rest,_,charge_more paid 0 extra,_,emit,rfl⟩
    | premise family xs y =>
      simp only [fill,bind_ok] at hit ⊢
      obtain ⟨_,call,_,found,tail⟩ := hit
      refine ⟨_,calls call,_,found,?_⟩
      split at tail <;> try contradiction
      next same =>
        simp only [same,if_true,pure_bind,bind_ok,pure_ok] at tail ⊢
        obtain ⟨_,rest,rfl⟩ := tail
        exact ⟨_,ih rest,rfl⟩

theorem derive_more {d depth slots f xs n w}
    (hit : derive d depth slots f xs n = .ok w) (extraDepth extraSlots extraN : Nat) :
    derive d (depth + extraDepth) (slots + extraSlots) f xs (n + extraN) =
      .ok {w with left := w.left + extraN} := by
  induction depth generalizing slots f xs n w with
  | zero => contradiction
  | succ depth ih =>
    rw [Nat.succ_add]
    simp only [derive,bind_ok,pure_ok] at hit ⊢
    obtain ⟨q,member,_,header,⟨r,args⟩,chosen,_,cost,_,stack,_,rest,_,output,rfl⟩ := hit
    exact ⟨q,member,_,pay_more header extraN,(r,args),chosen,_,spend_more cost extraN,
      _,spend_more stack extraSlots,_,fill_more extraN (fun h => ih h) rest,_,
      charge_more output 0 extraN,rfl⟩

#print axioms charge_more
#print axioms pay_more
#print axioms derive_more
end No.Coverage.Schedule.Fold
