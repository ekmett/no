import EliminatorUsage

/- Summarize the actual checker flow. Leave free reads in order,
   including duplicates, so distinct operands can contribute to one
   exact-use constraint. Only quantity-one binders occupy slots. -/
namespace No.LFRelative
open Kernel (Grade)
open Usage (Flow Counts run units)
open Eliminators (Telescope)
open Quantitative (arg scope)
open Footprint (Uses)
set_option autoImplicit false

private def outer (xs : List Nat) :=
  xs.filterMap fun
    | 0 => none
    | j+1 => some j

-- An erased argument skips its entire body. A reusable one can bind
-- and consume local slots, but cannot read any surrounding linear slot.
-- Additive arms have to leave identical residuals, regardless of order.
def footprint : Flow → Option (List Nat)
  | .skip | .erased _ => some []
  | .read i => some [i]
  | .blocked => none
  | .many b => if footprint b = some [] then some [] else none
  | .seq a b => return (← footprint a) ++ (← footprint b)
  | .alt a b => do
    let xs ← footprint a
    let ys ← footprint b
    guard (xs.Perm ys)
    return xs
  | .bind b => do
    let xs ← footprint b
    guard (xs.count 0 = 1)
    return outer xs

def reads (q : Grade) (u : Flow) := footprint (arg q u)

def wrap (bs : Telescope) (u : Flow) :=
  bs.foldr (fun b f => scope b.1 f) u

private def counts (xs : List Nat) : Counts := fun i => xs.count i

private theorem counts_nil : counts [] = Footprint.zero := by
  funext i; simp [counts,Footprint.zero]

private theorem counts_one (i : Nat) : counts [i] = Footprint.singleton i := by
  funext j
  rw [counts,List.count_singleton,Footprint.singleton]
  by_cases h : i = j
  · subst j; simp
  · simp [h,Ne.symm h]

private theorem counts_add (xs ys : List Nat) :
    counts (xs ++ ys) = Footprint.merge (counts xs) (counts ys) := by
  funext i; exact List.count_append

private theorem counts_outer (xs : List Nat) :
    counts (outer xs) = Footprint.lower (counts xs) := by
  funext i
  simp only [Footprint.lower,counts,outer]
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    cases j <;> simp [List.count_cons,ih]

private theorem complete {f : Flow} {v : Counts} (ok : Uses f v) :
    ∃ xs, footprint f = some xs ∧ counts xs = v := by
  induction ok with
  | skip | erased => exact ⟨[],rfl,counts_nil⟩
  | read => exact ⟨_,rfl,counts_one _⟩
  | seq _ _ _ l r =>
    obtain ⟨xs,left,rfl⟩ := l
    obtain ⟨ys,right,rfl⟩ := r
    exact ⟨_,by simp only [footprint,left,right,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def],counts_add xs ys⟩
  | alt _ _ l r =>
    obtain ⟨xs,left,rfl⟩ := l
    obtain ⟨ys,right,eq⟩ := r
    have perm : xs.Perm ys := List.perm_iff_count.mpr (congrFun eq.symm)
    exact ⟨xs,by simp [footprint,left,right,guard,perm],rfl⟩
  | many _ h =>
    obtain ⟨xs,body,eq⟩ := h
    have empty := List.perm_nil.mp (List.perm_iff_count.mpr
      (congrFun (eq.trans counts_nil.symm)))
    subst xs
    exact ⟨[],by simp [footprint,body],counts_nil⟩
  | bind _ fresh h =>
    obtain ⟨xs,body,rfl⟩ := h
    change xs.count 0 = 1 at fresh
    exact ⟨outer xs,by simp [footprint,body,guard,fresh],counts_outer xs⟩

private theorem supply {f : Flow} {xs : List Nat} (hit : footprint f = some xs)
    (once : ∀ i, counts xs i ≤ 1) : Uses f (counts xs) := by
  induction f generalizing xs with
  | skip | erased => cases hit; rw [counts_nil]; exact by constructor
  | read => cases hit; rw [counts_one]; exact .read
  | blocked => contradiction
  | seq a b l r =>
    rw [footprint] at hit
    obtain ⟨ys,left,ok⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨zs,right,last⟩ := Option.bind_eq_some_iff.mp ok
    cases last
    rw [counts_add] at once ⊢
    simp only [Footprint.merge] at once
    exact .seq (l left (by intro j; have := once j; omega))
      (r right (by intro j; have := once j; omega)) (by intro j; have := once j; omega)
  | alt a b l r =>
    simp [footprint,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨ys,left,zs,right,perm,rfl⟩ := hit
    have eq : counts ys = counts zs := funext perm.count_eq
    refine .alt (l left once) ?_
    rw [eq] at once ⊢
    exact r right once
  | many b ih =>
    rw [footprint] at hit
    split at hit
    · rename_i body
      cases hit
      have ok := ih body once
      rw [counts_nil] at ok ⊢
      exact .many ok
    · contradiction
  | bind b ih =>
    simp [footprint,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨ys,body,fresh,rfl⟩ := hit
    rw [counts_outer] at once ⊢
    change counts ys 0 = 1 at fresh
    exact .bind (ih body (by rintro (_|i); exact Nat.le_of_eq fresh; exact once i)) fresh

private theorem bind_iff (b : Flow) (r s : Usage.Env) :
    run (.bind b) r = some s ↔ run b (true::r) = some (false::s) :=
  ⟨Usage.open_binder,fun h => by simp [run,h]⟩

theorem wrap_iff (bs : Telescope) (b : Flow) (n : Nat) :
    run (wrap bs b) (List.replicate n true) = some (List.replicate n false) ↔
    let m := n + bs.countP (fun x => x.1 == .one)
    run b (List.replicate m true) = some (List.replicate m false) := by
  induction bs generalizing n with
  | nil => simp [wrap]
  | cons x xs ih =>
    obtain ⟨q,a⟩ := x
    cases q with
    | one =>
      change run (.bind (wrap xs b)) _ = _ ↔ _
      rw [bind_iff,← List.replicate_succ,← List.replicate_succ,ih]
      simp [Nat.add_assoc,Nat.add_comm 1]
    | _ => simpa [wrap,scope] using ih n

theorem full_iff {b : Flow} {xs : List Nat} (hit : footprint b = some xs) (n : Nat) :
    run b (List.replicate n true) = some (List.replicate n false) ↔
      xs.Perm (List.range n) := by
  have full : Footprint.full n = counts (List.range n) := by
    funext i
    rw [counts,List.count_range]
    by_cases h : i < n <;> simp [Footprint.full,units,h]
  rw [Footprint.exhausts,full,List.perm_iff_count]
  constructor
  · intro uses
    obtain ⟨ys,found,eq⟩ := complete uses
    cases Option.some.inj (hit.symm.trans found)
    exact congrFun eq
  · intro eq
    have same : counts xs = counts (List.range n) := funext eq
    rw [← same]
    apply supply hit
    rw [same]
    intro i
    rw [counts,List.count_range]
    split <;> decide

theorem combined (head : Flow) (hs : List Nat) (init : footprint head = some hs)
    (vs : List (Grade × Flow × List Nat))
    (valid : ∀ v ∈ vs, reads v.1 v.2.1 = some v.2.2) :
    footprint (vs.foldl (fun a v => .seq a (arg v.1 v.2.1)) head) =
      some (hs ++ vs.flatMap (fun v => v.2.2)) := by
  induction vs generalizing head hs with
  | nil => simp [init]
  | cons v vs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp valid
    unfold reads at first
    have step : footprint (.seq head (arg v.1 v.2.1)) = some (hs ++ v.2.2) := by
      simp [footprint,init,first]
    rw [List.foldl_cons,ih _ _ step rest,List.flatMap_cons,List.append_assoc]

theorem run_with_head (bs : Telescope) (head : Flow) (hs : List Nat)
    (init : footprint head = some hs) (vs : List (Grade × Flow × List Nat))
    (valid : ∀ v ∈ vs, reads v.1 v.2.1 = some v.2.2) :
    run (wrap bs (vs.foldl (fun a v => .seq a (arg v.1 v.2.1)) head)) [] = some [] ↔
      (hs ++ vs.flatMap (fun v => v.2.2)).Perm
        (List.range (bs.countP fun b => b.1 == .one)) := by
  refine (wrap_iff bs _ 0).trans ?_
  rw [Nat.zero_add]
  exact full_iff (combined head hs init vs valid) _

theorem run_iff (bs : Telescope) (vs : List (Grade × Flow × List Nat))
    (valid : ∀ v ∈ vs, reads v.1 v.2.1 = some v.2.2) :
    run (wrap bs (vs.foldl (fun a v => .seq a (arg v.1 v.2.1)) .skip)) [] = some [] ↔
      (vs.flatMap (fun v => v.2.2)).Perm (List.range (bs.countP fun b => b.1 == .one)) :=
  run_with_head bs .skip [] rfl vs valid

private theorem same {r s : Usage.Env} (size : r.length = s.length)
    (agree : ∀ i, units r i = units s i) : r = s := by
  apply List.ext_getElem size
  intro i hr hs
  have eq := agree i
  simp only [units,List.getElem?_eq_getElem hr,List.getElem?_eq_getElem hs] at eq
  cases a : r[i] <;> cases b : s[i] <;> simp [a,b] at eq ⊢

/-- For an arbitrary open context, the summary accounts for each
    physical slot. The residual also retains exhausted slots in place. -/
theorem residual_iff (f : Flow) (r s : Usage.Env) :
    run f r = some s ↔ ∃ xs, footprint f = some xs ∧ s.length = r.length ∧
      ∀ i, xs.count i + units s i = units r i := by
  constructor
  · intro hit
    obtain ⟨x,used,fit⟩ := Footprint.extract hit
    obtain ⟨xs,ok,rfl⟩ := complete used
    obtain ⟨t,replayed,len⟩ := Footprint.runs used fit
    cases Option.some.inj (hit.symm.trans replayed)
    exact ⟨xs,ok,len,Usage.balance hit used.path⟩
  · rintro ⟨xs,ok,len,paid⟩
    have fit : Footprint.fits r (counts xs) := by
      intro i
      rw [counts,← paid i]
      exact Nat.le_add_right _ _
    have used := supply ok fun i => Nat.le_trans (fit i)
      (show units r i ≤ 1 by unfold units; split <;> decide)
    obtain ⟨t,replayed,size⟩ := Footprint.runs used fit
    have eq := same (size.trans len.symm) fun i =>
      Nat.add_left_cancel ((Usage.balance replayed used.path i).trans (paid i).symm)
    exact eq ▸ replayed

theorem reads_iff (q : Grade) (f : Flow) (r s : Usage.Env) :
    run (arg q f) r = some s ↔ ∃ xs, reads q f = some xs ∧ s.length = r.length ∧
      ∀ i, xs.count i + units s i = units r i :=
  residual_iff ..

private theorem summary (args : List (Grade × Flow)) (head : Flow) :
    footprint (args.foldl (fun a v => .seq a (arg v.1 v.2)) head) = do
      let hs ← footprint head
      let rs ← args.mapM (fun v => reads v.1 v.2)
      return hs ++ rs.flatten := by
  induction args generalizing head with
  | nil => cases hit : footprint head <;> simp [hit]
  | cons v args ih =>
    rw [List.foldl_cons,ih,List.mapM_cons]
    simp [footprint,reads,Option.bind_assoc,Option.bind_eq_bind,List.append_assoc]

/-- Starting just with the head and typed operands, every successful
    caller yields the summaries of all its ports. Conversely their
    combined multiset must use each linear input exactly once. -/
theorem caller_iff (bs : Telescope) (head : Flow) (args : List (Grade × Flow)) :
    run (wrap bs (args.foldl (fun a v => .seq a (arg v.1 v.2)) head)) [] = some [] ↔
      ∃ hs rs, footprint head = some hs ∧ args.mapM (fun v => reads v.1 v.2) = some rs ∧
        (hs ++ rs.flatten).Perm (List.range (bs.countP fun b => b.1 == .one)) := by
  refine (wrap_iff bs _ 0).trans ?_
  rw [Nat.zero_add]
  constructor
  · intro success
    obtain ⟨xs,hit,_⟩ := complete ((Footprint.exhausts _ _).mp success)
    have p := (full_iff hit _).mp success
    rw [summary] at hit
    obtain ⟨hs,init,step⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨rs,rest,eq⟩ := Option.bind_eq_some_iff.mp step
    cases eq
    exact ⟨hs,rs,init,rest,p⟩
  · rintro ⟨hs,rs,init,rest,p⟩
    exact (full_iff (by rw [summary,init,rest]; rfl) _).mpr p

#print axioms full_iff
#print axioms combined
#print axioms wrap_iff
#print axioms run_with_head
#print axioms run_iff
#print axioms residual_iff
#print axioms reads_iff
#print axioms caller_iff
end No.LFRelative
