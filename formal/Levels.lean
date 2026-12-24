import Quantitative

/- The executable LF checker keeps a set of available lexical levels.
   Usage.run keeps a bit for each linear binder, innermost first.
   The level representation below lists only the available levels in
   descending order, so ordinary list equality decides set equality. -/
namespace No.Levels
open No.Usage No.Quantitative
open No.Kernel (Grade)

abbrev Levels := List Nat
def keys : List Grade → Levels
  | [] => []
  | q::gs => if q = .one then gs.length :: keys gs else keys gs

theorem below {gs i} (h : i ∈ keys gs) : i < gs.length := by
  induction gs with
  | nil => simp [keys] at h
  | cons q gs ih =>
    simp only [keys] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact Nat.lt_succ_of_lt (ih h)
    · exact Nat.lt_succ_of_lt (ih h)

theorem descending (gs) : (keys gs).Pairwise (· > ·) := by
  induction gs with
  | nil => exact .nil
  | cons q gs ih =>
    rw [keys]; split
    · exact .cons (fun _ h => below h) ih
    · exact ih

theorem address {gs : List Grade} {i} (h : gs[i]? = some .one) :
    (keys gs)[(gs.take i).countP linear]? = some (gs.length - 1 - i) := by
  induction gs generalizing i with
  | nil => simp at h
  | cons q gs ih =>
    cases i with
    | zero =>
      simp at h
      subst q
      simp [keys]
    | succ i =>
      have hit := ih (by simpa using h)
      have eq : (q::gs).length - 1 - (i+1) = gs.length - 1 - i := by simp; omega
      rw [eq]
      cases q <;> simp [keys,linear] at hit ⊢ <;> exact hit

def live : Levels → Env → Levels
  | k::ks, true::bs => k :: live ks bs
  | _::ks, false::bs => live ks bs
  | _, _ => []

theorem subset {ks bs k} (h : k ∈ live ks bs) : k ∈ ks := by
  induction ks generalizing bs with
  | nil => simp [live] at h
  | cons x xs ih =>
    cases bs with
    | nil => simp [live] at h
    | cons b bs =>
      cases b
      · exact .tail _ (ih h)
      · rcases List.mem_cons.mp h with rfl | rest
        · exact .head _
        · exact .tail _ (ih rest)

theorem injective {ks : Levels} (nd : ks.Nodup) {bs cs : Env}
    (len : bs.length = cs.length) (fits : bs.length ≤ ks.length)
    (eq : live ks bs = live ks cs) : bs = cs := by
  induction ks generalizing bs cs with
  | nil => cases bs <;> cases cs <;> simp_all
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases bs with
    | nil => cases cs <;> simp_all
    | cons b bs =>
      cases cs with
      | nil => simp at len
      | cons c cs =>
        simp at len fits
        cases b <;> cases c <;> simp only [live,List.cons.injEq,true_and] at eq
        · rw [ih tail len fits eq]
        · exact False.elim (fresh (subset (bs:=bs) (by rw [eq]; simp)))
        · exact False.elim (fresh (subset (bs:=cs) (by rw [← eq]; simp)))
        · rw [ih tail len fits eq]

def remove (k : Nat) (s : Levels) : Option Levels :=
  if k ∈ s then some (s.erase k) else none

theorem read {ks : Levels} (nd : ks.Nodup) {i k} (hit : ks[i]? = some k) (bs : Env) :
    remove k (live ks bs) = (run (.read i) bs).map (live ks) := by
  induction ks generalizing i bs with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases bs with
    | nil => simp [remove, live,run]
    | cons b bs =>
      cases i with
      | zero =>
        simp at hit
        subst x
        have absent : k ∉ live xs bs := fun h => fresh (subset h)
        cases b <;> simp [live,remove,absent,run]
      | succ i =>
        have h : xs[i]? = some k := by simpa using hit
        have ne : k ≠ x := by
          obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
          exact fun same => fresh (eq.trans same ▸ List.getElem_mem lt)
        have step := ih tail h bs
        simp only [remove,run] at step
        cases b <;> simp [live,remove,run,ne,Ne.symm ne] <;>
          split at step <;> split at step <;> simp_all


theorem length_run {f bs cs} (h : run f bs = some cs) : cs.length = bs.length := by
  induction f generalizing bs cs with
  | skip | erased => simp [run] at h; simp [h]
  | blocked => contradiction
  | read =>
    simp only [run] at h
    split at h
    · cases h; simp
    · contradiction
  | seq _ _ ix iy =>
    obtain ⟨mid,hx,hy⟩ := Option.bind_eq_some_iff.mp h
    exact (iy hy).trans (ix hx)
  | alt _ _ ix _ =>
    obtain ⟨left,hx,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨right,_,ok⟩ := Option.bind_eq_some_iff.mp rest
    simp at ok
    exact ok.2 ▸ ix hx
  | bind _ ih =>
    obtain ⟨mid,hm,ok⟩ := Option.bind_eq_some_iff.mp h
    cases mid with
    | nil => contradiction
    | cons b rs =>
      cases b
      · change some rs = some cs at ok
        cases ok
        simpa using ih hm
      · contradiction
  | many => simp [run] at h; simp [h.2]

-- This trace retains the grade of every binder, including those with
-- no linear slot. Reference operands count all enclosing binders.
inductive Steps where
  | skip | blocked
  | ref (i : Nat)
  | seq (x y : Steps)
  | alt (x y : Steps)
  | lam (q : Grade) (body : Steps)
  | many (x : Steps)
  | erased (x : Steps)

def compact (gs : List Grade) : Steps → Flow
  | .skip => .skip
  | .blocked => .blocked
  | .ref i => lookup gs i
  | .seq x y => .seq (compact gs x) (compact gs y)
  | .alt x y => .alt (compact gs x) (compact gs y)
  | .lam q b => scope q (compact (q::gs) b)
  | .many x => .many (compact gs x)
  | .erased x => .erased (compact gs x)

def exec (gs : List Grade) : Steps → Levels → Option Levels
  | .skip, s | .erased _, s => some s
  | .blocked, _ => none
  | .ref i, s =>
    match gs[i]? with
    | some .one => remove (gs.length - 1 - i) s
    | some .many => some s
    | _ => none
  | .seq x y, s => (exec gs x s).bind (exec gs y)
  | .alt x y, s => do
    let a ← exec gs x s
    let b ← exec gs y s
    if a = b then some a else none
  | .lam q b, s => do
    let r ← exec (q::gs) b (if q = .one then gs.length::s else s)
    if gs.length ∈ r then none else some r
  | .many x, s => if exec gs x [] = some [] then some s else none

theorem absent (gs : List Grade) (bs : Env) : gs.length ∉ live (keys gs) bs :=
  fun h => Nat.lt_irrefl _ (below (subset h))

theorem fresh (gs : List Grade) : (keys gs).Nodup :=
  (descending gs).imp fun h => Nat.ne_of_gt h

@[simp] theorem empty (ks) : live ks [] = [] := by cases ks <;> rfl


theorem same (t : Steps) (gs : List Grade) (bs : Env) (fits : bs.length ≤ (keys gs).length) :
    exec gs t (live (keys gs) bs) = (run (compact gs t) bs).map (live (keys gs)) := by
  induction t generalizing gs bs with
  | skip | blocked | erased => rfl
  | ref i =>
    simp only [exec,compact,lookup]
    cases h : gs[i]? with
    | none => rfl
    | some q =>
      cases q with
      | one => exact read (fresh gs) (address h) bs
      | _ => rfl
  | seq x y ix iy =>
    rw [exec,compact,run,ix gs bs fits]
    cases h : run (compact gs x) bs with
    | none => rfl
    | some mid => exact iy gs mid (by rwa [length_run h])
  | alt x y ix iy =>
    rw [exec,compact,run,ix gs bs fits,iy gs bs fits]
    cases hx : run (compact gs x) bs with
    | none => rfl
    | some left =>
      cases hy : run (compact gs y) bs with
      | none => rfl
      | some right =>
        by_cases eq : left = right
        · subst right; simp
        · have neq : live (keys gs) left ≠ live (keys gs) right :=
            fun e => eq (injective (fresh gs) ((length_run hx).trans (length_run hy).symm)
              (by rwa [length_run hx]) e)
          simp [eq,neq]
  | many x ih =>
    have step := ih gs [] (by simp)
    rw [empty] at step
    rw [exec,compact,run,step]
    cases h : run (compact gs x) [] with
    | none => simp
    | some tail =>
      have nil : tail = [] := List.eq_nil_of_length_eq_zero (length_run h)
      simp [nil]
  | lam q body ih =>
    rw [exec,compact]
    cases q with
    | one =>
      have step := ih (.one::gs) (true::bs) (by simpa [keys])
      simp only [keys, if_true, live] at step
      simp only [scope, if_true, run, step]
      cases h : run (compact (.one::gs) body) (true::bs) with
      | none => rfl
      | some tail =>
        have len := length_run h
        cases tail with
        | nil => simp at len
        | cons flag rs => cases flag <;> simp [live,absent]
    | zero =>
      have step := ih (.zero::gs) bs (by simpa [keys])
      simp [keys] at step
      simp [scope,step]
      cases run (compact (.zero::gs) body) bs <;> simp [absent]
    | many =>
      have step := ih (.many::gs) bs (by simpa [keys])
      simp [keys] at step
      simp [scope,step]
      cases run (compact (.many::gs) body) bs <;> simp [absent]

#print axioms address
#print axioms descending
#print axioms same
end No.Levels
