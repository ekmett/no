import Levels

/- Evidence variables count only term binders. The production telescope
   counts both type and term binders. Insert a grade-zero binder at each
   type abstraction and reindex references before computing levels. -/
namespace No.Levels
open No.Core No.Usage No.Quantitative
open No.Kernel (Grade)

abbrev Context := List (Option Grade)
def full (ctx : Context) := ctx.map (fun q => q.getD .zero)
def terms (ctx : Context) := ctx.filterMap id

def reindex : Context → Nat → Nat
  | [], i => i
  | none::cs, i => reindex cs i + 1
  | some _::_, 0 => 0
  | some _::cs, i+1 => reindex cs i + 1

theorem position (cs : Context) (i : Nat) :
    (full cs)[reindex cs i]? = (terms cs)[i]? := by
  induction cs generalizing i with
  | nil => simp [full,terms]
  | cons q cs ih =>
    cases q with
    | none => simpa [full,terms,reindex] using ih i
    | some q =>
      cases i with
      | zero => rfl
      | succ i => simpa [full,terms,reindex] using ih i

theorem rankEq (cs : Context) (i : Nat) :
    ((full cs).take (reindex cs i)).countP linear = ((terms cs).take i).countP linear := by
  induction cs generalizing i with
  | nil => simp [full,terms]
  | cons q cs ih =>
    cases q with
    | none => simpa [full,terms,reindex,linear] using ih i
    | some q =>
      cases i with
      | zero => rfl
      | succ i => simp [full,terms,reindex] at ih ⊢; rw [List.countP_cons,List.countP_cons,ih]

theorem lookup_eq (cs : Context) (i : Nat) :
    lookup (full cs) (reindex cs i) = lookup (terms cs) i := by
  unfold lookup
  rw [position,rankEq]

def argument : Grade → Steps → Steps
  | .zero, x => .erased x
  | .one, x => x
  | .many, x => .many x

theorem argument_eq (gs : List Grade) (q : Grade) (s : Steps) :
    compact gs (argument q s) = arg q (compact gs s) := by cases q <;> rfl


def trace (cs : Context) (goal : Ty) : Evidence → Steps
  | .var i => .ref (reindex cs i)
  | .num _ | .decide => .skip
  | .introTy t =>
    match goal with
    | .allTy b => .lam .zero (trace (none::cs) b t)
    | _ => .blocked
  | .elimTy b _ t => trace cs (.allTy b) t
  | .hide s n =>
    match goal with
    | .neg (.allTy b) => trace cs (.neg (inst b s)) n
    | _ => .blocked
  | .openTy b p h =>
    .seq (trace cs (.neg (.allTy b)) p) (trace cs (.allTy (.arr (.neg b) (raiseTy goal))) h)
  | .lam t =>
    match goal with
    | .arr _ b q => .lam q (trace (some q::cs) b t)
    | _ => .blocked
  | .app q a f x => .seq (trace cs (.arr a goal q) f) (argument q (trace cs a x))
  | .pair l r =>
    match goal with
    | .both a b => .alt (trace cs a l) (trace cs b r)
    | _ => .blocked
  | .fst b p => trace cs (.both goal b) p
  | .snd a p => trace cs (.both a goal) p
  | .inl x =>
    match goal with
    | .neg (.both (.neg a) (.neg _)) => trace cs a x
    | _ => .blocked
  | .inr y =>
    match goal with
    | .neg (.both (.neg _) (.neg b)) => trace cs b y
    | _ => .blocked
  | .cases a b s l r => .seq (trace cs (either a b) s)
      (.alt (trace cs (.arr a goal) l) (trace cs (.arr b goal) r))
  | .counter x n =>
    match goal with
    | .neg (.arr a b q) => .seq (argument q (trace cs a x)) (trace cs (.neg b) n)
    | _ => .blocked
  | .unpack q a b s h => .seq (trace cs (.neg (.arr a b q)) s)
      (trace cs (.arr a (.arr (.neg b) goal) q) h)
  | .cut a x n => .seq (trace cs a x) (trace cs (.neg a) n)
  | .convert a e => trace cs a e

@[simp] theorem full_type (cs : Context) : full (none::cs) = .zero :: full cs := rfl
@[simp] theorem terms_type (cs : Context) : terms (none::cs) = terms cs := rfl
@[simp] theorem full_term (q : Grade) (cs : Context) :
    full (some q::cs) = q :: full cs := rfl
@[simp] theorem terms_term (q : Grade) (cs : Context) :
    terms (some q::cs) = q :: terms cs := rfl

theorem trace_eq (e : Evidence) (cs : Context) (goal : Ty) :
    compact (full cs) (trace cs goal e) = flow (terms cs) goal e := by
  induction e generalizing cs goal <;>
    simp only [trace,flow,compact,argument_eq,lookup_eq, *] <;>
    first | rfl | split <;> simp only [compact,argument_eq, *] <;> try rfl

  · rename_i body ih _ b
    exact ih (none::cs) b
  · rename_i body ih _ _ b q
    exact congrArg (scope q) (ih (some q::cs) b)

def accepts (goal : Ty) (e : Evidence) :=
  check [] goal e && decide (exec [] (trace [] goal e) [] = some [])

theorem accepts_eq (goal : Ty) (e : Evidence) : accepts goal e = closed goal e := by
  have h := same (trace [] goal e) (full []) [] (by simp)
  rw [trace_eq] at h
  change exec [] (trace [] goal e) [] = (run (flow [] goal e) []).map (live []) at h
  unfold accepts closed verify
  rw [h]
  cases hr : run (flow [] goal e) [] with
  | none => simp
  | some r =>
    have nil : r = [] := List.eq_nil_of_length_eq_zero (length_run hr)
    simp [nil]

theorem derives {goal e} (h : accepts goal e = true) : Has [] (erase e) goal :=
  Quantitative.derives ((accepts_eq goal e) ▸ h)

theorem rejects_void (e : Evidence) : accepts .void e = false := by
  rw [accepts_eq,Quantitative.rejects_void]

#print axioms position
#print axioms lookup_eq
#print axioms trace_eq
#print axioms accepts_eq
#print axioms derives
#print axioms rejects_void
end No.Levels
