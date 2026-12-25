import HoasSchedule

/- A concrete interpretation of the STLC fields of a ground substitution.
   Even symbols below 2*names.length denote registered heads. Subsequent
   even symbols refer to a finite table of canonical syntax supplied with
   the derivations. Odd symbols retain the schedule's natural literals.
   The table entries never occur in templates read from schedule text. -/
namespace No.Stlc.Hoas
open No.Core No.Coverage
open No.Coverage.Schedule (Closed vars)

deriving instance DecidableEq for Raw

def rigid (names : List String) (tag : String) := P.symbol (2 * names.idxOf tag)

def box (names : List String) (table : List Raw) (x : Raw) :=
  P.symbol (2 * (names.length + table.idxOf x))

private def termTags := ["lit","lam","app"]
private def typingTags := ["ofLit","ofLam","ofApp","base","arr","of","tm"]
def termNames (names : List String) := termTags.all names.contains
def validNames (names : List String) := termNames names && typingTags.all names.contains

-- The projection retains implicit arguments. The canonical HOAS proof
-- records them in its typing indices, leaving only explicit arguments.
private def constructor : String → Raw
  | "lit" => .lit
  | "lam" => .lam
  | "app" => .app
  | "ofLit" => .abs .ofLit
  | "ofLam" => .abs (.abs (.abs .ofLam))
  | "ofApp" => .abs (.abs (.abs (.abs .ofApp)))
  | _ => .invalid

def symbols (names : List String) (table : List Raw) (i : Nat) : Raw :=
  if i % 2 = 1 then .num (i / 2)
  else match names[i/2]? with
    | some tag => constructor tag
    | none => table[i/2 - names.length]?.getD .invalid

def quoteTm (names : List String) (table : List Raw) : Term → P
  | .var i => box names table (.var (object i))
  | .num n => .app (rigid names "lit") (.symbol (2*n+1))
  | .lam t => .app (rigid names "lam") (box names table (.abs (encode (liftIndex object) t)))
  | .app m n => .app (.app (rigid names "app") (quoteTm names table m)) (quoteTm names table n)
  | _ => box names table .invalid

def atomsTm : Term → List Raw
  | .var i => [.var (object i)]
  | .num _ => []
  | .lam t => [.abs (encode (liftIndex object) t)]
  | .app m n => atomsTm m ++ atomsTm n
  | _ => [.invalid]

def quoteTp (names : List String) : Tp → P
  | .base => rigid names "base"
  | .arr a b => .app (.app (rigid names "arr") (quoteTp names a)) (quoteTp names b)

def quoteOf (names : List String) (table : List Raw) {Γ t a} : Of Γ t a → P
  | .hyp (i:=i) _ => box names table (.var (i*2))
  | .lit (n:=n) => .app (rigid names "ofLit") (.symbol (2*n+1))
  | .lam (a:=a) (b:=b) (t:=t) db =>
    .app (.app (.app (.app (rigid names "ofLam") (quoteTp names a))
      (box names table (.abs (encode (liftIndex object) t)))) (quoteTp names b))
      (box names table (.abs (.abs (proof db))))
  | .app (m:=m) (a:=a) (b:=b) (n:=n) f x =>
    .app (.app (.app (.app (.app (.app (rigid names "ofApp") (quoteTm names table m))
      (quoteTp names a)) (quoteTp names b)) (quoteTm names table n))
      (quoteOf names table f)) (quoteOf names table x)

def atomsOf {Γ t a} : Of Γ t a → List Raw
  | .hyp (i:=i) _ => [.var (i*2)]
  | .lit => []
  | .lam (t:=t) db => [.abs (encode (liftIndex object) t), .abs (.abs (proof db))]
  | .app (m:=m) (n:=n) f x => atomsTm m ++ atomsTm n ++ atomsOf f ++ atomsOf x

private theorem lookup {α : Type} [DecidableEq α] {x : α} {xs : List α} (h : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y; simp
    · rw [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq]
      exact ih (List.mem_cons.mp h |>.resolve_left (Ne.symm eq))

variable {names : List String} {table : List Raw}

theorem interpret_box {x} (h : x ∈ table) :
    interpret (symbols names table) (box names table x) = x := by
  simp [interpret,symbols,box,lookup h]

private theorem interpret_rigid {s} (h : s ∈ names) :
    interpret (symbols names table) (rigid names s) = constructor s := by
  simp [interpret,symbols,rigid,lookup h]

private theorem numeral (n : Nat) :
    interpret (symbols names table) (.symbol (2*n+1)) = .num n := by
  have eq : (2*n+1)/2 = n := by omega
  rw [interpret,symbols,if_pos (by omega),eq]

theorem interpret_term (ok : termNames names = true) (t : Term)
    (available : ∀ x ∈ atomsTm t, x ∈ table) :
    interpret (symbols names table) (quoteTm names table t) = encode object t := by
  have yes {s} (h : s ∈ termTags) : s ∈ names :=
    List.contains_iff.mp (List.all_eq_true.mp ok s h)
  induction t with
  | num n =>
    rw [quoteTm,interpret,interpret_rigid (yes (by decide)),numeral]
    rfl
  | lam t =>
    rw [quoteTm,interpret,interpret_rigid (yes (by decide)),interpret_box (available _ (by simp [atomsTm]))]
    rfl
  | app m n l r =>
    simp only [atomsTm,List.forall_mem_append] at available
    rw [quoteTm,interpret,interpret,interpret_rigid (yes (by decide)),l available.1,r available.2]
    rfl
  | _ => exact interpret_box (available _ (by simp [atomsTm]))

theorem interpret_tm (ok : validNames names = true) (t : Term)
    (available : ∀ x ∈ atomsTm t, x ∈ table) :
    interpret (symbols names table) (quoteTm names table t) = encode object t :=
  interpret_term (Bool.and_eq_true_iff.mp ok).1 t available

theorem interpret_of (ok : validNames names = true) {Γ t a} (d : Of Γ t a)
    (available : ∀ x ∈ atomsOf d, x ∈ table) :
    interpret (symbols names table) (quoteOf names table d) = proof d := by
  have yes {s} (h : s ∈ typingTags) : s ∈ names :=
    List.contains_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 s h)
  induction d with
  | hyp => exact interpret_box (available _ (by simp [atomsOf]))
  | lit =>
    rw [quoteOf,interpret,interpret_rigid (yes (by decide))]
    rfl
  | lam db =>
    simp only [quoteOf,interpret]
    rw [interpret_rigid (yes (by decide)),
      interpret_box (available (.abs (.abs (proof db))) (by simp [atomsOf]))]
    rfl
  | app _ _ l r =>
    simp only [atomsOf,List.forall_mem_append] at available
    simp only [quoteOf,interpret]
    rw [interpret_rigid (yes (by decide)),l available.1.2,r available.2]
    rfl

theorem closed_tm (names table t) : Closed (quoteTm names table t) := by
  induction t <;> simp_all [Closed,quoteTm,vars,rigid,box]

theorem closed_tp (names a) : Closed (quoteTp names a) := by
  induction a <;> simp_all [Closed,quoteTp,vars,rigid]

theorem closed_of (names table) {Γ t a} (d : Of Γ t a) : Closed (quoteOf names table d) := by
  have tm (m) : vars (quoteTm names table m) = [] := closed_tm _ _ _
  have tp (b) : vars (quoteTp names b) = [] := closed_tp _ _
  induction d <;> simp_all [Closed,quoteOf,vars,rigid,box]

#print axioms interpret_box
#print axioms interpret_tm
#print axioms interpret_of
#print axioms closed_of
end No.Stlc.Hoas
