import IndexedUsage
import UseCount

/- The tape counts all grade-one binders together. A variable in
   evidence instead counts only the binders of its lexical kind. -/
namespace No.PlanTree
open Index
open Kernel (Grade)

private abbrev Var := Kind × Nat

private def shift (k : Kind) (v : Var) : Var :=
  (v.1, if k = v.1 then v.2+1 else v.2)

-- Crossing any binder can change the de Bruijn index. Only a linear
-- binder occupies a tape address.
def locate : Grades → Nat → Option (Kind × Nat)
  | [], _ => none
  | (k,q)::gs, j =>
    if q = .one then
      match j with
      | 0 => some (k,0)
      | j+1 => (locate gs j).map (shift k)
    else (locate gs j).map (shift k)

private theorem shift_iff (k w : Kind) (i : Nat) (a : Option Var) :
    a.map (shift k) = some (w,i) ↔
      (k = w → i ≠ 0) ∧ a = some (w, if k = w then i-1 else i) := by
  cases a with
  | none => simp
  | some v =>
    obtain ⟨u,l⟩ := v
    simp [shift]
    grind

private theorem use_bound {gs k i n m} (h : use k gs i n = .read m) : n ≤ m := by
  induction gs generalizing i n with
  | nil => cases h
  | cons g gs ih =>
    obtain ⟨w,q⟩ := g
    simp only [use] at h
    split at h
    · cases q <;> simp_all
    · exact Nat.le_trans (by split <;> omega) (ih h)

theorem locate_iff (gs : Grades) (k : Kind) (i j n : Nat) :
    locate gs j = some (k,i) ↔ use k gs i n = .read (n+j) := by
  induction gs generalizing i j n with
  | nil => simp [locate,use]
  | cons g gs ih =>
    obtain ⟨w,q⟩ := g
    by_cases hit : w = k ∧ i = 0
    · obtain ⟨rfl,rfl⟩ := hit
      cases q <;> cases j <;> simp [locate,shift,use] <;> grind
    have guard : (decide (w = k) && decide (i = 0)) = false := by simp; grind
    have nz : w = k → i ≠ 0 := by grind
    simp only [locate,use,guard]
    simp only [Bool.false_eq_true,if_false]
    by_cases live : q = .one
    · rw [if_pos live,if_pos live]
      cases j with
      | zero =>
        rw [Nat.add_zero]
        constructor
        · rintro ⟨⟩; exact False.elim (hit ⟨rfl,rfl⟩)
        · intro h; have := use_bound h; omega
      | succ j =>
        change (locate gs j).map (shift w) = _ ↔ _
        rw [Nat.add_comm j 1, ← Nat.add_assoc, ← ih, shift_iff, and_iff_right nz]
    · rw [if_neg live, if_neg live, ← ih, shift_iff, and_iff_right nz]

-- An index variable is checked in the natural namespace. A proof
-- variable must have the corresponding type in the object context.
private def Good (objects : List Ty) (indices : Nat) (a : Ty) : Var → Prop
  | (.proof,i) => objects[i]? = some a
  | (.index,i) => i < indices ∧ a = .base .nat
  | _ => False

private def Ranked (locals objects : List Ty) (gs : Grades) (indices : Nat) : Prop :=
  ∀ j : Nat, Option.Rel (Good objects indices) locals[j]? (locate gs j)

structure Scope where
  locals : List Ty
  objects : List Ty
  globals : List Ty
  grades : Grades
  motives : Nat
  types : Nat
  indices : Nat
  rank : Ranked locals objects grades indices

def Scope.context (s : Scope) := s.objects ++ s.globals

def outer (globals : List Ty) : Scope :=
  ⟨[],[],globals,signature globals,0,0,0,by
    intro j
    have empty : locate (signature globals) j = none := by
      induction globals with
      | nil => rfl
      | cons x xs ih => simp [signature,locate] at *; exact ih
    simp only [empty,List.getElem?_nil]
    exact .none⟩

def Scope.obj (s : Scope) (a : Ty) : Scope :=
  ⟨a::s.locals,a::s.objects,s.globals,(.proof,.one)::s.grades,
    s.motives,s.types,s.indices,by
    intro j
    cases j with
    | zero => exact .some rfl
    | succ j =>
      simp only [List.getElem?_cons_succ,locate,if_true]
      have valid := s.rank j
      generalize s.locals[j]? = t, locate s.grades j = v at valid ⊢
      cases valid with
      | none => exact .none
      | @some t v h =>
        apply Option.Rel.some
        obtain ⟨k,i⟩ := v
        cases k <;> simp_all [shift,Good]⟩

private theorem under {s : Scope} {k : Kind} (other : k ≠ .proof)
    (f : Ty → Ty) (nat : f (.base .nat) = .base .nat)
    (q : Grade) (n : Nat) (enabled : q = .one → k = .index)
    (indices : n = if k = .index then s.indices+1 else s.indices) :
    Ranked (if q = .one then .base .nat :: s.locals.map f else s.locals.map f)
      (s.objects.map f) ((k,q)::s.grades) n := by
  intro j
  have move (i : Nat) : Option.Rel (Good (s.objects.map f) n)
      (s.locals.map f)[i]? ((locate s.grades i).map (shift k)) := by
    rw [List.getElem?_map]
    have valid := s.rank i
    generalize s.locals[i]? = t, locate s.grades i = v at valid ⊢
    cases valid with
    | none => exact .none
    | @some a v h =>
      apply Option.Rel.some
      obtain ⟨r,l⟩ := v
      cases r <;> simp [Good,shift,other] at h ⊢
      · rw [indices,h.2,nat]
        by_cases eq : k = .index <;> simp [eq,h.1]
      · simp [h]
  by_cases live : q = .one
  · simp only [if_pos live,locate]
    cases j with
    | zero =>
      apply Option.Rel.some
      simp [Good,enabled live,indices]
    | succ j => exact move j
  · simpa [locate,live] using move j

def Scope.underType (s : Scope) : Scope :=
  ⟨s.locals.map weakenTy,s.objects.map weakenTy,s.globals.map weakenTy,
    (.typeVar,.zero)::s.grades,s.motives,s.types+1,s.indices,
    under (s:=s) (k:=.typeVar) (by decide) weakenTy rfl .zero _ (by simp) rfl⟩

def Scope.underMotive (s : Scope) : Scope :=
  ⟨s.locals.map weakenMotive,s.objects.map weakenMotive,s.globals.map weakenMotive,
    (.motive,.zero)::s.grades,s.motives+1,s.types,s.indices,
    under (s:=s) (k:=.motive) (by decide) weakenMotive rfl .zero _ (by simp) rfl⟩

def Scope.underIndex (s : Scope) (q : Grade) : Scope :=
  ⟨if q = .one then .base .nat :: s.locals.map weaken else s.locals.map weaken,
    s.objects.map weaken,s.globals.map weaken,(.index,q)::s.grades,
    s.motives,s.types,s.indices+1,
    under (s:=s) (k:=.index) (by decide) weaken rfl q _ (by simp) rfl⟩

-- The body of a valid port always uses one of the two variable arms.
-- The fallback has no address.
def Scope.read (s : Scope) (j : Nat) : Proof :=
  match locate s.grades j with
  | some (.proof,i) => .localVar i
  | some (.index,i) => .natural (.var i)
  | _ => .decide

def Scope.address (s : Scope) (e : Proof) : Option Nat :=
  match e with
  | .localVar _ | .natural (.var _) =>
    match e.flow s.grades with
    | .read j => some j
    | _ => none
  | _ => none

def Result (s : Scope) (goal : Ty) (e : Proof) (x : UseCount.Pair) :=
  e.fitsIn s.motives s.types s.indices = true ∧ Index.check s.context goal e = true ∧
    UseCount.Cert (e.flow s.grades) x

def Complete (s : Scope) (a : Ty) (e : Proof) :=
  Result s a e ⟨2^s.locals.length-1,s.locals.length⟩

theorem port {s : Scope} {a j} (hit : s.locals[j]? = some a) :
    Result s a (s.read j) ⟨2^j,1⟩ ∧ s.address (s.read j) = some j := by
  have valid := s.rank j
  rw [hit] at valid
  generalize eq : locate s.grades j = v at valid
  cases valid with
  | @some _ v h =>
    obtain ⟨k,i⟩ := v
    have found := (locate_iff _ _ _ _ 0).mp eq
    rw [Nat.zero_add] at found
    cases k <;> simp [Good] at h
    · obtain ⟨inside,rfl⟩ := h
      simp [Result,Scope.read,eq,Scope.address,Proof.fitsIn,Ix.fits,inside,Index.check,
        Proof.flow,Ix.flow,found,UseCount.Cert.read]
    · have inside := (List.getElem?_eq_some_iff.mp h).choose
      have ctx : s.context[i]? = some a := (List.getElem?_append_left inside).trans h
      simp [Result,Scope.read,eq,Scope.address,Proof.fitsIn,Index.check,ctx,Proof.flow,
        found,UseCount.Cert.read]

-- Only a linear proof or natural variable can stand for an address.
-- Reusable globals, erased indices and compound expressions never do.
theorem address_iff {s : Scope} {j : Nat} {e : Proof} :
    s.address e = some j ↔ j < s.locals.length ∧ s.read j = e := by
  constructor
  · intro hit
    have flow : e.flow s.grades = .read j := by
      unfold Scope.address at hit
      split at hit <;> try contradiction
      all_goals split at hit <;> cases hit <;> assumption
    have locate_at {k i} (h : use k s.grades i 0 = .read j) :
        j < s.locals.length ∧ locate s.grades j = some (k,i) := by
      have loc := (locate_iff s.grades k i j 0).mpr (by simpa using h)
      refine ⟨?_,loc⟩
      have valid := s.rank j
      rw [loc] at valid
      by_cases possible : j < s.locals.length
      · exact possible
      rw [List.getElem?_eq_none (by omega)] at valid
      cases valid
    cases e with
    | localVar i =>
      obtain ⟨inside,pos⟩ := locate_at (k:=.proof) (i:=i) flow
      simp [inside,Scope.read,pos]
    | natural x =>
      cases x <;> try contradiction
      rename_i i
      obtain ⟨inside,pos⟩ := locate_at (k:=.index) (i:=i) flow
      simp [inside,Scope.read,pos]
    | _ => contradiction
  · rintro ⟨inside,rfl⟩
    exact (port (s:=s) (List.getElem?_eq_getElem inside)).2

#print axioms locate_iff
#print axioms port
#print axioms address_iff

end No.PlanTree
