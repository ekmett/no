import IntegerRows
import PlanSupport

/- A collection of scalar equations may isolate a live index even when
   no equation does so alone. Preserve open syntax by interpreting only
   mandatory, closed observations and replaying the original telescope. -/
namespace No.Pattern.Rigid.Linear
open Index

private abbrev Terms := List (Nat × Nat)

private def sum (ρ : Nat → Nat) : Terms → Nat
  | [] => 0
  | (i,c)::xs => c * ρ i + sum ρ xs

private theorem sum_append (ρ : Nat → Nat) (xs ys : Terms) :
    sum ρ (xs ++ ys) = sum ρ xs + sum ρ ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => cases x; simp [sum,ih,Nat.add_assoc]

private theorem cap_add {cap a b x y : Nat}
    (left : min cap a = min cap x) (right : min cap b = min cap y) :
    min cap (a+b) = min cap (x+y) := by omega

private theorem cap_mul {cap a b x y : Nat}
    (left : min cap a = min cap x) (right : min cap b = min cap y) :
    min cap (a*b) = min cap (x*y) := by
  rw [← Ix.cap_mul cap a b,left,Ix.cap_mul,Nat.mul_comm x b,
    ← Ix.cap_mul cap b x,right,Ix.cap_mul,Nat.mul_comm y x]

private structure Form where
  constant : Nat
  terms : Terms

private def value (ρ : Nat → Nat) (f : Form) := f.constant + sum ρ f.terms

-- All contributions are nonnegative. Saturating each coefficient
-- independently leaves every equality below the cap intact.
private def add (cap : Nat) (a b : Form) : Form :=
  ⟨min cap (a.constant+b.constant),a.terms ++ b.terms⟩

private def scale (cap k : Nat) (a : Form) : Form :=
  if k = 0 then ⟨0,[]⟩ else
    ⟨min cap (k*a.constant),a.terms.map fun (i,c) => (i,min cap (k*c))⟩

private def mul (cap : Nat) (a b : Form) : Option Form :=
  if a.terms.isEmpty then some (scale cap a.constant b)
  else if b.terms.isEmpty then some (scale cap b.constant a)
  else none

private theorem sum_scaled (cap k : Nat) (ρ : Nat → Nat) (xs : Terms) :
    min cap (sum ρ (xs.map fun (i,c) => (i,min cap (k*c)))) = min cap (k * sum ρ xs) := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    simp only [List.map_cons,sum,Nat.mul_add,← Nat.mul_assoc]
    exact cap_add (Ix.cap_mul ..) ih

private theorem scaled (cap k : Nat) (ρ : Nat → Nat) (f : Form) :
    min cap (value ρ (scale cap k f)) = min cap (k * value ρ f) := by
  by_cases zero : k = 0
  · simp [scale,zero,value,sum]
  simp only [value,scale,if_neg zero,Nat.mul_add]
  exact cap_add (by simp) (sum_scaled ..)

private theorem added (cap : Nat) (ρ : Nat → Nat) (a b : Form) :
    min cap (value ρ (add cap a b)) = min cap (value ρ a + value ρ b) := by
  simp only [value,add,sum_append]
  omega

private theorem multiplied {cap a b f} (ρ : Nat → Nat) (ok : mul cap a b = some f) :
    min cap (value ρ f) = min cap (value ρ a * value ρ b) := by
  unfold mul at ok
  split at ok
  next left =>
    cases ok
    rw [scaled]
    simp [value,List.isEmpty_iff.mp left,sum]
  split at ok
  next right =>
    cases ok
    rw [scaled,Nat.mul_comm (value ρ a)]
    simp [value,List.isEmpty_iff.mp right,sum]
  · contradiction

private def lower (cap : Nat) (known : Known) (off : Nat) : Ix → Option Form
  | .lit n => some ⟨min cap n,[]⟩
  | .var i =>
    match known[off+i]? with
    | some (some (.lit n)) => some ⟨min cap n,[]⟩
    | some none => some ⟨0,[(off+i,1)]⟩
    | _ => none
  | .add a b => do
    return add cap (← lower cap known off a) (← lower cap known off b)
  | .mul a b => do
    mul cap (← lower cap known off a) (← lower cap known off b)

private theorem lowered {cap known off x f σ}
    (ext : Extends σ known) (built : lower cap known off x = some f) (other : Nat) :
    min cap (value (Equation.values σ other) f) =
      min cap (eval (fun i => Equation.values σ other (off+i)) x) := by
  induction x generalizing f with
  | lit n => cases built; simp [value,sum,eval]
  | var i =>
    rw [lower] at built
    split at built
    next n hit =>
      cases built
      have eq : (σ (off+i)).normal = .lit n := ext _ _ (by rw [hit]; rfl)
      simp [value,sum,eval,Equation.value_lit eq]
    · cases built; simp [value,sum,eval]
    · contradiction
  | add a b l r =>
    simp [lower,Option.bind_eq_some_iff] at built
    obtain ⟨x,lx,y,ry,rfl⟩ := built
    rw [added,eval]
    exact cap_add (l lx) (r ry)
  | mul a b l r =>
    simp [lower,Option.bind_eq_some_iff] at built
    obtain ⟨x,lx,y,ry,ok⟩ := built
    rw [multiplied _ ok,eval]
    exact cap_mul (l lx) (r ry)

private def signed (xs : Terms) : IntegerRows.Terms :=
  xs.map fun (i,c) => (i,Int.ofNat c)

private theorem signed_ok (xs : Terms) (ρ : Nat → Nat) :
    IntegerRows.total (fun i => (ρ i : Int)) (signed xs) = (sum ρ xs : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    simp only [signed,List.map_cons,IntegerRows.total,sum] at ih ⊢
    rw [ih]
    simp

def row (known : Known) (eq : Equation) : Option IntegerRows.Row := do
  guard (eq.target < 2^256)
  let f ← lower (eq.target+1) known eq.offset eq.term
  return ⟨signed f.terms,Int.ofNat eq.target - Int.ofNat f.constant⟩

theorem row_keeps {q : Equation} {known σ r} (ext : Extends σ known)
    (holds : q.Holds σ) (built : row known q = some r) (other : Nat) :
    r.Holds (Equation.values σ other) := by
  simp [row,Option.bind_eq_some_iff,guard] at built
  obtain ⟨_,f,ok,rfl⟩ := built
  have h := lowered ext ok other
  rw [Equation.evaluation holds] at h
  unfold value at h
  simp only [IntegerRows.Row.Holds,signed_ok]
  change (sum (Equation.values σ other) f.terms : Int) = q.target - f.constant
  omega

private def Bounded (cap size : Nat) (f : Form) :=
  f.constant ≤ cap ∧ ∀ p ∈ f.terms, p.1 < size ∧ p.2 ≤ cap

private theorem scaled_bounded {cap size f} (ok : Bounded cap size f) (k : Nat) :
    Bounded cap size (scale cap k f) := by
  unfold scale
  split
  · simp [Bounded]
  refine ⟨Nat.min_le_left ..,?_⟩
  intro p mem
  obtain ⟨q,hit,rfl⟩ := List.mem_map.mp mem
  exact ⟨(ok.2 _ hit).1,Nat.min_le_left ..⟩

private theorem lower_bounded {cap known off x f} (pos : 0 < cap)
    (ok : lower cap known off x = some f) : Bounded cap known.size f := by
  induction x generalizing f with
  | lit => cases ok; simp [Bounded]; omega
  | var i =>
    rw [lower] at ok
    split at ok
    · cases ok; simp [Bounded]; omega
    next hit =>
      cases ok
      have valid := (Array.getElem?_eq_some_iff.mp hit).choose
      simp [Bounded,valid]; omega
    · contradiction
  | add a b l r =>
    simp [lower,Option.bind_eq_some_iff] at ok
    obtain ⟨x,lx,y,ry,rfl⟩ := ok
    exact ⟨Nat.min_le_left ..,List.forall_mem_append.mpr ⟨(l lx).2,(r ry).2⟩⟩
  | mul a b l r =>
    simp [lower,Option.bind_eq_some_iff] at ok
    obtain ⟨x,lx,y,ry,ok⟩ := ok
    unfold mul at ok
    split at ok
    · cases ok; exact scaled_bounded (r ry) _
    split at ok
    · cases ok; exact scaled_bounded (l lx) _
    · contradiction

theorem row_bounded {q : Equation} {known r} (built : row known q = some r) :
    r.rhs.natAbs ≤ 2^256 ∧ ∀ p ∈ r.terms, p.1 < known.size ∧ p.2.natAbs ≤ 2^256 := by
  simp [row,Option.bind_eq_some_iff,guard] at built
  obtain ⟨inside,f,ok,rfl⟩ := built
  obtain ⟨small,range⟩ := lower_bounded (Nat.succ_pos _) ok
  constructor
  · simp; omega
  · intro p mem
    obtain ⟨q,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨index,c⟩ := range _ hit
    exact ⟨index,by simp; omega⟩

-- A local label is an alternative, so using its equations unconditionally
-- would conflate independent witnesses. Only retain common equations.
deriving instance DecidableEq for Equation
deriving instance DecidableEq for Observation

private def common : Table → List Equation
  | [] => []
  | r::rs => r.filterMap fun
    | .direct .. => none
    | .equation q => if rs.all (·.contains (.equation q)) then some q else none

private theorem common_keeps {σ t q} (w : Witness σ t) (hit : q ∈ common t) :
    q.Holds σ := by
  cases t with
  | nil => contradiction
  | cons r rs =>
    obtain ⟨obs,present,test⟩ := List.mem_filterMap.mp hit
    cases obs with
    | direct => contradiction
    | equation x =>
      dsimp only at test
      split at test <;> try contradiction
      rename_i ok
      cases test
      simp only [List.all_eq_true,List.contains_iff] at ok
      obtain ⟨chosen,mem,fits⟩ := w
      rcases List.mem_cons.mp mem with rfl | other
      · exact fits _ present
      · exact fits _ (ok _ other)

private def system (known : Known) (tables : List Table) :=
  (tables.flatMap common).filterMap (row known)

-- Bound extraction before building a matrix. A coefficient can move
-- through at most one scaling operation per level of its expression.
def work (tables : List Table) :=
  tables.foldl (fun total t =>
    let width := (t.headD []).length
    t.foldl (fun budget r =>
      r.foldl (fun n obs => match obs with
        | .direct .. => n + 1
        | .equation e =>
          let (nodes,height) := e.term.dimensions
          n + nodes * (height+width)) budget) total) 0

private theorem system_keeps {known σ ts} (ext : Extends σ known)
    (all : ∀ t ∈ ts, Witness σ t) (other : Nat) :
    ∀ r ∈ system known ts, IntegerRows.Row.Holds (Equation.values σ other) r := by
  intro r mem
  obtain ⟨q,eqn,built⟩ := List.mem_filterMap.mp mem
  obtain ⟨t,present,hit⟩ := List.mem_flatMap.mp eqn
  exact row_keeps ext (common_keeps (all t present) hit) built other

-- Preserve every existing answer, including open terms. Duplicate
-- consequences can fill the same empty slot only once.
private def install (known : Known) : IntegerRows.Facts → Known
  | [] => known
  | (i,n)::rest =>
    if n < 2^256 ∧ known[i]? = some none then
      install (known.setIfInBounds i (some (.lit n))) rest
    else install known rest

private theorem installed {σ known facts} (ext : Extends σ known)
    (forced : ∀ i n, (i,n) ∈ facts → (σ i).normal = .lit n) :
    Extends σ (install known facts) := by
  induction facts generalizing known with
  | nil => exact ext
  | cons head rest ih =>
    obtain ⟨i,n⟩ := head
    have keep := fun j m h => forced j m (List.mem_cons_of_mem _ h)
    rw [install]
    split
    · refine ih ?_ keep
      intro j x eq
      rw [Array.getElem?_setIfInBounds] at eq
      split at eq
      · subst j
        split at eq <;> cases eq
        exact forced _ _ List.mem_cons_self
      · exact ext _ _ eq
    · exact ih ext keep

-- The outer option represents the work limit. The inner option is
-- absent only on a contradiction. A free variable remains unset.
def infer (known : Known) (tables : List Table) (budget : Nat) :
    Option (Option Known × Nat) := do
  let (out,left) ← IntegerRows.solve (system known tables) budget
  return (out.map (install known),left)

theorem infer_keeps {σ known ts budget out left} (ext : Extends σ known)
    (all : ∀ t ∈ ts, Witness σ t) (done : infer known ts budget = some (out,left)) :
    ∃ updated, out = some updated ∧ Extends σ updated := by
  unfold infer at done
  cases ok : IntegerRows.solve (system known ts) budget with
  | none => simp [ok] at done
  | some pair =>
    obtain ⟨facts,b⟩ := pair
    rw [ok] at done
    cases done
    have valid (other : Nat) := IntegerRows.entails ok (system_keeps ext all other)
    obtain ⟨xs,rfl,_⟩ := valid 0
    refine ⟨_,rfl,installed ext ?_⟩
    intro i n mem
    apply Equation.forced_literal
    intro other
    obtain ⟨ys,eq,pinned⟩ := valid other
    cases eq
    exact pinned i n mem

theorem remaining_le {known ts budget out left}
    (ok : infer known ts budget = some (out,left)) : left ≤ budget := by
  unfold infer at ok
  cases h : IntegerRows.solve (system known ts) budget with
  | none => simp [h] at ok
  | some p =>
    obtain ⟨facts,b⟩ := p
    rw [h] at ok
    cases ok
    exact IntegerRows.remaining_le h

#print axioms remaining_le
#print axioms row_bounded
#print axioms row_keeps
#print axioms infer_keeps

end No.Pattern.Rigid.Linear
