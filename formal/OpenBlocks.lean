import HoasTyping
import Worlds

/- Instantiate the declared blocks of the normalized STLC schedule. Its
   parameter belongs to the preceding context. Each repetition contributes
   exactly two lexical levels, for the erased object and its typing. -/
namespace No.Stlc.Hoas.OpenBlocks
open No.Core No.Coverage
open No.Coverage.Schedule (Plan Schema)
open No.Kernel (Grade)

def matchesSchema (roles : List String) (q : Grade) (b : Schema) : Bool :=
  let tm := rigid roles "tm"
  let tp := rigid roles "tp"
  roles.contains "tp" &&
  decide (b.indices = [tm,tm,tp] ∧ b.parameters = 1 ∧
    b.telescope.map (fun x => (x.grade,x.domain)) =
      [(.zero,tp),(.zero,tm),(q,ofType roles (.var 1) (.var 0))])

-- An absent evidence field gives grade zero, rejected by valid.
def grade (b : Schema) := (b.telescope[2]?.map (·.grade)).getD .zero

def valid (p : Plan) (roles : List String) (q : Grade) : Bool :=
  (p.world.isEmpty || (p.world.map grade).contains q) &&
    p.world.all fun b => grade b != .zero && matchesSchema roles (grade b) b

-- Innermost first. The ambient grades can vary independently of the
-- field on ofLam. An empty world admits only the empty grade vector.
def allows (p : Plan) (gs : Grades) : Prop := ∀ g ∈ gs, g ∈ p.world.map grade

def locals (Γ : Context) : List Raw := (List.range (2 * Γ.length)).map Raw.var

-- The hypothesis refers back to the object in its own block. The two
-- actual arguments of the telescope are the preceding type parameter
-- and the object at the odd index. The proof is at the adjacent even index.
def instanceAt (b : Schema) (roles : List String) (gs : Grades) (table : List Raw)
    (i : Nat) (a : Tp) : Bool :=
  let q := grade b
  let value := quoteTm roles table (.var i)
  let ty := quoteTp roles a
  let s := assignment [ty,value]
  let fields := (b.telescope.drop b.parameters).map fun x => (x.grade,act s x.domain)
  let read := interpret (symbols roles table)
  decide (fields = [(.zero,rigid roles "tm"),(q,ofType roles value ty)] ∧
    (layout gs)[2*i+1]? = some .zero ∧ (layout gs)[2*i]? = some q ∧
    read value = .var (object i) ∧ read (box roles table (.var (i*2))) = .var (i*2))

-- Worlds advances from the outermost boundary. Our de Bruijn context
-- instead indexes from the innermost local.
def binding (b : Schema) (roles : List String) (gs : Grades) (table : List Raw)
    (Γ : Context) : Worlds.Block := ⟨2,by decide,fun pos =>
  let i := Γ.length - 1 - pos / 2
  pos % 2 == 0 && pos+2 ≤ Γ.length*2 &&
    Γ[i]?.any (instanceAt b roles gs table i)⟩

def Admitted (p : Plan) (roles : List String) (gs : Grades) (table : List Raw) (Γ : Context) :=
  Worlds.accepts (p.world.map fun b => binding b roles gs table Γ) 0 (Γ.length*2) = true ∧
    ∀ i a, Γ[i]? = some a → ∃ b ∈ p.world, instanceAt b roles gs table i a = true

variable {p : Plan} {roles : List String} {q : Grade} {Γ : Context}
  {gs : Grades} {table : List Raw}

private theorem slot {b : Schema} {i : Nat} {a}
    (schema : matchesSchema roles (grade b) b = true) (actual : gs[i]? = some (grade b))
    (available : ∀ x ∈ locals Γ, x ∈ table) (hit : Γ[i]? = some a) :
    instanceAt b roles gs table i a = true := by
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have localAt (j) (lt : j < 2*Γ.length) : Raw.var j ∈ table :=
    available _ (List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩)
  have obj := interpret_box (names:=roles) (localAt (object i) (by unfold object; omega))
  have proof := interpret_box (names:=roles) (localAt (i*2) (by omega))
  obtain ⟨_,count,shape⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp schema).2
  unfold instanceAt
  dsimp only
  rw [decide_eq_true_eq]
  have fields := congrArg (fun xs => xs.drop 1) shape
  dsimp only at fields
  refine ⟨?_,(field actual).2,(field actual).1,obj,proof⟩
  rw [count]
  let σ := assignment [quoteTp roles a,quoteTm roles table (.var i)]
  have projected := congrArg (List.map (fun x => (x.1,act σ x.2))) fields
  rw [← List.map_drop,List.map_map] at projected
  exact projected

theorem shape (ok : valid p roles q = true) (scope : allows p gs)
    (size : gs.length = Γ.length) : Fits gs Γ := by
  refine ⟨size,fun mem => ?_⟩
  obtain ⟨b,member,zero⟩ := List.mem_map.mp (scope _ mem)
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 b member
  simp [zero] at checked

theorem admitted (ok : valid p roles q = true) (scope : allows p gs) (shape : Fits gs Γ)
    (available : ∀ x ∈ locals Γ, x ∈ table) :
    Admitted p roles gs table Γ := by
  have atIx (i : Nat) (a : Tp) (h : Γ[i]? = some a) :
      ∃ b ∈ p.world, instanceAt b roles gs table i a = true := by
    obtain ⟨g,hit,_⟩ := shape.atIndex h
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp (scope _ (List.mem_of_getElem? hit))
    have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 b mem
    exact ⟨b,mem,slot (Bool.and_eq_true_iff.mp checked).2 hit available h⟩
  let bind := fun b => binding b roles gs table Γ
  have steps (n) (le : n ≤ Γ.length) : Worlds.Extends (p.world.map bind) 0 (n*2) := by
    induction n with
    | zero => exact .empty
    | succ n ih =>
      let i := Γ.length - 1 - n
      have bound : i < Γ.length := by unfold i; omega
      have hit := List.getElem?_eq_getElem bound
      obtain ⟨b,mem,matchAt⟩ := atIx i _ hit
      have fits : (bind b).fits (n*2) = true := by
        have eq : Γ.length - 1 - n * 2 / 2 = i := by unfold i; omega
        simp only [bind,binding,eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
        exact ⟨⟨by omega,by omega⟩,by rw [hit]; exact matchAt⟩
      rw [Nat.succ_mul]
      exact .add (bind b) (List.mem_map_of_mem mem) (ih (by omega)) fits
  exact ⟨Worlds.accepts_iff.mpr (by rw [Nat.zero_add]; exact steps _ (Nat.le_refl _)),atIx⟩

#print axioms shape
#print axioms admitted
end No.Stlc.Hoas.OpenBlocks
