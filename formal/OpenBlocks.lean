import HoasTyping
import Worlds

/- Instantiate the actual block of the normalized STLC schedule. Its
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

def valid (p : Plan) (roles : List String) (q : Grade) : Bool :=
  p.world.all (matchesSchema roles q)

def allows (p : Plan) (Γ : Context) : Prop := p.world.isSome = true ∨ Γ = []

def locals (Γ : Context) : List Raw := (List.range (2 * Γ.length)).map Raw.var

-- The hypothesis refers back to the object in its own block. The two
-- actual arguments of the telescope are the preceding type parameter
-- and the object at the odd index. The proof is at the adjacent even index.
def instanceAt (b : Schema) (roles : List String) (q : Grade) (table : List Raw)
    (Γ : Context) (i : Nat) (a : Tp) : Bool :=
  let value := quoteTm roles table (.var i)
  let ty := quoteTp roles a
  let s := assignment [ty,value]
  let fields := (b.telescope.drop b.parameters).map fun x => (x.grade,act s x.domain)
  let read := interpret (symbols roles table)
  decide (fields = [(.zero,rigid roles "tm"),(q,ofType roles value ty)] ∧
    (blocks q Γ)[i*2+1]? = some .zero ∧ (blocks q Γ)[i*2]? = some q ∧
    read value = .var (object i) ∧ read (box roles table (.var (i*2))) = .var (i*2))

-- Worlds advances from the outermost boundary. Our de Bruijn context
-- instead indexes from the innermost local.
def binding (b : Schema) (roles : List String) (q : Grade) (table : List Raw)
    (Γ : Context) : Worlds.Block := ⟨2,by decide,fun pos =>
  let i := Γ.length - 1 - pos / 2
  pos % 2 == 0 && pos+2 ≤ Γ.length*2 &&
    Γ[i]?.any (instanceAt b roles q table Γ i)⟩

def Admitted (p : Plan) (roles : List String) (q : Grade) (table : List Raw) (Γ : Context) :=
  match p.world with
  | none => Γ = []
  | some b => Worlds.accepts [binding b roles q table Γ] 0 (Γ.length*2) = true ∧
      ∀ i a, Γ[i]? = some a → instanceAt b roles q table Γ i a = true

variable {p : Plan} {roles : List String} {q : Grade} {Γ : Context} {table : List Raw}

private theorem slot {b : Schema} {i a} (schema : matchesSchema roles q b = true)
    (available : ∀ x ∈ locals Γ, x ∈ table) (hit : Γ[i]? = some a) :
    instanceAt b roles q table Γ i a = true := by
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have localAt (j) (lt : j < 2*Γ.length) : Raw.var j ∈ table :=
    available _ (List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩)
  have obj := interpret_box (names:=roles) (localAt (object i) (by unfold object; omega))
  have proof := interpret_box (names:=roles) (localAt (i*2) (by omega))
  obtain ⟨_,count,shape⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp schema).2
  unfold instanceAt
  rw [decide_eq_true_eq]
  have fields := congrArg (fun xs => xs.drop 1) shape
  dsimp only at fields
  refine ⟨?_,(position bound q).2,(position bound q).1,obj,proof⟩
  rw [count]
  let σ := assignment [quoteTp roles a,quoteTm roles table (.var i)]
  have projected := congrArg (List.map (fun x => (x.1,act σ x.2))) fields
  rw [← List.map_drop,List.map_map] at projected
  exact projected

theorem admitted (ok : valid p roles q = true) (scope : allows p Γ)
    (available : ∀ x ∈ locals Γ, x ∈ table) :
    Admitted p roles q table Γ := by
  unfold Admitted
  cases tag : p.world with
  | none => simpa [allows,tag] using scope
  | some b =>
    have schema : matchesSchema roles q b = true := by simpa [valid,tag] using ok
    have atIx (i a) (h : Γ[i]? = some a) := slot schema available h
    let binder := binding b roles q table Γ
    have steps (n) (le : n ≤ Γ.length) : Worlds.Extends [binder] 0 (n*2) := by
      induction n with
      | zero => exact .empty
      | succ n ih =>
        have fits : binder.fits (n*2) = true := by
          let i := Γ.length - 1 - n
          have bound : i < Γ.length := by unfold i; omega
          have hit := List.getElem?_eq_getElem bound
          have eq : Γ.length - 1 - n * 2 / 2 = i := by unfold i; omega
          simp only [binder,binding,eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
          exact ⟨⟨by omega,by omega⟩,by rw [hit]; exact atIx _ _ hit⟩
        rw [Nat.succ_mul]
        exact .add binder (by simp) (ih (by omega)) fits
    exact ⟨Worlds.accepts_iff.mpr (by rw [Nat.zero_add]; exact steps _ (Nat.le_refl _)),atIx⟩

#print axioms admitted
end No.Stlc.Hoas.OpenBlocks
