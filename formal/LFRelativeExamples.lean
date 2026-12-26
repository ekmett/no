import LFRelativeMeaning

/- The strength of a checked LF assumption depends on all its
   quantifiers. These examples distinguish three declaration shapes
   using the same nominal indices and the same primitive meanings. -/
namespace No.LFRelative.Examples
set_option autoImplicit false
open Explicit (Raw)

-- A global by declaration ordinal. The first three atom keys belong
-- to the primitives. No graph address is used as a declaration key.
def ref (i : Nat) := Raw.atom (i+3)
def family (a : Raw) := Raw.pi .many a .universe

-- Under n, x, p, z the conclusion refers to p and n.
def universal (a t arg : Raw) :=
  Raw.pi .zero a (.pi .one (.app t (.var 0))
    (.pi .zero (family a) (.pi .one arg (.app (.var 1) (.var 3)))))

def direct (a t result arg : Raw) :=
  Raw.pi .zero a (.pi .one (.app t (.var 0))
    (.pi .one arg (.app result (.var 2))))

variable {M : Model} {a t : Raw} {ds : List Entry}

-- Choose the constantly false predicate and a concrete integer.
-- The assumption then rules out every token over every valid index.
theorem forces_empty (elim : Holds M [] (universal a t intTy)) {n : Value M}
    (idx : Member M [] a n) : ¬ Holds M [n] (.app t (.var 0)) := by
  obtain ⟨_,use⟩ := elim
  rw [universal,Member] at use
  obtain ⟨_,next⟩ := use n idx
  rintro ⟨x,tok⟩
  rw [Member] at next
  obtain ⟨_,choose⟩ := next x tok
  rw [Member] at choose
  have predicate : Member M [x,n] (family a) empty := by
    rw [family,Member]
    exact fun _ _ => ⟨empty,trivial⟩
  obtain ⟨_,applyAt⟩ := choose empty predicate
  rw [Member] at applyAt
  obtain ⟨_,bad⟩ := applyAt (point (.int 0)) ⟨0,rfl⟩
  exact bad

theorem assumed (valid : Valid M ds) (mem : a ∈ ds.map Entry.ty) : Holds M [] a := by
  obtain ⟨d,atD,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp atD
  exact ⟨_,valid i d slot⟩

theorem necessary (valid : Valid M ds) (rule : universal a t intTy ∈ ds.map Entry.ty)
    {n : Value M} (idx : Member M [] a n) : ¬ Holds M [n] (.app t (.var 0)) :=
  forces_empty (assumed valid rule) idx

-- Each nominal carrier has two points. Numeric constants use the
-- additive identity of their own sort. An indexed object takes its
-- witness from the declaration of its argument.
private abbrev Carrier := fun _ : Nat => Bool

private def pointOf : Raw → Token Carrier
  | .nat => .nat 0
  | .atom 0 => .int 0
  | .atom (i+3) => .nominal i false
  | _ => .other

private def typeAt (ds : List Entry) (i : Nat) :=
  (ds[i]?.map Entry.ty).getD .universe

def model (ds : List Entry) (occupied : Bool) : Model where
  carrier := Carrier
  index i _ := match typeAt ds i with
    | .app _ (.atom (j+3)) => pointOf (typeAt ds j)
    | ty => pointOf ty
  family _ args witness := occupied = true ∧ args = [witness]

theorem inhabited (occupied : Bool) (i : Nat) (b : Bool) :
    Member (model ds occupied) [] (ref i) (point (.nominal i b)) :=
  (nominal ..).mpr ⟨b,rfl⟩

theorem token_iff (j : Nat) (n v : Value (model ds true)) :
    Member (model ds true) [n] (.app (ref j) (.var 0)) v ↔ (n []).1 = (v []).1 := by
  change true = true ∧ [(n []).1] = [(v []).1] ↔ _
  simp

theorem token (j : Nat) (n : Value (model ds true)) :
    Member (model ds true) [n] (.app (ref j) (.var 0)) n :=
  (token_iff ..).mpr rfl

-- Sufficient structural premises for this model, irrespective of
-- spelling or order. The source checker separately validates types
-- and enforces the declaration prefix.
inductive Supports (ds : List Entry) (occupied : Bool) : Raw → Prop where
  | sort : Supports ds occupied .universe
  | family (q a) : Supports ds occupied (.pi q a .universe)
  | nat : Supports ds occupied .nat
  | int : Supports ds occupied intTy
  | nominal (i) : Supports ds occupied (ref i)
  | indexed {i j : Nat} {e : Entry} (k : Nat) :
      occupied = true → ds[j]? = some e → e.ty = ref i →
      Supports ds occupied (.app (ref k) (ref j))
  | eliminate (a j arg) :
      occupied = false ∨ arg = voidTy → Supports ds occupied (universal a (ref j) arg)
  | produce (a t k arg) :
      occupied = true → Supports ds occupied (direct a t (ref k) arg)

#print axioms forces_empty
#print axioms necessary
#print axioms inhabited
#print axioms token_iff

theorem valid {occupied : Bool} (all : ∀ d ∈ ds, Supports ds occupied d.ty) :
    Valid (model ds occupied) ds := by
  intro j d slot
  have support := all d (List.mem_of_getElem? slot)
  have declared : typeAt ds j = d.ty := by simp [typeAt,slot]
  generalize d.ty = ty at support declared ⊢
  cases support with
  | sort => trivial
  | family => rw [Member]; exact fun _ _ => ⟨empty,trivial⟩
  | nat =>
    refine ⟨0,?_⟩
    simp [global,model,declared,pointOf]
  | int =>
    refine ⟨0,?_⟩
    simp [global,model,declared,pointOf,intTy]
  | nominal i =>
    refine ⟨false,?_⟩
    simp [global,model,declared,pointOf,ref]
  | @indexed i k e r present atK value =>
    have earlier : typeAt ds k = ref i := by simp [typeAt,atK,value]
    refine ⟨present,?_⟩
    simp [ref,eval,global,model,declared,earlier,pointOf]
  | eliminate _ _ _ which =>
    rw [universal,Member]
    intro n _
    refine ⟨empty,?_⟩
    rw [Member]
    intro x given
    rcases which with off|rfl
    · exact False.elim (Bool.false_ne_true (off.symm.trans given.1))
    refine ⟨empty,?_⟩
    rw [Member]
    intro p _
    refine ⟨empty,?_⟩
    rw [Member]
    exact fun y h => False.elim (member_void _ _ y h)
  | produce _ _ _ _ live =>
    rw [direct,Member]
    intro n _
    refine ⟨empty,?_⟩
    rw [Member]
    intro x _
    refine ⟨empty,?_⟩
    rw [Member]
    exact fun _ _ => ⟨n,live,rfl⟩

theorem realized {src dag : String} {s : Source} {occupied : Bool}
    (ok : verifySorted src dag) (parsed : parse src = some s)
    (support : ∀ d ∈ s.decls, Supports s.decls occupied d.ty) :
    Valid (model s.decls occupied) s.decls ∧ Holds (model s.decls occupied) [] s.goal := by
  obtain ⟨_,_,_,cert,_,meaning⟩ := relative ok
  cases Option.some.inj (parsed.symm.trans (parse_iff.mpr cert.parsed))
  exact ⟨valid support,meaning _ (valid support)⟩

#print axioms valid
#print axioms realized
end No.LFRelative.Examples
