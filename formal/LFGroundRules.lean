import LFGround

/- Closed, nondependent applications of declared LF objects. Every
   domain and the result must name void or a preceding type declaration.
   Keep user keys in the original signature, including gaps left by type
   declarations, and keep every argument occurrence in binder order. Hidden
   operands have the same checked spine positions as explicit ones.
   Readback uses the original declaration tags to render braces. -/
namespace No.LFRelative.Ground
set_option autoImplicit false
open Explicit (Raw)
open Kernel (Grade)

private def nominal (rows : Array Entry) (stop : Nat) : Nat → Bool
  | 1 => true
  | i+3 => decide (i < stop ∧ rows[i]?.map Entry.ty = some .universe)
  | _ => false

def components (rows : Array Entry) (stop : Nat) :
    Raw → Option (List (Grade × Nat) × Nat)
  | .atom i => if nominal rows stop i then some ([],i) else none
  | .pi q (.atom i) t => do
    guard (nominal rows stop i)
    let (args,out) ← components rows stop t
    return ((q,i)::args,out)
  | _ => none

private def inspect (rows : Array Entry) (pair : Entry × Nat) : Option (Option Rule) := do
  let (d,i) := pair
  if d.ty = .universe then
    guard (d.binders = [])
    return none
  let (args,out) ← components rows i d.ty
  guard (d.binders.length = args.length ∧
    ∀ b ∈ d.binders, b ∈ ["arrow","pi","implicit"])
  return some ⟨i+3,args,out⟩

def extract (s : Source) : Option (List Rule × Nat) := do
  let .atom g := s.goal | failure
  let rows := s.decls.toArray
  guard (s.binders = [] ∧ nominal rows rows.size g)
  let rules ← s.decls.zipIdx.mapM (inspect rows)
  return (rules.filterMap id,g)

def bind (bs : List (Grade × Nat)) (out : Nat) : Raw :=
  bs.foldr (fun b w => .pi b.1 (.atom b.2) w) (.atom out)

-- Stop is the position of the user declaration being checked. A
-- nominal key cannot rely on a type declared later in the signature.
def Nominal (s : Source) (stop k : Nat) : Prop :=
  k = 1 ∨ ∃ i d, k = i+3 ∧ i < stop ∧ s.decls[i]? = some d ∧ d.ty = .universe

variable {s : Source} {rs : List Rule} {g i : Nat} {r : Rule}

private theorem nominal_ok {k : Nat} (hit : nominal s.decls.toArray i k) :
    Nominal s i k := by
  match k with
  | 0 | 2 => contradiction
  | 1 => exact .inl rfl
  | k+3 =>
    simp [nominal,Option.map_eq_some_iff] at hit
    obtain ⟨lt,d,decl,ty⟩ := hit
    exact .inr ⟨k,d,rfl,lt,decl,ty⟩

theorem components_ok {a : Raw} {bs : List (Grade × Nat)} {out : Nat}
    (hit : components s.decls.toArray i a = some (bs,out)) :
    a = bind bs out ∧ Nominal s i out ∧ ∀ x ∈ bs, Nominal s i x.2 := by
  induction a using components.induct s.decls.toArray i generalizing bs with
  | case1 k =>
    rw [components] at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨rfl,nominal_ok (by assumption),by simp⟩
  | case2 _ _ => simp_all [components]
  | case3 q k t ih =>
    simp [components,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨ok,args,hit,rfl⟩ := hit
    obtain ⟨rfl,result,all⟩ := ih hit
    exact ⟨rfl,result,List.forall_mem_cons.mpr ⟨nominal_ok ok,all⟩⟩
  | case4 => simp_all [components]

private theorem rows_ok {rows : Array Entry} {ds : List (Entry × Nat)} {es}
    (ok : ds.mapM (inspect rows) = some es) :
    (∀ p ∈ ds, ∃ o, inspect rows p = some o) ∧
    ∀ r, r ∈ es.filterMap id ↔ ∃ p ∈ ds, inspect rows p = some (some r) := by
  induction ds generalizing es with
  | nil => cases ok; simp
  | cons p ds ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨o,row,tail,rest,rfl⟩ := ok
    obtain ⟨valid,mem⟩ := ih rest
    refine ⟨List.forall_mem_cons.mpr ⟨⟨o,row⟩,valid⟩,?_⟩
    intro r
    cases o <;> simp [mem,or_and_right,exists_or,row,eq_comm]

private theorem split (ok : extract s = some (rs,g)) :
    s.goal = .atom g ∧ s.binders = [] ∧ Nominal s s.decls.length g ∧
    (∀ p ∈ s.decls.zipIdx, ∃ o, inspect s.decls.toArray p = some o) ∧
    ∀ r, r ∈ rs ↔ ∃ p ∈ s.decls.zipIdx, inspect s.decls.toArray p = some (some r) := by
  unfold extract at ok
  split at ok <;> try contradiction
  rename_i k goal
  simp [guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨tags,name⟩,es,valid,rfl,rfl⟩ := ok
  exact ⟨goal,tags,nominal_ok name,rows_ok valid⟩

variable (ok : extract s = some (rs,g))
include ok

theorem exact_goal : s.goal = .atom g := (split ok).1

theorem goal_nominal : Nominal s s.decls.length g := (split ok).2.2.1

-- The recorded product reconstructs the declaration exactly. Both
-- multiplicity and order are retained for repeated argument types.
theorem rule_at (mem : r ∈ rs) :
    ∃ i d, s.decls[i]? = some d ∧ r.head = i+3 ∧ d.ty = bind r.args r.out ∧
      d.binders.length = r.args.length ∧ (∀ b ∈ d.binders, b ∈ ["arrow","pi","implicit"]) ∧
      Nominal s i r.out ∧ ∀ x ∈ r.args, Nominal s i x.2 := by
  obtain ⟨⟨d,i⟩,slot,read⟩ := ((split ok).2.2.2.2 r).mp mem
  have entry := (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp slot).2
  rw [Nat.sub_zero] at entry
  by_cases kind : d.ty = .universe
  · simp [inspect,kind,guard,Option.bind_eq_some_iff] at read
  simp [inspect,kind,guard,Option.bind_eq_some_iff,-List.mem_cons] at read
  obtain ⟨bs,out,formed,⟨len,tags⟩,rfl⟩ := read
  obtain ⟨exactTy,result,domains⟩ := components_ok formed
  exact ⟨i,d,entry,rfl,exactTy,len,tags,result,domains⟩

theorem declared (mem : r ∈ rs) :
    s.signature.globals r.head = some (bind r.args r.out) := by
  obtain ⟨i,d,slot,key,ty,_⟩ := rule_at ok mem
  rw [Source.signature,key,Source.prior,if_pos (List.getElem?_eq_some_iff.mp slot).choose,
    slot,Option.map_some,ty]

theorem complete {d : Entry} (slot : s.decls[i]? = some d) (object : d.ty ≠ .universe) :
    ∃ r ∈ rs, r.head = i+3 ∧ d.ty = bind r.args r.out := by
  have present : (d,i) ∈ s.decls.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr slot
  obtain ⟨o,hit⟩ := (split ok).2.2.2.1 _ present
  have lookup := hit
  simp [inspect,object,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨bs,out,formed,_,rfl⟩ := hit
  exact ⟨_,((split ok).2.2.2.2 _).mpr ⟨_,present,lookup⟩,rfl,(components_ok formed).1⟩

#print axioms components_ok
#print axioms extract
#print axioms exact_goal
#print axioms goal_nominal
#print axioms rule_at
#print axioms declared
#print axioms complete
end No.LFRelative.Ground
