import LFRelativeSignature

/- The primitive LF types and their source keys are fixed before any
   user declaration. The empty type has one erased result parameter.
   Widening is an opaque function with a linear argument. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Spine Scoped Ordered Earlier refs)
open EventText.Subject (Symbol)
open Usage (Flow)

structure Builtins (s : Signature) : Prop where
  env : s.env = primitive
  fuel : s.fuel = 1
  int_decl : s.globals 0 = some .universe
  void_decl : s.globals 1 = some .universe
  widen_decl : s.globals 2 = some widenTy
  nat_ok : s.formed .nat = some .object
  int_ok : s.formed intTy = some .object
  void_ok : s.formed voidTy = some .object
  body_ok : s.formed voidBody = some .object
  widen_ok : s.formed widenTy = some .object

variable {s : Signature}

private theorem small {i : Nat} (decl : s.globals i = some .universe) :
    s.formed (.atom i) = some .object := by
  apply Signature.formed_of_check (u:=.skip)
  simp [Signature.check,Signature.infer,Signature.fit,decl,Signature.agrees,Spine.ty,
    Eliminators.instantiate]

private theorem primitives (env : s.env = primitive) (fuel : s.fuel = 1)
    (int : s.globals 0 = some .universe) (void : s.globals 1 = some .universe)
    (promote : s.globals 2 = some widenTy) : Builtins s := by
  have natural : s.formed .nat = some .object := by
    apply Signature.formed_of_check (u:=.skip)
    simp [Signature.check,Signature.infer,Signature.fit,Signature.agrees,Spine.ty,
      Eliminators.instantiate]
  refine ⟨env,fuel,int,void,promote,natural,small int,small void,?_,?_⟩
  · apply Signature.formed_pi.mpr
    refine ⟨⟨.kind,Signature.formed_universe _,.inr rfl⟩,Signature.formed_of_check (u:=.blocked) ?_⟩
    simp [Signature.check,Signature.infer,Signature.fit,Signature.agrees,Spine.ty,
      Eliminators.instantiate,Eliminators.lift,Quantitative.lookup]
  · exact Signature.formed_pi.mpr ⟨⟨.object,natural,.inl rfl⟩,small int⟩

theorem builtins (src : Source) (stop : Nat) : Builtins (src.prefixAt stop) :=
  primitives rfl rfl rfl rfl rfl

theorem Builtins.locals (ok : Builtins s) (ctx : Eliminators.Telescope) :
    Builtins {s with locals := ctx} :=
  primitives ok.env ok.fuel ok.int_decl ok.void_decl ok.widen_decl

#print axioms builtins
#print axioms Builtins.locals

-- Only void unfolds, and its closed body cannot depend on a user
-- declaration. The type of of_nat mentions just the earlier int key.
theorem Builtins.body (ok : Builtins s) {i : Nat} {t : Raw} :
    s.env.body i = some t ↔ i = 1 ∧ t = voidBody := by
  rw [ok.env]
  simp [primitive,eq_comm]

theorem Builtins.ordered (ok : Builtins s) (i : Nat) : Ordered s.env (i+3) := by
  rw [ok.env]
  constructor
  · intro j t hit
    rw [← ok.env] at hit
    obtain ⟨rfl,rfl⟩ := ok.body.mp hit
    simp [primitive,Earlier,Scoped,refs,voidBody]
  · simp [primitive]
  · simp [primitive]

theorem Builtins.void_alias (ok : Builtins s) :
    Eliminators.Forward s.env voidTy voidBody ∧ s.agrees voidTy voidBody := by
  refine ⟨.delta (ok.body.mpr ⟨rfl,rfl⟩),?_⟩
  rw [Signature.agrees,ok.env,ok.fuel]
  rfl

theorem Builtins.application (ok : Builtins s) (x : Raw) :
    s.check intTy (.app widen x) = (s.check .nat x).map (Flow.seq .skip) := by
  cases hit : s.check .nat x <;>
    simp [Signature.check,widen,widenTy,Signature.infer,ok.widen_decl,
      hit,Signature.push,Signature.fit,Spine.ty,Eliminators.instantiate,intTy,
      Quantitative.arg,Signature.agrees]

-- The very same residual budget follows the application, including
-- failure. An erased variable cannot be made live by widening.
theorem Builtins.usage (ok : Builtins s) (x : Raw) (r : Usage.Env) :
    (s.check intTy (.app widen x)).bind (fun u => Usage.run u r) =
      (s.check .nat x).bind (fun u => Usage.run u r) := by
  rw [ok.application]
  cases s.check .nat x <;> rfl

#print axioms Builtins.body
#print axioms Builtins.ordered
#print axioms Builtins.void_alias
#print axioms Builtins.application
#print axioms Builtins.usage

-- Name lookup is fixed at the front of the source table. Prefix
-- visibility of user symbols is decided independently by their key.
theorem Source.builtin_lookup (src : Source) {name : String} {sym : Symbol}
    (hit : (name,sym) ∈ builtinSymbols) : src.symbols.lookup name = some sym := by
  rw [Source.symbols,List.lookup_append]
  simp only [builtinSymbols,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem Source.visibility (src : Source) (stop i : Nat) (t : Raw) :
    (src.prefixAt stop).globals i = some t ↔
      (i ≤ 1 ∧ t = .universe) ∨ (i = 2 ∧ t = widenTy) ∨
      ∃ j d, i = j+3 ∧ j < stop ∧ src.decls[j]? = some d ∧ t = d.ty := by
  match i with
  | 0 | 1 | 2 => simp [Source.prefixAt,eq_comm]
  | j+3 =>
    rw [Source.prior]
    simp [Option.map_eq_some_iff]
    grind

-- Binder visibility is separate from the quantity on the product.
-- No hidden parameter is supplied when the widening function is read.
theorem Builtins.symbol (ok : Builtins s) {name : String} {sym : Symbol}
    (hit : (name,sym) ∈ builtinSymbols) :
    s.check sym.ty sym.head = some .skip ∧
    s.formed sym.ty = some (if name = "of_nat" then .object else .kind) ∧
    sym.binders = (if name = "of_nat" then ["arrow"] else []) ∧
    Scoped 0 sym.ty ∧ ∀ i, sym.head = .atom i → Earlier s.env i sym.ty := by
  have typed : s.formed .universe = some .kind := Signature.formed_universe _
  have widenType := ok.widen_ok
  simp only [builtinSymbols,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Signature.check,Signature.infer,Signature.fit,Spine.ty,Signature.agrees,typed,
      intTy,voidTy,widen,ok.int_decl,ok.void_decl,ok.widen_decl,widenType,Scoped,Earlier,refs,
      Eliminators.instantiate,ok.env,primitive]
  simp [widenTy,intTy,Eliminators.instantiate,refs]

theorem Builtins.distinct (ok : Builtins s) :
    ¬s.agrees .nat intTy ∧ ¬s.agrees .nat voidTy ∧ ¬s.agrees intTy voidTy := by
  rw [Signature.agrees,Signature.agrees,Signature.agrees,ok.env,ok.fuel]
  decide

theorem Builtins.numerals (ok : Builtins s) (n : Nat) :
    s.check intTy (.num n) = none ∧
      s.check intTy (.app widen (.num n)) = some (.seq .skip .skip) := by
  rw [ok.application]
  have apart := ok.distinct.1
  simp [Signature.check,Signature.infer,Signature.fit,Spine.ty,Eliminators.instantiate,apart]
  rfl

#print axioms Source.builtin_lookup
#print axioms Source.visibility
#print axioms Builtins.symbol
#print axioms Builtins.distinct
#print axioms Builtins.numerals

-- Lookup projects the written type verbatim. Formation of that type
-- is checked separately at the strictly earlier declaration prefix.
theorem Source.user_check (src : Source) (stop : Nat) {d : Entry} {i : Nat}
    (slot : src.decls[i]? = some d) :
    (src.prefixAt stop).check d.ty (.atom (i+3)) =
      if i < stop then some .skip else none := by
  have noArgs : Eliminators.instantiate [] 0 d.ty = d.ty :=
    (Eliminators.serial_parallel [] d.ty).symm
  by_cases h : i < stop <;>
    simp [Signature.check,Signature.infer,Source.prior,slot,h,Signature.fit,
      Signature.agrees,Spine.ty,noArgs]

theorem Source.symbol_at (src : Source) {name : String} {sym : Symbol}
    (hit : (name,sym) ∈ src.symbols) :
    src.signature.check sym.ty sym.head = some .skip := by
  rcases List.mem_append.mp hit with builtin|user
  · exact ((builtins src _).symbol builtin).1
  obtain ⟨⟨d,i⟩,mem,eq⟩ := List.mem_map.mp user
  cases eq
  have atSlot := (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp mem).2
  rw [Nat.sub_zero] at atSlot
  exact (src.user_check _ atSlot).trans (if_pos (List.getElem?_eq_some_iff.mp atSlot).choose)


-- Check the grade on a live and an erased argument, then the two
-- sides of the prefix boundary for a declaration at user slot zero.
#guard Id.run do
  let src : Source := ⟨[⟨"token",intTy,[]⟩],"go",widenTy,["arrow"]⟩
  let s := src.prefixAt 0
  let run := fun q => ({s with locals := [(q,.nat)]}.check intTy (.app widen (.var 0))).bind
    (Usage.run · [true])
  return run .one == some [false] && (run .zero).isNone &&
    (s.formed (.pi .one .universe (.var 0))).isNone &&
    (s.infer (.atom 3)).isNone && (src.signature.infer (.atom 3)).isSome

#print axioms Source.user_check
#print axioms Source.symbol_at
end No.LFRelative
