import CaseFlow
import ModuleClassDeclarations
import ModuleClassClosed
import PlanTree

/- Register the methods, then visit each helper once in source order.
   Each active helper must refer to a strictly earlier active slot.
   The caller supplies the forwarding rule for its layout. -/
namespace No.ClassReach
set_option autoImplicit false
open EventText (objectKey)
open Eliminators (Ref refs)
open Explicit (Raw)

structure Active (invokesAt : Nat → Prop) where
  slots : Std.HashSet Nat
  invokes : ∀ j ∈ slots, invokesAt j

variable {invokesAt : Nat → Prop}

private def Active.add (acc : Active invokesAt) (j : Nat) (hit : invokesAt j) : Active invokesAt :=
  ⟨acc.slots.insert j,by
    intro i mem
    rcases Std.HashSet.mem_insert.mp mem with same | old
    · exact (eq_of_beq same).symm ▸ hit
    exact acc.invokes i old⟩

private def Active.step (acc : Active invokesAt) (slot : Nat) (body : Raw)
    (through : ∀ j, Ref.global (objectKey j) ∈ refs 0 body → j < slot →
      invokesAt j → invokesAt slot) : Active invokesAt :=
  let relevant : Ref → Bool
    | .global key => decide (key = objectKey (key/3) ∧ key/3 < slot ∧ key/3 ∈ acc.slots)
    | _ => false
  match found : (refs 0 body).find? relevant with
  | some (.global key) =>
    have hit : key = objectKey (key/3) ∧ key/3 < slot ∧ key/3 ∈ acc.slots :=
      by simpa [relevant] using List.find?_some found
    have ref := List.mem_of_find?_eq_some found
    acc.add slot (through _ (hit.1 ▸ ref) hit.2.1 (acc.invokes _ hit.2.2))
  | _ => acc

@[inline] def scan {α : Type} (methods helpers : List α) (slot : α → Nat) (body : α → Raw)
    (invokesAt : Nat → Prop) (method : ∀ f ∈ methods, invokesAt (slot f))
    (through : ∀ f ∈ helpers, ∀ j, Ref.global (objectKey j) ∈ refs 0 (body f) →
      j < slot f → invokesAt j → invokesAt (slot f)) : Active invokesAt :=
  let start : Active invokesAt := ⟨∅,by simp⟩
  let seeds := methods.attach.foldl (fun acc f => acc.add (slot f.val) (method _ f.property)) start
  helpers.attach.foldl (fun acc f => acc.step (slot f.val) (body f.val) (through _ f.property)) seeds

end No.ClassReach

/- Source names and anonymous dictionaries have different authority.
   A specialized head includes both hidden arguments. Neither the
   dictionary nor the class's private operations is an ordinary head. -/
namespace No.ModuleClassHeads
set_option autoImplicit false
open EventText EventText.Classes EventText.ModuleClassAssembly
open Index PlanTree
open ModuleClassDeclarations (Certificate)
open Eliminators (Ref refs)
open Explicit (Raw)

-- A helper can forward its evidence several times before reaching a
-- method. An identity helper alone cannot witness a dispatch.
inductive Invokes (r : Registration) : Nat → Prop where
  | method {slot : Nat} {body : Raw} : (slot,body) ∈ r.methods → Invokes r slot
  | through {slot prior : Nat} {body : Raw} :
      (slot,body) ∈ r.helpers → Forwarded r (slot,body) →
      Ref.global (objectKey prior) ∈ refs 0 body → prior < slot →
      Invokes r prior → Invokes r slot

private abbrev Active (r : Registration) := ClassReach.Active (Invokes r)

variable {r : Registration}

private def reachable (r : Registration) (layout : Layout r) : Active r :=
  ClassReach.scan r.methods r.helpers Prod.fst Prod.snd (Invokes r)
    (fun _ mem => .method mem) (fun _ mem _ => .through mem (layout.helpers _ mem))

def Visible (a : Assembly) (names : List String) (slot : Nat) :=
  ∃ name, names[slot]? = some name ∧ name ∈ a.visible

def Provided (a : Assembly) (r : Registration) (carrier dict : Nat) : Prop :=
  ModuleClassClosed.first r ≤ dict ∧
  ∃ p, a.providers[dict - ModuleClassClosed.first r]? = some p ∧
    ModuleClassClosed.Direct a.imports p ∧ r.header.atoms[carrier]? = some p.inst.carrier ∧
    (r.header.objects.map Prod.fst)[dict]? = some (instanceName a.probe.name p.inst.carrier)

-- The result itself determines the carrier, before any operand search.
-- This excludes a call whose only possible disambiguation would come
-- from choosing an instance or inspecting a private graph.
def determines : Ty → Bool
  | .arr _ _ b => determines b
  | .tvar 0 => true
  | _ => false

structure Specialization (a : Assembly) (c : Certificate a.probe) (method carrier dict : Nat) : Prop where
  invokes : Invokes c.registration method
  dictionary : (c.registration.instances.lookup carrier).map Prod.fst = some dict
  head : Visible a (c.registration.header.objects.map Prod.fst) method
  provider : Provided a c.registration carrier dict
  inferred : ∃ domain result, (c.declarations.map normal)[method]? =
    some (.allTy (.arr .many domain result)) ∧ determines result

-- A direct call can name its carrier. A specialization alone still
-- needs an enclosing argument to justify an invisible carrier.
structure Call (a : Assembly) (c : Certificate a.probe) (method carrier dict : Nat)
    : Prop extends Specialization a c method carrier dict where
  atom : Visible a c.registration.header.atoms carrier

variable {a : Assembly} {c : Certificate a.probe}

structure Seed (a : Assembly) (c : Certificate a.probe) (j : Nat) : Prop where
  visible : Visible a (c.registration.header.objects.map Prod.fst) j
  source : ∃ k, Visible a c.registration.header.atoms k ∧
    ∃ d ∈ c.registration.header.data, ∃ name pos,
      d.ctors[pos]? = some (name,.atom k) ∧ j = d.first + pos

inductive Legal (a : Assembly) (c : Certificate a.probe) : Nat → Bool → Proof → Prop where
  | bound {n j : Nat} : j < n → Legal a c n false (.localVar j)
  | ctor {n j : Nat} :
      j < c.registration.block.first →
      Seed a c j →
      Legal a c n false (.localVar (n+j))
  | call {n m k d : Nat} {dom b : Ty} : Call a c m k d →
      Legal a c n true
        (.app .many dom (.atTy b (.base (.atom k)) (.localVar (n+m))) (.localVar (n+d)))
  | lam {n : Nat} {on : Bool} {x : Proof} {q : Kernel.Grade} :
      Legal a c (n+1) on x → Legal a c n on (.lam q x)
  | app {n : Nat} {l r : Bool} {f x : Proof} {q : Kernel.Grade} {t : Ty} :
      Legal a c n l f → Legal a c n r x → Legal a c n (l || r) (.app q t f x)
  | pair {n : Nat} {l r : Bool} {x y : Proof} :
      Legal a c n l x → Legal a c n r y → Legal a c n (l || r) (.pair x y)

structure Head (a : Assembly) (c : Certificate a.probe) (s : Scope) where
  ty : Ty
  term : Proof
  active : Bool
  usage : UseCount.Pair
  result : Result s ty term usage
  legal : Legal a c s.objects.length active term

-- Counts are arguments supplied so far. Visible heads include their
-- two implicit arguments. Private calls count only explicit operands.
inductive Origin where
  | plain
  | visible (slot given : Nat)
  | privateCall (slot extra carrier : Nat)
  deriving DecidableEq

inductive Leaf (a : Assembly) (c : Certificate a.probe) (n : Nat) : Origin → Bool → Proof → Prop where
  | plain {t : Proof} : Legal a c n false t → Leaf a c n .plain false t
  | visible {m k d : Nat} {dom b : Ty} : Call a c m k d →
      Leaf a c n (.visible m 2) true
        (.app .many dom (.atTy b (.base (.atom k)) (.localVar (n+m))) (.localVar (n+d)))
  | privateCall {m k d : Nat} {dom b : Ty} : Specialization a c m k d →
      2 ≤ k → ¬ Visible a c.registration.header.atoms k →
      Leaf a c n (.privateCall m 0 k) true
        (.app .many dom (.atTy b (.base (.atom k)) (.localVar (n+m))) (.localVar (n+d)))

structure Candidate (a : Assembly) (c : Certificate a.probe) (s : Scope) where
  ty : Ty
  term : Proof
  active : Bool
  usage : UseCount.Pair
  result : Result s ty term usage
  origin : Origin
  legal : Leaf a c s.objects.length origin active term

-- An inventory is shared across all lexical scopes. No method is
-- specialized until a concrete result carrier is requested.
structure Inventory (a : Assembly) (c : Certificate a.probe) where
  private reached : Active c.registration
  private globals : Array Ty
  private names : Array String
  private visible : Std.HashSet String
  private labels : names = (c.registration.header.objects.map Prod.fst).toArray
  private known : visible = Std.HashSet.ofList a.visible
  private decls : globals = (c.declarations.map normal).toArray

def inventory (a : Assembly) (c : Certificate a.probe) : Option (Inventory a c) :=
  some ⟨reachable _ c.layout,(c.declarations.map normal).toArray,
    (c.registration.header.objects.map Prod.fst).toArray,Std.HashSet.ofList a.visible,rfl,rfl,rfl⟩

private def Inventory.name (i : Inventory a c) (slot : Nat) :
    Option (PLift (Visible a (c.registration.header.objects.map Prod.fst) slot)) := do
  let ⟨label,atSlot⟩ ← (i.names[slot]?).attach
  if ok : i.visible.contains label then
    return ⟨label,by simpa [i.labels] using atSlot,by
      simpa [i.known,Std.HashSet.contains_ofList] using ok⟩
  failure

-- An unrestricted dictionary extends only a spine rooted at skip.
-- A bare linear variable is still an ordinary head, never a prefix here.
private def zeroUse : (f : Usage.Flow) → Option (PLift (UseCount.Cert f ⟨0,0⟩))
  | .skip => some ⟨.skip⟩
  | .seq f (.many .skip) => (zeroUse f).map fun h => ⟨.seq h.down (.many .skip)⟩
  | _ => none

private def counted (f : Usage.Flow) : Option {x : UseCount.Pair // UseCount.Cert f x} :=
  match f with
  | .read j => some ⟨⟨2^j,1⟩,.read j⟩
  | f => (zeroUse f).map fun h => ⟨⟨0,0⟩,h.down⟩

theorem dictionary_use {gs : Grades} {head : Proof} (skip : head.flow gs = .skip)
    (args : List (Ty × Nat)) (unrestricted : ∀ d ∈ args, (Proof.localVar d.2).flow gs = .skip) :
    UseCount.Cert ((args.foldl (fun f d => .app .many d.1 f (.localVar d.2)) head).flow gs)
      ⟨0,0⟩ := by
  apply PLift.down
  apply Option.get (zeroUse _)
  have start : (zeroUse (head.flow gs)).isSome := by rw [skip]; rfl
  clear skip
  induction args generalizing head with
  | nil => exact start
  | cons d ds ih =>
    apply ih (fun x hx => unrestricted x (List.mem_cons_of_mem _ hx))
    change (zeroUse (.seq (head.flow gs) (.many ((Proof.localVar d.2).flow gs)))).isSome
    rw [unrestricted d (by simp), zeroUse, Option.isSome_map]
    exact start

example : (counted (.read 2)).map Subtype.val = some ⟨4,1⟩ ∧
    (counted (.seq (.seq .skip (.many .skip)) (.many .skip))).map Subtype.val = some ⟨0,0⟩ ∧
    (counted (.seq .skip (Quantitative.arg .one .skip))).isNone ∧
    (counted (.seq .skip (Quantitative.arg .zero .skip))).isNone ∧
    (counted (.seq (.read 0) (.many .skip))).isNone ∧
    (counted (.seq .skip (.many (.read 0)))).isNone :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {s : Scope}

def checked (s : Scope) (ty : Ty) (term : Proof) :
    Option {u : UseCount.Pair // Result s ty term u} := do
  if ok : term.fitsIn s.motives s.types s.indices ∧ Index.check s.context ty term then
    let ⟨usage,cert⟩ ← counted (term.flow s.grades)
    return ⟨usage,ok.1,ok.2,cert⟩
  failure

private def admit (ty : Ty) (term : Proof) {on : Bool}
    (legal : Legal a c s.objects.length on term) : Option (Head a c s) := do
  let ⟨usage,ok⟩ ← checked s ty term
  return ⟨ty,term,on,usage,ok,legal⟩

private structure Dictionary (a : Assembly) (c : Certificate a.probe) (k : Nat) (seen : Bool) where
  slot : Nat
  lookup : (c.registration.instances.lookup k).map Prod.fst = some slot
  carrier : Visible a c.registration.header.atoms k ↔ seen = true
  provider : Provided a c.registration k slot

private def dictionary (i : Inventory a c) (k : Nat) :
    Option ((seen : Bool) × Dictionary a c k seen) := do
  let r := c.registration
  let ⟨label,atKey⟩ ← (r.header.atoms[k]?).attach
  let ⟨d,look⟩ ← ((r.instances.lookup k).map Prod.fst).attach
  let start := ModuleClassClosed.first r
  let ⟨p,atSlot⟩ ← (a.providers[d-start]?).attach
  if ok : start ≤ d ∧ p.owner.all a.imports.contains ∧
      label = p.inst.carrier ∧ i.names[d]? = some (instanceName a.probe.name p.inst.carrier) then
    have direct : ModuleClassClosed.Direct a.imports p := by
      have found := ok.2.1
      unfold ModuleClassClosed.Direct
      cases owner : p.owner <;> simp_all [Option.all]
    have visibility : Visible a r.header.atoms k ↔ i.visible.contains label = true := by
      simp [Visible,atKey,i.known,Std.HashSet.contains_ofList]
    return ⟨i.visible.contains label,d,look,visibility,
      ok.1,p,atSlot,direct,by rw [atKey,ok.2.2.1],by simpa [i.labels] using ok.2.2.2⟩
  failure

private def select (i : Inventory a c) (k : Nat) : Option (Dictionary a c k true) := do
  let ⟨true,d⟩ ← dictionary i k | failure
  return d

private structure InstanceHead (a : Assembly) (c : Certificate a.probe) (j k d : Nat) where
  dom : Ty
  body : Ty
  ret : Ty
  call : Specialization a c j k d

private def inferHead (i : Inventory a c) {k : Nat} {seen : Bool}
    (d : Dictionary a c k seen) (j : Nat) : Option (InstanceHead a c j k d.slot) := do
  if hit : j ∈ i.reached.slots then
    let visible ← i.name j
    let ⟨ty,atSlot⟩ ← (i.globals[j]?).attach
    let .allTy (.arr .many domain result) := ty | failure
    let ⟨_,enabled⟩ ← (guard (determines result) : Option Unit).attach
    let b := Ty.arr .many domain result
    let atom := Ty.base (.atom k)
    let .arr .many dom ret := normal (instTy b atom) | failure
    let call : Specialization a c j k d.slot := ⟨i.reached.invokes j hit,d.lookup,
      visible.down,d.provider,domain,result,
      by simpa [i.decls] using atSlot,by simpa [guard] using enabled⟩
    return ⟨dom,b,ret,call⟩
  failure

private def specialize (i : Inventory a c) (s : Scope) {k : Nat}
    (d : Dictionary a c k true) (j : Nat) : Option (Head a c s) := do
  let h ← inferHead i d j
  admit h.ret _ (.call (dom:=h.dom) (b:=h.body) ⟨h.call,d.carrier.mpr rfl⟩)

-- Inspect one proposed specialized head without generating a row.
def dispatch (i : Inventory a c) (s : Scope) (carrier method : Nat) :
    Option (Head a c s) := do
  specialize i s (← select i carrier) method

private def returns (k : Nat) : Ty → Bool
  | .arr _ _ b => returns k b
  | .base (.atom j) => j == k
  | _ => false

private def bound (a : Assembly) (c : Certificate a.probe) (s : Scope) (k : Nat) :
    List (Head a c s) :=
  s.objects.zipIdx.filterMap fun (ty,j) => do
    guard (returns k ty)
    if lt : j < s.objects.length then return ← admit ty _ (.bound lt)
    failure

private def seeds (i : Inventory a c) (s : Scope) (k : Nat) : List (Head a c s) :=
  match key : c.registration.header.atoms[k]? with
  | none => []
  | some label =>
    if seen : i.visible.contains label then
      have atom : Visible a c.registration.header.atoms k :=
        ⟨label,key,by simpa [i.known,Std.HashSet.contains_ofList] using seen⟩
      c.registration.header.data.attach.flatMap fun ⟨d,block⟩ =>
        d.ctors.zipIdx.attach.filterMap fun ⟨((name,form),pos),row⟩ => do
          let j := d.first + pos
          if ok : j < c.registration.block.first ∧ form = .atom k then
            let visible ← i.name j
            have ctor := List.mem_zipIdx_iff_getElem?.mp row
            have source : Seed a c j :=
              ⟨visible.down,k,atom,d,block,name,pos,by simpa [ok.2] using ctor,rfl⟩
            return ← admit (.base (.atom k)) _ (.ctor ok.1 source)
          failure
    else []

-- Charge the sizes of the declaration, provider and local tables before
-- enumerating any candidates. Reuse the one provider lookup across calls.
def cost (_i : Inventory a c) (s : Scope) (_carrier : Nat) :=
  1 + c.registration.header.atoms.length + c.declarations.length +
    a.providers.length + s.objects.length

def heads (i : Inventory a c) (s : Scope) (carrier : Nat) : List (Head a c s) :=
  let r := c.registration
  let calls := match select i carrier with
    | none => []
    | some d => (r.methods ++ r.helpers).filterMap fun e => specialize i s d e.1
  calls ++ seeds i s carrier ++ bound a c s carrier

private def candidate (ty : Ty) (term : Proof) {on : Bool} {o : Origin}
    (legal : Leaf a c s.objects.length o on term) : Option (Candidate a c s) := do
  let ⟨u,ok⟩ ← checked s ty term
  return ⟨ty,term,on,u,ok,o,legal⟩

private def plain (h : Head a c s) : Option (Candidate a c s) :=
  if off : h.active = false then
    some ⟨h.ty,h.term,false,h.usage,h.result,.plain,.plain (off ▸ h.legal)⟩
  else none

-- Only the application rule can discharge a private call's obligation.
-- Seeds always need a visible carrier, even in an operand position.
def candidates (i : Inventory a c) (s : Scope) (carrier : Nat) (allowPrivate : Bool) :
    List (Candidate a c s) :=
  let r := c.registration
  let slots := r.methods ++ r.helpers
  let calls := match dictionary i carrier with
    | some ⟨true,d⟩ => slots.filterMap fun e => do
      let h ← inferHead i d e.1
      candidate h.ret _ (.visible (dom:=h.dom) (b:=h.body) ⟨h.call,d.carrier.mpr rfl⟩)
    | some ⟨false,d⟩ =>
      if ok : allowPrivate ∧ 2 ≤ carrier then
        slots.filterMap fun e => do
          let h ← inferHead i d e.1
          candidate h.ret _ (.privateCall (dom:=h.dom) (b:=h.body) h.call ok.2
            (fun v => Bool.false_ne_true (d.carrier.mp v)))
      else []
    | none => []
  calls ++ (seeds i s carrier ++ bound a c s carrier).filterMap plain

variable {n m k d : Nat} {e : Proof} {on : Bool}

-- The grammar permits type application only inside a specialized call.
-- Its presence therefore distinguishes active subterms for the inverse.
def active : Proof → Bool
  | .atTy .. => true
  | .lam _ x => active x
  | .app _ _ x y | .pair x y => active x || active y
  | _ => false

theorem Legal.isActive (h : Legal a c n on e) : active e = on := by
  induction h <;> simp_all [active]

theorem Specialization.selects (call : Specialization a c m k d) (n : Nat) :
    Selected c.registration n (n+m) k (n+d) ∨
      Called c.registration n (n+m) k (n+d) := by
  have lookup := call.dictionary
  obtain ⟨entry,found,rfl⟩ := Option.map_eq_some_iff.mp lookup
  cases call.invokes with
  | method hit => exact .inl ⟨⟨_,hit,rfl⟩,by simp [found]⟩
  | through hit _ _ _ _ => exact .inr ⟨⟨_,hit,rfl⟩,by simp [found]⟩

-- The selected method or helper and its particular dictionary were both
-- checked against their own strict prefix, even if absent from a graph.
theorem Specialization.typed (call : Specialization a c m k d) :
    ∃ body raw,
      ((m,body) ∈ c.registration.methods ∨ (m,body) ∈ c.registration.helpers) ∧
      c.registration.instances.lookup k = some (d,raw) ∧
      Nonempty (SourceEntry c.registration c.declarations (m,body)) ∧
      Nonempty (SourceEntry c.registration c.declarations (d,raw)) := by
  have selected : ∃ body, (m,body) ∈ c.registration.methods ++ c.registration.helpers := by
    cases call.invokes with
    | method hit => exact ⟨_,List.mem_append_left _ hit⟩
    | through hit _ _ _ _ => exact ⟨_,List.mem_append_right _ hit⟩
  obtain ⟨body,mem⟩ := selected
  obtain ⟨checked,_⟩ := c.bodies _ (List.mem_append_left _ mem)
  obtain ⟨⟨slot,raw⟩,found,rfl⟩ := Option.map_eq_some_iff.mp call.dictionary
  obtain ⟨_,_,split,_⟩ := List.lookup_eq_some_iff.mp found
  have registered : (k,slot,raw) ∈ c.registration.instances := by simp [split]
  obtain ⟨instanceBody,_⟩ :=
    c.bodies _ (List.mem_append_right _ (List.mem_map_of_mem (f:=Prod.snd) registered))
  exact ⟨body,raw,List.mem_append.mp mem,found,⟨checked⟩,⟨instanceBody⟩⟩

theorem Specialization.unique {m' d' : Nat} (left : Specialization a c m k d)
    (right : Specialization a c m' k d') :
    d = d' := Option.some.inj (left.dictionary.symm.trans right.dictionary)

theorem Call.selects (call : Call a c m k d) (n : Nat) :
    Selected c.registration n (n+m) k (n+d) ∨
      Called c.registration n (n+m) k (n+d) :=
  call.toSpecialization.selects n

theorem Call.typed (call : Call a c m k d) :
    ∃ body raw,
      ((m,body) ∈ c.registration.methods ∨ (m,body) ∈ c.registration.helpers) ∧
      c.registration.instances.lookup k = some (d,raw) ∧
      Nonempty (SourceEntry c.registration c.declarations (m,body)) ∧
      Nonempty (SourceEntry c.registration c.declarations (d,raw)) :=
  call.toSpecialization.typed

theorem Call.unique {m' d' : Nat} (left : Call a c m k d) (right : Call a c m' k d') :
    d = d' := left.toSpecialization.unique right.toSpecialization

theorem Legal.coherent (h : Legal a c n on e) : Coherent c.registration n e := by
  induction h with
  | bound lt => exact .atom (Nat.lt_of_lt_of_le lt (Nat.le_add_right ..))
  | ctor lt _ => exact .atom (Nat.add_lt_add_left lt _)
  | @call n _ _ _ _ _ ok =>
    rcases ok.selects n with method | helper
    · exact .method method
    · exact .helper helper
  | lam _ t => exact .lam t
  | app _ _ f x => exact .app f x
  | pair _ _ x y => exact .pair x y

-- A dispatch witness names an actual subterm, including the shifts of
-- both the method and its evidence under enclosing proof binders.
inductive OccursAt : Nat → Proof → Nat → Nat → Nat → Nat → Prop where
  | call {n i j m k d : Nat} {dom b : Ty} : i = n+m → j = n+d →
      OccursAt n (.app .many dom (.atTy b (.base (.atom k)) (.localVar i)) (.localVar j)) n m k d
  | lam {s n m k d : Nat} {e : Proof} {q : Kernel.Grade} :
      OccursAt (s+1) e n m k d → OccursAt s (.lam q e) n m k d
  | fn {s n m k d : Nat} {e : Proof} {q : Kernel.Grade} {t : Ty} {x : Proof} :
      OccursAt s e n m k d → OccursAt s (.app q t e x) n m k d
  | arg {s n m k d : Nat} {e : Proof} {q : Kernel.Grade} {t : Ty} {f : Proof} :
      OccursAt s e n m k d → OccursAt s (.app q t f e) n m k d
  | left {s n m k d : Nat} {e x : Proof} :
      OccursAt s e n m k d → OccursAt s (.pair e x) n m k d
  | right {s n m k d : Nat} {e x : Proof} :
      OccursAt s e n m k d → OccursAt s (.pair x e) n m k d

abbrev Occurs := OccursAt 0

theorem Legal.calls {depth : Nat} (h : Legal a c n on e) (occ : OccursAt n e depth m k d) :
    Call a c m k d := by
  induction occ generalizing on with
  | call i j =>
    cases h with
    | call ok =>
      obtain rfl := Nat.add_left_cancel i
      obtain rfl := Nat.add_left_cancel j
      exact ok
    | app first _ => cases first
  | lam _ ih => cases h with | lam body => exact ih body
  | fn child ih =>
    cases h with
    | call => cases child
    | app f _ => exact ih f
  | arg child ih =>
    cases h with
    | call => cases child
    | app _ x => exact ih x
  | left _ ih => cases h with | pair x _ => exact ih x
  | right _ ih => cases h with | pair _ y => exact ih y

theorem Legal.dispatch (h : Legal a c n true e) :
    ∃ depth method carrier dict, OccursAt n e depth method carrier dict ∧
      Call a c method carrier dict := by
  generalize enabled : true = on at h
  induction h with
  | bound | ctor => contradiction
  | call ok => exact ⟨_,_,_,_,.call rfl rfl,ok⟩
  | lam _ ih =>
    obtain ⟨_,_,_,_,occ,hit⟩ := ih enabled
    exact ⟨_,_,_,_,.lam occ,hit⟩
  | app _ _ l r =>
    rcases Bool.or_eq_true_iff.mp enabled.symm with left | right
    · obtain ⟨_,_,_,_,occ,hit⟩ := l left.symm
      exact ⟨_,_,_,_,.fn occ,hit⟩
    · obtain ⟨_,_,_,_,occ,hit⟩ := r right.symm
      exact ⟨_,_,_,_,.arg occ,hit⟩
  | pair _ _ l r =>
    rcases Bool.or_eq_true_iff.mp enabled.symm with left | right
    · obtain ⟨_,_,_,_,occ,hit⟩ := l left.symm
      exact ⟨_,_,_,_,.left occ,hit⟩
    · obtain ⟨_,_,_,_,occ,hit⟩ := r right.symm
      exact ⟨_,_,_,_,.right occ,hit⟩

#print axioms dictionary_use
#print axioms checked
#print axioms candidates
#print axioms heads
#print axioms dispatch
#print axioms Specialization.selects
#print axioms Specialization.typed
#print axioms Specialization.unique
#print axioms Call.selects
#print axioms Call.typed
#print axioms Call.unique
#print axioms Legal.isActive
#print axioms Legal.coherent
#print axioms Legal.calls
#print axioms Legal.dispatch
-- Recover the exact head that passed the direct reader, including its
-- annotations. Constructors and local variables are always inactive.
private theorem admit_ok {h : Head a c s} {on : Bool} {t : Ty} {e : Proof}
    {ok : Legal a c s.objects.length on e} (got : admit t e ok = some h) :
    h.ty = t ∧ h.term = e ∧ h.active = on := by
  unfold admit at got
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp got
  cases eq
  exact ⟨rfl,rfl,rfl⟩

private theorem from_calls {i : Inventory a c} {k : Nat} {h : Head a c s}
    (mem : h ∈ heads i s k) (active : h.active = true) :
    ∃ j, dispatch i s k j = some h := by
  unfold heads at mem
  dsimp only at mem
  rcases List.mem_append.mp mem with earlier | localHead
  · rcases List.mem_append.mp earlier with calls | seed
    · split at calls <;> try contradiction
      rename_i d found
      obtain ⟨slot,_,chosen⟩ := List.mem_filterMap.mp calls
      exact ⟨slot.1,by simpa [dispatch,found] using chosen⟩
    unfold seeds at seed
    split at seed <;> try contradiction
    split at seed <;> try contradiction
    obtain ⟨_,_,row⟩ := List.mem_flatMap.mp seed
    obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp row
    dsimp only at hit
    split at hit <;> try contradiction
    obtain ⟨_,_,selected⟩ := Option.bind_eq_some_iff.mp hit
    simp only [bind_pure] at selected
    have := (admit_ok selected).2.2
    simp [active] at this
  unfold bound at localHead
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp localHead
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp hit
  split at more <;> try contradiction
  simp only [bind_pure] at more
  have := (admit_ok more).2.2
  simp [active] at this

private noncomputable def application (n k j d : Nat) (dom b : Ty) : Proof :=
  .app .many dom (.atTy b (.base (.atom k)) (.localVar (n+j))) (.localVar (n+d))

-- Scope affects the two global addresses and the final admission check.
-- Selection of the method, dictionary and domain stays fixed.
private theorem dispatch_at {i : Inventory a c} {k j : Nat} {h : Head a c s}
    (hit : dispatch i s k j = some h) :
    ∃ dom b d, ∃ ok : Call a c j k d,
      h.term = application s.objects.length k j d dom b ∧
      ∀ s' : Scope, dispatch i s' k j =
        admit h.ty (application s'.objects.length k j d dom b) (.call ok) := by
  unfold dispatch at hit ⊢
  obtain ⟨d,found,read⟩ := Option.bind_eq_some_iff.mp hit
  simp only [found,Option.bind_eq_bind,Option.bind_some]
  unfold specialize at read ⊢
  obtain ⟨v,chosen,ok⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨ty,term,_⟩ := admit_ok ok
  refine ⟨v.dom,v.body,d.slot,⟨v.call,d.carrier.mpr rfl⟩,term,?_⟩
  intro s'
  rw [ty,chosen]
  rfl

-- Active inventory entries came from exactly the same specialization
-- as the direct reader. The global's slot identifies the query.
theorem dispatch_of_heads {i : Inventory a c} {k j d : Nat} {h : Head a c s}
    {dom b : Ty} (mem : h ∈ heads i s k) (enabled : h.active = true)
    (term : h.term = .app .many dom (.atTy b (.base (.atom k)) (.localVar (s.objects.length+j)))
      (.localVar (s.objects.length+d))) : dispatch i s k j = some h := by
  obtain ⟨slot,hit⟩ := from_calls mem enabled
  obtain ⟨_,_,_,_,shape,_⟩ := dispatch_at hit
  have same := shape.symm.trans term
  simp [application] at same
  rwa [← same.2.1.2]

-- At top level both references are globals. After the caller's
-- separate type check, they have the zero footprint accepted by admit.
theorem dispatch_outer {i : Inventory a c} {k j d : Nat} {h : Head a c s}
    {dom b : Ty} {ts : List Ty} {ordinary : Nat}
    (hit : dispatch i s k j = some h)
    (term : h.term = .app .many dom (.atTy b (.base (.atom k)) (.localVar (s.objects.length+j)))
      (.localVar (s.objects.length+d)))
    (checked : Result (outer ts ordinary) h.ty
      (.app .many dom (.atTy b (.base (.atom k)) (.localVar j)) (.localVar d)) ⟨0,0⟩) :
    ∃ x, dispatch i (outer ts ordinary) k j = some x ∧
      x.term = .app .many dom (.atTy b (.base (.atom k)) (.localVar j)) (.localVar d) ∧
      x.ty = h.ty := by
  obtain ⟨u,v,dict,call,shape,other⟩ := dispatch_at hit
  have same := shape.symm.trans term
  simp [application] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  rw [other]
  simp only [application,outer,Nat.zero_add,List.length_nil] at checked ⊢
  obtain ⟨fits,verify,_⟩ := checked
  have slots := verify
  simp only [Scope.context,Index.check,List.nil_append,Bool.and_eq_true,decide_eq_true_eq] at slots
  have countedShape : (counted ((Proof.app .many u (.atTy v (.base (.atom k)) (.localVar j))
      (.localVar dict)).flow (Index.signature ts))).isSome := by
    simp only [Proof.flow]
    rw [CaseFlow.lookup slots.1.2,CaseFlow.lookup slots.2]
    rfl
  obtain ⟨cert,present⟩ := Option.isSome_iff_exists.mp countedShape
  unfold admit checked
  rw [dif_pos ⟨fits,verify⟩]
  simp only [present]
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms dispatch_of_heads
#print axioms dispatch_outer
end No.ModuleClassHeads
