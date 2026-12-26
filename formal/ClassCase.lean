import ClassSource
import DefinitionCheck
import SubjectSource

/- An ordinary case at the end of an instance equation. The source
   header supplies the eliminator, type argument, and constructor order.
   The ordinary definition checker still verifies the entire dictionary. -/
namespace No.EventText.Classes.Case
open Explicit (Raw)
open Eliminators
open Index (Ty)

-- readTy interprets the carrier in the original mixed telescope.
-- Locals are then accumulated nearest first, as in the raw term.
def spine : Nat → Ty → List Ty → Option (List Ty × Ty)
  | 0,t,locals => some (locals,t)
  | n+1,.arr _ a b,locals => spine n b (a::locals)
  | _,_,_ => none

def atom (carrier : Nat) : Ty → Option Nat
  | .tvar 0 => some carrier
  | .base (.atom i) => some i
  | _ => none

-- Require a whole equation telescope ending at an atomic result.
def signature (carrier : Nat) (method : Form) (args : List String) (i : Nat) :
    Option (Nat × Nat) := do
  guard (ordinary method)
  let ty ← IndexEvents.readTy [.typeVar] method
  let (locals,result) ← spine args.length ty []
  return (← atom carrier (← locals[i]?),← atom carrier result)

-- Read in the entire lexical telescope, including the equation arguments.
-- Both local telescopes are ordinary, so neither hides a type operand.
def readArm (h : Header) (method : Form) (args : List String) (a : Arm) : Option Raw := do
  let vars := args ++ a.vars
  let types := (h.objects.map Prod.snd).toArray
  DefinitionChain.readBody (h.objects.map Prod.fst) (types.push method)
    ⟨types.size,a.name,vars ++ "=>" :: a.body⟩

def handler (h : Header) (method : Form) (args : List String) (arms : List Arm)
    (ctor : String × Form) : Option Raw := do
  let a ← arms.find? (·.name == ctor.1)
  guard (ordinary ctor.2 && (IndexEvents.readTy [] ctor.2).isSome)
  guard (a.vars.length = (telescope ctor.2.dataRaw).1.length)
  let arm ← strip args.length (← readArm h method args a)
  let _ ← strip a.vars.length arm
  return arm

def call (d : DataBlock) (answer i : Nat) (handlers : List Raw) : Raw :=
  .app (.app (.app (.atom (objectKey d.caseSlot))
    (Form.atom answer).dataRaw) (.var i)) (Subject.bundle handlers)

def lower (h : Header) (carrier : Nat) (method : Form) (args : List String)
    (body : CaseBody) : Option Raw := do
  let i ← args.reverse.idxOf? body.subject
  let (subject,answer) ← signature carrier method args i
  let d ← h.data.find? (fun d => decide (d.head = .atom subject ∧ d.params = []))
  let labels := body.arms.map Arm.name
  guard (labels.Nodup ∧ labels.Perm (d.ctors.map Prod.fst))
  let handlers ← d.ctors.mapM (handler h method args body.arms)
  return closeLams args.length (call d answer i handlers)

-- The same constructor slot determines both the generated arm type and
-- the source handler selected through the right-associated bundle.
def Selected (h : Header) (method : Form) (args : List String) (arms : List Arm)
    (d : DataBlock) (handlers : List Raw) (j : Nat) (name : String) (ty : Form) : Prop :=
  let branch := arm .simple d.family.id d.family.indices.length
  h.objects[d.first+j]? = some (name,ty) ∧ ordinary ty = true ∧
    ∃ a ∈ arms, a.name = name ∧ a.vars.length = (telescope ty.dataRaw).1.length ∧
      ∃ core fn, let term := closeLams a.vars.length core
        readArm h method args a = some (closeLams args.length term) ∧
        handlers[j]? = some term ∧
        Eliminators.project (Subject.bundle handlers) j (d.family.ctors.map branch) =
          some (fn,branch (objectKey (d.first+j),ty.dataRaw)) ∧
        ∀ env, Forward env fn term

def Correct (h : Header) (carrier : Nat) (method : Form) (args : List String)
    (body : CaseBody) (raw : Raw) : Prop :=
  ∃ i subject answer d handlers,
    args.reverse[i]? = some body.subject ∧
    signature carrier method args i = some (subject,answer) ∧
    d ∈ h.data ∧ d.head = .atom subject ∧ d.params = [] ∧
    h.objects[d.caseSlot]? = some (d.name ++ "_case",d.caseType) ∧
    d.caseType.dataRaw = generated d.family .simple ∧
    (body.arms.map Arm.name).Nodup ∧ (body.arms.map Arm.name).Perm (d.ctors.map Prod.fst) ∧
    raw = closeLams args.length (call d answer i handlers) ∧
    handlers.length = d.ctors.length ∧
    ∀ {j : Nat} {name ty}, d.ctors[j]? = some (name,ty) →
      Selected h method args body.arms d handlers j name ty

theorem width {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,tail,rfl⟩ := ok
    exact congrArg Nat.succ (ih tail)

theorem selected {h : Header} {method args arms d handlers j name ty}
    (declared : d ∈ h.data)
    (built : d.ctors.mapM (handler h method args arms) = some handlers)
    (row : d.ctors[j]? = some (name,ty)) :
    Selected h method args arms d handlers j name ty := by
  obtain ⟨term,ok,slot⟩ := mapped_slot built row
  unfold handler at ok
  obtain ⟨a,find,rest⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,Option.bind_eq_some_iff] at rest
  obtain ⟨⟨plain,_⟩,arity,raw,read,outer,core,inner⟩ := rest
  have src := strip_exact outer
  have fields := strip_exact inner
  rw [src,fields] at read
  rw [fields] at slot
  let branch := arm .simple d.family.id d.family.indices.length
  have head := (d.constructorAt row).1
  have target : (d.family.ctors.map branch)[j]? =
      some (branch (objectKey (d.first+j),ty.dataRaw)) := by rw [List.getElem?_map,head]; rfl
  obtain ⟨fn,pick⟩ := projected target (Subject.bundle handlers)
  have size : (d.family.ctors.map branch).length = handlers.length := by
    simp [width built,DataBlock.family,dataFamily]
  have matched := List.find?_some find
  exact ⟨(h.history.slots d declared).ctorAt row,plain,a,List.mem_of_find?_eq_some find,
    beq_iff_eq.mp matched,arity,core,fn,read,slot,pick,
    fun env => Subject.bundle_projection size pick slot (Forward.refl (p:=env))⟩

theorem lowered {h carrier method args body raw}
    (ok : lower h carrier method args body = some raw) :
    Correct h carrier method args body raw := by
  unfold lower at ok
  obtain ⟨i,localSlot,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨subject,answer⟩,sig,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,coverage,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨handlers,built,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have test := List.find?_some found
  obtain ⟨exactHead,simple⟩ := of_decide_eq_true test
  have mem := List.mem_of_find?_eq_some found
  have cover : (body.arms.map Arm.name).Nodup ∧
      (body.arms.map Arm.name).Perm (d.ctors.map Prod.fst) := by simpa [guard] using coverage
  refine ⟨i,subject,answer,d,handlers,?_,sig,mem,exactHead,simple,(h.history.slots d mem).caseAt,
    d.exactCase,cover.1,cover.2,rfl,width built,fun row => selected mem built row⟩
  obtain ⟨hi,val,_⟩ := List.findIdx?_eq_some_iff_getElem.mp localSlot
  rw [List.getElem?_eq_getElem hi,beq_iff_eq.mp val]

#print axioms selected
#print axioms lowered
end No.EventText.Classes.Case
