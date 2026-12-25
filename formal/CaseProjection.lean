import DataSignature
import EliminatorStep

/- A unary indexed case can use a motive which ignores its erased
   subject. Its methods still receive the exact constructor fields,
   and each result uses the constructor's own index. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

def projectedArm (head : Form) (k : Nat) : Form → Option Form
  | .all _ b => return .all false (← projectedArm head (k+1) b)
  | .allMotive _ b => return .allMotive false (← projectedArm head (k+1) b)
  | .implicitNat b => return .arr true .zero (.atom 0) (← projectedArm head (k+1) b)
  | .arr _ q a b => return .arr true q a (← projectedArm head (k+1) b)
  | .natArg h i => if h = head then some (.motive k i) else none
  | _ => none

def projectedCase (head arm : Form) (rest : List Form) : Form :=
  .allMotive false (.implicitNat (.arr true .one (subject head [.nat])
    (.arr false .one (tupleForm arm rest) (.motive 3 (.var 2)))))

def DataBlock.projected (d : DataBlock) : Option Form := do
  guard (d.params = [.nat])
  let a :: as ← (d.ctors.map Prod.snd).mapM (projectedArm d.head 2) | failure
  let t := projectedCase d.head a as
  guard (t.supported && (remaining 256 t 32768).isSome)
  return t

theorem DataBlock.projected_shape {d : DataBlock} {t} (ok : d.projected = some t) :
    d.params = [.nat] ∧ ∃ a as, (d.ctors.map Prod.snd).mapM (projectedArm d.head 2) =
      some (a :: as) ∧ t = projectedCase d.head a as := by
  simp [projected,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨params,xs,arms,rest⟩ := ok
  cases xs with
  | nil => contradiction
  | cons a as =>
    simp [Option.bind_eq_some_iff] at rest
    exact ⟨params,a,as,by simpa using arms,rest.2.symm⟩

-- Drop the last subject application at each method result, leaving
-- all field domains untouched. A singleton has no tuple node.
def eraseArm : Raw → Option Raw
  | .pi q a b => return .pi q a (← eraseArm b)
  | .both l r => return .both (← eraseArm l) (← eraseArm r)
  | .app (.app (.var x) i) _ => some (.app (.var x) i)
  | _ => none

-- The event language represents a unary motive with nat -> type.
-- Its original telescope quantifies both index and subject at zero.
-- The linear subject of the eliminator itself stays in place.
def eraseSubject : Raw → Option Raw
  | .pi .zero (.pi .zero .nat (.pi .zero h .universe))
      (.pi .zero .nat (.pi .one s (.pi .one hs (.app (.app (.var 3) (.var 2)) (.var 1))))) => do
    guard (h = s)
    return .pi .zero (.pi .many .nat .universe)
      (.pi .zero .nat (.pi .one s (.pi .one (← eraseArm hs) (.app (.var 3) (.var 2)))))
  | _ => none

-- A one-layer dependent case adds no hypotheses. Its extra argument
-- is the fully applied constructor, at its actual declaration slot.
private theorem dependent_arm (f slot : Nat) (c : Raw) :
    arm .dependent f 1 (slot,c) =
      products (telescope c).1
        (.app (apps (.var (2 + (telescope c).1.length)) (spine (telescope c).2).2)
          (apps (.atom slot) (variables (telescope c).1.length 0))) := by
  have fields (bs : Telescope) :
      (bs.zipIdx.map (splitField .dependent f)).map Prod.fst = bs := by
    rw [List.map_map]
    exact List.zipIdx_map_fst _ _
  have leaf (bs : Telescope) :
      (bs.zipIdx.map (splitField .dependent f)).filterMap Prod.snd = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro row mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have unchanged : lift 0 0 = id := funext (lift_zero 0)
  simp [arm,fields,leaf,unchanged]

private theorem arm_fields {head : Form} {f k c t}
    (key : head.dataRaw = .atom f) (ok : projectedArm head k c = some t) (v : Raw) :
    eraseArm (products (telescope c.dataRaw).1
      (.app (apps (.var (k + (telescope c.dataRaw).1.length))
        (spine (telescope c.dataRaw).2).2) v)) = some t.dataRaw := by
  induction c generalizing k t with
  | all _ _ ih | allMotive _ _ ih | implicitNat _ ih | arr _ _ _ _ _ ih =>
    simp [projectedArm,Option.bind_eq_some_iff] at ok
    obtain ⟨b,step,rfl⟩ := ok
    simp only [Form.dataRaw,telescope,List.length_cons]
    rw [show ∀ n, k + (n+1) = k+1+n by omega]
    change eraseArm (.pi _ _ (products _ _)) = _
    rw [eraseArm,ih step]
    rfl
  | natArg h i =>
    simp [projectedArm] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [Form.dataRaw,key,telescope,spine,apps,products,eraseArm]
  | _ => simp [projectedArm] at ok

theorem projectedArm_raw {head : Form} {f c t} (key : head.dataRaw = .atom f)
    (ok : projectedArm head 2 c = some t) (slot : Nat) :
    eraseArm (arm .dependent f 1 (slot,c.dataRaw)) = some t.dataRaw := by
  rw [dependent_arm]
  exact arm_fields key ok _

private theorem arm_list {head : Form} {f} (key : head.dataRaw = .atom f)
    (first : Nat) {cs as : List Form}
    (ok : cs.mapM (projectedArm head 2) = some as) :
    ((dataFamily f [.nat] cs first).ctors.map (arm .dependent f 1)).mapM eraseArm =
      some (as.map Form.dataRaw) := by
  simp only [dataFamily]
  rw [← List.zipIdx_map_fst 0 cs] at ok
  generalize cs.zipIdx = rows at *
  induction rows generalizing as with
  | nil => simp at ok; subst as; rfl
  | cons row rows ih =>
    obtain ⟨c,i⟩ := row
    simp only [List.map_cons,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨a,h,rest,t,rfl⟩ := ok
    simp only [List.map_cons,List.mapM_cons,projectedArm_raw key h,ih t]
    rfl

private theorem erase_tuple {arms : List Raw} {a : Form} {as : List Form}
    (ok : arms.mapM eraseArm = some ((a::as).map Form.dataRaw)) :
    eraseArm (tuple arms) = some (tupleForm a as).dataRaw := by
  have step (x : Raw) (xs : List Raw) (y : Form) (ys : List Form) :
      (x::xs).mapM eraseArm = some ((y::ys).map Form.dataRaw) ↔
      eraseArm x = some y.dataRaw ∧ xs.mapM eraseArm = some (ys.map Form.dataRaw) := by
    simp [List.mapM_cons,Option.bind_eq_some_iff]
  induction as generalizing a arms with
  | nil =>
    cases arms with
    | nil => simp at ok
    | cons x xs =>
      obtain ⟨hx,rest⟩ := (step x xs a []).mp ok
      cases xs with
      | nil => exact hx
      | cons => simp [List.mapM_cons,Option.bind_eq_some_iff] at rest
  | cons b bs ih =>
    cases arms with
    | nil => simp at ok
    | cons x xs =>
      obtain ⟨hx,rest⟩ := (step x xs a (b::bs)).mp ok
      cases xs with
      | nil => simp at rest
      | cons y ys =>
        simp [tuple,tupleForm,Form.dataRaw,eraseArm,hx,ih rest]

theorem DataBlock.projected_raw {d : DataBlock} {t} (ok : d.projected = some t) :
    eraseSubject (generated d.family .dependent) = some t.dataRaw := by
  obtain ⟨params,a,as,h,rfl⟩ := projected_shape ok
  have key := d.checkedCase.1
  have idx : d.family.indices = [(.many,.nat)] := by
    unfold DataBlock.family
    rw [params]
    rfl
  have subj : (subject d.head [.nat]).dataRaw = d.family.subject := by
    rw [subject,subject,Form.dataRaw,key,Family.subject,idx]
    rfl
  have hs : eraseArm (handlers d.family .dependent) = some (tupleForm a as).dataRaw := by
    unfold handlers
    rw [idx,List.length_singleton]
    apply erase_tuple
    have ctors : d.family.ctors =
        (dataFamily d.family.id [.nat] (d.ctors.map Prod.snd) d.first).ctors := rfl
    rw [ctors]
    exact arm_list key d.first h
  have op : generated d.family .dependent =
      .pi .zero (.pi .zero .nat (.pi .zero d.family.subject .universe))
        (.pi .zero .nat (.pi .one d.family.subject
          (.pi .one (handlers d.family .dependent) (.app (.app (.var 3) (.var 2)) (.var 1))))) := by
    rw [generated,motive,motiveArgs,Family.erased,idx]
    rfl
  rw [op,eraseSubject]
  simp [projectedCase,Form.dataRaw,subj,hs,guard,indexRaw]

#print axioms DataBlock.projected_shape
#print axioms projectedArm_raw
#print axioms DataBlock.projected_raw
end No.EventText
