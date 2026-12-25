import PlanApplication
import PlanOrder

/- A permutation of the marker indices determines both the order
   of the marker arguments and the erased motive. Ordinary child
   choices and physical addresses remain independent. -/
namespace No.PlanTree
open Index Pattern Pattern.Telescope

namespace Symbolic

private def erased : List Nat → Ty → List Step
  | [], _ => []
  | i::is, .pi .zero b => .atNat .zero b (.var i) none :: erased is (normal (inst b (.var i)))
  | _, _ => []

private def steps (o : Orbit) (goal : Ty) (xs : List Nat) : List Step :=
  let k := xs.length
  let b := Tower.body o.key k goal
  let p := abstractMotive xs o.payload
  .motiveArg k b p :: (erased xs (normal (instMotive b p)) ++ (o.ports xs).map Step.input)

-- Peel an arbitrary erased prefix. The simultaneous application
-- equality supplies the successive codomains, including their scopes.
private theorem prepend_erased {s : Scope} {xs : List Nat} {goal t : Ty} {ts : List Step}
    (bound : ∀ i ∈ xs, i < s.indices) (ready : Ready s t)
    (run : Tower.apply (xs.map Ix.var) t = some (required goal ts))
    (tail : coherent s goal ts) :
    let all := erased xs t ++ ts
    required goal all = t ∧ coherent s goal all ∧
      positions all = xs ++ positions ts ∧ levels all = levels ts ∧ inputs all = inputs ts := by
  induction xs generalizing t with
  | nil =>
    simp only [List.map_nil,Tower.apply,Option.some.injEq] at run
    simp [erased,run,tail]
  | cons i xs ih =>
    cases t with
    | pi q b =>
      cases q with
      | zero =>
        have fit : (Ix.var i).fits s.indices := decide_eq_true (bound i List.mem_cons_self)
        have next : Ready s (normal (inst b (.var i))) :=
          ⟨Index.Scope.normal_fits (Index.Scope.inst_fits ready.1 fit),normal_idem _⟩
        obtain ⟨eq,rest,order,pins,ds⟩ :=
          ih (fun j m => bound j (List.mem_cons_of_mem _ m)) next run
        simp [erased,required,coherent,origin,ready,fit,eq,rest,positions,levels,inputs,order,pins,ds]
      | _ => contradiction
    | _ => contradiction

private theorem ports {s : Scope} {o : Orbit} {goal : Ty} {xs : List Nat}
    (bound : ∀ i ∈ xs, i < s.indices) (ready : Ready s goal) (value : Ready s o.payload) :
    let ts := (o.ports xs).map Step.input
    required goal ts = Tower.spine o.key (xs.map Ix.var) (arrow .one o.payload goal) ∧
      coherent s goal ts ∧ positions ts = [] ∧ levels ts = [] ∧ inputs ts = o.ports xs := by
  induction xs with
  | nil =>
    simp [Orbit.ports,required,Tower.spine,Port.ty,Port.grade,coherent,ready,value,positions,levels,inputs]
  | cons i xs ih =>
    have first : Ready s (Ty.pred o.key (.var i)) := by
      simp [Ready,Ty.pred,Ty.fitsIn,Args.fitsIn,Ix.fits,bound i List.mem_cons_self,normal,Args.normal,Ix.normal]
    obtain ⟨eq,tail,order,pins,ds⟩ := ih (fun j m => bound j (List.mem_cons_of_mem _ m))
    have cons : o.ports (i::xs) = Port.linear (Ty.pred o.key (.var i)) :: o.ports xs := rfl
    simp [cons,required,coherent,Port.ty,Port.grade,first,tail,eq,positions,levels,inputs,order,pins,ds]
    rfl

abbrev Legal (s : Scope) (goal : Ty) (o : Orbit) (ds : List Port) :=
  o.indices.Nodup ∧ o.indices ≠ [] ∧ (∀ i ∈ o.indices, i < s.indices) ∧
  Ready s goal ∧ Ready s o.payload ∧ Ready s (o.signature goal) ∧
  (Tower.body o.key o.indices.length goal).arityOk 0 o.indices.length ∧
  o.id < s.objects.length+s.ordinary ∧
  Index.check s.context (o.signature goal) (.localVar o.id) ∧
  Usage.run ((Proof.localVar o.id).flow s.grades) [] = some [] ∧
  (Exchange.align ds (o.ports o.indices)).isSome

def active (goal : Ty) (o : Orbit) (ds : List Port) (xs : List Nat) : Heads :=
  let order := (Exchange.align ds (o.ports xs)).getD []
  ⟨[],ds,[⟨o.id,steps o goal xs⟩],({} : Orders).insert o.id order,none⟩

theorem accepted_order {s : Scope} {goal o ds xs} (legal : Legal s goal o ds)
    (order : o.indices.Perm xs) :
    accepted s goal (active goal o ds xs) ∧ positions (steps o goal xs) = xs := by
  obtain ⟨_,_,bounds,ready,value,head,arity,ordinary,decl,run,reorder⟩ := legal
  have bound : ∀ i ∈ xs, i < s.indices := fun i hit => bounds i (order.mem_iff.mpr hit)
  unfold Orbit.signature at head decl
  rw [order.length_eq] at head arity decl
  let b := Tower.body o.key xs.length goal
  let p := abstractMotive xs o.payload
  have fit := abstractMotive_fits xs value.1 bound
  have start : Ready s (normal (instMotive b p)) :=
    ⟨Index.Scope.normal_fits (Index.Scope.instMotive_fits arity head.1 fit),normal_idem _⟩
  have specialized := Tower.specialized o.key xs value.2 ready.2
  obtain ⟨eq,tail,empty,pins,dsEq⟩ := ports (o:=o) bound ready value
  rw [← eq] at specialized
  obtain ⟨next,valid,path,l,portsEq⟩ := prepend_erased bound start specialized tail
  have ar : (o.ports o.indices).Perm (o.ports xs) :=
    (order.map (fun i => Port.linear (Ty.pred o.key (.var i)))).append_right _
  obtain ⟨ns,nsEq⟩ := Option.isSome_iff_exists.mp
    (Exchange.align_iff.mpr ((Exchange.align_iff.mp reorder).trans ar))
  have check : coherent s goal (steps o goal xs) := by
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨head,fit,arity,next⟩,valid⟩
  have typ : required goal (steps o goal xs) = .allMotive xs.length b := rfl
  have lvl : levels (steps o goal xs) = [] := l.trans pins
  have ds' : inputs (steps o goal xs) = o.ports xs := portsEq.trans dsEq
  constructor
  · simp [active,accepted,ChoiceTape.ordered,nsEq,Std.HashMap.getD_insert,Exchange.aligned nsEq,
      lvl,ds',check,typ,decl,run,ordinary,b]
  · exact path.trans (by rw [empty,List.append_nil])

-- Other declarations keep all their specialization marks. A symbolic
-- declaration dispatches on its own id, and uses the erased index list
-- for the inverse within that branch. A bare natural has no such list.
private def project (ids : List Nat) (k : Nat × List Mark) :=
  if ids.contains k.1 && !(indices k.2).isEmpty then (k.1,[]) else k

def branch (ids : List Nat) (e : Proof) := project ids (stamp e)

abbrev Alternative (ids : List Nat) (s : Scope) (goal : Ty) :=
  Tagged s (Result s goal) (branch ids)

def ordinary {s : Scope} {goal} (ids : List Nat) (r : Tagged s (Result s goal) stamp) :
    Alternative ids s goal :=
  ⟨r.toRow,r.keys.map (project ids),by
    intro js es hits nd choices
    exact List.mem_map_of_mem (r.tag hits nd choices)⟩

-- A row's evaluator is total even on stray inputs. Only the admitted
-- digits can reach replay. At those digits this check is exact.
private def choose (xs cs : List Nat) (nd : xs.Nodup) : {ys // xs.Perm ys} :=
  let ys := OrderCode.select xs cs
  if valid : (OrderCode.rank xs ys).isSome then
    ⟨ys,(OrderCode.rankable nd).mp valid⟩
  else ⟨xs,List.Perm.refl _⟩

private theorem chosen {xs cs} (nd : xs.Nodup) (ok : ChoiceTape.Within (OrderCode.bases xs) cs) :
    OrderCode.rank xs (choose xs cs nd).val = some cs := by
  simp [choose,(OrderCode.run nd ok).2]

def ordered {s : Scope} {goal o ds} (legal : Legal s goal o ds) (args : Inputs s ds)
    (ys : {xs // o.indices.Perm xs}) :=
  invoke (accepted_order legal ys.property).1 args

-- An application order permutes the checked child operands. Their
-- ordinary readback then restores the original physical addresses.
def route {s : Scope} {goal ds} {o : Orbit} {ids : List Nat}
    (member : o.id ∈ ids) (legal : Legal s goal o ds) (args : Inputs s ds) :
    Alternative ids s goal :=
  let radix := OrderCode.bases o.indices
  let selected := fun cs => choose o.indices cs legal.1
  let instanceAt := fun cs => ordered legal args (selected cs)
  let fill := fun (js es : List Nat) =>
    (instanceAt (es.take radix.length)).fill js (es.drop radix.length)
  let read := fun e => do
    let cs ← OrderCode.rank o.indices (indices (stamp e).2)
    let (js,es) ← (instanceAt cs).positions e
    return (js,cs++es)
  have exactRead : ∀ {js es}, Permutation.Matches s.supply args.demand js → js.Nodup →
      ChoiceTape.Within (radix ++ (1::args.bases)) es →
      (Result s goal (fill js es) ⟨Permutation.powerSum js,js.length⟩ ∧
        read (fill js es) = some (js,es)) ∧ branch ids (fill js es) ∈ [(o.id,[])] := by
    intro js es reads nd choices
    obtain ⟨cs,other,rfl,picks,more⟩ := ChoiceTape.Within.append_iff.mp choices
    let ys := selected cs
    let r := instanceAt cs
    have placed : Permutation.Matches s.supply r.demand js := reads
    have paid : ChoiceTape.Within r.bases other := more
    have root : stamp (r.fill js other) = tag o.id (steps o goal ys.val) :=
      List.mem_singleton.mp (r.tag placed nd paid)
    have exactOrder : indices (stamp (r.fill js other)).2 = ys.val := by
      rw [root,indices_tag]
      exact (accepted_order legal ys.property).2
    have decode : OrderCode.rank o.indices ys.val = some cs := chosen legal.1 picks
    have nonempty : ys.val ≠ [] := by
      have len := ys.property.length_eq
      intro empty
      apply legal.2.1
      exact List.length_eq_zero_iff.mp (by simp [len,empty])
    simp only [fill,← picks.length_eq,List.take_left,List.drop_left]
    change (Result s goal (r.fill js other) _ ∧ read (r.fill js other) = _) ∧
      branch ids (r.fill js other) ∈ _
    obtain ⟨valid,back⟩ := r.filled placed nd paid
    refine ⟨⟨valid,?_⟩,?_⟩
    · have restore : (instanceAt cs).positions (r.fill js other) = some (js,other) := back
      simp [read,exactOrder,decode,restore]
    · rw [branch,project,exactOrder,root,tag_id]
      simp [member,nonempty]
  ⟨⟨args.demand,radix ++ (1::args.bases),fill,read,
    fun h nd c => (exactRead h nd c).1⟩,[(o.id,[])],fun h nd c => (exactRead h nd c).2⟩

-- Every order remains available, and its children have precisely
-- their previous captures. No agreement between order digits and
-- the physical permutation is imposed.
theorem captures_iff {s : Scope} {goal ds} {o : Orbit} {ids : List Nat}
    {e js} (member : o.id ∈ ids) (legal : Legal s goal o ds) (args : Inputs s ds) :
    (route member legal args).toRow.Captures e js ↔
      ∃ ys : {xs // o.indices.Perm xs}, (ordered legal args ys).toRow.Captures e js := by
  constructor
  · rintro ⟨reads,nd,es,valid,eq⟩
    change ChoiceTape.Within (OrderCode.bases o.indices ++ (1::args.bases)) es at valid
    obtain ⟨cs,tail,rfl,picks,more⟩ := ChoiceTape.Within.append_iff.mp valid
    refine ⟨choose o.indices cs legal.1,reads,nd,tail,more,?_⟩
    simpa only [route,← picks.length_eq,List.take_left,List.drop_left] using eq
  · rintro ⟨ys,reads,nd,tail,more,eq⟩
    obtain ⟨cs,picks,selected⟩ := OrderCode.complete legal.1 ys.property
    have restore : choose o.indices cs legal.1 = ys := by
      apply Subtype.ext
      simpa [choose,(OrderCode.run legal.1 picks).2] using selected
    refine ⟨reads,nd,cs++tail,picks.append more,?_⟩
    simpa only [route,← picks.length_eq,List.take_left,List.drop_left,restore] using eq

#print axioms accepted_order
#print axioms route
#print axioms captures_iff
end Symbolic
end No.PlanTree
