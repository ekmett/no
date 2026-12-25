import PlanApplication
import PlanOrder
import PlanProfile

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
  let b := Tower.body o.premises k goal
  let p := abstractMotive (Tower.arguments o.selection xs) o.payload
  .motiveArg o.selection.length b p :: (erased xs (normal (instMotive b p)) ++ (o.ports xs).map Step.input)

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

private theorem input_chain {s : Scope} {goal : Ty} (ready : Ready s goal)
    (ds : List Ty) (valid : ∀ a ∈ ds, Ready s a) :
    let ts := (ds.map Port.linear).map Step.input
    required goal ts = ds.foldr (arrow .one) goal ∧ coherent s goal ts ∧
      positions ts = [] ∧ levels ts = [] ∧ inputs ts = ds.map Port.linear := by
  induction ds with
  | nil => exact ⟨rfl,decide_eq_true ready,rfl,rfl,rfl⟩
  | cons a ds ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨req,ok,order,hs,es⟩ := ih tail
    simp [-List.map_map,required,coherent,positions,levels,inputs,Port.ty,Port.grade,
      head,req,ok,order,hs,es]

private theorem ports {s : Scope} {o : Orbit} {goal : Ty} {xs : List Nat}
    (bound : ∀ i ∈ xs, i < s.indices) (ready : Ready s goal) (value : ∀ sel ∈ Tower.samples o.premises, Ready s (o.target sel)) :
    let ts := (o.ports xs).map Step.input
    required goal ts = Tower.chain (arrow .one) o.premises (xs.map Ix.var) o.target goal ∧
      coherent s goal ts ∧ positions ts = [] ∧ levels ts = [] ∧ inputs ts = o.ports xs := by
  apply input_chain ready
  intro a mem
  have types := Tower.arranged o.premises xs o.target
  rcases List.mem_append.mp (types.mem_iff.mp mem) with sample | marker
  · obtain ⟨sel,found,rfl⟩ := List.mem_map.mp sample
    exact value sel found
  · obtain ⟨r,h,rfl⟩ := List.mem_map.mp marker
    have inside := bound _ (Markers.projected h).2
    simp [Ready,Markers.render,Ty.pred,Ty.fitsIn,Args.fitsIn,Ix.fits,inside,normal,Args.normal,Ix.normal]

-- All and only the orders preserving the complete multiset of marker
-- occurrences are possible. Each covered slot must name one of the
-- original indices, even when its markers repeat.
abbrev Admissible (o : Orbit) (xs : List Nat) :=
  o.indices.Perm xs ∧ o.indices.map o.profile = xs.map o.profile

theorem admissible_iff {o : Orbit} {xs : List Nat}
    (nd : o.indices.Nodup)
    (covered : ∀ j ∈ List.range o.indices.length, j ∈ o.refs.map Prod.snd)
    (arity : o.indices.length = xs.length) :
    Admissible o xs ↔ (Markers.project o.refs o.indices).Perm (Markers.project o.refs xs) := by
  constructor
  · exact fun h => (Markers.profile_iff nd h.1).mpr h.2
  · intro same
    have order := Markers.support (fun j hit => covered j (List.mem_range.mpr hit)) nd arity same
    exact ⟨order,(Markers.profile_iff nd order).mp same⟩

abbrev Legal (s : Scope) (goal : Ty) (o : Orbit) (ds : List Port) :=
  o.indices.Nodup ∧ (∀ i ∈ o.indices, i < s.indices) ∧
  (∀ j ∈ List.range o.indices.length, j ∈ o.refs.map Prod.snd) ∧
  (∀ r ∈ o.refs, r.2 < o.indices.length) ∧
  o.selection.Nodup ∧ (∀ j ∈ o.selection, j < o.indices.length) ∧
  o.selection ∈ Tower.samples o.premises ∧ o.Verified ∧
  (∀ sel ∈ Tower.samples o.premises, Ready s (o.target sel)) ∧
  Ready s goal ∧ Ready s o.payload ∧ Ready s (o.signature goal) ∧
  (Tower.body o.premises o.indices.length goal).arityOk 0 o.selection.length ∧
  o.id < s.objects.length+s.ordinary ∧
  Index.check s.context (o.signature goal) (.localVar o.id) ∧
  Usage.run ((Proof.localVar o.id).flow s.grades) [] = some [] ∧
  (Exchange.align ds (o.ports o.indices)).isSome

-- At full supply, decoding succeeds exactly when the alternative has
-- the same marker demand and leaves precisely the same residual labels.
theorem rankable_iff {s : Scope} {goal o ds} (legal : Legal s goal o ds)
    {xs : List Nat} {supply rest : List Ty}
    (shape : (Markers.split (o.refs.map Prod.fst) supply).1.Perm
      (Markers.project o.refs o.indices)) (arity : o.indices.length = xs.length) :
    supply.Perm ((Markers.project o.refs xs).map Markers.render ++ rest) ↔
      (OrderCode.rank o.profile o.indices xs).isSome ∧
      (Markers.split (o.refs.map Prod.fst) supply).2.Perm rest := by
  obtain ⟨nd,_,covered,bounds,_⟩ := legal
  have valid : ∀ r ∈ Markers.project o.refs xs, r.1 ∈ o.refs.map Prod.fst :=
    fun _ h => (Markers.projected h).1
  have size : (Markers.project o.refs xs).length =
      (Markers.split (o.refs.map Prod.fst) supply).1.length := by
    rw [shape.length_eq,Markers.length bounds]
    exact Markers.length (by rwa [← arity])
  rw [Markers.orders valid size,OrderCode.rankable nd]
  have equivalent := admissible_iff (o:=o) nd covered arity
  exact and_congr ⟨fun p => equivalent.mpr (shape.symm.trans p),
    fun h => shape.trans (equivalent.mp h)⟩ Iff.rfl

-- When observations admit compression, the actual order digits cover
-- exactly the distinct tuples supported by the ordinary matching rule.
theorem eligible_iff {s : Scope} {goal o ds} (legal : Legal s goal o ds)
    {xs : List Nat} (arity : o.indices.length = xs.length)
    {rigid : Nat → Bool} {stock labels}
    (ok : Markers.regular o.indices.length (Markers.observations rigid o.refs) o.refs)
    (seen : (Exchange.align (Capacity.slots (Markers.charge rigid) stock labels)
      (Markers.project (Markers.observations rigid o.refs) o.indices)).isSome) :
    (OrderCode.rank o.profile o.indices xs).isSome ↔
      xs.Nodup ∧ Capacity.Supports (Markers.charge rigid) stock labels (Markers.project o.refs xs) := by
  obtain ⟨nd,_,covered,bounds,_⟩ := legal
  have support := fun (distinct : xs.Nodup) =>
    Markers.supported_iff nd distinct arity bounds
      (fun i lt => covered i (List.mem_range.mpr lt)) ok (Exchange.align_iff.mp seen).symm
  rw [OrderCode.rankable nd]
  constructor
  · intro admitted
    have distinct := admitted.1.nodup nd
    exact ⟨distinct,(support distinct).mpr
      ⟨admitted.1,(admissible_iff (o:=o) nd covered arity).mp admitted⟩⟩
  · rintro ⟨distinct,hit⟩
    exact (admissible_iff (o:=o) nd covered arity).mpr ((support distinct).mp hit).2

-- When the payload is a marker, remove all its copies as a multiset.
-- The order coordinate then recognizes exactly the applications
-- whose whole ordered domain list permutes the original inventory.
theorem leftover_rank {s : Scope} {goal o ds} (legal : Legal s goal o ds)
    {xs : List Nat} (arity : o.indices.length = xs.length)
    (stock : List (Nat × Nat)) {r} (payload : o.payload = Markers.render r) :
    let used := List.replicate (o.premises.countP (fun f => f.reference.isNone)) r
    used.Sublist stock →
    (Exchange.align (Capacity.remainder stock used) (Markers.project o.refs o.indices)).isSome →
    ((OrderCode.rank o.profile o.indices xs).isSome ↔
      (stock.map Markers.render).Perm (Tower.domains o.premises (xs.map Ix.var) o.payload)) := by
  intro used enough seen
  obtain ⟨nd,_,covered,_⟩ := legal
  have level := Exchange.align_iff.mp seen
  have arranged := Tower.arranged_const o.premises xs o.payload
  have total : stock.Perm (used ++ Markers.project o.refs xs) ↔
      (stock.map Markers.render).Perm (Tower.domains o.premises (xs.map Ix.var) o.payload) := by
    rw [← Markers.render_perm,List.map_append]
    unfold used
    rw [List.map_replicate,← payload]
    exact ⟨fun h => h.trans arranged.symm,fun h => h.trans arranged⟩
  rw [← total,← Capacity.remainder_iff (fun a => List.Sublist.count_le a enough),
    OrderCode.rankable nd]
  change Admissible o xs ↔ _
  rw [admissible_iff nd covered arity]
  exact ⟨fun h => level.trans h,fun h => level.symm.trans h⟩

-- The physical argument plan can move every marker within its class.
-- A typed observation may additionally pin a pair of lexical names.
abbrev Permitted (o : Orbit) (xs : List Nat) :=
  o.indices.Perm xs ∧ o.indices.map o.code = xs.map o.code

theorem unpinned {o : Orbit} {xs} (free : o.change = none) :
    Permitted o xs ↔ Admissible o xs := by
  simp [Permitted,Admissible,Orbit.code,free,OrderCode.color_none]

private theorem agreement {o : Orbit} {xs} (nd : o.indices.Nodup)
    (slots : ∀ j ∈ o.selection, j < o.indices.length) (checked : o.Verified)
    (valid : Permitted o xs) :
    Admissible o xs ∧
      ∀ sel ∈ Tower.samples o.premises, abstractMotive (Tower.arguments o.selection xs) o.payload =
        abstractMotive (Tower.arguments sel xs) (o.target sel) := by
  have order := valid.1
  cases rule : o.change with
  | none =>
    rw [Orbit.Verified,rule] at checked
    have base := (unpinned rule).mp valid
    refine ⟨base,?_⟩
    intro sel hit
    rw [Orbit.target,rule]
    exact Tower.Stable.agree slots (checked sel hit) nd order base.2
  | some c =>
    rw [Orbit.Verified,rule] at checked
    obtain ⟨pair,edge,both,left,right⟩ := checked
    have lo := (List.getElem?_eq_some_iff.mp left).choose
    have hi := (List.getElem?_eq_some_iff.mp right).choose
    rw [order.length_eq] at lo hi
    have a := List.getElem?_eq_getElem lo
    have b := List.getElem?_eq_getElem hi
    have eq := valid.2
    simp only [Orbit.code,rule,Option.map_some] at eq
    obtain ⟨labels,way⟩ := (OrderCode.color_iff nd order both.1 left right a b).mp eq
    refine ⟨⟨order,labels⟩,?_⟩
    intro sel hit
    simp only [Orbit.target,rule]
    split
    next same =>
      subst sel
      exact Rename.agree (Rename.orient both way) edge (order.nodup nd) a b
    next ne =>
      have same : sel = o.selection := by simpa [pair,ne] using hit
      rw [same]

-- Readback over a pinned class admits exactly the marker orders
-- which replay the other typed observation at its declared tuple.
theorem paired_rank {s : Scope} {goal o ds xs} (legal : Legal s goal o ds)
    {c} (rule : o.change = some c) :
    (OrderCode.rank o.code o.indices xs).isSome ↔
      Admissible o xs ∧
      normal (instMany (abstractMotive (Tower.arguments o.selection xs) o.payload)
        ((Tower.arguments c.other xs).map Ix.var)) = c.target := by
  obtain ⟨nd,_,_,_,_,_,_,checked,_,_,value,_⟩ := legal
  rw [Orbit.Verified,rule] at checked
  obtain ⟨_,edge,both,left,right⟩ := checked
  rw [OrderCode.rankable nd]
  by_cases order : o.indices.Perm xs
  · have lo := (List.getElem?_eq_some_iff.mp left).choose
    have hi := (List.getElem?_eq_some_iff.mp right).choose
    rw [order.length_eq] at lo hi
    have a := List.getElem?_eq_getElem lo
    have b := List.getElem?_eq_getElem hi
    rw [Rename.forced_at both value.2 edge (order.nodup nd) a b]
    simp only [Admissible,Orbit.code,rule,Option.map_some,order,true_and,
      OrderCode.color_iff nd order both.1 left right a b]
  · simp [Admissible,order]


-- At a selected permutation the sample has exactly one canonical
-- abstraction. Unselected names remain ambient references.
theorem sample_iff {s : Scope} {goal o ds xs} (legal : Legal s goal o ds)
    (valid : Admissible o xs) (p : Ty) :
    let args := Tower.arguments o.selection xs
    abstractMotive args o.payload = p ↔ canonical args p ∧
      instMany p (args.map Ix.var) = o.payload := by
  obtain ⟨nd,_,_,_,injective,_⟩ := legal
  exact abstractMotive_eq_iff (Tower.arguments_nodup injective (valid.1.nodup nd)) _ _

def active (goal : Ty) (o : Orbit) (ds : List Port) (xs : List Nat) : Heads :=
  let order := (Exchange.align ds (o.ports xs)).getD []
  ⟨[],ds,[⟨o.id,steps o goal xs⟩],({} : Orders).insert o.id order,none⟩

theorem accepted_order {s : Scope} {goal o ds xs} (legal : Legal s goal o ds)
    (valid : Permitted o xs) :
    accepted s goal (active goal o ds xs) ∧ positions (steps o goal xs) = xs := by
  obtain ⟨nd,bounds,covered,_,_,slots,_,verified,samples,ready,value,head,arity,ordinary,decl,run,reorder⟩ := legal
  have order := valid.1
  have bound : ∀ i ∈ xs, i < s.indices := fun i hit => bounds i (order.mem_iff.mpr hit)
  obtain ⟨base,agree⟩ := agreement nd slots verified valid
  unfold Orbit.signature at head decl
  rw [order.length_eq] at head arity decl slots
  let b := Tower.body o.premises xs.length goal
  let p := abstractMotive (Tower.arguments o.selection xs) o.payload
  have fit := abstractMotive_fits (Tower.arguments o.selection xs) value.1
    (fun j h => bound j (Tower.arguments_subset o.selection xs h))
  rw [Tower.arguments_length (xs:=xs) slots] at fit
  have start : Ready s (normal (instMotive b p)) :=
    ⟨Index.Scope.normal_fits (Index.Scope.instMotive_fits arity head.1 fit),normal_idem _⟩
  have specialized := Tower.specialized o.premises o.selection xs o.target
    (fun sel h => (samples sel h).2) ready.2 agree
  obtain ⟨eq,tail,empty,pins,dsEq⟩ := ports (o:=o) bound ready samples
  dsimp only at specialized
  rw [← eq] at specialized
  obtain ⟨next,coh,path,l,portsEq⟩ := prepend_erased bound start specialized tail
  have exchange := ((admissible_iff (o:=o) nd covered order.length_eq).mp base).map Markers.render
  have ar : (o.ports o.indices).Perm (o.ports xs) := by
    have left := Tower.arranged o.premises o.indices o.target
    have right := Tower.arranged o.premises xs o.target
    exact (left.trans ((exchange.append_left _).trans right.symm)).map Port.linear
  obtain ⟨ns,nsEq⟩ := Option.isSome_iff_exists.mp
    (Exchange.align_iff.mpr ((Exchange.align_iff.mp reorder).trans ar))
  have check : coherent s goal (steps o goal xs) := by
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨head,fit,arity,next⟩,coh⟩
  have typ : required goal (steps o goal xs) = .allMotive o.selection.length b := rfl
  have lvl : levels (steps o goal xs) = [] := l.trans pins
  have ds' : inputs (steps o goal xs) = o.ports xs := portsEq.trans dsEq
  constructor
  · simp [active,accepted,ChoiceTape.ordered,nsEq,Std.HashMap.getD_insert,Exchange.aligned nsEq,
      lvl,ds',check,typ,decl,run,ordinary,b]
  · exact path.trans (by rw [empty,List.append_nil])

-- Distinct observed payloads may spend the very same physical
-- addresses. Instantiate the leading motive at its erased arguments
-- to identify its branch, then let that branch recover the order.
-- Ordinary applications retain every original specialization mark.
abbrev BranchKey := (Nat × List Mark) ⊕ (Nat × Ty)

-- The source table records which of the erased arguments are actually
-- used by the family. Their order and arity need not match the prefix.
abbrev Selections := List (Nat × List Nat)

private def project (selections : Selections) (k : Nat × List Mark) : BranchKey :=
  match selections.lookup k.1,k.2.getLast? with
  | some slots,some (.motiveArg _ p) =>
    .inr (k.1,instMany p ((Tower.arguments slots (indices k.2)).map Ix.var))
  | _,_ => .inl k

theorem payload_key {s : Scope} {goal ds xs} {o : Orbit} {selections : Selections}
    (selectedSlots : selections.lookup o.id = some o.selection)
    (legal : Legal s goal o ds) (order : Permitted o xs) :
    project selections (tag o.id (steps o goal xs)) = .inr (o.id,o.payload) := by
  have first : (tag o.id (steps o goal xs)).2.getLast? =
      some (.motiveArg o.selection.length (abstractMotive (Tower.arguments o.selection xs) o.payload)) :=
    leading_motive _ _ _ _ _
  simp [project,selectedSlots,first,indices_tag,(accepted_order legal order).2,inst_abstractMotive]

def branch (selections : Selections) (e : Proof) := project selections (stamp e)

abbrev Alternative (selections : Selections) (s : Scope) (goal : Ty) :=
  Tagged s (Result s goal) (branch selections)

def ordinary {s : Scope} {goal} (selections : Selections) (r : Tagged s (Result s goal) stamp) :
    Alternative selections s goal :=
  ⟨r.toRow,r.keys.map (project selections),by
    intro js es hits nd choices
    exact List.mem_map_of_mem (r.tag hits nd choices)⟩

-- A row's evaluator is total even on stray inputs. Only the admitted
-- digits can reach replay. At those digits this check is exact.
private def choose (o : Orbit) (cs : List Nat) (nd : o.indices.Nodup) :
    {ys // Permitted o ys} :=
  let ys := OrderCode.select o.code o.indices cs
  if valid : (OrderCode.rank o.code o.indices ys).isSome then
    ⟨ys,(OrderCode.rankable nd).mp valid⟩
  else ⟨o.indices,.refl _,rfl⟩

private theorem chosen {o : Orbit} {cs} (nd : o.indices.Nodup)
    (ok : ChoiceTape.Within (OrderCode.bases o.code o.indices) cs) :
    OrderCode.rank o.code o.indices (choose o cs nd).val = some cs := by
  simp [choose,(OrderCode.run nd ok).2]

def ordered {s : Scope} {goal o ds} (legal : Legal s goal o ds) (args : Inputs s ds)
    (ys : {xs // Permitted o xs}) :=
  invoke (accepted_order legal ys.property).1 args

-- An application order permutes the checked child operands. Their
-- ordinary readback then restores the original physical addresses.
def route {s : Scope} {goal ds} {o : Orbit} {selections : Selections}
    (selectedSlots : selections.lookup o.id = some o.selection)
    (legal : Legal s goal o ds) (args : Inputs s ds) :
    Alternative selections s goal :=
  let radix := OrderCode.bases o.code o.indices
  let selected := fun cs => choose o cs legal.1
  let instanceAt := fun cs => ordered legal args (selected cs)
  let fill := fun (js es : List Nat) =>
    (instanceAt (es.take radix.length)).fill js (es.drop radix.length)
  let read := fun e => do
    let cs ← OrderCode.rank o.code o.indices (indices (stamp e).2)
    let (js,es) ← (instanceAt cs).positions e
    return (js,cs++es)
  have exactRead : ∀ {js es}, Permutation.Matches s.supply args.demand js → js.Nodup →
      ChoiceTape.Within (radix ++ (1::args.bases)) es →
      (Result s goal (fill js es) ⟨Permutation.powerSum js,js.length⟩ ∧
        read (fill js es) = some (js,es)) ∧ branch selections (fill js es) ∈ [.inr (o.id,o.payload)] := by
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
    have decode : OrderCode.rank o.code o.indices ys.val = some cs := chosen legal.1 picks
    simp only [fill,← picks.length_eq,List.take_left,List.drop_left]
    change (Result s goal (r.fill js other) _ ∧ read (r.fill js other) = _) ∧
      branch selections (r.fill js other) ∈ _
    obtain ⟨valid,back⟩ := r.filled placed nd paid
    refine ⟨⟨valid,?_⟩,?_⟩
    · have restore : (instanceAt cs).positions (r.fill js other) = some (js,other) := back
      simp [read,exactOrder,decode,restore]
    · rw [branch,root,payload_key selectedSlots legal ys.property]
      exact List.mem_cons_self
  ⟨⟨args.demand,radix ++ (1::args.bases),fill,read,
    fun h nd c => (exactRead h nd c).1⟩,[.inr (o.id,o.payload)],fun h nd c => (exactRead h nd c).2⟩

-- Every order remains available, and its children have precisely
-- their previous captures. No agreement between order digits and
-- the physical permutation is imposed.
theorem captures_iff {s : Scope} {goal ds} {o : Orbit} {selections : Selections}
    {e js} (selectedSlots : selections.lookup o.id = some o.selection)
    (legal : Legal s goal o ds) (args : Inputs s ds) :
    (route selectedSlots legal args).toRow.Captures e js ↔
      ∃ ys : {xs // Permitted o xs}, (ordered legal args ys).toRow.Captures e js := by
  constructor
  · rintro ⟨reads,nd,es,valid,eq⟩
    change ChoiceTape.Within (OrderCode.bases o.code o.indices ++ (1::args.bases)) es at valid
    obtain ⟨cs,tail,rfl,picks,more⟩ := ChoiceTape.Within.append_iff.mp valid
    refine ⟨choose o cs legal.1,reads,nd,tail,more,?_⟩
    simpa only [route,← picks.length_eq,List.take_left,List.drop_left] using eq
  · rintro ⟨ys,reads,nd,tail,more,eq⟩
    obtain ⟨cs,picks,selected⟩ := OrderCode.complete legal.1 ys.property
    have restore : choose o cs legal.1 = ys := by
      apply Subtype.ext
      simpa [choose,(OrderCode.run legal.1 picks).2] using selected
    refine ⟨reads,nd,cs++tail,picks.append more,?_⟩
    simpa only [route,← picks.length_eq,List.take_left,List.drop_left,restore] using eq

#print axioms admissible_iff
#print axioms rankable_iff
#print axioms eligible_iff
#print axioms leftover_rank
#print axioms sample_iff
#print axioms unpinned
#print axioms paired_rank
#print axioms accepted_order
#print axioms payload_key
#print axioms route
#print axioms captures_iff
end Symbolic
end No.PlanTree
