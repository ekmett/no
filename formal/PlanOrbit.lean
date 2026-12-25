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
  let p := o.body xs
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
  o.selection ∈ Tower.samples o.premises ∧ o.Verified ∧ o.Ranked ∧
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

-- A layout fixes the linked slots. Every other position can still
-- move within its marker class.
abbrev Permitted (o : Orbit) (xs : List Nat) :=
  Layouts.Allowed o.profile o.indices o.layouts xs

theorem unpinned {o : Orbit} {xs} (free : o.change = none) :
    Permitted o xs ↔ Admissible o xs := by
  simp [Permitted,Layouts.Allowed,Admissible,Orbit.layouts,free,OrderCode.Placed]

-- The chosen body fits the declared family scope and reproduces
-- every operand type. Its first sample recovers the original branch
-- key even when only the opposite direction determined the body.
private theorem agreement {s : Scope} {goal o ds xs} (legal : Legal s goal o ds)
    (valid : Permitted o xs) :
    Admissible o xs ∧
      (o.body xs).fitsIn s.motives s.types (s.indices + o.selection.length) ∧
      instMany (o.body xs) ((Tower.arguments o.selection xs).map Ix.var) = o.payload ∧
      ∀ sel ∈ Tower.samples o.premises,
        instMany (o.body xs) ((Tower.arguments sel xs).map Ix.var) = o.target sel := by
  obtain ⟨nd,bounds,_,_,_,slots,_,checked,_,samples,_,value,_⟩ := legal
  have inScope {sel : List Nat} {p : Ty} (len : sel.length = o.selection.length)
      (inside : ∀ i ∈ sel, i < o.indices.length) (ready : Ready s p) :
      (abstractMotive (Tower.arguments sel xs) p).fitsIn s.motives s.types
        (s.indices + o.selection.length) := by
    have fit := abstractMotive_fits (Tower.arguments sel xs) ready.1 fun i mem =>
      bounds i (valid.1.mem_iff.mpr (Tower.arguments_subset sel xs mem))
    rw [valid.1.length_eq] at inside
    rw [Tower.arguments_length (xs:=xs) inside,len] at fit
    exact fit
  refine ⟨⟨valid.1,valid.2.1⟩,?_⟩
  cases rule : o.change with
  | none =>
    rw [Orbit.Verified,rule] at checked
    simp only [Orbit.body,Orbit.target,rule]
    refine ⟨inScope rfl slots value,inst_abstractMotive ..,?_⟩
    intro sel hit
    rw [Tower.Stable.agree slots (checked sel hit) nd valid.1 valid.2.1,
      inst_abstractMotive]
  | some c =>
    rw [Orbit.Verified,rule] at checked
    obtain ⟨pair,covered,ne,_,built⟩ := checked
    unfold Permitted Orbit.layouts at valid
    rw [rule] at valid
    obtain ⟨source,first,last⟩ := Rename.applied built covered valid
    have target := samples c.other (by simp [pair])
    simp only [Orbit.target,rule] at target
    simp only [Orbit.body,rule]
    refine ⟨?_,first,?_⟩
    · rcases source with h | h
      · rw [h]; exact inScope rfl slots value
      · rw [h]; exact inScope covered.2.2.1.symm covered.2.2.2.2.1 target
    · intro sel hit
      rw [pair] at hit
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl | rfl
      · simpa only [Orbit.target,rule,if_neg ne] using first
      · simpa only [Orbit.target,rule,if_pos rfl] using last

-- Either typed observation may supply the canonical body. The
-- pinned layouts and their free digits cover exactly these orders.
theorem paired_rank {s : Scope} {goal o ds xs} (legal : Legal s goal o ds)
    {c} (rule : o.change = some c) :
    (Layouts.rank o.profile o.indices o.layouts xs).isSome ↔
      Admissible o xs ∧
      (Rename.Matches o.selection c.other xs o.payload c.target ∨
        Rename.Matches c.other o.selection xs c.target o.payload) := by
  obtain ⟨_,_,_,_,_,_,_,checked,rank,samples,_,value,_⟩ := legal
  rw [Orbit.Verified,rule] at checked
  obtain ⟨pair,valid,_,found,built⟩ := checked
  have target := samples c.other (by simp [pair])
  simp [Orbit.target,rule] at target
  rw [Layouts.rankable rank]
  unfold Orbit.layouts
  rw [rule]
  exact (Rename.allowed_iff found built valid value.2 target.2).trans and_assoc.symm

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
  obtain ⟨base,fit,_,agree⟩ := agreement legal valid
  obtain ⟨nd,bounds,covered,_,_,_,_,_,_,samples,ready,_,head,arity,ordinary,decl,run,reorder⟩ := legal
  have order := valid.1
  have bound : ∀ i ∈ xs, i < s.indices := fun i hit => bounds i (order.mem_iff.mpr hit)
  unfold Orbit.signature at head decl
  rw [order.length_eq] at head arity decl
  let b := Tower.body o.premises xs.length goal
  let p := o.body xs
  have start : Ready s (normal (instMotive b p)) :=
    ⟨Index.Scope.normal_fits (Index.Scope.instMotive_fits arity head.1 fit),normal_idem _⟩
  have specialized := Tower.specialized o.premises xs p o.target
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
      some (.motiveArg o.selection.length (o.body xs)) :=
    leading_motive _ _ _ _ _
  have recovery := (agreement legal order).2.2.1
  simp [project,selectedSlots,first,indices_tag,(accepted_order legal order).2,recovery]

def branch (selections : Selections) (e : Proof) := project selections (stamp e)

abbrev Alternative (selections : Selections) (s : Scope) (goal : Ty) :=
  Tagged s (Result s goal) (branch selections)

def ordinary {s : Scope} {goal} (selections : Selections) (r : Tagged s (Result s goal) stamp) :
    Alternative selections s goal :=
  ⟨r.toRow,r.keys.map (project selections),by
    intro js es hits nd choices
    exact List.mem_map_of_mem (r.tag hits nd choices)⟩

-- A row's evaluator is total even on stray inputs. At every admitted
-- digit vector selection and rank are inverse.
private def initial (o : Orbit) (ok : o.Ranked) : {ys // Permitted o ys} :=
  let p := o.layouts.headD []
  have mem : p ∈ o.layouts := by
    have nonempty := ok.2.1
    unfold p
    cases h : o.layouts with
    | nil => exact False.elim (nonempty h)
    | cons => exact List.mem_cons_self
  have usable := ok.2.2.2 p mem
  let ys := (OrderCode.pin o.profile o.indices p).get usable.2.1
  have placed := OrderCode.pin_sound ok.1 usable.1 (Option.some_get usable.2.1).symm
  ⟨ys,placed.1,placed.2.1,p,mem,placed.2.2⟩

private def choose (o : Orbit) (cs : List Nat) (ok : o.Ranked) :
    {ys // Permitted o ys} :=
  let ys := Layouts.select o.profile o.indices o.layouts cs
  if valid : (Layouts.rank o.profile o.indices o.layouts ys).isSome then
    ⟨ys,(Layouts.rankable ok).mp valid⟩
  else initial o ok

private theorem chosen {o : Orbit} {cs} (rank : o.Ranked)
    (ok : ChoiceTape.Within (Layouts.bases o.profile o.indices o.layouts) cs) :
    Layouts.rank o.profile o.indices o.layouts (choose o cs rank).val = some cs := by
  simp [choose,(Layouts.run rank ok).2]

private theorem ranked {s : Scope} {goal o ds} (legal : Legal s goal o ds) : o.Ranked := by
  obtain ⟨_,_,_,_,_,_,_,_,rank,_⟩ := legal
  exact rank

def ordered {s : Scope} {goal o ds} (legal : Legal s goal o ds) (args : Inputs s ds)
    (ys : {xs // Permitted o xs}) :=
  invoke (accepted_order legal ys.property).1 args

-- An application order permutes the checked child operands. Their
-- ordinary readback then restores the original physical addresses.
def route {s : Scope} {goal ds} {o : Orbit} {selections : Selections}
    (selectedSlots : selections.lookup o.id = some o.selection)
    (legal : Legal s goal o ds) (args : Inputs s ds) :
    Alternative selections s goal :=
  let radix := Layouts.bases o.profile o.indices o.layouts
  let selected := fun cs => choose o cs (ranked legal)
  let instanceAt := fun cs => ordered legal args (selected cs)
  let fill := fun (js es : List Nat) =>
    (instanceAt (es.take radix.length)).fill js (es.drop radix.length)
  let read := fun e => do
    let cs ← Layouts.rank o.profile o.indices o.layouts (indices (stamp e).2)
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
    have decode : Layouts.rank o.profile o.indices o.layouts ys.val = some cs := chosen (ranked legal) picks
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
    change ChoiceTape.Within (Layouts.bases o.profile o.indices o.layouts ++ (1::args.bases)) es at valid
    obtain ⟨cs,tail,rfl,picks,more⟩ := ChoiceTape.Within.append_iff.mp valid
    refine ⟨choose o cs (ranked legal),reads,nd,tail,more,?_⟩
    simpa only [route,← picks.length_eq,List.take_left,List.drop_left] using eq
  · rintro ⟨ys,reads,nd,tail,more,eq⟩
    obtain ⟨cs,picks,selected⟩ := Layouts.complete (ranked legal) ys.property
    have restore : choose o cs (ranked legal) = ys := by
      apply Subtype.ext
      simpa [choose,(Layouts.run (ranked legal) picks).2] using selected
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
