import ModuleClassDeclarations
import AppliedDefinition

/- Directed LF computation over an installed source registration.
   The evaluator uses exact constructor indices and no quotient steps.
   A reduction budget is independent of the graph used by a writer. -/
namespace No.ClassEvaluation
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Prefix Forward Family Rule instantiate step spine telescope apps)
open EventText (objectKey)
open EventText.Classes (Registration hiddenKey unpackBody)
open EventText.CoreReduct (fitsFields)

-- Object keys have residue two. The private dependent case has no
-- ordinary object slot. Install it just before its generated unpacker
-- in the declaration order, retaining its actual graph key.
def environment (r : Registration) : Prefix :=
  let entries := r.entries
  let top := hiddenKey r
  let body (i : Nat) : Option Raw := do
    guard (i < top ∧ i = objectKey (i/3))
    if i = objectKey r.unpack then
      let [(_, .all true (.arr false .one fields _))] := r.block.ctors | failure
      return unpackBody r fields
    entries.lookup (i/3)
  let elim (i : Nat) :=
    if i = top then some (r.block.family,Rule.dependent)
    else if i < top then
      (r.header.data.find? (fun d => objectKey d.caseSlot == i)).map (·.family,Rule.simple)
    else none
  ⟨fun i => if i = top then objectKey r.unpack - 1 else i,body,elim,none⟩

theorem body_above (r : Registration) {i : Nat} (h : hiddenKey r < i) :
    (environment r).body i = none := by
  simp [environment,guard,Nat.not_lt.mpr (Nat.le_of_lt h)]

theorem elim_above (r : Registration) {i : Nat} (h : hiddenKey r < i) :
    (environment r).elim i = none := by
  simp [environment,Nat.ne_of_gt h,Nat.not_lt.mpr (Nat.le_of_lt h)]

-- The target may need several steps to expose a source body.
theorem forward_simulation {base ext : Prefix}
    (bodies : ∀ i b, base.body i = some b → Forward ext (.atom i) b)
    (elims : ∀ i f m, base.elim i = some (f,m) → ext.elim i = some (f,m))
    (quo : base.quotient = ext.quotient) {t u} (h : Forward base t u) : Forward ext t u := by
  induction h with
  | delta hit => exact bodies _ _ hit
  | data hit moved => exact .data (elims _ _ _ hit) moved
  | quotient hit => exact .quotient (quo.symm.trans hit)
  | refl => exact .refl
  | beta => exact .beta
  | left => exact .left
  | right => exact .right
  | inl => exact .inl
  | inr => exact .inr
  | openCounter => exact .openCounter
  | involution => exact .involution
  | add => exact .add
  | mul => exact .mul
  | lam _ a => exact .lam a
  | neg _ a => exact .neg a
  | proj _ a => exact .proj a
  | inj _ a => exact .inj a
  | trans _ _ a b => exact .trans a b
  | pi _ _ a b => exact .pi a b
  | app _ _ a b => exact .app a b
  | ann _ _ a b => exact .ann a b
  | pair _ _ a b => exact .pair a b
  | both _ _ a b => exact .both a b
  | cut _ _ a b => exact .cut a b
  | counter _ _ a b => exact .counter a b
  | unpack _ _ a b => exact .unpack a b
  | cases _ _ _ a b c => exact .cases a b c

theorem forward_extend {base ext : Prefix}
    (bodies : ∀ i b, base.body i = some b → ext.body i = some b)
    (elims : ∀ i f m, base.elim i = some (f,m) → ext.elim i = some (f,m))
    (quo : base.quotient = ext.quotient) {t u} (h : Forward base t u) : Forward ext t u :=
  forward_simulation (fun i b eq => .delta (bodies i b eq)) elims quo h

-- Stop on the first exhausted budget, even when the expression shares
-- both children at every level. Computing dimensions on that input first
-- would visit the entire unfolded tree before making the decision.
private def spend : Nat → Nat → Raw → Option Nat
  | 0,_,_ | _,0,_ => none
  | depth+1,left+1,t =>
    match t with
    | .lam x | .proj _ x | .inj _ x | .neg x => spend depth left x
    | .pi _ x y | .app x y | .ann x y | .both x y | .pair x y |
      .cut x y | .counter x y | .unpack x y => do
      spend depth (← spend depth left x) y
    | .cases x y z => do
      spend depth (← spend depth (← spend depth left x) y) z
    | _ => some left

private def fits (t : Raw) := (spend 256 32768 t).isSome

-- step constructs arm signatures for the entire family and substitutes
-- constructor fields into its result indices. Bound both operations first.
-- Only simple and dependent cases are needed. They add no recursive calls.
private def safeCase (s : Family) (m : Rule) (t : Raw) (rest : List Raw) : Bool :=
  let ready : Option Unit := do
    guard (m ≠ .induction)
    let handler :: subject :: _ := (spine t).2.reverse | failure
    let (.atom name,xs) := spine subject | failure
    let left ← spend 256 32768 s.kind
    let _ ← s.ctors.foldlM (fun budget c => spend 256 budget c.2) left
    let index := s.ctors.findIdx (fun c => c.1 == name)
    guard (index < 256)
    let c ← s.ctors[index]?
    let (bs,target) := telescope c.2
    guard (xs.length = bs.length && fitsFields target xs)
    -- The method projects through at most index+1 tuple components.
    -- Neither admitted mode introduces recursive hypotheses.
    guard (fitsFields handler [] (List.replicate (index+1) .nat ++ xs ++ rest))
  ready.isSome

-- The first reduction is paid by runUntil. Defer a simultaneous
-- substitution until fuel for every additional beta step is reserved.
private structure Move (p : Prefix) (t : Raw) where
  extra : Nat
  perform : Unit → Option {u // Forward p t u}

private def Move.one {p : Prefix} {t : Raw} (u : Raw) (hit : Forward p t u) : Move p t :=
  ⟨0,fun _ => some ⟨u,hit⟩⟩

private def Move.under {p : Prefix} {t : Raw} (m : Move p t) (f : Raw → Raw)
    (congr : ∀ {u}, Forward p t u → Forward p (f t) (f u)) : Move p (f t) :=
  ⟨m.extra,fun _ => do
    let ⟨u,h⟩ ← m.perform ()
    return ⟨f u,congr h⟩⟩

private theorem applied {p : Prefix} {t u : Raw} (h : Forward p t u) (xs : List Raw) :
    Forward p (apps t xs) (apps u xs) := by
  induction xs generalizing t u with
  | nil => exact h
  | cons _ _ ih => exact ih (.app h .refl)

private theorem spend_more {depth left after : Nat} {t : Raw}
    (ok : spend depth left t = some after) (n : Nat) :
    after ≤ left ∧ spend depth (left+n) t = some (after+n) := by
  induction depth generalizing left after t with
  | zero => simp [spend] at ok
  | succ d ih =>
    cases left with
    | zero => simp [spend] at ok
    | succ k =>
      rw [Nat.succ_add]
      cases t <;> simp only [spend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at ok
      all_goals first
        | subst after; exact ⟨Nat.le_succ _,rfl⟩
        | exact ⟨Nat.le_succ_of_le (ih ok).1,(ih ok).2⟩
        | obtain ⟨a,l,r⟩ := ok
          exact ⟨by have := (ih l).1; have := (ih r).1; omega,
            by simp [spend,(ih l).2,(ih r).2]⟩
        | obtain ⟨a,l,b,m,r⟩ := ok
          exact ⟨by have := (ih l).1; have := (ih m).1; have := (ih r).1; omega,
            by simp [spend,(ih l).2,(ih m).2,(ih r).2]⟩

-- The three recursive contexts of next. A projection occupies one
-- frame, irrespective of the dummy operand charged by fitsFields.
private inductive Inside (root : Raw) : List Raw → Raw → Prop where
  | here : Inside root [] root
  | left {rest f x} : Inside root rest (.app f x) → Inside root (x::rest) f
  | right {rest f x} : Inside root rest (.app f x) → Inside root (f::rest) x
  | proj {rest side t} : Inside root rest (.proj side t) → Inside root (.nat::rest) t

private theorem Inside.spent {root rest t} (path : Inside root rest t) (ok : fits root) :
    ∃ left after, left ≤ 32768 ∧ spend (256-rest.length) left t = some after := by
  induction path with
  | here =>
    obtain ⟨after,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,_,Nat.le_refl _,hit⟩
  | left h ih | right h ih | proj h ih =>
    rename_i rest _ _
    obtain ⟨left,after,bound,hit⟩ := ih
    rw [List.length_cons,← Nat.sub_sub]
    cases depth : 256 - rest.length <;> cases left <;> simp [depth,spend,Option.bind_eq_some_iff] at hit
    all_goals first
      | obtain ⟨_,f,x⟩ := hit
        first
          | exact ⟨_,_,Nat.le_of_succ_le bound,f⟩
          | exact ⟨_,_,Nat.le_trans (spend_more f 0).1 (Nat.le_of_succ_le bound),x⟩
      | exact ⟨_,_,Nat.le_of_succ_le bound,hit⟩

-- A fitting delta target always takes the single-step branch.
private theorem delta_visible {root defn : Raw} {rest args : List Raw}
    (path : Inside root rest (apps defn args)) (ok : fits root) :
    (spend (256-rest.length-args.length) 32768 defn).isSome := by
  have inside : Inside root (args ++ rest) defn := by
    induction args generalizing defn with
    | nil => exact path
    | cons x xs ih => exact .left (ih (defn := .app defn x) path)
  obtain ⟨left,_,le,hit⟩ := inside.spent ok
  have larger := (spend_more hit (32768-left)).2
  rw [Nat.add_sub_of_le le,List.length_append,Nat.add_comm args.length,← Nat.sub_sub] at larger
  exact Option.isSome_iff_exists.mpr ⟨_,larger⟩

#print axioms delta_visible

-- Each descent in next adds exactly one frame to rest, including
-- projections and either child of an application. Each argument in
-- the spine adds one more. If the unfolded head fits at that depth,
-- keep the delta step visible even when its target is reducible.
private def contract (p : Prefix) (t : Raw) (rest : List Raw) : Option (Move p t) := do
  match splitHead : spine t with
  | (.atom key,args) =>
    if let some ⟨(s,m),found⟩ := (p.elim key).attach then
      guard (safeCase s m t rest)
      let ⟨u,hit⟩ ← (step s m key t).attach
      return .one u (.data found hit)
    let ⟨defn,found⟩ ← (p.body key).attach
    have head : apps (.atom key) args = t := by
      have eq := Eliminators.spine_eq t
      simpa only [splitHead] using eq
    if (spend (256-rest.length-args.length) 32768 defn).isSome then
      return .one (apps defn args) (head ▸ applied (.delta found) args)
    -- No successful replay can pass the oversized delta. Check the
    -- original body separately, then reserve the entire substituted
    -- result in its context. A failed check blocks the chosen redex.
    return ⟨args.length,fun _ => do
      guard (fits defn)
      let ⟨b,hit⟩ ← (EventText.strip args.length defn).attach
      if let .lam _ := b then failure
      guard (fitsFields b args rest)
      have defined := found.trans (congrArg some (EventText.strip_exact hit))
      return ⟨instantiate args.reverse 0 b,head ▸ OpenLaw.call_applied defined rfl⟩⟩
  | _ => failure

-- Reserve the surrounding context before substituting. Swapping the
-- children of an application preserves its dimensions. Charge a
-- projection as an application to a leaf, a conservative extra node.
private def next (p : Prefix) (rest : List Raw) : (t : Raw) → Option (Move p t)
  | .atom i => do
    let ⟨u,hit⟩ ← (p.body i).attach
    return .one u (.delta hit)
  | .app (.lam b) x => do
    guard (fitsFields b [x] rest)
    return .one (instantiate [x] 0 b) .beta
  | .app f x => do
    if let some result := contract p (.app f x) rest then return result
    if let some moved := next p (x::rest) f then
      return moved.under (.app · x) fun h => .app h .refl
    let moved ← next p (f::rest) x
    return moved.under (.app f ·) fun h => .app .refl h
  | .proj true (.pair x _) => some (.one x .left)
  | .proj false (.pair _ y) => some (.one y .right)
  | .proj side t => do
    let moved ← next p (.nat::rest) t
    return moved.under (.proj side) fun h => .proj h
  | _ => none

private def terminal (p : Prefix) : Raw → Bool
  | .atom i => (p.body i).isNone
  | _ => false

-- Include the terminal test in the charge. The same traversal supplies
-- an exact cost for the compiler and the original value for direct replay.
private def runUntil (p : Prefix) (stop : Raw → Bool) : Nat → (t : Raw) → Option {v : Raw × Nat // Forward p t v.1}
  | 0,_ => none
  | fuel+1,t => do
    guard (fits t)
    if stop t then return ⟨(t,1),.refl⟩
    let move ← next p [] t
    guard (move.extra ≤ fuel)
    let ⟨u,first⟩ ← move.perform ()
    let ⟨v,more⟩ ← runUntil p stop (fuel-move.extra) u
    return ⟨(v.1,v.2+move.extra+1),.trans first more⟩
termination_by fuel _ => fuel
decreasing_by omega

def measure (p : Prefix) (fuel : Nat) (t : Raw) : Option (Raw × Nat) :=
  (runUntil p (terminal p) fuel t).map Subtype.val

def reduce (p : Prefix) (fuel : Nat) (t : Raw) : Option Raw :=
  (runUntil p (terminal p) fuel t).map fun x => x.val.1

theorem reduce_zero (p : Prefix) (t : Raw) : reduce p 0 t = none := by
  simp [reduce,runUntil]

#print axioms reduce_zero

-- Fuel limits the number of steps. Neither the next redex nor the
-- stopping test depends on how many steps remain.
private theorem run_mono {p : Prefix} {stop : Raw → Bool} {fuel more : Nat} {t : Raw} {x}
    (ok : runUntil p stop fuel t = some x) (le : fuel ≤ more) : runUntil p stop more t = some x := by
  induction fuel,t using runUntil.induct p generalizing more with
  | case1 => simp [runUntil] at ok
  | case2 n t ih =>
    cases more with
    | zero => contradiction
    | succ m =>
      simp [runUntil,guard,Option.bind_eq_some_iff] at ok ⊢
      refine ⟨ok.1,?_⟩
      have hit := ok.2
      split at hit
      · simpa only [if_pos ‹stop t = true›] using hit
      · simp only [if_neg ‹¬stop t = true›,Option.bind_eq_some_iff] at hit ⊢
        obtain ⟨move,step,_,paid,u,first,rest,done,result⟩ := hit
        have enough : move.extra ≤ m := Nat.le_trans (by simpa using paid) (Nat.le_of_succ_le_succ le)
        exact ⟨move,step,(),by simp [enough],u,first,rest,ih move u.val done (by omega),result⟩

theorem reduce_mono {p : Prefix} {fuel more : Nat} {t u : Raw}
    (ok : reduce p fuel t = some u) (le : fuel ≤ more) : reduce p more t = some u := by
  obtain ⟨x,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Option.map_eq_some_iff.mpr ⟨x,run_mono hit le,rfl⟩

#print axioms reduce_mono

private theorem consumed {p : Prefix} {stop : Raw → Bool} {fuel : Nat} {t : Raw} {x}
    (ok : runUntil p stop fuel t = some x) :
    x.val.2 ≤ fuel ∧ runUntil p stop x.val.2 t = some x := by
  induction fuel,t using runUntil.induct p with
  | case1 => simp [runUntil] at ok
  | case2 n t ih =>
    simp [runUntil,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨size,hit⟩ := ok
    split at hit
    · rename_i stopped
      cases hit
      exact ⟨by simp,by simp [runUntil,guard,size,stopped]⟩
    · rename_i step
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
      obtain ⟨move,moved,_,enough,u,first,v,done,rfl⟩ := hit
      obtain ⟨bound,paid⟩ := ih move u.val done
      have le : move.extra ≤ n := by simpa using enough
      refine ⟨Nat.succ_le_succ (by omega),?_⟩
      simp [runUntil,guard,size,step,moved,first,paid]

theorem measured {p : Prefix} {fuel used : Nat} {t u : Raw}
    (hit : measure p fuel t = some (u,used)) :
    used ≤ fuel ∧ ∀ n, reduce p n t = some u ↔ used ≤ n := by
  obtain ⟨⟨⟨v,cost⟩,proof⟩,ok,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  obtain ⟨le,paid⟩ := consumed ok
  refine ⟨le,fun n => ⟨?_,?_⟩⟩
  · intro found
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp found
    rcases Nat.le_total fuel n with large | small
    · exact Nat.le_trans le large
    have same := Option.some.inj ((run_mono hy small).symm.trans ok)
    cases same
    exact (consumed hy).1
  · intro enough
    exact Option.map_eq_some_iff.mpr ⟨_,run_mono paid enough,rfl⟩

theorem measure_value (p : Prefix) (fuel : Nat) (t : Raw) :
    (measure p fuel t).map Prod.fst = reduce p fuel t := by
  simp [measure,reduce,Function.comp_def]

-- Eligibility at a smaller allowance agrees exactly with rerunning
-- the original evaluator there, including refusals at the boundary.
theorem afford_iff {p : Prefix} {budget n : Nat} {t u : Raw} (le : n ≤ budget) :
    reduce p n t = some u ↔
      ∃ used, measure p budget t = some (u,used) ∧ used ≤ n := by
  constructor
  · intro ok
    have found := reduce_mono ok le
    rw [← measure_value] at found
    obtain ⟨⟨_,used⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨used,hit,((measured hit).2 n).mp ok⟩
  · rintro ⟨used,hit,fits⟩
    exact ((measured hit).2 n).mpr fits

#print axioms measured
#print axioms measure_value
#print axioms afford_iff

theorem forward {p : Prefix} {fuel : Nat} {t u : Raw}
    (ok : reduce p fuel t = some u) : Forward p t u := by
  obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact x.property

open ModuleClassDeclarations (Certificate)
open EventText.Classes (Probe SourceEntry Lowered ctorTy)

variable {probe : Probe}

-- Each delta step has either the generated unpacker or a typed,
-- independently re-indexed source definition at that precise slot.
theorem body_source (c : Certificate probe) {i : Nat} {body : Raw}
    (hit : (environment c.registration).body i = some body) :
    let r := c.registration
    i < hiddenKey r ∧ i = objectKey (i/3) ∧
    ((i = objectKey r.unpack ∧
      ∃ fields helpers dicts, Lowered probe r fields helpers dicts ∧ body = unpackBody r fields) ∨
      ((i/3,body) ∈ r.entries ∧ Nonempty (SourceEntry r c.declarations (i/3,body)))) := by
  obtain ⟨fields,helpers,dicts,lowered⟩ := c.ordered
  simp only [environment,guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,before,found⟩ := hit
  have good : i < hiddenKey c.registration ∧ i = objectKey (i/3) := by simpa using before
  refine ⟨good.1,good.2,?_⟩
  split at found
  · rename_i slot
    exact .inl ⟨slot,fields,helpers,dicts,lowered,by
      simpa [lowered.ctor,ctorTy,eq_comm] using found⟩
  obtain ⟨_,_,rows,_⟩ := List.lookup_eq_some_iff.mp found
  have mem : (i/3,body) ∈ c.registration.entries := by simp [rows]
  obtain ⟨b,_⟩ := c.bodies _ mem
  exact .inr ⟨mem,⟨b⟩⟩

theorem elim_source (c : Certificate probe) {i : Nat} {family : Family} {mode : Rule}
    (hit : (environment c.registration).elim i = some (family,mode)) :
    let r := c.registration
    (i = hiddenKey r ∧ family = r.block.family ∧ mode = .dependent ∧ r.block ∈ r.header.data) ∨
    (∃ d ∈ r.header.data, i = objectKey d.caseSlot ∧ family = d.family ∧ mode = .simple) := by
  simp only [environment] at hit
  split at hit
  · obtain ⟨_,_,_,lowered⟩ := c.ordered
    cases hit
    exact .inl ⟨by assumption,rfl,rfl,lowered.installed⟩
  split at hit <;> try contradiction
  obtain ⟨d,located,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  have slot := List.find?_some located
  change (objectKey d.caseSlot == i) = true at slot
  exact .inr ⟨d,List.mem_of_find?_eq_some located,(eq_of_beq slot).symm,rfl,rfl⟩

private theorem lookup {entries : List (Nat × Raw)} {i : Nat} {t : Raw}
    (nd : (entries.map Prod.fst).Nodup) (mem : (i,t) ∈ entries) : entries.lookup i = some t := by
  induction entries with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨j,b⟩ := e
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with eq | later
    · cases eq; simp
    have ne : i ≠ j := fun eq => nd.1 (eq ▸ List.mem_map_of_mem (f:=Prod.fst) later)
    have diff : (i == j) = false := by simp [ne]
    simpa [List.lookup_cons,diff] using ih nd.2 later

theorem installed (c : Certificate probe) {j : Nat} {body : Raw}
    (mem : (j,body) ∈ c.registration.entries) :
    (environment c.registration).body (objectKey j) = some body := by
  have nd : (c.registration.entries.map Prod.fst).Nodup := by
    rw [c.layout.order]; exact List.nodup_range' _
  have slot : j ∈ c.registration.entries.map Prod.fst :=
    List.mem_map_of_mem (f:=Prod.fst) mem
  rw [c.layout.order,List.mem_range'] at slot
  obtain ⟨_,bound,eq⟩ := slot
  have size := c.layout.extent
  have upper : objectKey j < hiddenKey c.registration := by unfold hiddenKey objectKey; omega
  have later : objectKey j ≠ objectKey c.registration.unpack := by unfold objectKey; omega
  have idx : objectKey j / 3 = j := by unfold objectKey; omega
  simp [environment,idx,upper,later,guard,lookup nd mem]

theorem unpack_installed (c : Certificate probe) :
    let r := c.registration
    ∃ fields helpers dicts, Lowered probe r fields helpers dicts ∧
      (environment r).body (objectKey r.unpack) = some (unpackBody r fields) ∧
      (environment r).elim (hiddenKey r) = some (r.block.family,.dependent) := by
  obtain ⟨fields,helpers,dicts,source⟩ := c.ordered
  have size := c.layout.extent
  have upper : objectKey c.registration.unpack < hiddenKey c.registration := by
    unfold hiddenKey objectKey
    omega
  have idx : objectKey c.registration.unpack / 3 = c.registration.unpack := by
    unfold objectKey
    omega
  exact ⟨fields,helpers,dicts,source,by simp [environment,guard,upper,idx,source.ctor,ctorTy],
    by simp [environment]⟩

private theorem stopped {p : Prefix} {stop : Raw → Bool} {fuel : Nat} {t : Raw} {x}
    (hit : runUntil p stop fuel t = some x) : stop x.val.1 = true := by
  induction fuel,t using runUntil.induct p with
  | case1 => simp [runUntil] at hit
  | case2 n t ih =>
    simp [runUntil,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,hit⟩ := hit
    split at hit
    · cases hit; assumption
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
    obtain ⟨move,_,_,_,u,_,_,done,rfl⟩ := hit
    exact ih move u.val done

theorem finished {p : Prefix} {fuel : Nat} {t u : Raw}
    (ok : reduce p fuel t = some u) : ∃ i, u = .atom i ∧ p.body i = none := by
  obtain ⟨x,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  have last := stopped hit
  cases h : x.val.1 <;> simp [terminal,h] at last
  exact ⟨_,rfl,last⟩

-- Check both inputs before comparing syntax. A requested target may
-- be open or still admit a step. Stop at its first exact occurrence.
def reach (p : Prefix) (fuel : Nat) (t target : Raw) : Option Nat := do
  guard (fits target)
  let x ← runUntil p (fun u => decide (u = target)) fuel t
  return x.val.2

private theorem reach_spec {p : Prefix} {fuel cost : Nat} {t target : Raw} :
    reach p fuel t target = some cost ↔ fits target = true ∧
      ∃ x, runUntil p (fun u => decide (u = target)) fuel t = some x ∧ x.val.2 = cost := by
  simp [reach,guard,Option.bind_eq_some_iff]

theorem reached {p : Prefix} {fuel cost : Nat} {t target : Raw}
    (hit : reach p fuel t target = some cost) : Forward p t target ∧ 0 < cost ∧ cost ≤ fuel := by
  obtain ⟨_,x,ok,rfl⟩ := reach_spec.mp hit
  obtain ⟨bound,exactCost⟩ := consumed ok
  have last : x.val.1 = target := of_decide_eq_true (stopped ok)
  refine ⟨last ▸ x.property,Nat.pos_of_ne_zero ?_,bound⟩
  intro zero
  simp [zero,runUntil] at exactCost

theorem reach_mono {p : Prefix} {fuel more cost : Nat} {t target : Raw}
    (hit : reach p fuel t target = some cost) (le : fuel ≤ more) :
    reach p more t target = some cost := by
  obtain ⟨size,x,ok,rfl⟩ := reach_spec.mp hit
  exact reach_spec.mpr ⟨size,x,run_mono ok le,rfl⟩

theorem reach_iff {p : Prefix} {fuel cost : Nat} {t target : Raw}
    (hit : reach p fuel t target = some cost) (n : Nat) :
    reach p n t target = some cost ↔ cost ≤ n := by
  refine ⟨fun ok => (reached ok).2.2,fun le => ?_⟩
  obtain ⟨size,x,ok,rfl⟩ := reach_spec.mp hit
  exact reach_spec.mpr ⟨size,x,run_mono (consumed ok).2 le,rfl⟩

#print axioms reached
#print axioms reach_mono
#print axioms reach_iff

-- An open neutral consists only of local variables, applications
-- and projections. Its head cannot request a definition or a case.
def neutral (n : Nat) : Raw → Bool
  | .var i => decide (i < n)
  | .app f x => neutral n f && neutral n x
  | .proj _ t => neutral n t
  | _ => false

private theorem neutral_head {n : Nat} {t : Raw} (ok : neutral n t) (k : Nat) :
    (spine t).1 ≠ .atom k := by
  induction t with
  | app _ _ l _ => exact l (Bool.and_eq_true_iff.mp ok).1
  | proj | var => simp [spine]
  | _ => contradiction

private theorem neutral_stuck {n : Nat} {t : Raw} (ok : neutral n t) (p : Prefix) (rest) :
    next p rest t = none := by
  induction t generalizing rest with
  | var i => rfl
  | proj side t h =>
    have no : ∀ a b, t ≠ .pair a b := by rintro _ _ rfl; contradiction
    rw [next.eq_6 _ _ _ _ (by intros; grind) (by intros; grind)]
    simp [h ok]
  | app f x l r =>
    have absent : contract p (.app f x) rest = none := by
      unfold contract
      split
      · rename_i i args step
        exact (neutral_head ok i (congrArg Prod.fst step)).elim
      · rfl
    obtain ⟨hf,hx⟩ := Bool.and_eq_true_iff.mp ok
    rw [next.eq_3 _ _ _ _ (by rintro _ rfl; contradiction)]
    simp [absent,l hf,r hx]
  | _ => contradiction

-- Stopping at a neutral cannot preempt a successful exact check.
private theorem also_neutral {p : Prefix} {stop : Raw → Bool} {fuel n : Nat} {t : Raw} {x}
    (ok : runUntil p stop fuel t = some x) :
    runUntil p (fun u => stop u || neutral n u) fuel t = some x := by
  induction fuel,t using runUntil.induct p with
  | case1 => simp [runUntil] at ok
  | case2 k t ih =>
    simp [runUntil,guard,Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨valid,hit⟩ := ok
    refine ⟨valid,?_⟩
    split at hit
    · rename_i yes
      simpa only [yes,true_or,↓reduceIte] using hit
    · rename_i no
      simp only [Option.bind_eq_some_iff] at hit
      obtain ⟨move,step,token,paid,u,first,more,done,eq⟩ := hit
      have stuck : ¬ neutral n t := fun h => by rw [neutral_stuck h] at step; contradiction
      rw [if_neg (not_or_intro no stuck)]
      simp only [Option.bind_eq_some_iff]
      exact ⟨move,step,token,paid,u,first,more,ih move u.val done,eq⟩

def toward (p : Prefix) (n fuel : Nat) (t target : Raw) : Option (Raw × Nat) := do
  guard (fits target)
  let x ← runUntil p (fun u => decide (u = target) || neutral n u) fuel t
  return x.val

theorem toward_exact {p : Prefix} {fuel cost : Nat} {t target : Raw}
    (ok : reach p fuel t target = some cost) (n : Nat) :
    toward p n fuel t target = some (target,cost) := by
  obtain ⟨size,x,hit,rfl⟩ := reach_spec.mp ok
  have same : x.val.1 = target := of_decide_eq_true (stopped hit)
  unfold toward
  rw [also_neutral (n:=n) hit]
  simp [guard,size]
  exact Prod.ext same rfl

theorem toward_sound {p : Prefix} {n fuel cost : Nat} {t target u : Raw}
    (ok : toward p n fuel t target = some (u,cost)) :
    Forward p t u ∧ cost ≤ fuel := by
  unfold toward at ok
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,proof⟩,done,back⟩ := Option.bind_eq_some_iff.mp hit
  cases back
  exact ⟨proof,(consumed done).1⟩

#print axioms toward_sound
#print axioms toward_exact

-- One unfolding, two beta steps and the final test of (fst d) x.
#guard Id.run do
  let method := Raw.lam (.lam (.app (.proj true (.var 1)) (.var 0)))
  let p : Prefix := ⟨id,fun i => if i = 0 then some method else none,fun _ => none,none⟩
  let call := Raw.app (.app (.atom 0) (.var 1)) (.var 0)
  let goal := Raw.app (.proj true (.var 1)) (.var 0)
  let large := EventText.closeLams 256 .nat
  return reach p 4 call goal == some 4 && (reach p 3 call goal).isNone &&
    reach p 16 call goal == some 4 && (reduce p 16 call).isNone &&
    (reach p 16 call (.app (.proj false (.var 1)) (.var 0))).isNone &&
    reach p 1 call call == some 1 && (reach p 0 call call).isNone &&
    (reach p 1 large large).isNone

-- A reducible witness at depth 256 must still be visible. One more
-- lambda in the unused branch puts only the unfolded call over the
-- depth bound. Both callers must pay for the same two beta steps.
#guard Id.run do
  let body := fun n => EventText.closeLams 2 (.pair (.var 1) (EventText.closeLams n .nat))
  let env := fun b => (⟨id,fun i => if i = 0 then some b else none,fun _ => none,none⟩ : Prefix)
  let call := fun f => Raw.proj true (.app (.app f (.var 0)) (.var 1))
  let t := call (.atom 0)
  let atLimit := env (body 249)
  let beyond := env (body 250)
  let some cost := reach atLimit 256 t (.var 0) | return false
  return (reach atLimit 256 t (call (body 249))).isSome &&
    (reach beyond 256 t (call (body 250))).isNone &&
    reach beyond cost t (.var 0) == some cost &&
    (reach beyond (cost-1) t (.var 0)).isNone &&
    (reach beyond 256 t (.var 1)).isNone &&
    (reach (env (body 253)) 256 t (.var 0)).isNone

-- The discarded argument is still charged. A shared binary expression
-- has few distinct nodes but represents a much larger substitution.
#guard Id.run do
  let empty : Prefix := ⟨id,fun _ => none,fun _ => none,none⟩
  let call := fun x => Raw.app (.lam (.atom 0)) x
  let tree := fun n leaf => (List.range n).foldl (fun t _ => Raw.pair t t) leaf
  return reduce empty 2 (call .nat) == some (.atom 0) &&
    (reduce empty 1 (call .nat)).isNone &&
    (reduce empty 2 (call (EventText.closeLams 256 .nat))).isNone &&
    (reduce empty 2 (call (tree 150 .nat))).isNone &&
    (next empty [] (.app (.lam (tree 10 (.var 0))) (tree 6 .nat))).isNone

#print axioms body_above
#print axioms elim_above
#print axioms forward_simulation
#print axioms forward_extend
#print axioms forward
#print axioms body_source
#print axioms elim_source
#print axioms installed
#print axioms unpack_installed
#print axioms finished
end No.ClassEvaluation
