import ShiftedSecants
import DependencyOrder

/- A product minus a signed target may have a known interval before
   the target is bounded. Once the target acquires an endpoint, use
   it for the absolute product without changing the original reading. -/
namespace No.ProductBounds
open AffineView

def Reading.absolute (box : Nat → Domain) (r : Reading) : Fact :=
  match r.difference with
  | none => r.product
  | some ((i,b),delta) =>
    let sign := View.mk b 0
    let target := (box i).pull sign.inverse
    let out := ScalarBounds.limit (ScalarBounds.image .add false delta target)
    (r.product.1,ScalarBounds.meet r.product.2 out)

theorem Reading.absolute_ok {a : Assignment} {r : Reading} {box : Nat → Domain}
    (ok : Reading.valid a r) (known : ∀ i, (box i).allows (a i)) :
    holds a (r.absolute box) := by
  obtain ⟨p,diff⟩ := r
  cases diff with
  | none => exact ok.1
  | some entry =>
    obtain ⟨⟨i,b⟩,d⟩ := entry
    let sign := View.mk b 0
    have target : ((box i).pull sign.inverse).allows (sign.eval (a i)) := by
      rw [Domain.transport,View.cancel]
      exact known _
    have delta : d.allows (value p.1 a - sign.eval (a i)) :=
      ok.2 ((i,b),p.1,d) rfl
    have actual := ScalarBounds.image_ok .add false delta target (by simp)
    simp only [SignedText.Op.eval,Int.sub_add_cancel] at actual
    exact ScalarBounds.meet_ok ok.1 (ScalarBounds.limit_ok actual)

namespace Ordered
open Secants (Anchor)

abbrev Member := Anchor × Reading
abbrev Batch := Anchor × List Member
abbrev Jobs := Std.HashMap Nat (List Batch)

-- Keep a product in both directions. Two distinct offsets are needed
-- for any pair of observations to supply an endpoint.
private def directions (r : Reading) : List Member :=
  let (x,y) := r.product.1
  let first := ((x,y.root),r)
  if x = y then [first] else [first,((y,x.root),r)]

private def useful (g : Batch) :=
  match g.2 with
  | [] => false
  | (_,r)::tail => tail.any (fun p => p.2.product.1 != r.product.1)

def groups (rows : List Reading) : List Batch :=
  ((rows.flatMap directions).groupByKey Prod.fst).toList.filter useful

private def owner (g : Batch) := g.1.1.root
def jobs (rows : List Reading) : Jobs := (groups rows).groupByKey owner
def atRoot (js : Jobs) (i : Nat) := js[i]?.getD []

def suppliers (js : Jobs) (i : Nat) :=
  (atRoot js i).flatMap fun g => g.2.filterMap fun p => p.2.difference.map (·.1.1)

def plan (js : Jobs) := DependencyOrder.schedule js.keys.mergeSort (suppliers js)

-- Each reference to a group occurs at exactly its root, including
-- groups reached only in the residual suffix. The distinct key keeps
-- the full first axis and the identity of its peer, just as in derive.
theorem once (rows : List Reading) :
    let js := jobs rows
    let visits := ((plan js).ready ++ (plan js).blocked).flatMap (atRoot js)
    visits.Perm (groups rows) ∧ (visits.map Prod.fst).Nodup := by
  intro js visits
  have order : ((plan js).ready ++ (plan js).blocked).Perm js.keys :=
    (DependencyOrder.covers ((List.mergeSort_perm ..).symm.nodup Std.HashMap.nodup_keys)).trans
      (List.mergeSort_perm ..)
  have perm : visits.Perm (groups rows) := by
    refine (order.flatMap_right (atRoot js)).trans ?_
    have root : atRoot js = fun i => (groups rows).filter (fun g => owner g == i) :=
      funext (Grouped.lookup owner (groups rows))
    rw [root]
    apply Grouped.gather owner _ Std.HashMap.nodup_keys
    intro g hit
    exact (Grouped.mem ..).mpr ⟨g,hit,rfl⟩
  refine ⟨perm,(perm.map Prod.fst).symm.nodup ?_⟩
  let table := (rows.flatMap directions).groupByKey Prod.fst
  have nd : (table.toList.map Prod.fst).Nodup := by
    rw [Std.HashMap.map_fst_toList_eq_keys]
    exact Std.HashMap.nodup_keys
  rw [List.Nodup,List.pairwise_map] at nd ⊢
  exact List.Pairwise.filter _ nd

private theorem attached {rows i g} (mem : g ∈ atRoot (jobs rows) i) :
    g ∈ groups rows ∧ owner g = i := by
  rw [atRoot,jobs,Grouped.lookup,List.mem_filter,beq_iff_eq] at mem
  exact mem

private theorem inside {rows g m} (mem : g ∈ groups rows) (hit : m ∈ g.2) : m.2 ∈ rows := by
  obtain ⟨k,rs⟩ := g
  have table := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_filter.mp mem).1
  have part := Grouped.lookup Prod.fst (rows.flatMap directions) k
  rw [table,Option.getD_some] at part
  change m ∈ rs at hit
  rw [part,List.mem_filter] at hit
  obtain ⟨r,source,h⟩ := List.mem_flatMap.mp hit.1
  simp only [directions] at h
  split at h <;> simp at h <;> grind

-- Fold bounds for a whole root before making them visible downstream.
private def bound (box : Nat → Domain) (g : Batch) :=
  let ps := g.2.map fun m => m.2.absolute box
  Secants.bounds g.1.1.zero (Secants.columns ps g.1.1 g.1.2)

private theorem bound_ok {a : Assignment} {rows : List Reading} {box : Nat → Domain} {g i}
    (valid : ∀ r ∈ rows, Reading.valid a r) (known : ∀ k, (box k).allows (a k))
    (member : g ∈ atRoot (jobs rows) i) : (bound box g).allows (a i) := by
  obtain ⟨mem,rfl⟩ := attached member
  unfold bound
  apply Secants.columns_ok (a:=a)
  intro p h
  obtain ⟨m,seen,rfl⟩ := List.mem_map.mp h
  exact Reading.absolute_ok (valid _ (inside mem seen)) known

abbrev Updates := Std.HashMap Nat Domain

private def read (seed : Nat → Domain) (table : Updates) (i : Nat) := table[i]?.getD (seed i)

private def update (js : Jobs) (box : Nat → Domain) (table : Updates) (i : Nat) : Updates :=
  let d := (atRoot js i).foldl (fun acc g => ScalarBounds.meet acc (bound box g)) ⟨none,none,[]⟩
  let out := ScalarBounds.limit d
  if out.low.isSome || out.high.isSome then table.insert i (ScalarBounds.meet (box i) out)
  else table

-- The residual jobs include the entire blocked suffix. They all use
-- the same finished prefix, so no cyclic edge can create another pass.
@[inline] private def execute (js : Jobs) (order : DependencyOrder.Plan)
    (view : Updates → Nat → Domain) :=
  let live := order.ready.foldl (fun t i => update js (view t) t i) ∅
  order.blocked.foldl (update js (view live)) live

def run (seed : Nat → Domain) (js : Jobs) (order : DependencyOrder.Plan) :=
  execute js order (read seed)

-- A worker can inspect its previous bounds and the named inputs of
-- its own groups. All other entries are immaterial, including leaves
-- that contribute final proposals but have no registered consumers.
private theorem update_eq {js : Jobs} {i : Nat} {left right : Nat → Domain}
    (same : ∀ k, k = i ∨ k ∈ suppliers js i → left k = right k) (t : Updates) :
    update js left t i = update js right t i := by
  have localRows : (atRoot js i).map (bound left) = (atRoot js i).map (bound right) := by
    apply List.map_congr_left
    intro g group
    have facts : (g.2.map fun m => m.2.absolute left) = (g.2.map fun m => m.2.absolute right) := by
      apply List.map_congr_left
      intro m hit
      unfold Reading.absolute
      split
      · rfl
      · next k b d edge =>
        have port : k ∈ suppliers js i :=
          List.mem_flatMap.mpr ⟨g,group,List.mem_filterMap.mpr ⟨m,hit,by simp [edge]⟩⟩
        rw [same k (.inr port)]
    unfold bound
    rw [facts]
  have eq := congrArg (List.foldl ScalarBounds.meet (⟨none,none,[]⟩ : Domain)) localRows
  simp only [List.foldl_map] at eq
  unfold update
  rw [eq,same _ (.inl rfl)]

private def visible (seed : Nat → Domain) (r : DependencyOrder.Registry)
    (t : Updates) (i : Nat) :=
  if r.used i then read seed t i else seed i

-- Lost publications are the only change to the view. All results
-- remain in the output map, with their original representative IDs.
def selective (seed : Nat → Domain) (js : Jobs) (roots : List Nat) :=
  let r := DependencyOrder.register roots (suppliers js)
  execute js (DependencyOrder.ofRegistry roots r) (visible seed r)

private def Fresh (roots pending : List Nat) (t : Updates) :=
  ∀ k, k ∈ pending ∨ k ∉ roots → t[k]? = none

private theorem same_job {roots pending : List Nat} {t : Updates} {i : Nat}
    (seed : Nat → Domain) (js : Jobs) (nd : roots.Nodup) (clear : Fresh roots pending t)
    (inside : i ∈ roots) (later : i ∈ pending) (out : Updates) :
    update js (read seed t) out i =
      update js (visible seed (DependencyOrder.register roots (suppliers js)) t) out i := by
  apply update_eq
  intro k port
  unfold visible
  split
  · rfl
  · next omitted =>
    have untouched : k ∈ pending ∨ k ∉ roots := by
      by_cases member : k ∈ roots
      · by_cases self : k = i
        · exact .inl (self.symm ▸ later)
        exact False.elim (omitted ((DependencyOrder.used_iff nd).mpr
          ⟨i,inside,member,self,port.resolve_left self⟩))
      · exact .inr member
    simp [read,clear k untouched]

private theorem after_job {roots tail : List Nat} {t : Updates} {i : Nat}
    (js : Jobs) (box : Nat → Domain) (clear : Fresh roots (i::tail) t)
    (inside : i ∈ roots) (unseen : i ∉ tail) : Fresh roots tail (update js box t i) := by
  intro k h
  have other : i ≠ k := by intro eq; subst k; exact h.elim unseen (· inside)
  have prior := clear k (h.imp (List.mem_cons_of_mem _) id)
  unfold update
  dsimp only
  split
  · rw [Std.HashMap.getElem?_insert,if_neg (by simpa using other),prior]
  · exact prior

private theorem lockstep {α : Type} (f g : α → Nat → α) (P : List Nat → α → Prop)
    (step : ∀ i ids t, P (i::ids) t → f t i = g t i ∧ P ids (f t i))
    (ids : List Nat) (t : α) (start : P ids t) :
    ids.foldl f t = ids.foldl g t ∧ P [] (ids.foldl f t) := by
  induction ids generalizing t with
  | nil => exact ⟨rfl,start⟩
  | cons i rest ih =>
    obtain ⟨same,next⟩ := step i rest t start
    simp only [List.foldl_cons,← same]
    exact ih _ next

private theorem agree (seed : Nat → Domain) (js : Jobs) {roots : List Nat} (nd : roots.Nodup)
    (order : DependencyOrder.Plan) (perm : (order.ready ++ order.blocked).Perm roots) :
    execute js order (read seed) =
      execute js order (visible seed (DependencyOrder.register roots (suppliers js))) := by
  let r := DependencyOrder.register roots (suppliers js)
  let full := fun (t : Updates) i => update js (read seed t) t i
  let thin := fun (t : Updates) i => update js (visible seed r t) t i
  let valid := fun (xs : List Nat) (t : Updates) =>
    (xs ++ order.blocked).Nodup ∧ (xs ++ order.blocked) ⊆ roots ∧ Fresh roots (xs ++ order.blocked) t
  have step (i xs t) (prior : valid (i::xs) t) : full t i = thin t i ∧ valid xs (full t i) := by
    simp only [valid,List.cons_append,List.nodup_cons] at prior
    obtain ⟨⟨fresh,nd'⟩,sub,clear⟩ := prior
    have inside : i ∈ roots := sub List.mem_cons_self
    exact ⟨same_job seed js nd clear inside List.mem_cons_self t,nd',
      fun _ h => sub (List.mem_cons_of_mem _ h),after_job js _ clear inside fresh⟩
  have start : valid order.ready ∅ :=
    ⟨perm.symm.nodup nd,fun _ h => perm.mem_iff.mp h,by simp [Fresh]⟩
  obtain ⟨eq,_,sub,clear⟩ := lockstep full thin valid step _ _ start
  let live := order.ready.foldl full ∅
  let left := update js (read seed live)
  let right := update js (visible seed r live)
  let later := fun (xs : List Nat) (_ : Updates) => xs ⊆ order.blocked
  have tail (i xs t) (prior : later (i::xs) t) : left t i = right t i ∧ later xs (left t i) := by
    have last : i ∈ order.blocked := prior List.mem_cons_self
    exact ⟨same_job seed js nd clear (sub last) last t,fun _ h => prior (List.mem_cons_of_mem _ h)⟩
  change order.blocked.foldl left live =
    order.blocked.foldl (update js (visible seed r (order.ready.foldl thin ∅))) (order.ready.foldl thin ∅)
  rw [← eq]
  exact (lockstep left right later tail order.blocked live (fun _ h => h)).1

theorem selective_eq (seed : Nat → Domain) (js : Jobs) {roots : List Nat} (nd : roots.Nodup) :
    selective seed js roots = run seed js (DependencyOrder.schedule roots (suppliers js)) :=
  (agree seed js nd _ (DependencyOrder.covers nd)).symm

#print axioms selective_eq

private def Valid (a : Assignment) (seed : Nat → Domain) (t : Updates) :=
  ∀ k, (read seed t k).allows (a k)

private theorem update_ok {a : Assignment} {rows : List Reading} {box : Nat → Domain} {seed t}
    (ok : ∀ r ∈ rows, Reading.valid a r) (known : ∀ k, (box k).allows (a k)) (old : Valid a seed t)
    (i : Nat) : Valid a seed (update (jobs rows) box t i) := by
  let step := fun d g => ScalarBounds.meet d (bound box g)
  have combine (gs : List Batch) (all : gs ⊆ atRoot (jobs rows) i) (d : Domain)
      (start : d.allows (a i)) : (gs.foldl step d).allows (a i) := by
    induction gs generalizing d with
    | nil => exact start
    | cons g gs ih =>
      exact ih (fun _ h => all (List.mem_cons_of_mem _ h)) _
        (ScalarBounds.meet_ok start (bound_ok ok known (all List.mem_cons_self)))
  intro j
  unfold update
  dsimp only
  split
  · simp only [read,Std.HashMap.getElem?_insert]
    split
    · next eq =>
      obtain rfl := beq_iff_eq.mp eq
      exact ScalarBounds.meet_ok (known _) (ScalarBounds.limit_ok
        (combine _ (fun _ h => h) _ (by simp [Domain.allows])))
    · exact old _
  · exact old _

-- Without a free target the ordinary sweep has no dependencies.
def summarize (seed : Nat → Domain) (rows : List Reading) : List Fact × List (Nat × Domain) :=
  let facts := collect (rows.map Reading.product)
  let slopes := if rows.any (fun r => r.difference.isSome) then
      let js := jobs rows
      (run seed js (plan js)).toList
    else Secants.derive facts
  (facts,slopes)

theorem summarize_ok {a : Assignment} {rows : List Reading} {seed : Nat → Domain}
    (ok : ∀ r ∈ rows, Reading.valid a r) (known : ∀ i, (seed i).allows (a i)) :
    (∀ p ∈ (summarize seed rows).1, holds a p) ∧
    ∀ h ∈ (summarize seed rows).2, h.2.allows (a h.1) := by
  refine ⟨products_ok ok,?_⟩
  rintro ⟨i,d⟩ hit
  simp only [summarize] at hit
  split at hit
  case isFalse => exact Secants.derive_ok (products_ok ok) hit
  let js := jobs rows
  have valid (order : DependencyOrder.Plan) : Valid a seed (run seed js order) := by
    have forward (ids : List Nat) (t) (start : Valid a seed t) :
        Valid a seed (ids.foldl (fun u k => update js (read seed u) u k) t) := by
      induction ids generalizing t with
      | nil => exact start
      | cons k ks ih => exact ih _ (update_ok ok start start _)
    have first := forward order.ready ∅ (by simpa [Valid,read] using known)
    let live := order.ready.foldl (fun u k => update js (read seed u) u k) ∅
    have finish (ids : List Nat) (t) (start : Valid a seed t) :
        Valid a seed (ids.foldl (update js (read seed live)) t) := by
      induction ids generalizing t with
      | nil => exact start
      | cons k ks ih => exact ih _ (update_ok ok first start _)
    exact finish _ _ first
  have h := valid (plan js) i
  rw [read,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hit] at h
  exact h

#print axioms once
#print axioms summarize_ok
end Ordered
#print axioms Reading.absolute_ok
end No.ProductBounds
