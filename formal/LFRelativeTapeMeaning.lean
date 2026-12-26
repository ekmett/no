import LFRelativeTapeSound
import LFRelativeEtaSafe
import LFRelativeSorted

/- A proof-only sufficient condition for every choice in a branch.
   The certifier's sharing check keeps one representative suffix. An
   actual selection must preserve both its aliases and its safety. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Ref refs instantiate apps aliases)
open EventText (closeLams)
open EventText.Subject.Replay (instantiate_prepend)

variable {m : Track}

private def portsSorted (m : Track) (σ : Signature) : List (List Operand) → Raw → List Raw → Bool
  | [],ty,args => safeType (instantiate args 0 ty)
  | (x::xs)::ps,.pi q a b,args =>
    let dom := instantiate args 0 a
    let independent := decide (Ref.bound 0 ∉ refs 0 b)
    (Call.coherent q b x xs allowance).isSome &&
      (x::xs).all (fun y => sortedWith m σ dom y.term && (concreteWith m y.term || independent)) &&
      portsSorted m σ ps b (x.term::args)
  | _,_,_ => false

private theorem transfer {σ : Signature} {ty t : Raw} {base actual : List Raw}
    (rel : Eta.Related ty base actual)
    (ok : sortedWith m σ (instantiate base 0 ty) t) : sortedWith m σ (instantiate actual 0 ty) t := by
  by_cases neutral : ∀ u, t ≠ .lam u
  · rw [sortedWith.eq_2 m _ _ _ neutral,Bool.and_eq_true] at ok ⊢
    exact ⟨rel.safe ok.1,ok.2⟩
  · obtain ⟨u,eq⟩ := Classical.not_forall.mp neutral
    obtain rfl := Classical.byContradiction eq
    rw [sortedWith,Bool.and_eq_true] at ok ⊢
    rw [← rel.aliases]
    exact ⟨rel.safe ok.1,ok.2⟩

private theorem ports_ok {σ : Signature} {ps : List (List Operand)}
    {ty t : Raw} {args : List Raw} {js : List Nat} {xs : List Operand}
    {actual : List Raw} (safe : portsSorted m σ ps ty args)
    (rel : Eta.Related ty args actual) (head : inspectWith m σ t = some (instantiate actual 0 ty))
    (picked : Select.selected ps js = some xs) :
    (inspectWith m σ (apps t (xs.map Operand.term))).any safeType := by
  induction ps generalizing ty t args actual js xs with
  | nil =>
    cases js <;> cases picked
    simp only [List.map_nil,apps,List.foldl_nil,head,Option.any]
    exact rel.safe safe
  | cons row ps ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [Select.selected,Option.bind_eq_some_iff] at picked
      obtain ⟨y,index,ys,next,rfl⟩ := picked
      cases row with
      | nil => simp at index
      | cons x more =>
        cases ty <;> try contradiction
        rename_i q a b
        simp only [portsSorted,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at safe
        obtain ⟨⟨guarded,port⟩,tail⟩ := safe
        have mem := List.mem_of_getElem? index
        obtain ⟨check,ok⟩ := port y mem
        obtain ⟨paid,_⟩ := Option.isSome_iff_exists.mp guarded
        apply ih tail (paid.property.2.push rel mem) (t:=.app t y.term) _ next
        have accepted := transfer rel.domain check
        have permitted : concreteWith m y.term = true ∨
            instantiate actual 1 b = Eliminators.lift 1 0 (instantiate (y.term::actual) 0 b) :=
          ok.imp id fun free => Eta.independent free actual y.term
        rw [inspectWith,head]
        simp only [instantiate,Option.bind_eq_bind,Option.bind_some]
        rw [instantiate_prepend]
        simp [guard,accepted,permitted]

private def branchSorted (m : Track) (b : Branch) : Nat → Signature → Raw → Bool
  | 0,σ,goal =>
    safeType goal && (σ.globals b.head).any (fun ty => portsSorted m σ b.ports ty [])
  | n+1,σ,goal => safeType goal && match aliases primitive 1 goal with
    | .pi q a body => branchSorted m b n {σ with locals := (q,a)::σ.locals} body
    | _ => false

private theorem branch_ok {b : Branch} {js : List Nat} {xs : List Operand}
    (picked : Select.selected b.ports js = some xs) (n : Nat) (σ : Signature) (goal : Raw)
    (safe : branchSorted m b n σ goal) :
    sortedWith m σ goal (closeLams n (apps (.atom b.head) (xs.map Operand.term))) := by
  induction n generalizing σ goal with
  | zero =>
    rw [branchSorted,Bool.and_eq_true,Option.any_eq_true] at safe
    obtain ⟨ok,ty,atHead,ports⟩ := safe
    have plain : ∀ u, apps (.atom b.head) (xs.map Operand.term) ≠ .lam u := by
      intro u eq
      have hit := congrArg (fun z => (Eliminators.spine z).1) eq
      simp [Eliminators.spine_apps,Eliminators.spine] at hit
    rw [closeLams,sortedWith.eq_2 m _ _ _ plain,Bool.and_eq_true]
    exact ⟨ok,ports_ok ports (actual:=[]) (fun _ _ => .inl rfl) (by rw [inspectWith,← Eliminators.serial_parallel [],Eliminators.serial]; exact atHead) picked⟩
  | succ n ih =>
    rw [branchSorted,Bool.and_eq_true] at safe
    rw [closeLams,sortedWith,Bool.and_eq_true]
    refine ⟨safe.1,?_⟩
    obtain ⟨_,rest⟩ := safe
    split at rest <;> try contradiction
    rename_i q a body eq
    rw [eq]
    exact ih _ _ rest

/-- Inspect each branch and each operand once per port. This sufficient
    profile is independent of the supplied record and tape admission. -/
def uniformSortedWith (m : Track) (s : Source) (bs : List Branch) : Bool :=
  bs.all (fun b => branchSorted m b s.arity s.signature s.goal)

theorem uniform_sortedWith {s : Source} {bs : List Branch} {p : Select.Pick} {e : Raw}
    (all : uniformSortedWith m s bs) (chosen : instantiatePick s bs p = some e) :
    sortedWith m s.signature s.goal e := by
  obtain ⟨b,head,rest⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨xs,picked,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact branch_ok picked _ _ _ (List.all_eq_true.mp all _ (List.mem_of_getElem? head))

abbrev uniformSorted := uniformSortedWith (fun _ => false)

theorem uniform_sorted {s : Source} {bs : List Branch} {p : Select.Pick} {e : Raw}
    (all : uniformSorted s bs) (chosen : instantiatePick s bs p = some e) :
    sorted s.signature s.goal e := uniform_sortedWith all chosen

#print axioms uniform_sortedWith
#print axioms uniform_sorted

variable {source path : String} {t : Target source path} {e : Raw}

private theorem closed (t : Target source path) (i : Nat) (d : Entry)
    (hit : t.s.decls[i]? = some d) : Eliminators.Scoped 0 d.ty := by
  intro j used
  obtain ⟨_,impossible,_⟩ := (t.validSource.declarations hit).1 _ used
  contradiction

theorem Solution.holdsWith (hit : Solution t e)
    (covered : sortedWith m t.s.signature t.s.goal e)
    (M : Model) (valid : Valid M t.s.decls) (tracked : Actions m M t.s.decls) :
    Holds M [] t.s.goal := by
  obtain ⟨_,checked,_⟩ := hit.checked
  exact sortedWith_sound rfl rfl (initial t.s M valid (closed t))
    (tracked.initial (closed t)) checked covered

theorem Solution.holds (hit : Solution t e)
    (covered : sorted t.s.signature t.s.goal e) (M : Model) (valid : Valid M t.s.decls) :
    Holds M [] t.s.goal :=
  hit.holdsWith covered M valid (Actions.none _ _)

/-- A checked record fixes a particular raw term, independently of
    whether every unused branch falls inside the semantic profile. -/
theorem Target.meaningWith (t : Target source path) {ws : List Nat}
    (ok : Record.check t.tape ws = true) (read : t.read ws = some e)
    (covered : sortedWith m t.s.signature t.s.goal e) (M : Model) (valid : Valid M t.s.decls)
    (tracked : Actions m M t.s.decls) :
    Holds M [] t.s.goal := by
  obtain ⟨_,found,solution⟩ := t.extract ok
  cases Option.some.inj (found.symm.trans read)
  exact solution.holdsWith covered M valid tracked

theorem Target.uniformWith (t : Target source path) (all : uniformSortedWith m t.s t.bs)
    {ws : List Nat} (ok : Record.check t.tape ws = true) :
    ∃ e, t.read ws = some e ∧ Solution t e ∧ sortedWith m t.s.signature t.s.goal e ∧
      ∀ M, Valid M t.s.decls → Actions m M t.s.decls → Holds M [] t.s.goal := by
  obtain ⟨e,read,hit⟩ := t.extract ok
  obtain ⟨_,_,chosen⟩ := hit.picked
  have covered := uniform_sortedWith all chosen
  exact ⟨e,read,hit,covered,hit.holdsWith covered⟩

#print axioms Solution.holdsWith
#print axioms Target.meaningWith
#print axioms Target.uniformWith

theorem Target.meaning (t : Target source path) {ws : List Nat}
    (ok : Record.check t.tape ws = true) (read : t.read ws = some e)
    (covered : sorted t.s.signature t.s.goal e) (M : Model) (valid : Valid M t.s.decls) :
    Holds M [] t.s.goal := by
  exact t.meaningWith ok read covered M valid (Actions.none _ _)

theorem Target.uniform (t : Target source path) (all : uniformSorted t.s t.bs)
    {ws : List Nat} (ok : Record.check t.tape ws = true) :
    ∃ e, t.read ws = some e ∧ Solution t e ∧ sorted t.s.signature t.s.goal e ∧
      ∀ M, Valid M t.s.decls → Holds M [] t.s.goal := by
  obtain ⟨e,read,hit,shape,claim⟩ := t.uniformWith all ok
  exact ⟨e,read,hit,shape,fun M valid => claim M valid (Actions.none _ _)⟩

#print axioms Solution.holds
#print axioms Target.meaning
#print axioms Target.uniform
end No.LFRelative
