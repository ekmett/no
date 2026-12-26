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

private def portsSorted (σ : Signature) : List (List Operand) → Raw → List Raw → Bool
  | [],ty,args => safeType (instantiate args 0 ty)
  | (x::xs)::ps,.pi q a b,args =>
    let dom := instantiate args 0 a
    let independent := decide (Ref.bound 0 ∉ refs 0 b)
    (Call.coherent q b x xs allowance).isSome &&
      (x::xs).all (fun y => sorted σ dom y.term && (concrete y.term || independent)) &&
      portsSorted σ ps b (x.term::args)
  | _,_,_ => false

private theorem transfer {σ : Signature} {ty t : Raw} {base actual : List Raw}
    (rel : Eta.Related ty base actual)
    (ok : sorted σ (instantiate base 0 ty) t) : sorted σ (instantiate actual 0 ty) t := by
  by_cases neutral : ∀ u, t ≠ .lam u
  · rw [sorted.eq_2 _ _ _ neutral,Bool.and_eq_true] at ok ⊢
    exact ⟨rel.safe ok.1,ok.2⟩
  · obtain ⟨u,eq⟩ := Classical.not_forall.mp neutral
    obtain rfl := Classical.byContradiction eq
    rw [sorted,Bool.and_eq_true] at ok ⊢
    rw [← rel.aliases]
    exact ⟨rel.safe ok.1,ok.2⟩

private theorem ports_ok {σ : Signature} {ps : List (List Operand)}
    {ty t : Raw} {args : List Raw} {js : List Nat} {xs : List Operand}
    {actual : List Raw} (safe : portsSorted σ ps ty args)
    (rel : Eta.Related ty args actual) (head : inspect σ t = some (instantiate actual 0 ty))
    (picked : Select.selected ps js = some xs) :
    (inspect σ (apps t (xs.map Operand.term))).any safeType := by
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
        have permitted : concrete y.term = true ∨
            instantiate actual 1 b = Eliminators.lift 1 0 (instantiate (y.term::actual) 0 b) :=
          ok.imp id fun free => Eta.independent free actual y.term
        rw [inspect,head]
        simp only [instantiate,Option.bind_eq_bind,Option.bind_some]
        rw [instantiate_prepend]
        simp [guard,accepted,permitted]

private def branchSorted (b : Branch) : Nat → Signature → Raw → Bool
  | 0,σ,goal =>
    safeType goal && (σ.globals b.head).any (fun ty => portsSorted σ b.ports ty [])
  | n+1,σ,goal => safeType goal && match aliases primitive 1 goal with
    | .pi q a body => branchSorted b n {σ with locals := (q,a)::σ.locals} body
    | _ => false

private theorem branch_ok {b : Branch} {js : List Nat} {xs : List Operand}
    (picked : Select.selected b.ports js = some xs) (n : Nat) (σ : Signature) (goal : Raw)
    (safe : branchSorted b n σ goal) :
    sorted σ goal (closeLams n (apps (.atom b.head) (xs.map Operand.term))) := by
  induction n generalizing σ goal with
  | zero =>
    rw [branchSorted,Bool.and_eq_true,Option.any_eq_true] at safe
    obtain ⟨ok,ty,atHead,ports⟩ := safe
    have plain : ∀ u, apps (.atom b.head) (xs.map Operand.term) ≠ .lam u := by
      intro u eq
      have hit := congrArg (fun z => (Eliminators.spine z).1) eq
      simp [Eliminators.spine_apps,Eliminators.spine] at hit
    rw [closeLams,sorted.eq_2 _ _ _ plain,Bool.and_eq_true]
    exact ⟨ok,ports_ok ports (actual:=[]) (fun _ _ => .inl rfl) (by rw [inspect,← Eliminators.serial_parallel [],Eliminators.serial]; exact atHead) picked⟩
  | succ n ih =>
    rw [branchSorted,Bool.and_eq_true] at safe
    rw [closeLams,sorted,Bool.and_eq_true]
    refine ⟨safe.1,?_⟩
    obtain ⟨_,rest⟩ := safe
    split at rest <;> try contradiction
    rename_i q a body eq
    rw [eq]
    exact ih _ _ rest

/-- Inspect each branch and each operand once per port. This sufficient
    profile is independent of the supplied record and tape admission. -/
def uniformSorted (s : Source) (bs : List Branch) : Bool :=
  bs.all (fun b => branchSorted b s.arity s.signature s.goal)

theorem uniform_sorted {s : Source} {bs : List Branch} {p : Select.Pick} {e : Raw}
    (all : uniformSorted s bs) (chosen : instantiatePick s bs p = some e) :
    sorted s.signature s.goal e := by
  obtain ⟨b,head,rest⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨xs,picked,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact branch_ok picked _ _ _ (List.all_eq_true.mp all _ (List.mem_of_getElem? head))

#print axioms uniform_sorted

variable {source path : String} {t : Target source path} {e : Raw}

theorem Solution.holds (hit : Solution t e)
    (covered : sorted t.s.signature t.s.goal e) (M : Model) (valid : Valid M t.s.decls) :
    Holds M [] t.s.goal := by
  obtain ⟨_,checked,_⟩ := hit.checked
  refine sorted_sound rfl rfl (initial t.s M valid ?_) checked covered
  intro i d lookup j used
  obtain ⟨_,impossible,_⟩ := (t.validSource.declarations lookup).1 _ used
  contradiction

/-- A checked record fixes a particular raw term, independently of
    whether every unused branch falls inside the semantic profile. -/
theorem Target.meaning (t : Target source path) {ws : List Nat}
    (ok : Record.check t.tape ws = true) (read : t.read ws = some e)
    (covered : sorted t.s.signature t.s.goal e) (M : Model) (valid : Valid M t.s.decls) :
    Holds M [] t.s.goal := by
  obtain ⟨_,found,solution⟩ := t.extract ok
  cases Option.some.inj (found.symm.trans read)
  exact solution.holds covered M valid

theorem Target.uniform (t : Target source path) (all : uniformSorted t.s t.bs)
    {ws : List Nat} (ok : Record.check t.tape ws = true) :
    ∃ e, t.read ws = some e ∧ Solution t e ∧ sorted t.s.signature t.s.goal e ∧
      ∀ M, Valid M t.s.decls → Holds M [] t.s.goal := by
  obtain ⟨e,read,hit⟩ := t.extract ok
  obtain ⟨_,_,chosen⟩ := hit.picked
  have covered := uniform_sorted all chosen
  exact ⟨e,read,hit,covered,hit.holds covered⟩

#print axioms Solution.holds
#print axioms Target.meaning
#print axioms Target.uniform
end No.LFRelative
