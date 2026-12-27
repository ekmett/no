import LFSequencePortTyping
import LFSequenceSpineSound

/- Substituting any permitted name in the independent suffix keeps
   every later domain and obligation. Only the application term varies.
   Replacing an earlier name preserves the checked domain of every
   fixed operand, including a decision or nested application. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry Derives InScope)
open LFRelative.Sequence (History scope)

variable {ds : Array Entry} {start stop fuel left : Nat} {j k : Raw}
    {s a b : Spine} {raw : Raw} {t : Template} {ids : List Raw} {js : List Nat}

namespace Spine

private theorem Progress.unique {arg : Raw} (l : Progress ds start stop s arg a)
    (r : Progress ds start stop s arg b) : a = b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,prod,tags,_,split,prior,match_,rfl,_⟩ := l
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,_,v,x,y,rfl,_⟩ := r
  cases prod.symm.trans p
  cases tags.symm.trans q
  cases Option.some.inj (split.symm.trans v)
  cases Option.some.inj (prior.symm.trans x)
  cases Option.some.inj (match_.symm.trans y)
  rfl

theorem Path.unique (p : Path ds start stop raw a) (q : Path ds start stop raw b) :
    a = b := by
  induction p generalizing b with
  | root read =>
    cases q with
    | root read' => exact Option.some.inj (read.symm.trans read')
  | app _ step ih =>
    cases q with
    | app prev later =>
      cases ih prev
      exact step.unique later

-- Only global names can alternate. Neither step creates a guard,
-- so even repeated earlier guards stay in place without a list scan.
private theorem Progress.same {x y : Nat} (l : Progress ds start stop s (.atom x) a)
    (r : Progress ds start stop s (.atom y) b) (ty : a.ty = b.ty) (req : a.needs = b.needs)
    (nums : a.literals = b.literals) :
    a = {b with term := .app s.term (.atom x)} := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,prod,tags,_,split,_,_,rfl,_⟩ := l
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,_,v,_,_,rfl,_⟩ := r
  cases prod.symm.trans p
  cases tags.symm.trans q
  cases Option.some.inj (split.symm.trans v)
  dsimp only at ty req nums ⊢
  rw [ty,req,nums]
  rfl

private theorem Progress.replace (l : Progress ds start stop s j a) (term : Raw) :
    Progress ds start stop {s with term} j {a with term := .app term j} := by
  obtain ⟨q,d,c,tag,tail,shape,tags,u,xs,ls,prod,binders,visible,view,get,asks,rfl,bounds⟩ := l
  exact ⟨q,d,c,tag,tail,shape,tags,u,xs,ls,prod,binders,visible,view,get,asks,rfl,bounds⟩

end Spine

namespace Ports

-- The full progression witness carries the typing derivation.
-- This additional shape property records which operands can vary.
def Shape (xs : List Raw) : Prop :=
  (∀ x ∈ xs, ∃ j, x = Raw.atom j) ∨ ∃ x, xs = [x] ∧ admissible x []

private theorem sameNeeds_ok {xs ys : Requests} {same : Bool}
    (hit : sameNeeds xs ys fuel = some (same,left)) :
    left ≤ fuel ∧ (same → xs = ys) := by
  induction xs generalizing ys fuel with
  | nil => cases ys <;> cases hit <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => cases hit; simp
    | cons y ys =>
      cases fuel with
      | zero => contradiction
      | succ n =>
        rw [sameNeeds] at hit
        split at hit
        · subst y
          obtain ⟨less,eq⟩ := ih hit
          exact ⟨Nat.le.step less,fun h => by rw [eq h]⟩
        · cases hit; simp

private theorem verify_ok (initial : Spine.Progress ds start stop s k b)
    (permitted : admissible k ids)
    (hit : verify ds start stop s b ids fuel = some (true,left)) :
    left ≤ fuel ∧ (∀ x ∈ ids, ∃ j, x = Raw.atom j) ∧
      ∀ j ∈ ids, Spine.Progress ds start stop s j {b with term := .app s.term j} := by
  induction ids,fuel using verify.induct with
  | case1 => cases hit; simp
  | case2 j js n ih =>
    cases k <;> try contradiction
    rw [verify] at hit
    obtain ⟨⟨choice,n⟩,read,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨lt,push⟩ := Spine.pushOperand_ok read
    cases choice with
    | none => cases rest
    | some a =>
      obtain ⟨⟨m,paid⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      dsimp only at rest
      split at rest <;> try cases rest
      rename_i ty
      simp only [pure_bind] at rest
      obtain ⟨⟨same,l⟩,needs,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases same with
      | false => cases rest
      | true =>
        obtain ⟨⟨sameNums,n'⟩,numbers,rest⟩ := Option.bind_eq_some_iff.mp rest
        cases sameNums with
        | false => cases rest
        | true =>
          obtain ⟨le,atomic,tail⟩ := ih _ rfl rest
          obtain ⟨less,eq⟩ := sameNeeds_ok needs
          obtain ⟨paidNums,sameLits⟩ := sameNeeds_ok numbers
          have step := push a rfl
          rw [step.same initial (Classical.byContradiction ty) (eq rfl) (sameLits rfl)] at step
          exact ⟨by omega,List.forall_mem_cons.mpr ⟨⟨j,rfl⟩,atomic⟩,
            List.forall_mem_cons.mpr ⟨step,tail⟩⟩
  | case3 _ _ _ no => rw [verify.eq_3 _ _ _ _ _ _ _ _ no] at hit; cases hit
  | case4 _ _ no => rw [verify.eq_4 _ _ _ _ _ _ _ no] at hit; contradiction

end Ports

theorem validateGroup_ok (hit : validateGroup ds start stop s ids fuel = some (some b,left)) :
    left < fuel ∧ Ports.Shape ids ∧
    (∃ j, ids.head? = some j ∧ b.term = .app s.term j) ∧
    ∀ j ∈ ids, Spine.Progress ds start stop s j {b with term := .app s.term j} := by
  unfold validateGroup at hit
  split at hit <;> try contradiction
  split at hit <;> try cases hit
  rename_i j js
  dsimp only at hit
  split at hit <;> try cases hit
  rename_i permitted
  simp only [pure_bind] at hit
  obtain ⟨⟨first,n⟩,read,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨lt,step⟩ := Spine.pushOperand_ok read
  cases first with
  | none => cases rest
  | some rep =>
    obtain ⟨⟨same,r⟩,more,done⟩ := Option.bind_eq_some_iff.mp rest
    cases same <;> cases done
    have push := step _ rfl
    obtain ⟨le,atomic,tail⟩ := Ports.verify_ok push permitted more
    have legal : Ports.Shape (j :: js) := by
      cases js with
      | nil => exact .inr ⟨j,rfl,permitted⟩
      | cons _ _ =>
        unfold Ports.admissible at permitted
        split at permitted <;> try contradiction
        exact .inl (List.forall_mem_cons.mpr ⟨⟨_,rfl⟩,atomic⟩)
    have term : b.term = .app s.term j := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := push
      rfl
    refine ⟨by omega,legal,⟨_,rfl,term⟩,List.forall_mem_cons.mpr ⟨?_,tail⟩⟩
    rw [←term]
    exact push

private theorem render_step (h : Raw) (i : Nat) (args : List (List Raw)) :
    (Template.mk h (ids::args)).render (i::js) =
      ids[i]?.bind fun k => (Template.mk (.app h k) args).render js := by
  simp only [Template.render,Template.select]
  cases ids[i]? with
  | none => rfl
  | some k => cases Template.select args js <;> rfl

-- Induct on positions, never on the product of their choice sets.
private theorem advance_ok {args : List (List Raw)}
    (hit : Ports.advance ds start stop args s fuel = some (b,left)) :
    left ≤ fuel ∧ (Template.mk s.term args).anchor = some b.term ∧
    (∀ xs ∈ args, Ports.Shape xs) ∧
    ∀ term, Spine.Path ds start stop term {s with term} → ∀ choices output,
      (Template.mk term args).render choices = some output →
      Spine.Path ds start stop output {b with term := output} := by
  induction args generalizing s fuel with
  | nil =>
    cases hit
    refine ⟨Nat.le_refl _,rfl,by simp,?_⟩
    intro term earlier choices output read
    cases choices with
    | nil => cases read; exact earlier
    | cons => contradiction
  | cons ids args ih =>
    rw [Ports.advance] at hit
    obtain ⟨_,step,rest⟩ := Option.bind_eq_some_iff.mp hit
    split at rest <;> try contradiction
    rename_i next n
    obtain ⟨paid,legal,⟨first,head,eq⟩,progress⟩ := validateGroup_ok step
    obtain ⟨less,tail,shapes,all⟩ := ih rest
    refine ⟨Nat.le_trans less (Nat.le_of_lt paid),?_,List.forall_mem_cons.mpr ⟨legal,shapes⟩,?_⟩
    · rw [Template.anchor,List.length_cons,List.replicate_succ,render_step]
      rw [List.head?_eq_getElem?] at head
      rw [head,Option.bind_some,←eq]
      exact tail
    intro term earlier choices output read
    cases choices with
    | nil => contradiction
    | cons j js =>
      rw [render_step] at read
      obtain ⟨k,atK,render⟩ := Option.bind_eq_some_iff.mp read
      have chosen := progress k (List.mem_of_getElem? atK)
      exact all _ (.app earlier (chosen.replace term)) js output render

private theorem validTemplate_ok (hit : validTemplate ds start stop t fuel = some (s,left)) :
    left < fuel ∧ t.anchor = some s.term ∧
    ∀ digits output, t.render digits = some output →
      Spine.Path ds start stop output {s with term := output} := by
  unfold validTemplate at hit
  obtain ⟨⟨prev,n⟩,first,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨paid,path⟩ := inferSpine_path first
  obtain ⟨less,zero,_,all⟩ := advance_ok rest
  rw [path.checked.1] at zero
  have same := path.checked.1
  exact ⟨Nat.lt_of_le_of_lt less paid,zero,all t.head (by rw [←same] at path ⊢; exact path)⟩

theorem validTemplate_literals (hit : validTemplate ds start stop t fuel = some (s,left)) :
    ∀ xs ∈ t.args, Ports.Shape xs := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  exact (advance_ok rest).2.2.1

#print axioms validTemplate_literals

theorem validTemplate_lt (valid : validTemplate ds start stop t fuel = some (s,left)) :
    left < fuel := (validTemplate_ok valid).1

theorem validTemplate_zero (hit : validTemplate ds start stop t fuel = some (s,left)) :
    t.anchor = some s.term := (validTemplate_ok hit).2.1

theorem validTemplate_path (hit : validTemplate ds start stop t fuel = some (s,left))
    (read : t.render js = some raw) :
    Spine.Path ds start stop raw {s with term := raw} :=
  (validTemplate_ok hit).2.2 _ _ read

theorem validTemplate_unique (hit : validTemplate ds start stop t fuel = some (s,left))
    (read : t.render js = some raw) {grant n : Nat}
    (again : inferSpine ds start stop raw grant = some (a,n)) :
    a = {s with term := raw} :=
  (inferSpine_path again).2.unique (validTemplate_path hit read)

theorem validTemplate_scope (hit : validTemplate ds start stop t fuel = some (s,left))
    (read : t.render js = some raw) : InScope stop raw :=
  (validTemplate_path hit read).checked.2.1

theorem validTemplate_typed (past : History) (sz : past.size = stop)
    (hit : validTemplate ds start stop t fuel = some (s,left))
    (ok : Satisfied ds past start stop s.needs) (nums : Literals ds past start stop s.literals)
    (sat : Guards ds past start stop s.guards) (read : t.render js = some raw) :
    ∃ u, Derives (scope ds past) raw s.ty u ∧ Usage.run u [] = some [] :=
  (validTemplate_path hit read).checked.2.2 past sz ok nums sat

#print axioms validateGroup_ok
#print axioms validTemplate_lt
#print axioms validTemplate_zero
#print axioms validTemplate_path
#print axioms validTemplate_unique
#print axioms validTemplate_scope
#print axioms validTemplate_typed
end No.LFSequencePlan
