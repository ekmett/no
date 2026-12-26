import CoreGraphShape
import LFProducerRecoverySound
import EventProof

/- On a normal Core caller each introduction receives its goal and each
   neutral head computes its own type. The context contains only terms. -/
namespace No.CoreGraph
set_option autoImplicit false
open EventText (Signature Graph objectKey)
open Explicit (Raw)
open Core (Evidence Ty)
open LFProducer.Recovery (Shape additive core)
open EventText.CoreReduct (extent)
open Index.Dimensions (next join)
open EventProof (annotate)

private theorem global_code {c k i} (h : Code c k (.atom (objectKey i))) :
    c k = some (.global i) := by
  generalize eq : Raw.atom (objectKey i) = t at h
  cases h <;> simp [objectKey] at eq
  rename_i j hit
  have : i = j := by omega
  exact this.symm ▸ hit

private theorem local_rank (ls : List Ty) (j : Nat) (lt : j < ls.length) :
    CheckEvents.rank (ls.map some) j = j := by
  simp [CheckEvents.rank,← List.map_take,List.filterMap_map,Function.comp_def,Nat.min_eq_left (Nat.le_of_lt lt)]

private theorem terms (ls : List Ty) : Explicit.typeCount (ls.map some) = 0 := by
  induction ls <;> simp_all [Explicit.typeCount]

-- The annotator's two positive-fuel equations separate pair goals.
private theorem option_cases (e : Option Ty) :
    (∃ a b, e = some (.both a b)) ∨ (∀ a b, e = some (.both a b) → False) := by
  by_cases h : ∃ a b, e = some (.both a b)
  · exact .inl h
  · exact .inr fun a b eq => h ⟨a,b,eq⟩

private theorem go {s : CheckEvents.Statement} {ls : List Ty} {k fuel : Nat}
    {goal : Ty} {expected : Option Ty} {t : Raw} {e : Evidence}
    (shape : Shape additive ls.length e t) (normal : Normal e)
    (checked : Core.check (ls ++ s.globals) goal e = true)
    (code : Code s.code k t)
    (depth : (extent [] ls.length t).2 ≤ fuel)
    (mode : expected = some goal ∨ (expected = none ∧ Head e)) :
    ∃ p, annotate s fuel (ls.map some) k expected = some p ∧ p.ty = goal ∧ p.term = e := by
  induction fuel generalizing ls k goal expected t e with
  | zero =>
    cases code <;> simp [extent,next,join] at depth
  | succ n ih =>
    cases shape with
    | @bound _ _ i head lt =>
      cases e <;> simp [additive,core] at head
      subst i
      rename_i i
      cases code with
      | var hit =>
        simp only [Core.check,decide_eq_true_eq,List.getElem?_append_left lt] at checked
        have slot : (ls.map some)[i]? = some (some goal) := by simp [checked]
        rcases option_cases expected with ⟨_,_,rfl⟩ | other
        all_goals
          rw [annotate] <;> try exact other
          split <;> rename_i tag <;> rw [hit] at tag <;> cases tag
          split
          · rename_i found
            rw [slot] at found
            cases found
            simp [local_rank ls i lt]
          · rename_i absent
            exact False.elim (absent goal slot)
    | @global _ _ i head le =>
      cases e <;> simp [additive,core] at head
      subst i
      rename_i i
      have hit := global_code code
      simp only [Core.check,decide_eq_true_eq,List.getElem?_append_right le] at checked
      rcases option_cases expected with ⟨_,_,rfl⟩ | other
      all_goals
        rw [annotate] <;> try exact other
        split <;> rename_i tag <;> rw [hit] at tag <;> cases tag
        simp [terms,CheckEvents.shifted,checked,List.filterMap_map,Function.comp_def,
          Nat.add_sub_of_le le]
    | primitive head =>
      cases e <;> simp [additive,core] at head
    | lam head body =>
      cases e <;> simp [additive,core] at head
      cases head
      cases code with
      | lam hit child =>
        cases goal <;> simp only [Core.check,Bool.false_eq_true] at checked
        rename_i a b q
        simp [Head] at mode
        subst expected
        simp only [extent,next,Nat.succ_le_succ_iff] at depth
        obtain ⟨p,read,ty,term⟩ := ih (ls:=a::ls) body normal checked child depth (.inl rfl)
        rw [annotate]
        · split <;> rename_i tag <;> rw [hit] at tag <;> cases tag
          simp only [List.map_cons] at read
          simp [read,term]
        · simp
    | app head fn arg =>
      cases e <;> simp [additive,core] at head
      obtain ⟨rfl,rfl⟩ := head
      cases code with
      | app hit left right =>
        simp only [extent,join,Nat.succ_le_succ_iff,Nat.max_le] at depth
        simp only [Core.check,Bool.and_eq_true] at checked
        obtain ⟨neutral,l,r⟩ := normal
        obtain ⟨f,rf,tf,ef⟩ := ih fn l checked.1 left depth.1 (.inr ⟨rfl,neutral⟩)
        obtain ⟨x,rx,_,ex⟩ := ih arg r checked.2 right depth.2 (.inl rfl)
        rcases option_cases expected with ⟨_,_,rfl⟩ | other
        all_goals
          rw [annotate] <;> try exact other
          split <;> rename_i tag <;> rw [hit] at tag <;> cases tag
          simp [rf,tf,rx,ef,ex]
    | pair head lhs rhs =>
      cases e <;> simp [additive,core] at head
      obtain ⟨rfl,rfl⟩ := head
      cases code with
      | pair hit left right =>
        cases goal <;> simp only [Core.check,Bool.false_eq_true,Bool.and_eq_true] at checked
        simp [Head] at mode
        subst expected
        simp only [extent,join,Nat.succ_le_succ_iff,Nat.max_le] at depth
        obtain ⟨l,r⟩ := normal
        obtain ⟨x,rx,tx,ex⟩ := ih lhs l checked.1 left depth.1 (.inl rfl)
        obtain ⟨y,ry,ty,ey⟩ := ih rhs r checked.2 right depth.2 (.inl rfl)
        rw [annotate]
        split <;> rename_i tag <;> rw [hit] at tag <;> cases tag
        simp [rx,tx,ex,ry,ty,ey]
    | proj head body =>
      cases e <;> simp [additive,core] at head
      all_goals
        obtain ⟨rfl,rfl⟩ := head
        cases code with
        | proj hit child =>
          simp only [extent,next,Nat.succ_le_succ_iff] at depth
          simp only [Core.check] at checked
          obtain ⟨neutral,inside⟩ := normal
          obtain ⟨x,rx,tx,ex⟩ := ih body inside checked child depth (.inr ⟨rfl,neutral⟩)
          rcases option_cases expected with ⟨_,_,rfl⟩ | other
          all_goals
            rw [annotate] <;> try exact other
            split <;> rename_i tag <;> rw [hit] at tag <;> cases tag
            simp [rx,tx,ex]

theorem annotated {s : Signature} {g : Graph} {t : Raw} {e : Core.Evidence}
    (shape : LFProducer.Recovery.Shape LFProducer.Recovery.additive 0 e t) (normal : Normal e)
    (checked : Core.check s.globals s.target.ty e = true)
    (code : Code g.code g.root t)
    (depth : (EventText.CoreReduct.dimensions t).2 ≤ 256) :
    ∃ p, EventProof.program (g.statement s) = some p ∧ p.term = e := by
  obtain ⟨p,read,_,term⟩ := go (s:=g.statement s) (ls:=[]) (goal:=s.target.ty)
    shape normal checked code depth (.inl rfl)
  unfold EventProof.program
  change annotate (g.statement s) 256 [] (g.statement s).root (some (g.statement s).goal) = some p at read
  rw [read]
  exact ⟨_,rfl,term⟩

#print axioms annotated
end No.CoreGraph
