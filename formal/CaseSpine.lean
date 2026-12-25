import CasePrefix
import Levels

/- Recover a checked mixed application spine from the graph. Each operand
   keeps its original node and its resource obligation. A new head can thus
   consume exactly those operands, including erased specializations. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage CasePrefix
open Explicit (Raw)
open Eliminators (apps spine spine_apps)
open Kernel (Grade)
open Quantitative (arg)
open CaseFlow (mixedGrades)

inductive Represents (g : Graph) : Raw → Proof → Prop
  | source : g.expand n i = some x → IndexEvents.Reads g [] i e → Represents g x e
  | fst : Represents g h e → Represents g (.proj true h) (.fst b e)
  | snd : Represents g h e → Represents g (.proj false h) (.snd a e)
  | app : Represents g f e → Represents g x u → Represents g (.app f x) (.app q a e u)
  | atNat : Represents g f e → g.expand n i = some x → argument g [] i = some u →
      Represents g (.app f x) (.atNat q b e u)
  | atTy : Represents g f e → g.expand n i = some x → typeArg g [] i = some a →
      Represents g (.app f x) (.atTy b a e)
  | atMotive : Represents g f e → g.expand n i = some x → motiveArg g [] i = some p →
      Represents g (.app f x) (.atMotive b p e)

def Typed (g : Graph) (Γ : List Ty) (x : Raw) (a : Ty) :=
  ∃ e, Represents g x e ∧ Index.check Γ a e ∧ e.fits 0 ∧ run (e.flow (Index.signature Γ)) [] = some []

def Node (g : Graph) (Γ : List Ty) (x : Raw) (a : Ty) (q : Grade) :=
  ∃ n i e, g.expand n i = some x ∧ IndexEvents.Reads g [] i e ∧ Index.check Γ a e ∧ e.fits 0 ∧
    run (arg q (e.flow (Index.signature Γ))) [] = some []

inductive Edge (g : Graph) (Γ : List Ty) : Ty → Raw → Ty → Prop
  | app : Node g Γ x a q → a.fits 0 → Edge g Γ (arrow q a t) x t
  | atNat : g.expand n i = some x → argument g [] i = some u →
      b.fits 1 → u.fits 0 → run (arg q (u.flow (Index.signature Γ))) [] = some [] →
      Edge g Γ (.pi q b) x (normal (inst b u))
  | atTy : g.expand n i = some x → typeArg g [] i = some a →
      b.fitsIn 0 1 0 → a.fits 0 → Edge g Γ (.allTy b) x (normal (instTy b a))
  | atMotive : g.expand n i = some x → motiveArg g [] i = some p →
      b.fitsIn 1 0 0 → p.fits 1 → Edge g Γ (.allMotive b) x (normal (instMotive b p))

inductive Spine (g : Graph) (Γ : List Ty) (slot : Nat) : List Raw → Ty → Prop
  | start : Γ[slot]? = some t → Spine g Γ slot [] t
  | push : Spine g Γ slot xs a → Edge g Γ a x b → Spine g Γ slot (xs ++ [x]) b

variable {g : Graph} {Γ : List Ty} {h : Header} {dag : String} {k i j n slot : Nat}
  {a b c t r : Ty} {xs : List Raw} {f x : Raw} {e : Proof}

private theorem runs {u v : Flow} (ok : run (.seq u v) [] = some []) :
    run u [] = some [] ∧ run v [] = some [] := by
  obtain ⟨s,l,r⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl : s = [] := List.eq_nil_of_length_eq_zero (Levels.length_run l)
  exact ⟨l,r⟩

private theorem expose (graph : readGraph h dag = some g) (read : IndexEvents.Reads g [] k e)
    (checked : Index.check Γ t e) (fits : e.fits 0) (used : run (e.flow (Index.signature Γ)) [] = some [])
    (exp : g.expand n k = some f) (hit : (spine f).1 = .atom (objectKey slot)) :
    Spine g Γ slot (spine f).2 t := by
  induction n generalizing k e t f with
  | zero => contradiction
  | succ n ih =>
    rw [Graph.expand] at exp
    cases src : g.code k with
    | none =>
      rw [src] at exp
      have impossible := CaseFlow.head_ref hit
      cases idx : g.index k with
      | some z => rw [idx] at exp; cases exp; exact (ix_not_object z slot _ impossible).elim
      | none =>
        rw [idx] at exp
        obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp exp
        exact (z.not_object slot _ impossible).elim
    | some node =>
      cases node with
      | global s =>
        simp [src] at exp
        subst f
        simp [spine,objectKey] at hit
        have eq : s = slot := by omega
        subst s
        cases read
        case natural arg => exact (CaseFlow.no_ix graph src (by simp) arg).elim
        all_goals simp [src] at *
        subst_vars
        exact .start (by simpa [Index.check] using checked)
      | app i j =>
        simp [src,Option.bind_eq_some_iff] at exp
        obtain ⟨f,fn,x,operand,rfl⟩ := exp
        cases read
        case natural arg => exact (CaseFlow.no_ix graph src (by simp) arg).elim
        all_goals simp only [src,Option.some.injEq,CheckEvents.Node.app.injEq,reduceCtorEq] at *
        all_goals simp [Index.check] at checked
        all_goals simp [Proof.fits,Proof.fitsAt,Proof.fitsIn] at fits
        case app sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          have use := runs used
          exact .push (ih sf checked.1 fits.1.2 use.1 fn hit)
            (.app ⟨_,_,_,operand,sx,checked.2,fits.2,use.2⟩ fits.1.1)
        case atNat sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨rfl,tf⟩ := checked
          have use := runs used
          exact .push (ih sf tf fits.1.2 use.1 fn hit)
            (.atNat operand sx fits.1.1 fits.2 use.2)
        case atTy sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨rfl,tf⟩ := checked
          exact .push (ih sf tf fits.2 used fn hit) (.atTy operand sx fits.1.1 fits.1.2)
        case atMotive sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨rfl,tf⟩ := checked
          exact .push (ih sf tf fits.2 used fn hit) (.atMotive operand sx fits.1.1 fits.1.2)
      | var | lam | pair | proj | inj | cases =>
        simp [src,Option.bind_eq_some_iff] at exp
        all_goals grind [spine]

theorem from_graph (graph : readGraph h dag = some g) (read : IndexEvents.Reads g [] k e)
    (checked : Index.check Γ t e) (fits : e.fits 0) (used : run (e.flow (Index.signature Γ)) [] = some [])
    (exp : g.expand n k = some (apps (.atom (objectKey slot)) xs)) :
    Spine g Γ slot xs t := by
  have exposed := expose (slot:=slot) graph read checked fits used exp (by simp [spine_apps,spine])
  simpa [spine_apps,spine] using exposed


theorem Spine.pop (sp : Spine g Γ slot (xs ++ [x]) t) :
    ∃ a, Spine g Γ slot xs a ∧ Edge g Γ a x t := by
  generalize h : xs ++ [x] = ys at sp
  cases sp with
  | start => simp at h
  | push prev last =>
    have eq := List.append_inj_right' h rfl
    have left := List.append_inj_left' h rfl
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl,_⟩ := eq
    subst xs
    exact ⟨_,prev,last⟩

theorem arrow_inj {p q a b u v} (h : arrow p a b = arrow q u v) :
    p = q ∧ a = u ∧ b = v := by
  simp only [arrow] at h
  split at h <;> split at h <;> simp at h
  · have same := congrArg (inst · (.lit 0)) h.2
    simp only [inst_weaken] at same
    exact ⟨h.1,by subst_vars; rfl,same⟩
  · exact h

theorem normal_arrow (q a b) : normal (arrow q a b) = arrow q (normal a) (normal b) := by
  by_cases h : a = .base .nat
  · subst a
    simp [arrow,normal,weaken,normal_ren]
  · rw [arrow,if_neg h,normal]

theorem Spine.normalized (sp : Spine g Γ slot xs t) (init : Γ[slot]? = some (normal a)) :
    normal t = t := by
  induction sp with
  | start head =>
    obtain rfl := Option.some.inj (head.symm.trans init)
    exact normal_idem _
  | push _ edge ih =>
    cases edge with
    | app =>
      rw [normal_arrow] at ih
      exact (arrow_inj ih).2.2
    | _ => exact normal_idem _

private theorem Edge.depth (edge : Edge g Γ a x b) :
    (mixedGrades a).length ≤ (mixedGrades b).length + 1 := by
  cases edge with
  | app => simp [CaseFlow.arrow_grades]
  | atNat | atTy =>
    simp only [mixedGrades,List.length_cons,CaseFlow.norm_grades,inst,Index.map,instTy]
    exact Nat.succ_le_succ (CaseFlow.mixed_prefix ..).length_le
  | atMotive =>
    simp only [mixedGrades,List.length_cons,CaseFlow.norm_grades,instMotive]
    exact Nat.succ_le_succ (CaseFlow.motive_prefix ..).length_le

private theorem Spine.depth (sp : Spine g Γ slot xs t) (init : Γ[slot]? = some a) :
    (mixedGrades a).length ≤ xs.length + (mixedGrades t).length := by
  induction sp with
  | start head => rw [Option.some.inj (head.symm.trans init)]; simp
  | push _ step ih =>
    have more := step.depth
    simp
    omega

structure Closed (r : Ty) : Prop where
  nf : normal r = r
  fixed : ∀ ν τ κ, renAll ν τ κ r = r

private theorem Closed.fit {m u k} (hr : Closed r) (fit : a.fitsIn m u k) :
    (ret n a r).fitsIn m u k := by
  exact transform_fits fit (fun t => ret n t r)
    (fun ν τ κ => by rw [ret_ren,hr.fixed])

private theorem Closed.arr (hr : Closed r) (q a b n) :
    ret (n+1) (arrow q a b) r = arrow q a (ret n b r) := by
  simp only [arrow]
  split
  · simp only [ret,weaken,ren,ret_ren,hr.fixed]
  · rfl

private theorem Closed.nat (hr : Closed r) (le : n ≤ (mixedGrades b).length) (u) :
    normal (inst (ret n b r) u) = ret n (normal (inst b u)) r := by
  have fixed : inst r u = r := (congrArg (inst · u) (hr.fixed Nat.succ id id).symm).trans
    (inst_weaken ..)
  unfold inst Index.map at *
  rw [ret_mixed _ _ le,fixed,ret_normal,hr.nf]

private theorem Closed.ty (hr : Closed r) (le : n ≤ (mixedGrades b).length) (u) :
    normal (instTy (ret n b r) u) = ret n (normal (instTy b u)) r := by
  have fixed : instTy r u = r := (congrArg (instTy · u) (hr.fixed id Nat.succ id).symm).trans
    (instTy_weakenTy ..)
  unfold instTy at *
  rw [ret_mixed _ _ le,fixed,ret_normal,hr.nf]

private theorem Closed.motive (hr : Closed r) (le : n ≤ (mixedGrades b).length) (u) :
    normal (instMotive (ret n b r) u) = ret n (normal (instMotive b u)) r := by
  have fixed : instMotive r u = r := (congrArg (instMotive · u) (hr.fixed id id Nat.succ).symm).trans
    (instMotive_weakenMotive ..)
  unfold instMotive at *
  rw [ret_motives _ le,fixed,ret_normal,hr.nf]


private theorem Edge.replay (edge : Edge g Γ a x b) (hr : Closed r)
    (le : n+1 ≤ (mixedGrades a).length)
    (head : Typed g Γ f (ret (n+1) a r)) :
    Typed g Γ (.app f x) (ret n b r) := by
  obtain ⟨e,src,ok,fit,used⟩ := head
  cases edge with
  | app operand domain =>
    obtain ⟨_,_,u,exp,read,valid,scope,charged⟩ := operand
    rw [hr.arr] at ok
    refine ⟨_,.app src (.source exp read),Bool.and_eq_true_iff.mpr ⟨ok,valid⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨domain,fit⟩,scope⟩,?_⟩
    rw [Proof.flow,run,used]
    exact charged
  | atNat exp ix body scope charged =>
    simp [mixedGrades] at le
    rw [ret,show weaken r = r from hr.fixed ..] at ok
    rw [← hr.nat le]
    refine ⟨_,.atNat src exp ix,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hr.fit body,fit⟩,scope⟩,?_⟩
    rw [Proof.flow,run,used]
    exact charged
  | atTy exp ty body scope =>
    simp [mixedGrades] at le
    rw [ret,show weakenTy r = r from hr.fixed ..] at ok
    rw [← hr.ty le]
    exact ⟨_,.atTy src exp ty,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hr.fit body,scope⟩,fit⟩,used⟩
  | atMotive exp motive body scope =>
    simp [mixedGrades] at le
    rw [ret,show weakenMotive r = r from hr.fixed ..] at ok
    rw [← hr.motive le]
    exact ⟨_,.atMotive src exp motive,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hr.fit body,scope⟩,fit⟩,used⟩

-- Every step consumes one declared field. Specializing the suffix can
-- create further arrows, but only this prefix belongs to the constructor.
theorem Spine.replay (sp : Spine g Γ slot xs t) (init : Γ[slot]? = some c) (hr : Closed r)
    (le : xs.length + n ≤ (mixedGrades c).length)
    (head : Typed g Γ f (ret (xs.length + n) c r)) :
    Typed g Γ (apps f xs) (ret n t r) := by
  induction sp generalizing n with
  | start hit =>
    obtain rfl := Option.some.inj (hit.symm.trans init)
    simpa [apps] using head
  | push prev edge ih =>
    rw [apps,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [List.length_append,List.length_singleton,Nat.add_right_comm _ 1 n,
      Nat.add_assoc] at head le
    have depth := prev.depth init
    exact edge.replay hr (by omega) (ih le head)

#print axioms from_graph
#print axioms Spine.replay

end No.EventText.MixedReduct
