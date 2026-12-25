import DemandPath
import CaseResource

/- A saturated Core case consumes just a result type, its subject and
   the handler tuple. Transfer the checked operand spine to the selected
   handler in the scope of the original type and object binders. -/
namespace No.EventText.CoreReduct
open Core Usage
open Kernel (Grade)
open Explicit (Raw readTy under typeCount)
open Eliminators (telescope spine apps)
open Quantitative (flow arg)

variable {s : Signature} {g : Graph} {h : Header}

-- A reduct is a term over actual graph subexpressions. Each projection
-- and application is witnessed by the corresponding evidence node.
inductive At (s : Signature) (g : Graph) : Explicit.Ctx → Raw → Evidence → Prop where
  | source {cs n i x e} : g.expand n i = some x →
      CheckEvents.Reads (g.statement s) cs i e → At s g cs x e
  | lam {a cs t e} : At s g (some a :: cs) t e → At s g cs (.lam t) (.lam e)
  | intro {cs t e} : At s g (under cs) t e → At s g cs (.lam t) (.introTy e)
  | cases {cs s₀ l r e x y a b} : At s g cs s₀ e → At s g cs l x → At s g cs r y →
      At s g cs (.cases s₀ l r) (.cases a b e x y)
  | fst {cs h e b} : At s g cs h e → At s g cs (.proj true h) (.fst b e)
  | snd {cs h e a} : At s g cs h e → At s g cs (.proj false h) (.snd a e)
  | app {cs f x e a q u} : At s g cs f e → At s g cs x u →
      At s g cs (.app f x) (.app q a e u)
  | inst {cs f e n i x b a} : At s g cs f e → g.expand n i = some x →
      (g.statement s).argument cs i = some a →
      At s g cs (.app f x) (.elimTy b a e)

abbrev Represents (s : Signature) (g : Graph) := At s g []

-- After a type application a field that used to be a bound variable
-- may itself be an arrow. Only compare the declared prefix.
private inductive Aligned : Nat → Ty → Ty → Ty → Prop where
  | done : Aligned 0 p c p
  | arr : Aligned n p c d → Aligned (n+1) p (.arr a c q) (.arr a d q)
  | all : Aligned n (raiseTy p) c d → Aligned (n+1) p (.allTy c) (.allTy d)

private theorem Aligned.sub {n p c d} (h : Aligned n p c d) (σ) :
    Aligned n (replaceTy σ p) (replaceTy σ c) (replaceTy σ d) := by
  induction h generalizing σ with
  | done => exact .done
  | arr _ ih => exact .arr (ih σ)
  | all _ ih => exact .all (by simpa [sub_raise] using ih (liftTy σ))

private theorem Aligned.instantiate {n p c d} (h : Aligned n (raiseTy p) c d) (a) :
    Aligned n p (inst c a) (inst d a) := by
  have r := h.sub (cons a Ty.atom)
  rw [← inst,inst_raise] at r
  exact r

-- A handler lives under the result type and the subject, as well as
-- any constructor fields already visited. Substitution erases that gap.
private structure Gap (cs ds : Explicit.Ctx) (τ σ : Nat → Ty) (i : Nat) (p : Ty) : Prop where
  atom : ∀ j, σ (typeCount ds + j) = τ (typeCount cs + j)
  bound : ∀ j, cs[j]? = some none → ds[j]? = some none →
      σ (typeCount (ds.take j)) = τ (typeCount (cs.take j))
  result : σ (typeCount (ds.take i)) = p

variable {cs ds : Explicit.Ctx} {τ σ : Nat → Ty} {i : Nat} {p : Ty}

private theorem Gap.term (a b) (h : Gap cs ds τ σ i p) :
    Gap (some a :: cs) (some b :: ds) τ σ (i+1) p := by
  refine ⟨fun j => h.atom j, ?_, h.result⟩
  rintro (_|j) h₁ h₂
  · simp at h₁
  · exact h.bound j h₁ h₂

private theorem more (cs : Explicit.Ctx) :
    typeCount (cs.map (Option.map raiseTy)) = typeCount cs := by
  have e : (Option.isNone ∘ Option.map raiseTy) = (Option.isNone : Option Ty → Bool) := by
    funext a; cases a <;> rfl
  simp [typeCount,List.countP_map,e]

private theorem ahead (cs : Explicit.Ctx) :
    typeCount (under cs) = typeCount cs + 1 := by
  rw [← more cs]
  simp only [under,typeCount,List.countP_cons_of_pos (show Option.isNone (none : Option Ty) by rfl)]

private theorem at_succ (cs : Explicit.Ctx) (j : Nat) :
    typeCount ((under cs).take (j+1)) = typeCount (cs.take j) + 1 := by
  simp only [under,List.take_succ_cons,← List.map_take]
  exact ahead (cs.take j)

private theorem Gap.type (h : Gap cs ds τ σ i p) :
    Gap (under cs) (under ds) (liftTy τ) (liftTy σ) (i+1) (raiseTy p) := by
  constructor
  · intro j
    rw [ahead,ahead,Nat.add_right_comm _ 1 j,Nat.add_right_comm _ 1 j,liftTy,h.atom,liftTy]
  · rintro (_|j) h₁ h₂
    · rfl
    · rw [at_succ,at_succ,liftTy,h.bound,liftTy]
      · simpa [under] using h₁
      · simpa [under] using h₂
  · rw [at_succ,liftTy,h.result]

private def read (cs : Explicit.Ctx) (f : Form) := f.raw.bind (readTy cs)

private theorem read_all {a b hidden} (h : read cs (.all hidden b) = some a) :
    ∃ t, read (under cs) b = some t ∧ a = .allTy t := by
  simp [read,Form.raw,Option.bind_eq_some_iff] at h
  obtain ⟨_,⟨_,x,rfl⟩,y⟩ := h
  simp [Explicit.readTy,Option.bind_eq_some_iff] at y
  obtain ⟨t,field,rfl⟩ := y
  exact ⟨t,Option.bind_eq_some_iff.mpr ⟨_,x,field⟩,rfl⟩

private theorem read_arr {a b t named q} (h : read cs (.arr named q a b) = some t) :
    ∃ u v, read cs a = some u ∧ read (some u :: cs) b = some v ∧ t = .arr u v q := by
  cases q <;> simp [read,Form.raw,Option.bind_eq_some_iff] at h
  all_goals
    obtain ⟨_,⟨_,x,_,y,rfl⟩,z⟩ := h
    simp [Explicit.readTy,Option.bind_eq_some_iff] at z
    obtain ⟨u,left,v,right,rfl⟩ := z
    exact ⟨u,v,Option.bind_eq_some_iff.mpr ⟨_,x,left⟩,Option.bind_eq_some_iff.mpr ⟨_,y,right⟩,rfl⟩

private theorem read_both {a b t} (h : read cs (.both a b) = some t) :
    ∃ u v, read cs a = some u ∧ read cs b = some v ∧ t = .both u v := by
  simp [read,Form.raw,Option.bind_eq_some_iff] at h
  obtain ⟨_,⟨_,x,_,y,rfl⟩,z⟩ := h
  simp [Explicit.readTy,Option.bind_eq_some_iff] at z
  obtain ⟨u,left,v,right,rfl⟩ := z
  exact ⟨u,v,Option.bind_eq_some_iff.mpr ⟨_,x,left⟩,Option.bind_eq_some_iff.mpr ⟨_,y,right⟩,rfl⟩

private theorem read_bound {t j} (h : read cs (.bound j) = some t) :
    cs[j]? = some none ∧ t = .atom (typeCount (cs.take j)) := by
  simp [read,Form.raw,Explicit.readTy,Option.bind_eq_some_iff,guard] at h
  exact ⟨h.1,h.2.symm⟩

private theorem read_neg {t f} (h : read cs (.neg f) = some t) :
    ∃ u, read cs f = some u ∧ t = .neg u := by
  simp [read,Form.raw,Option.bind_eq_some_iff] at h
  obtain ⟨_,⟨_,x,rfl⟩,y⟩ := h
  simp [Explicit.readTy,Option.bind_eq_some_iff] at y
  obtain ⟨t,field,rfl⟩ := y
  exact ⟨t,Option.bind_eq_some_iff.mpr ⟨_,x,field⟩,rfl⟩

private theorem Gap.same (gap : Gap cs ds τ σ i p) {a b : Ty} (f : Form)
    (l : read cs f = some a) (r : read ds f = some b) :
    replaceTy σ b = replaceTy τ a := by
  induction f generalizing cs ds τ σ i p a b with
  | atom j => cases l; cases r; exact gap.atom j
  | bound j =>
    obtain ⟨x,rfl⟩ := read_bound l
    obtain ⟨y,rfl⟩ := read_bound r
    exact gap.bound j x y
  | all _ _ ih =>
    obtain ⟨_,x,rfl⟩ := read_all l
    obtain ⟨_,y,rfl⟩ := read_all r
    rw [replaceTy,replaceTy,ih gap.type x y]
  | arr _ _ _ _ ih ik =>
    obtain ⟨_,_,x,z,rfl⟩ := read_arr l
    obtain ⟨_,_,y,w,rfl⟩ := read_arr r
    rw [replaceTy,replaceTy,ih gap x y,ik (gap.term ..) z w]
  | both _ _ ih ik =>
    obtain ⟨_,_,x,z,rfl⟩ := read_both l
    obtain ⟨_,_,y,w,rfl⟩ := read_both r
    rw [replaceTy,replaceTy,ih gap x y,ik gap z w]
  | neg _ ih =>
    obtain ⟨_,x,rfl⟩ := read_neg l
    obtain ⟨_,y,rfl⟩ := read_neg r
    rw [replaceTy,replaceTy,ih gap x y]
  | _ => simp [read,Form.raw] at l

private theorem Gap.branch_eq (gap : Gap cs ds τ σ i p) {a b : Ty} (f : Form)
    (l : read cs f = some a) (r : read ds (branch i f) = some b) :
    Aligned (telescope f.dataRaw).1.length p (replaceTy τ a) (replaceTy σ b) := by
  induction f generalizing cs ds τ σ i p a b with
  | all _ _ ih =>
    obtain ⟨_,x,rfl⟩ := read_all l
    simp only [branch] at r
    obtain ⟨_,y,rfl⟩ := read_all r
    exact .all (ih gap.type x y)
  | arr _ _ _ _ _ ih =>
    obtain ⟨_,_,x,z,rfl⟩ := read_arr l
    simp only [branch] at r
    obtain ⟨_,_,y,w,rfl⟩ := read_arr r
    rw [replaceTy,replaceTy,gap.same _ x y]
    exact .arr (ih (gap.term ..) z w)
  | atom j =>
    simp only [branch] at r
    obtain ⟨_,rfl⟩ := read_bound r
    rw [replaceTy,gap.result]
    cases j <;> exact .done
  | bound | both | neg =>
    simp only [branch] at r
    obtain ⟨_,rfl⟩ := read_bound r
    rw [replaceTy,gap.result]
    exact .done
  | _ => simp [read,Form.raw] at l

-- Indexed declarations cannot be read as Core types. Even if all
-- parameters are types, a nonempty spine would contain a family head.
private theorem subject_missing (f : Form) (params : List Parameter) (h : f.raw = none) :
    (subject f params).raw = none := by
  induction params generalizing f with
  | nil => exact h
  | cons x _ ih => cases x <;> exact ih _ rfl

private theorem no_params {f ps c cs t}
    (ok : read [] (caseForm f ps c cs) = some t) : ps = [] := by
  have base : ∀ a : Form, a.raw = none → ∀ xs, (implicitParams xs a).raw = none := by
    intro a raw xs
    induction xs with
    | nil => exact raw
    | cons x xs ih => cases x <;> simp [implicitParams, Form.raw, ih]
  cases ps with
  | nil => rfl
  | cons x xs =>
    have miss : (subject f (x::xs)).raw = none := by
      cases x <;> exact subject_missing _ xs rfl
    unfold caseForm at ok
    obtain ⟨_,r,_⟩ := read_all ok
    have absent : ∀ b, (Form.arr true .one (subject f (x::xs)) b).raw = none :=
      fun b => by simp [Form.raw,miss]
    simp [read,base _ (absent _)] at r

private theorem split {f c cs t} (ok : read [] (caseForm f [] c cs) = some t) :
    ∃ a b, t = .allTy (.arr a (.arr b (.atom 0))) ∧
      read [some a,none] (tupleForm (branch 1 c) (cs.map (branch 1))) = some b := by
  unfold caseForm at ok
  obtain ⟨_,r,rfl⟩ := read_all ok
  simp only [implicitParams] at r
  obtain ⟨a,_,_,w,rfl⟩ := read_arr r
  obtain ⟨b,_,x,v,rfl⟩ := read_arr w
  obtain ⟨_,rfl⟩ := read_bound v
  exact ⟨a,b,rfl,x⟩

-- The reader counts only object binders in evidence indices. Every
-- global keeps its grade, and type binders raise its declared type.
private structure Frame (s : Signature) where
  raw : Explicit.Ctx
  terms : Core.Ctx
  grades : List Grade
  rename : Nat → Ty
  lookup : ∀ i, terms[(raw.filterMap id).length+i]? = s.globals[i]?.map (replaceTy rename)
  free : ∀ i, i < s.globals.length → grades[(raw.filterMap id).length+i]? = some .many

private def Frame.start (s : Signature) : Frame s where
  raw := []
  terms := s.globals
  grades := List.replicate s.globals.length .many
  rename := Ty.atom
  lookup i := by simp [show replaceTy Ty.atom = id from funext sub_identity]
  free i h := by simp [h]

-- Reads tracks the role of a binder. The checked goal supplies its
-- actual type and grade independently of that syntactic annotation.
private def Frame.bind (F : Frame s) (a b : Ty) (q : Grade) : Frame s where
  raw := some a :: F.raw
  terms := b :: F.terms
  grades := q :: F.grades
  rename := F.rename
  lookup i := by simp [Nat.add_right_comm _ 1 i,F.lookup]
  free i h := by simp [Nat.add_right_comm _ 1 i,F.free i h]

private theorem count_under (cs : Explicit.Ctx) :
    ((under cs).filterMap id).length = (cs.filterMap id).length := by
  simp [under,List.filterMap_map]
  induction cs with
  | nil => rfl
  | cons o cs ih => cases o <;> simp_all

private def Frame.gen (F : Frame s) : Frame s where
  raw := under F.raw
  terms := F.terms.map raiseTy
  grades := F.grades
  rename := raiseTy ∘ F.rename
  lookup i := by
    rw [count_under,List.getElem?_map,F.lookup,Option.map_map]
    simp only [Function.comp_def,raiseTy,ren_sub]
  free i h := by rw [count_under,F.free i h]

private theorem inst_lift (b a : Ty) (σ : Nat → Ty) :
    inst (replaceTy (liftTy σ) b) a = replaceTy (cons a σ) b := by
  rw [inst,sub_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact inst_raise (σ i) a

variable {F : Frame s}

private theorem skip_first (h : Raw) (i n : Nat) :
    CaseFlow.choose h (i+1) (n+1) = CaseFlow.choose (.proj false h) i n := by
  simp only [CaseFlow.choose,CaseFlow.route,Nat.succ_lt_succ_iff,
    List.replicate_succ,List.cons_append,List.foldl_cons]

-- Follow exactly the right-associated projections selected by dispatch.
private theorem select {c cs chosen i whole a h e} (σ : Nat → Ty)
    (hit : (c::cs : List Form)[i]? = some chosen)
    (tuple : read [some a,none] (tupleForm (branch 1 c) (cs.map (branch 1))) = some whole)
    (evidence : At s g F.raw h e)
    (typed : check F.terms (replaceTy σ whole) e = true) :
    ∃ arm t, read [some a,none] (branch 1 chosen) = some arm ∧
      At s g F.raw (CaseFlow.choose h i (c::cs).length) t ∧
      check F.terms (replaceTy σ arm) t = true ∧
      flow F.grades (replaceTy σ arm) t = flow F.grades (replaceTy σ whole) e := by
  induction cs generalizing c i h whole e with
  | nil =>
    cases i with
    | zero => cases hit; exact ⟨_,e,tuple,evidence,typed,rfl⟩
    | succ i => simp at hit
  | cons d ds ih =>
    simp only [List.map_cons,tupleForm] at tuple
    obtain ⟨l,r,x,y,rfl⟩ := read_both tuple
    cases i with
    | zero =>
      cases hit
      have front : CaseFlow.choose h 0 (chosen::d::ds).length = .proj true h := by
        simp [CaseFlow.choose,CaseFlow.route]
      rw [front]
      exact ⟨l,.fst (replaceTy σ r) e,x,.fst evidence,typed,rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at hit
      obtain ⟨arm,t,left,repr,ok,eq⟩ := ih hit y
        (At.snd (a:=replaceTy σ l) evidence) typed
      rw [List.length_cons,skip_first]
      exact ⟨arm,t,left,repr,ok,eq⟩

-- An application spine takes an initial type and flow to their
-- final values. Instantiations retain their graph argument verbatim.
private inductive Applied {s : Signature} (F : Frame s) (g : Graph) :
    Ty → Flow → List Raw → Ty → Flow → Prop where
  | stop : Applied F g a u [] a u
  | term {x e n i a q b u xs r v} (actual : g.expand n i = some x)
      (source : CheckEvents.Reads (g.statement s) F.raw i e)
      (typed : check F.terms a e = true)
      (rest : Applied F g b (.seq u (arg q (flow F.grades a e))) xs r v) :
      Applied F g (.arr a b q) u (x::xs) r v
  | instTy {x n i b a u xs r v} (actual : g.expand n i = some x)
      (read : (g.statement s).argument F.raw i = some a)
      (rest : Applied F g (inst b a) u xs r v) :
      Applied F g (.allTy b) u (x::xs) r v

private theorem Applied.append {xs ys a b c u v w} (left : Applied F g a u xs b v)
    (right : Applied F g b v ys c w) :
    Applied F g a u (xs ++ ys) c w := by
  induction left with
  | stop => exact right
  | term actual src typed _ ih => exact .term actual src typed (ih right)
  | instTy actual read _ ih => exact .instTy actual read (ih right)

-- The selected subgraph retains the context and type checked at the
-- subject. Both paths were checked, but only the chosen path remains.
private theorem selected {x y} (pick : Selection x y) {e k target fuel}
    (source : CheckEvents.Reads (g.statement s) F.raw k e)
    (checked : check F.terms target e = true) (expanded : g.expand fuel k = some x) :
    ∃ z i n, g.expand n i = some y ∧ CheckEvents.Reads (g.statement s) F.raw i z ∧
      check F.terms target z = true ∧
      Simulates (flow F.grades target e) (flow F.grades target z) := by
  induction pick generalizing e k target fuel with
  | same => exact ⟨_,_,_,expanded,source,checked,Simulates.refl _⟩
  | left _ _ ih next | right _ _ ih next =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨i,code,operand⟩ := Graph.expand_proj expanded
      cases source <;>
        simp only [Graph.statement,code,Option.some.injEq,CheckEvents.Node.proj.injEq,
          reduceCtorEq,true_and,false_and] at *
      all_goals
        rename_i read eq
        subst_vars
        rw [check] at checked
        obtain ⟨z,j,n,raw,src,ok,used⟩ := ih read checked operand
        cases n with
        | zero => contradiction
        | succ n =>
          obtain ⟨l,r,pair,fst,snd⟩ := Graph.expand_pair raw
          cases src <;>
            simp only [pair,Option.some.injEq,CheckEvents.Node.pair.injEq,reduceCtorEq] at *
          rename_i left right eq
          obtain ⟨rfl,rfl⟩ := eq
          simp [check] at ok
          first
          | obtain ⟨_,_,_,term,fromGraph,good,same⟩ := next left ok.1 fst
            exact ⟨_,_,_,term,fromGraph,good,used.trans (Simulates.trans (Simulates.left _ _) same)⟩
          | obtain ⟨_,_,_,term,fromGraph,good,same⟩ := next right ok.2 snd
            exact ⟨_,_,_,term,fromGraph,good,used.trans (Simulates.trans (Simulates.right _ _) same)⟩

-- Selection may occur at each prefix of the operator. Rebuild the
-- reached application from the actual selected nodes. The Applied
-- witness also lets a constructor transfer its fields to its method.
private theorem expose {slot k n t x e xs}
    (path : HeadPath slot x xs)
    (source : CheckEvents.Reads (g.statement s) F.raw k e)
    (ok : check F.terms t e = true) (exp : g.expand n k = some x) :
    ∃ a z, s.globals[slot]? = some a ∧
      At s g F.raw (apps (.atom (objectKey slot)) xs) z ∧ check F.terms t z = true ∧
      Applied F g (replaceTy F.rename a) .skip xs t (flow F.grades t z) ∧
      Simulates (flow F.grades t e) (flow F.grades t z) := by
  induction path generalizing k n t e with
  | atom pick =>
    obtain ⟨z,j,m,raw,src,typed,used⟩ := selected pick source ok exp
    have start : ∃ a, s.globals[slot]? = some a ∧
        Applied F g (replaceTy F.rename a) .skip [] t (flow F.grades t z) := by
      cases m with
      | zero => contradiction
      | succ m =>
        rw [Graph.expand] at raw
        cases code : g.code j with
        | none => cases src <;> simp [Graph.statement,code] at *
        | some node =>
          cases node <;> simp [code,Option.bind_eq_some_iff,objectKey] at raw
          rename_i i
          have eq : i = slot := by omega
          subst i
          cases src <;> simp [Graph.statement,code] at *
          subst_vars
          simp [Core.check,F.lookup] at typed
          obtain ⟨a,slotAt,rfl⟩ := typed
          refine ⟨a,slotAt,?_⟩
          simp [flow,Quantitative.lookup,F.free _ (List.getElem?_eq_some_iff.mp slotAt).choose]
          exact .stop
    obtain ⟨a,slotAt,proof⟩ := start
    exact ⟨a,z,slotAt,.source raw src,typed,proof,used⟩
  | @app _ f x xs pick prior ih =>
    obtain ⟨_,_,m,raw,src,typed,used⟩ := selected pick source ok exp
    cases m with
    | zero => contradiction
    | succ m =>
      obtain ⟨_,fn,_,link,operand⟩ := (Demand.arg x).expose (prior.refs 0) raw
      rw [show apps (.atom (objectKey slot)) (xs ++ [x]) =
          .app (apps (.atom (objectKey slot)) xs) x by simp [apps,List.foldl_append]]
      cases src <;>
        simp only [Graph.statement,link,Option.some.injEq,CheckEvents.Node.app.injEq,
          reduceCtorEq] at *
      case app sf sx eq =>
        obtain ⟨rfl,rfl⟩ := eq
        simp [Core.check] at typed
        obtain ⟨a,z,ha,rep,checked,left,sim⟩ := ih sf typed.1 fn
        refine ⟨a,_,ha,.app rep (.source operand sx),Bool.and_eq_true_iff.mpr ⟨checked,typed.2⟩,
          left.append (.term operand sx typed.2 .stop),used.trans ?_⟩
        exact sim.after _
      case inst sf sa eq =>
        obtain ⟨rfl,rfl⟩ := eq
        simp [Core.check] at typed
        obtain ⟨rfl,tf⟩ := typed
        obtain ⟨a,z,ha,rep,checked,left,sim⟩ := ih sf tf fn
        exact ⟨a,_,ha,.inst rep operand sa,by simp [check,checked],
          left.append (.instTy operand sa .stop),used.trans sim⟩

-- Replay a constructor's arguments on the selected arm. Its own flow
-- precedes all field uses, while the original constructor charged none.
private theorem Applied.replay {source u xs result v}
    (ok : Applied F g source u xs result v) {b : Ty} {f e} {start : Flow}
    (types : Aligned xs.length p source b)
    (method : At s g F.raw f e)
    (checked : check F.terms b e = true)
    (prefixFlow : run (flow F.grades b e) = run (.seq start u)) :
    ∃ z, At s g F.raw (apps f xs) z ∧ check F.terms p z = true ∧
      run (flow F.grades p z) = run (.seq start v) := by
  induction ok generalizing b f e with
  | stop => cases types; exact ⟨e,method,checked,prefixFlow⟩
  | @term x t n i a q c w xs r v raw read typed _ ih =>
    cases types with
    | @arr _ _ _ d _ _ rest =>
      refine ih rest (.app (q:=q) (a:=a) method (.source raw read)) (by simp [check,checked,typed]) ?_
      change run (.seq (flow F.grades (.arr a d q) e) (arg q (flow F.grades a t))) = _
      funext x
      rw [run,prefixFlow]
      simp [run,Option.bind_assoc]
  | @instTy x n i c a w xs r v raw read _ ih =>
    cases types with
    | @all _ _ _ d rest =>
      exact ih (rest.instantiate a) (.inst method raw read) (by simp [check,checked]) prefixFlow

private theorem eliminate {a b p x h t u}
    (call : Applied F g (replaceTy F.rename (.allTy (.arr a (.arr b (.atom 0))))) .skip [p,x,h] t u) :
    ∃ n i e f, g.expand n i = some x ∧ CheckEvents.Reads (g.statement s) F.raw i e ∧
      check F.terms (replaceTy (cons t F.rename) a) e = true ∧ At s g F.raw h f ∧
      check F.terms (replaceTy (cons t F.rename) b) f = true ∧
      run u = run (.seq (flow F.grades (replaceTy (cons t F.rename) a) e)
        (flow F.grades (replaceTy (cons t F.rename) b) f)) := by
  cases call with
  | instTy _ _ args =>
    rw [inst_lift] at args
    simp only [replaceTy,cons] at args
    cases args with
    | term rx sx tx args =>
      cases args with
      | term rh sh th last =>
        cases last
        refine ⟨_,_,_,_,rx,sx,tx,.source rh sh,th,?_⟩
        funext r; simp [run,arg]

-- A Core type argument can be an explicit variable or a type-only
-- node. Neither can contain the object key of a case in its expansion.
private theorem argument_free {cs n i t a slot}
    (read : (g.statement s).argument cs i = some a) (exp : g.expand n i = some t) :
    Eliminators.Ref.global (objectKey slot) ∉ Eliminators.refs 0 t := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Graph.expand] at exp
    cases src : g.code i with
    | some node =>
      cases node <;> simp [CheckEvents.Statement.argument,Graph.statement,src] at read
      rw [src] at exp
      cases exp
      simp [Eliminators.refs]
    | none =>
      rw [src] at exp
      cases ix : g.index i with
      | some x =>
        rw [ix] at exp
        cases exp
        exact ix_not_object x slot 0
      | none =>
        rw [ix] at exp
        obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp exp
        exact f.not_object slot 0

-- Both the reached call and the method are checked in the surrounding
-- eliminations. Each untouched operand keeps its original evidence.
private def Moves (F : Frame s) (g : Graph) (x y : Raw) : Prop :=
  ∀ {e k target fuel}, CheckEvents.Reads (g.statement s) F.raw k e →
    check F.terms target e = true → g.expand fuel k = some x →
    ∃ out, At s g F.raw y out ∧ check F.terms target out = true ∧
      Simulates (flow F.grades target e) (flow F.grades target out)

-- When descending into a subject the function may itself have been
-- selected through a chain of pairs. Its charge precedes the operand.
private theorem Moves.subject {key f f' x y} (fn : Moves F g f f') (arg : Moves F g x y)
    (hit : Eliminators.Ref.global (objectKey key) ∈ Eliminators.refs 0 x) :
    Moves F g (.app f x) (.app f' y) := by
  intro e k target fuel source checked expanded
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    obtain ⟨_,sub,_,code,function⟩ := (Demand.subject f).expose hit expanded
    cases source <;> simp [Graph.statement,code] at *
    case app sf sx eq =>
      obtain ⟨rfl,rfl⟩ := eq
      simp [check] at checked
      obtain ⟨_,left,ok,used⟩ := fn sf checked.1 function
      obtain ⟨_,right,valid,same⟩ := arg sx checked.2 sub
      refine ⟨_,.app left right,Bool.and_eq_true_iff.mpr ⟨ok,valid⟩,?_⟩
      exact Simulates.trans (used.after _) (same.argument _ _)
    case inst _ sa eq =>
      obtain ⟨rfl,rfl⟩ := eq
      exact (argument_free (s:=s) sa sub hit).elim

private theorem Moves.through {key t u raw fs} (step : Moves F g t u)
    (hit : Eliminators.Ref.global (objectKey key) ∈ Eliminators.refs 0 t)
    (path : Demand.Path raw fs t) :
    Moves F g raw (Demand.plug fs u) := by
  induction path with
  | here => exact @step
  | pick sel _ ih =>
    intro e k target fuel source checked expanded
    obtain ⟨_,_,_,raw,src,ok,used⟩ := selected sel source checked expanded
    obtain ⟨_,out,valid,sim⟩ := ih step hit src ok raw
    exact ⟨_,out,valid,used.trans sim⟩
  | subject head tail ih =>
    refine Moves.subject ?_ (ih step hit) (tail.occurs hit)
    intro e k target fuel source checked expanded
    obtain ⟨_,_,_,rep,valid,_,sim⟩ := expose head source checked expanded
    exact ⟨_,rep,valid,sim⟩
  | frame frame tail ih =>
    have ih : Moves F g _ _ := ih step hit
    intro e k target fuel source checked expanded
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨i,sub,src⟩ := frame.expose (tail.occurs hit) expanded
      rw [Demand.plug_cons]
      cases frame with
      | arg x =>
        obtain ⟨j,code,operand⟩ := src
        cases source <;> simp [Graph.statement,code] at *
        case app sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          simp [check] at checked
          obtain ⟨out,rep,ok,same⟩ := ih sf checked.1 sub
          refine ⟨_,.app rep (.source operand sx),Bool.and_eq_true_iff.mpr ⟨ok,checked.2⟩,?_⟩
          exact same.after _
        case inst sf sa eq =>
          obtain ⟨rfl,rfl⟩ := eq
          simp [check] at checked
          obtain ⟨out,rep,ok,same⟩ := ih sf checked.2 sub
          exact ⟨_,.inst rep operand sa,Bool.and_eq_true_iff.mpr ⟨decide_eq_true checked.1,ok⟩,same⟩
      | subject fn =>
        exact Moves.subject (fun read ok exp => ⟨_,.source exp read,ok,Simulates.refl _⟩)
          ih (tail.occurs hit) source checked expanded
      | proj side =>
        simp only [Demand.Source] at src
        cases source <;> simp [Graph.statement,src] at *
        case fst sp eq =>
          obtain ⟨rfl,rfl⟩ := eq
          rw [check] at checked
          obtain ⟨out,rep,ok,same⟩ := ih sp checked sub
          exact ⟨_,.fst rep,ok,same⟩
        case snd sp eq =>
          obtain ⟨rfl,rfl⟩ := eq
          rw [check] at checked
          obtain ⟨out,rep,ok,same⟩ := ih sp checked sub
          exact ⟨_,.snd rep,ok,same⟩
      | cases l r =>
        obtain ⟨j,k,code,left,right⟩ := src
        cases source <;> simp [Graph.statement,code] at *
        case cases ss sl sr eq =>
          obtain ⟨rfl,rfl,rfl⟩ := eq
          simp [check] at checked
          obtain ⟨out,rep,ok,same⟩ := ih ss checked.1.1 sub
          refine ⟨_,.cases rep (.source left sl) (.source right sr),
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok,checked.1.2⟩,checked.2⟩,?_⟩
          exact same.after _

-- The final two arguments are the subject and the handlers. A selector
-- may expose the original constructor node before the case contracts.
private theorem body {d lhs rhs}
    (head : core h = some s) (mem : d ∈ h.data) (done : CaseVisit d.fire lhs rhs) :
    Moves F g lhs rhs := by
  obtain ⟨i,name,ty,p,hnd,xs,is,x,path,pick,count,hit,len,route⟩ :=
    CaseVisit.shape (d:=d) (m:=.simple) (slot:=d.caseSlot) done
  rcases route with rfl|rfl
  · have sel : Moves F g x (apps (.atom (objectKey (d.first+i))) xs) := by
      intro e k target fuel source checked expanded
      obtain ⟨_,_,_,raw,src,ok,used⟩ := selected pick source checked expanded
      exact ⟨_,.source raw src,ok,used⟩
    have key := pick.refs 0 (CaseFlow.head_ref (slot:=d.first+i)
      (by simp [Eliminators.spine_apps,spine]) 0)
    have lift : Moves F g _ _ := sel.through key path.subject
    simp [apps,List.foldl_append,Demand.plug,Demand.fill] at lift ⊢
    exact @lift
  intro e k target fuel source checked expanded
  obtain ⟨_,_,decl,_,_,call,before⟩ := expose path source checked expanded
  have readT := core_slot head (h.history.slots _ mem).caseAt decl
  obtain ⟨c,cs,ctors,caseTy⟩ := d.shape
  rw [caseTy] at readT
  have empty := no_params readT
  rw [empty] at readT
  obtain ⟨a,b,rfl,tuple⟩ := split readT
  have noIs : is = [] := List.eq_nil_of_length_eq_zero (by simpa [empty] using count)
  subst is
  obtain ⟨n,j,v,f,raw,src,subj,handlerTerm,handler,trace⟩ := eliminate call
  obtain ⟨_,_,_,con,reads,ok,sim⟩ := selected pick src subj raw
  obtain ⟨_,_,ctor,_,_,args,after⟩ := expose (HeadPath.plain _ _) reads ok con
  have readStart := core_slot head ((h.history.slots _ mem).ctorAt hit) ctor
  have atArm : (c::cs)[i]? = some ty := by
    rw [← ctors,List.getElem?_map,hit]
    rfl
  obtain ⟨arm,t,readArm,atTerm,typed,used⟩ :=
    select (cons target F.rename) atArm tuple handlerTerm handler
  have gap : Gap [] [some a,none] F.rename (cons target F.rename) 1 target :=
    ⟨fun j => by simp [typeCount,cons,Nat.add_comm],
      by simp,rfl⟩
  have shape := gap.branch_eq ty readStart readArm
  rw [← len] at shape
  obtain ⟨z,fromGraph,good,runs⟩ := args.replay shape atTerm typed
    (start:=flow F.grades (replaceTy (cons target F.rename) b) f) (by rw [used]; funext r; simp [run])
  rw [Eliminators.commute] at runs
  have size : d.ctors.length = (c::cs).length := by rw [← ctors,List.length_map]
  simp only [size,Eliminators.arguments,Eliminators.simple_children,List.map_nil,List.append_nil]
  refine ⟨z,fromGraph,good,before.trans ?_⟩
  exact Simulates.trans (Simulates.of_eq trace.symm)
    (Simulates.trans (Simulates.after (sim.trans after) _) (Simulates.of_eq runs))

private theorem lift_step {d e k target fuel n raw t u fs}
    (head : core h = some s)
    (mem : d ∈ h.data)
    (source : CheckEvents.Reads (g.statement s) F.raw k e)
    (checked : check F.terms target e = true)
    (expanded : g.expand fuel k = some (closeLams n raw))
    (path : Demand.Path raw fs t)
    (done : CaseVisit d.fire t u) :
    ∃ out, At s g F.raw (closeLams n (Demand.plug fs u)) out ∧ check F.terms target out = true ∧
      Simulates (flow F.grades target e) (flow F.grades target out) := by
  induction n generalizing k e target fuel F with
  | zero =>
    have hit := CaseVisit.occurs (s:=d.family) (m:=.simple) (slot:=d.caseSlot) done [] 0
    exact Moves.through (body head mem done) hit path source checked expanded
  | succ n ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨i,code,sub⟩ := Graph.expand_lam expanded
      cases source <;> simp [Graph.statement,code] at *
      case lam src eq =>
        subst_vars
        cases target <;> simp [check] at checked
        rename_i a b q
        obtain ⟨out,r,ok,used⟩ := ih (F:=F.bind _ a q) src checked sub
        refine ⟨.lam out,.lam r,ok,?_⟩
        simp only [Frame.bind] at used
        exact used.scope q
      case intro src eq =>
        subst_vars
        cases target <;> simp [check] at checked
        obtain ⟨out,r,ok,used⟩ := ih (F:=F.gen) src checked sub
        exact ⟨.introTy out,.intro r,ok,used⟩

-- The same residual works for every initial budget, even when the
-- method and its operands use different local linear variables.
theorem preserve_under {d e n raw t u fs}
    (head : core h = some s)
    (mem : d ∈ h.data)
    (source : CheckEvents.Reads (g.statement s) [] g.root e)
    (ok : Quantitative.verify s.globals (List.replicate s.globals.length .many)
      s.target.ty e [] = some [])
    (expanded : g.expand 256 g.root = some (closeLams n raw))
    (path : Demand.Path raw fs t)
    (done : CaseVisit d.fire t u) :
    ∃ out, Represents s g (closeLams n (Demand.plug fs u)) out ∧ Quantitative.verify s.globals
      (List.replicate s.globals.length .many) s.target.ty out [] = some [] ∧
      run (flow (List.replicate s.globals.length .many) s.target.ty out) =
        run (flow (List.replicate s.globals.length .many) s.target.ty e) := by
  unfold Quantitative.verify at ok
  split at ok
  case isFalse => contradiction
  rename_i checked
  obtain ⟨out,rep,typed,used⟩ := lift_step (F:=Frame.start s) head mem source
    checked.2.2 expanded path done
  have used := used.run_eq ok
  exact ⟨out,rep,if_pos ⟨checked.1,checked.2.1,typed⟩ |>.trans
    ((congrFun used []).trans ok),used⟩

#print axioms preserve_under
end No.EventText.CoreReduct
