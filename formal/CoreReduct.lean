import CaseFlow
import Levels

/- In a Core signature a saturated ordinary case consumes just a result
   type, its subject, and the handler tuple. Transfer the typed operand
   spine to the selected handler without re-inferring any operand. -/
namespace No.EventText.CoreReduct
open Core Usage
open Explicit (Raw readTy under typeCount)
open Eliminators (telescope spine apps)
open Quantitative (flow arg)

variable {s : Signature} {g : Graph} {h : Header}

-- A reduct is a term over actual graph subexpressions. Each projection
-- and application is witnessed by the corresponding evidence node.
inductive Represents (s : Signature) (g : Graph) : Raw → Evidence → Prop where
  | source {n i x e} : g.expand n i = some x →
      CheckEvents.Reads (g.statement s) [] i e → Represents s g x e
  | fst {h e b} : Represents s g h e → Represents s g (.proj true h) (.fst b e)
  | snd {h e a} : Represents s g h e → Represents s g (.proj false h) (.snd a e)
  | app {f x e a q u} : Represents s g f e → Represents s g x u →
      Represents s g (.app f x) (.app q a e u)
  | inst {f e n i x b a} : Represents s g f e → g.expand n i = some x →
      (g.statement s).argument [] i = some a →
      Represents s g (.app f x) (.elimTy b a e)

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
private structure Gap (cs ds : Explicit.Ctx) (σ : Nat → Ty) (i : Nat) (p : Ty) : Prop where
  atom : ∀ j, σ (typeCount ds + j) = .atom (typeCount cs + j)
  bound : ∀ j, cs[j]? = some none → ds[j]? = some none →
      σ (typeCount (ds.take j)) = .atom (typeCount (cs.take j))
  result : σ (typeCount (ds.take i)) = p

variable {cs ds : Explicit.Ctx} {σ : Nat → Ty} {i : Nat} {p : Ty}

private theorem Gap.term (a b) (h : Gap cs ds σ i p) :
    Gap (some a :: cs) (some b :: ds) σ (i+1) p := by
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

private theorem Gap.type (h : Gap cs ds σ i p) :
    Gap (under cs) (under ds) (liftTy σ) (i+1) (raiseTy p) := by
  constructor
  · intro j
    rw [ahead,ahead,Nat.add_right_comm _ 1 j,Nat.add_right_comm _ 1 j,liftTy,h.atom]; rfl
  · rintro (_|j) h₁ h₂
    · rfl
    · rw [at_succ,at_succ,liftTy,h.bound]
      · rfl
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

private theorem Gap.same (gap : Gap cs ds σ i p) {a b : Ty} (f : Form)
    (l : read cs f = some a) (r : read ds f = some b) :
    replaceTy σ b = a := by
  induction f generalizing cs ds σ i p a b with
  | atom j => cases l; cases r; exact gap.atom j
  | bound j =>
    obtain ⟨x,rfl⟩ := read_bound l
    obtain ⟨y,rfl⟩ := read_bound r
    exact gap.bound j x y
  | all _ _ ih =>
    obtain ⟨_,x,rfl⟩ := read_all l
    obtain ⟨_,y,rfl⟩ := read_all r
    rw [replaceTy,ih gap.type x y]
  | arr _ _ _ _ ih ik =>
    obtain ⟨_,_,x,z,rfl⟩ := read_arr l
    obtain ⟨_,_,y,w,rfl⟩ := read_arr r
    rw [replaceTy,ih gap x y,ik (gap.term ..) z w]
  | both _ _ ih ik =>
    obtain ⟨_,_,x,z,rfl⟩ := read_both l
    obtain ⟨_,_,y,w,rfl⟩ := read_both r
    rw [replaceTy,ih gap x y,ik gap z w]
  | neg _ ih =>
    obtain ⟨_,x,rfl⟩ := read_neg l
    obtain ⟨_,y,rfl⟩ := read_neg r
    rw [replaceTy,ih gap x y]
  | _ => simp [read,Form.raw] at l

private theorem Gap.branch_eq (gap : Gap cs ds σ i p) {a b : Ty} (f : Form)
    (l : read cs f = some a) (r : read ds (branch i f) = some b) :
    Aligned (telescope f.dataRaw).1.length p a (replaceTy σ b) := by
  induction f generalizing cs ds σ i p a b with
  | all _ _ ih =>
    obtain ⟨_,x,rfl⟩ := read_all l
    simp only [branch] at r
    obtain ⟨_,y,rfl⟩ := read_all r
    exact .all (ih gap.type x y)
  | arr _ _ _ _ _ ih =>
    obtain ⟨_,_,x,z,rfl⟩ := read_arr l
    simp only [branch] at r
    obtain ⟨_,_,y,w,rfl⟩ := read_arr r
    rw [replaceTy,gap.same _ x y]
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

private abbrev charge (s : Signature) := flow (List.replicate s.globals.length .many)

private theorem skip_first (h : Raw) (i n : Nat) :
    CaseFlow.choose h (i+1) (n+1) = CaseFlow.choose (.proj false h) i n := by
  simp only [CaseFlow.choose,CaseFlow.route,Nat.succ_lt_succ_iff,
    List.replicate_succ,List.cons_append,List.foldl_cons]

-- Follow exactly the right-associated projections selected by dispatch.
private theorem select {c cs chosen i whole a h e p}
    (hit : (c::cs : List Form)[i]? = some chosen)
    (tuple : read [some a,none] (tupleForm (branch 1 c) (cs.map (branch 1))) = some whole)
    (evidence : Represents s g h e)
    (typed : check s.globals (inst whole p) e = true) :
    ∃ arm t, read [some a,none] (branch 1 chosen) = some arm ∧
      Represents s g (CaseFlow.choose h i (c::cs).length) t ∧
      check s.globals (inst arm p) t = true ∧ charge s (inst arm p) t = charge s (inst whole p) e := by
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
      exact ⟨l,.fst (inst r p) e,x,.fst evidence,typed,rfl⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at hit
      obtain ⟨arm,t,left,repr,ok,eq⟩ := ih hit y
        (Represents.snd (a:=inst l p) evidence) typed
      rw [List.length_cons,skip_first]
      exact ⟨arm,t,left,repr,ok,eq⟩

-- An application spine takes an initial type and flow to their
-- final values. Instantiations retain their graph argument verbatim.
private inductive Applied (s : Signature) (g : Graph) :
    Ty → Flow → List Raw → Ty → Flow → Prop where
  | stop : Applied s g a u [] a u
  | term {x e n i a q b u xs r v} (actual : g.expand n i = some x)
      (source : CheckEvents.Reads (g.statement s) [] i e)
      (typed : check s.globals a e = true)
      (rest : Applied s g b (.seq u (arg q (charge s a e))) xs r v) :
      Applied s g (.arr a b q) u (x::xs) r v
  | instTy {x n i b a u xs r v} (actual : g.expand n i = some x)
      (read : (g.statement s).argument [] i = some a)
      (rest : Applied s g (inst b a) u xs r v) :
      Applied s g (.allTy b) u (x::xs) r v

private theorem Applied.append {xs ys a b c u v w} (left : Applied s g a u xs b v)
    (right : Applied s g b v ys c w) :
    Applied s g a u (xs ++ ys) c w := by
  induction left with
  | stop => exact right
  | term actual src typed _ ih => exact .term actual src typed (ih right)
  | instTy actual read _ ih => exact .instTy actual read (ih right)

private theorem expose {slot k n t x e}
    (source : CheckEvents.Reads (g.statement s) [] k e)
    (ok : check s.globals t e = true)
    (exp : g.expand n k = some x)
    (hit : (spine x).1 = .atom (objectKey slot)) :
    ∃ a, s.globals[slot]? = some a ∧ Applied s g a .skip (spine x).2 t (charge s t e) := by
  induction n generalizing k t x e with
  | zero => contradiction
  | succ n ih =>
    rw [Graph.expand] at exp
    cases src : g.code k with
    | none =>
      cases source <;> simp [Graph.statement,src] at *
    | some node =>
      cases node with
      | global j =>
        simp [src] at exp
        subst x
        simp [spine,objectKey] at hit
        have eq : j = slot := by omega
        subst j
        cases source <;> simp [Graph.statement,src] at *
        subst_vars
        simp [Core.check] at ok
        refine ⟨t,ok,?_⟩
        simp [charge,flow,Quantitative.lookup,(List.getElem?_eq_some_iff.mp ok).choose]
        exact .stop
      | app i j =>
        simp [src,Option.bind_eq_some_iff] at exp
        obtain ⟨f,fn,y,operand,rfl⟩ := exp
        cases source <;>
          simp only [Graph.statement,src,Option.some.injEq,CheckEvents.Node.app.injEq,
            reduceCtorEq] at *
        case app sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          simp [Core.check] at ok
          obtain ⟨a,ha,left⟩ := ih sf ok.1 fn hit
          exact ⟨a,ha,left.append (.term operand sx ok.2 .stop)⟩
        case inst sf sa eq =>
          obtain ⟨rfl,rfl⟩ := eq
          simp [Core.check] at ok
          obtain ⟨rfl,tf⟩ := ok
          obtain ⟨a,ha,left⟩ := ih sf tf fn hit
          exact ⟨a,ha,left.append (.instTy operand sa .stop)⟩
      | var | lam | pair | proj | inj | cases =>
        simp [src,Option.bind_eq_some_iff] at exp
        all_goals grind [spine]

private theorem slot {slot k n t xs e name f}
    (head : core h = some s)
    (decl : h.objects[slot]? = some (name,f))
    (source : CheckEvents.Reads (g.statement s) [] k e)
    (ok : check s.globals t e = true)
    (exp : g.expand n k = some (apps (.atom (objectKey slot)) xs)) :
    ∃ a, read [] f = some a ∧ Applied s g a .skip xs t (charge s t e) := by
  obtain ⟨a,ty,proof⟩ := expose source ok exp (slot:=slot) (by simp [Eliminators.spine_apps,spine])
  exact ⟨a,core_slot head decl ty,by simpa [Eliminators.spine_apps,spine] using proof⟩

-- Replay a constructor's arguments on the selected arm. Its own flow
-- precedes all field uses, while the original constructor charged none.
private theorem Applied.replay {source u xs result v}
    (ok : Applied s g source u xs result v) {b : Ty} {f e} {start : Flow}
    (types : Aligned xs.length p source b)
    (method : Represents s g f e)
    (checked : check s.globals b e = true)
    (prefixFlow : run (charge s b e) = run (.seq start u)) :
    ∃ z, Represents s g (apps f xs) z ∧ check s.globals p z = true ∧
      run (charge s p z) = run (.seq start v) := by
  induction ok generalizing b f e with
  | stop => cases types; exact ⟨e,method,checked,prefixFlow⟩
  | @term x t n i a q c w xs r v raw read typed _ ih =>
    cases types with
    | @arr _ _ _ d _ _ rest =>
      refine ih rest (.app (q:=q) (a:=a) method (.source raw read)) (by simp [check,checked,typed]) ?_
      change run (.seq (charge s (.arr a d q) e) (arg q (charge s a t))) = _
      funext x
      rw [run,prefixFlow]
      simp [run,Option.bind_assoc]
  | @instTy x n i c a w xs r v raw read _ ih =>
    cases types with
    | @all _ _ _ d rest =>
      exact ih (rest.instantiate a) (.inst method raw read) (by simp [check,checked]) prefixFlow

private theorem rotate {x y} (ok : run (.seq x y) [] = some []) :
    run (.seq y x) = run (.seq x y) := by
  apply Footprint.Uses.run_eq _ ((Footprint.exhausts 0 _).mp ok)
  apply (Footprint.exhausts 0 _).mp
  obtain ⟨r,l,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl : r = [] := List.eq_nil_of_length_eq_zero (Levels.length_run l)
  change run (.seq y x) [] = some []
  simp [run,h,l]

private theorem eliminate {a b p x h t u}
    (call : Applied s g (.allTy (.arr a (.arr b (.atom 0)))) .skip [p,x,h] t u) :
    ∃ n i e f, g.expand n i = some x ∧ CheckEvents.Reads (g.statement s) [] i e ∧
      check s.globals (inst a t) e = true ∧ Represents s g h f ∧
      check s.globals (inst b t) f = true ∧
      run u = run (.seq (charge s (inst a t) e) (charge s (inst b t) f)) := by
  cases call with
  | instTy _ _ args =>
    simp only [inst,replaceTy,cons] at args
    cases args with
    | term rx sx tx args =>
      cases args with
      | term rh sh th last =>
        cases last
        refine ⟨_,_,_,_,rx,sx,tx,.source rh sh,th,?_⟩
        funext r; simp [run,arg,inst]

-- No premise about the types of the constructor operands or the handler
-- is supplied. Both come from checking the displayed root application.
theorem preserve {d e rhs}
    (head : core h = some s)
    (mem : d ∈ h.data)
    (source : CheckEvents.Reads (g.statement s) [] g.root e)
    (ok : Quantitative.verify s.globals (List.replicate s.globals.length .many)
      s.target.ty e [] = some [])
    (step : CaseAt h g d rhs) :
    ∃ t, Represents s g rhs t ∧ Quantitative.verify s.globals
      (List.replicate s.globals.length .many) s.target.ty t [] = some [] ∧
      run (flow (List.replicate s.globals.length .many) s.target.ty t) =
        run (flow (List.replicate s.globals.length .many) s.target.ty e) := by
  unfold Quantitative.verify at ok
  split at ok
  case isFalse => contradiction
  rename_i checked
  obtain ⟨_,_,i,name,ty,p,hnd,xs,is,m,root,count,_,_,_,_,hit,decl,len,picked,eq,_⟩ := step
  obtain ⟨T,readT,call⟩ := slot head (h.history.slots _ mem).caseAt source checked.2.2 root
  obtain ⟨c,cs,ctors,caseTy⟩ := d.shape
  rw [caseTy] at readT
  have empty := no_params readT
  rw [empty] at readT
  obtain ⟨a,b,rfl,tuple⟩ := split readT
  have noIs : is = [] := List.eq_nil_of_length_eq_zero (by simpa [empty] using count)
  subst is
  obtain ⟨n,j,x,f,raw,src,subj,body,handler,trace⟩ := eliminate call
  obtain ⟨start,readStart,args⟩ := slot head decl src subj raw
  have atArm : (c::cs)[i]? = some ty := by
    rw [← ctors,List.getElem?_map,hit]
    rfl
  obtain ⟨arm,t,readArm,atTerm,typed,used⟩ := select atArm tuple body handler
  have gap : Gap [] [some a,none] (cons s.target.ty Ty.atom) 1 s.target.ty :=
    ⟨fun j => by simp [typeCount,cons,Nat.add_comm],
      by simp,rfl⟩
  have shape := gap.branch_eq ty readStart readArm
  rw [← len] at shape
  change Aligned xs.length s.target.ty start (inst arm s.target.ty) at shape
  obtain ⟨z,fromGraph,good,runs⟩ := args.replay shape atTerm typed
    (start:=charge s (inst b s.target.ty) f) (by rw [used]; funext r; simp [run])
  have turn := rotate (show run (.seq (charge s (inst a s.target.ty) x)
    (charge s (inst b s.target.ty) f)) [] = some [] by rw [← trace]; exact ok)
  rw [turn,← trace] at runs
  have route : m = CaseFlow.choose hnd i (c::cs).length := by
    simpa [← ctors,DataBlock.family,dataFamily] using CaseFlow.projection picked
  rw [eq,route]
  exact ⟨z,fromGraph,if_pos ⟨checked.1,checked.2.1,good⟩ |>.trans
    ((congrFun runs []).trans ok),runs⟩

#print axioms preserve
end No.EventText.CoreReduct
