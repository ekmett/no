import DataStep
import EventUsage

/- Match the flow of a checked term against the actual constructor and
   case applications at the graph root. Products introduced by specializing
   a type variable can only extend the declared grade prefix. -/
namespace No.EventText.CaseFlow
open Eliminators Usage
open Explicit (Raw)
open Kernel (Grade)
open Quantitative (arg)

def grades (f : Form) := (telescope f.dataRaw).1.map Prod.fst

def coreGrades : Core.Ty → List Grade
  | .arr _ b q => q :: coreGrades b
  | .allTy b => .zero :: coreGrades b
  | _ => []

def mixedGrades : Index.Ty → List Grade
  | .arr q _ b | .pi q b => q :: mixedGrades b
  | .allTy b | .allMotive _ b => .zero :: mixedGrades b
  | _ => []

private theorem core_prefix (b : Core.Ty) (σ : Nat → Core.Ty) :
    coreGrades b <+: coreGrades (Core.replaceTy σ b) := by
  induction b generalizing σ <;>
    simp_all [Core.replaceTy,coreGrades,List.cons_prefix_cons]

theorem ren_grades (b : Index.Ty) (ν τ κ) :
    mixedGrades (Index.renAll ν τ κ b) = mixedGrades b := by
  cases b <;> simp [Index.renAll,mixedGrades,ren_grades]
termination_by structural b

theorem arrow_grades (q a b) :
    mixedGrades (Index.arrow q a b) = q :: mixedGrades b := by
  unfold Index.arrow
  split <;> simp [mixedGrades,Index.weaken,Index.ren,ren_grades]

theorem norm_grades (b : Index.Ty) :
    mixedGrades (Index.normal b) = mixedGrades b := by
  cases b <;> simp [Index.normal,mixedGrades,arrow_grades,norm_grades]
termination_by structural b

theorem mixed_prefix (b : Index.Ty) (σ τ) :
    mixedGrades b <+: mixedGrades (Index.mixed σ τ b) := by
  cases b <;> simp [Index.mixed,mixedGrades,List.cons_prefix_cons,mixed_prefix]
termination_by structural b

theorem motive_prefix (b : Index.Ty) (π) :
    mixedGrades b <+: mixedGrades (Index.motives π b) := by
  cases b <;> simp [Index.motives,mixedGrades,List.cons_prefix_cons,motive_prefix]
termination_by structural b

private theorem core_grades {args t} (f : Form) (ok : f.raw.bind (Explicit.readTy args) = some t) :
    grades f = coreGrades t := by
  obtain ⟨raw,hr,ht⟩ := Option.bind_eq_some_iff.mp ok
  clear ok
  induction f generalizing args t raw with
  | atom i => cases hr; cases ht; cases i <;> rfl
  | bound i =>
    cases hr
    simp [Explicit.readTy,guard,Option.bind_eq_some_iff] at ht
    obtain ⟨_,rfl⟩ := ht
    rfl
  | all _ b ih =>
    simp [Form.raw,Option.bind_eq_some_iff] at hr
    obtain ⟨_,left,rfl⟩ := hr
    simp [Explicit.readTy,Option.bind_eq_some_iff] at ht
    obtain ⟨_,right,rfl⟩ := ht
    exact congrArg (Grade.zero :: ·) (ih _ left right)
  | arr _ q a b _ ih =>
    cases q <;> simp [Form.raw,Option.bind_eq_some_iff] at hr
    all_goals
      obtain ⟨_,_,_,left,rfl⟩ := hr
      simp [Explicit.readTy,Option.bind_eq_some_iff] at ht
      obtain ⟨_,_,_,right,rfl⟩ := ht
      exact congrArg (_ :: ·) (ih _ left right)
  | both =>
    simp [Form.raw,Option.bind_eq_some_iff] at hr
    obtain ⟨_,_,_,_,rfl⟩ := hr
    simp [Explicit.readTy,Option.bind_eq_some_iff] at ht
    obtain ⟨_,_,_,_,rfl⟩ := ht
    rfl
  | neg =>
    simp [Form.raw,Option.bind_eq_some_iff] at hr
    obtain ⟨_,_,rfl⟩ := hr
    simp [Explicit.readTy,Option.bind_eq_some_iff] at ht
    obtain ⟨_,_,rfl⟩ := ht
    rfl
  | _ => simp [Form.raw] at hr

theorem ix_grades {ks t xs} (f : Form)
    (ok : IndexEvents.resolve ks f xs = some t) :
    grades f = mixedGrades t ∧ (xs ≠ .nil → mixedGrades t = []) := by
  induction f generalizing ks xs t with
  | head p => cases ok; exact ⟨rfl,fun _ => rfl⟩
  | natArg f _ ih =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    have empty := (ih rest).2 (by simp)
    exact ⟨empty.symm,fun _ => empty⟩
  | tyArg f _ ih _ =>
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    have empty := (ih rest).2 (by simp)
    exact ⟨empty.symm,fun _ => empty⟩
  | atom i =>
    cases xs <;> simp [IndexEvents.resolve] at ok
    subst t
    cases i <;> exact ⟨rfl,by simp⟩
  | all _ b ih | implicitNat b ih | allMotive _ _ b ih =>
    cases xs <;> simp [IndexEvents.resolve,Option.bind_eq_some_iff] at ok
    all_goals
      obtain ⟨_,body,rfl⟩ := ok
      exact ⟨congrArg (Grade.zero :: ·) (ih body).1,by simp⟩
  | arr _ q a b _ ih =>
    cases xs with
    | nil =>
      by_cases h : a = .atom 0
      · simp [IndexEvents.resolve,h,Option.bind_eq_some_iff] at ok
        obtain ⟨_,body,rfl⟩ := ok
        exact ⟨congrArg (q :: ·) (ih body).1,by simp⟩
      · simp [IndexEvents.resolve,guard,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,_,_,body,rfl⟩ := ok
        exact ⟨congrArg (q :: ·) (ih body).1,by simp⟩
    | _ => simp [IndexEvents.resolve] at ok
  | motive i args =>
    cases xs <;> simp [IndexEvents.resolve,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,rfl⟩ := ok
    simp [grades,Form.dataRaw,telescope_apps (h:=.var i) rfl,mixedGrades]
  | bound | both | neg =>
    cases xs <;> simp [IndexEvents.resolve,guard,Option.bind_eq_some_iff] at ok
    all_goals grind [grades,Form.dataRaw,telescope,mixedGrades]

-- Both branches of EventProof.interpret supply a typed reading of
-- each operand. Keep its real flow and the grades of its result type.
inductive Reading (h : Header) (g : Graph) (k : Nat) : List Grade → Flow → Prop where
  | core {s t e} (head : core h = some s)
      (read : CheckEvents.Reads (g.statement s) [] k e)
      (typed : Core.check s.globals t e = true) :
      Reading h g k (coreGrades t) (Quantitative.flow (List.replicate s.globals.length .many) t e)
  | mixed {s t e} (head : IndexEvents.model h g = some s)
      (read : IndexEvents.Reads g [] k e)
      (typed : Index.check s.globals t e = true) :
      Reading h g k (mixedGrades t) (e.flow (Index.signature s.globals))

variable {h : Header} {g : Graph} {dag : String} {k i j slot : Nat} {qs : List Grade} {u : Flow}

theorem profile_read {s name form} (ok : IndexEvents.model h g = some s)
    (slotAt : (h.objects ++ h.extra g)[slot]? = some (name,form)) :
    ∃ b, IndexEvents.readTy [] form = some b ∧ s.globals[slot]? = some (Index.normal b) := by
  simp [IndexEvents.model,IndexEvents.profile,Option.bind_eq_some_iff,-List.mapM_append] at ok
  obtain ⟨ts,_,⟨done,_⟩,rfl⟩ := ok
  obtain ⟨_,read,hit⟩ := mapped_slot done slotAt
  exact ⟨_,read,by simp [IndexEvents.Statement.globals,hit]⟩

theorem mixed_read {s name form} (ok : IndexEvents.model h g = some s)
    (slotAt : h.objects[slot]? = some (name,form)) :
    ∃ b, IndexEvents.readTy [] form = some b ∧ s.globals[slot]? = some (Index.normal b) :=
  profile_read ok ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp slotAt).choose).trans slotAt)

theorem mixed_slot {s name form t} (ok : IndexEvents.model h g = some s)
    (slotAt : h.objects[slot]? = some (name,form)) (hit : s.globals[slot]? = some t) :
    grades form = mixedGrades t := by
  obtain ⟨_,read,same⟩ := mixed_read ok slotAt
  rw [Option.some.inj (hit.symm.trans same),norm_grades]
  simp [IndexEvents.readTy,guard,Option.bind_eq_some_iff] at read
  exact (ix_grades _ read.2.1).1

theorem lookup {ts : List Index.Ty} {a} (hit : ts[slot]? = some a) (n := 0) :
    Index.use .proof (Index.signature ts) slot n = .skip := by
  induction ts generalizing slot with
  | nil => simp at hit
  | cons t ts ih =>
    cases slot with
    | zero => rfl
    | succ i => simpa [Index.signature,Index.use] using ih (slot:=i) hit

theorem no_ix {ks x n} (graph : readGraph h dag = some g)
    (hit : g.code k = some n) (bad : ∀ i, n ≠ .var i)
    (arg : IndexEvents.argument g ks k = some x) : False := by
  obtain ⟨_,ix,_⟩ := Option.bind_eq_some_iff.mp arg
  obtain ⟨i,eq⟩ := index_code graph ix hit
  exact bad i eq

private theorem Reading.global {name form}
    (ok : Reading h g k qs u) (graph : readGraph h dag = some g)
    (src : g.code k = some (.global slot)) (atSlot : h.objects[slot]? = some (name,form)) :
    qs = grades form ∧ u = .skip := by
  cases ok with
  | core head read typed =>
    cases read <;> simp [Graph.statement,src] at *
    subst_vars
    simp [Core.check] at typed
    exact ⟨(core_grades _ (core_slot head atSlot typed)).symm,by
      simp [Quantitative.flow,Quantitative.lookup,
        (List.getElem?_eq_some_iff.mp typed).choose]⟩
  | mixed head read typed =>
    cases read
    case natural arg => exact (no_ix graph src (by simp) arg).elim
    all_goals simp [src] at *
    subst_vars
    simp [Index.check] at typed
    exact ⟨(mixed_slot head atSlot typed).symm,lookup typed⟩

-- Type and motive applications have no value flow. A natural argument
-- still has a real index flow, including when its grade is zero.
inductive Operand (h : Header) (g : Graph) (k : Nat) : Grade → Flow → Bool → Prop where
  | term {q qs u} : Reading h g k qs u → Operand h g k q u true
  | coreTy {s a} : core h = some s → (g.statement s).argument [] k = some a →
      Operand h g k .zero .skip false
  | ty {a} : IndexEvents.typeArg g [] k = some a → Operand h g k .zero .skip false
  | motive {j i p arity} : g.code j = some (.app i k) →
      IndexEvents.motiveArg g [] i k arity = some p → Operand h g k .zero .skip false

-- The last bit of Operand records whether this application inserts
-- a sequence node. Only type and motive specializations omit it.
private theorem Reading.app (ok : Reading h g k qs u)
    (graph : readGraph h dag = some g) (src : g.code k = some (.app i j)) :
    ∃ q pre f x present, Reading h g i pre f ∧ (pre <+: q :: qs) ∧
      Operand h g j q x present ∧ u = (if present then .seq f (arg q x) else f) := by
  cases ok with
  | core head read typed =>
    cases read <;>
      simp only [Graph.statement,src,Option.some.injEq,CheckEvents.Node.app.injEq,reduceCtorEq] at *
    case app sf sx eq =>
      obtain ⟨rfl,rfl⟩ := eq
      simp [Core.check] at typed
      exact ⟨_,_,_,_,true,.core head sf typed.1,List.prefix_rfl,.term (.core head sx typed.2),rfl⟩
    case inst sf sa eq =>
      obtain ⟨rfl,rfl⟩ := eq
      simp [Core.check] at typed
      obtain ⟨rfl,tf⟩ := typed
      refine ⟨.zero,_,_,_,false,.core head sf tf,List.cons_prefix_cons.mpr ⟨rfl,core_prefix ..⟩,
        .coreTy head sa,rfl⟩
  | mixed head read typed =>
    cases read
    case natural arg => exact (no_ix graph src (by simp) arg).elim
    case atMotive sf sp link =>
      obtain ⟨rfl,rfl⟩ := CheckEvents.Node.app.inj (Option.some.inj (src.symm.trans link))
      simp only [Index.check,Bool.and_eq_true,decide_eq_true_eq] at typed
      obtain ⟨⟨rfl,_⟩,tf⟩ := typed
      refine ⟨.zero,_,_,_,false,.mixed head sf tf,?_,.motive src sp,rfl⟩
      · simp only [mixedGrades,norm_grades,List.cons_prefix_cons,Index.instMotive]
        exact ⟨trivial,motive_prefix ..⟩
    all_goals simp only [src,Option.some.injEq,CheckEvents.Node.app.injEq,reduceCtorEq] at *
    case app sf sx eq =>
      obtain ⟨rfl,rfl⟩ := eq
      simp [Index.check] at typed
      exact ⟨_,_,_,_,true,.mixed head sf typed.1,by rw [arrow_grades]; exact List.prefix_rfl,
        .term (.mixed head sx typed.2),rfl⟩
    case atNat sf sx eq =>
      obtain ⟨rfl,rfl⟩ := eq
      simp [Index.check] at typed
      obtain ⟨rfl,tf⟩ := typed
      refine ⟨_,_,_,_,true,.mixed head sf tf,?_,
        .term (.mixed (t:=.base .nat) head (.natural sx) (by simp [Index.check])),rfl⟩
      simp only [mixedGrades,norm_grades,List.cons_prefix_cons,Index.inst,Index.map]
      exact ⟨trivial,mixed_prefix ..⟩
    case atTy sf sa eq =>
      obtain ⟨rfl,rfl⟩ := eq
      simp [Index.check] at typed
      obtain ⟨rfl,tf⟩ := typed
      refine ⟨.zero,_,_,_,false,.mixed head sf tf,?_,.ty sa,rfl⟩
      · simp only [mixedGrades,norm_grades,List.cons_prefix_cons,Index.instTy]
        exact ⟨trivial,mixed_prefix ..⟩

-- Each field in declaration order refers back to the actual operand
-- node. A classifying read supplies its type and unscaled resource flow.
structure Field (h : Header) (g : Graph) where
  raw : Raw
  grade : Grade
  flow : Flow
  present : Bool
  source : ∃ i n, g.expand n i = some raw ∧ Operand h g i grade flow present

def Field.charge (a : Field h g) := arg a.grade a.flow

def push (u : Flow) (x : Field h g) :=
  if x.present then Flow.seq u x.charge else u

def trace (xs : List (Field h g)) := xs.foldl push .skip

private theorem trace_run (fs : List (Field h g)) :
    run (trace fs) = run (chain (fs.map Field.charge)) := by
  suffices ∀ u, run (fs.foldl push u) = run (.seq u (chain (fs.map Field.charge))) by
    funext e
    rw [trace,this]
    rfl
  induction fs with
  | nil => intro u; funext e; simp [chain,run]
  | cons a fs ih =>
    intro u
    rw [List.foldl_cons,ih]
    funext e
    rcases a with ⟨x,q,r,b,_,_,_,op⟩
    cases op <;> simp [push,Field.charge,chain,run,Option.bind_assoc,arg]

theorem head_ref {t : Raw} (hit : (spine t).1 = .atom (objectKey slot)) (depth : Nat := 0) :
    Ref.global (objectKey slot) ∈ refs depth t := by
  induction t with
  | app f x ih => exact List.mem_append_left _ (ih hit)
  | atom k =>
    simp [spine] at hit
    simp [refs,hit]
  | _ => contradiction

-- An application only consumes the outer product. If a supplied type
-- exposes more products, the declared prefix is still the exact order
-- in which the original operands are charged.
private theorem expose {name t n form} (graph : readGraph h dag = some g)
    (decl : h.objects[slot]? = some (name,form))
    (read : Reading h g k qs u)
    (exp : g.expand n k = some t)
    (hit : (spine t).1 = .atom (objectKey slot)) :
    ∃ fs : List (Field h g), fs.map Field.raw = (spine t).2 ∧
      (grades form <+: fs.map Field.grade ++ qs) ∧
      u = trace fs := by
  induction n generalizing k qs u t with
  | zero => contradiction
  | succ n ih =>
    rw [Graph.expand] at exp
    cases src : g.code k with
    | none =>
      rw [src] at exp
      have impossible := head_ref hit
      cases idx : g.index k with
      | some x => rw [idx] at exp; cases exp; exact (ix_not_object x slot _ impossible).elim
      | none =>
        rw [idx] at exp
        obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp exp
        exact (x.not_object slot _ impossible).elim
    | some node =>
      cases node with
      | global s =>
        simp [src] at exp
        subst t
        simp [spine,objectKey] at hit
        have eq : s = slot := by omega
        subst s
        obtain ⟨rfl,rfl⟩ := read.global graph src decl
        exact ⟨[],rfl,List.prefix_rfl,rfl⟩
      | app i j =>
        simp [src,Option.bind_eq_some_iff] at exp
        obtain ⟨f,fn,x,operand,rfl⟩ := exp
        obtain ⟨q,pre,l,r,b,fr,more,xr,same⟩ := read.app graph src
        obtain ⟨fs,structureOK,before,flow⟩ := ih fr fn hit
        let arg : Field h g := ⟨x,q,r,b,j,n,operand,xr⟩
        refine ⟨fs ++ [arg],by simp [structureOK,arg,spine],?_,?_⟩
        · simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
            List.cons_append,List.nil_append]
          exact before.trans ((List.prefix_append_right_inj _).mpr more)
        · rw [same,flow,trace,trace,List.foldl_append]
          rfl
      | var | lam | pair | proj | inj | cases =>
        simp [src,Option.bind_eq_some_iff] at exp
        all_goals grind [spine]

theorem saturated_flow {name form n xs} (graph : readGraph h dag = some g)
    (decl : h.objects[slot]? = some (name,form)) (read : Reading h g k qs u)
    (exp : g.expand n k = some (apps (.atom (objectKey slot)) xs))
    (arity : xs.length = (telescope form.dataRaw).1.length) :
    ∃ fs : List (Field h g), fs.map Field.raw = xs ∧ fs.map Field.grade = grades form ∧
      u = trace fs := by
  obtain ⟨fs,vals,prefixOK,runs⟩ := expose graph decl read exp (by simp [spine_apps,spine])
  simp [spine_apps,spine] at vals
  have len : (grades form).length = (fs.map Field.grade).length := by
    simp [grades,← arity,← vals]
  rw [List.prefix_iff_eq_take, len,List.take_append_of_le_length (Nat.le_refl _),
      List.take_length] at prefixOK
  exact ⟨fs,vals,prefixOK.symm,runs⟩

-- Relate the actual flow sequence to the constructor's row addresses.
-- Every address used here is in range, so an arbitrary fallback outside
-- the spine can never participate in a reduction.
def fieldFlow (fs : List (Field h g)) (i : Nat) :=
  (fs[i]?.map Field.flow).getD .blocked

private theorem fields {bs : Telescope} {fs : List (Field h g)}
    (aligned : fs.map Field.grade = bs.map Prod.fst) :
    bs.zipIdx.map (original (fieldFlow fs)) = fs.map Field.charge := by
  apply List.map_eq_iff.mpr
  intro i
  have same := congrArg (fun xs => xs[i]?) aligned
  simp only [List.getElem?_map,List.getElem?_zipIdx] at same ⊢
  cases hf : fs[i]? <;> cases hb : bs[i]? <;>
    simp [hf,hb,fieldFlow,Field.charge,original] at same ⊢
  rw [same]

private theorem erase_prefix {fs : List (Field h g)}
    (zero : ∀ a ∈ fs, a.grade = .zero) (ys : List Flow) :
    run (chain (fs.map Field.charge ++ ys)) = run (chain ys) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.forall_mem_cons] at zero
    funext r
    simp [chain,Field.charge,zero.1,arg,run,ih zero.2]

private theorem split_case {d : DataBlock} {subject handler : Raw} {params : List Raw}
    (arity : params.length = 1 + d.family.indices.length)
    (graph : readGraph h dag = some g) (members : d ∈ h.data)
    (read : Reading h g g.root qs u)
    (exp : g.expand 256 g.root =
      some (apps (.atom (objectKey d.caseSlot)) (params ++ [subject,handler]))) :
    ∃ n i pre f a, ∃ (ps : List (Field h g)), g.expand n i = some subject ∧ Reading h g i pre f ∧
      (∃ n j rest, g.expand n j = some handler ∧ Reading h g j rest a) ∧
      ps.map Field.raw = params ∧ (∀ x ∈ ps, x.grade = .zero) ∧
      u = .seq (.seq (trace ps) f) a := by
  have count : (params ++ [subject,handler]).length = (telescope d.caseType.dataRaw).1.length := by
    simp [d.caseProducts,Family.erased,arity]
    omega
  obtain ⟨fs,xs,gs,runs⟩ := saturated_flow graph (h.history.slots _ members).caseAt read exp count
  obtain ⟨prefixes,finals,rfl,args,last⟩ := List.map_eq_append_iff.mp xs
  obtain ⟨p,ps,rfl,l,hps⟩ := List.map_eq_cons_iff.mp last
  obtain ⟨a,rfl,r⟩ := List.map_eq_singleton_iff.mp hps
  simp only [grades,d.caseProducts,List.map_append,List.map_cons,List.map_nil] at gs
  have before := List.append_inj_left' gs (by simp)
  have after := List.append_inj_right' gs (by simp)
  have empty : ∀ x ∈ prefixes, x.grade = .zero := by
    intro x mem
    have hit := List.mem_map_of_mem (f:=Field.grade) mem
    rw [before] at hit
    simp [Family.erased] at hit
    grind
  simp only [List.cons.injEq,and_true] at after
  obtain ⟨i,n,lp,op⟩ := p.source
  obtain ⟨j,m,ra,oa⟩ := a.source
  rw [l] at lp
  rw [r] at ra
  rw [after.1] at op
  rw [after.2] at oa
  have operand {j b w} (x : Operand h g j .one w b) :
      b = true ∧ ∃ qs, Reading h g j qs w := by
    cases x with
    | term rd => exact ⟨rfl,_,rd⟩
  obtain ⟨hp,_,pr⟩ := operand op
  obtain ⟨ha,_,ar⟩ := operand oa
  refine ⟨n,i,_,p.flow,a.flow,prefixes,lp,pr,⟨m,j,_,ra,ar⟩,args,empty,?_⟩
  simp [runs,trace,List.foldl_append,push,hp,ha,Field.charge,after.1,after.2,arg]

theorem root {proof} (graph : readGraph h dag = some g)
    (fromGraph : EventProof.interpret h dag = some proof) (valid : proof.valid) :
    (∃ qs, Reading h g g.root qs proof.flow) ∧ run proof.flow [] = some [] := by
  simp [EventProof.interpret,graph,Option.bind_eq_some_iff] at fromGraph
  obtain ⟨_,_,built⟩ := fromGraph
  split at built
  · simp [Option.bind_eq_some_iff] at built
    obtain ⟨s,model,p,_,rfl⟩ := built
    obtain ⟨read,typed,_,used⟩ := valid
    have eq : s.graph = g := by
      simp [IndexEvents.model,Option.bind_eq_some_iff] at model
      obtain ⟨_,_,_,rfl⟩ := model
      rfl
    rw [eq] at read
    simp only [Index.verify,Bool.and_eq_true] at typed
    exact ⟨⟨_,.mixed model read typed.1.2⟩,used⟩
  · simp [Option.bind_eq_some_iff] at built
    obtain ⟨s,head,p,_,rfl⟩ := built
    obtain ⟨read,verified,_⟩ := valid
    unfold Quantitative.verify at verified
    split at verified
    · rename_i checked
      exact ⟨⟨_,.core head read checked.2.2⟩,verified⟩
    · contradiction

-- Both Rust evaluators skip one tuple component per older constructor.
-- The last constructor receives the remaining tail without projecting.
def route (position count : Nat) :=
  List.replicate position false ++ (if position + 1 < count then [true] else [])

def choose (h : Raw) (position count : Nat) :=
  (route position count).foldl (fun t left => Raw.proj left t) h

theorem projection {h i arms method ty}
    (picked : Eliminators.project h i arms = some (method,ty)) :
    method = choose h i arms.length := by
  induction i generalizing h arms with
  | zero =>
    cases arms with
    | nil => contradiction
    | cons a rest =>
      cases rest <;> simp [Eliminators.project] at picked <;>
        simp [choose,route,← picked.1]
  | succ i ih =>
    cases arms with
    | nil => contradiction
    | cons a rest =>
      rw [ih (h:=.proj false h) (arms:=rest) picked]
      simp [choose,route,List.replicate_succ]

-- The case operator and constructor are header slots. The prefix
-- contains the erased result type and all family indices. Dispatch
-- itself never evaluates the indices or inspects the fields' values.
def dispatch (d : DataBlock) (op arity ctor : Nat) (handlers : Raw)
    (fields : List Raw) : Option Raw := do
  guard (op = d.caseSlot ∧ arity = d.params.length + 1)
  let i := ctor - d.first
  guard (ctor = d.first + i)
  let (_,ty) ← d.ctors[i]?
  guard (fields.length = (telescope ty.dataRaw).1.length)
  return apps (choose handlers i d.ctors.length) fields

-- Retain both the syntactic method selection and the flows just
-- recovered from its operands. The run equation is for arbitrary
-- input budgets. At the root the opening supplies the empty run.
def Reduces (s : Header) (g : Graph) (d : DataBlock) (input : Flow) (rhs : Raw) : Prop :=
  ∃ (i : Nat) (name : String) (ty : Form) (p h method : Raw) (is : List Raw)
      (fs ps : List (Field s g)) (algebra : Flow),
    let c := (objectKey (d.first+i),ty.dataRaw)
    let xs := fs.map Field.raw
    let lhs := apps (.atom (objectKey d.caseSlot))
      ([p] ++ is ++ [apps (.atom c.1) xs,h])
    let before := redexFlow .simple c (fieldFlow fs) algebra
    let after := reductFlow .simple d.family.id c (fieldFlow fs) algebra
    d.ctors[i]? = some (name,ty) ∧ fs.map Field.grade = grades ty ∧
    g.expand 256 g.root = some lhs ∧
    Eliminators.project h i (d.family.ctors.map (arm .simple d.family.id d.family.indices.length))
      = some (method,arm .simple d.family.id d.family.indices.length c) ∧
    rhs = apps method xs ∧
    dispatch d d.caseSlot ([p] ++ is).length (d.first+i) h xs = some rhs ∧
    (∃ n j qs, g.expand n j = some h ∧ Reading s g j qs algebra) ∧
    is.map indexKey = (indicesAt c xs).map indexKey ∧
    ps.map Field.raw = [p] ++ is ∧ (∀ x ∈ ps, x.grade = .zero) ∧
    input = .seq (.seq (trace ps) (trace fs)) algebra ∧
    run input = run before ∧ run before [] = some [] ∧ run before = run after

theorem reduces {d rhs} (graph : readGraph h dag = some g)
    (mem : d ∈ h.data) (read : Reading h g g.root qs u) (used : run u [] = some [])
    (step : CaseAt h g d rhs) : Reduces h g d u rhs := by
  obtain ⟨_,_,i,name,ty,p,handler,xs,is,method,root,count,aligned,_,_,_,slot,decl,len,projected,
      eq,_,_,_,_,preserve⟩ := step
  let c := (objectKey (d.first+i),ty.dataRaw)
  have arity : ([p] ++ is).length = 1 + d.family.indices.length := by
    simp [count,d.indexCount,Nat.add_comm]
  obtain ⟨n,j,pre,f,a,ps,subject,checked,actual,params,erased,combined⟩ :=
    split_case arity graph mem read root
  obtain ⟨fs,rfl,gradesOK,unfolded⟩ := saturated_flow graph decl checked subject len
  have same : run u = run (redexFlow .simple c (fieldFlow fs) a) := by
    have silent := erase_prefix erased []
    rw [List.append_nil] at silent
    rw [combined,unfolded,redexFlow,fields gradesOK]
    funext r
    simp [run,trace_run,silent,chain,arg,handlerGrade]
  rw [same] at used
  refine ⟨i,name,ty,p,handler,method,is,fs,ps,a,slot,gradesOK,root,projected,eq,?_,actual,
    aligned,params,
    erased,by rw [combined,unfolded],same,used,
    ((Footprint.exhausts 0 _).mp used).run_eq
      ((Footprint.exhausts 0 _).mp (preserve _ _ _ _ used))⟩

  have routeOK : method = choose handler i d.ctors.length := by
    simpa [DataBlock.family,dataFamily] using projection projected
  rw [eq,routeOK,arity]
  simp [dispatch,guard,slot,len,d.indexCount,Nat.add_comm 1 d.params.length]

#print axioms projection
#print axioms saturated_flow
#print axioms reduces
end No.EventText.CaseFlow

namespace No.EventText
open Explicit (Raw)

-- A link alone supplies the typed field and handler flows. No row
-- stream, extra operand annotations or resource hypotheses are needed.
theorem linked_case_flow {dag source tape record}
    (ok : EventProof.linkText dag source tape record = true) :
    ∃ s g j, header source = some s ∧ readGraph s dag = some g ∧
      EventProof.interpret s dag = some j ∧ TextRecord.decodePlan tape = some (j.tape dag) ∧
      j.valid ∧ ∀ d ∈ s.data, CaseRoot g d → d ∈ selected s g ∧
        ∃ rhs, g.caseStep d = some rhs ∧ CaseAt s g d rhs ∧ CaseFlow.Reduces s g d j.flow rhs := by
  obtain ⟨s,g,j,src,graph,built,_,decode,valid,step⟩ := linked_step ok
  obtain ⟨⟨_,read⟩,used⟩ := CaseFlow.root graph built valid
  refine ⟨s,g,j,src,graph,built,decode,valid,?_⟩
  intro d mem ready
  obtain ⟨selected,_,rhs,found,atRoot⟩ := step d mem ready
  exact ⟨selected,rhs,found,atRoot,CaseFlow.reduces graph mem read used atRoot⟩

-- The row proof covers both source fragments through the mixed
-- interpreter. No successful annotation or arithmetic link is assumed.
theorem witnessed_case_flow {s dag stmt rows inputs}
    (decoded : IndexEvents.statement s dag = some stmt)
    (accepted : IndexEvents.witness stmt rows = some inputs) :
    ∃ e, IndexEvents.Reads stmt.graph [] stmt.graph.root e ∧
      Index.check stmt.globals stmt.goal e = true ∧
      ∀ d ∈ s.data, CaseRoot stmt.graph d → ∃ rhs,
        stmt.graph.caseStep d = some rhs ∧ CaseAt s stmt.graph d rhs ∧
          CaseFlow.Reduces s stmt.graph d (e.flow (Index.signature stmt.globals)) rhs := by
  obtain ⟨e,read,typed,_,used⟩ := IndexEvents.witness_typed decoded accepted
  obtain ⟨g,graph,model⟩ := Option.bind_eq_some_iff.mp decoded
  have eq : stmt.graph = g := by
    simp [IndexEvents.model,Option.bind_eq_some_iff] at model
    obtain ⟨_,_,_,rfl⟩ := model
    rfl
  subst g
  refine ⟨e,read,typed,?_⟩
  intro d mem ready
  obtain ⟨rhs,found⟩ := ready.progress
  have step := Graph.case_at mem found
  exact ⟨rhs,found,step,CaseFlow.reduces graph mem (.mixed model read typed) used step⟩

def Header.findCase (s : Header) (op : Raw) :=
  s.data.find? fun d => decide (op = .atom (objectKey d.caseSlot))

theorem Header.findCase_eq {s : Header} {d} (mem : d ∈ s.data) :
    s.findCase (.atom (objectKey d.caseSlot)) = some d := by
  have test : (fun a : DataBlock => decide (Raw.atom (objectKey d.caseSlot) =
      .atom (objectKey a.caseSlot))) =
      (fun a => objectKey a.caseSlot == objectKey d.caseSlot) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Raw.atom.injEq,beq_iff_eq]
    exact eq_comm
  rw [findCase,test]
  exact case_entry s.history.order mem

def Header.fireCase (s : Header) (call : Raw) : Option Raw := do
  let d ← s.findCase (Eliminators.spine call).1
  d.fire call

-- Compare a separate graph of the evaluator's *immediate* output under
-- the original header, with no normalization or second set of names.
def observesBy (fire : Header → Raw → Option Raw) (source dag after : String) : Bool :=
  (do
    let s ← header source
    let g ← readGraph s dag
    let r ← readGraph s after
    let t ← r.expand 256 r.root
    let call ← g.expand 256 g.root
    return decide (fire s call = some t)) == some true

def observes := observesBy Header.fireCase

theorem observed_case {source dag after tape record}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observes source dag after = true) :
    ∃ s g j d r rhs, header source = some s ∧ readGraph s dag = some g ∧
      EventProof.interpret s dag = some j ∧ j.valid ∧ d ∈ s.data ∧
      readGraph s after = some r ∧ r.expand 256 r.root = some rhs ∧
      g.caseStep d = some rhs ∧ CaseAt s g d rhs ∧ CaseFlow.Reduces s g d j.flow rhs := by
  obtain ⟨s,g,j,src,graph,built,_,_,valid,_⟩ := linked_step link
  simp [observes,observesBy,Header.fireCase,Header.findCase,src,graph,Option.bind_eq_some_iff] at seen
  obtain ⟨r,afterOK,rhs,actual,_,expanded,d,hit,reduced⟩ := seen
  have mem := List.mem_of_find?_eq_some hit
  have found : g.caseStep d = some rhs := by simp [Graph.caseStep,expanded,reduced]
  obtain ⟨⟨_,read⟩,used⟩ := CaseFlow.root graph built valid
  have step := Graph.case_at mem found
  exact ⟨s,g,j,d,r,rhs,src,graph,built,valid,mem,afterOK,actual,found,step,
    CaseFlow.reduces graph mem read used step⟩

#print axioms observed_case
#print axioms witnessed_case_flow
#print axioms linked_case_flow
end No.EventText
