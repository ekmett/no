import DemandCursor
import DemandSpec

/- A registered operator demands its subject only at saturation.
   Traverse the raw head and graph addresses together. The operand
   address matters when the next operator is itself a projection. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

namespace Operator

def find (s : Header) (g : Graph) (j pos : Nat) : Option Operator := do
  match g.projection j with
  | some p =>
    guard (p.slot = pos ∧ p.mode ∈ indexedModes)
    return .projected j p
  | none =>
    return .simple j (← s.findCase (.atom (objectKey pos)))

theorem found {s g j pos op} (code : Graph.code g j = some (.global pos))
    (ok : find s g j pos = some op) :
    Registered s g op ∧ op.slot = pos := by
  unfold find at ok
  split at ok
  · simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨eq,mode⟩,rfl⟩ := ok
    exact ⟨⟨by rw [eq]; exact code,by assumption,mode⟩,eq⟩
  · simp [Header.findCase,Option.bind_eq_some_iff] at ok
    obtain ⟨d,hit,rfl⟩ := ok
    have slot := List.find?_some hit
    simp [objectKey] at slot
    have eq : d.caseSlot = pos := by omega
    exact ⟨⟨by rw [eq]; exact code,List.mem_of_find?_eq_some hit⟩,eq⟩

end Operator

namespace Demand

private def rebuild (frames : List Frame) := plug (frames.map Frame.forget).reverse

private theorem rebuild_cons (f : Frame) (fs : List Frame) (t : Raw) :
    rebuild (f::fs) t = rebuild fs (f.forget.fill t) := by
  simp [rebuild,plug]

private theorem frames (fs : List Frame) : (fs.map Frame.forget).reverse.all outer := by
  simp only [List.all_reverse,List.all_map,List.all_eq_true]
  intro a _
  cases a <;> rfl

private theorem at_atom (pos : Nat) {fs} (ok : List.all fs outer) :
    Trail pos (plug fs (.atom (objectKey pos))) fs := by
  induction fs with
  | nil => exact .atom .same
  | cons f _ ih =>
    obtain ⟨yes,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact .frame f yes .same (ih tail)

private theorem cursor_ok {g k t fs j pos stack}
    (ok : cursor g k t fs = some (j,pos,stack)) :
    g.code j = some (.global pos) ∧
    Trail pos (rebuild fs t) (stack.map Frame.forget).reverse := by
  induction t generalizing k fs with
  | atom n =>
    simp [cursor,Option.bind_eq_some_iff] at ok
    obtain ⟨node,read,h⟩ := ok
    cases node <;> try contradiction
    simp [guard,Option.bind_eq_some_iff] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨read,at_atom _ (frames _)⟩
  | app f x ih | proj _ f ih | cases f _ _ ih =>
    simp [cursor,Option.bind_eq_some_iff] at ok
    obtain ⟨node,_,h⟩ := ok
    cases node <;> try contradiction
    have step := ih h
    rw [rebuild_cons] at step
    exact step
  | pair l r ih ik =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      cases f with
      | arg | cases => contradiction
      | proj side =>
        obtain ⟨node,_,step⟩ := Option.bind_eq_some_iff.mp ok
        cases node <;> try contradiction
        rw [rebuild_cons]
        cases side
        · obtain ⟨code,tr⟩ := ik step
          exact ⟨code,Trail.insert tr (frames fs) (.right .same .same)⟩
        · obtain ⟨code,tr⟩ := ih step
          exact ⟨code,Trail.insert tr (frames fs) (.left .same .same)⟩
  | _ => simp [cursor] at ok

private structure Site where
  fn : Raw
  subject : Raw
  node : Nat
  handlers : Raw
  outer : List Demand

private def Site.context (c : Site) := c.outer ++ [.arg c.handlers,.subject c.fn]

-- The initial consecutive arguments are the motive and the declared
-- parameters. The next two must be the subject and its handlers.
private def splitCall : Nat → Raw → List Frame → Option Site
  | 0,fn,.arg i x :: .arg _ h :: fs => some ⟨fn,x,i,h,(fs.map Frame.forget).reverse⟩
  | n+1,fn,.arg _ x :: fs => splitCall n (.app fn x) fs
  | _,_,_ => none

private theorem splitCall_ok {n op fs site} (hit : splitCall n op fs = some site) :
    ∃ xs, site.fn = apps op xs ∧ xs.length = n ∧ site.outer.all outer ∧
      (fs.map Frame.forget).reverse =
        site.outer ++ ((xs ++ [site.subject,site.handlers]).map arg).reverse := by
  induction n generalizing op fs with
  | zero =>
    match fs with
    | .arg i x :: .arg j h :: fs =>
      cases hit
      refine ⟨[],rfl,rfl,?_,?_⟩
      · simp only [List.all_reverse,List.all_map,List.all_eq_true]
        intro a _
        cases a <;> rfl
      · simp [Frame.forget]
    | [] | .arg .. :: [] | .arg .. :: .proj .. :: _ | .arg .. :: .cases .. :: _
      | .proj .. :: _ | .cases .. :: _ => contradiction
  | succ n ih =>
    cases fs with
    | nil => contradiction
    | cons a fs =>
      cases a with
      | proj | cases => contradiction
      | arg i x =>
        obtain ⟨xs,fn,len,ok,plugged⟩ := ih hit
        exact ⟨x::xs,fn,by simp [len],ok,by simp [Frame.forget,plugged]⟩


private theorem site_path {g k t j pos fs n c}
    (walk : cursor g k t [] = some (j,pos,fs))
    (atCall : splitCall n (.atom (objectKey pos)) fs = some c) :
    ∃ xs source, c.fn = apps (.atom (objectKey pos)) xs ∧ xs.length = n ∧
      c.outer.all outer ∧ Path t c.outer source ∧
      HeadPath pos source (xs ++ [c.subject,c.handlers]) := by
  obtain ⟨xs,fn,len,straight,site⟩ := splitCall_ok atCall
  have path := (cursor_ok walk).2
  rw [site] at path
  obtain ⟨source,ctx,tr⟩ := path.cut
  exact ⟨xs,source,fn,len,straight,ctx,tr.args⟩

private theorem smaller {g k t j pos fs n c}
    (walk : cursor g k t [] = some (j,pos,fs))
    (atCall : splitCall n (.atom (objectKey pos)) fs = some c) :
    sizeOf c.subject < sizeOf t := by
  obtain ⟨xs,_,_,_,_,path,call⟩ := site_path walk atCall
  rw [show [c.subject,c.handlers] = [c.subject] ++ [c.handlers] from rfl,
    ← List.append_assoc] at call
  obtain ⟨_,last,first⟩ := call.pop
  obtain ⟨_,before,_⟩ := first.pop
  have l := path.size
  have h := last.size
  have b := before.size
  simp at h b
  omega

-- A constructor can also be selected halfway through its application.
-- Reuse the operator cursor and require the residual frames to be
-- arguments only, preserving every supplied operand in source order.
private def arguments? : List Frame → Option (List Raw)
  | [] => some []
  | .arg _ x :: fs => (arguments? fs).map (x :: ·)
  | _ => none

private theorem arguments_iff {fs xs} :
    arguments? fs = some xs ↔ List.map Frame.forget fs = xs.map arg := by
  induction fs generalizing xs with
  | nil => simp [arguments?]
  | cons f fs ih =>
    cases f <;> cases xs <;> simp [arguments?,Frame.forget,ih,Option.map_eq_some_iff]
    exact and_comm

private abbrev View := Option (Nat × Nat × List Frame)

private def atSubject (view : View) : Option (Nat × List Raw) := do
  let (_,slot,frames) ← view
  return (slot,← arguments? frames)

private theorem atSubject_ok {g k t slot xs} (seen : atSubject (cursor g k t []) = some (slot,xs)) :
    HeadPath slot t xs := by
  simp [atSubject,Option.bind_eq_some_iff] at seen
  obtain ⟨_,_,_,walk,args,rfl,rfl⟩ := seen
  have entered := (cursor_ok walk).2
  rw [arguments_iff.mp args] at entered
  exact entered.args

private theorem atSubject_complete {g : Graph} {n k t slot xs}
    (exp : g.expand n k = some t) (ready : HeadPath slot t xs) :
    atSubject (cursor g k t []) = some (slot,xs) := by
  obtain ⟨j,stack,_,shape,head⟩ := cursor_head exp ready
  simp [atSubject,head,arguments_iff.mpr shape]

private def dispatch (fire : Raw → Option Raw) (fn h : Raw) (view : View) :
    Option (Raw × Raw) := do
  let (slot,args) ← atSubject view
  let call := Raw.app (.app fn (apps (.atom (objectKey slot)) args)) h
  return (call,← fire call)

private theorem dispatch_ok {g op fn k x h z}
    (done : dispatch op fn h (cursor g k x []) = some z) :
    ∃ slot xs, HeadPath slot x xs ∧ z.1 = .app (.app fn (apps (.atom (objectKey slot)) xs)) h ∧
      op z.1 = some z.2 := by
  obtain ⟨⟨slot,xs⟩,found,result⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,hit,eq⟩ := Option.bind_eq_some_iff.mp result
  obtain rfl := Option.some.inj eq
  exact ⟨slot,xs,atSubject_ok found,rfl,hit⟩

-- Every recursive call enters a proper subterm of the original
-- expansion. The path needs no independent fuel allowance.
-- Keep the caller's demand frames until the observer runs. A second
-- step can then resume exactly the subject that demanded this call.
structure Focus where
  frames : List Demand
  reached : Raw
  method : Raw

def Focus.wrap (fs : List Demand) (c : Focus) : Focus :=
  { c with frames := fs ++ c.frames }

def Focus.observe (f : Raw → Raw) (c : Focus) :=
  (plug c.frames c.reached,plug c.frames (f c.method))

def Focus.At (s : Header) (g : Graph) (t : Raw) (c : Focus) :=
  ∃ op : Operator, ∃ src,
    op.Registered s g ∧ Route s g c.frames ∧ Path t c.frames src ∧
    op.Exposes src c.reached c.method

theorem Focus.At.fired {s g t c} (h : Focus.At s g t c) (f) :
    FiredAt s g t (plug c.frames c.reached) (plug c.frames (f c.method)) f := by
  obtain ⟨op,src,reg,route,path,redex⟩ := h
  exact ⟨op,_,src,_,_,reg,route,path,rfl,rfl,redex⟩

private def seekAt (s : Header) (g : Graph) (k : Nat) (t : Raw) (view : View)
    (_source : cursor g k t [] = view) : Option Focus :=
  match _walk : view with
  | none => none
  | some (j,pos,fs) =>
    match Operator.find s g j pos with
    | none => none
    | some op =>
      match _site : splitCall (op.owner.params.length+1) (.atom (objectKey pos)) fs with
      | none => none
      | some c =>
        -- The next cursor is also the constructor test. Reuse it
        -- when a nested operator itself demands a subject.
        let next := cursor g c.node c.subject []
        match dispatch op.fire c.fn c.handlers next with
        | some result => some ⟨c.outer,result.1,result.2⟩
        | none => (seekAt s g c.node c.subject next rfl).map (Focus.wrap c.context)
termination_by sizeOf t
decreasing_by exact smaller _source _site

def locate (s : Header) (g : Graph) (k : Nat) (t : Raw) :=
  seekAt s g k t (cursor g k t []) rfl

private theorem seekAt_ok {s g k t view ok u} (seen : seekAt s g k t view ok = some u) :
    Focus.At s g t u := by
  fun_induction seekAt s g k t view ok generalizing u <;> try contradiction
  case case4 k t j pos fs walk op which c site next rhs step _ =>
    obtain ⟨valid,rfl⟩ := Operator.found (cursor_ok walk).1 which
    obtain ⟨xs,source,fn,len,straight,ctx,call⟩ := site_path walk site
    obtain rfl := Option.some.inj seen
    obtain ⟨pos,args,head,reached,selected⟩ := dispatch_ok step
    rw [fn] at reached
    exact ⟨op,source,valid,.direct straight,ctx,
      xs,c.subject,c.handlers,pos,args,call,len,head,reached,Operator.fire_iff.mp selected⟩
  case case5 k t j pos fs walk op which c site next step _ ih =>
    obtain ⟨valid,rfl⟩ := Operator.found (cursor_ok walk).1 which
    obtain ⟨xs,source,fn,len,straight,ctx,call⟩ := site_path walk site
    obtain ⟨inside,hit,rfl⟩ := Option.map_eq_some_iff.mp seen
    obtain ⟨inner,a,reg,path,before,fire⟩ := ih hit
    refine ⟨inner,a,reg,?_,?_,fire⟩
    · rw [Focus.wrap,Site.context,fn]
      exact Route.subject valid len straight path
    · rw [Focus.wrap,Site.context,fn]
      exact (ctx.append call.subject).append before

def seek (observe : Raw → Raw) (s : Header) (g : Graph) (k : Nat) (t : Raw) :=
  (locate s g k t).map (Focus.observe observe)

theorem seek_ok {observe s g k t u} (seen : seek observe s g k t = some u) :
    FiredAt s g t u.1 u.2 observe := by
  obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp seen
  exact (seekAt_ok hit).fired _

private theorem cursor_frame {g k i n t f} (before : Source g n k i f)
    (straight : outer f) :
    ∃ x : Frame, x.forget = f ∧ ∀ acc, cursor g k (f.fill t) acc = cursor g i t (x::acc) := by
  cases f with
  | arg x =>
    obtain ⟨j,code,_⟩ := before
    exact ⟨.arg j x,rfl,by intro acc; simp [fill,cursor,code]⟩
  | subject => contradiction
  | proj side =>
    change g.code _ = _ at before
    exact ⟨.proj side,rfl,by intro acc; simp [fill,cursor,before]⟩
  | cases l r =>
    obtain ⟨_,_,code,_⟩ := before
    exact ⟨.cases l r,rfl,by intro acc; simp [fill,cursor,code]⟩

-- Follow the graph through the residual context and the selections
-- that it crossed. Only the residual eliminations remain on the stack.
private theorem cursor_outer {g : Graph} {n k src fs t key} (path : Path src fs t)
    (straight : List.all fs outer)
    (hit : Ref.global (objectKey key) ∈ refs 0 t)
    (exp : g.expand n k = some src) :
    ∃ i fuel, ∃ stack : List Frame, g.expand fuel i = some t ∧
      stack.map Frame.forget = fs.reverse ∧
      ∀ acc, cursor g k src acc = cursor g i t (stack ++ acc) := by
  induction path generalizing n k with
  | here => exact ⟨k,n,[],exp,rfl,fun _ => rfl⟩
  | pick choose _ ih =>
    obtain ⟨_,_,sub,step⟩ := cursor_select exp choose
    obtain ⟨_,_,_,term,shape,walk⟩ := ih straight hit sub
    exact ⟨_,_,_,term,shape,fun acc => (step acc).trans (walk acc)⟩
  | subject => contradiction
  | frame f rest ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨i,child,source⟩ := expose f (rest.occurs hit) exp
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp straight
      obtain ⟨x,rflx,next⟩ := cursor_frame source head
      obtain ⟨j,fuel,stack,sub,shape,walk⟩ := ih tail hit child
      refine ⟨j,fuel,stack ++ [x],sub,by simp [shape,rflx],?_⟩
      intro acc
      rw [next,walk,List.append_assoc]
      rfl

private theorem splitCall_args {stack : List Frame} {xs : List Raw}
    (shape : stack.map Frame.forget = xs.map arg)
    (op : Raw) (i x j h tail) :
    splitCall xs.length op (stack ++ Frame.arg i x :: Frame.arg j h :: tail) =
      some ⟨apps op xs,x,i,h,(tail.map Frame.forget).reverse⟩ := by
  induction stack generalizing xs op with
  | nil => simp at shape; subst xs; rfl
  | cons f stack ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      cases f <;> simp [Frame.forget] at shape
      obtain ⟨rfl,eq⟩ := shape
      exact ih eq (.app op _)

private theorem cursor_call {g : Graph} {n k slot fs xs x h src call}
    (straight : List.all fs outer)
    (ctx : Path src fs call) (head : HeadPath slot call (xs ++ [x,h]))
    (exp : g.expand n k = some src) :
    ∃ j stack i fuel, g.code j = some (.global slot) ∧
      cursor g k src [] = some (j,slot,stack) ∧
      splitCall xs.length (.atom (objectKey slot)) stack =
        some ⟨apps (.atom (objectKey slot)) xs,x,i,h,fs⟩ ∧
      g.expand fuel i = some x := by
  obtain ⟨_,_,rest,top,beyond,walk⟩ := cursor_outer ctx straight (head.refs 0) exp
  obtain ⟨j,i,fuel,jh,args,found,sub,shape,step⟩ := cursor_args top head
  refine ⟨j,args ++ Frame.arg i x :: Frame.arg jh h :: rest,i,fuel,found,?_,?_,sub⟩
  · rw [walk,List.append_nil,step]
  · rw [splitCall_args shape,beyond,List.reverse_reverse]

private theorem find_at {s g dag j op} (graph : readGraph s dag = some g)
    (reg : Operator.Registered s g op) (code : g.code j = some (.global op.slot)) :
    ∃ other : Operator, Operator.find s g j op.slot = some other ∧
      other.owner = op.owner ∧ other.fire = op.fire := by
  cases op with
  | simple i d =>
    have absent : g.projection j = none := by
      cases choice : g.projection j with
      | none => rfl
      | some p =>
        obtain ⟨same,_,bound,_⟩ := read_projection graph choice
        have eq : d.caseSlot = p.slot := CheckEvents.Node.global.inj (Option.some.inj (code.symm.trans same))
        have inHeader := (List.getElem?_eq_some_iff.mp (s.history.slots d reg.2).caseAt).choose
        omega
    refine ⟨.simple j d,?_,rfl,rfl⟩
    simp [Operator.find,Operator.slot,absent,Header.findCase_eq reg.2]
  | projected i p =>
    obtain ⟨_,hit,mode⟩ := reg
    refine ⟨.projected j p,?_,rfl,rfl⟩
    simp [Operator.find,Operator.slot,read_same_projection graph hit code,mode,guard]

private theorem seek_call {s g dag n k op fs xs x h src call}
    (graph : readGraph s dag = some g) (reg : Operator.Registered s g op)
    (straight : List.all fs outer) (arity : List.length xs = op.owner.params.length + 1)
    (ctx : Path src fs call) (head : HeadPath op.slot call (xs ++ [x,h]))
    (exp : g.expand n k = some src) :
    let fn := apps (.atom (objectKey op.slot)) xs
    ∃ i fuel, g.expand fuel i = some x ∧
      locate s g k src =
        match dispatch op.fire fn h (cursor g i x []) with
        | some result => some ⟨fs,result.1,result.2⟩
        | none =>
          (locate s g i x).map (Focus.wrap (fs ++ [.arg h,.subject fn])) := by
  obtain ⟨j,stack,i,fuel,code,walk,cut,sub⟩ := cursor_call straight ctx head exp
  obtain ⟨_,found,owner,action⟩ := find_at graph reg code
  refine ⟨i,fuel,sub,?_⟩
  dsimp only
  rw [locate,seekAt.eq_def]
  split
  · grind
  · rename_i j' pos next obs _ _ _
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (obs.symm.trans walk))
    simp only [found]
    split
    · grind
    · rename_i c cut'
      obtain rfl := Option.some.inj (cut'.symm.trans (by rwa [owner,← arity]))
      rw [action]
      rfl

private theorem Route.complete {s g dag op fs a middle b n k src} (route : Route s g fs)
    (graph : readGraph s dag = some g)
    (reg : Operator.Registered s g op) (redex : op.Exposes a middle b)
    (origin : Path src fs a) (exp : g.expand n k = some src) :
    locate s g k src = some ⟨fs,middle,b⟩ := by
  induction route generalizing n k src with
  | direct straight =>
    obtain ⟨xs,x,h,slot,fields,path,len,head,rfl,principal⟩ := redex
    obtain ⟨_,_,sub,action⟩ := seek_call graph reg straight len origin path exp
    rw [action]
    simp [dispatch,atSubject_complete sub head,Operator.fire_iff.mpr principal]
  | @subject next xs fs inner h valid len straight path ih =>
    rw [List.append_assoc] at origin
    obtain ⟨_,ctx,inside⟩ := origin.cut
    obtain ⟨x,head,source⟩ := inside.call
    obtain ⟨i,_,sub,action⟩ := seek_call graph valid straight len ctx head exp
    have miss (fn h) : dispatch next.fire fn h (cursor g i x []) = none := by
      cases fired : dispatch next.fire fn h (cursor g i x []) with
      | none => rfl
      | some result =>
        obtain ⟨_,_,selected,reached,step⟩ := dispatch_ok fired
        rw [reached,path.waits graph reg redex source valid selected] at step
        contradiction
    rw [action,miss]
    simp only [ih source sub]
    rfl

theorem seek_iff {observe s g dag k t middle u n} (graph : readGraph s dag = some g)
    (exp : g.expand n k = some t) :
    seek observe s g k t = some (middle,u) ↔ FiredAt s g t middle u observe := by
  refine ⟨fun hit => seek_ok hit,?_⟩
  rintro ⟨op,fs,a,m,b,reg,route,origin,rfl,rfl,redex⟩
  rw [seek,route.complete graph reg redex origin exp]; rfl

end Demand

private def Graph.enter (g : Graph) (s : Header) (k : Nat) : Raw → Option (Nat × Demand.Focus)
  | .lam body => do
    let .lam i ← g.code k | failure
    let (n,c) ← g.enter s i body
    return (n+1,c)
  | t => (Demand.locate s g k t).map (0,·)

private theorem Graph.enter_some {g s k x n c} (hit : Graph.enter g s k x = some (n,c)) :
    ∃ t, x = closeLams n t ∧ Demand.Focus.At s g t c := by
  fun_induction Graph.enter g s k x generalizing n with
  | case1 k body ih =>
    obtain ⟨node,_,more⟩ := Option.bind_eq_some_iff.mp hit
    cases node <;> try contradiction
    obtain ⟨⟨m,u⟩,found,result⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
    obtain ⟨t,rfl,step⟩ := ih _ found
    exact ⟨t,rfl,step⟩
  | case2 =>
    obtain ⟨_,found,result⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj result
    exact ⟨_,rfl,Demand.seekAt_ok found⟩

def Graph.focus (g : Graph) (s : Header) : Option (Nat × Demand.Focus) :=
  (g.expand 256 g.root).bind (g.enter s g.root)

private theorem Graph.enter_complete {s g dag n x c fuel k}
    (graph : readGraph s dag = some g) (step : Demand.Focus.At s g x c)
    (exp : g.expand fuel k = some (closeLams n x)) :
    g.enter s k (closeLams n x) = some (n,c) := by
  induction n generalizing k fuel with
  | zero =>
    rw [closeLams,Graph.enter.eq_2 _ _ _ x (step.fired id).not_lam]
    obtain ⟨op,src,reg,route,path,redex⟩ := step
    rw [route.complete graph reg redex path exp]
    rfl
  | succ n ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨i,code,inner⟩ := Graph.expand_lam exp
      simp [closeLams,enter,code,ih inner]

theorem Graph.focus_some {s g n c} (hit : Graph.focus g s = some (n,c)) :
    ∃ t, g.expand 256 g.root = some (closeLams n t) ∧ Demand.Focus.At s g t c := by
  obtain ⟨_,input,entered⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,rfl,step⟩ := Graph.enter_some entered
  exact ⟨_,input,step⟩

theorem Graph.focus_iff {s g dag n c} (graph : readGraph s dag = some g) :
    g.focus s = some (n,c) ↔
      ∃ t, g.expand 256 g.root = some (closeLams n t) ∧ Demand.Focus.At s g t c := by
  constructor
  · exact Graph.focus_some
  · rintro ⟨t,input,step⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,input,Graph.enter_complete graph step input⟩

-- The first component is the reached call, the second its immediate
-- method. Both retain every enclosing demand frame and lambda.
def Graph.demandStep (g : Graph) (s : Header) (observe : Raw → Raw := id) : Option (Raw × Raw) := do
  let (n,c) ← g.focus s
  return Prod.map (closeLams n) (closeLams n) (c.observe observe)

theorem Graph.demandStep_iff {s g dag reached rhs} (graph : readGraph s dag = some g)
    (observe : Raw → Raw := id) :
    g.demandStep s observe = some (reached,rhs) ↔
      ∃ n t m u, g.expand 256 g.root = some (closeLams n t) ∧ reached = closeLams n m ∧
        rhs = closeLams n u ∧ Demand.FiredAt s g t m u observe := by
  constructor
  · intro seen
    obtain ⟨⟨n,c⟩,input,result⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨t,exp,step⟩ := (Graph.focus_iff graph).mp input
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
    exact ⟨n,t,_,_,exp,rfl,rfl,step.fired observe⟩
  · rintro ⟨n,t,m,u,expanded,rfl,rfl,op,fs,a,b,d,reg,route,path,rfl,rfl,redex⟩
    have hit : g.focus s = some (n,⟨fs,b,d⟩) :=
      (Graph.focus_iff graph).mpr ⟨_,expanded,op,a,reg,route,path,redex⟩
    rw [demandStep,hit]; rfl

#print axioms Demand.seek_iff
#print axioms Graph.focus_iff
#print axioms Graph.demandStep_iff
end No.EventText
