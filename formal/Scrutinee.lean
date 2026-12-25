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

-- The function side of any application can be examined immediately.
-- Its argument can be entered only via a complete registered call.
inductive Frame where
  | arg (node : Nat) (term : Raw)
  | proj (side : Bool)
  | cases (l r : Raw)

def Frame.forget : Frame → Demand
  | .arg _ x => .arg x
  | .proj b => .proj b
  | .cases l r => .cases l r

private def rebuild (frames : List Frame) := plug (frames.map Frame.forget).reverse

private theorem rebuild_cons (f : Frame) (fs : List Frame) (t : Raw) :
    rebuild (f::fs) t = rebuild fs (f.forget.fill t) := by
  simp [rebuild,plug]

private def cursor (g : Graph) (k : Nat) : Raw → List Frame → Option (Nat × Nat × List Frame)
  | .atom key,fs => do
    let .global slot ← g.code k | failure
    guard (key = objectKey slot)
    return (k,slot,fs)
  | .app f x,fs => do
    let .app i j ← g.code k | failure
    cursor g i f (.arg j x :: fs)
  | .proj side t,fs => do
    let .proj _ i ← g.code k | failure
    cursor g i t (.proj side :: fs)
  | .cases t l r,fs => do
    let .cases i _ _ ← g.code k | failure
    cursor g i t (.cases l r :: fs)
  | _,_ => none

private theorem cursor_ok {g k t fs j pos stack}
    (ok : cursor g k t fs = some (j,pos,stack)) :
    g.code j = some (.global pos) ∧
    rebuild fs t = rebuild stack (.atom (objectKey pos)) := by
  induction t generalizing k fs with
  | atom n =>
    simp [cursor,Option.bind_eq_some_iff] at ok
    obtain ⟨node,read,h⟩ := ok
    cases node <;> try contradiction
    simp [guard,Option.bind_eq_some_iff] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ⟨read,rfl⟩
  | app f x ih | proj _ f ih | cases f _ _ ih =>
    simp [cursor,Option.bind_eq_some_iff] at ok
    obtain ⟨node,_,h⟩ := ok
    cases node <;> try contradiction
    have step := ih h
    rw [rebuild_cons] at step
    exact step
  | _ => simp [cursor] at ok

private structure Site where
  fn : Raw
  subject : Raw
  node : Nat
  handlers : Raw
  outer : List Demand

private def Site.redex (c : Site) := Raw.app (.app c.fn c.subject) c.handlers
private def Site.reached (c : Site) :=
  Raw.app (.app c.fn (exposePairs c.subject)) c.handlers
private def Site.context (c : Site) := c.outer ++ [.arg c.handlers,.subject c.fn]

-- The initial consecutive arguments are the motive and the declared
-- parameters. The next two must be the subject and its handlers.
private def splitCall : Nat → Raw → List Frame → Option Site
  | 0,fn,.arg i x :: .arg _ h :: fs => some ⟨fn,x,i,h,(fs.map Frame.forget).reverse⟩
  | n+1,fn,.arg _ x :: fs => splitCall n (.app fn x) fs
  | _,_,_ => none

private theorem splitCall_ok {n op fs site} (hit : splitCall n op fs = some site) :
    ∃ xs, site.fn = apps op xs ∧ xs.length = n ∧ site.outer.all outer ∧
      rebuild fs op = plug site.outer site.redex := by
  induction n generalizing op fs with
  | zero =>
    match fs with
    | .arg i x :: .arg j h :: fs =>
      cases hit
      refine ⟨[],rfl,rfl,?_,?_⟩
      · simp only [List.all_reverse,List.all_map,List.all_eq_true]
        intro a _
        cases a <;> rfl
      · rw [rebuild_cons,rebuild_cons]
        rfl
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
        exact ⟨x::xs,fn,by simp [len],ok,(rebuild_cons _ _ _).trans plugged⟩

private theorem Site.enter (c : Site) (x : Raw) :
    plug c.context x = plug c.outer (.app (.app c.fn x) c.handlers) := by
  simp [Site.context,plug,fill]

private theorem plugged_size (fs : List Demand) (t : Raw) :
    sizeOf t ≤ sizeOf (plug fs t) := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    apply Nat.le_trans ih
    cases f <;> simp [plug_cons,fill] <;> omega

private theorem smaller {g k t j pos fs n c}
    (walk : cursor g k t [] = some (j,pos,fs))
    (atCall : splitCall n (.atom (objectKey pos)) fs = some c) :
    sizeOf c.subject < sizeOf t := by
  have outer := (cursor_ok walk).2
  obtain ⟨_,_,_,_,parts⟩ := splitCall_ok atCall
  have same : t = plug c.outer c.redex := outer.trans parts
  rw [same]
  apply Nat.lt_of_lt_of_le _ (plugged_size ..)
  simp [Site.redex]
  omega

-- Every recursive call enters a proper subterm of the original
-- expansion. The path needs no independent fuel allowance.
def seek (s : Header) (g : Graph) (k : Nat) (t : Raw) : Option (Raw × Raw) :=
  match _walk : cursor g k t [] with
  | none => none
  | some (j,pos,fs) =>
    match Operator.find s g j pos with
    | none => none
    | some op =>
      match _site : splitCall (op.owner.params.length+1) (.atom (objectKey pos)) fs with
      | none => none
      | some c =>
        match op.fire c.reached with
        | some rhs => some (plug c.outer c.reached,plug c.outer rhs)
        | none => (seek s g c.node c.subject).map (Prod.map (plug c.context) (plug c.context))
termination_by sizeOf t
decreasing_by exact smaller _walk _site

theorem seek_ok {s g k t u} (seen : seek s g k t = some u) :
    FiredAt s g t u.1 u.2 := by
  fun_induction seek s g k t generalizing u <;> try contradiction
  case case4 k t j pos fs walk op which c site rhs step =>
    obtain ⟨valid,rfl⟩ := Operator.found (cursor_ok walk).1 which
    obtain ⟨_,_,_,outer,back⟩ := splitCall_ok site
    obtain rfl := Option.some.inj seen
    exact ⟨op,c.outer,c.redex,c.reached,rhs,valid,.direct outer,
      (cursor_ok walk).2.trans back,rfl,rfl,Operator.exposes_iff.mpr ⟨rfl,step⟩⟩
  case case5 k t j pos fs walk op which c site step ih =>
    obtain ⟨valid,rfl⟩ := Operator.found (cursor_ok walk).1 which
    obtain ⟨xs,fn,len,outer,back⟩ := splitCall_ok site
    have input : t = plug c.outer c.redex := (cursor_ok walk).2.trans back
    obtain ⟨⟨middle,endTerm⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp seen
    obtain ⟨inner,inside,a,m,b,reg,path,before,left,right,fire⟩ := ih hit
    change middle = _ at left
    change endTerm = _ at right
    refine ⟨inner,c.context ++ inside,a,m,b,reg,?_,?_,?_,?_,fire⟩
    · rw [Site.context,fn]
      exact Route.subject valid len outer path
    · rw [input,Site.redex,before,← Site.enter]
      simp [plug]
    · simp [left,plug]
    · simp [right,plug]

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

-- Descend ordinary elimination frames, carrying the precise graph
-- address for every operand on the raw head's application spine.
private theorem cursor_outer {g : Graph} {n k fs t key}
    (straight : List.all fs outer)
    (hit : Ref.global (objectKey key) ∈ refs 0 t)
    (exp : g.expand n k = some (plug fs t)) :
    ∃ i fuel, ∃ stack : List Frame, g.expand fuel i = some t ∧
      stack.map Frame.forget = fs.reverse ∧
      ∀ acc, cursor g k (plug fs t) acc = cursor g i t (stack ++ acc) := by
  induction fs generalizing n k with
  | nil => exact ⟨k,n,[],exp,rfl,fun _ => rfl⟩
  | cons f fs ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have present : Ref.global (objectKey key) ∈ refs 0 (plug fs t) := by
        clear exp ih straight
        induction fs with
        | nil => exact hit
        | cons f _ ih => cases f <;> simp [plug_cons,fill,refs,ih]
      obtain ⟨i,child,source⟩ := expose f present exp
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp straight
      obtain ⟨x,rflx,next⟩ := cursor_frame (t:=plug fs t) source head
      obtain ⟨j,fuel,stack,sub,shape,walk⟩ := ih tail child
      refine ⟨j,fuel,stack ++ [x],sub,by simp [shape,rflx],?_⟩
      intro acc
      rw [plug_cons,next,walk,List.append_assoc]
      rfl

private theorem head_code {g : Graph} {n k slot}
    (hit : g.expand n k = some (.atom (objectKey slot))) :
    g.code k = some (.global slot) := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Graph.expand] at hit
    cases code : g.code k with
    | none =>
      have ref : Ref.global (objectKey slot) ∈ refs 0 (.atom (objectKey slot)) := by simp [refs]
      rw [code] at hit
      cases ix : g.index k with
      | some x =>
        rw [ix] at hit
        exact False.elim (ix_not_object x slot 0 (by rwa [Option.some.inj hit]))
      | none =>
        rw [ix] at hit
        obtain ⟨x,_,eq⟩ := Option.map_eq_some_iff.mp hit
        exact False.elim (x.not_object slot 0 (by rwa [eq]))
    | some a =>
      cases a <;> simp [code,Option.bind_eq_some_iff,objectKey] at hit ⊢
      omega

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

-- Inverting expansion at a saturated call recovers one particular
-- argument address, including in a graph with repeated subterms.
private theorem cursor_call {g : Graph} {n k slot fs xs x h}
    (straight : List.all fs outer)
    (exp : g.expand n k =
      some (plug fs (.app (.app (apps (.atom (objectKey slot)) xs) x) h))) :
    ∃ j stack i fuel, g.code j = some (.global slot) ∧
      cursor g k (plug fs (.app (.app (apps (.atom (objectKey slot)) xs) x) h)) [] =
        some (j,slot,stack) ∧
      splitCall xs.length (.atom (objectKey slot)) stack =
        some ⟨apps (.atom (objectKey slot)) xs,x,i,h,fs⟩ ∧
      g.expand fuel i = some x := by
  have head : Ref.global (objectKey slot) ∈ refs 0 (apps (.atom (objectKey slot)) xs) :=
    CaseFlow.head_ref (by simp [spine_apps,spine])
  obtain ⟨j₀,n₀,rest,top,outer,walk⟩ := cursor_outer (key:=slot) straight
    (by simp [refs,head]) exp
  cases n₀ with
  | zero => contradiction
  | succ n₀ =>
    obtain ⟨j₁,pre,jh,high,_⟩ := expose (.arg h) (t:=.app (apps (.atom (objectKey slot)) xs) x)
      (slot:=slot) (by simp [refs,head]) top
    cases n₀ with
    | zero => contradiction
    | succ n₀ =>
      obtain ⟨j₂,partialCall,i,low,sub⟩ := expose (.arg x) head pre
      rw [← plug_args] at partialCall
      obtain ⟨j,_,args,atom,shape,step⟩ := cursor_outer
        (fs:=(xs.map arg).reverse) (key:=slot) (by simp [Demand.outer]) (by simp [refs]) partialCall
      rw [plug_args] at step
      rw [List.reverse_reverse] at shape
      have found := head_code atom
      refine ⟨j,args ++ Frame.arg i x :: Frame.arg jh h :: rest,i,n₀,found,?_,?_,sub⟩
      · rw [walk,List.append_nil,cursor,high]
        simp [cursor,low,step,found,guard]
      · rw [splitCall_args shape,outer,List.reverse_reverse]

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

private theorem seek_call {s g dag n k op fs xs x h}
    (graph : readGraph s dag = some g) (reg : Operator.Registered s g op)
    (straight : List.all fs outer) (arity : List.length xs = op.owner.params.length + 1)
    (exp : g.expand n k =
      some (plug fs (.app (.app (apps (.atom (objectKey op.slot)) xs) x) h))) :
    let fn := apps (.atom (objectKey op.slot)) xs
    ∃ i fuel, g.expand fuel i = some x ∧
      seek s g k (plug fs (.app (.app fn x) h)) =
        match op.fire (.app (.app fn (exposePairs x)) h) with
        | some rhs => some (plug fs (.app (.app fn (exposePairs x)) h),plug fs rhs)
        | none =>
          let fill := plug (fs ++ [.arg h,.subject fn])
          (seek s g i x).map (Prod.map fill fill) := by
  obtain ⟨j,stack,i,fuel,code,walk,cut,sub⟩ := cursor_call straight exp
  obtain ⟨_,found,owner,action⟩ := find_at graph reg code
  refine ⟨i,fuel,sub,?_⟩
  dsimp only
  rw [seek]
  split
  · grind
  · rename_i j' pos next obs
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (obs.symm.trans walk))
    simp only [found]
    split
    · grind
    · rename_i c cut'
      obtain rfl := Option.some.inj (cut'.symm.trans (by rwa [owner,← arity]))
      rw [action]
      rfl

private theorem Route.complete {s g dag op fs a middle b n k} (route : Route s g fs)
    (graph : readGraph s dag = some g)
    (reg : Operator.Registered s g op) (redex : op.Exposes a middle b)
    (exp : g.expand n k = some (plug fs a)) :
    seek s g k (plug fs a) = some (plug fs middle,plug fs b) := by
  induction route generalizing n k with
  | direct straight =>
    obtain ⟨fn,x,y,h,rfl,chosen,rfl,principal⟩ := redex
    have done := Operator.fire_iff.mpr principal
    obtain ⟨i,c,p,handlers,xs,is,_,_,count,_,eq,_⟩ := principal
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := And.intro (Raw.app.inj (Raw.app.inj eq).1) (Raw.app.inj eq).2
    obtain ⟨_,_,_,action⟩ := seek_call graph reg straight (by simp [count]) exp
    have final (side z) : apps (.atom c.1) xs ≠ .proj side z := by
      intro bad
      have head := congrArg (fun a => (spine a).1) bad
      simp [spine_apps,spine] at head
    rw [action,chosen.complete final,done]
  | @subject next xs fs inner h valid len straight path ih =>
    have wrap (x : Raw) :
        plug (fs ++ [.arg h,.subject (apps (.atom (objectKey next.slot)) xs)] ++ inner) x =
          plug fs (.app (.app (apps (.atom (objectKey next.slot)) xs) (plug inner x)) h) := by
      simp [plug,fill]
    rw [wrap] at exp
    rw [wrap,wrap,wrap]
    obtain ⟨_,_,sub,action⟩ := seek_call graph valid straight len exp
    have miss := path.waits graph reg redex valid
    rw [action,miss]
    simp only [ih sub]
    simp [plug,fill]

theorem seek_iff {s g dag k t middle u n} (graph : readGraph s dag = some g)
    (exp : g.expand n k = some t) :
    seek s g k t = some (middle,u) ↔ FiredAt s g t middle u := by
  refine ⟨fun hit => seek_ok hit,?_⟩
  rintro ⟨op,fs,a,m,b,reg,route,rfl,rfl,rfl,redex⟩
  exact route.complete graph reg redex exp

end Demand

private def Graph.enter (g : Graph) (s : Header) (k : Nat) : Raw → Option (Raw × Raw)
  | .lam body => do
    let .lam i ← g.code k | failure
    let (middle,u) ← g.enter s i body
    return (.lam middle,.lam u)
  | t => Demand.seek s g k t

private theorem Graph.enter_some {g s k x out} (hit : Graph.enter g s k x = some out) :
    ∃ n t m u, x = closeLams n t ∧ out = (closeLams n m,closeLams n u) ∧
      Demand.FiredAt s g t m u := by
  fun_induction Graph.enter g s k x generalizing out with
  | case1 k body ih =>
    obtain ⟨node,_,more⟩ := Option.bind_eq_some_iff.mp hit
    cases node <;> try contradiction
    obtain ⟨⟨m,u⟩,found,result⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := Option.some.inj result
    obtain ⟨n,t,y,z,rfl,eq,step⟩ := ih _ found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨n+1,t,y,z,rfl,rfl,step⟩
  | case2 => exact ⟨0,_,out.1,out.2,rfl,rfl,Demand.seek_ok hit⟩

-- The first component is the reached call, the second its immediate
-- method. Both retain every enclosing demand frame and lambda.
def Graph.demandStep (g : Graph) (s : Header) : Option (Raw × Raw) :=
  (g.expand 256 g.root).bind (g.enter s g.root)

private theorem Graph.enter_complete {s g dag n x middle y fuel k}
    (graph : readGraph s dag = some g) (step : Demand.FiredAt s g x middle y)
    (exp : g.expand fuel k = some (closeLams n x)) :
    g.enter s k (closeLams n x) = some (closeLams n middle,closeLams n y) := by
  induction n generalizing k fuel with
  | zero =>
    rw [closeLams,closeLams,closeLams,Graph.enter.eq_2 _ _ _ x step.not_lam]
    exact (Demand.seek_iff graph exp).mpr step
  | succ n ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨i,code,inner⟩ := Graph.expand_lam exp
      simp [closeLams,enter,code,ih inner]

theorem Graph.demandStep_iff {s g dag reached rhs} (graph : readGraph s dag = some g) :
    g.demandStep s = some (reached,rhs) ↔
      ∃ n t m u, g.expand 256 g.root = some (closeLams n t) ∧ reached = closeLams n m ∧
        rhs = closeLams n u ∧ Demand.FiredAt s g t m u := by
  constructor
  · intro seen
    obtain ⟨_,input,fired⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨n,t,m,u,rfl,eq,step⟩ := Graph.enter_some fired
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨n,t,m,u,input,rfl,rfl,step⟩
  · rintro ⟨n,t,m,u,expanded,rfl,rfl,step⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,expanded,Graph.enter_complete graph step expanded⟩

#print axioms Demand.seek_iff
#print axioms Graph.demandStep_iff
end No.EventText
