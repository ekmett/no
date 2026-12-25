import ProjectedStep

/- A registered operator demands its subject only at saturation.
   Traverse the raw head and graph addresses together. The operand
   address matters when the next operator is itself a projection. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

inductive Operator where
  | simple (node : Nat) (d : DataBlock)
  | projected (node : Nat) (p : Projection)

namespace Operator

def slot : Operator → Nat
  | .simple _ d => d.caseSlot
  | .projected _ p => p.slot

def owner : Operator → DataBlock
  | .simple _ d => d
  | .projected _ p => p.owner

def fire : Operator → Raw → Option Raw
  | .simple _ d => d.fire
  | .projected _ p => p.fire

def Registered (s : Header) (g : Graph) : Operator → Prop
  | .simple j d => g.code j = some (.global d.caseSlot) ∧ d ∈ s.data
  | .projected j p => g.code j = some (.global p.slot) ∧ g.projection j = some p ∧ p.mode ∈ indexedModes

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

-- Each subject frame records a registered operator with a complete
-- prefix and a handler. No frame may select an unused operand.
inductive Route (s : Header) (g : Graph) (lhs : Raw) : List Demand → Prop
  | direct : fs.all outer → Route s g lhs fs
  | subject {op : Operator} {xs : List Raw} {fs inner : List Demand} {h : Raw} :
      op.Registered s g → xs.length = op.owner.params.length+1 → fs.all outer →
      op.fire (.app (.app (apps (.atom (objectKey op.slot)) xs) (plug inner lhs)) h) = none →
      Route s g lhs inner → Route s g lhs
        (fs ++ [.arg h,.subject (apps (.atom (objectKey op.slot)) xs)] ++ inner)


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
def seek (s : Header) (g : Graph) (k : Nat) (t : Raw) : Option Raw :=
  match _walk : cursor g k t [] with
  | none => none
  | some (j,pos,fs) =>
    match Operator.find s g j pos with
    | none => none
    | some op =>
      match _site : splitCall (op.owner.params.length+1) (.atom (objectKey pos)) fs with
      | none => none
      | some c =>
        match op.fire c.redex with
        | some rhs => some (plug c.outer rhs)
        | none => (seek s g c.node c.subject).map (plug c.context)
termination_by sizeOf t
decreasing_by exact smaller _walk _site

def FiredAt (s : Header) (g : Graph) (t u : Raw) : Prop :=
  ∃ op : Operator, ∃ fs a b, op.Registered s g ∧ Route s g a fs ∧
    t = plug fs a ∧ u = plug fs b ∧ op.fire a = some b

theorem seek_ok {s g k t u} (seen : seek s g k t = some u) : FiredAt s g t u := by
  fun_induction seek s g k t generalizing u <;> try contradiction
  case case4 k t j pos fs walk op which c site rhs step =>
    obtain ⟨valid,rfl⟩ := Operator.found (cursor_ok walk).1 which
    obtain ⟨_,_,_,outer,back⟩ := splitCall_ok site
    exact ⟨op,_,_,_,valid,.direct outer,(cursor_ok walk).2.trans back,(Option.some.inj seen).symm,step⟩
  case case5 k t j pos fs walk op which c site step ih =>
    obtain ⟨valid,rfl⟩ := Operator.found (cursor_ok walk).1 which
    obtain ⟨xs,fn,len,outer,back⟩ := splitCall_ok site
    have input : t = plug c.outer c.redex := (cursor_ok walk).2.trans back
    obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp seen
    obtain ⟨inner,inside,a,b,reg,path,before,after,fire⟩ := ih hit
    refine ⟨inner,c.context ++ inside,a,b,reg,?_,?_,?_,fire⟩
    · rw [Site.context,fn]
      apply Route.subject valid len outer _ path
      rw [← fn,← before]
      exact step
    · rw [input,Site.redex,before,← Site.enter]
      simp [plug]
    · rw [after]
      simp [plug]

end Demand

private def Graph.enter (g : Graph) (s : Header) (k : Nat) : Raw → Option Raw
  | .lam body => do
    let .lam i ← g.code k | failure
    return .lam (← g.enter s i body)
  | t => Demand.seek s g k t

private theorem Graph.enter_some {g s k x y} (hit : Graph.enter g s k x = some y) :
    ∃ n t u, x = closeLams n t ∧ y = closeLams n u ∧ Demand.FiredAt s g t u := by
  fun_induction Graph.enter g s k x generalizing y with
  | case1 k body ih =>
    obtain ⟨node,_,more⟩ := Option.bind_eq_some_iff.mp hit
    cases node <;> try contradiction
    obtain ⟨out,found,result⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := Option.some.inj result
    obtain ⟨n,t,u,rfl,rfl,step⟩ := ih _ found
    exact ⟨n+1,t,u,rfl,rfl,step⟩
  | case2 => exact ⟨0,_,_,rfl,rfl,Demand.seek_ok hit⟩

def Graph.demandStep (g : Graph) (s : Header) : Option Raw :=
  (g.expand 256 g.root).bind (g.enter s g.root)

theorem Graph.demandStep_some {s g rhs} (seen : Graph.demandStep g s = some rhs) :
    ∃ n t u, g.expand 256 g.root = some (closeLams n t) ∧ rhs = closeLams n u ∧
      Demand.FiredAt s g t u := by
  obtain ⟨_,input,fired⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨n,t,u,rfl,rfl,step⟩ := Graph.enter_some fired
  exact ⟨n,t,u,input,rfl,step⟩

#print axioms Demand.seek_ok
#print axioms Graph.demandStep_some
end No.EventText
