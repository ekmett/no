import DemandPath

/- Follow a single path in the original graph. The stack contains
   the pending eliminations. A concrete pair can discharge exactly the
   projection at the top of that stack. -/
namespace No.EventText.Demand
open Explicit (Raw)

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

def cursor (g : Graph) (k : Nat) : Raw → List Frame → Option (Nat × Nat × List Frame)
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
  | .pair l r,.proj side :: fs => do
    let .pair i j ← g.code k | failure
    if side then cursor g i l fs else cursor g j r fs
  | _,_ => none

#print axioms cursor
end No.EventText.Demand

/- A leading selector leaves the rest of the cursor stack untouched.
   Follow the actual projection and pair addresses to the selected node
   before continuing with any pending eliminations. -/
namespace No.EventText.Demand
open Eliminators (Ref refs)

theorem cursor_select {g : Graph} {k n x y}
    (exp : g.expand n k = some x) (sel : Selection x y) :
    ∃ j m, g.expand m j = some y ∧ ∀ acc, cursor g k x acc = cursor g j y acc := by
  induction sel generalizing k n with
  | same => exact ⟨_,_,exp,fun _ => rfl⟩
  | left _ _ pair next | right _ _ pair next =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨_,proj,operand⟩ := Graph.expand_proj exp
      obtain ⟨_,m,src,outer⟩ := pair operand
      cases m with
      | zero => contradiction
      | succ m =>
        obtain ⟨_,_,code,l,r⟩ := Graph.expand_pair src
        first
        | obtain ⟨j,u,selected,inner⟩ := next l
          exact ⟨j,u,selected,fun acc => by simp [cursor,proj,outer,code,inner]⟩
        | obtain ⟨j,u,selected,inner⟩ := next r
          exact ⟨j,u,selected,fun acc => by simp [cursor,proj,outer,code,inner]⟩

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

-- Every application contributes the address of its original argument.
-- Selection in the function prefix leaves that frame on the stack.
private theorem cursor_app {g : Graph} {k n slot t f x xs}
    (exp : g.expand n k = some t) (sel : Selection t (.app f x))
    (path : HeadPath slot f xs) :
    ∃ i j m, g.expand m i = some f ∧ g.expand m j = some x ∧
      ∀ acc, cursor g k t acc = cursor g i f (.arg j x :: acc) := by
  obtain ⟨_,m,source,step⟩ := cursor_select exp sel
  cases m with
  | zero => contradiction
  | succ m =>
    obtain ⟨i,fn,j,code,operand⟩ := expose (.arg x) (path.refs 0) source
    exact ⟨i,j,m,fn,operand,fun acc => by rw [step]; simp [cursor,code]⟩

theorem cursor_head {g : Graph} {k n slot t xs}
    (exp : g.expand n k = some t) (path : HeadPath slot t xs) :
    ∃ j, ∃ fs : List Frame, g.code j = some (.global slot) ∧ fs.map Frame.forget = xs.map arg ∧
      ∀ acc, cursor g k t acc = some (j,slot,fs ++ acc) := by
  induction path generalizing k n with
  | atom pick =>
    obtain ⟨j,_,source,selected⟩ := cursor_select exp pick
    have code := head_code source
    exact ⟨j,[],code,rfl,fun acc => by rw [selected]; simp [cursor,code,guard]⟩
  | @app _ _ x _ pick prefixPath ih =>
    obtain ⟨_,i,_,fn,_,step⟩ := cursor_app exp pick prefixPath
    obtain ⟨j,fs,code,shape,walk⟩ := ih fn
    refine ⟨j,fs ++ [.arg i x],code,by simp [shape,Frame.forget],?_⟩
    intro acc
    rw [step,walk,List.append_assoc]
    rfl

-- Recover the subject address consumed by the cursor, even when a
-- different node in the graph expands to identical raw syntax.
theorem cursor_args {g : Graph} {k n slot t xs subject h}
    (exp : g.expand n k = some t) (path : HeadPath slot t (xs ++ [subject,h])) :
    ∃ j i m handler, ∃ stack : List Frame, g.code j = some (.global slot) ∧
      g.expand m i = some subject ∧ stack.map Frame.forget = xs.map arg ∧
      ∀ acc, cursor g k t acc =
        some (j,slot,stack ++ Frame.arg i subject :: Frame.arg handler h :: acc) := by
  rw [show [subject,h] = [subject] ++ [h] from rfl,← List.append_assoc] at path
  obtain ⟨_,top,body⟩ := path.pop
  obtain ⟨_,handler,_,source,_,high⟩ := cursor_app exp top body
  obtain ⟨_,inside,head⟩ := body.pop
  obtain ⟨_,i,m,fn,operand,low⟩ := cursor_app source inside head
  obtain ⟨j,stack,code,shape,walk⟩ := cursor_head fn head
  exact ⟨j,i,m,handler,stack,code,operand,shape,fun acc => by rw [high,low,walk]⟩

#print axioms cursor_select
#print axioms cursor_head
#print axioms cursor_args
end No.EventText.Demand
