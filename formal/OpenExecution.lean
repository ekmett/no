import ScheduleWorld
import CoreText

/- Check one supplied proof under an actual open context. Object
   variables are complete arguments. Erased parameters and recursive
   proofs retain the same argument positions in the checked graph. -/
namespace No.Coverage.Schedule.Data.Live
open RuleTree (Term)

-- Keep the actual NO-LF-1 variable label in the internal proof tree.
-- The continuation consumes index zero, so every ambient read moves
-- by one. A source constant cannot have a space in its name.
def object (d : Checked) : P → Option Term
  | .var i => some (.app s!"var {i+1}" [])
  | .symbol k => do return .app (← Source.labelAt d k) []
  | .app f x => do
    let .app name args ← object d f
    let op ← d.sig.lookup (← head f)
    let field ← op.params[args.length]?
    return .app name (args ++ [(field.hidden,← object d x)])

def argument (d : Checked) (ctx : Context) : Fold.Parameter := fun _ r s i t =>
  ∃ ty, d.bindings r i = some ty ∧ has d.sig (env ctx) (s i) (act s ty) ∧ object d (s i) = some t

private abbrev Recur := String → Row → P → P → Option Term

private def slot (d : Checked) (ctx : Context) (next : Recur) (r : Clause) (args : Row) :
    Slot × Nat → Option (Bool × Term)
  | (.param hidden,i) => do
    let ty ← d.bindings r i
    let x := assignment args i
    guard (has d.sig (env ctx) x (act (assignment args) ty))
    return (hidden,← object d x)
  | (.premise family inputs answer,i) => do
    let s := assignment args
    return (false,← next family (request s inputs) (act s answer) (← args[i]?))

-- Require the full rule head. Look up the supplied clause name, without
-- running a search or requiring it to be the first matching alternative.
def replay (d : Checked) (ctx : Context) : Nat → Recur
  | 0 => fun _ _ _ _ => none
  | fuel+1 => fun family xs y proof => do
    let q ← d.group.members.find? (·.family == family)
    let (.symbol k,args) := Ground.unpack proof | failure
    guard (k % 2 = 0)
    let name ← (Source.required d)[k/2]?
    let r ← q.clauses.find? (·.name == name)
    guard (args.length = r.slots.length)
    let s := assignment args
    guard (request s r.inputs = xs ∧ act s r.result = y)
    let terms ← r.slots.zipIdx.mapM (slot d ctx (replay d ctx fuel) r args)
    return .app r.name terms

private theorem length_eq {α β} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,rest,rfl⟩ := ok
    exact congrArg Nat.succ (ih rest)

-- Forget application visibility only after recovering the actual object
-- and rule spines. Each variable label is a read under the new binder.
inductive Presents (d : Checked) : P → Term → Prop where
  | variableAt : Presents d (.var i) (.app s!"var {i+1}" [])
  | symbol : k % 2 = 0 → (Source.required d)[k/2]? = some name →
      Presents d (.symbol k) (.app name [])
  | application : Presents d f (.app name args) → Presents d x t →
      Presents d (.app f x) (.app name (args ++ [(hidden,t)]))

private theorem object_ok {d x t} (ok : object d x = some t) : Presents d x t := by
  induction x generalizing t with
  | var i => cases ok; exact .variableAt
  | symbol k =>
    simp [object,Source.labelAt,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨name,⟨even,pos⟩,rfl⟩ := ok
    apply Presents.symbol even
    rw [Source.required,List.append_assoc,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose]
    exact pos
  | app f x ih jh =>
    rw [object] at ok
    obtain ⟨⟨name,args⟩,head,ok⟩ := Option.bind_eq_some_iff.mp ok
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,_,arg,rfl⟩ := ok
    exact .application (ih head) (jh arg)

private theorem presents_args {d fn name prior} (start : Presents d fn (.app name prior))
    {args : Row} {terms : RuleTree.Spine} (len : terms.length = args.length)
    (same : ∀ (i : Nat) x u, args[i]? = some x → terms[i]? = some u → Presents d x u.2) :
    Presents d (args.foldl P.app fn) (.app name (prior ++ terms)) := by
  induction args generalizing fn prior terms with
  | nil => cases terms <;> first | contradiction | simpa
  | cons x xs ih =>
    cases terms with
    | nil => contradiction
    | cons u us =>
      have next := start.application (hidden:=u.1) (same 0 x u rfl rfl)
      simpa using ih next (terms:=us) (by simpa using len) (fun i => same (i+1))

private theorem unpacked (proof : P) :
    (Ground.unpack proof).2.foldl P.app (Ground.unpack proof).1 = proof := by
  induction proof <;> simp_all [Ground.unpack,List.foldl_append]

theorem replayed {d ctx fuel family xs y proof t}
    (read : replay d ctx fuel family xs y proof = some t) :
    Presents d proof t ∧ Fold.Execution d.group (argument d ctx) Fold.anyClause family xs y t := by
  induction fuel generalizing family xs y proof t with
  | zero => contradiction
  | succ n ih =>
    rw [replay] at read
    obtain ⟨q,found,step⟩ := Option.bind_eq_some_iff.mp read
    have familyEq : q.family = family := by simpa using List.find?_some found
    subst family
    split at step
    case h_2 => cases step
    next k args shape =>
      simp [guard,Option.bind_eq_some_iff] at step
      obtain ⟨even,name,key,r,hit,len,⟨rfl,rfl⟩,terms,done,rfl⟩ := step
      have size : terms.length = r.slots.length := by simpa using length_eq done
      have each (i : Nat) (b : Slot) (pos : r.slots[i]? = some b) :
          ∃ x u, args[i]? = some x ∧ terms[i]? = some u ∧ Presents d x u.2 ∧
            Fold.Placed d.group (argument d ctx) Fold.anyClause q r (assignment args) i b u := by
        have actual : r.slots.zipIdx[i]? = some (b,i) := by simp [pos]
        obtain ⟨u,checked,placed⟩ := EventText.mapped_slot done actual
        cases b with
        | param hidden =>
          simp [slot,guard,Option.bind_eq_some_iff] at checked
          obtain ⟨ty,domain,typed,x,seen,rfl⟩ := checked
          have valid : i < args.length := len.symm ▸ (List.getElem?_eq_some_iff.mp pos).choose
          exact ⟨_,_,by simp [assignment,valid],placed,object_ok seen,rfl,ty,domain,typed,seen⟩
        | premise f ins out =>
          simp [slot,Option.bind_eq_some_iff] at checked
          obtain ⟨_,addr,_,applied,rfl⟩ := checked
          obtain ⟨tree,called⟩ := ih applied
          exact ⟨_,_,addr,placed,tree,rfl,called⟩
      constructor
      · have start : Presents d (.symbol k) (.app r.name []) := by
          have label : r.name = name := by simpa using List.find?_some hit
          exact .symbol even (label.symm ▸ key)
        have original := unpacked proof
        rw [shape] at original
        rw [← original]
        apply presents_args start (size.trans len.symm)
        intro i x u atX atU
        have inside : i < r.slots.length := len ▸ (List.getElem?_eq_some_iff.mp atX).choose
        obtain ⟨_,_,row,stored,tree,_⟩ := each i _ (List.getElem?_eq_getElem inside)
        cases Option.some.inj (atX.symm.trans row)
        cases Option.some.inj (atU.symm.trans stored)
        exact tree
      · refine Fold.Execution.fromSlots (List.mem_of_find?_eq_some found)
          (List.mem_of_find?_eq_some hit) trivial size ?_
        intro i b pos
        obtain ⟨_,_,_,stored,_,ok⟩ := each i b pos
        exact ⟨_,stored,ok⟩

#print axioms replayed
end No.Coverage.Schedule.Data.Live
