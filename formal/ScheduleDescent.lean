import ScheduleReplay

/- A successful lexicographic comparison visits only an equal prefix
   and its first strict coordinate. The witness identifies the child
   by a path of application edges. Any path with this endpoint suffices. -/
namespace No.Coverage.Schedule.Source.Descent
open Data

def follow : List Bool → P → Option P
  | [],x => some x
  | b::bs,.app f x => follow bs (if b then x else f)
  | _,_ => none

private theorem walk {path x y} (hit : follow path x = some y) (s) :
    follow path (act s x) = some (act s y) ∧
    (path = [] ∧ x = y ∨ size (act s y) < size (act s x)) := by
  induction path generalizing x with
  | nil => cases hit; exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  | cons dir ds ih =>
    cases x with
    | app f a =>
      rw [follow] at hit
      obtain ⟨same,less⟩ := ih hit
      refine ⟨?_,.inr ?_⟩
      · cases dir <;> exact same
      · have bound : size (act s y) ≤ size (act s (if dir then a else f)) := by
          rcases less with ⟨_,rfl⟩|lt
          · exact Nat.le_refl _
          · exact Nat.le_of_lt lt
        cases dir <;> simp [size,act] at bound ⊢ <;> omega
    | _ => contradiction

structure Witness where
  equal : List (Nat × Nat)
  left : Nat
  right : Nat
  level : Nat
  path : List Bool

def Witness.tests (w : Witness) := w.equal ++ [(w.left,w.right)]

def valid (parent child : OrderedPlan) (r : Clause) (c : Call) (w : Witness) :=
  (parent.positions.zip child.positions).take w.tests.length == w.tests &&
  (w.equal.all fun (i,j) => (r.inputs[i]?).any fun x => decide (c.inputs[j]? = some x)) &&
  decide (w.path ≠ []) && decide (w.level < c.position ∧ c.inputs[w.right]? = some (.var w.level)) &&
  (r.inputs[w.left]?).any fun x => decide (follow w.path x = some (.var w.level))

structure Compared (parent child : OrderedPlan) (r : Clause) (c : Call)
    (w : Witness) : Prop where
  coordinates : (parent.positions.zip child.positions).take w.tests.length = w.tests
  earlier : ∀ i j, (i,j) ∈ w.equal → ∃ x, r.inputs[i]? = some x ∧ c.inputs[j]? = some x
  strict : w.path ≠ []
  scope : w.level < c.position
  childVar : c.inputs[w.right]? = some (.var w.level)
  proper : ∃ x, r.inputs[w.left]? = some x ∧ follow w.path x = some (.var w.level)

theorem compared {parent child r c w} (ok : valid parent child r c w) :
    Compared parent child r c w := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Option.any_eq_true,
    decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1,fun i j => ok.1.1.1.2 (i,j),ok.1.1.2,ok.1.2.1,ok.1.2.2,ok.2⟩

-- Earlier paired coordinates may be in different positions in the two
-- families. They stay equal for the same substitution as the strict step.
theorem Compared.instantiated {parent child r c w} (ok : Compared parent child r c w) (s) :
    (∀ i j, (i,j) ∈ w.equal →
      (request s r.inputs)[i]? = (request s c.inputs)[j]?) ∧
    ∃ x, (request s r.inputs)[w.left]? = some x ∧
      (request s c.inputs)[w.right]? = some (s w.level) ∧
      follow w.path x = some (s w.level) ∧ size (s w.level) < size x := by
  constructor
  · intro i j pre
    obtain ⟨x,l,h⟩ := ok.earlier i j pre
    simp [request,l,h]
  · obtain ⟨x,l,hit⟩ := ok.proper
    obtain ⟨eq,lt⟩ := walk hit s
    exact ⟨act s x,by simp [request,l],by simp [request,ok.childVar,act],eq,
      lt.resolve_left (fun h => ok.strict h.1)⟩

private theorem lex {before : List (Nat × Nat)} {left right : List Nat}
    {i j : Nat} {caller callee : Nat → Nat}
    (hit : (left.zip right).take (before.length+1) = before ++ [(i,j)])
    (same : ∀ x y, (x,y) ∈ before → caller x = callee y)
    (less : callee j < caller i) : right.map callee < left.map caller := by
  induction before generalizing left right with
  | nil =>
    cases left <;> cases right <;> simp at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact List.cons_lt_cons_iff.mpr (.inl less)
  | cons a before ih =>
    cases left <;> cases right <;> simp at hit
    obtain ⟨rfl,rest⟩ := hit
    exact List.cons_lt_cons_iff.mpr (.inr ⟨(same _ _ (by simp)).symm,
      ih rest (fun x y mem => same x y (List.mem_cons_of_mem _ mem))⟩)

def measures (p : OrderedPlan) (xs : Row) :=
  p.positions.map fun i => size (xs[i]?.getD (.var 0))

-- Nothing about the suffix is assumed. In particular a later input may
-- use an earlier answer, or grow when the strict coordinate decreases.
theorem Compared.lexicographic {p q r c w} (ok : Compared p q r c w) (s : Sub) :
    measures q (request s c.inputs) < measures p (request s r.inputs) := by
  obtain ⟨unchanged,x,left,right,_,strict⟩ := ok.instantiated s
  apply lex (before:=w.equal) (i:=w.left) (j:=w.right)
  · simpa only [Witness.tests,List.length_append,List.length_singleton] using ok.coordinates
  · intro i j prior
    rw [unchanged _ _ prior]
  · simpa only [left,right,Option.getD_some] using strict

-- Preserve actual graph addresses. Caller and callee patterns count the
-- same lexical level at distinct binder depths, including earlier proofs.
inductive Path (g : Rows) : Nat → List Bool → Nat → Prop where
  | nil : Path g i [] i
  | cons {i j k a dir ds} : Edge g i j k → Path g (if dir then k else j) ds a →
      Path g i (dir::ds) a

private theorem reached {g ns n x i ds k}
    (pat : Pattern g ns n x i) (hit : follow ds x = some (.var k)) :
    ∃ j, Path g i ds j ∧ k < n ∧ g[j]? = some s!"var {n-1-k}" := by
  induction ds generalizing x i with
  | nil => cases hit; cases pat; exact ⟨_,.nil,by assumption,by assumption⟩
  | cons dir ds ih =>
    cases pat with
    | app fn arg edge =>
      cases dir
      · obtain ⟨j,path,bound,slot⟩ := ih fn hit
        exact ⟨_,.cons edge path,bound,slot⟩
      · obtain ⟨j,path,bound,slot⟩ := ih arg hit
        exact ⟨_,.cons edge path,bound,slot⟩
    | _ => contradiction

-- The argument is on the spine between a specified family head and
-- the result. Retain the exact column in that spine, even when a variable
-- occurs more than once.
def Column (g : Rows) (ns : List String) (n : Nat) (label : String)
    (inputs : Row) (y : P) (j : Nat) (x : P) (slot : Nat) :=
  Pattern g ns n x slot ∧ ∃ h a b t, Constant g label h ∧
    Spine g ns n h (inputs.take j) a ∧ Edge g b a slot ∧
    Spine g ns n b (inputs.drop (j+1) ++ [y]) t

private theorem split_at {g ns n xs h t y} {j : Nat} {x}
    (fields : Spine g ns n h (xs ++ [y]) t) (slot : xs[j]? = some x) :
    ∃ p a b, Pattern g ns n x p ∧ Spine g ns n h (xs.take j) a ∧ Edge g b a p ∧
      Spine g ns n b (xs.drop (j+1) ++ [y]) t := by
  induction xs generalizing h j with
  | nil => contradiction
  | cons z xs ih =>
    rw [List.cons_append] at fields
    cases fields with
    | cons first edge rest =>
      cases j with
      | zero => cases slot; exact ⟨_,_,_,first,.nil,edge,rest⟩
      | succ j =>
        obtain ⟨_,_,_,arg,pre,atArg,suffix⟩ := ih rest slot
        exact ⟨_,_,_,arg,.cons first edge pre,atArg,suffix⟩

private theorem fieldAt {g ns n label inputs y i} {j : Nat} {x}
    (read : Seen g ns n (.claim label inputs y) i) (slot : inputs[j]? = some x) :
    ∃ p, Column g ns n label inputs y j x p := by
  cases read with
  | claim first args =>
    obtain ⟨p,a,b,pat,pre,edge,tail⟩ := split_at args slot
    exact ⟨p,pat,_,a,b,_,first,pre,edge,tail⟩

private theorem conclusion {g ns n subject i bs} (read : Reads g ns subject n i bs) :
    ∃ j, Seen g ns (n+bs.length) subject j := by
  induction read with
  | done endAt => exact ⟨_,endAt⟩
  | @step _ n _ _ _ _ _ _ _ _ _ _ _ ih =>
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using ih

private theorem mapped {α β} {xs : List α} {ys : List β} {f : α → Option β}
    (ok : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,tail,rfl⟩ := ok
    exact congrArg Nat.succ (ih tail)

private theorem premise {r : Clause} {c} (call : c ∈ r.calls) :
    r.slots[c.position]? = some (.premise c.family c.inputs c.result) := by
  obtain ⟨⟨b,i⟩,mem,eq⟩ := List.mem_filterMap.mp call
  cases b <;> cases eq
  exact List.mk_mem_zipIdx_iff_getElem?.mp mem

def Positions (g : Rows) (ns : List String) (parent : OrderedPlan) (r : Clause) (c : Call) (w : Witness) :=
  (∀ i j, (i,j) ∈ w.equal → ∃ x a b,
    r.inputs[i]? = some x ∧ c.inputs[j]? = some x ∧
    Column g ns r.slots.length parent.family r.inputs r.result i x a ∧
    Column g ns c.position c.family c.inputs c.result j x b) ∧
  ∃ x a leaf, ∃ child : Nat,
    r.inputs[w.left]? = some x ∧ Column g ns r.slots.length parent.family r.inputs r.result w.left x a ∧
    Column g ns c.position c.family c.inputs c.result w.right (.var w.level) child ∧
    Path g a w.path leaf ∧ g[leaf]? = some s!"var {r.slots.length-1-w.level}" ∧
    g[child]? = some s!"var {c.position-1-w.level}"

theorem Compared.positions {parent child r c w} (ok : Compared parent child r c w)
    {d g} (original : Rule g d parent r) (call : c ∈ r.calls) :
    Positions g d.names parent r c w := by
  obtain ⟨b,shape,_,_,_,_,atCall,_,_,_⟩ := original.slot (premise call)
  cases shape
  obtain ⟨_,built,_,_,_,_,_,endAt⟩ := original
  obtain ⟨_,goal⟩ := conclusion endAt
  rw [Nat.zero_add,mapped built,List.length_zipIdx] at goal
  constructor
  · intro i j mem
    obtain ⟨x,h,g⟩ := ok.earlier i j mem
    obtain ⟨_,a⟩ := fieldAt goal h
    obtain ⟨_,b⟩ := fieldAt atCall g
    exact ⟨x,_,_,h,g,a,b⟩
  · obtain ⟨x,h,found⟩ := ok.proper
    obtain ⟨_,pat⟩ := fieldAt goal h
    obtain ⟨_,endVar⟩ := fieldAt atCall ok.childVar
    obtain ⟨_,p,_,var⟩ := reached pat.1 found
    cases endVar.1 with
    | var _ value => exact ⟨x,_,_,_,h,pat,endVar,p,var,value⟩

-- A call's ordinal counts only premises. Its position also counts
-- implicit and named parameters. The order of unrelated declarations
-- never enters this lookup.
structure Site where
  clause : String
  caller : String
  callee : String
  ordinal : Nat
  position : Nat
  depth : Nat
  deriving DecidableEq

def site (p : OrderedPlan) (r : Clause) (c : Call) (i : Nat) : Site :=
  ⟨r.name,p.family,c.family,i,c.position,r.slots.length⟩

abbrev Notes := List (Site × Witness)

def sites (d : Checked) :=
  d.group.members.flatMap fun p => p.clauses.flatMap fun r =>
    r.calls.zipIdx.map fun (c,i) => site p r c i

def check (d : Checked) (notes : Notes) :=
  decide ((notes.map Prod.fst).Perm (sites d)) &&
  d.group.members.all fun p => p.clauses.all fun r =>
    r.calls.zipIdx.all fun (c,i) => (d.group.resolve c).any fun q =>
      (notes.lookup (site p r c i)).any (valid p q r c)

theorem checked {d notes} (ok : check d notes) {p r}
    (owner : p ∈ d.group.members) (mem : r ∈ p.clauses)
    {i : Nat} {c} (hit : r.calls[i]? = some c) :
    ∃ q w, d.group.resolve c = some q ∧
      notes.lookup (site p r c i) = some w ∧ Compared p q r c w := by
  have clauses := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 p owner
  have calls := List.all_eq_true.mp clauses r mem
  have known := List.all_eq_true.mp calls (c,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
  simp only [Option.any_eq_true] at known
  obtain ⟨q,callee,w,record,good⟩ := known
  exact ⟨q,w,callee,record,compared good⟩

private theorem used {d src g proof root p r xs}
    (pick : Replay.chosen d src g proof root p r xs) : Rule g d p r := by
  obtain ⟨_,_,_,fs,_,_,entry,_,_,_,_,_,shape,_,_,_,_,_,_,hit,_,chain,_⟩ := pick
  have name : entry.label = r.name := by simpa using List.find?_some hit
  obtain ⟨lt,addr⟩ := named_ok hit
  exact ⟨fs,shape,entry.slot,entry.ty,by simpa only [← name] using hit,lt,addr,chain⟩

def Witnessed (d : Checked) (src g : Rows) (notes : Notes) (p : OrderedPlan) (r : Clause)
    (input : Row) :=
  ∀ (i : Nat) c, r.calls[i]? = some c →
    ∃ q w, d.group.resolve c = some q ∧
      notes.lookup (site p r c i) = some w ∧ Compared p q r c w ∧
      Positions src d.names p r c w ∧ Positions g d.names p r c w ∧
      ∀ s, request s r.inputs = input → measures q (request s c.inputs) < measures p input

-- Strengthen the existing policy at every application. The path can
-- be instantiated with that very application's ground substitution.
theorem execution {metadata d source g proof root notes f xs y t}
    (aligned : Aligned metadata source d) (ok : check d notes)
    (run : Fold.Execution d.group d.parameter (Replay.chosen d source g proof root) f xs y t) :
    Fold.Execution d.group d.parameter
      (fun p r input => Replay.chosen d source g proof root p r input ∧
        Witnessed d source g notes p r input)
      f xs y t := by
  induction run with
  | @apply p r s args member owner pick len params placed _ ih =>
    refine .apply member owner ⟨pick,?_⟩ len params placed ih
    intro i c hit
    obtain ⟨q,w,callee,record,a⟩ := checked ok member owner hit
    have called := List.mem_of_getElem? hit
    exact ⟨q,w,callee,record,a,a.positions ((aligned.members p member).rules r owner) called,
      a.positions (used pick) called,fun u same => same ▸ a.lexicographic u⟩

-- Connect the comparison to the exact term at the replay root, retaining
-- clause selection from the source checker as an independent obligation.
theorem linked {metadata frozen plan words query graph text d notes}
    (parsed : Data.check plan = some d) (checks : check d notes)
    (replayed : Replay.checkGraph metadata frozen plan words query graph = some text) :
    ∃ source g, ∃ ty root : Nat, ∃ xs args y answer proof,
      EventText.tableBody "NO-LF-1" frozen 1048576 = some source ∧ Aligned metadata source d ∧
      EventText.tableBody "NO-LF-1" graph 1048576 = some (g ++ [query,s!"check {ty} {root}"]) ∧
      prepare d words = some (xs,args) ∧ emit d y = some answer ∧
      Fold.Execution d.group d.parameter
        (fun p r input => Replay.chosen d source g proof root p r input ∧
          Witnessed d source g notes p r input)
        d.group.root xs y proof ∧ text = Fold.proofText d.group.root (spine d args) answer proof := by
  obtain ⟨_,source,g,ty,root,xs,args,y,answer,proof,matchPlan,_,_,_,src,linked,dag,
    _,input,out,_,_,run,print⟩ := Replay.linked replayed
  cases parsed.symm.trans (Source.checked matchPlan).1
  exact ⟨source,g,ty,root,xs,args,y,answer,proof,src,linked,dag,input,out,
    execution linked checks run,print⟩

#print axioms Compared.instantiated
#print axioms Compared.lexicographic
#print axioms Compared.positions
#print axioms execution
#print axioms linked

end No.Coverage.Schedule.Source.Descent
