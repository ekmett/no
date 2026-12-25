import Inheritance

/- In the homogeneous fragment every constructor argument is another
   tree of the same family. Count pending arguments so that application
   checks arbitrary arities and only saturated trees may replace variables. -/
namespace No.Coverage.Schedule

private def key (q : Choice) :=
  (head q.1).map fun i => (i,(vars q.1).length)

def signature (p : Plan) := p.choices.filterMap key

inductive Form (sig : List (Nat × Nat)) : P → Nat → Prop where
  | symbol : (i,n) ∈ sig → Form sig (.symbol i) n
  | app : Form sig f (n+1) → Form sig x 0 → Form sig (.app f x) n

def pattern (sig : List (Nat × Nat)) : P → Nat → Bool
  | .var _, n => n == 0
  | .symbol i, n => sig.contains (i,n)
  | .app f x, n => pattern sig f (n+1) && pattern sig x 0

variable {sig : List (Nat × Nat)} {x : P} {n : Nat}

theorem form_act (ok : pattern sig x n = true) (s : Sub) :
    Form sig (act s x) n ↔ ∀ i ∈ vars x, Form sig (s i) 0 := by
  induction x generalizing n with
  | var i =>
    simp only [pattern,beq_iff_eq] at ok
    simp [act,vars,ok]
  | symbol i =>
    simp only [pattern,List.contains_iff] at ok
    exact ⟨fun _ _ hi => (by cases hi),fun _ => .symbol ok⟩
  | app f x l r =>
    simp only [pattern,Bool.and_eq_true] at ok
    rw [act,vars,List.forall_mem_append,← l ok.1,← r ok.2]
    constructor
    · intro t
      cases t with | app left right => exact ⟨left,right⟩
    · exact fun h => .app h.1 h.2

theorem Form.closed (tree : Form sig x n) : Closed x := by
  induction tree <;> simp_all [Closed,vars]

-- Compare constructors modulo their local names and order. The output
-- choices supply the signature. Only input choices bind recursive fields.
private def scheme (ty : P) (q : Choice) :=
  decide (q.2 = ty) && decide (vars q.1).Nodup &&
  (head q.1).any fun i => decide (q.1 = ((vars q.1).map P.var).foldl P.app (.symbol i))

def homogeneous (p : Plan) :=
  let levels := p.fields.map Field.level
  let sig := signature p
  p.world.isEmpty &&
  ((head p.output).any fun i => decide (p.output = .symbol i)) &&
  decide (p.inputs = (List.range p.inputs.length).map P.var) &&
  decide ((p.axes.map Axis.input).Perm p.inputs) &&
  p.choices.all (scheme p.output) &&
  (p.fields.all fun f => f.args.isEmpty && decide (f.domain = p.output) &&
    term p.names.length true f.domain) &&
  p.axes.all fun a =>
    decide (a.domain = p.output) &&
    decide ((a.choices.filterMap key).Perm sig) &&
    a.choices.all fun q =>
      scheme p.output q && (vars q.1).all levels.contains

variable {p : Plan} {a : Axis} {xs : Row}

private structure Grammar (p : Plan) : Prop where
  fixed : ∀ u, act u p.output = p.output
  positions : (p.axes.map Axis.input).Perm ((List.range p.inputs.length).map P.var)
  domain : ∀ a ∈ p.axes, a.domain = p.output
  fields : ∀ f ∈ p.fields, f.domain = p.output
  constructors : ∀ a ∈ p.axes, (a.choices.filterMap key).Perm (signature p)
  rule : ∀ a ∈ p.axes, ∀ q ∈ a.choices,
    q.2 = p.output ∧ (vars q.1).Nodup ∧
    (∃ i, key q = some (i,(vars q.1).length) ∧
      q.1 = ((vars q.1).map P.var).foldl P.app (.symbol i)) ∧
    ∀ j ∈ vars q.1, ∃ f ∈ p.fields, direct p q f = true ∧ f.level = j

private theorem grammar (ok : homogeneous p = true) : Grammar p := by
  simp only [homogeneous,scheme,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff,Option.any_eq_true,and_assoc] at ok
  obtain ⟨_,⟨_,_,out⟩,inputs,positions,_,fields,axes⟩ := ok
  refine ⟨fun u => by rw [out,act],inputs ▸ positions,fun a ha => (axes a ha).1,
    fun f hf => (fields f hf).2.1,fun a ha => (axes a ha).2.1,?_⟩
  intro a ha q hq
  obtain ⟨ty,fresh,⟨i,h,shape⟩,slots⟩ := (axes a ha).2.2 q hq
  refine ⟨ty,fresh,⟨i,by simp [key,h],shape⟩,?_⟩
  intro j hj
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (slots j hj)
  obtain ⟨args,dom,named⟩ := fields f hf
  refine ⟨f,hf,?_,rfl⟩
  have closed : vars f.domain = [] := by rw [dom,out,vars]
  simp [direct,args,hj,closed,named]

theorem instantiate (u : Sub) (ids : List Nat) (t : P) :
    act u ((ids.map P.var).foldl P.app t) = (ids.map u).foldl P.app (act u t) := by
  induction ids generalizing t with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ih]
    rfl

private theorem allocate {ids : List Nat} (fresh : ids.Nodup) (len : xs.length = ids.length) :
    ∃ u : Sub, ids.map u = xs := by
  induction ids generalizing xs with
  | nil => exact ⟨P.var,by simp_all⟩
  | cons i ids ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨apart,tail⟩ := List.nodup_cons.mp fresh
      obtain ⟨u,eq⟩ := ih tail (Nat.succ.inj len)
      refine ⟨fun j => if j = i then x else u j,?_⟩
      rw [List.map_cons,if_pos rfl,← eq]
      refine congrArg (List.cons x) (List.map_congr_left fun j hj => ?_)
      exact if_neg (fun (hit : j = i) => apart (hit ▸ hj))

private theorem saturate {f : P} (fn : Form sig f xs.length)
    (trees : ∀ x ∈ xs, Form sig x 0) : Form sig (xs.foldl P.app f) 0 := by
  induction xs generalizing f with
  | nil => exact fn
  | cons x xs ih =>
    apply ih (.app fn (trees x (by simp)))
    exact fun y hy => trees y (List.mem_cons_of_mem _ hy)

private theorem fromCanonical {y} (g : Grammar p) (ha : a ∈ p.axes)
    (input : Canonical p a x y) : Form (signature p) x 0 := by
  induction input with
  | hyp h => contradiction
  | @node q u hq _ ih =>
    obtain ⟨_,_,⟨i,k,shape⟩,slots⟩ := g.rule a ha q hq
    rw [shape,instantiate]
    apply saturate
    · rw [List.length_map]
      exact .symbol ((g.constructors a ha).mem_iff.mp (List.mem_filterMap.mpr ⟨q,hq,k⟩))
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    obtain ⟨f,hf,field,rfl⟩ := slots j hj
    exact ih f hf field

-- Instantiate the constructor's own binder levels in field order.
-- Its sort can be independent of a scheduled relation's result sort.
theorem canonical_node {q : Choice} {ty : P} {i : Nat}
    (hq : q ∈ a.choices) (target : q.2 = ty)
    (shape : q.1 = ((vars q.1).map P.var).foldl P.app (.symbol i))
    (fresh : (vars q.1).Nodup) (len : xs.length = (vars q.1).length)
    (fields : ∀ f ∈ p.fields, f.domain = ty) (fixed : ∀ u, act u ty = ty)
    (args : ∀ v ∈ xs, Canonical p a v ty) :
    Canonical p a (xs.foldl P.app (.symbol i)) ty := by
  obtain ⟨u,assigned⟩ := allocate fresh len
  have node : Canonical p a (act u q.1) (act u q.2) := by
    apply CanonicalAt.node hq
    intro f hf field
    rw [fields f hf,fixed]
    apply args
    rw [← assigned]
    simp only [direct,Bool.and_eq_true,List.contains_iff] at field
    exact List.mem_map_of_mem field.1.1.2
  rw [shape,instantiate,assigned,act,target,fixed] at node
  exact node

-- Accumulate the rest of a curried application before selecting a
-- constructor. Its parameter levels need not be consecutive or ordered.
private theorem toCanonical (g : Grammar p) (ha : a ∈ p.axes)
    (tree : Form (signature p) x n) (len : xs.length = n)
    (args : ∀ v ∈ xs, Canonical p a v p.output) :
    Canonical p a (xs.foldl P.app x) p.output := by
  induction tree generalizing xs with
  | @symbol i n member =>
    obtain ⟨q,hq,k⟩ := List.mem_filterMap.mp ((g.constructors a ha).mem_iff.mpr member)
    obtain ⟨ty,fresh,⟨j,eq,shape⟩,_⟩ := g.rule a ha q hq
    rw [eq] at k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj k)
    exact canonical_node hq ty shape fresh len g.fields g.fixed args
  | @app f n x _ _ l r =>
    apply l (xs := x :: xs) (by simp [len])
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact r (xs := []) rfl (by simp)
    · exact args _ h

theorem form_input (ok : homogeneous p = true) (len : xs.length = p.inputs.length)
    (trees : ∀ x ∈ xs, Form (signature p) x 0) : Input p xs := by
  have g := grammar ok
  refine ⟨len,fun x h => (trees x h).closed,?_⟩
  intro a ha
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp (g.positions.mem_iff.mp (List.mem_map_of_mem ha))
  have bound : i < xs.length := len.symm ▸ List.mem_range.mp hi
  rw [← eq,g.domain a ha,g.fixed,act]
  simp only [assignment,List.getElem?_eq_getElem bound,Option.getD_some]
  exact toCanonical g ha (trees _ (List.getElem_mem bound)) (xs := []) rfl (by simp)

theorem input_form (ok : homogeneous p = true) (given : Input p xs) :
    ∀ x ∈ xs, Form (signature p) x 0 := by
  have g := grammar ok
  intro v hv
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hi
  have bound : i ∈ List.range p.inputs.length := List.mem_range.mpr (given.1 ▸ lt)
  obtain ⟨a,ha,hit⟩ := List.mem_map.mp (g.positions.mem_iff.mpr (List.mem_map_of_mem bound))
  have tree := given.2.2 a ha
  rw [hit,act] at tree
  simp only [assignment,hi,Option.getD_some] at tree
  exact fromCanonical g ha tree

#print axioms form_act
#print axioms form_input
#print axioms input_form
end No.Coverage.Schedule
