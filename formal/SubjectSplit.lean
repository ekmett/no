import DataView
import DataStep
import DataOrder
import RangeReplay

/- Invert a stalled equality before choosing a subject. The argument
   applies to common forward reducts of the two exposed terms. -/
namespace No.Eliminators.SubjectSplit
open Explicit (Raw)
open EventText (Join)

-- A numeral has no rule. A global may still be a data eliminator,
-- but it must not unfold by delta or be the registered quotient lift.
def stable (env : Prefix) : Raw → Prop
  | .atom i => env.body i = none ∧ ∀ c, env.quotient ≠ some (i,c)
  | .num _ => True
  | _ => False

def Rigid (env : Prefix) (t : Raw) :=
  stable env (spine t).1 ∧ ∀ i, (spine t).1 = .atom i → env.elim i = none


-- Each argument may reduce independently, without changing the head.
private inductive Keep (env : Prefix) (op : Raw) : Raw → Raw → Prop
  | root : Keep env op op op
  | app : Keep env op a b → Forward env x y → Keep env op (.app a x) (.app b y)

variable {env : Prefix} {op a b c : Raw}

private theorem Keep.refl (head : (spine a).1 = op) : Keep env op a a := by
  induction a with
  | app f x ih _ => exact .app (ih head) .refl
  | _ => rw [← head]; exact .root

private theorem Keep.trans (ab : Keep env op a b) (bc : Keep env op b c) : Keep env op a c := by
  induction ab generalizing c with
  | root => exact bc
  | app f x ih =>
    cases bc with
    | root => exact .app f x
    | app g y => exact .app (ih g) (.trans x y)

private theorem Keep.head (h : Keep env op a b) : (spine b).1 = (spine a).1 := by
  induction h with
  | root => rfl
  | app _ _ ih => exact ih

private theorem Keep.length (h : Keep env op a b) :
    (spine b).2.length = (spine a).2.length := by
  induction h <;> simp_all [spine]

-- The first change at the head must fire on a registered prefix.
-- Keep a possible argument suffix so the inversion is closed under app.
private def Fired (env : Prefix) (op a b : Raw) :=
  ∃ e s m lhs rhs suffix, op = .atom e ∧ env.elim e = some (s,m) ∧
    step s m e lhs = some rhs ∧ Keep env op a (apps lhs suffix) ∧
    Forward env (apps rhs suffix) b

private theorem invert (fixed : stable env op) (head : (spine a).1 = op)
    (red : Forward env a b) : Keep env op a b ∨ Fired env op a b := by
  induction red with
  | refl => exact .inl (.refl head)
  | trans _ bc l r =>
    rcases l head with same|⟨e,s,m,t,u,xs,id,hit,fire,pre,post⟩
    · rcases r (same.head.trans head) with next|⟨e,s,m,t,u,xs,id,hit,fire,pre,post⟩
      · exact .inl (same.trans next)
      · exact .inr ⟨e,s,m,t,u,xs,id,hit,fire,same.trans pre,post⟩
    · exact .inr ⟨e,s,m,t,u,xs,id,hit,fire,pre,.trans post bc⟩
  | @app _ _ _ y _ xy l _ =>
    rcases l head with same|⟨e,s,m,t,u,xs,id,hit,fire,pre,post⟩
    · exact .inl (.app same xy)
    · refine .inr ⟨e,s,m,t,u,xs ++ [y],id,hit,fire,?_,?_⟩
      · simpa [apps] using Keep.app pre xy
      · simpa [apps] using Forward.app post (Forward.refl (a:=y))
  | data hit fire =>
    obtain ⟨_,_,_,_,_,_,_,_,shape,_⟩ := step_shape fire
    have tag := head
    rw [shape,spine_apps] at tag
    exact .inr ⟨_,_,_,_,_,[],tag.symm,hit,fire,.refl head,.refl⟩
  | delta decl =>
    subst op
    simp [stable,spine,decl] at fixed
  | quotient reg =>
    subst op
    simp [stable,liftClass,spine_apps,spine,reg] at fixed
  | _ => subst op; contradiction

theorem Rigid.head (h : Rigid env a) (red : Forward env a b) :
    (spine b).1 = (spine a).1 := by
  rcases invert h.1 rfl red with same|⟨e,_,_,_,_,_,eq,hit,_⟩
  · exact same.head
  · rw [h.2 e eq] at hit
    contradiction

private theorem Keep.forward (keep : Keep env op a b) : Forward env a b := by
  induction keep with
  | root => exact .refl
  | app _ right ih => exact .app ih right

def call (e : Nat) (motive : Raw) (indices : List Raw) (subject handlers : Raw) :=
  Raw.app (.app (apps (.atom e) (motive :: indices)) subject) handlers

-- The same registered method table is used for inversion and replay.
-- Constructor declarations are opaque and distinct from reducing heads.
structure Registered (env : Prefix) (e : Nat) (s : Family) (m : Rule) : Prop where
  fixed : stable env (.atom e)
  tag : env.elim e = some (s,m)
  valid : validate s (generated s)
  rigid : ∀ c ∈ s.ctors, Rigid env (.atom c.1)

variable {s : Family} {e : Nat} {m : Rule} {u x h target : Raw} {js : List Raw}

-- No canonical-forms assumption about inhabitants of the data type.
-- Replacing just this subject by the constructor reproduces the original
-- common reduct, including reductions made in the motive and methods.
theorem demanded (reg : Registered env e s m) (arityOK : js.length = s.indices.length)
    (opponent : Rigid env target) (solved : Join env (call e u js x h) target) :
    ∃ (i : Nat) (c : Nat × Raw) (args : List Raw), s.ctors[i]? = some c ∧
      args.length = (telescope c.2).1.length ∧
      Forward env x (apps (.atom c.1) args) ∧
      Join env (call e u js (apps (.atom c.1) args) h) target := by
  obtain ⟨z,red,other⟩ := solved
  have headOf : (spine (call e u js x h)).1 = .atom e := by simp [call,spine,spine_apps]
  rcases invert reg.fixed headOf red with same|⟨e',s',m',lhs,rhs,tail,eq,tag,fire,pre,post⟩
  · have head : (spine target).1 = .atom e :=
      (opponent.head other).symm.trans (same.head.trans headOf)
    exact Option.noConfusion ((opponent.2 e head).symm.trans reg.tag)
  · cases eq
    rw [reg.tag] at tag
    cases tag
    obtain ⟨i,c,u',h',xs,fn,slot,arity,shape,_⟩ := step_shape fire
    have len := pre.length
    rw [shape] at len
    simp [spine_apps,spine,call] at len
    have valid := (admissible reg.valid).2.1 _ (List.mem_of_getElem? slot)
    obtain ⟨indices,eq,count,_⟩ := (direct_only valid).1
    have size : (indicesAt c xs).length = js.length := by
      simp [indicesAt,eq,spine_apps,spine,count,arityOK]
    have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
    subst tail
    rw [shape] at pre
    simp only [call,apps,List.foldl_nil,List.foldl_append,List.foldl_cons] at pre
    cases pre with
    | app f methods =>
      cases f with
      | app start subject =>
        refine ⟨i,c,xs,slot,arity,subject,z,?_,other⟩
        apply Forward.trans _ (.trans (.data reg.tag fire) post)
        simp only [call,shape,apps,List.foldl_append,List.foldl_cons,List.foldl_nil]
        exact .app (.app start.forward .refl) methods

-- The caller may demand several eliminations in succession. Only the
-- innermost family has to be enumerable. The others may have payloads.
inductive Demand (env : Prefix) : Raw → Raw → Prop
  | here {x} : Demand env x x
  | outer {e s m x y u h js} : Registered env e s m → List.length js = s.indices.length →
      Demand env x y →
      Demand env x (call e u js y h)

theorem Demand.force {y : Raw} (path : Demand env x y)
    (opponent : Rigid env target) (solved : Join env y target) :
    ∃ z, Rigid env z ∧ Forward env x z := by
  induction path generalizing target with
  | here =>
    obtain ⟨z,left,right⟩ := solved
    exact ⟨z,by unfold Rigid; rw [opponent.head right]; exact opponent,left⟩
  | outer reg arity _ ih =>
    obtain ⟨_,c,xs,slot,_,red,_⟩ := demanded reg arity opponent solved
    have rigid : Rigid env (apps (.atom c.1) xs) := by
      unfold Rigid
      rw [spine_apps]
      exact reg.rigid _ (List.mem_of_getElem? slot)
    exact ih rigid ⟨_,red,.refl⟩

-- visible contains the registered identities of the active clauses.
-- Ignore its order and repetitions. A missing slot blocks the split.
def choices (s : Family) (visible : List Nat) : Option (List Nat) :=
  if s.ctors.all (fun c =>
      (telescope c.2).1.isEmpty && visible.contains c.1) then
    some (s.ctors.map Prod.fst)
  else none

variable {visible slots : List Nat}

theorem choices_iff : choices s visible = some slots ↔
    (∀ c ∈ s.ctors, (telescope c.2).1 = [] ∧ c.1 ∈ visible) ∧
    s.ctors.map Prod.fst = slots := by
  unfold choices
  split <;> simp_all [List.all_eq_true] <;> grind

private theorem branch (reg : Registered env e s m) (ok : choices s visible = some slots)
    (arity : js.length = s.indices.length)
    (opponent : Rigid env target) (solved : Join env (call e u js x h) target) :
    ∃ id ∈ slots, Forward env x (.atom id) ∧ Join env (call e u js (.atom id) h) target := by
  obtain ⟨_,c,args,slot,len,red,replay⟩ := demanded reg arity opponent solved
  have mem := List.mem_of_getElem? slot
  obtain ⟨active,rfl⟩ := choices_iff.mp ok
  rw [(active c mem).1] at len
  have empty : args = [] := List.length_eq_zero_iff.mp len
  subst args
  exact ⟨c.1,List.mem_map_of_mem mem,red,replay⟩

theorem enumerate (reg : Registered env e s m) (ok : choices s visible = some slots)
    (arity : js.length = s.indices.length) {y} (path : Demand env (call e u js x h) y)
    (opponent : Rigid env target) (solved : Join env y target) :
    ∃ id ∈ slots, Forward env x (.atom id) := by
  obtain ⟨z,rigid,red⟩ := path.force opponent solved
  obtain ⟨id,mem,subj,_⟩ := branch reg ok arity rigid ⟨z,red,.refl⟩
  exact ⟨id,mem,subj⟩

-- When one wire occurs elsewhere, its other obligations must remain
-- valid under reduction. No converse assumption about solving a branch.
theorem exhaustive (reg : Registered env e s m) (ok : choices s visible = some slots)
    (valid : Raw → Prop)
    (replace : ∀ a b, Forward env a b → valid a → valid b)
    (reason : ∀ a, valid a → ∃ u js h y t, List.length js = s.indices.length ∧
      Demand env (call e u js a h) y ∧ Rigid env t ∧ Join env y t) :
    (∃ a, valid a) ↔ ∃ id ∈ slots, valid (.atom id) := by
  constructor
  · rintro ⟨a,hit⟩
    obtain ⟨_,_,_,_,_,arity,path,opponent,solved⟩ := reason _ hit
    obtain ⟨id,mem,red⟩ := enumerate reg ok arity path opponent solved
    exact ⟨id,mem,replace _ _ red hit⟩
  · rintro ⟨id,_,hit⟩
    exact ⟨_,hit⟩

-- Unused names cannot make up for a missing constructor. Constructor
-- IDs, rather than visible aliases or the selected branch result,
-- determine the ordinal.
theorem table (valid : validate s (generated s)) (ok : choices s visible = some slots) :
    slots ≠ [] ∧ slots.Nodup ∧ slots ⊆ visible := by
  obtain ⟨active,rfl⟩ := choices_iff.mp ok
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at valid
  refine ⟨?_,(List.nodup_cons.mp valid.1.1.1.1.2).2,?_⟩
  · simpa using valid.1.1.1.1.1
  · intro id hit
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hit
    exact (active c mem).2

private theorem representative (reg : Registered env e s m) (ok : choices s visible = some slots)
    {id : Nat} (mem : id ∈ slots) : Rigid env (.atom id) := by
  rw [←(choices_iff.mp ok).2] at mem
  obtain ⟨c,hit,rfl⟩ := List.mem_map.mp mem
  exact reg.rigid _ hit

private theorem equal_atoms {i j : Nat} (a : Rigid env (.atom i)) (b : Rigid env (.atom j))
    (same : Join env (.atom i) (.atom j)) : i = j := by
  obtain ⟨_,x,y⟩ := same
  exact Raw.atom.inj ((a.head x).symm.trans (b.head y))

-- Distinct addresses name nonconvertible representatives even if
-- the methods at those positions produce the same answer.
theorem disjoint (reg : Registered env e s m)
    (ok : choices s visible = some slots) {i j a b : Nat}
    (left : slots[i]? = some a) (right : slots[j]? = some b)
    (same : Join env (.atom a) (.atom b)) : i = j := by
  have eq := equal_atoms (representative reg ok (List.mem_of_getElem? left))
    (representative reg ok (List.mem_of_getElem? right)) same
  cases eq
  obtain ⟨li,l⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨rj,r⟩ := List.getElem?_eq_some_iff.mp right
  have pair := List.pairwise_iff_getElem.mp (table reg.valid ok).2.1
  rcases Nat.lt_trichotomy i j with lt|h|gt
  · exact (pair i j li rj lt (l.trans r.symm)).elim
  · exact h
  · exact (pair j i rj li gt (r.trans l.symm)).elim

-- A fixed opposing comparison needs no substitution closure premise
-- for itself. The separate residual may inspect the subject elsewhere.
theorem direct (reg : Registered env e s m) (ok : choices s visible = some slots)
    (arity : js.length = s.indices.length) (opponent : Rigid env target) (rest : Raw → Prop)
    (respects : ∀ a b, Forward env a b → rest a → rest b) :
    (∃ x, Join env (call e u js x h) target ∧ rest x) ↔
    (∃ id ∈ slots, Join env (call e u js (.atom id) h) target ∧ rest (.atom id)) := by
  constructor
  · rintro ⟨x,solved,other⟩
    obtain ⟨id,mem,red,replay⟩ := branch reg ok arity opponent solved
    exact ⟨id,mem,replay,respects _ _ red other⟩
  · rintro ⟨_,_,hit⟩
    exact ⟨_,hit⟩

-- The interval is attached to the registered position. In range mode
-- floor rounding can give neighboring children different widths.
theorem partition (valid : validate s (generated s)) (ok : choices s visible = some slots)
    (limit : slots.length ≤ 2^30) {w : RangeBound.Window}
    (room : 2^30 < w.high-w.low) (i : Nat) :
    let r : RangeBound.Request := ⟨slots.length,[],i⟩
    r.valid ∧ RangeBound.Partition slots.length w.low w.high (r.boundary w) := by
  intro r
  have pos := List.length_pos_iff.mpr (table valid ok).1
  have ready : r.valid := by simp [r,RangeBound.Request.valid,pos,limit]
  exact ⟨ready,r.partition ready room⟩

-- Expose aliases and normalize supported natural indices on both sides.
-- Equal keys justify conversion, never a backwards reduction.
def canonical (env : Prefix) (fuel : Nat) (t : Raw) :=
  EventText.indexKey (aliases env fuel t)

-- An indexed caller can agree with the target through a different
-- spelling of just its indices. Keep the same representative across
-- the split. This does not require confluence of Forward.
def Aligned (env : Prefix) (e : Nat) (u : Raw) (js : List Raw) (x h target : Raw) :=
  ∃ fuel ks, js.map (canonical env fuel) = List.map (canonical env fuel) ks ∧
    Join env (call e u ks x h) target

theorem aligned (reg : Registered env e s m) (ok : choices s visible = some slots)
    (arity : js.length = s.indices.length) (opponent : Rigid env target) (rest : Raw → Prop)
    (respects : ∀ a b, Forward env a b → rest a → rest b) :
    (∃ x, Aligned env e u js x h target ∧ rest x) ↔
    (∃ id ∈ slots, Aligned env e u js (.atom id) h target ∧ rest (.atom id)) := by
  constructor
  · rintro ⟨x,⟨fuel,ks,same,solved⟩,extra⟩
    have len : ks.length = s.indices.length := by
      simpa [arity] using (congrArg List.length same).symm
    obtain ⟨id,mem,replay,other⟩ :=
      (direct reg ok len opponent rest respects).mp ⟨x,solved,extra⟩
    exact ⟨id,mem,⟨fuel,ks,same,replay⟩,other⟩
  · rintro ⟨_,_,hit⟩
    exact ⟨_,hit⟩

private theorem toward (red : Forward env a b) (fuel : Nat) (xs : List Raw) :
    Forward env (apps a xs) (apps b (xs.map (canonical env fuel))) := by
  induction xs generalizing a b with
  | nil => exact red
  | cons x _ ih =>
    exact ih (.app red (.trans (aliases_forward ..) (EventText.indexKey_forward ..)))

-- Even a failed branch has a definite position. Only the matching
-- caller can use conversion to dispatch on the declared result indices.
theorem dispatch (reg : Registered env e s m) (ok : choices s visible = some slots)
    {i name : Nat} (entry : slots[i]? = some name) (u h : Raw) :
    ∃ (c : Nat × Raw) (method ty : Raw), s.ctors[i]? = some c ∧ c.1 = name ∧
      Eliminators.project h i (s.ctors.map (arm m s.id s.indices.length)) = some (method,ty) ∧
      ∀ js fuel, List.map (canonical env fuel) js = (indicesAt c []).map (canonical env fuel) →
        EventText.CaseReduction env (call e u js (.atom name) h)
          (call e u (indicesAt c []) (.atom name) h) method := by
  have distinct := (table reg.valid ok).2.1
  obtain ⟨active,rfl⟩ := choices_iff.mp ok
  rw [List.getElem?_map] at entry
  obtain ⟨c,slot,rfl⟩ := Option.map_eq_some_iff.mp entry
  have args := (active c (List.mem_of_getElem? slot)).1
  obtain ⟨method,selected,done⟩ := EventText.contractAt (key:=id) (is:=indicesAt c []) (xs:=[])
    distinct slot (by simp [args]) rfl m e u h
  refine ⟨c,method,_,slot,rfl,selected,?_⟩
  intro js fuel same
  refine ⟨⟨call e u (js.map (canonical env fuel)) (.atom c.1) h,?_,?_⟩,.data reg.tag ?_⟩
  · exact .app (.app (toward .refl fuel js) .refl) .refl
  · rw [same]
    exact .app (.app (toward .refl fuel (indicesAt c [])) .refl) .refl
  · simpa [step,arguments,children,args,apps,call] using done

open EventText (DataBlock objectKey actual_slot)
theorem installed (d : DataBlock) :
    Registered (EventText.installed [d]) (objectKey d.caseSlot) d.family .simple := by
  refine ⟨by simp [stable,EventText.installed],EventText.case_present (by simp) (by simp),
    d.valid_products,?_⟩
  intro c member
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_,_,actual,rfl⟩ := actual_slot slot
  have before := (List.getElem?_eq_some_iff.mp actual).choose
  have ne : objectKey d.caseSlot ≠ objectKey (d.first+i) := by
    unfold objectKey DataBlock.caseSlot
    omega
  simp [Rigid,stable,spine,EventText.installed,ne]

-- A neutral self-comparison can have a solution outside every branch.
-- Excluding a nonconstructor here would lose that solution.
theorem neutral (reg : Registered env e s m) (ok : choices s visible = some slots)
    {id : Nat} (opaqueValue : Rigid env (.atom id)) (other : id ∉ slots) (u h) :
    Join env (call e u js (.atom id) h) (call e u js (.atom id) h) ∧
    ¬∃ key ∈ slots, Join env (.atom id) (.atom key) := by
  refine ⟨⟨_,.refl,.refl⟩,?_⟩
  rintro ⟨key,mem,eq⟩
  exact other ((equal_atoms opaqueValue (representative reg ok mem) eq).symm ▸ mem)

-- Uniform requests use no proof labels. Every local unit, including
-- those assigned to eventual failures, belongs to one of these slots.
theorem allocated (valid : validate s (generated s)) (ok : choices s visible = some slots)
    (limit : slots.length ≤ 2^30) {w : RangeBound.Window}
    (room : 2^30 < w.high-w.low) :
    let n := slots.length
    let cut := RangeBound.uniform n w.low w.high
    ((List.range n).map (fun i => cut (i+1) - cut i)).sum = w.high - w.low ∧
    ∀ addr, w.low ≤ addr → addr < w.high →
      ∃ id ∈ visible, slots[RangeBound.locate n cut addr]? = some id := by
  intro n cut
  have part : RangeBound.Partition n w.low w.high cut := (partition valid ok limit room 0).2
  have prefixSum (j : Nat) (inside : j ≤ n) :
      ((List.range j).map (fun i => cut (i+1) - cut i)).sum + w.low = cut j := by
    induction j with
    | zero => simpa using part.first.symm
    | succ j ih =>
      specialize ih (by omega)
      have := part.rises j inside
      rw [List.range_succ,List.map_append,List.sum_append_nat,List.map_singleton,List.sum_cons,List.sum_nil]
      omega
  constructor
  · have hit := prefixSum n (Nat.le_refl _)
    rw [part.last] at hit
    omega
  · intro addr lo hi
    obtain ⟨bound,_⟩ := part.located lo hi
    exact ⟨_,(table valid ok).2.2 (List.getElem_mem bound),List.getElem?_eq_getElem bound⟩

-- Inspect the actual alias-normalized spine on neutral slots. Recognition
-- still needs a separate registration at the very same declaration ID.
open Coverage (P)
open Coverage.DataView (allowed raw)

def view (g : Graph.Table) (stop count : Nat) (source : P) : Option (Nat × Nat × Nat) :=
  let σ := g.signature stop
  if allowed g stop count false source then
    match aliases σ.env σ.fuel (raw source) with
    | .app (.app f (.var i)) _ =>
      match spine f with
      | (.atom e,_ :: indices) => if i < count then some (e,indices.length,i) else none
      | _ => none
    | _ => none
  else none

theorem aliases_eq {env' : Prefix} (same : env.body = env'.body) (n : Nat) (t : Raw) :
    aliases env n t = aliases env' n t := by
  have head (k : Nat) (x : Raw) : expose env k x = expose env' k x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => simp only [expose,same,ih]
  induction t <;> simp_all only [aliases]

-- An actual argument can differ in spelling from its representative.
-- Match the exposed comparison in the same declaration prefix, with
-- the registered case operators available for subsequent reductions.
theorem through_view {g : Graph.Table} {stop i : Nat} {source : P}
    {args : List Raw}
    (scopeOK : g.scoped) (bodies : env.body = (g.signature stop).env.body)
    (inputs : Coverage.DataView.Nonlambda
      (args.map (aliases (g.signature stop).env (g.signature stop).fuel)))
    (seen : view g stop args.length source = some (e,s.indices.length,i)) (slot : args[i]? = some x)
    (reg : Registered env e s m) (ok : choices s visible = some slots)
    {y} (path : Demand env (aliases (g.signature stop).env (g.signature stop).fuel
      (instantiate args 0 (raw source))) y)
    (opponent : Rigid env target) (solved : Join env y target) :
    ∃ id ∈ slots, Forward env x (.atom id) := by
  simp only [view] at seen
  split at seen <;> try contradiction
  rename_i entered
  split at seen <;> try contradiction
  rename_i f arg h shape
  split at seen <;> try contradiction
  rename_i op u indices picked
  split at seen <;> try contradiction
  obtain ⟨rfl,length,rfl⟩ := by simpa using seen
  have rebuild : f = apps (.atom op) (u::indices) := by rw [←spine_eq f,picked]
  rw [Coverage.DataView.commute scopeOK inputs entered,shape,rebuild] at path
  simp only [instantiate,Nat.not_lt_zero,↓reduceIte,Nat.sub_zero,lift_zero,
    Eliminators.read,List.getElem?_map,slot,Option.map_some,Option.getD_some,
    instantiate_apps,List.map_cons] at path
  obtain ⟨id,mem,red⟩ := enumerate reg ok (by simpa using length) path opponent solved
  refine ⟨id,mem,.trans ?_ red⟩
  rw [← aliases_eq bodies]
  exact aliases_forward ..

#print axioms demanded
#print axioms choices_iff
#print axioms enumerate
#print axioms exhaustive
#print axioms direct
#print axioms table
#print axioms disjoint
#print axioms allocated
#print axioms aligned
#print axioms dispatch
#print axioms installed
#print axioms neutral
#print axioms through_view
end No.Eliminators.SubjectSplit
