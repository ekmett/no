import EliminatorScope

/- A single principal computation at a saturated constructor. All
   substitutions use the mixed LF index space. Actuals may be open.
   The equalities below are syntactic, before any conversion. -/
namespace No.Eliminators
open Explicit (Raw)

-- Newest field first, as in the environment used by case_step.
def read (env : List Raw) (i : Nat) := env[i]?.getD (.var (i-env.length))

def instantiate (env : List Raw) (d : Nat) : Raw → Raw
  | .var i => if i < d then .var i else lift d 0 (read env (i-d))
  | .pi q a b => .pi q (instantiate env d a) (instantiate env (d+1) b)
  | .lam b => .lam (instantiate env (d+1) b)
  | .proj s x => .proj s (instantiate env d x)
  | .inj s x => .inj s (instantiate env d x)
  | .neg x => .neg (instantiate env d x)
  | .app x y => .app (instantiate env d x) (instantiate env d y)
  | .ann x y => .ann (instantiate env d x) (instantiate env d y)
  | .both x y => .both (instantiate env d x) (instantiate env d y)
  | .pair x y => .pair (instantiate env d x) (instantiate env d y)
  | .cut x y => .cut (instantiate env d x) (instantiate env d y)
  | .counter x y => .counter (instantiate env d x) (instantiate env d y)
  | .unpack x y => .unpack (instantiate env d x) (instantiate env d y)
  | .cases s l r => .cases (instantiate env d s) (instantiate env d l) (instantiate env d r)
  | t => t

@[simp] theorem lift_zero (d : Nat) (t : Raw) : lift 0 d t = t := by
  induction t generalizing d <;> simp_all [lift]

private theorem read_append (a b : List Raw) (i : Nat) :
    read (a ++ b) (i+a.length) = read b i := by
  have le : a.length ≤ i + a.length := by omega
  simp [read,List.getElem?_append_right le,show i+a.length-(a.length+b.length) = i-b.length by omega]

theorem cancel_lift (a b : List Raw) (d : Nat) (t : Raw) :
    instantiate (a ++ b) d (lift a.length d t) = instantiate b d t := by
  induction t generalizing d with
  | var i =>
    by_cases h : i < d
    · simp [lift,instantiate,h]
    · simp [lift,instantiate,h,show ¬i+a.length < d by omega,
        show i+a.length-d = i-d+a.length by omega,read_append]
  | _ => simp_all [lift,instantiate]

theorem lift_comp (t : Raw) (a b i k : Nat) (h : k ≤ b) :
    lift a (i+k) (lift b i t) = lift (b+a) i t := by
  induction t generalizing i with
  | var j =>
    by_cases lo : j < i
    · simp [lift,lo,show j < i+k by omega]
    · simp [lift,lo,show ¬j+b < i+k by omega,Nat.add_assoc]
  | _ => simp_all [lift,show ∀ i, i+k+1 = i+1+k by omega]

private theorem empty (t : Raw) (d : Nat) : instantiate [] d t = t := by
  induction t generalizing d with
  | var i =>
    by_cases h : i < d
    · simp [instantiate,h]
    · simp [instantiate,h,read,lift,show i-d+d = i by omega]
  | _ => simp_all [instantiate]

-- The substitution reducer removes the newest local first, weakening
-- its replacement across the locals yet to be removed. The open
-- variables of that replacement must survive the remaining substitutions.
private theorem insert (env : List Raw) (x t : Raw) (d : Nat) :
    instantiate env d (instantiate [lift env.length 0 x] d t) =
      instantiate (x::env) d t := by
  induction t generalizing d with
  | var i =>
    by_cases lo : i < d
    · simp [instantiate,lo]
    by_cases same : i = d
    · subst i
      simp only [instantiate,Nat.lt_irrefl,if_false,Nat.sub_self,read,List.getElem?_cons_zero,
        Option.getD_some]
      have swap : lift d 0 (lift env.length 0 x) = lift env.length d (lift d 0 x) := by
        exact (lift_comp x d env.length 0 0 (by omega)).trans
          (by rw [Nat.add_comm env.length d]; simpa using (lift_comp x env.length d 0 d (by omega)).symm)
      rw [swap]
      simpa only [List.append_nil,empty] using cancel_lift env [] d (lift d 0 x)
    · obtain ⟨j,e⟩ : ∃ j, i = d+j+1 := ⟨i-d-1,by omega⟩
      subst i
      simp [instantiate,read,lift,lo,show d+j+1-d=j+1 by omega,
        show ¬j+d < d by omega,show j+1-(env.length+1) = j-env.length by omega]
  | _ => simp_all [instantiate]

-- Beta removes the oldest argument before the younger binders open.
-- Its replacement must survive their later simultaneous substitution.
theorem instantiate_last (env : List Raw) (x t : Raw) (d : Nat) :
    instantiate env d (instantiate [x] (d+env.length) t) =
      instantiate (env ++ [x]) d t := by
  induction t generalizing d with
  | var i =>
    by_cases low : i < d
    · simp [instantiate,low,show i < d+env.length by omega]
    by_cases present : i < d+env.length
    · have hit : i-d < env.length := by omega
      simp [instantiate,low,present,read,List.getElem?_append_left hit,hit]
    by_cases last : i = d+env.length
    · subst i
      simp [instantiate,read,low]
      have skip := cancel_lift env [] d (lift d 0 x)
      rw [show lift env.length d (lift d 0 x) = lift (d+env.length) 0 x by
        simpa using lift_comp x env.length d 0 d (by omega)] at skip
      simpa only [List.append_nil,empty] using skip
    · obtain ⟨j,rfl⟩ : ∃ j, i = d+env.length+j+1 := ⟨i-(d+env.length)-1,by omega⟩
      simp [instantiate,read,lift,low,present,show d+env.length+j+1-(d+env.length)=j+1 by omega,
        show d+env.length+j+1-d=env.length+j+1 by omega,show ¬j+(d+env.length) < d by omega,
        show j+(d+env.length)-d=j+env.length by omega]
  | _ => simp_all [instantiate,show ∀ j, j+env.length+1 = j+1+env.length by omega]

def serial : List Raw → Raw → Raw
  | [], t => t
  | x::xs,t => serial xs (instantiate [lift xs.length 0 x] 0 t)

theorem serial_parallel (env : List Raw) (t : Raw) :
    serial env t = instantiate env 0 t := by
  induction env generalizing t with
  | nil => exact (empty ..).symm
  | cons x xs ih => rw [serial,ih,insert]

theorem agree {a b d t} (h : ∀ i, Ref.bound i ∈ refs d t → read a i = read b i) :
    instantiate a d t = instantiate b d t := by
  induction t generalizing d with
  | var i =>
    by_cases late : i < d
    · simp [instantiate,late]
    · simp [instantiate,late,h (i-d) (by simp [refs,late])]
  | _ => simp_all [instantiate,refs,or_imp,forall_and]

theorem Scoped.instantiate_fixed {t d} (h : Scoped d t) (env : List Raw) :
    instantiate env d t = t :=
  Eq.trans (agree (b:=[]) (fun i mem => (h.no_bound i mem).elim)) (empty t d)

theorem only_prefix {xs t} (h : Scoped (List.length xs) t) (outer : List Raw) :
    instantiate (xs ++ outer) 0 t = instantiate xs 0 t := by
  apply agree
  intro i mem
  have bound := h i mem
  simp [read,List.getElem?_append_left bound,List.getElem?_eq_getElem bound]

theorem instantiate_apps_at (env : List Raw) (d : Nat) (f : Raw) (args : List Raw) :
    instantiate env d (apps f args) =
      apps (instantiate env d f) (args.map (instantiate env d)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a args ih => exact ih (.app f a)

theorem instantiate_apps (env : List Raw) (f : Raw) (args : List Raw) :
    instantiate env 0 (apps f args) =
      apps (instantiate env 0 f) (args.map (instantiate env 0)) :=
  instantiate_apps_at env 0 f args

private theorem get (env : List Raw) (i : Nat) (a : Raw) (h : env[i]? = some a) :
    instantiate env 0 (.var i) = a := by simp [instantiate,read,h]

theorem instantiate_variables (xs newer older : List Raw) :
    (variables xs.length newer.length).map (instantiate (newer ++ xs.reverse ++ older) 0) = xs := by
  apply List.ext_getElem (by simp [variables])
  intro i hi bound
  simp only [variables,List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
  apply get
  rw [List.append_assoc,List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel]
  have inside : xs.length-1-i < xs.reverse.length := by simp; omega
  rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside,List.getElem_reverse]
  simp [show xs.length-1-(xs.length-1-i) = i by omega]

theorem subject_at (s : Family) (p : Raw) {is : List Raw}
    (len : is.length = s.indices.length) :
    instantiate (is.reverse ++ [p]) 0 s.subject = apps (.atom s.id) is := by
  rw [Family.subject,← len,instantiate_apps]
  exact congrArg (apps (.atom s.id)) (instantiate_variables is [] [p])

def conclusion (m : Rule) (p : Raw) (is : List Raw) (x : Raw) :=
  if m = .simple then p else Raw.app (apps p is) x

-- A fully applied product is instantiated with its arguments in reverse
-- order. Here is the motive, its indices, subject, and algebra.
def resultAt (ty p : Raw) (is : List Raw) (x h : Raw) :=
  instantiate ([h,x] ++ is.reverse ++ [p]) 0 (telescope ty).2

theorem result_at {s m ty} (decl : ty = generated s m) (p x h : Raw)
    (is : List Raw) (len : is.length = s.indices.length) :
    resultAt ty p is x h = conclusion m p is x := by
  have ends : (telescope ty).2 = result s.indices.length m := by
    rw [decl,generated]
    generalize (_ ++ _ : Telescope) = bs
    induction bs with
    | nil => cases m <;> rfl
    | cons b bs ih =>
      change (telescope (.pi b.1 b.2 (products bs _))).2 = _
      exact ih
  have motive := get ([h,x] ++ is.reverse ++ [p]) (is.length+2) p (by
    rw [List.getElem?_append_right (by simp)]
    simp)
  rw [resultAt,ends,← len]
  unfold result conclusion
  split
  · exact motive
  · rw [instantiate,instantiate_apps,motive]
    exact congr (congrArg Raw.app (congrArg (apps p) (instantiate_variables is [h,x] [p]))) (get _ 1 x (by simp))

-- A branch sits inside the motive, the indices and the scrutinee.
-- Auxiliary hypotheses are supplied after all constructor fields.
def outer (p : Raw) (is : List Raw) (x : Raw) := (x :: is.reverse) ++ [p]

private theorem motive_at (more : List Raw) (p : Raw) (is : List Raw) (x : Raw) :
    instantiate (more ++ outer p is x) 0 (.var (is.length+1+more.length)) = p := by
  apply get
  rw [List.getElem?_append_right (by omega)]
  simp [outer]

private theorem index_at {xs : List Raw} (newer older : List Raw) {i : Nat} {a : Raw}
    (inside : xs[i]? = some a) :
    instantiate (newer ++ xs.reverse ++ older) 0 (.var (xs.length+newer.length-i-1)) = a := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp inside
  apply get
  rw [List.append_assoc,List.getElem?_append_right (by omega)]
  have less : xs.length + newer.length - i - 1 - newer.length < xs.reverse.length := by
    rw [List.length_reverse]; omega
  rw [List.getElem?_append_left less,List.getElem?_eq_getElem less,List.getElem_reverse]
  simp [show xs.length - 1 - (xs.length + newer.length - i - 1 - newer.length) = i by omega]

-- Only the prefix preceding this field can occur in one of its indices.
theorem field_prefix {xs : List Raw} (newer older : List Raw) {i : Nat} {t : Raw}
    (bound : i ≤ xs.length) (scope : Scoped i t) :
    instantiate (newer ++ xs.reverse ++ older) 0 (lift (xs.length+newer.length-i) 0 t) =
      instantiate (xs.take i).reverse 0 t := by
  have len : (newer ++ (xs.drop i).reverse).length = xs.length+newer.length-i := by
    simp; omega
  have env : newer ++ xs.reverse ++ older =
      (newer ++ (xs.drop i).reverse) ++ ((xs.take i).reverse ++ older) := by
    rw [← List.append_assoc _ _ older, List.append_assoc newer (xs.drop i).reverse,
      ← List.reverse_append,List.take_append_drop]
  rw [env,← len,cancel_lift,only_prefix]
  simpa [List.length_take,Nat.min_eq_left bound] using scope

theorem field_domain {f n q a} (m : Rule) (args extra : List Raw)
    (ok : fieldOK f n args.length a = true) :
    let row := splitField m f ((q,a),args.length)
    instantiate (args.reverse ++ extra) 0 row.1.2 = instantiate args.reverse 0 a := by
  have same : (splitField m f ((q,a),args.length)).1.2 = a := by
    unfold splitField; split <;> rfl
  simp only [same]
  apply only_prefix
  rw [List.length_reverse]
  exact field_scoped ok

-- A handler tuple for the parent has the same type at every child.
theorem reuse_handlers {s types} (ok : validate s types = true) (m p x y)
    {is js : List Raw} (left : is.length = s.indices.length) (right : js.length = s.indices.length) :
    instantiate (outer p is x) 0 (handlers s m) =
    instantiate (outer p js y) 0 (handlers s m) := by
  apply agree
  intro i mem
  rw [handler_refs m (admissible ok).2.1 i mem]
  have l := motive_at [] p is x
  have r := motive_at [] p js y
  simpa [instantiate,left,right] using l.trans r.symm

def childArgs (xs : List Raw) (c : Child) :=
  c.indices.map (instantiate (xs.take c.level).reverse 0)

-- Apply the generated IH domain to the open arguments of the selected
-- arm. It asks for precisely the result of a new call on this child.
theorem recursive_domain {s types q a i c}
    (accepted : validate s types = true)
    (ok : fieldOK s.id s.indices.length i a = true)
    (child : (splitField .induction s.id ((q,a),i)).2 = some c)
    (xs previous : List Raw) (p subject h x : Raw) (is : List Raw)
    (len : is.length = s.indices.length) (actual : xs[i]? = some x) :
    let ih := hypothesis s.indices.length xs.length c previous.length
    c.level = i ∧ ih.1 = q ∧
    instantiate (xs.take i).reverse 0 a =
      instantiate ((childArgs xs c).reverse ++ [p]) 0 s.subject ∧
    instantiate (previous.reverse ++ xs.reverse ++ outer p is subject) 0 ih.2 =
      resultAt (types .induction) p (childArgs xs c) x h := by
  have lt := (List.getElem?_eq_some_iff.mp actual).1
  cases e : direct s.id a <;> simp [splitField,e] at child
  rename_i indices
  subst c
  obtain ⟨arity,free⟩ := (show indices.length = s.indices.length ∧
      ∀ z ∈ indices, Independent s.id i z by
    simpa [fieldOK,e,indicesOK,List.all_eq_true,clean_iff] using ok)
  have field : a = apps (.atom s.id) indices := by
    unfold direct at e
    split at e
    · rename_i head
      cases e; rw [← head,spine_eq]
    · contradiction
  refine ⟨rfl,rfl,?_,?_⟩
  · rw [subject_at s p (by simp [childArgs,arity]),field,instantiate_apps]; rfl
  · rw [result_at ((admissible accepted).2.2 .induction).1 _ _ _ _ (by simp [childArgs,arity])]
    have op := motive_at (previous.reverse ++ xs.reverse) p is subject
    simp only [List.length_append,List.length_reverse,len] at op
    rw [show s.indices.length+1+(previous.length+xs.length) =
        s.indices.length+1+xs.length+previous.length by omega] at op
    have arg := index_at previous.reverse (outer p is subject) actual
    rw [List.length_reverse] at arg
    simp only [hypothesis]
    rw [instantiate,instantiate_apps,op,arg]
    simp only [conclusion,childArgs,List.map_map,if_neg (by decide : Rule.induction ≠ .simple)]
    apply congrArg (fun zs => Raw.app (apps p zs) x)
    apply List.map_congr_left
    intro z mem
    simpa only [List.length_reverse,Function.comp_apply] using
      field_prefix previous.reverse (outer p is subject) (Nat.le_of_lt lt) (t:=z) (free z mem).2

def children (m : Rule) (f : Nat) (c : Nat × Raw) :=
  ((telescope c.2).1.zipIdx.map (splitField m f)).filterMap Prod.snd

def indicesAt (c : Nat × Raw) (xs : List Raw) :=
  (spine (telescope c.2).2).2.map (instantiate xs.reverse 0)

def recurse (elim : Nat) (p h : Raw) (xs : List Raw) (c : Child) :=
  let values := c.indices.map (serial (xs.take c.level).reverse)
  apps (.atom elim) ([p] ++ values ++ [xs[c.level]?.getD .universe,h])

def arguments (m : Rule) (f elim : Nat) (c : Nat × Raw) (p h : Raw) (xs : List Raw) :=
  xs ++ (children m f c).map (recurse elim p h xs)

-- All calls in this spine are on actual fields. In particular recurse's
-- fallback for a malformed external spine is unreachable here.
theorem child_bound {c : Nat × Raw} {xs : List Raw} {m f child}
    (arity : xs.length = (telescope c.2).1.length)
    (mem : child ∈ children m f c) :
    ∃ x, xs[child.level]? = some x := by
  obtain ⟨r,mr,h⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨⟨q,a⟩,i⟩,bi,rfl⟩ := List.mem_map.mp mr
  cases m <;> cases e : direct f a <;> simp [splitField,e] at h
  subst child
  have bound : i < xs.length := by simpa [arity] using (List.mem_zipIdx bi).2.1
  exact ⟨_,List.getElem?_eq_getElem bound⟩

def CallMatches (s : Family) (types : Rule → Raw) (m : Rule) (elim : Nat) (c : Nat × Raw)
    (d : Child) (p h : Raw) (xs written : List Raw) : Prop :=
    let js := childArgs xs d
    let subject := apps (.atom c.1) xs
    let env := outer p written subject
    m = .induction ∧ ∃ x a, xs[d.level]? = some x ∧
      ((d.grade,a),d.level) ∈ (telescope c.2).1.zipIdx ∧
      instantiate (xs.take d.level).reverse 0 a =
        instantiate (js.reverse ++ [p]) 0 s.subject ∧
      recurse elim p h xs d = apps (.atom elim) ([p] ++ js ++ [x,h]) ∧
      instantiate env 0 (handlers s m) = instantiate (outer p js x) 0 (handlers s m) ∧
      ∀ previous : List Raw, instantiate (previous.reverse ++ xs.reverse ++ env) 0
          (hypothesis s.indices.length xs.length d previous.length).2 =
        resultAt (types m) p js x h

-- Every extra argument generated by the step uses the same algebra
-- and the child's instantiated family indices. Even an earlier IH
-- that is itself open cannot be captured in a later IH domain.
theorem calls_match {s types c m d} (accepted : validate s types = true)
    (member : c ∈ s.ctors) (xs : List Raw)
    (arity : xs.length = (telescope c.2).1.length)
    (mem : d ∈ children m s.id c) (elim : Nat) (p h : Raw) (written : List Raw)
    (len : written.length = s.indices.length) :
    CallMatches s types m elim c d p h xs written := by
  obtain ⟨x,actual⟩ := child_bound arity mem
  have ok := (admissible accepted).2.1 c member
  obtain ⟨_,rm,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨⟨q,a⟩,i⟩,bi,rfl⟩ := List.mem_map.mp rm
  have field : fieldOK s.id s.indices.length i a = true := by
    simp only [ctorOK,Bool.and_eq_true,List.all_eq_true] at ok
    exact ok.2 _ bi
  have shape : m = .induction ∧ d.level = i ∧ d.grade = q ∧
      d.indices.length = s.indices.length := by
    have e := hit
    cases m <;> cases hd : direct s.id a <;> simp [splitField,hd] at e
    subst d
    simp [fieldOK,hd,indicesOK] at field
    exact ⟨rfl,rfl,rfl,field.1⟩
  obtain ⟨rfl,rfl,rfl,count⟩ := shape
  refine ⟨rfl,x,a,actual,bi,?_,?_,reuse_handlers accepted _ _ _ _ len (by simp [childArgs,count]),?_⟩
  · exact (recursive_domain accepted field hit xs [] p (apps (.atom c.1) xs) h x _ len actual).2.2.1
  · simp [recurse,childArgs,funext (serial_parallel (xs.take d.level).reverse),actual]
  · intro previous
    exact (recursive_domain accepted field hit xs previous p _ h x _ len actual).2.2.2

-- The arm returns the constructor's result indices. The outer telescope
-- can carry any written indices of the same arity, even for induction.
theorem principal {s types c} (accepted : validate s types = true) (member : c ∈ s.ctors)
    (m : Rule) (elim : Nat) (p h : Raw) (xs : List Raw)
    (arity : xs.length = (telescope c.2).1.length) :
    let is := indicesAt c xs
    let subject := apps (.atom c.1) xs
    let args := arguments m s.id elim c p h xs
    let branch := telescope (arm m s.id s.indices.length c)
    instantiate xs.reverse 0 (telescope c.2).2 =
      instantiate (is.reverse ++ [p]) 0 s.subject ∧
    args.length = branch.1.length ∧
    is.length = s.indices.length ∧
    ∀ written : List Raw, written.length = s.indices.length →
      instantiate (args.reverse ++ outer p written subject) 0 branch.2 =
        resultAt (types m) p is subject h := by
  have valid := (admissible accepted).2.1 c member
  obtain ⟨params,idx,eq,num,endTy,free⟩ := branch_target valid m
  let calls := (children m s.id c).map (recurse elim p h xs)
  let subject := apps (.atom c.1) xs
  let is := indicesAt c xs
  have indices : is = idx.map (instantiate xs.reverse 0) := by
    simp [is,indicesAt,eq,spine_apps,spine]
  have len : is.length = s.indices.length := by rw [indices,List.length_map,num]
  refine ⟨?_,?_,len,?_⟩
  · rw [subject_at s p len]
    change _ = apps (.atom s.id) is
    rw [eq,instantiate_apps,indices]; rfl
  · rw [params]
    simp [arguments,children,arity]
  · intro written size
    rw [result_at ((admissible accepted).2.2 m).1 p subject h is len]
    rw [← spine_eq (telescope (arm m s.id s.indices.length c)).2,endTy,instantiate_apps]
    have op := motive_at (calls.reverse ++ xs.reverse) p written subject
    simp only [List.length_append,List.length_reverse,size,Nat.add_comm calls.length xs.length,
      ← Nat.add_assoc] at op
    have count : (List.filterMap Prod.snd
        (List.map (splitField m s.id) (telescope c.2).1.zipIdx)).length = calls.length := by
      simp [calls,children]
    simp only [List.length_map,List.length_zipIdx,count,← arity]
    let env := outer p written subject
    change apps (instantiate ((xs ++ calls).reverse ++ env) 0 _)
      (List.map (instantiate ((xs ++ calls).reverse ++ env) 0) _) = _
    rw [List.reverse_append,op]
    unfold conclusion
    split
    · rfl
    · rw [List.map_append,List.map_map,List.map_singleton,instantiate_apps]
      have val := instantiate_variables xs calls.reverse env
      rw [List.length_reverse] at val
      rw [val,apps,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have mapped : idx.map (instantiate (calls.reverse ++ xs.reverse ++ env) 0 ∘
          lift calls.length 0) = is := by
        rw [indices]
        apply List.map_congr_left
        intro t mem
        have scope : Scoped xs.reverse.length t := by
          simp only [ctorOK,eq,direct,spine_apps,spine,List.nil_append,if_true,
            Option.any_some,indicesOK,Bool.and_eq_true,List.all_eq_true,clean_iff] at valid
          rw [List.length_reverse,arity]
          exact (valid.1.2 t mem).2
        rw [Function.comp_apply,List.append_assoc,← List.length_reverse (as:=calls),
          cancel_lift,only_prefix scope]
      rw [mapped]; rfl

theorem simple_children (f c) : children .simple f c = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro row mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

-- Project once through each skipped right branch of the additive
-- tuple and take the left component unless on the final arm.
def project (h : Raw) : Nat → List Raw → Option (Raw × Raw)
  | _, [] => none
  | 0, [a] => some (h,a)
  | 0, a::_::_ => some (.proj true h,a)
  | i+1, _::as => project (.proj false h) i as

theorem projected {xs : List Raw} {i a} (hit : xs[i]? = some a) (h) :
    ∃ t, project h i xs = some (t,a) := by
  induction i generalizing xs h with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases hit
      cases xs <;> exact ⟨_,rfl⟩
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact ih hit (.proj false h)

-- The directed step always uses exact indices. Readers that accept
-- conversion may choose another key, then justify the change of indices
-- separately before applying the same directed step.
def stepBy (key : List Raw → List Raw) (s : Family) (m : Rule) (elim : Nat) (lhs : Raw) : Option Raw := do
  let (.atom op,args) := spine lhs | failure
  guard (op = elim)
  let h :: subject :: rest := args.reverse | failure
  let p :: is := rest.reverse | failure
  let (.atom name,xs) := spine subject | failure
  let i := s.ctors.findIdx (fun c => c.1 == name)
  let c ← s.ctors[i]?
  guard (xs.length = (telescope c.2).1.length ∧ key is = key (indicesAt c xs))
  let (method,_) ← project h i (s.ctors.map (arm m s.id s.indices.length))
  return apps method (arguments m s.id elim c p h xs)

def step := stepBy id

theorem stepBy_shape {key s m elim lhs rhs} (reduced : stepBy key s m elim lhs = some rhs) :
    ∃ i c p h xs method is, s.ctors[i]? = some c ∧ xs.length = (telescope c.2).1.length ∧
      lhs = apps (.atom elim) ([p] ++ is ++ [apps (.atom c.1) xs,h]) ∧
      key is = key (indicesAt c xs) ∧
      step s m elim (apps (.atom elim) ([p] ++ indicesAt c xs ++ [apps (.atom c.1) xs,h])) =
        some rhs ∧
      project h i (s.ctors.map (arm m s.id s.indices.length)) =
        some (method,arm m s.id s.indices.length c) ∧
      rhs = apps method (arguments m s.id elim c p h xs) := by
  unfold stepBy at reduced
  split at reduced <;> try contradiction
  rename_i op args left
  by_cases eq : op = elim
  · subst op
    simp [guard] at reduced
    split at reduced <;> try contradiction
    rename_i h subject rest rev
    split at reduced <;> try contradiction
    rename_i p is params
    split at reduced <;> try contradiction
    rename_i name xs scrut
    simp [Option.bind_eq_some_iff] at reduced
    obtain ⟨a,b,hit,⟨bound,align⟩,method,⟨other,pr⟩,rfl⟩ := reduced
    obtain ⟨lt,found⟩ := List.getElem?_eq_some_iff.mp hit
    have tagged := List.findIdx_getElem (w:=lt)
    rw [found] at tagged
    have nm : a = name := beq_iff_eq.mp tagged
    subst name
    refine ⟨_,_,p,h,xs,method,is,hit,bound,?_,align,?_,?_,rfl⟩
    · have value : subject = apps (.atom a) xs := by rw [← spine_eq subject,scrut]
      rw [← spine_eq lhs,left,← List.reverse_reverse args,rev,List.reverse_cons,
        List.reverse_cons,params,value]
      simp
    · simp [step,stepBy,spine_apps,spine,guard]
      rw [hit]
      simp [bound,pr]
    · have slot := congrArg (Option.map (arm m s.id s.indices.length)) hit
      rw [← List.getElem?_map] at slot
      obtain ⟨_,chosen⟩ := projected slot h
      rw [pr] at chosen
      cases chosen
      exact pr
  · simp [eq,guard] at reduced
    contradiction

theorem step_shape {s m elim lhs rhs} (reduced : step s m elim lhs = some rhs) :
    ∃ i c p h xs method, s.ctors[i]? = some c ∧ xs.length = (telescope c.2).1.length ∧
      lhs = apps (.atom elim) ([p] ++ indicesAt c xs ++ [apps (.atom c.1) xs,h]) ∧
      project h i (s.ctors.map (arm m s.id s.indices.length)) =
        some (method,arm m s.id s.indices.length c) ∧
      rhs = apps method (arguments m s.id elim c p h xs) := by
  obtain ⟨i,c,p,h,xs,method,is,slot,arity,shape,same,_,pick,rfl⟩ := stepBy_shape reduced
  change is = indicesAt c xs at same
  exact ⟨i,c,p,h,xs,method,slot,arity,by rwa [same] at shape,pick,rfl⟩

#print axioms simple_children
#print axioms stepBy_shape
#print axioms cancel_lift
#print axioms serial_parallel
#print axioms subject_at
#print axioms result_at
#print axioms field_domain
#print axioms reuse_handlers
#print axioms recursive_domain
#print axioms child_bound
#print axioms calls_match
#print axioms principal
#print axioms projected
#print axioms step_shape
end No.Eliminators
