import EliminatorStep

/- Direct recursion is checked on the open constructor signature. We
   examine forward reductions available at that declaration, before
   installing its eliminators. No normalization assumption is needed. -/
namespace No.Eliminators
open Explicit (Raw)

-- A declaration rank is independent of an atom's id in the evidence
-- graph. Only definitions and previously installed eliminators reduce.
-- The fresh family and any earlier constructors of its block are opaque.
structure Prefix where
  rank : Nat → Nat
  body : Nat → Option Raw
  elim : Nat → Option (Family × Rule)
  -- Installed (lift,classOf) identities in the same order as the kernel.
  quotient : Option (Nat × Nat) := none

def Earlier (s : Prefix) (i : Nat) (t : Raw) :=
  ∀ j, Ref.global j ∈ refs 0 t → s.rank j < s.rank i

structure Ordered (s : Prefix) (f : Nat) : Prop where
  definition : ∀ {i t}, s.body i = some t →
    s.rank i < s.rank f ∧ Earlier s i t ∧ Scoped 0 t
  eliminator : ∀ {i family m}, s.elim i = some (family,m) →
    s.rank i < s.rank f ∧ ∀ c ∈ family.ctors,
      Earlier s i c.2 ∧ ctorOK family.id family.indices.length c.2 = true
  quotient : ∀ {l c}, s.quotient = some (l,c) →
    s.rank l < s.rank f ∧ s.rank c < s.rank f

theorem Earlier.fresh {s i t} (h : Earlier s i t) {f} (old : s.rank i < s.rank f) :
    Ref.global f ∉ refs 0 t :=
  fun mem => Nat.lt_asymm old (h f mem)

private theorem global_iff (f k : Nat) (t : Raw) :
    Ref.global f ∈ refs k t ↔ Ref.global f ∈ refs 0 t := by
  induction t generalizing k with
  | var i => simp only [refs]; split <;> split <;> simp
  | _ => simp_all [refs]

private theorem under_iff {f d t} :
    (Ref.global f ∉ refs 1 t ∧ ∀ i, Ref.bound i ∈ refs 1 t → i < d) ↔
      Independent f (d+1) t := by
  simp only [Independent,global_iff f 1,refs_step,and_congr_right_iff]
  intro _
  constructor
  · rintro h (_|i) m
    · omega
    · exact Nat.succ_lt_succ (h i m)
  · exact fun h i m => Nat.lt_of_succ_lt_succ (h _ m)

@[simp] private theorem pi {f d q a b} :
    Independent f d (.pi q a b) ↔ Independent f d a ∧ Independent f (d+1) b := by
  rw [← under_iff]
  simp only [Independent,refs,List.mem_append,not_or,or_imp,forall_and]
  grind

@[simp] private theorem lam {f d b} :
    Independent f d (.lam b) ↔ Independent f (d+1) b := under_iff

@[simp] private theorem atom {f d i} :
    Independent f d (.atom i) ↔ f ≠ i := by simp [Independent,refs]

@[simp] private theorem var_iff {f d i} :
    Independent f d (.var i) ↔ i < d := by simp [Independent,refs]

private theorem binary {f d t x y} (h : refs 0 t = refs 0 x ++ refs 0 y) :
    Independent f d t ↔ Independent f d x ∧ Independent f d y := by
  simp only [Independent,h,List.mem_append,not_or,or_imp,forall_and]
  grind

@[simp] private theorem app {f d a b} :
    Independent f d (.app a b) ↔ Independent f d a ∧ Independent f d b := binary rfl
@[simp] private theorem pair {f d a b} :
    Independent f d (.pair a b) ↔ Independent f d a ∧ Independent f d b := binary rfl
@[simp] private theorem counter {f d a b} :
    Independent f d (.counter a b) ↔ Independent f d a ∧ Independent f d b := binary rfl
@[simp] private theorem unpack {f d a b} :
    Independent f d (.unpack a b) ↔ Independent f d a ∧ Independent f d b := binary rfl
@[simp] private theorem cut {f d a b} :
    Independent f d (.cut a b) ↔ Independent f d a ∧ Independent f d b := binary rfl
@[simp] private theorem both {f d a b} :
    Independent f d (.both a b) ↔ Independent f d a ∧ Independent f d b := binary rfl
@[simp] private theorem ann {f d a b} :
    Independent f d (.ann a b) ↔ Independent f d a ∧ Independent f d b := binary rfl
@[simp] private theorem neg {f d a} :
    Independent f d (.neg a) ↔ Independent f d a := Iff.rfl
@[simp] private theorem proj {f d a l} :
    Independent f d (.proj l a) ↔ Independent f d a := Iff.rfl
@[simp] private theorem inj {f d a l} :
    Independent f d (.inj l a) ↔ Independent f d a := Iff.rfl
@[simp] private theorem cases_iff {f d a b c} :
    Independent f d (.cases a b c) ↔ Independent f d a ∧ Independent f d b ∧ Independent f d c := by
  rw [binary (x:=.app a b) (y:=c) rfl,app,and_assoc]

private theorem apps_iff {f d h xs} :
    Independent f d (apps h xs) ↔ Independent f d h ∧ ∀ x ∈ xs, Independent f d x := by
  induction xs generalizing h with
  | nil => simp [apps]
  | cons x xs ih =>
    change Independent f d (apps (.app h x) xs) ↔ _
    rw [ih,app]
    simp [and_assoc]

-- Substitution can import the fresh atom only from a replacement or
-- the term. Erasure of a binder does not remove this premise.
theorem instantiate_fresh {f d env t} (k : Nat)
    (args : ∀ x ∈ env, Independent f d x)
    (ok : Independent f (d+env.length+k) t) :
    Independent f (d+k) (instantiate env k t) := by
  induction t generalizing k with
  | var i =>
    have bound := var_iff.mp ok
    rw [instantiate]
    split
    · exact var_iff.mpr (by omega)
    · apply independent_lift
      unfold read
      cases e : env[i-k]? with
      | none =>
        have late := List.getElem?_eq_none_iff.mp e
        exact var_iff.mpr (by omega)
      | some x => exact args x (List.mem_of_getElem? e)
  | pi | lam | app | ann | pair | both | cut | unpack | counter | neg | proj | inj | cases =>
    simp only [pi,lam,app,ann,pair,both,cut,unpack,counter,neg,proj,inj,cases_iff] at ok
    simp only [instantiate,pi,lam,app,ann,pair,both,cut,unpack,counter,neg,proj,inj,cases_iff]
    grind
  | _ => simp_all [instantiate,Independent,refs]

private theorem Independent.more {f d t} (ok : Independent f d t) {e : Nat} (larger : d ≤ e) :
    Independent f e t := ⟨ok.1,fun i m => Nat.lt_of_lt_of_le (ok.2 i m) larger⟩

private theorem domain_fresh {f t q a} (clean : Ref.global f ∉ refs 0 t)
    (pos : (q,a) ∈ (telescope t).1) : Ref.global f ∉ refs 0 a := by
  induction t with
  | pi q' x b _ ih =>
    simp only [telescope,List.mem_cons] at pos
    simp only [refs,List.mem_append,not_or,global_iff f 1] at clean
    rcases pos with eq | mem
    · cases eq; exact clean.1
    · exact ih clean.2 mem
  | _ => simp [telescope] at pos

-- An earlier step can insert syntax from its stored child indices
-- even when that syntax does not occur in the original call.
private theorem stored_indices {f m c child} {s : Family}
    (fresh : Ref.global f ∉ refs 0 c.2)
    (ok : ctorOK s.id s.indices.length c.2 = true)
    (mem : child ∈ children m s.id c) :
    ∀ x ∈ child.indices, Independent f child.level x := by
  obtain ⟨_,rm,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨⟨q,a⟩,i⟩,bi,rfl⟩ := List.mem_map.mp rm
  have field : fieldOK s.id s.indices.length i a = true := by
    simp only [ctorOK,Bool.and_eq_true,List.all_eq_true] at ok
    exact ok.2 _ bi
  have present : (q,a) ∈ (telescope c.2).1 := by
    have h := List.mem_map_of_mem (f:=Prod.fst) bi
    rwa [List.zipIdx_map_fst] at h
  have safe : Independent f i a := ⟨domain_fresh fresh present,field_scoped field⟩
  cases m <;> cases directEq : direct s.id a <;> simp [splitField,directEq] at hit
  subst child
  rw [← spine_eq a] at safe
  unfold direct at directEq
  split at directEq
  · cases directEq; exact (apps_iff.mp safe).2
  · contradiction

private theorem projection_fresh {f d h i xs g a} (clean : Independent f d h)
    (eq : project h i xs = some (g,a)) : Independent f d g := by
  induction i generalizing h xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs => cases xs <;> cases eq <;> exact clean
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact ih (h:=.proj false h) (xs:=xs) clean eq

theorem previous_step {p : Prefix} {f d s m op a b} (prior : Ordered p f)
    (installed : p.elim op = some (s,m))
    (red : step s m op a = some b) (clean : Independent f d a) : Independent f d b := by
  obtain ⟨_,c,mot,h,xs,method,slot,arity,rfl,projected,rfl⟩ := step_shape red
  obtain ⟨older,decls⟩ := prior.eliminator installed
  obtain ⟨earlier,ok⟩ := decls c (List.mem_of_getElem? slot)
  obtain ⟨head,args⟩ := apps_iff.mp clean
  have mp := args mot (by simp)
  have handler := args h (by simp)
  have fields := (apps_iff.mp (args (apps (.atom c.1) xs) (by simp))).2
  refine apps_iff.mpr ⟨projection_fresh handler projected,?_⟩
  intro t mem
  rcases List.mem_append.mp mem with m | m
  · exact fields t m
  obtain ⟨child,hit,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,actual⟩ := child_bound arity hit
  have bound := (List.getElem?_eq_some_iff.mp actual).1
  apply apps_iff.mpr
  refine ⟨head,?_⟩
  simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false,actual,Option.getD_some]
  rintro y ((rfl|⟨z,inZ,rfl⟩)|rfl|rfl)
  · exact mp
  · rw [serial_parallel]
    have idx := stored_indices (s:=s) (earlier.fresh older) ok hit z inZ
    have le : child.level ≤ d + (xs.take child.level).reverse.length + 0 := by
      simp [Nat.min_eq_left (Nat.le_of_lt bound)]
    exact instantiate_fresh 0
      (fun t ht => fields t (List.mem_of_mem_take (List.mem_reverse.mp ht))) (idx.more le)
  · exact fields _ (List.mem_of_getElem? actual)
  · exact handler

-- The two erased pairs can agree by conversion. Only the map and
-- representative survive the step. Both occur in the original term.
def liftClass (l c : Nat) (a r b map h a' r' x : Raw) :=
  apps (.atom l) [a,r,b,map,h,apps (.atom c) [a',r',x]]

-- Compatible, directed computations. A generated step is the same
-- saturated, exact-index step as in EliminatorStep. Conversion may also
-- compare terms in the opposite direction, which is excluded here.
inductive Forward (p : Prefix) : Raw → Raw → Prop where
  | refl : Forward p a a
  | trans : Forward p a b → Forward p b c → Forward p a c
  | delta : p.body i = some a → Forward p (.atom i) a
  | beta : Forward p (.app (.lam b) x) (instantiate [x] 0 b)
  | left : Forward p (.proj true (.pair x y)) x
  | right : Forward p (.proj false (.pair x y)) y
  | inl : Forward p (.cases (.inj true x) l r) (.app l x)
  | inr : Forward p (.cases (.inj false x) l r) (.app r x)
  | openCounter : Forward p (.unpack (.counter x n) h) (.app (.app h x) n)
  | involution : Forward p (.neg (.neg x)) x
  | data : p.elim i = some (s,m) → step s m i a = some b → Forward p a b
  | quotient : p.quotient = some (l,c) →
      Forward p (liftClass l c a r b map h a' r' x) (.app map x)
  | add : Forward p (.app (.app .add (.num a)) (.num b)) (.num (a+b))
  | mul : Forward p (.app (.app .mul (.num a)) (.num b)) (.num (a*b))
  | lam : Forward p a b → Forward p (.lam a) (.lam b)
  | neg : Forward p a b → Forward p (.neg a) (.neg b)
  | proj : Forward p a b → Forward p (.proj l a) (.proj l b)
  | inj : Forward p a b → Forward p (.inj l a) (.inj l b)
  | pi : Forward p a b → Forward p x y → Forward p (.pi q a x) (.pi q b y)
  | app : Forward p a b → Forward p x y → Forward p (.app a x) (.app b y)
  | ann : Forward p a b → Forward p x y → Forward p (.ann a x) (.ann b y)
  | pair : Forward p a b → Forward p x y → Forward p (.pair a x) (.pair b y)
  | both : Forward p a b → Forward p x y → Forward p (.both a x) (.both b y)
  | cut : Forward p a b → Forward p x y → Forward p (.cut a x) (.cut b y)
  | counter : Forward p a b → Forward p x y → Forward p (.counter a x) (.counter b y)
  | unpack : Forward p a b → Forward p x y → Forward p (.unpack a x) (.unpack b y)
  | cases : Forward p a b → Forward p x y → Forward p u v →
      Forward p (.cases a x u) (.cases b y v)

private theorem local_args {xs : List Raw} {d : Nat} (localArgs : ∀ x ∈ xs, Scoped d x)
    (sub : List Raw) (k : Nat) (extendsBy : d ≤ k) :
    xs.map (instantiate sub k) = xs := by
  suffices xs.map (instantiate sub k) = xs.map id from this.trans (List.map_id _)
  exact List.map_congr_left fun x mem => ((localArgs x mem).mono extendsBy).instantiate_fixed sub

-- A pointwise action on saturated motive applications extends to
-- complete method types, beneath all fields and earlier hypotheses.
theorem ArmUse.specialize {m n d t} (use : ArmUse m n d t)
    {env : Prefix} {p q : Raw}
    (at_args : ∀ k xs, List.length xs = (if m = .simple then 0 else n+1) →
      (∀ x ∈ xs, Scoped k x) →
      Forward env (apps (lift k 0 p) xs) (apps (lift (n+1+k) 0 q) xs))
    (outer : List Raw) (len : outer.length = n+1) :
    Forward env (instantiate (outer ++ [p]) d t) (instantiate [q] (n+1+d) t) := by
  induction use with
  | field h =>
    rw [h.instantiate_fixed,(h.mono (Nat.le_add_left ..)).instantiate_fixed]
    exact .refl
  | pi _ _ left right => exact .pi left right
  | both _ _ left right => exact .both left right
  | @applied k xs count scope =>
    rw [instantiate_apps_at,instantiate_apps_at,
      local_args scope _ _ (Nat.le_refl _),local_args scope _ _ (Nat.le_add_left ..)]
    have op : read (outer ++ [p]) (n+1) = p := by
      simp [read,len]
    simp only [instantiate,if_neg (by omega : ¬ n+1+k < k),Nat.add_sub_cancel,
      Nat.lt_irrefl,if_false,Nat.sub_self,op]
    exact at_args k xs count scope

#print axioms ArmUse.specialize

theorem Forward.independent {p a b f d} (red : Forward p a b)
    (old : Ordered p f) (ok : Independent f d a) : Independent f d b := by
  induction red generalizing d with
  | refl => exact ok
  | trans _ _ first last => exact last (first ok)
  | delta hit =>
    obtain ⟨rank,before,scope⟩ := old.definition hit
    exact (show Independent f 0 _ from ⟨before.fresh rank,scope⟩).more (Nat.zero_le d)
  | beta =>
    simp at ok
    exact instantiate_fresh 0 (by simpa using ok.2) ok.1
  | data installed step => exact previous_step old installed step ok
  | quotient =>
    simp [liftClass,apps] at ok ⊢
    grind
  | add | mul => simp [Independent,refs]
  | _ => simp at ok ⊢; grind

theorem saturated_iff {f n d a} :
    Saturated f n d a ↔ (spine a).1 = .atom f ∧ (spine a).2.length = n ∧
      ∀ x ∈ (spine a).2, Independent f d x := by
  constructor
  · rintro ⟨xs,rfl,arity,terms⟩
    simp only [spine_apps,spine,List.nil_append]
    exact ⟨trivial,arity,terms⟩
  · rintro ⟨head,arity,terms⟩
    exact ⟨_,by rw [← head,spine_eq],arity,terms⟩

private theorem saturated_app {f n d h x} :
    Saturated f n d (.app h x) ↔
      ∃ k, n = k+1 ∧ Saturated f k d h ∧ Independent f d x := by
  simp only [saturated_iff,spine,List.length_append,List.length_cons,List.length_nil,
    List.mem_append,List.mem_singleton,or_imp,forall_and]
  constructor
  · rintro ⟨head,len,all,one⟩
    exact ⟨_,len.symm,⟨head,rfl,all⟩,one _ rfl⟩
  · rintro ⟨_,rfl,⟨head,len,all⟩,one⟩
    exact ⟨head,by rw [len],all,fun _ eq => eq.symm ▸ one⟩

theorem Forward.saturated {p a b f n d} (red : Forward p a b)
    (old : Ordered p f) (ok : Saturated f n d a) : Saturated f n d b := by
  induction red generalizing n with
  | refl => exact ok
  | trans _ _ first last => exact last (first ok)
  | delta hit =>
    have name := (saturated_iff.mp ok).1
    cases name
    exact absurd (old.definition hit).1 (Nat.lt_irrefl _)
  | data hit step =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,_,_⟩ := step_shape step
    have name := (saturated_iff.mp ok).1
    rw [spine_apps] at name
    cases name
    exact absurd (old.eliminator hit).1 (Nat.lt_irrefl _)
  | quotient installed =>
    have head := (saturated_iff.mp ok).1
    simp only [liftClass,spine_apps,spine,Raw.atom.injEq] at head
    subst f
    exact absurd (old.quotient installed).1 (Nat.lt_irrefl _)
  | app _ arg func _ =>
    obtain ⟨k,rfl,h,x⟩ := saturated_app.mp ok
    exact saturated_app.mpr ⟨k,rfl,func h,arg.independent old x⟩
  | _ => simp [saturated_iff,spine] at ok

private theorem no_head {f d a} (h : Independent f d a) : direct f a = none := by
  unfold direct
  split
  · rename_i eq
    rw [← spine_eq a,eq,apps_iff] at h
    exact absurd (atom.mp h.1) (fun bad => bad rfl)
  · rfl

theorem Forward.field {p a b f n d} (red : Forward p a b) (old : Ordered p f)
    (ok : fieldOK f n d a = true) :
    fieldOK f n d b = true ∧ (direct f b).isSome = (direct f a).isSome := by
  unfold fieldOK at *
  cases e : direct f a with
  | none =>
    have start : Independent f d a := clean_iff.mp (by simpa [e] using ok)
    have clean := red.independent old start
    rw [no_head clean]
    exact ⟨clean_iff.mpr clean,rfl⟩
  | some xs =>
    have start : Saturated f n d a :=
      No.Eliminators.saturated e (by simpa [e] using ok)
    obtain ⟨head,len,all⟩ := saturated_iff.mp (red.saturated old start)
    simpa [direct,head,indicesOK,len,List.all_eq_true,clean_iff] using all

-- Field positions count every erased parameter. The induction metadata
-- depends on their order, grades, and exactly which slots are recursive.
def roles (f : Nat) (t : Raw) :=
  (telescope t).1.map (fun (q,a) => (q,(direct f a).isSome))

private def AcceptedAt (f n d : Nat) (t : Raw) :=
  let (bs,r) := telescope t
  Saturated f n (d+bs.length) r ∧
    ∀ b ∈ bs.zipIdx d, fieldOK f n b.2 b.1.2 = true

private theorem accepted_iff {f n t} :
    AcceptedAt f n 0 t ↔ ctorOK f n t = true := by
  simp only [AcceptedAt,ctorOK,saturated_iff,Nat.zero_add,Bool.and_eq_true,List.all_eq_true]
  apply and_congr_left
  intro _
  unfold direct
  split <;> simp_all [indicesOK,List.all_eq_true,clean_iff]

private theorem accepted_pi {f n d q a b} :
    AcceptedAt f n d (.pi q a b) ↔ fieldOK f n d a = true ∧ AcceptedAt f n (d+1) b := by
  simp only [AcceptedAt,telescope,List.length_cons,List.zipIdx_cons,List.mem_cons,
    or_imp,forall_and,forall_eq,Nat.add_assoc,Nat.add_comm 1 (List.length _)]
  grind

private theorem pi_inv {p l r} (red : Forward p l r) {q a b} (eq : l = .pi q a b) :
    ∃ x y, r = .pi q x y ∧ Forward p a x ∧ Forward p b y := by
  induction red generalizing a b with
  | refl => exact ⟨_,_,eq,.refl,.refl⟩
  | trans _ _ left right =>
    obtain ⟨_,_,p₁,dom,cod⟩ := left eq
    obtain ⟨x,y,rfl,g,h⟩ := right p₁
    exact ⟨x,y,rfl,.trans dom g,.trans cod h⟩
  | pi x y _ _ => cases eq; exact ⟨_,_,rfl,x,y⟩
  | data _ step =>
    obtain ⟨_,_,_,_,_,_,_,_,shape,_,_⟩ := step_shape step
    have heads := congrArg (fun t => (spine t).1) (eq.symm.trans shape)
    simp [spine_apps,spine] at heads
  | _ => contradiction

private theorem base {p a b f n d} (red : Forward p a b)
    (old : Ordered p f) (ok : AcceptedAt f n d a) (leaf : telescope a = ([],a)) :
    AcceptedAt f n d b ∧ roles f b = roles f a := by
  have start : Saturated f n d a := by simpa [AcceptedAt,leaf] using ok
  have result := red.saturated old start
  have endLeaf : telescope b = ([],b) := by
    have head := (saturated_iff.mp result).1
    cases b <;> first | rfl | contradiction
  simpa [AcceptedAt,leaf,endLeaf,roles] using result

private theorem accepted_forward {p a b f n d} (red : Forward p a b)
    (old : Ordered p f) (ok : AcceptedAt f n d a) :
    AcceptedAt f n d b ∧ roles f b = roles f a := by
  induction a generalizing d b with
  | pi q x y _ tail =>
    obtain ⟨_,_,rfl,dom,cod⟩ := pi_inv red rfl
    obtain ⟨field,more⟩ := accepted_pi.mp ok
    obtain ⟨typed,role⟩ := dom.field old field
    obtain ⟨valid,same⟩ := tail cod more
    refine ⟨accepted_pi.mpr ⟨typed,valid⟩,?_⟩
    simp only [roles,telescope,List.map_cons,role] at same ⊢
    rw [same]
  | _ => exact base red old ok rfl

theorem Forward.constructor {p a b f n} (red : Forward p a b)
    (old : Ordered p f) (ok : ctorOK f n a = true) :
    ctorOK f n b = true ∧ roles f b = roles f a := by
  obtain ⟨accepted,same⟩ := accepted_forward red old (accepted_iff.mpr ok)
  exact ⟨accepted_iff.mp accepted,same⟩

-- The family kind is also allowed to reduce. Its outer telescope
-- length and grades cannot change when it ends in the object sort.
private theorem sort_fixed {p a b} (red : Forward p a b) (eq : a = .universe) :
    b = .universe := by
  induction red with
  | refl => exact eq
  | trans _ _ first last => exact last (first eq)
  | data _ step =>
    obtain ⟨_,_,_,_,_,_,_,_,shape,_,_⟩ := step_shape step
    have heads := congrArg (fun t => (spine t).1) (eq.symm.trans shape)
    simp [spine_apps,spine] at heads
  | _ => contradiction

theorem Forward.kind {p k k'} (red : Forward p k k') (sort : (telescope k).2 = .universe) :
    (telescope k').2 = .universe ∧
      (telescope k').1.map Prod.fst = (telescope k).1.map Prod.fst := by
  induction k generalizing k' with
  | pi q a b _ tail =>
    obtain ⟨_,_,rfl,_,body⟩ := pi_inv red rfl
    obtain ⟨endTy,same⟩ := tail body sort
    simp [telescope,endTy,same]
  | _ =>
    have fixed := sort_fixed red sort
    subst k'; exact ⟨rfl,rfl⟩

theorem Forward.declaration {p f k k' a b} (old : Ordered p f)
    (kindStep : Forward p k k') (ctorStep : Forward p a b)
    (fresh : clean f 0 k = true) (sort : (telescope k).2 = .universe)
    (ok : ctorOK f (telescope k).1.length a = true) :
    clean f 0 k' = true ∧ (telescope k').2 = .universe ∧
    ctorOK f (telescope k').1.length b = true ∧ roles f b = roles f a := by
  obtain ⟨endTy,same⟩ := kindStep.kind sort
  have len := congrArg List.length same
  simp only [List.length_map] at len
  rw [len]
  exact ⟨clean_iff.mpr (kindStep.independent old (clean_iff.mp fresh)),endTy,
    ctorStep.constructor old ok⟩

-- Joinability is enough to compare two *already accepted* signatures.
-- Neither confluence nor normalization is required as a premise here.
theorem common_roles {p a b f n z} (old : Ordered p f)
    (left : ctorOK f n a = true) (right : ctorOK f n b = true)
    (l : Forward p a z) (r : Forward p b z) : roles f a = roles f b :=
  (l.constructor old left).2.symm.trans (r.constructor old right).2

theorem no_common_reduct {p f n d a b} (old : Ordered p f)
    (other : Independent f d a) (recursive : Saturated f n d b) :
    ¬ ∃ z, Forward p a z ∧ Forward p b z := by
  rintro ⟨z,l,r⟩
  have absent := no_head (l.independent old other)
  have head := (saturated_iff.mp (r.saturated old recursive)).1
  simp [direct,head] at absent

-- The converse fails even without definitions. Double negation
-- contracts to a direct child, but the uncontracted field is rejected.
example (p : Prefix) :
    ∃ a b, Forward p a b ∧ ctorOK 1 0 a = false ∧ ctorOK 1 0 b = true := by
  exact ⟨.pi .one (.neg (.neg (.atom 1))) (.atom 1),.pi .one (.atom 1) (.atom 1),
    .pi .involution .refl, by decide⟩

-- A definition installed before the block cannot have this body.
-- Without declaration order a hidden negative occurrence would escape.
example (p : Prefix) (future : p.body 0 = some (.neg (.atom 1))) :
    ∃ a b, Forward p a b ∧ ctorOK 1 0 a = true ∧ ctorOK 1 0 b = false := by
  exact ⟨.pi .one (.atom 0) (.atom 1),.pi .one (.neg (.atom 1)) (.atom 1),
    .pi (.delta future) .refl, by decide⟩

-- A generic field (A → nat) can be specialized at the family later.
-- Freshness applies to the open declaration, before that application.
example :
    let field := Raw.pi .many (.var 0) .nat
    ctorOK 1 0 (.pi .zero .universe (.pi .one field (.atom 1))) = true ∧
    fieldOK 1 0 0 (instantiate [.atom 1] 0 field) = false := by decide

#print axioms instantiate_fresh
#print axioms previous_step
#print axioms Forward.independent
#print axioms Forward.saturated
#print axioms Forward.constructor
#print axioms Forward.kind
#print axioms Forward.declaration
#print axioms common_roles
#print axioms no_common_reduct
end No.Eliminators
