import FamilyModel
import CasePrefix

/- A constructor's fields supply the premises of a projected method.
   Each direct child also carries the proposed invariant at the child's
   own index. Replay those indices after the remaining fields and the
   earlier induction hypotheses, even under mixed binders. -/
namespace No.IndexPositive
open EventText Index IndexEvents CasePrefix
open Kernel (Grade)

def address (ns : List Nat) : Address := ns.map Sum.inl

def onIndices (P : List Nat → Prop) : Fiber := fun i => ∀ ns, i = address ns → P ns

def natArgs (xs : List Ix) := xs.foldr Args.nat .nil

theorem nat_values (W : World) (ρ δ μ) (xs : List Ix) :
    arguments (atoms W) (families W) ρ δ μ (natArgs xs) = address (xs.map (eval ρ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (.inl (eval ρ x))) ih

private theorem address_inj {xs ys} (eq : address xs = address ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b⟩ := List.cons.inj eq
      exact congr (congrArg List.cons (Sum.inl.inj a)) (ih b)

-- Resolve the constructor's result arguments in their declaration
-- order. A base atom gives the empty argument vector.
theorem resolve_nats {ks xs a head k} (key : Form.dataRaw head = .atom k)
    (read : resolve ks (List.foldl Form.natArg head xs) .nil = some a) :
    ∃ ys, xs.mapM (readIx ks) = some ys ∧ At k a (natArgs ys) := by
  have go (zs : List Ix) (f : Form) (rest : Args)
      (hit : resolve ks (zs.foldl Form.natArg f) rest = some a) :
      ∃ ys, zs.mapM (readIx ks) = some ys ∧ resolve ks f (ys.foldr Args.nat rest) = some a := by
    induction zs generalizing f with
    | nil => exact ⟨[],rfl,hit⟩
    | cons x zs ih =>
      obtain ⟨ys,found,more⟩ := ih (.natArg f x) hit
      obtain ⟨y,ix,endTy⟩ := Option.bind_eq_some_iff.mp more
      exact ⟨y::ys,by simp [List.mapM_cons,ix,found],endTy⟩
  obtain ⟨ys,seen,atHead⟩ := go _ _ _ read
  exact ⟨ys,seen,head_at key atHead⟩

-- The source mixes all binder sorts. The natural environment grows
-- only when the binder crossed is itself a natural.
private theorem ix_push {ks x y} (ok : readIx ks x = some y) (kind : Kind) :
    readIx (kind::ks) (shift x) = some (if kind = .index then shift y else y) := by
  induction x generalizing y with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨hit,rfl⟩ := ok
    cases kind <;> simp [shift,replace,readIx,guard,hit]
  | lit => cases ok; cases kind <;> rfl
  | add _ _ l r | mul _ _ l r =>
    simp [readIx,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    have x := l left
    have y := r right
    unfold shift at x y
    cases kind <;> simp [shift,replace,readIx] at x y ⊢ <;> simp [x,y]

variable {ks : Roles} {P : List Nat → Prop} {ρ : Env} {δ : Props} {μ : Motives}
  {W : World} {hs : Pending} {a : Ty}

theorem ixs_push {xs ys : List Ix} (ok : xs.mapM (readIx ks) = some ys) (kind : Kind) :
    (xs.map shift).mapM (readIx (kind::ks)) =
      some (if kind = .index then ys.map shift else ys) := by
  induction xs generalizing ys with
  | nil => cases ok; cases kind <;> rfl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    rw [List.map_cons,List.mapM_cons,ix_push left kind,ih right]
    split <;> rfl

private def Ready (ks : Roles) (P : List Nat → Prop) (ρ : Env) (hs : Pending) :=
  ∀ h ∈ hs, ∃ y, h.2.mapM (readIx ks) = some y ∧ P (y.map (eval ρ))

private theorem Ready.push (ready : Ready ks P ρ hs) (kind : Kind) (n := 0) :
    Ready (kind::ks) P (if kind = .index then Core.cons n ρ else ρ) (shiftPending hs) := by
  intro h hit
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,read,ok⟩ := ready row mem
  refine ⟨_,ixs_push read kind,?_⟩
  split
  · simpa [List.map_map,Function.comp_def,eval_shift] using ok
  · exact ok

def methodScope (n : Nat) : Roles := .proof :: (List.replicate n .index ++ [.motive])

variable {count : Nat}

theorem motive_read {x y : List Ix} (ix : x.mapM (readIx ks) = some y) :
    resolve (ks ++ methodScope count) (.motive (count+1+ks.length) x) .nil =
      some (.motive (ks.count .motive) y) := by
  let fields : Roles := ks ++ .proof :: List.replicate count .index
  have size : count+1 + ks.length = fields.length := by simp [fields,Nat.add_comm]
  have more : ks ++ methodScope count = fields ++ [.motive] := by simp [fields,methodScope]
  have rank : fields.count .motive = ks.count .motive := by
    simp [fields,List.count_replicate]
  have read := ixs_append ix (methodScope count)
  rw [more] at read ⊢
  simp [resolve,guard,size,rank,read]

theorem implication {dom body q named}
    (ne : dom ≠ Form.atom 0) (ok : resolve ks (.arr named q dom body) .nil = some a) :
    ∃ b, resolve ks dom .nil = some b ∧
      ∃ t, resolve (.proof :: ks) body .nil = some t ∧ .arr q b t = a := by
  simp [resolve,guard,Option.bind_eq_some_iff] at ok
  exact ok.2

theorem table_not_nat {d : DataBlock} {m head first rest}
    (arms : (d.ctors.map Prod.snd).mapM (projectedArm m head (d.params.length+1) []) = some (first::rest)) :
    tupleForm first rest ≠ .atom 0 := by
  cases rest with
  | cons => simp [tupleForm]
  | nil =>
    obtain ⟨c,cs,rows,_⟩ := d.shape
    rw [rows] at arms
    obtain ⟨t,one,atF⟩ := mapped_slot arms (i:=0) (o:=c) rfl
    have notNat : t ≠ .atom 0 := by
      intro eq
      rw [eq] at one
      cases c <;> simp [projectedArm,projectedResult,Option.bind_eq_some_iff] at one
      obtain ⟨x,_,branch⟩ := one
      cases x <;> simp [Option.bind_eq_some_iff] at branch
    cases atF
    exact notNat

theorem subject_nats (h : Form) (n : Nat) :
    subject h (List.replicate n .nat) = (boundIndices n).foldl Form.natArg h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,subject,ih,boundIndices,List.range_succ]

-- Crossing the two proof binders (subject and handler) leaves each
-- natural argument in its original position in the motive.
theorem projected_target {xs} (n : Nat)
    (read : (boundIndices n).mapM (readIx (List.replicate n .index ++ [.motive])) = some xs) :
    resolve (.proof :: methodScope n)
      (.motive (n+2) ((List.range n).reverse.map fun i => Ix.var (i+2))) .nil =
      some (.motive 0 xs) := by
  let front : Roles := .proof :: .proof :: List.replicate n .index
  have eq : .proof :: methodScope n = front ++ [.motive] := by simp [front,methodScope]
  have len : n+2 = front.length := by simp [front]
  have count : front.count .motive = 0 := by simp [front,List.count_replicate]
  have first := ixs_push read .proof
  simp only [reduceCtorEq,if_false] at first
  have second := ixs_push first .proof
  have args : ((List.range n).reverse.map fun i => Ix.var (i+2)) =
      ((boundIndices n).map shift).map shift := by simp [boundIndices,List.map_map,shift,replace,
        Function.comp_def]
  change (((boundIndices n).map shift).map shift).mapM (readIx (.proof :: methodScope n)) =
    some xs at second
  rw [eq] at second ⊢
  simp at second
  simp [resolve,guard,len,count,args,second]

private theorem apply_hypotheses {x y : List Ix}
    (motive : μ (ks.count .motive) = P) (ready : Ready ks P ρ hs)
    (ix : x.mapM (readIx ks) = some y)
    (read : resolve (ks ++ methodScope count) (projectedResult (count+1+ks.length) hs x) .nil = some a)
    (handler : holds (atoms W) (families W) ρ a δ μ) : P (y.map (eval ρ)) := by
  generalize size : hs.length = len
  induction len generalizing ks hs x a with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero size
    rw [projectedResult,motive_read ix] at read
    cases read
    rwa [holds,motive] at handler
  | succ len ih =>
    obtain ⟨⟨q,z⟩,hs,rfl⟩ := List.exists_cons_of_ne_nil
      (show hs ≠ [] from by intro h; simp [h] at size)
    rw [projectedResult] at read
    obtain ⟨b,field,t,rest,rfl⟩ := implication (by simp) read
    obtain ⟨w,r,target⟩ := ready (q,z) List.mem_cons_self
    obtain rfl := Option.some.inj (field.symm.trans (motive_read r))
    have more : Ready ks P ρ hs := fun item mem => ready item (List.mem_cons_of_mem _ mem)
    have arg : holds (atoms W) (families W) ρ (.motive (ks.count .motive) w) δ μ := by rwa [holds,motive]
    exact ih (ks:=.proof::ks) (hs:=shiftPending hs) (x:=x.map shift)
      (by simpa [List.count_cons] using motive) (more.push .proof)
      (by simpa using ixs_push ix .proof) rest (handler arg) (by simpa [shiftPending] using size)

variable {k arity : Nat} {m : Eliminators.Rule} {ns : List Nat}

-- Strengthening the recursive relation does not change any ordinary
-- field type. For a direct child the original premise is still present.
private theorem premise (arg : Free k a ∨ ∃ xs, At k a xs ∧ FreeArgs k xs)
    (h : holds (atoms (update W k (strengthen W k (onIndices P))))
      (families (update W k (strengthen W k (onIndices P)))) ρ a δ μ) :
    holds (atoms W) (families W) ρ a δ μ := by
  have lifted := field_mono arg (Y:=W k) (fun _ member => member.1) h
  rwa [update_self] at lifted

private theorem method {head f t b} (key : Form.dataRaw head = .atom k)
    (pos : Positive k arity a)
    (base : resolve ks f .nil = some a)
    (projected : projectedArm m head (count+1+ks.length) hs f = some t)
    (read : resolve (ks ++ methodScope count) t .nil = some b)
    (motive : μ (ks.count .motive) = P) (pending : Ready ks P ρ hs)
    (ready : Produces k (update W k (strengthen W k (onIndices P))) (address ns) ρ δ μ a)
    (handler : holds (atoms W) (families W) ρ b δ μ) : P ns := by
  induction f generalizing ks a t b ρ δ μ hs arity with
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih =>
    simp [projectedArm,resolve,Option.bind_eq_some_iff] at base projected
    obtain ⟨_,inside,rfl⟩ := base
    obtain ⟨_,arm,rfl⟩ := projected
    simp [resolve,Option.bind_eq_some_iff] at read
    obtain ⟨_,res,rfl⟩ := read
    obtain ⟨x,body⟩ := ready
    cases pos with
    | result ref _ => cases ref
    | _ =>
      rename_i sub
      first
      | exact ih sub inside arm res (by simpa [List.count_cons,Core.cons] using motive)
          (pending.push .typeVar) body (handler x)
      | exact ih sub inside arm res (by simpa [List.count_cons,Core.cons] using motive)
          (pending.push .motive) body (handler x)
      | exact ih sub inside arm res (by simpa [List.count_cons,Core.cons] using motive)
          (pending.push .index x) body (handler x)
  | arr _ q dom _ _ ih =>
    rw [projectedArm] at projected
    obtain ⟨slot,detect,rest⟩ := Option.bind_eq_some_iff.mp projected
    cases slot with
    | none =>
      obtain ⟨_,arm,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      by_cases nat : dom = .atom 0
      · simp [resolve,nat,Option.bind_eq_some_iff] at base read
        obtain ⟨_,inside,rfl⟩ := base
        obtain ⟨_,res,rfl⟩ := read
        obtain ⟨x,body⟩ := ready
        cases pos with
        | result ref _ => cases ref
        | nat sub =>
          exact ih sub inside arm res (by simpa [List.count_cons] using motive)
            (pending.push .index x) body (handler x)
      · obtain ⟨_,field,_,inside,rfl⟩ := implication nat base
        obtain ⟨_,arg,_,res,rfl⟩ := implication nat read
        obtain rfl := Option.some.inj (arg.symm.trans (resolve_append field (methodScope count)))
        cases pos with
        | result ref _ => cases ref
        | field guard sub =>
          exact ih sub inside arm res (by simpa [List.count_cons] using motive)
            (pending.push .proof) ready.2 (handler (premise guard ready.1))
    | some x =>
      obtain ⟨_,sp⟩ := recursiveIndex_some detect
      have ne : dom ≠ Form.atom 0 := by
        intro eq
        have bad := congrArg (fun t => (Eliminators.spine t).1) (natSpine_raw key sp)
        simp [eq,Form.dataRaw,Eliminators.spine_apps,Eliminators.spine] at bad
      obtain ⟨_,arm,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨_,field,_,inside,rfl⟩ := implication ne base
      obtain ⟨_,arg,_,res,rfl⟩ := implication ne read
      obtain rfl := Option.some.inj (arg.symm.trans (resolve_append field (methodScope count)))
      rw [natSpine_eq sp] at field
      obtain ⟨e,ix,atChild⟩ := resolve_nats key field
      have child := ready.1
      rw [atChild.meaning,nat_values,update,if_pos rfl] at child
      have more : Ready ks P ρ (hs ++ [(q,x)]) := by
        intro item mem
        rcases List.mem_append.mp mem with earlier | last
        · exact pending item earlier
        · obtain rfl := List.mem_singleton.mp last
          exact ⟨e,ix,child.2 _ rfl⟩
      cases pos with
      | result ref _ => cases ref
      | field domain sub =>
        exact ih sub inside arm res (by simpa [List.count_cons] using motive)
          (more.push .proof) ready.2 (handler (premise domain ready.1))
  | atom | head | natArg =>
    rw [projectedArm] at projected
    obtain ⟨xs,sp,rfl⟩ := Option.map_eq_some_iff.mp projected
    rw [natSpine_eq sp] at base
    obtain ⟨ys,readXs,atResult⟩ := resolve_nats key base
    rw [atResult.produces,nat_values] at ready
    rw [← address_inj ready]
    exact apply_hypotheses motive pending readXs read handler
  | _ => simp [projectedArm] at projected

theorem motive_result {f t b head} (key : Form.dataRaw head = .atom k)
    (pos : Positive k arity a) (base : resolve [] f .nil = some a)
    (projected : projectedArm m head (count+1) [] f = some t)
    (read : resolve (methodScope count) t .nil = some b)
    (ready : Produces k (update W k (strengthen W k (onIndices P))) (address ns)
      ρ δ (Core.cons P μ) a)
    (handler : holds (atoms W) (families W) ρ b δ (Core.cons P μ)) : P ns :=
  method (count:=count) key pos base projected read rfl (by simp [Ready]) ready handler

#print axioms resolve_nats
#print axioms motive_result
end No.IndexPositive
