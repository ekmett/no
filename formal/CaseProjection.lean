import DataSignature
import EliminatorStep

/- Project natural-indexed cases and induction when the erased subject
   is ignored. An induction handler keeps the original child at grade
   zero and receives its hypothesis in the original field grade. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)
open Kernel (Grade)
open Index (Ix)

abbrev Pending := List (Grade × List Ix)

def shiftPending (hs : Pending) : Pending := hs.map fun h => (h.1,h.2.map Index.shift)

-- The body of each hypothesis and the final result see all earlier
-- hypotheses. Keep the indices inside each spine in declaration order.
def projectedResult (k : Nat) (hs : Pending) (xs : List Ix) : Form :=
  match hs with
  | [] => .motive k xs
  | (q,ys) :: rest => .arr false q (.motive k ys)
      (projectedResult (k+1) (shiftPending rest) (xs.map Index.shift))
termination_by hs.length
decreasing_by simp [shiftPending]

private def collectNats (head : Form) : Form → List Ix → Option (List Ix)
  | .natArg a x, xs => collectNats head a (x::xs)
  | a, xs => if a = head then some xs else none

def natSpine (head a : Form) := collectNats head a []

theorem natSpine_eq {head a xs} (ok : natSpine head a = some xs) :
    a = xs.foldl Form.natArg head := by
  suffices ∀ t ys, collectNats head t ys = some xs →
      ys.foldl Form.natArg t = xs.foldl Form.natArg head from this a [] ok
  intro t ys read
  induction t generalizing ys with
  | natArg a x ih => exact ih (x::ys) read
  | _ => simp [collectNats] at read; obtain ⟨rfl,rfl⟩ := read; rfl

theorem natSpine_raw {head f a xs} (key : Form.dataRaw head = .atom f)
    (ok : natSpine head a = some xs) : a.dataRaw = apps (.atom f) (xs.map indexRaw) := by
  have unfoldArgs (t : Form) (ys : List Ix) :
      (ys.foldl Form.natArg t).dataRaw = apps t.dataRaw (ys.map indexRaw) := by
    induction ys generalizing t with
    | nil => rfl
    | cons y ys ih => exact ih (.natArg t y)
  rw [natSpine_eq ok,unfoldArgs,key]

def recursiveIndex (m : Rule) (head a : Form) : Option (Option (List Ix)) :=
  if m = .induction then
    match head.dataRaw with
    | .atom f => if (direct f a.dataRaw).isSome then some <$> natSpine head a else some none
    | _ => none
  else some none

theorem recursiveIndex_some {m head a xs} (ok : recursiveIndex m head a = some (some xs)) :
    m = .induction ∧ natSpine head a = some xs := by
  unfold recursiveIndex at ok
  split at ok <;> try simp at ok
  rename_i mode
  split at ok <;> try contradiction
  split at ok <;> simp [Option.map_eq_some_iff] at ok
  exact ⟨mode,ok⟩

def projectedArm (m : Rule) (head : Form) (k : Nat) (hs : Pending) : Form → Option Form
  | .all _ b => return .all false (← projectedArm m head (k+1) (shiftPending hs) b)
  | .allMotive _ n b => return .allMotive false n (← projectedArm m head (k+1) (shiftPending hs) b)
  | .implicitNat b => return .arr true .zero (.atom 0) (← projectedArm m head (k+1) (shiftPending hs) b)
  | .arr _ q a b => do
    match ← recursiveIndex m head a with
    | some xs => return .arr true .zero a (← projectedArm m head (k+1) (shiftPending (hs ++ [(q,xs)])) b)
    | none => return .arr true q a (← projectedArm m head (k+1) (shiftPending hs) b)
  | t@(.atom _) | t@(.head _) | t@(.natArg ..) => projectedResult k hs <$> natSpine head t
  | _ => none

def projectedCase (m : Rule) (head : Form) (n : Nat) (arm : Form) (rest : List Form) : Form :=
  let ps := List.replicate n Parameter.nat
  let args := (List.range n).reverse.map fun i => Ix.var (i+2)
  .allMotive false n (implicitParams ps (.arr true .one (subject head ps)
    (.arr false (handlerGrade m) (tupleForm arm rest) (.motive (n+2) args))))

def DataBlock.projected (d : DataBlock) (m : Rule) : Option Form := do
  guard (m ≠ .simple ∧ d.params = List.replicate d.params.length .nat)
  let a :: as ← (d.ctors.map Prod.snd).mapM (projectedArm m d.head (d.params.length+1) []) | failure
  let t := projectedCase m d.head d.params.length a as
  guard (t.supported && (remaining 256 t 32768).isSome)
  return t

theorem DataBlock.projected_mode {d : DataBlock} {m t} (ok : d.projected m = some t) :
    m ≠ .simple := by
  simp [projected,guard,Option.bind_eq_some_iff] at ok
  exact ok.1.1

theorem DataBlock.projected_shape {d : DataBlock} {m t} (ok : d.projected m = some t) :
    d.params = List.replicate d.params.length .nat ∧ ∃ a as,
      (d.ctors.map Prod.snd).mapM (projectedArm m d.head (d.params.length+1) []) = some (a :: as) ∧
      t = projectedCase m d.head d.params.length a as := by
  simp [projected,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,params⟩,xs,arms,rest⟩ := ok
  cases xs with
  | nil => contradiction
  | cons a as =>
    simp [Option.bind_eq_some_iff] at rest
    exact ⟨params,a,as,by simpa using arms,rest.2.symm⟩


-- An IH concludes at the motive in the outer telescope. Its last
-- argument is the erased recursive child. A constructor's original
-- fields are scoped before this motive and cannot mention it.
private def eraseDomain (k : Nat) (a : Raw) : Raw :=
  match a with
  | .app p (.var _) => if (spine p).1 = .var k then p else a
  | _ => a

private theorem domain_fixed {d a} (n) (good : Scoped d a) :
    eraseDomain (n+1+d) a = a := by
  unfold eraseDomain
  split
  · rename_i p _
    split
    · rename_i h
      have used : Ref.bound (n+1+d) ∈ refs 0 p := by
        rw [← spine_eq p,refs_apps,h]
        simp [refs]
      have := good _ (List.mem_append_left _ used)
      omega
    · rfl
  · rfl

private def eraseAt (k : Nat) : Raw → Option Raw
  | .pi q a b => return .pi q (eraseDomain k a) (← eraseAt (k+1) b)
  | .both l r => return .both (← eraseAt k l) (← eraseAt k r)
  | .app p _ => if (spine p).1 = .var k then some p else none
  | _ => none

def eraseArm (n : Nat) := eraseAt (n+1)

-- Recover arity from the declared products, independently of the
-- expected family. The subject and bundle are the last two binders.
def eraseSubject : Raw → Option Raw
  | .pi .zero m b => do
    let (ts,r) := telescope b
    let (q,hs) :: (.one,s) :: rev := ts.reverse | failure
    let n := rev.length
    let params := List.replicate n (Grade.zero,Raw.nat)
    let result := apps (.var (n+2)) (variables n 2)
    guard (rev.reverse = params ∧ m = products (params ++ [(.zero,s)]) .universe ∧
      r = .app result (.var 1))
    return .pi .zero (motiveKind n)
      (products params (.pi .one s (.pi q (← eraseArm n hs) result)))
  | _ => none

private theorem ix_shift (x : Ix) : indexRaw (Index.shift x) = lift 1 0 (indexRaw x) := by
  induction x <;> simp_all [indexRaw,Index.shift,Index.replace,lift]

private theorem ix_lift (x : Ix) (i j : Nat) :
    lift i 0 (lift j 0 (indexRaw x)) = lift (j+i) 0 (indexRaw x) := by
  induction x <;> simp_all [indexRaw,lift,Nat.add_assoc]

private theorem shifted (xs : List Ix) :
    (xs.map Index.shift).map indexRaw = (xs.map indexRaw).map (lift 1 0) := by
  simp [List.map_map,Function.comp_def,ix_shift]

private theorem lifts (xs : List Ix) (i j : Nat) :
    ((xs.map indexRaw).map (lift j 0)).map (lift i 0) =
      (xs.map indexRaw).map (lift (j+i) 0) := by
  simp [List.map_map,Function.comp_def,ix_lift]

-- Match the current mixed indices with the raw children recorded at
-- their introduction levels. Both lists stay in declaration order.
private inductive Links (d : Nat) : Pending → List Child → Prop where
  | nil : Links d [] []
  | cons {q : Grade} {x y : List Ix} {i hs cs} :
      i ≤ d → y.map indexRaw = (x.map indexRaw).map (lift (d-i) 0) → Links d hs cs →
      Links d ((q,y)::hs) (⟨i,q,x.map indexRaw⟩::cs)

private theorem Links.step {d hs cs} (rel : Links d hs cs) :
    Links (d+1) (shiftPending hs) cs := by
  induction rel with
  | nil => exact .nil
  | @cons q x y i hs cs le eq rest ih =>
    apply Links.cons (Nat.le_succ_of_le le) _ ih
    rw [shifted,eq,lifts,show d-i+1 = d+1-i by omega]

private theorem Links.push {d hs cs} (rel : Links d hs cs) (q : Grade) (x : List Ix) :
    Links d (hs ++ [(q,x)]) (cs ++ [⟨d,q,x.map indexRaw⟩]) := by
  induction rel with
  | nil => exact .cons (Nat.le_refl _) (by simp [show lift 0 0 = id from funext (lift_zero 0)]) .nil
  | cons le eq _ ih => exact .cons le eq ih

private def conclusion (n d j : Nat) (cs : List Child) (xs : List Raw) (v : Raw) :=
  products (cs.zipIdx j |>.map fun (c,l) => hypothesis n d c l)
    (.app (apps (.var (n+1+(d+j)+cs.length)) (xs.map (lift cs.length 0))) v)

private theorem conclude {d j : Nat} {hs cs} (rel : Links (d+j) hs cs)
    (n : Nat) (xs : List Ix) (v : Raw) :
    eraseAt (n+1+(d+j)) (conclusion n d j cs (xs.map indexRaw) v) =
      some (projectedResult (n+1+(d+j)) hs xs).dataRaw := by
  induction cs generalizing hs j xs with
  | nil =>
    cases rel
    simp [projectedResult,conclusion,products,eraseAt,Form.dataRaw,spine_apps,spine,
      show lift 0 0 = id from funext (lift_zero 0)]
  | cons c cs ih =>
    cases rel with
    | @cons q y z i hs _ _ eq tail =>
      have next := ih (j:=j+1) tail.step (xs.map Index.shift)
      rw [projectedResult,Form.dataRaw,Form.dataRaw]
      simp only [conclusion,List.zipIdx_cons,List.map_cons,List.length_cons,
        shifted,lifts,Nat.add_assoc] at next ⊢
      rw [Nat.add_comm 1 cs.length] at next
      simp only [products,List.foldr_cons] at next ⊢
      rw [eraseAt,Nat.add_assoc n,Nat.add_assoc 1 (d+j),Nat.add_assoc d j,next]
      simp [hypothesis,eraseDomain,spine_apps,spine,eq,Nat.add_assoc]

private def rawArm (m : Rule) (f n d : Nat) (c : Raw) (cs : List Child) (v : Raw) :=
  let (bs,r) := telescope c
  let rows := (bs.zipIdx d).map (splitField m f)
  products (rows.map Prod.fst)
    (conclusion n (d+bs.length) 0 (cs ++ rows.filterMap Prod.snd) (spine r).2 v)

private theorem raw_step (m f n d q a b cs v) :
    rawArm m f n d (.pi q a b) cs v =
      let row := splitField m f ((q,a),d)
      .pi row.1.1 row.1.2 (rawArm m f n (d+1) b (cs ++ row.2.toList) v) := by
  dsimp only [rawArm,telescope,List.zipIdx_cons,List.map_cons,List.filterMap_cons,
    List.length_cons,products,List.foldr_cons]
  rw [show ∀ n, d+(n+1) = d+1+n by omega]
  cases (splitField m f ((q,a),d)).2 <;> simp

private def Fields (d : Nat) (c : Raw) :=
  ∀ b ∈ (telescope c).1.zipIdx d, Scoped b.2 b.1.2

private theorem Fields.pi {d q a b} (ok : Fields d (.pi q a b)) :
    Scoped d a ∧ Fields (d+1) b := by
  simpa [Fields,telescope] using ok

private theorem unchanged {m f a q d}
    (miss : m = Rule.induction → direct f a = none) :
    splitField m f ((q,a),d) = ((q,a),none) := by
  cases m with
  | simple | dependent => rfl
  | induction => simp [splitField,miss]

private theorem unmarked {m f head a} (key : Form.dataRaw head = .atom f)
    (ok : recursiveIndex m head a = some none) :
    m = Rule.induction → direct f a.dataRaw = none := by
  intro h
  apply Classical.byContradiction
  intro bad
  have some : (direct f a.dataRaw).isSome := Option.isSome_iff_ne_none.mpr bad
  simp [recursiveIndex,h,key,some,Option.map_eq_some_iff] at ok

private theorem direct_motive (f n : Nat) : direct f (motiveKind n) = none := by
  cases n <;> simp [motiveKind,List.replicate_succ,products,direct,spine]

private theorem project_fields {m f n d c cs v t hs head}
    (key : Form.dataRaw head = .atom f) (scope : Fields d (Form.dataRaw c))
    (rel : Links d hs cs) (ok : projectedArm m head (n+1+d) hs c = some t) :
    eraseAt (n+1+d) (rawArm m f n d c.dataRaw cs v) = some t.dataRaw := by
  induction c generalizing d cs t hs with
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih =>
    simp [projectedArm,Option.bind_eq_some_iff] at ok
    obtain ⟨b,step,rfl⟩ := ok
    simp only [Form.dataRaw] at scope ⊢
    rw [raw_step]
    dsimp only
    rw [unchanged (by intro _; first | exact direct_motive _ _ | simp [direct,spine]),eraseAt]
    simp only [Option.toList_none,List.append_nil,domain_fixed n scope.pi.1]
    rw [Nat.add_assoc (n+1) d,ih scope.pi.2 rel.step step]
    rfl
  | arr _ q a b _ ih =>
    simp only [Form.dataRaw] at scope ⊢
    rw [raw_step]
    dsimp only
    rw [projectedArm] at ok
    obtain ⟨child,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases child with
    | none =>
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨t,h,rfl⟩ := ok
      rw [unchanged (unmarked key read),eraseAt]
      simp only [Option.toList_none,List.append_nil,domain_fixed n scope.pi.1]
      rw [Nat.add_assoc (n+1) d,ih scope.pi.2 rel.step h]
      rfl
    | some x =>
      obtain ⟨rfl,hit⟩ := recursiveIndex_some read
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨t,h,rfl⟩ := ok
      have recField : direct f a.dataRaw = some (x.map indexRaw) := by
        rw [natSpine_raw key hit]
        simp [direct,spine_apps,spine]
      simp only [splitField,recField]
      rw [eraseAt,domain_fixed n scope.pi.1]
      simp only [Option.toList_some]
      rw [Nat.add_assoc (n+1) d,ih scope.pi.2 (rel.push q x).step h]
      rfl
  | atom | head | natArg =>
    simp [projectedArm,Option.map_eq_some_iff] at ok
    obtain ⟨xs,got,rfl⟩ := ok
    rw [natSpine_raw key got]
    simp [rawArm,telescope_apps (h:=.atom f) rfl,spine_apps,spine,products]
    exact conclude (j:=0) rel n xs v
  | _ => simp [projectedArm] at ok

theorem projectedArm_raw {m head f n c t} (mode : m ≠ Rule.simple)
    (key : Form.dataRaw head = .atom f) (valid : ctorOK f n (Form.dataRaw c))
    (ok : projectedArm m head (n+1) [] c = some t) (slot : Nat) :
    eraseArm n (arm m f n (slot,c.dataRaw)) = some t.dataRaw := by
  have scope : Fields 0 c.dataRaw := by
    intro row mem
    exact field_scoped (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 row mem)
  let bs := (telescope c.dataRaw).1
  let children := (bs.zipIdx.map (splitField m f)).filterMap Prod.snd
  let v := apps (.atom slot) (variables bs.length children.length)
  have eq : arm m f n (slot,c.dataRaw) = rawArm m f n 0 c.dataRaw [] v := by
    simp [arm,rawArm,conclusion,products,v,bs,children,mode]
  rw [eq]
  exact project_fields key scope .nil ok

private theorem arm_list {m head f n} (mode : m ≠ Rule.simple)
    (key : Form.dataRaw head = .atom f) (first : Nat) {cs as : List Form}
    (valid : ∀ c ∈ cs, ctorOK f n c.dataRaw)
    (ok : cs.mapM (projectedArm m head (n+1) []) = some as) :
    ((dataFamily f (List.replicate n .nat) cs first).ctors.map (arm m f n)).mapM (eraseArm n) =
      some (as.map Form.dataRaw) := by
  simp only [dataFamily]
  rw [← List.zipIdx_map_fst 0 cs] at ok valid
  generalize cs.zipIdx = rows at *
  induction rows generalizing as with
  | nil => simp at ok; subst as; rfl
  | cons row rows ih =>
    obtain ⟨c,i⟩ := row
    obtain ⟨good,rest⟩ := List.forall_mem_cons.mp valid
    simp only [List.map_cons,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨a,h,tail,t,rfl⟩ := ok
    simp only [List.map_cons,List.mapM_cons,projectedArm_raw mode key good h,ih rest t]
    rfl

private theorem erase_tuple {n} {arms : List Raw} {a : Form} {as : List Form}
    (ok : arms.mapM (eraseArm n) = some ((a::as).map Form.dataRaw)) :
    eraseArm n (tuple arms) = some (tupleForm a as).dataRaw := by
  have step (x : Raw) (xs : List Raw) (y : Form) (ys : List Form) :
      (x::xs).mapM (eraseArm n) = some ((y::ys).map Form.dataRaw) ↔
      eraseArm n x = some y.dataRaw ∧ xs.mapM (eraseArm n) = some (ys.map Form.dataRaw) := by
    simp [List.mapM_cons,Option.bind_eq_some_iff]
  induction as generalizing a arms with
  | nil =>
    cases arms with
    | nil => simp at ok
    | cons x xs =>
      obtain ⟨hx,rest⟩ := (step x xs a []).mp ok
      cases xs with
      | nil => exact hx
      | cons => simp [List.mapM_cons,Option.bind_eq_some_iff] at rest
  | cons b bs ih =>
    cases arms with
    | nil => simp at ok
    | cons x xs =>
      obtain ⟨hx,rest⟩ := (step x xs a (b::bs)).mp ok
      cases xs with
      | nil => simp at rest
      | cons y ys =>
        have later := ih rest
        unfold eraseArm at hx later ⊢
        rw [tuple,eraseAt,hx,later]
        rfl

private theorem parse_products (bs : Telescope) (t : Raw) (endTy : telescope t = ([],t)) :
    telescope (products bs t) = (bs,t) := by
  induction bs with
  | nil => exact endTy
  | cons b bs ih =>
    change telescope (.pi b.1 b.2 (products bs t)) = _
    simp [telescope,ih]

private theorem erase_generated {s : Family} {m n hs} (mode : m ≠ Rule.simple)
    (idx : s.indices = List.replicate n (.many,.nat))
    (arms : eraseArm n (handlers s m) = some hs) :
    eraseSubject (generated s m) =
      some (.pi .zero (motiveKind n)
        (products (List.replicate n (.zero,.nat))
          (.pi .one s.subject (.pi (handlerGrade m) hs
            (apps (.var (n+2)) (variables n 2)))))) := by
  let params := List.replicate n (Grade.zero,Raw.nat)
  let value := apps (.var (n+2)) (variables n 2)
  have op : generated s m =
      .pi .zero (products (params ++ [(.zero,s.subject)]) .universe)
        (products (params ++ [(.one,s.subject),(handlerGrade m,handlers s m)])
          (.app value (.var 1))) := by
    simp only [generated,motive,motiveArgs,result,if_neg mode,Family.erased,
      idx,List.length_replicate,List.map_replicate]
    rfl
  rw [op,eraseSubject,parse_products _ _ rfl]
  simp [params,value,arms,guard]

private theorem projected_handlers {d : DataBlock} {m a as} (mode : m ≠ Rule.simple)
    (h : (d.ctors.map Prod.snd).mapM (projectedArm m d.head (d.params.length+1) []) = some (a::as)) :
    eraseArm d.params.length (handlers d.family m) = some (tupleForm a as).dataRaw := by
  unfold handlers
  rw [d.indexCount]
  apply erase_tuple
  have ctors : d.family.ctors = (dataFamily d.family.id
      (List.replicate d.params.length .nat) (d.ctors.map Prod.snd) d.first).ctors := rfl
  rw [ctors]
  apply arm_list mode d.checkedCase.1 d.first _ h
  intro c mem
  obtain ⟨⟨name,c⟩,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp hit
  exact (d.constructorAt slot).2

private theorem erase_refs {k t u} (ok : eraseAt k t = some u) (d : Nat) :
    refs d u ⊆ refs d t := by
  have domain (d j a) : refs d (eraseDomain j a) ⊆ refs d a := by
    unfold eraseDomain
    split
    · split
      · exact List.subset_append_left _ _
      · exact List.Subset.refl _
    · exact List.Subset.refl _
  induction t generalizing k u d with
  | pi _ a _ _ ih =>
    simp [eraseAt,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hit,rfl⟩ := ok
    rw [refs,refs,List.append_subset]
    exact ⟨(domain d k a).trans (List.subset_append_left _ _),
      (ih hit (d+1)).trans (List.subset_append_right _ _)⟩
  | both _ _ l r =>
    simp [eraseAt,Option.bind_eq_some_iff] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    rw [refs,refs,List.append_subset]
    exact ⟨(l left d).trans (List.subset_append_left _ _),
      (r right d).trans (List.subset_append_right _ _)⟩
  | app =>
    simp [eraseAt] at ok
    obtain ⟨_,rfl⟩ := ok
    exact List.subset_append_left _ _
  | _ => simp [eraseAt] at ok

-- Projection deletes arguments, so it cannot introduce a dependence
-- on the subject or the enclosing indices of the caller.
theorem DataBlock.projected_handler_refs {d : DataBlock} {m a as i} (mode : m ≠ Rule.simple)
    (h : (d.ctors.map Prod.snd).mapM (projectedArm m d.head (d.params.length+1) []) = some (a::as))
    (hit : Ref.bound i ∈ refs 0 (tupleForm a as).dataRaw) : i = d.params.length+1 := by
  rw [← d.indexCount]
  apply handler_refs m d.checkedCase.2.2.1
  exact erase_refs (projected_handlers mode h) 0 hit

theorem DataBlock.projected_raw {d : DataBlock} {m t} (ok : d.projected m = some t) :
    eraseSubject (generated d.family m) = some t.dataRaw := by
  have mode := projected_mode ok
  obtain ⟨params,a,as,h,rfl⟩ := projected_shape ok
  have key := d.checkedCase.1
  have idx := DataBlock.natural_indices params
  have subj : (subject d.head d.params).dataRaw = d.family.subject := by
    rw [subject_raw,key,Family.subject,d.indexCount]
  have hs := projected_handlers mode h
  rw [erase_generated mode idx hs]
  dsimp only [projectedCase]
  rw [Form.dataRaw,← params,d.implicit_raw]
  simp [Form.dataRaw,Family.erased,idx,subj,variables,List.map_map,Function.comp_def,indexRaw]

#print axioms DataBlock.projected_shape
#print axioms projectedArm_raw
#print axioms DataBlock.projected_handler_refs
#print axioms DataBlock.projected_raw
end No.EventText
