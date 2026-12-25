import DataSignature
import EliminatorStep

/- Project unary dependent cases and induction when the erased subject
   is ignored. An induction handler keeps the original child at grade
   zero and receives its hypothesis in the original field grade. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)
open Kernel (Grade)
open Index (Ix)

abbrev Pending := List (Grade × Ix)

def shiftPending (hs : Pending) : Pending := hs.map fun h => (h.1,Index.shift h.2)

-- A pending index lives in the current mixed telescope. Crossing a
-- field or an earlier induction hypothesis shifts every such index.
def projectedResult (k : Nat) (hs : Pending) (x : Ix) : Form :=
  match hs with
  | [] => .motive k x
  | (q,y) :: rest => .arr false q (.motive k y)
      (projectedResult (k+1) (shiftPending rest) (Index.shift x))
termination_by hs.length
decreasing_by simp [shiftPending]

def recursiveIndex (m : Rule) (head a : Form) : Option (Option Ix) :=
  if m = .induction then
    match head.dataRaw with
    | .atom f =>
      if (direct f a.dataRaw).isSome then
        match a with
        | .natArg h x => if h = head then some (some x) else none
        | _ => none
      else some none
    | _ => none
  else some none

theorem recursiveIndex_some {m head a x} (ok : recursiveIndex m head a = some (some x)) :
    m = .induction ∧ a = .natArg head x := by
  unfold recursiveIndex at ok
  split at ok <;> grind

def projectedArm (m : Rule) (head : Form) (k : Nat) (hs : Pending) : Form → Option Form
  | .all _ b => return .all false (← projectedArm m head (k+1) (shiftPending hs) b)
  | .allMotive _ b => return .allMotive false (← projectedArm m head (k+1) (shiftPending hs) b)
  | .implicitNat b => return .arr true .zero (.atom 0) (← projectedArm m head (k+1) (shiftPending hs) b)
  | .arr _ q a b => do
    match ← recursiveIndex m head a with
    | some x => return .arr true .zero a (← projectedArm m head (k+1) (shiftPending (hs ++ [(q,x)])) b)
    | none => return .arr true q a (← projectedArm m head (k+1) (shiftPending hs) b)
  | .natArg h i => if h = head then some (projectedResult k hs i) else none
  | _ => none

def projectedCase (m : Rule) (head arm : Form) (rest : List Form) : Form :=
  .allMotive false (.implicitNat (.arr true .one (subject head [.nat])
    (.arr false (handlerGrade m) (tupleForm arm rest) (.motive 3 (.var 2)))))

def DataBlock.projected (d : DataBlock) (m : Rule) : Option Form := do
  guard (m ≠ .simple ∧ d.params = [.nat])
  let a :: as ← (d.ctors.map Prod.snd).mapM (projectedArm m d.head 2 []) | failure
  let t := projectedCase m d.head a as
  guard (t.supported && (remaining 256 t 32768).isSome)
  return t

theorem DataBlock.projected_mode {d : DataBlock} {m t} (ok : d.projected m = some t) :
    m ≠ .simple := by
  simp [projected,guard,Option.bind_eq_some_iff] at ok
  exact ok.1.1

theorem DataBlock.projected_shape {d : DataBlock} {m t} (ok : d.projected m = some t) :
    d.params = [.nat] ∧ ∃ a as, (d.ctors.map Prod.snd).mapM (projectedArm m d.head 2 []) =
      some (a :: as) ∧ t = projectedCase m d.head a as := by
  simp [projected,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨_,params⟩,xs,arms,rest⟩ := ok
  cases xs with
  | nil => contradiction
  | cons a as =>
    simp [Option.bind_eq_some_iff] at rest
    exact ⟨params,a,as,by simpa using arms,rest.2.symm⟩

-- An IH domain has the outer motive at the head, its natural
-- argument, and a reference to the earlier erased child. An original
-- constructor domain is scoped before that motive and cannot match.
private def eraseDomain (k : Nat) (a : Raw) : Raw :=
  match a with
  | .app (.app (.var j) x) (.var _) => if k = j then .app (.var j) x else a
  | _ => a

private theorem domain_fixed {d a} (good : Scoped d a) : eraseDomain (2+d) a = a := by
  unfold eraseDomain
  split
  · rename_i j x y
    split
    · rename_i e
      have := good j (by simp [refs])
      omega
    · rfl
  · rfl

private def eraseAt (k : Nat) : Raw → Option Raw
  | .pi q a b => return .pi q (eraseDomain k a) (← eraseAt (k+1) b)
  | .both l r => return .both (← eraseAt k l) (← eraseAt k r)
  | .app (.app (.var x) i) _ => if x = k then some (.app (.var x) i) else none
  | _ => none

def eraseArm := eraseAt 2

-- The projected motive ranges over naturals. Preserve the outer
-- linear subject and the actual grade of the method bundle.
def eraseSubject : Raw → Option Raw
  | .pi .zero (.pi .zero .nat (.pi .zero h .universe))
      (.pi .zero .nat (.pi .one s (.pi q hs (.app (.app (.var 3) (.var 2)) (.var 1))))) => do
    guard (h = s)
    return .pi .zero (.pi .many .nat .universe)
      (.pi .zero .nat (.pi .one s (.pi q (← eraseArm hs) (.app (.var 3) (.var 2)))))
  | _ => none

private theorem ix_shift (x : Ix) : indexRaw (Index.shift x) = lift 1 0 (indexRaw x) := by
  induction x <;> simp_all [indexRaw,Index.shift,Index.replace,lift]

private theorem ix_lift (x : Ix) (i j : Nat) :
    lift i 0 (lift j 0 (indexRaw x)) = lift (j+i) 0 (indexRaw x) := by
  induction x <;> simp_all [indexRaw,lift,Nat.add_assoc]

-- Match the current mixed indices with the raw children recorded at
-- their introduction levels. Both lists stay in declaration order.
private inductive Links (d : Nat) : Pending → List Child → Prop where
  | nil : Links d [] []
  | cons {q : Grade} {x y : Ix} {i hs cs} :
      i ≤ d → indexRaw y = lift (d-i) 0 (indexRaw x) → Links d hs cs →
      Links d ((q,y)::hs) (⟨i,q,[indexRaw x]⟩::cs)

private theorem Links.step {d hs cs} (rel : Links d hs cs) :
    Links (d+1) (shiftPending hs) cs := by
  induction rel with
  | nil => exact .nil
  | @cons q x y i hs cs le eq rest ih =>
    apply Links.cons (Nat.le_succ_of_le le) _ ih
    rw [ix_shift,eq,ix_lift,show d-i+1 = d+1-i by omega]

private theorem Links.push {d hs cs} (rel : Links d hs cs) (q : Grade) (x : Ix) :
    Links d (hs ++ [(q,x)]) (cs ++ [⟨d,q,[indexRaw x]⟩]) := by
  induction rel with
  | nil => exact .cons (Nat.le_refl _) (by simp) .nil
  | cons le eq _ ih => exact .cons le eq ih

private def conclusion (d j : Nat) (cs : List Child) (xs : List Raw) (v : Raw) :=
  products (cs.zipIdx j |>.map fun (c,l) => hypothesis 1 d c l)
    (.app (apps (.var (2+(d+j)+cs.length)) (xs.map (lift cs.length 0))) v)

private theorem conclude {d j : Nat} {hs cs} (rel : Links (d+j) hs cs) (x : Ix) (v : Raw) :
    eraseAt (2+(d+j)) (conclusion d j cs [indexRaw x] v) =
      some (projectedResult (2+(d+j)) hs x).dataRaw := by
  induction cs generalizing hs j x with
  | nil =>
    cases rel
    simp [projectedResult,conclusion,products,apps,eraseAt,Form.dataRaw]
  | cons c cs ih =>
    cases rel with
    | @cons q y z i hs _ _ eq tail =>
      have next := ih (j:=j+1) tail.step (Index.shift x)
      rw [projectedResult,Form.dataRaw,Form.dataRaw]
      simp only [conclusion,List.zipIdx_cons,List.map_cons,List.length_cons,
        List.map_nil,ix_shift,ix_lift,Nat.add_assoc] at next ⊢
      rw [Nat.add_comm 1 cs.length] at next
      simp only [products,List.foldr_cons] at next ⊢
      rw [eraseAt,Nat.add_assoc 2 (d+j),Nat.add_assoc d j,next]
      simp [hypothesis,eraseDomain,apps,eq,Nat.add_assoc]

private def rawArm (m : Rule) (f d : Nat) (c : Raw) (cs : List Child) (v : Raw) :=
  let (bs,r) := telescope c
  let rows := (bs.zipIdx d).map (splitField m f)
  products (rows.map Prod.fst)
    (conclusion (d+bs.length) 0 (cs ++ rows.filterMap Prod.snd) (spine r).2 v)

private theorem raw_step (m f d q a b cs v) :
    rawArm m f d (.pi q a b) cs v =
      let row := splitField m f ((q,a),d)
      .pi row.1.1 row.1.2 (rawArm m f (d+1) b (cs ++ row.2.toList) v) := by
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
  simp [recursiveIndex,h,key,some] at ok
  split at ok <;> grind

private theorem project_fields {m f d c cs v t hs head}
    (key : Form.dataRaw head = .atom f) (scope : Fields d (Form.dataRaw c))
    (rel : Links d hs cs) (ok : projectedArm m head (2+d) hs c = some t) :
    eraseAt (2+d) (rawArm m f d c.dataRaw cs v) = some t.dataRaw := by
  induction c generalizing d cs t hs with
  | all _ _ ih | allMotive _ _ ih | implicitNat _ ih =>
    simp [projectedArm,Option.bind_eq_some_iff] at ok
    obtain ⟨b,step,rfl⟩ := ok
    simp only [Form.dataRaw] at scope ⊢
    rw [raw_step]
    dsimp only
    rw [unchanged (by intro _; simp [direct,spine]),eraseAt]
    simp only [Option.toList_none,List.append_nil,domain_fixed scope.pi.1]
    rw [Nat.add_assoc 2 d,ih scope.pi.2 rel.step step]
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
      simp only [Option.toList_none,List.append_nil,domain_fixed scope.pi.1]
      rw [Nat.add_assoc 2 d,ih scope.pi.2 rel.step h]
      rfl
    | some x =>
      obtain ⟨rfl,rfl⟩ := recursiveIndex_some read
      simp [Option.bind_eq_some_iff] at ok
      obtain ⟨t,h,rfl⟩ := ok
      have recField : direct f (Form.natArg head x).dataRaw = some [indexRaw x] := by
        simp [direct,Form.dataRaw,key,spine]
      simp only [splitField,recField]

      rw [eraseAt,domain_fixed scope.pi.1]
      simp only [Option.toList_some]
      rw [Nat.add_assoc 2 d,ih scope.pi.2 (rel.push q x).step h]
      rfl
  | natArg h x =>
    simp [projectedArm] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [rawArm,Form.dataRaw,key,telescope,spine,products]
    exact conclude (j:=0) rel x v
  | _ => simp [projectedArm] at ok

theorem projectedArm_raw {m head f c t} (mode : m ≠ Rule.simple)
    (key : Form.dataRaw head = .atom f) (valid : ctorOK f 1 (Form.dataRaw c))
    (ok : projectedArm m head 2 [] c = some t) (slot : Nat) :
    eraseArm (arm m f 1 (slot,c.dataRaw)) = some t.dataRaw := by
  have scope : Fields 0 c.dataRaw := by
    intro row mem
    exact field_scoped (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 row mem)
  let bs := (telescope c.dataRaw).1
  let children := (bs.zipIdx.map (splitField m f)).filterMap Prod.snd
  let v := apps (.atom slot) (variables bs.length children.length)
  have eq : arm m f 1 (slot,c.dataRaw) = rawArm m f 0 c.dataRaw [] v := by
    simp [arm,rawArm,conclusion,products,v,bs,children,mode]
  rw [eq]
  exact project_fields key scope .nil ok

private theorem arm_list {m head f} (mode : m ≠ Rule.simple)
    (key : Form.dataRaw head = .atom f) (first : Nat) {cs as : List Form}
    (valid : ∀ c ∈ cs, ctorOK f 1 c.dataRaw)
    (ok : cs.mapM (projectedArm m head 2 []) = some as) :
    ((dataFamily f [.nat] cs first).ctors.map (arm m f 1)).mapM eraseArm =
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

private theorem erase_tuple {arms : List Raw} {a : Form} {as : List Form}
    (ok : arms.mapM eraseArm = some ((a::as).map Form.dataRaw)) :
    eraseArm (tuple arms) = some (tupleForm a as).dataRaw := by
  have step (x : Raw) (xs : List Raw) (y : Form) (ys : List Form) :
      (x::xs).mapM eraseArm = some ((y::ys).map Form.dataRaw) ↔
      eraseArm x = some y.dataRaw ∧ xs.mapM eraseArm = some (ys.map Form.dataRaw) := by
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

theorem DataBlock.projected_raw {d : DataBlock} {m t} (ok : d.projected m = some t) :
    eraseSubject (generated d.family m) = some t.dataRaw := by
  have mode := projected_mode ok
  obtain ⟨params,a,as,h,rfl⟩ := projected_shape ok
  have key := d.checkedCase.1
  have idx : d.family.indices = [(.many,.nat)] := by
    unfold DataBlock.family
    rw [params]
    rfl
  have subj : (subject d.head [.nat]).dataRaw = d.family.subject := by
    rw [subject,subject,Form.dataRaw,key,Family.subject,idx]
    rfl
  have hs : eraseArm (handlers d.family m) = some (tupleForm a as).dataRaw := by
    unfold handlers
    rw [idx,List.length_singleton]
    apply erase_tuple
    have ctors : d.family.ctors =
        (dataFamily d.family.id [.nat] (d.ctors.map Prod.snd) d.first).ctors := rfl
    rw [ctors]
    apply arm_list mode key d.first _ h
    intro c mem
    obtain ⟨⟨name,c⟩,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp hit
    simpa [params] using (d.constructorAt slot).2
  have op : generated d.family m =
      .pi .zero (.pi .zero .nat (.pi .zero d.family.subject .universe))
        (.pi .zero .nat (.pi .one d.family.subject
          (.pi (handlerGrade m) (handlers d.family m) (.app (.app (.var 3) (.var 2)) (.var 1))))) := by
    rw [generated,motive,motiveArgs,if_neg mode,Family.erased,idx,result,if_neg mode]
    rfl
  rw [op,eraseSubject]
  simp [projectedCase,Form.dataRaw,subj,hs,guard,indexRaw]

#print axioms DataBlock.projected_shape
#print axioms projectedArm_raw
#print axioms DataBlock.projected_raw
end No.EventText
