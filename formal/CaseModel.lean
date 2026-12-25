import InductionArm
import CaseHead
import CaseMotive

/- Interpret ordinary cases and the projected dependent cases and induction
   at the same fixed point as their constructors. The result is a small
   proposition. Its dependence on the subject is limited to the natural indices. -/
namespace No.IndexPositive
open EventText Index IndexEvents CasePrefix
open Eliminators (telescope)

variable {k n : Nat} {i : Address} {W : World}
  {ρ : Env} {δ : Props} {μ : Motives} {a : Ty}

private theorem cons_ren {α : Type} (z : α) (f : Nat → α) (ν : Nat → Nat) :
    Core.cons z f ∘ Core.liftIndex ν = Core.cons z (f ∘ ν) := by
  funext i
  cases i <;> rfl

private theorem produces_ren (a : Ty) (ν τ κ : Nat → Nat) (ρ δ μ) :
    Produces k W i ρ δ μ (renAll ν τ κ a) ↔
    Produces k W i (ρ ∘ ν) (δ ∘ τ) (μ ∘ κ) a := by
  induction a using Ty.rec (motive_2 := fun _ => True) generalizing ρ δ μ ν τ κ with
  | base t => cases t <;> rfl
  | family p xs => rw [renAll,Produces,Produces,args_renAll]
  | pi _ _ ih | allTy _ ih | allMotive _ _ ih =>
    simp only [renAll,Produces]
    apply exists_congr
    intro x
    rw [ih,cons_ren]
  | arr _ a b _ ih => rw [renAll,Produces,Produces,renAll_ok,ih]
  | nil | nat | ty => trivial
  | _ => rfl

private def weave {α : Type} (a b : Nat → α) (i : Nat) :=
  if i%2 = 0 then a (i/2) else b (i/2)

private theorem even {α : Type} (a b : Nat → α) :
    weave a b ∘ (fun i => i*2) = a := by
  funext i
  simp [weave]

private theorem odd {α : Type} (a b : Nat → α) :
    weave a b ∘ (fun i => i*2+1) = b := by
  funext i
  simp [weave,show (i*2+1)/2 = i by omega]

-- A constructor is closed. Its witnesses can be replayed in the
-- environment extended by the result type, indices and subject.
private theorem rebase {f} (read : readTy [] f = some a) (h : Produces k W i ρ δ μ a)
    (ρ' δ' μ') : Produces k W i ρ' δ' μ' a := by
  have law (ν : Nat → Nat) :=
    produces_ren (k:=k) (W:=W) (i:=i) a ν ν ν
      (weave ρ ρ') (weave δ δ') (weave μ μ')
  simp only [read_fixed read] at law
  have l := law (fun i => i*2)
  have r := law (fun i => i*2+1)
  rw [even,even,even] at l
  rw [odd,odd,odd] at r
  exact r.mp (l.mpr h)

private theorem arm_result {p} (pos : Positive k n a) (h : Produces k W i ρ δ μ a)
    (arm : holds (atoms W) (families W) ρ (ret n a p) δ μ) : holds (atoms W) (families W) ρ p δ μ := by
  induction pos generalizing ρ δ μ p with
  | result => exact arm
  | nat _ ih =>
    obtain ⟨x,body⟩ := h
    exact (weakening (atoms W) (families W) ρ x p δ μ).mp (ih body (arm x))
  | ty _ ih =>
    obtain ⟨P,body⟩ := h
    exact (weakening_ty (atoms W) (families W) ρ δ P p μ).mp (ih body (arm P))
  | motive _ ih =>
    obtain ⟨P,body⟩ := h
    exact (weakening_motive (atoms W) (families W) ρ δ μ P p).mp (ih body (arm P))
  | field _ _ ih => exact ih h.2 (arm h.1)

private theorem pick {i m hand t} (pos : Pick i m hand t)
    (ok : holds (atoms W) (families W) ρ hand δ μ) : holds (atoms W) (families W) ρ t δ μ := by
  induction pos with
  | single => exact ok
  | first => exact ok.1
  | next _ ih => exact ih ok.2

private def Headed (k : Nat) (f : Form) : Prop :=
  f ≠ .atom 0 ∧ ∀ {ks xs a}, resolve ks f xs = some a → ∃ ys, At k a ys

private theorem subject_head {h} (key : Form.dataRaw h = .atom k) (ps : List Parameter) :
    Headed k (subject h ps) := by
  suffices ∀ f, Headed k f → Headed k (subject f ps) by
    apply this
    exact ⟨fun eq => by rw [eq] at key; contradiction, fun read => ⟨_,head_at key read⟩⟩
  induction ps with
  | nil => exact fun _ h => h
  | cons p ps ih =>
    intro f h
    cases p <;> apply ih <;> refine ⟨by simp,?_⟩ <;>
      intro ks xs a read <;>
      obtain ⟨_,_,arg⟩ := Option.bind_eq_some_iff.mp read <;>
      exact h.2 arg

variable {ds : List DataBlock} {d : DataBlock}

private theorem terminal {ks : Roles} {c cs j}
    (ok : Realizes W ds) (mem : d ∈ ds)
    (items : d.ctors.map Prod.snd = c::cs) (out : ks[j]? = some .typeVar)
    (read : resolve ks (.arr true .one (subject d.head d.params) (.arr false .one
        (tupleForm (branch (j+1) c) (cs.map (branch (j+1)))) (.bound (j+2)))) .nil = some a)
    (ρ δ μ) : holds (atoms W) (families W) ρ a δ μ := by
  have tuple : tupleForm (branch (j+1) c) (cs.map (branch (j+1))) ≠ .atom 0 := by
    cases cs with
    | nil => cases c <;> simp [tupleForm,branch]
    | cons => simp [tupleForm]
  have family := subject_head d.checkedCase.1 d.params
  have notNat := family.1
  simp [resolve,guard,Option.bind_eq_some_iff,out] at read
  obtain ⟨_,subj,_,⟨_,hand,rfl⟩,rfl⟩ := read
  obtain ⟨xs,here⟩ := family.2 subj
  intro value algebra
  obtain ⟨i,name,f,a,_,_,_,row,ctor,ready⟩ := (ok.image mem _).mp ((here.meaning ..).mp value)
  have hit : (c::cs)[i]? = some f := by rw [← items]; simp [row]
  obtain ⟨_,arm,which⟩ := CasePrefix.select hit hand
  have selected := pick which algebra
  have pos := positive row ctor
  have given := rebase ctor ready ρ δ μ
  have result : resolve (.proof :: ks) (.bound (j+1)) .nil =
      some (.tvar ((ks.take j).count .typeVar)) := by simp [resolve,guard,out]
  simp [readTy,guard,Option.bind_eq_some_iff] at ctor
  have eq := branch_at (ks:=[]) (tail:=.proof :: ks) (i:=j+1) ctor.2.1
    (by simpa using result) (by simpa using arm)
  rw [eq] at selected
  exact arm_result pos given selected

private theorem parameters {ks : Roles} {body j} (ps : List Parameter)
    (out : ks[j]? = some .typeVar)
    (read : resolve ks (implicitParams ps body) .nil = some a)
    (finish : ∀ (roles : Roles) b, roles[j+ps.length]? = some .typeVar →
      resolve roles body .nil = some b → ∀ ρ δ μ, holds (atoms W) (families W) ρ b δ μ)
    (ρ δ μ) : holds (atoms W) (families W) ρ a δ μ := by
  induction ps generalizing a ks j ρ δ μ with
  | nil => exact finish _ _ out read ρ δ μ
  | cons p ps ih =>
    cases p <;> simp [implicitParams,resolve,Option.bind_eq_some_iff] at read
    all_goals
      obtain ⟨_,read,rfl⟩ := read
      rw [holds]
      intro t
      refine ih (j:=j+1) out read ?_ _ _ _
      intro roles b ref
      apply finish roles b
      rwa [Nat.succ_add] at ref

theorem Realizes.eliminator (ok : Realizes W ds) (mem : d ∈ ds)
    (read : readTy [] d.caseType = some a)
    (ρ δ μ) : holds (atoms W) (families W) ρ a δ μ := by
  obtain ⟨c,cs,items,eq⟩ := d.shape
  simp [eq,readTy,caseForm,resolve,guard,Option.bind_eq_some_iff] at read
  obtain ⟨_,⟨_,body,rfl⟩,_⟩ := read
  rw [holds]
  intro P
  refine parameters (j:=0) d.params rfl body ?_ _ _ _
  intro roles b ref
  rw [Nat.zero_add] at ref
  exact terminal ok mem items ref

private theorem table_not_nat {m head first rest}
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

private theorem subject_nats (h : Form) (n : Nat) :
    subject h (List.replicate n .nat) = (boundIndices n).foldl Form.natArg h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,subject,ih,boundIndices,List.range_succ]

-- Crossing the two proof binders (subject and handler) leaves each
-- natural argument in its original position in the motive.
private theorem projected_target {xs} (n : Nat)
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

-- The natural parameters occur in declaration order in the application
-- and in reverse order in the lexical context.
private theorem quantify {ks : Roles} {body}
    (n : Nat) (read : resolve ks (implicitParams (List.replicate n .nat) body) .nil = some a)
    (finish : ∀ b, resolve (List.replicate n .index ++ ks) body .nil = some b →
        ∀ ρ, holds (atoms W) (families W) ρ b δ μ)
    (ρ : Env) : holds (atoms W) (families W) ρ a δ μ := by
  induction n generalizing ks a ρ with
  | zero => exact finish _ read ρ
  | succ n ih =>
    simp [List.replicate_succ,implicitParams,resolve,Option.bind_eq_some_iff] at read
    obtain ⟨_,inside,rfl⟩ := read
    intro x
    refine ih inside ?_ (Core.cons x ρ)
    intro b h
    exact finish _ (by simpa [List.replicate_succ',List.append_assoc] using h)

-- Both projected methods use the exact fiber of their constructor.
-- Induction additionally consumes all hypotheses at the child fibers.
theorem Realizes.projected (ok : Realizes W ds) (mem : d ∈ ds) {m t}
    (proj : d.projected m = some t) (read : readTy [] t = some a)
    (ρ δ μ) : holds (atoms W) (families W) ρ a δ μ := by
  obtain ⟨_,first,rest,arms,rfl⟩ := DataBlock.projected_shape proj
  have notNat := table_not_nat arms
  simp [readTy,projectedCase,resolve,guard,Option.bind_eq_some_iff,-List.map_reverse] at read
  obtain ⟨_,⟨_,body,rfl⟩,_⟩ := read
  rw [holds]
  intro P
  refine quantify d.params.length body ?_ ρ
  intro term bind r
  have head := d.checkedCase.1
  obtain ⟨_,subj,_,arrows,rfl⟩ := implication (subject_head head _).1 bind
  obtain ⟨_,table,_,last,rfl⟩ := implication notNat arrows
  rw [subject_nats] at subj
  obtain ⟨ys,indices,atSubj⟩ := resolve_nats head subj
  obtain rfl := Option.some.inj (last.symm.trans (projected_target _ indices))
  intro value algebra
  rw [atSubj.meaning,nat_values] at value
  suffices all : Sub (W d.family.id) (onIndices P) from all _ value _ rfl
  refine ok.induction mem (P:=onIndices P) ?_
  rintro _ ⟨i,name,f,a,_,_,_,row,ctor,ready⟩ j rfl
  have hit : (d.ctors.map Prod.snd)[i]? = some f := by simp [row]
  obtain ⟨arm,proj,found⟩ := mapped_slot arms hit
  obtain ⟨_,read,choice⟩ := select_tuple found table
  have given := rebase ctor ready r δ (Core.cons P μ)
  have pos := positive row ctor
  simp [readTy,guard,Option.bind_eq_some_iff] at ctor
  exact motive_result head pos ctor.2.1 proj read given (pick choice algebra)

-- Every checked data block contributes its constructors and ordinary
-- case. Only nongenerated global slots retain validity premises.
def Generated (h : Header) (j : Nat) := ∃ d ∈ h.data,
  (j = d.caseSlot ∨ ∃ (i : Nat) (name : String), ∃ f,
    d.ctors[i]? = some (name,f) ∧ j = d.first+i)

def interpretation (h : Header) (v : Props) (R : Relations) :=
  model (initial v R) h.data

abbrev Meaning (h : Header) (v : Props) (R : Relations) (ρ : Env) (a : Ty)
    (δ : Props) (μ : Motives) :=
  holds (atoms (interpretation h v R)) (families (interpretation h v R)) ρ a δ μ

variable {v : Props} {R : Relations}
variable {h : Header} {g : Graph} {s : IndexEvents.Statement}

theorem generated {j} (built : IndexEvents.model h g = some s)
    (slot : s.globals[j]? = some a) (owned : Generated h j) (v R ρ δ μ) :
    Meaning h v R ρ a δ μ := by
  obtain ⟨d,mem,hit⟩ := owned
  have ok := realizes h.history (initial v R)
  have installed := h.history.slots d mem
  rcases hit with rfl | ⟨i,name,f,row,rfl⟩
  · obtain ⟨_,read,ty⟩ := CaseFlow.mixed_read built installed.caseAt
    obtain rfl := Option.some.inj (slot.symm.trans ty)
    exact (normal_ok _ _ _ _ _ μ).mpr (ok.eliminator mem read ρ δ μ)
  · obtain ⟨_,read,ty⟩ := CaseFlow.mixed_read built (installed.ctorAt row)
    obtain rfl := Option.some.inj (slot.symm.trans ty)
    exact (normal_ok _ _ _ _ _ μ).mpr (ok.constructor mem row read ρ δ μ)

-- Invert the actual profile table, including any declarations appended
-- after the ordinary source objects.
private theorem slot_source {os : List α} {ts : List β} {f : α → Option β} {i : Nat} {t}
    (read : os.mapM f = some ts) (hit : ts[i]? = some t) :
    ∃ o, os[i]? = some o ∧ f o = some t := by
  induction os generalizing ts i with
  | nil => cases read; simp at hit
  | cons x os ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at read
    obtain ⟨_,first,_,more,rfl⟩ := read
    cases i with
    | zero => cases hit; exact ⟨x,rfl,first⟩
    | succ i => exact ih (i:=i) more hit

-- An active dependent graph appends the entire projection table.
-- Account for every entry, including those not used by the current term.
theorem projected {j} (built : IndexEvents.model h g = some s)
    (after : h.objects.length ≤ j) (slot : s.globals[j]? = some a) :
    ∃ d ∈ h.data, ∃ m ∈ indexedModes, ∃ t, d.projected m = some t ∧
      (h.objects ++ h.extra g)[j]? = some (d.operatorName m,t) ∧
      eraseSubject (Eliminators.generated d.family m) = some t.dataRaw ∧
      ∀ v R ρ δ μ, Meaning h v R ρ a δ μ := by
  simp [IndexEvents.model,profile,Option.bind_eq_some_iff,-List.mapM_append] at built
  obtain ⟨_,_,⟨table,_⟩,rfl⟩ := built
  simp [Statement.globals,Option.map_eq_some_iff] at slot
  obtain ⟨b,hit,rfl⟩ := slot
  obtain ⟨decl,src,read⟩ := slot_source table hit
  have present := src
  rw [List.getElem?_append_right after,Header.extra] at present
  split at present
  case isFalse => simp at present
  obtain ⟨d,mem,m,mode,t,proj,rfl⟩ := Header.projection_owner (List.mem_of_getElem? present)
  refine ⟨d,mem,m,mode,t,proj,src,DataBlock.projected_raw proj,?_⟩
  intro v R ρ δ μ
  exact (normal_ok _ _ _ _ _ μ).mpr ((realizes h.history (initial v R)).projected mem proj read ρ δ μ)

def Remaining (h : Header) (s : IndexEvents.Statement) (v R ρ δ μ) :=
  ∀ (j : Nat) a, j < h.objects.length → s.globals[j]? = some a → ¬ Generated h j →
    Meaning h v R ρ a δ μ

theorem valid (built : IndexEvents.model h g = some s) (other : Remaining h s v R ρ δ μ) :
    Valid (atoms (interpretation h v R)) (families (interpretation h v R)) ρ s.globals δ μ := by
  intro a mem
  obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
  by_cases source : j < h.objects.length
  · by_cases owned : Generated h j
    · exact generated built slot owned v R ρ δ μ
    · exact other j a source slot owned
  · obtain ⟨_,_,_,_,_,_,_,_,sound⟩ := projected built (Nat.le_of_not_lt source) slot
    exact sound v R ρ δ μ

theorem witness {dag rows inputs} (decoded : IndexEvents.statement h dag = some s)
    (accepted : IndexEvents.witness s rows = some inputs)
    (other : Remaining h s v R ρ δ μ) : Meaning h v R ρ s.goal δ μ := by
  obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp decoded
  exact witness_holds decoded accepted _ _ ρ δ μ (valid built other)

-- The arithmetic opening supplies a checked indexed program. Only
-- nongenerated source objects retain a semantic premise on its context.
theorem linked {source dag tape record}
    (link : EventProof.linkText dag source tape record = true)
    (parsed : header source = some h) (graph : readGraph h dag = some g)
    (indexed : g.indexed = true) :
    ∃ s, IndexEvents.model h g = some s ∧ ∀ v R ρ δ μ, Remaining h s v R ρ δ μ →
      Meaning h v R ρ s.goal δ μ := by
  obtain ⟨_,_,_,src,interpreted,_,_,_,ok⟩ := EventProof.text_evidence link
  obtain rfl := Option.some.inj (src.symm.trans parsed)
  simp [EventProof.interpret,graph,indexed,Option.bind_eq_some_iff] at interpreted
  obtain ⟨_,_,s,built,_,_,rfl⟩ := interpreted
  obtain ⟨_,_,sound,_⟩ := ok
  exact ⟨s,built,fun v R ρ δ μ other => sound _ _ ρ δ μ (valid built other)⟩

-- Connect a graph occurrence to the installed declaration and its
-- actual normalized slot. The checked projection retains the indices,
-- whose motive cannot inspect the erased constructor witness.
theorem linked_projected {source dag tape record i p}
    (link : EventProof.linkText dag source tape record = true)
    (parsed : header source = some h) (graph : readGraph h dag = some g)
    (hit : g.projection i = some p) :
    p.owner ∈ selected h g ∧ p.owner.params = List.replicate p.owner.params.length .nat ∧ p.mode ∈ indexedModes ∧
    p.raw = Eliminators.generated p.owner.family p.mode ∧
    eraseSubject p.raw = some p.form.dataRaw ∧
    (∀ ks j q, motiveArg g ks i j p.owner.params.length = some q →
      ∃ b t f, peelLams g p.owner.params.length j = some b ∧ g.code b = some (.lam t) ∧
        g.typeForm t = some f ∧ readTy (.proof :: (List.replicate p.owner.params.length .index ++ ks)) f = some q ∧
        Eliminators.Ref.bound 0 ∉ Eliminators.refs 0 f.dataRaw) ∧
    ∃ s b, IndexEvents.model h g = some s ∧
      s.globals[p.slot]? = some (.allMotive p.owner.params.length (normal b)) ∧
      ∀ v R ρ δ μ, Meaning h v R ρ (.allMotive p.owner.params.length (normal b)) δ μ ∧
        (Remaining h s v R ρ δ μ → Meaning h v R ρ s.goal δ μ) := by
  obtain ⟨h',g',_,src,read,_,ok,projections⟩ := linked_projection link
  have : h' = h := Option.some.inj (src.symm.trans parsed)
  subst h'
  have : g' = g := Option.some.inj (read.symm.trans graph)
  subst g'
  obtain ⟨_,chosen,_,params,raw,erased,s,_,b,built,_,which,ty,_,entry⟩ :=
    projections i p hit
  rw [which] at ok
  obtain ⟨_,_,sound,_⟩ := ok
  have dep : g.dependent i := by simp [Graph.dependent,hit]
  have mode : p.mode ∈ indexedModes := by
    have notSimple := DataBlock.projected_mode p.checked
    cases eq : p.mode <;> simp [indexedModes,eq] at notSimple ⊢
  refine ⟨chosen,params,mode,raw,erased,fun _ _ _ => projected_motive dep,s,b,built,entry,?_⟩
  intro v R ρ δ μ
  have mem := (read_projection graph hit).2.1
  have decl := (realizes h.history (initial v R)).projected mem p.checked ty ρ δ μ
  exact ⟨(normal_ok _ _ _ _ _ μ).mpr decl,fun other => sound _ _ ρ δ μ (valid built other)⟩

-- Recover the raw family key for both sorts of result.
private def atKey (k : Nat) : Ty → Bool
  | .family p _ => 3*p+1 == k
  | .base (.atom j) => 3*j == k
  | _ => false

private theorem atKey_at (hit : atKey k a) : ∃ xs, At k a xs := by
  cases a with
  | family _ xs => exact ⟨xs,.family (beq_iff_eq.mp hit)⟩
  | base t =>
    cases t <;> try contradiction
    exact ⟨_,.atom (beq_iff_eq.mp hit)⟩
  | _ => contradiction

-- All fibers are empty when every constructor needs a recursive child.
-- This distinguishes the least solution from a self-supporting one.
private def needs (k : Nat) : Ty → Bool
  | .pi _ b | .allTy b | .allMotive _ b => needs k b
  | .arr _ a b => atKey k a || needs k b
  | _ => false

private theorem no_layer (req : needs k a)
    (ready : Produces k (update W k (fun _ => False)) i ρ δ μ a) : False := by
  induction a using Ty.rec (motive_2 := fun _ => True) generalizing ρ δ μ with
  | pi _ _ ih | allTy _ ih | allMotive _ _ ih =>
    obtain ⟨_,h⟩ := ready
    exact ih req h
  | arr _ a b _ ih =>
    rw [needs,Bool.or_eq_true] at req
    rcases req with first|last
    · obtain ⟨xs,atHead⟩ := atKey_at first
      have impossible := (atHead.meaning ..).mp ready.1
      simp [update] at impossible
    · exact ih last ready.2
  | nil | nat | ty => trivial
  | _ => contradiction

def unseeded (d : DataBlock) :=
  d.ctors.all fun c => (readTy [] c.2).any (needs d.family.id)

theorem Realizes.empty (ok : Realizes W ds) (mem : d ∈ ds)
    (blocked : unseeded d) (i) : ¬ W d.family.id i := by
  rw [ok d mem]
  apply least_sub (X:=fun _ => False) _ i
  rintro addr ⟨j,name,f,a,ρ,δ,μ,row,read,ready⟩
  have req := List.all_eq_true.mp blocked _ (List.mem_of_getElem? row)
  exact no_layer (by simpa [read] using req) ready

private def covers (d : DataBlock) (j : Nat) : Bool :=
  decide (d.first ≤ j ∧ j ≤ d.caseSlot)

def dataOnly (h : Header) : Bool :=
  (List.range h.objects.length).all fun j => h.data.any fun d => covers d j

theorem covered (all : dataOnly h) (v R ρ δ μ) : Remaining h s v R ρ δ μ := by
  intro j a bound _ external
  exfalso
  apply external
  obtain ⟨d,mem,region⟩ := List.any_eq_true.mp (List.all_eq_true.mp all j (List.mem_range.mpr bound))
  have region := of_decide_eq_true region
  refine ⟨d,mem,?_⟩
  by_cases eq : j = d.caseSlot
  · exact .inl eq
  · simp [DataBlock.caseSlot] at region eq
    have lt : j - d.first < d.ctors.length := by omega
    obtain ⟨name,f,hit⟩ : ∃ name f, d.ctors[j-d.first]? = some (name,f) :=
      ⟨_,_,List.getElem?_eq_getElem lt⟩
    exact .inr ⟨j-d.first,name,f,hit,by omega⟩

def blocked (h : Header) (t : Ty) :=
  h.data.any fun d => atKey d.family.id t && unseeded d

theorem data_witness {dag rows inputs} (decoded : IndexEvents.statement h dag = some s)
    (all : dataOnly h) (accepted : IndexEvents.witness s rows = some inputs)
    (v R ρ δ μ) : Meaning h v R ρ s.goal δ μ :=
  witness decoded accepted (covered all v R ρ δ μ)

theorem impossible {dag} (decoded : IndexEvents.statement h dag = some s)
    (all : dataOnly h) (empty : blocked h s.goal) (rows : String) :
    IndexEvents.witness s rows = none := by
  cases accepted : IndexEvents.witness s rows with
  | none => rfl
  | some inputs =>
    have valid := data_witness decoded all accepted (fun _ => False) (fun _ _ => True)
      (fun _ => 0) (fun _ => False) noMotives
    obtain ⟨d,mem,cond⟩ := List.any_eq_true.mp empty
    obtain ⟨head,blocked⟩ := Bool.and_eq_true_iff.mp cond
    obtain ⟨_,atHead⟩ := atKey_at head
    have member := (atHead.meaning ..).mp valid
    exact ((realizes h.history _).empty mem blocked _ member).elim

theorem rejects_void {dag} (decoded : IndexEvents.statement h dag = some s)
    (all : dataOnly h) (goal : s.goal = .allTy (.tvar 0)) (rows : String) :
    IndexEvents.witness s rows = none := by
  cases accepted : IndexEvents.witness s rows with
  | none => rfl
  | some inputs =>
    have valid := data_witness decoded all accepted (fun _ => False) (fun _ _ => False)
      (fun _ => 0) (fun _ => False) noMotives
    rw [goal] at valid
    exact (valid False).elim

-- Use the declaration reader and its real global slots. A later block
-- and a constructor in another family cannot seed the first family.
private def probe (src : String) : Option (Bool × Bool) := do
  let h ← header src
  let (_,goal) ← profile h
  return (dataOnly h,blocked h (normal goal))

private def loopBlock := "%data chain : nat -> type where
  more : pi (0 n : nat). chain n -o chain (add n 1). %end. "
private def seededBlock := "%data chain : nat -> type where
  start : chain 0. more : pi (0 n : nat). chain n -o chain (add n 1). %end. "
private def boxBlock := "%data box : type -> type where wrap : pi (0 a : type). a -o box a. %end. "

#guard probe (loopBlock ++ "%synth use : chain 3.") == some (true,true)
#guard probe (loopBlock ++ boxBlock ++ "%synth use : chain 3.") == some (true,true)
#guard probe (seededBlock ++ "%synth use : chain 3.") == some (true,false)
#guard probe (loopBlock ++ "assume : chain 3. %synth use : chain 3.") == some (false,true)
#guard probe (seededBlock ++ boxBlock ++ "%data good : nat -> type where
  hide : box (chain 0) -o good 0. %end. %synth use : good 0.") == some (true,false)
#guard probe (boxBlock ++ "%data bad : nat -> type where
  hide : box (bad 0) -o bad 0. %end. %synth use : bad 0.") == none

#guard probe "%data loop : type where roll : loop -o loop. %end. %synth use : loop." ==
  some (true,true)
#guard probe "%data path : nat -> nat -> type where
  next : pi (0 i j : nat). path i j -o path j (add i j). %end.
  %synth use : path 0 1." == some (true,true)

#print axioms Realizes.eliminator
#print axioms Realizes.projected
#print axioms projected
#print axioms generated
#print axioms valid
#print axioms witness
#print axioms linked
#print axioms linked_projected
#print axioms Realizes.empty
#print axioms data_witness
#print axioms impossible
#print axioms rejects_void
end No.IndexPositive
