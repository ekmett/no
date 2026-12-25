import FamilyModel
import CaseHead

/- Interpret the generated simple eliminator at the same fixed point as
   its constructor declarations. The result is a small proposition. A
   constructor producing the subject's address selects the handler that
   supplies that proposition from its own fields. -/
namespace No.IndexPositive
open EventText Index IndexEvents CasePrefix
open Eliminators (telescope)

variable {k n : Nat} {i : Address} {v : Props} {R : Relations}
  {ρ : Env} {δ : Props} {μ : Motives} {a : Ty}

private theorem cons_ren {α : Type} (z : α) (f : Nat → α) (ν : Nat → Nat) :
    Core.cons z f ∘ Core.liftIndex ν = Core.cons z (f ∘ ν) := by
  funext i
  cases i <;> rfl

private theorem produces_ren (a : Ty) (ν τ κ : Nat → Nat) (ρ δ μ) :
    Produces k v R i ρ δ μ (renAll ν τ κ a) ↔
    Produces k v R i (ρ ∘ ν) (δ ∘ τ) (μ ∘ κ) a := by
  induction a using Ty.rec (motive_2 := fun _ => True) generalizing ρ δ μ ν τ κ with
  | family p xs => rw [renAll,Produces,Produces,args_renAll]
  | pi _ _ ih | allTy _ ih | allMotive _ ih =>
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
private theorem rebase {f} (read : readTy [] f = some a) (h : Produces k v R i ρ δ μ a)
    (ρ' δ' μ') : Produces k v R i ρ' δ' μ' a := by
  have law (ν : Nat → Nat) :=
    produces_ren (k:=k) (v:=v) (R:=R) (i:=i) a ν ν ν
      (weave ρ ρ') (weave δ δ') (weave μ μ')
  simp only [read_fixed read] at law
  have l := law (fun i => i*2)
  have r := law (fun i => i*2+1)
  rw [even,even,even] at l
  rw [odd,odd,odd] at r
  exact r.mp (l.mpr h)

private theorem arm_result {p} (pos : Positive k n a) (h : Produces k v R i ρ δ μ a)
    (arm : holds v R ρ (ret n a p) δ μ) : holds v R ρ p δ μ := by
  induction pos generalizing ρ δ μ p with
  | result => exact arm
  | nat _ ih =>
    obtain ⟨x,body⟩ := h
    exact (weakening v R ρ x p δ μ).mp (ih body (arm x))
  | ty _ ih =>
    obtain ⟨P,body⟩ := h
    exact (weakening_ty v R ρ δ P p μ).mp (ih body (arm P))
  | motive _ ih =>
    obtain ⟨P,body⟩ := h
    exact (weakening_motive v R ρ δ μ P p).mp (ih body (arm P))
  | field _ _ ih => exact ih h.2 (arm h.1)

private theorem pick {i m hand t} (pos : Pick i m hand t)
    (ok : holds v R ρ hand δ μ) : holds v R ρ t δ μ := by
  induction pos with
  | single => exact ok
  | first => exact ok.1
  | next _ ih => exact ih ok.2

private def Headed (k : Nat) (f : Form) : Prop :=
  f ≠ .atom 0 ∧ ∀ {ks xs a}, resolve ks f xs = some a → ∃ ys, a = .family k ys

private theorem subject_head (ps : List Parameter) : Headed k (subject (.head k) ps) := by
  suffices ∀ f, Headed k f → Headed k (subject f ps) by
    apply this
    exact ⟨by simp,fun h => ⟨_,(Option.some.inj h).symm⟩⟩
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
    (ok : Realizes v R ds) (mem : d ∈ ds) (head : d.head = .head k)
    (items : d.ctors.map Prod.snd = c::cs) (out : ks[j]? = some .typeVar)
    (read : resolve ks (.arr true .one (subject d.head d.params) (.arr false .one
        (tupleForm (branch (j+1) c) (cs.map (branch (j+1)))) (.bound (j+2)))) .nil = some a)
    (ρ δ μ) : holds v R ρ a δ μ := by
  rw [head] at read
  have tuple : tupleForm (branch (j+1) c) (cs.map (branch (j+1))) ≠ .atom 0 := by
    cases cs with
    | nil => cases c <;> simp [tupleForm,branch]
    | cons => simp [tupleForm]
  have family := subject_head (k:=k) d.params
  have notNat := family.1
  simp [resolve,guard,Option.bind_eq_some_iff,out] at read
  obtain ⟨_,subj,_,⟨_,hand,rfl⟩,rfl⟩ := read
  obtain ⟨xs,rfl⟩ := family.2 subj
  intro value algebra
  obtain ⟨i,name,f,a,_,_,_,row,ctor,ready⟩ := (ok.image mem head _).mp value
  have hit : (c::cs)[i]? = some f := by rw [← items]; simp [row]
  obtain ⟨_,arm,which⟩ := CasePrefix.select hit hand
  have selected := pick which algebra
  have pos := positive head row ctor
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
      resolve roles body .nil = some b → ∀ ρ δ μ, holds v R ρ b δ μ)
    (ρ δ μ) : holds v R ρ a δ μ := by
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

theorem Realizes.eliminator (ok : Realizes v R ds) (mem : d ∈ ds)
    (head : d.head = .head k) (read : readTy [] d.caseType = some a)
    (ρ δ μ) : holds v R ρ a δ μ := by
  obtain ⟨c,cs,items,eq⟩ := d.shape
  simp [eq,readTy,caseForm,resolve,guard,Option.bind_eq_some_iff] at read
  obtain ⟨_,⟨_,body,rfl⟩,_⟩ := read
  rw [holds]
  intro P
  refine parameters (j:=0) d.params rfl body ?_ _ _ _
  intro roles b ref
  rw [Nat.zero_add] at ref
  exact terminal ok mem head items ref

-- These are exactly the object slots supplied by indexed blocks.
-- Other globals, including unindexed blocks and arbitrary postulates,
-- must be justified separately under the final interpretation.
def Generated (h : Header) (j : Nat) := ∃ d ∈ h.data, ∃ k, d.head = .head k ∧
  (j = d.caseSlot ∨ ∃ (i : Nat) (name : String), ∃ f,
    d.ctors[i]? = some (name,f) ∧ j = d.first+i)

variable {h : Header} {g : Graph} {s : IndexEvents.Statement}

theorem generated {j} (built : IndexEvents.model h g = some s)
    (slot : s.globals[j]? = some a) (owned : Generated h j) (v R ρ δ μ) :
    holds v (model v R h.data) ρ a δ μ := by
  obtain ⟨d,mem,k,head,hit⟩ := owned
  have ok := realizes h.history v R
  have installed := h.history.slots d mem
  rcases hit with rfl | ⟨i,name,f,row,rfl⟩
  · obtain ⟨_,read,ty⟩ := CaseFlow.mixed_read built installed.caseAt
    obtain rfl := Option.some.inj (slot.symm.trans ty)
    exact (normal_ok _ _ _ _ _ μ).mpr (ok.eliminator mem head read ρ δ μ)
  · obtain ⟨_,read,ty⟩ := CaseFlow.mixed_read built (installed.ctorAt row)
    obtain rfl := Option.some.inj (slot.symm.trans ty)
    exact (normal_ok _ _ _ _ _ μ).mpr (ok.constructor mem head row read ρ δ μ)

def Remaining (h : Header) (s : IndexEvents.Statement) (v R ρ δ μ) :=
  ∀ (j : Nat) a, s.globals[j]? = some a → ¬ Generated h j →
    holds v (model v R h.data) ρ a δ μ

theorem valid (built : IndexEvents.model h g = some s) (other : Remaining h s v R ρ δ μ) :
    Valid v (model v R h.data) ρ s.globals δ μ := by
  intro a mem
  obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
  by_cases owned : Generated h j
  · exact generated built slot owned v R ρ δ μ
  · exact other j a slot owned

theorem witness {dag rows inputs} (decoded : IndexEvents.statement h dag = some s)
    (accepted : IndexEvents.witness s rows = some inputs)
    (other : Remaining h s v R ρ δ μ) : holds v (model v R h.data) ρ s.goal δ μ := by
  obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp decoded
  exact witness_holds decoded accepted v _ ρ δ μ (valid built other)

-- The arithmetic opening supplies a checked indexed program. Only
-- nongenerated object slots retain a semantic premise on its context.
theorem linked {source dag tape record}
    (link : EventProof.linkText dag source tape record = true)
    (parsed : header source = some h) (graph : readGraph h dag = some g)
    (indexed : g.indexed = true) :
    ∃ s, IndexEvents.model h g = some s ∧ ∀ v R ρ δ μ, Remaining h s v R ρ δ μ →
      holds v (model v R h.data) ρ s.goal δ μ := by
  obtain ⟨_,_,_,src,interpreted,_,_,_,ok⟩ := EventProof.text_evidence link
  obtain rfl := Option.some.inj (src.symm.trans parsed)
  simp [EventProof.interpret,graph,indexed,Option.bind_eq_some_iff] at interpreted
  obtain ⟨_,_,s,built,_,_,rfl⟩ := interpreted
  obtain ⟨_,_,sound,_⟩ := ok
  exact ⟨s,built,fun v R ρ δ μ other => sound v _ ρ δ μ (valid built other)⟩


-- All fibers are empty when every constructor needs a recursive child.
-- This distinguishes the least solution from a self-supporting one.
private def needs (k : Nat) : Ty → Bool
  | .pi _ b | .allTy b | .allMotive b => needs k b
  | .arr _ a b => (match a with | .family j _ => j == k | _ => false) || needs k b
  | _ => false

private theorem no_layer (req : needs k a)
    (ready : Produces k v (update R k (fun _ => False)) i ρ δ μ a) : False := by
  induction a using Ty.rec (motive_2 := fun _ => True) generalizing ρ δ μ with
  | pi _ _ ih | allTy _ ih | allMotive _ ih =>
    obtain ⟨_,h⟩ := ready
    exact ih req h
  | arr _ a b _ ih =>
    cases a <;> simp [needs] at req <;> try exact ih req ready.2
    rcases req with rfl|last
    · simpa [holds,update] using ready.1
    · exact ih last ready.2
  | nil | nat | ty => trivial
  | _ => contradiction

def unseeded (d : DataBlock) (k : Nat) :=
  d.ctors.all fun c => (readTy [] c.2).any (needs k)

theorem Realizes.empty (ok : Realizes v R ds) (mem : d ∈ ds)
    (head : d.head = .head k) (blocked : unseeded d k) (i) : ¬ R k i := by
  rw [ok d mem k head]
  apply least_sub (X:=fun _ => False) _ i
  rintro addr ⟨j,name,f,a,ρ,δ,μ,row,read,ready⟩
  have req := List.all_eq_true.mp blocked _ (List.mem_of_getElem? row)
  exact no_layer (by simpa [read] using req) ready

private def covers (d : DataBlock) (j : Nat) : Bool :=
  match d.head with
  | .head _ => decide (d.first ≤ j ∧ j ≤ d.caseSlot)
  | _ => false

def dataOnly (h : Header) (n : Nat) : Bool :=
  (List.range n).all fun j => h.data.any fun d => covers d j

theorem covered (all : dataOnly h s.globals.length) (v R ρ δ μ) : Remaining h s v R ρ δ μ := by
  intro j a slot external
  exfalso
  apply external
  have bound := (List.getElem?_eq_some_iff.mp slot).choose
  obtain ⟨d,mem,region⟩ := List.any_eq_true.mp (List.all_eq_true.mp all j (List.mem_range.mpr bound))
  unfold covers at region
  split at region <;> try contradiction
  rename_i k head
  refine ⟨d,mem,k,head,?_⟩
  by_cases eq : j = d.caseSlot
  · exact .inl eq
  · simp [DataBlock.caseSlot] at region eq
    have lt : j - d.first < d.ctors.length := by omega
    obtain ⟨name,f,hit⟩ : ∃ name f, d.ctors[j-d.first]? = some (name,f) :=
      ⟨_,_,List.getElem?_eq_getElem lt⟩
    exact .inr ⟨j-d.first,name,f,hit,by omega⟩

def blocked (h : Header) : Ty → Bool
  | .family k _ => h.data.any fun d => decide (d.head = .head k) && unseeded d k
  | _ => false

theorem data_witness {dag rows inputs} (decoded : IndexEvents.statement h dag = some s)
    (all : dataOnly h s.globals.length) (accepted : IndexEvents.witness s rows = some inputs)
    (v R ρ δ μ) : holds v (model v R h.data) ρ s.goal δ μ :=
  witness decoded accepted (covered all v R ρ δ μ)

theorem impossible {dag} (decoded : IndexEvents.statement h dag = some s)
    (all : dataOnly h s.globals.length) (empty : blocked h s.goal) (rows : String) :
    IndexEvents.witness s rows = none := by
  cases accepted : IndexEvents.witness s rows with
  | none => rfl
  | some inputs =>
    have valid := data_witness decoded all accepted (fun _ => False) (fun _ _ => True)
      (fun _ => 0) (fun _ => False) noMotives
    cases goal : s.goal <;> rw [goal] at empty valid <;> try contradiction
    obtain ⟨d,mem,cond⟩ := List.any_eq_true.mp empty
    obtain ⟨head,blocked⟩ := Bool.and_eq_true_iff.mp cond
    exact ((realizes h.history _ _).empty mem (of_decide_eq_true head) blocked _ valid).elim

theorem rejects_void {dag} (decoded : IndexEvents.statement h dag = some s)
    (all : dataOnly h s.globals.length) (goal : s.goal = .allTy (.tvar 0)) (rows : String) :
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
  let (globals,goal) ← profile h
  return (dataOnly h globals.length,blocked h (normal goal))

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

#print axioms Realizes.eliminator
#print axioms generated
#print axioms valid
#print axioms witness
#print axioms linked
#print axioms Realizes.empty
#print axioms data_witness
#print axioms impossible
#print axioms rejects_void
end No.IndexPositive
