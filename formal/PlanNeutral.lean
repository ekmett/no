import PlanApplication

/- A choice between neutral heads retains its original type, mode and
   projection path. The branch key does not choose a particular linear
   address or a particular reusable variable of that same type. -/
namespace No.PlanTree.Neutral
set_option autoImplicit false
open Index Pattern Pattern.Telescope

abbrev Origin := Option (Ty × Bool) × List Bool
abbrev Key := Origin × List Mark

private def leaf (s : Scope) (e : Proof) : Option (Ty × Bool) :=
  match s.address e with
  | some j => s.locals[j]?.map (·,true)
  | none => match e with
    | .localVar i => s.context[i]?.map (·,false)
    | _ => none

private def trace (s : Scope) : Proof → Origin
  | .app _ _ f _ | .atTy _ _ f | .atNat _ _ f _ | .atMotive _ _ _ f => trace s f
  | .fst _ x => let v := trace s x; (v.1,true::v.2)
  | .snd _ x => let v := trace s x; (v.1,false::v.2)
  | e => (leaf s e,[])

-- A natural variable read through an ordinary port already has an
-- owner. Its bare index mark is independent of the fixed arguments.
private def fixed : Mark → Bool
  | .indexVar => false
  | _ => true

def key (s : Scope) (e : Proof) : Key := (trace s e,(stamp e).2.filter fixed)

structure Head (s : Scope) (ty : Ty) extends Route s ty where
  owner : Ty × Bool
  path : List Bool
  correct : ∀ {js es}, Permutation.Matches s.supply demand js → js.Nodup →
    ChoiceTape.Within bases es → key s (fill js es) = ((some owner,path),[])

private theorem live {s : Scope} {j : Nat} {ty : Ty} (hit : s.supply[j]? = some (.plain ty)) :
    key s (s.read j) = ((some (ty,true),[]),[]) := by
  have addr := (typed_port (s:=s) hit).2
  have entry : s.locals[j]? = some ty := by
    rw [← s.supply_ty,List.getElem?_map,hit]
    rfl
  unfold Scope.read at addr ⊢
  generalize locate s.grades j = v at addr ⊢
  rcases v with _ | ⟨k,i⟩
  · contradiction
  cases k <;> first | contradiction | simp [key,trace,leaf,addr,entry,stamp,fixed]

def linear (s : Scope) (ty : Ty) : Head s ty :=
  ⟨direct s (.plain ty),(ty,true),[],by
    intro js es reads _ _
    cases reads with
    | cons hit rest =>
      cases rest
      exact live hit⟩

private theorem reusable_key {s : Scope} {ty : Ty} {e : Proof}
    (var : bare e) (checked : Index.check s.context ty e)
    (free : UseCount.Cert (e.flow s.grades) ⟨0,0⟩) :
    key s e = ((some (ty,false),[]),[]) := by
  cases e <;> try contradiction
  rename_i i
  have entry : s.context[i]? = some ty := of_decide_eq_true checked
  have none : s.address (.localVar i) = none := by
    rw [Scope.address]
    generalize (Proof.localVar i).flow s.grades = u at free ⊢
    cases u <;> try rfl
    generalize h : (⟨0,0⟩ : UseCount.Pair) = v at free
    cases free; cases congrArg UseCount.Pair.count h
  simp [key,trace,leaf,none,entry,stamp]

def reusable (s : Scope) (ty : Ty) (ids : List Nat) : Option (Head s ty) := do
  let ⟨v,found⟩ ← (variables s ty ids).attach
  have shape : v.keys = [true] ∧ v.demand = [] := by
    simp only [variables] at found
    split at found <;> cases found
    exact ⟨rfl,rfl⟩
  return ⟨v.toRow,(ty,false),[],by
    intro js es reads nd picks
    obtain ⟨⟨_,typed,paid⟩,_⟩ := v.filled reads nd picks
    have var := v.tag reads nd picks
    rw [shape.1,List.mem_singleton] at var
    have empty : js = [] := by simpa [shape.2] using reads.length_eq
    subst js
    exact reusable_key var typed paid⟩

def project {s : Scope} {a b : Ty} (side : Bool) (h : Head s (.both a b))
    (ready : Ready s (.both a b)) : Head s (if side then a else b) :=
  ⟨projectRoute side h.toRow ready,h.owner,side::h.path,by
    intro js es reads nd picks
    have hit := congrArg Prod.fst (h.correct reads nd picks)
    change trace s _ = (some h.owner,h.path) at hit
    cases side <;> simp [projectRoute,key,trace,hit,stamp]⟩

abbrev Alternative (s : Scope) (goal : Ty) := Tagged s (Result s goal) (key s)

private theorem applied (s : Scope) (goal : Ty) (ts : List Step) (args : List Arg) (e : Proof) :
    trace s (applyArgs goal ts args e) = trace s e := by
  induction ts generalizing args e with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | input =>
      cases args with
      | nil => rfl
      | cons x xs =>
        rw [applyArgs,ih]
        unfold push
        split <;> rfl
    | _ => rw [applyArgs,ih]; rfl

def invoke {s : Scope} {goal : Ty} {ts : List Step} (ok : coherent s goal ts)
    (h : Head s (required goal ts)) (args : Inputs s (inputs ts)) : Alternative s goal :=
  ⟨invokeRoute ok h.toRow args,[((some h.owner,h.path),(tag 0 ts).2.filter fixed)],by
    intro js es reads nd picks
    let r := invokeRoute ok h.toRow args
    have capture : r.Captures (r.fill js es) js := ⟨reads,nd,es,picks,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,same,⟨live,ds,_,choice,rfl⟩,_,⟨use,dt,_,other,rfl⟩⟩ :=
      (invokeRoute_iff ok).mp capture
    have valid := h.correct live ds choice
    have len := inputs_length args use dt other
    simp only [key,Prod.mk.injEq] at valid
    rw [same]
    simp only [List.mem_singleton,key,applied,applied_marks _ len,List.filter_append,valid.1,
      valid.2,List.append_nil]⟩

#print axioms linear
#print axioms reusable
#print axioms project
#print axioms invoke
end No.PlanTree.Neutral
