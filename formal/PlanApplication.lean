import PlanBinding
import PlanCounts
import EventClosed

/- Keep every operand in the shared premise order until selection of
   a specialized declaration. The inverse peels exactly that order. -/
namespace No.PlanTree
open Index Pattern

private theorem support {f x} (h : Footprint.Uses f x) : UseCount.Supported f := by
  induction h <;> simp_all [UseCount.Supported]

private theorem fixed {s : Scope} {a e} (fits : Proof.fitsIn s.motives s.types s.indices e)
    (typed : Index.check s.context a e) (run : Usage.run (e.flow s.grades) [] = some []) :
    Result s a e ⟨0,0⟩ :=
  ⟨fits,typed,(UseCount.run_iff (support ((Footprint.exhausts 0 _).mp run))).mpr run⟩

deriving instance DecidableEq for Core.Evidence
deriving instance DecidableEq for Index.Proof

-- Application nodes visit the shared arguments in the first head's order.
-- At the head, move whole subderivations into declaration order. The
-- ordinal already determines this exchange, so no extra cells are needed.
abbrev Arg := Ty × Proof

private def domains (xs : List Ty) (goal : Ty) := xs.foldr (arrow .one) goal

-- The graph annotator records a direct index argument by atNat.
-- A computed natural goes through an ordinary nondependent application.
-- Rebuild the actual codomain after the selected exchange.
private def push (goal : Ty) (rest : List Arg) (f : Proof) : Arg → Proof
  | (.base .nat,.natural x) =>
    .atNat .one (weaken (domains (rest.map Prod.fst) goal)) f x
  | (a,x) => .app .one a f x

private def applyArgs (goal : Ty) : List Arg → Proof → Proof
  | [], e => e
  | x::xs, e => applyArgs goal xs (push goal xs e x)

@[simp] private theorem apply_owner (goal : Ty) (args : List Arg) (e : Proof) :
    owner (applyArgs goal args e) = owner e := by
  induction args generalizing e with
  | nil => rfl
  | cons x xs ih =>
    rw [applyArgs,ih]
    unfold push
    split <;> rfl

private def peel : Nat → Proof → List Arg → Option (Proof × List Arg)
  | 0, e, xs => some (e,xs)
  | n+1, .app .one a f x, xs => peel n f ((a,x)::xs)
  | n+1, .atNat .one _ f x, xs => peel n f ((.base .nat,.natural x)::xs)
  | _,_,_ => none

private theorem peel_apply (goal : Ty) (args : List Arg) (e : Proof) (rest : List Arg) (n : Nat) :
    peel (args.length+n) (applyArgs goal args e) rest = peel n e (args ++ rest) := by
  induction args generalizing e n with
  | nil => simp [applyArgs]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_add,← Nat.add_succ,applyArgs,ih]
    unfold push
    split <;> rfl

-- A direct natural argument records the shifted tail in the evidence.
-- The endpoint and domains must therefore be scoped normal forms.
abbrev Ready (s : Scope) (a : Ty) :=
  a.fitsIn s.motives s.types s.indices = true ∧ normal a = a

private structure Operand (s : Scope) where
  arg : Arg
  weight : Nat
  count : Nat
  fits : Ready s arg.1
  checked : Result s arg.1 arg.2 ⟨weight,count⟩

private def Operand.ty (a : Operand s) := a.arg.1

private theorem domains_ok {s : Scope} (xs : List (Operand s)) {goal}
    (ready : Ready s goal) : Ready s (domains (xs.map Operand.ty) goal) := by
  induction xs with
  | nil => exact ready
  | cons x xs ih =>
    have ok : Ready s x.ty := x.fits
    change Ready s (arrow .one x.ty (domains (xs.map Operand.ty) goal))
    by_cases h : x.ty = .base .nat
    · rw [arrow,if_pos h]
      exact ⟨IndexEvents.weaken_fits ih.1,by simp [normal,weaken,normal_ren,ih.2]⟩
    · rw [arrow,if_neg h]
      exact ⟨Bool.and_eq_true_iff.mpr ⟨ok.1,ih.1⟩,by simp [normal,ok.2,ih.2,arrow,h]⟩

private theorem apply_ok {s goal e w c} (args : List (Operand s))
    (ready : Ready s goal)
    (fn : Result s (domains (args.map Operand.ty) goal) e ⟨w,c⟩) :
    Result s goal (applyArgs goal (args.map Operand.arg) e)
      ⟨w + (args.map Operand.weight).sum,c + (args.map Operand.count).sum⟩ := by
  induction args generalizing e w c with
  | nil => simpa [domains,applyArgs] using fn
  | cons x xs ih =>
    have step : Result s (domains (xs.map Operand.ty) goal)
        (push goal (xs.map Operand.arg) e x.arg) ⟨w+x.weight,c+x.count⟩ := by
      obtain ⟨⟨a,y⟩,u,v,fits,arg⟩ := x
      change Result s (arrow .one a (domains (xs.map Operand.ty) goal)) e _ at fn
      dsimp only
      unfold push
      split <;> rename_i eq <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      · have rest := domains_ok xs ready
        simp only [List.map_map,show Prod.fst ∘ (Operand.arg (s:=s)) = Operand.ty from rfl]
        refine ⟨?_,?_,.seq fn.2.2 arg.2.2⟩
        · simpa [Proof.fitsIn,IndexEvents.weaken_fits rest.1,fn.1] using arg.1
        · simpa [Index.check,inst_weaken,rest.2,arrow] using fn.2.1
      · exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fits.1,fn.1⟩,arg.1⟩,
          Bool.and_eq_true_iff.mpr ⟨fn.2.1,arg.2.1⟩,.seq fn.2.2 arg.2.2⟩
    simpa [applyArgs,Nat.add_assoc] using ih step

private theorem sum_eq {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

-- Checked arguments carry their own domains, proofs and uses. Their
-- source order is recovered after undoing the selected head's exchange.
def Arguments (s : Scope) (ds : List Ty) (xs : List Arg) (w : UseCount.Pair) :=
  ∃ os : List (Operand s), os.map Operand.ty = ds ∧ os.map Operand.arg = xs ∧
    (os.map Operand.weight).sum = w.weight ∧ (os.map Operand.count).sum = w.count

abbrev Inputs (s : Scope) (ds : List Ty) := Row s (Arguments s ds)

def noInputs (s : Scope) : Inputs s [] :=
  ⟨[],[],fun _ _ => [],fun | [] => some ([],[]) | _ => none,by
    intro js es reads _ picks
    cases picks
    cases reads
    exact ⟨⟨[],rfl,rfl,rfl,rfl⟩,rfl⟩⟩

-- Independent collections of arguments have no joint ordinal. The
-- arities tell readback where to split the original operand list.
def appendInputs {s : Scope} {ds ts : List Ty} (l : Inputs s ds) (r : Inputs s ts) :
    Inputs s (ds ++ ts) :=
  ⟨l.demand ++ r.demand,l.bases ++ r.bases,
    fun js es =>
      l.fill (js.take l.demand.length) (es.take l.bases.length) ++
      r.fill (js.drop l.demand.length) (es.drop l.bases.length),
    fun xs => do
      let (j,e) ← l.positions (xs.take ds.length)
      let (k,f) ← r.positions (xs.drop ds.length)
      return (j++k,e++f),by
    intro js es reads distinct picks
    obtain ⟨left,right,rfl,ll,rr⟩ := Permutation.Matches.append_iff.mp reads
    obtain ⟨lf,rt,rfl,fst,snd⟩ := ChoiceTape.Within.append_iff.mp picks
    obtain ⟨⟨xs,types,x,lw,lc⟩,origL⟩ :=
      l.filled ll (distinct.sublist (List.sublist_append_left _ _)) fst
    obtain ⟨⟨ys,rfl,y,rw,rc⟩,origR⟩ :=
      r.filled rr (distinct.sublist (List.sublist_append_right _ _)) snd
    have len : ds.length = (l.fill left lf).length := by
      rw [← x,← types,List.length_map,List.length_map]
    simp only [← ll.length_eq,List.take_left,List.drop_left,← fst.length_eq]
    refine ⟨⟨xs++ys,by simp [types],by simp [x,y],?_,?_⟩,by simp [len,origL,origR]⟩
    · simp [lw,rw]
      simp [Permutation.powerSum]
    · simp [lc,rc]⟩

private def consInput {s : Scope} {a ds} (ready : Ready s a)
    (x : Route s a) (xs : Inputs s ds) : Inputs s (a::ds) :=
  ⟨x.demand ++ xs.demand,x.bases ++ xs.bases,
    fun js es =>
      (a,x.fill (js.take x.demand.length) (es.take x.bases.length)) ::
        xs.fill (js.drop x.demand.length) (es.drop x.bases.length),
    fun args => do
      let (_,y)::ys := args | failure
      let (j,e) ← x.positions y
      let (k,f) ← xs.positions ys
      return (j++k,e++f),by
    intro js es reads distinct picks
    obtain ⟨left,right,rfl,l,r⟩ := Permutation.Matches.append_iff.mp reads
    obtain ⟨lf,rt,rfl,fst,snd⟩ := ChoiceTape.Within.append_iff.mp picks
    obtain ⟨arg,origL⟩ := x.filled l (distinct.sublist (List.sublist_append_left _ _)) fst
    obtain ⟨⟨os,rfl,eq,w,c⟩,origR⟩ :=
      xs.filled r (distinct.sublist (List.sublist_append_right _ _)) snd
    simp only [← l.length_eq,List.take_left,List.drop_left,← fst.length_eq]
    let op : Operand s := ⟨(a,x.fill left lf),Permutation.powerSum left,left.length,ready,arg⟩
    refine ⟨⟨op::os,rfl,by simp [op,eq],?_,?_⟩,by simp [origL,origR]⟩
    · simpa [Permutation.powerSum,op] using congrArg (Permutation.powerSum left + ·) w
    · simpa [op] using congrArg (left.length + ·) c⟩

-- An argument partition is tagged by the live profile of the first
-- operand. Its siblings cannot borrow an address or use a global as
-- a fresh linear rank.
def firstUses (labels : List Ty) (s : Scope) : List Arg → List Nat
  | [] => []
  | (_,e)::_ => uses labels s e

def prepend (labels : List Ty) {s : Scope} {a ds} (ready : Ready s a) (x : Route s a) (xs : Inputs s ds) :
    Tagged s (Arguments s (a::ds)) (firstUses labels s) :=
  ⟨consInput ready x xs,[counts labels x.demand],by
    intro js es reads distinct picks
    obtain ⟨left,right,rfl,l,_⟩ := Permutation.Matches.append_iff.mp reads
    obtain ⟨lf,rt,rfl,fst,_⟩ := ChoiceTape.Within.append_iff.mp picks
    have nd := distinct.sublist (List.sublist_append_left left right)
    have typed := (x.filled l nd fst).1
    simp [consInput,firstUses,← l.length_eq,← fst.length_eq,uses_eq labels typed l nd]⟩

-- Multiplicative composition divides the actual address list. A
-- matching type total alone would not establish disjointness.
theorem prepend_iff (labels : List Ty) {s : Scope} {a ds e es js} {x : Route s a} {xs : Inputs s ds}
    (ready : Ready s a) :
    (prepend labels ready x xs).toRow.Captures ((a,e)::es) js ↔
      js.Nodup ∧ ∃ ys zs, js = ys ++ zs ∧ x.Captures e ys ∧ xs.Captures es zs := by
  constructor
  · rintro ⟨reads,nd,cs,picks,eq⟩
    obtain ⟨ys,zs,rfl,l,r⟩ := Permutation.Matches.append_iff.mp reads
    obtain ⟨lf,rt,rfl,fst,snd⟩ := ChoiceTape.Within.append_iff.mp picks
    simp only [prepend,consInput,← l.length_eq,List.take_left,List.drop_left,← fst.length_eq,
      List.cons.injEq,Prod.mk.injEq,true_and] at eq
    exact ⟨nd,ys,zs,rfl,⟨l,nd.sublist (List.sublist_append_left _ _),lf,fst,eq.1⟩,
      ⟨r,nd.sublist (List.sublist_append_right _ _),rt,snd,eq.2⟩⟩
  · rintro ⟨nd,ys,zs,rfl,⟨l,_,lf,fst,rfl⟩,⟨r,_,rt,snd,rfl⟩⟩
    refine ⟨l.append r,nd,lf++rt,fst.append snd,?_⟩
    simp only [prepend,consInput,← l.length_eq,List.take_left,List.drop_left,← fst.length_eq]

def accepted (s : Scope) (goal : Ty) (h : Heads) : Bool :=
  decide (Ready s goal) && ChoiceTape.ordered owner h.terms && h.terms.all fun e =>
    e.fitsIn s.motives s.types s.indices &&
    Index.check s.context (domains (Exchange.move (h.orders.getD (owner e) []) h.inputs) goal) e &&
    decide (Usage.run (e.flow s.grades) [] = some [])

private def realize (goal : Ty) (h : Heads) (index : Nat) (args : List Arg) :=
  let f := h.terms[index]?.getD (.localVar 0)
  applyArgs goal (Exchange.move (h.orders.getD (owner f) []) args) f

private def recover (h : Heads) (e : Proof) : Option (Nat × List Arg) := do
  let (f,args) ← peel h.inputs.length e []
  let j ← h.terms.idxOf? f
  return (j,Exchange.undo (h.orders.getD (owner f) []) args)

private theorem realized {s : Scope} {goal h j args used}
    (ok : accepted s goal h) (inside : j < h.terms.length)
    (checked : Arguments s h.inputs args used) :
    let e := realize goal h j args
    Result s goal e used ∧ recover h e = some (j,args) ∧ owner e ∈ h.terms.map owner := by
  obtain ⟨os,types,rfl,w,c⟩ := checked
  have hit := List.getElem?_eq_getElem inside
  let e := h.terms[j]
  have mem : e ∈ h.terms := List.getElem_mem inside
  obtain ⟨flags,terms⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ready,ord⟩ := Bool.and_eq_true_iff.mp flags
  have nd : h.terms.Nodup :=
    (ChoiceTape.sorted ord).imp (fun h eq => (Nat.ne_of_lt h) (congrArg owner eq))
  have rank : h.terms.idxOf? e = some j := ChoiceTape.rank nd hit
  have term := List.all_eq_true.mp terms _ mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at term
  let ns := h.orders.getD (owner e) []
  have reordered := Exchange.perm ns os
  rw [← types, Exchange.move_map] at term
  have assembled := apply_ok (Exchange.move ns os) (of_decide_eq_true ready)
    (fixed term.1.1 term.1.2 term.2)
  simp only [realize,hit,Option.getD_some]
  rw [Exchange.move_map]
  refine ⟨?_,?_,by rw [apply_owner]; exact List.mem_map_of_mem mem⟩
  · rw [← sum_eq (reordered.map Operand.weight),← sum_eq (reordered.map Operand.count),
      w,c,Nat.zero_add,Nat.zero_add] at assembled
    exact assembled
  · have len : ((Exchange.move ns os).map Operand.arg).length = h.inputs.length := by
      rw [List.length_map,← reordered.length_eq,← types,List.length_map]
    have read := peel_apply goal ((Exchange.move ns os).map Operand.arg) e [] 0
    rw [len,Nat.add_zero,List.append_nil,peel] at read
    rw [← Exchange.move_map] at read ⊢
    change recover h (applyArgs goal (Exchange.move ns (os.map Operand.arg)) e) = _
    simp [recover,read,rank,ns]

def invoke {s : Scope} {goal h} (ok : accepted s goal h) (args : Inputs s h.inputs) :
    Tagged s (Result s goal) owner :=
  ⟨⟨args.demand,h.terms.length::args.bases,
    fun js es => realize goal h (es.headD 0) (args.fill js es.tail),
    fun e => do
      let (j,xs) ← recover h e
      let (js,es) ← args.positions xs
      return (js,j::es),by
    intro js es reads nd picks
    cases picks with
    | cons inside rest =>
      obtain ⟨checked,origin⟩ := args.filled reads nd rest
      obtain ⟨result,back,_⟩ := realized ok inside checked
      exact ⟨result,by simp [back,origin]⟩⟩,
    h.terms.map owner,by
    intro js es reads nd picks
    cases picks with
    | cons inside rest => exact (realized ok inside (args.filled reads nd rest).1).2.2⟩

#print axioms appendInputs
#print axioms prepend_iff
#print axioms invoke

end No.PlanTree
