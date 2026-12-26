import PlanBinding
import PlanCounts
import IndexScope

/- Keep every operand in the shared premise order until selection of
   a specialized declaration. The inverse peels exactly that order. -/
namespace No.PlanTree
open Index Pattern Pattern.Telescope

private theorem support {f x} (h : Footprint.Uses f x) : UseCount.Supported f := by
  induction h <;> simp_all [UseCount.Supported]

-- The head may have consumed dependent live variables.
-- Recover their lexical positions and prove that every permitted
-- permutation supplies precisely the same physical addresses.
def ranks (s : Scope) (levels : List Nat) :=
  levels.mapM fun l => s.address (.natural (.var (s.indices-l-1)))

-- Distinct levels are needed only where a selected head uses them.
-- For these steps, lexical lookup recovers exactly the assignments
-- allowed by the permutation, even inside a larger partial capture.
theorem ranks_iff {s : Scope} {levels js}
    (active : ∀ l ∈ levels, Label.index l ∈ s.supply) :
    ranks s levels = some js ↔
      Permutation.Matches s.supply (levels.map Label.index) js := by
  induction levels generalizing js with
  | nil =>
    constructor
    · intro h
      cases h
      exact .nil
    · intro h
      cases h
      rfl
  | cons l ls ih =>
    have tail := fun x (hx : x ∈ ls) => active x (List.mem_cons_of_mem _ hx)
    have lookup (j : Nat) (hit : s.supply[j]? = some (.index l)) :
        s.address (.natural (.var (s.indices-l-1))) = some j := by
      rw [← (index_hit hit).2]
      exact (typed_port hit).2
    constructor
    · intro eq
      obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp (active l List.mem_cons_self)
      simp [ranks,lookup j hit,Option.bind_eq_some_iff] at eq
      obtain ⟨ks,rest,rfl⟩ := eq
      exact .cons hit ((ih tail).mp rest)
    · intro ok
      cases ok with
      | cons hit rest =>
        have back := (ih tail).mpr rest
        unfold ranks at back
        simp [ranks,lookup _ hit,back]

deriving instance DecidableEq for Core.Evidence
deriving instance DecidableEq for Index.Proof

-- A direct natural argument records the shifted tail in the evidence.
-- The endpoint and domains must therefore be scoped normal forms.
abbrev Ready (s : Scope) (a : Ty) :=
  a.fitsIn s.motives s.types s.indices = true ∧ normal a = a

private structure Operand (s : Scope) where
  arg : Arg
  weight : Nat
  count : Nat
  fits : Ready s arg.1.ty
  checked : Result s arg.1.ty arg.2 ⟨weight,count⟩
  charge : UseCount.Cert (Quantitative.arg arg.1.grade (arg.2.flow s.grades)) ⟨weight,count⟩

private def Operand.port (a : Operand s) := a.arg.1

-- Recover the lexical level of each live occurrence independently
-- of the planner's available-variable table. A reusable variable has
-- no charge. An erased variable has no live reading.
private def readLevel (s : Scope) (i : Nat) : Option (Option Nat) :=
  match Index.use .index s.grades i 0 with
  | .read _ => some (some (s.indices-i-1))
  | .skip => some none
  | _ => none

def origin (s : Scope) (q : Kernel.Grade) (x : Ix) (ls : List Nat) : Bool :=
  match q with
  | .zero => ls.isEmpty
  | .one => indexLevels (readLevel s) x [] == some ls
  | .many => ls.isEmpty && indexLevels (readLevel s) x [] == some []

-- Split the supplied addresses in expression order. The linear case
-- identifies the very same de Bruijn read under all intervening binders.
private theorem index_ok {s : Scope} {x : Ix} {ls js : List Nat}
    (fit : x.fits s.indices) (shape : indexLevels (readLevel s) x [] = some ls)
    (reads : Permutation.Matches s.supply (ls.map Label.index) js) :
    UseCount.Cert (x.flow s.grades) ⟨Permutation.powerSum js,js.length⟩ := by
  induction x generalizing ls js with
  | lit =>
    cases shape
    cases reads
    exact .skip
  | var i =>
    cases h : Index.use .index s.grades i 0 <;> simp [indexLevels,readLevel,h] at shape
    · subst ls
      cases reads
      rw [Ix.flow,h]
      exact .skip
    · subst ls
      cases reads with
      | cons hit tail =>
        cases tail
        have typed := (typed_port (s:=s) hit).1
        have bound : i < s.indices := by simpa [Ix.fits] using fit
        rw [(index_hit hit).2,show s.indices - (s.indices-i-1) - 1 = i by omega] at typed
        simpa [Proof.flow,Permutation.powerSum] using typed.2.2
  | add x y left right | mul x y left right =>
    obtain ⟨xf,yf⟩ := Bool.and_eq_true_iff.mp fit
    rw [indexLevels] at shape
    obtain ⟨ys,ry,eq⟩ := Option.bind_eq_some_iff.mp shape
    rw [indexLevels_append] at eq
    obtain ⟨xs,lx,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [List.map_append,Permutation.Matches.append_iff] at reads
    obtain ⟨u,v,rfl,l,r⟩ := reads
    simpa [Ix.flow,Permutation.powerSum] using UseCount.Cert.seq (left xf lx l) (right yf ry r)

theorem origin_ok {s : Scope} {q x ls js} (fit : x.fits s.indices)
    (valid : origin s q x ls)
    (reads : Permutation.Matches s.supply (ls.map Label.index) js) :
    UseCount.Cert (Quantitative.arg q (x.flow s.grades)) ⟨Permutation.powerSum js,js.length⟩ := by
  cases q with
  | zero =>
    simp [origin] at valid
    subst ls; cases reads
    exact .erased
  | one => exact index_ok fit (beq_iff_eq.mp valid) reads
  | many =>
    simp [origin] at valid
    obtain ⟨rfl,shape⟩ := valid
    cases reads
    exact .many (index_ok fit shape .nil)

-- Check the transitions in declaration order. An ordinary input
-- contributes an arrow. Every fixed step keeps its actual binder body
-- and the next request must be exactly the specialized codomain.
def coherent (s : Scope) (goal : Ty) : List Step → Bool
  | [] => decide (Ready s goal)
  | .input a::ts => decide (Ready s a.ty) && coherent s goal ts
  | .atNat q b x l::ts =>
    decide (Ready s (.pi q b) ∧ x.fits s.indices ∧
      required goal ts = normal (inst b x) ∧ origin s q x l) && coherent s goal ts
  | .typeArg b x::ts =>
    decide (Ready s (.allTy b) ∧ x.fitsIn s.motives s.types s.indices ∧
      required goal ts = normal (instTy b x)) && coherent s goal ts
  | .motiveArg k b p::ts =>
    decide (Ready s (.allMotive k b) ∧ p.fitsIn s.motives s.types (s.indices+k) ∧
      b.arityOk 0 k ∧ required goal ts = normal (instMotive b p)) && coherent s goal ts

private theorem ready_required {s goal ts} (ok : coherent s goal ts) :
    Ready s (required goal ts) := by
  induction ts with
  | nil => exact of_decide_eq_true ok
  | cons t ts ih =>
    cases t with
    | input a =>
      obtain ⟨ready,rest⟩ := Bool.and_eq_true_iff.mp ok
      have arg : Ready s a.ty := of_decide_eq_true ready
      have tail := ih rest
      rw [required]
      by_cases h : a.ty = .base .nat
      · rw [arrow,if_pos h]
        exact ⟨Index.Scope.weaken_fits tail.1,by simp [normal,weaken,normal_ren,tail.2]⟩
      · rw [arrow,if_neg h]
        exact ⟨Bool.and_eq_true_iff.mpr ⟨arg.1,tail.1⟩,by simp [normal,arg.2,tail.2,arrow,h]⟩
    | atNat | typeArg | motiveArg =>
      simp only [coherent,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ok.1.1

private theorem push_ok {s goal e w c} (x : Operand s) (ready : Ready s goal)
    (fn : Result s (arrow x.port.grade x.port.ty goal) e ⟨w,c⟩) :
    Result s goal (push goal e x.arg) ⟨w+x.weight,c+x.count⟩ := by
  obtain ⟨⟨d,y⟩,u,v,fits,arg,charge⟩ := x
  change Result s (arrow d.grade d.ty goal) e _ at fn
  dsimp only
  unfold push
  split <;> rename_i eq <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  case h_3 =>
    exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fits.1,fn.1⟩,arg.1⟩,
      Bool.and_eq_true_iff.mpr ⟨fn.2.1,arg.2.1⟩,.seq fn.2.2 charge⟩
  all_goals
    refine ⟨?_,?_,.seq fn.2.2 charge⟩
    · simpa [Proof.fitsIn,Index.Scope.weaken_fits ready.1,fn.1] using arg.1
    · simpa [Index.check,inst_weaken,ready.2,arrow,Port.ty,Port.grade] using fn.2.1

private theorem atNat_ok {s goal q b e w c x u v} (ready : Ready s (.pi q b))
    (fits : x.fits s.indices) (next : goal = normal (inst b x))
    (fn : Result s (.pi q b) e ⟨w,c⟩)
    (arg : UseCount.Cert (Quantitative.arg q (x.flow s.grades)) ⟨u,v⟩) :
    Result s goal (.atNat q b e x) ⟨w+u,c+v⟩ :=
  ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ready.1,fn.1⟩,fits⟩,
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true next,fn.2.1⟩,.seq fn.2.2 arg⟩

-- The two lists count separate resources. Ordinary arguments carry
-- their recursive footprints. Each fixed argument consumes its own
-- ordered prefix of the remaining distinguished index ranks.
private theorem apply_ok {s goal ts e w c js} (args : List (Operand s))
    (ok : coherent s goal ts) (ds : args.map Operand.port = inputs ts)
    (reads : Permutation.Matches s.supply ((levels ts).map Label.index) js)
    (fn : Result s (required goal ts) e ⟨w,c⟩) :
    Result s goal (applyArgs goal ts (args.map Operand.arg) e)
      ⟨w + Permutation.powerSum js + (args.map Operand.weight).sum,
        c + js.length + (args.map Operand.count).sum⟩ := by
  induction ts generalizing e w c args js with
  | nil =>
    cases reads
    simp [inputs] at ds
    subst args
    simpa [required,applyArgs,Permutation.powerSum] using fn
  | cons step ts ih =>
    cases step with
    | input a =>
      cases args with
      | nil => contradiction
      | cons x xs =>
        have rest := (Bool.and_eq_true_iff.mp ok).2
        obtain ⟨rfl,next⟩ := List.cons.inj ds
        have step := push_ok x (ready_required rest) fn
        simpa [applyArgs,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          ih xs rest next reads step
    | atNat q b x slot =>
      simp only [coherent,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨ready,fits,next,position⟩,rest⟩ := ok
      rw [levels,List.map_append,Permutation.Matches.append_iff] at reads
      obtain ⟨js,tail,rfl,here,later⟩ := reads
      have step := atNat_ok ready fits next fn (origin_ok fits position here)
      simpa [applyArgs,Permutation.powerSum,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using ih args rest ds later step
    | typeArg b x =>
      simp only [coherent,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨ready,fits,next⟩,rest⟩ := ok
      have step : Result s (required goal ts) (.atTy b x e) ⟨w,c⟩ :=
        ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ready.1,fits⟩,fn.1⟩,
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true next,fn.2.1⟩,fn.2.2⟩
      exact ih args rest ds reads step
    | motiveArg k b p =>
      simp only [coherent,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨ready,fits,arity,next⟩,rest⟩ := ok
      have step : Result s (required goal ts) (.atMotive k b p e) ⟨w,c⟩ :=
        ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ready.1,fits⟩,fn.1⟩,
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true next,arity⟩,
            fn.2.1⟩,fn.2.2⟩
      exact ih args rest ds reads step

private theorem sum_eq {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

-- Checked arguments carry their own domains, proofs and uses. Their
-- source order is recovered after undoing the selected head's exchange.
def Arguments (s : Scope) (ds : List Port) (xs : List Arg) (w : UseCount.Pair) :=
  ∃ os : List (Operand s), os.map Operand.port = ds ∧ os.map Operand.arg = xs ∧
    (os.map Operand.weight).sum = w.weight ∧ (os.map Operand.count).sum = w.count

abbrev Inputs (s : Scope) (ds : List Port) := Row s (Arguments s ds)

-- Projections preserve every address of the original offer. The sibling
-- annotation remains an exact part of the inverse, even for equal types.
def projectRoute {s : Scope} {a b : Ty} (side : Bool) (r : Route s (.both a b))
    (ready : Ready s (.both a b)) : Route s (if side then a else b) :=
  let select (t : Proof) := if side then Proof.fst b t else Proof.snd a t
  let undo : Proof → Option Proof := fun
    | .fst c t => if side ∧ c = b then some t else none
    | .snd c t => if !side ∧ c = a then some t else none
    | _ => none
  ⟨r.demand,r.bases,fun js es => select (r.fill js es),
    fun e => (undo e).bind r.positions,by
      intro js es reads nd valid
      obtain ⟨⟨fits,checked,paid⟩,back⟩ := r.filled reads nd valid
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ready.1
      cases side
      · exact ⟨⟨Bool.and_eq_true_iff.mpr ⟨left,fits⟩,checked,paid⟩,by simp [undo,select,back]⟩
      · exact ⟨⟨Bool.and_eq_true_iff.mpr ⟨right,fits⟩,checked,paid⟩,by simp [undo,select,back]⟩⟩

theorem inputs_length {s ds} (args : Inputs s ds) {js es}
    (reads : Permutation.Matches s.supply args.demand js) (nd : js.Nodup)
    (picks : ChoiceTape.Within args.bases es) :
    (args.fill js es).length = ds.length := by
  obtain ⟨⟨os,rfl,eq,_,_⟩,_⟩ := args.filled reads nd picks
  rw [← eq,List.length_map,List.length_map]

private theorem recoverRanks {s : Scope} {ls js}
    (reads : Permutation.Matches s.supply (ls.map Label.index) js) :
    ranks s ls = some js := by
  refine (ranks_iff ?_).mpr reads
  intro l present
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp
    (show Label.index l ∈ ls.map Label.index from List.mem_map_of_mem present)
  exact List.mem_of_getElem? (reads.hit hit)

-- A live function can consume a resource of its own. Keep that address
-- before the fixed indices and the ordinary argument subtrees. The three
-- parts share one distinctness proof over the original scope.
def invokeRoute {s : Scope} {goal ts} (ok : coherent s goal ts)
    (head : Route s (required goal ts)) (args : Inputs s (inputs ts)) : Route s goal :=
  let fill (js es : List Nat) :=
    applyArgs goal ts (args.fill ((js.drop head.demand.length).drop (levels ts).length)
      (es.drop head.bases.length)) (head.fill (js.take head.demand.length) (es.take head.bases.length))
  let positions (e : Proof) := do
    let (f,xs) ← peel ts e
    let (rs,first) ← head.positions f
    let (us,last) ← args.positions xs
    return (rs ++ ((← ranks s (levels ts)) ++ us),first ++ last)
  ⟨head.demand ++ ((levels ts).map Label.index ++ args.demand),head.bases ++ args.bases,fill,positions,by
    intro js es reads nd picks
    obtain ⟨hs,rest,rfl,hsRead,restRead⟩ := Permutation.Matches.append_iff.mp reads
    obtain ⟨ls,us,rfl,lsRead,usRead⟩ := Permutation.Matches.append_iff.mp restRead
    obtain ⟨first,last,rfl,fp,lp⟩ := ChoiceTape.Within.append_iff.mp picks
    have hd := nd.sublist (List.sublist_append_left _ _)
    have ad := (nd.sublist (List.sublist_append_right _ _)).sublist (List.sublist_append_right _ _)
    obtain ⟨fn,fh⟩ := head.filled hsRead hd fp
    obtain ⟨⟨os,types,values,w,c⟩,arg⟩ := args.filled usRead ad lp
    have complete := apply_ok os ok types lsRead fn
    rw [values,w,c] at complete
    have same := recoverRanks lsRead
    have len := inputs_length args usRead ad lp
    have step := peel_apply (goal:=goal) (e:=head.fill hs first) len
    have fixed : (levels ts).length = ls.length := by simpa using lsRead.length_eq.symm
    simp only [fill,← hsRead.length_eq,← fp.length_eq,fixed,List.take_left,List.drop_left]
    exact ⟨by simpa [Permutation.powerSum,Nat.add_assoc] using complete,
      by simp [positions,step,fh,arg,same]⟩⟩

theorem projectRoute_iff {s : Scope} {a b : Ty} (side : Bool) {r : Route s (.both a b)}
    (ready : Ready s (.both a b)) {t js} :
    (projectRoute side r ready).Captures (if side then .fst b t else .snd a t) js ↔
    r.Captures t js := by
  cases side <;> simp [Row.Captures,projectRoute]

theorem invokeRoute_iff {s : Scope} {goal ts} (ok : coherent s goal ts)
    {head : Route s (required goal ts)} {args : Inputs s (inputs ts)} {t js} :
    (invokeRoute ok head args).Captures t js ↔
      js.Nodup ∧ ∃ f xs hs pins us, js = hs ++ (pins ++ us) ∧
        t = applyArgs goal ts xs f ∧ head.Captures f hs ∧
        Permutation.Matches s.supply ((levels ts).map Label.index) pins ∧
        args.Captures xs us := by
  constructor
  · rintro ⟨reads,nd,es,inside,rfl⟩
    change Permutation.Matches _ (head.demand ++ ((levels ts).map Label.index ++ args.demand)) _ at reads
    obtain ⟨hs,rest,rfl,h,r⟩ := Permutation.Matches.append_iff.mp reads
    obtain ⟨pins,us,rfl,p,a⟩ := Permutation.Matches.append_iff.mp r
    obtain ⟨first,last,rfl,x,y⟩ := ChoiceTape.Within.append_iff.mp inside
    have fixed : (levels ts).length = pins.length := by simpa using p.length_eq.symm
    refine ⟨nd,_,_,hs,pins,us,rfl,?_,⟨h,nd.sublist (List.sublist_append_left _ _),first,x,rfl⟩,
      p,⟨a,(nd.sublist (List.sublist_append_right _ _)).sublist (List.sublist_append_right _ _),last,y,rfl⟩⟩
    simp only [invokeRoute,← h.length_eq,← x.length_eq,fixed,List.take_left,List.drop_left]
  · rintro ⟨nd,_,_,hs,pins,us,rfl,rfl,⟨h,_,first,x,rfl⟩,p,⟨a,_,last,y,rfl⟩⟩
    have fixed : (levels ts).length = pins.length := by simpa using p.length_eq.symm
    refine ⟨h.append (p.append a),nd,first++last,x.append y,?_⟩
    simp only [invokeRoute,← h.length_eq,← x.length_eq,fixed,List.take_left,List.drop_left]

-- A factored argument schedule still applies in the source telescope's
-- order. Its own positions and independent choice digits stay unchanged.
def Inputs.exchange {s : Scope} {ds ts} (args : Inputs s ds) (order : List Nat)
    (move : Exchange.move order ds = ts) : Inputs s ts :=
  ⟨args.demand,args.bases,fun js es => Exchange.move order (args.fill js es),
    fun xs => args.positions (Exchange.undo order xs),by
    intro js es reads nd picks
    obtain ⟨⟨os,types,values,w,c⟩,back⟩ := args.filled reads nd picks
    have reorder := Exchange.perm order os
    refine ⟨⟨Exchange.move order os,?_,?_,?_,?_⟩,by simp only [Exchange.undo_move,back]⟩
    · rw [← Exchange.move_map,types,move]
    · rw [← Exchange.move_map,values]
    · exact (sum_eq (reorder.map Operand.weight)).symm.trans w
    · exact (sum_eq (reorder.map Operand.count)).symm.trans c⟩

#print axioms projectRoute_iff
#print axioms invokeRoute_iff
#print axioms Inputs.exchange

def noInputs (s : Scope) : Inputs s [] :=
  ⟨[],[],fun _ _ => [],fun | [] => some ([],[]) | _ => none,by
    intro js es reads _ picks
    cases picks
    cases reads
    exact ⟨⟨[],rfl,rfl,rfl,rfl⟩,rfl⟩⟩

-- Independent collections of arguments have no joint ordinal. The
-- arities tell readback where to split the original operand list.
def appendInputs {s : Scope} {ds ts : List Port} (l : Inputs s ds) (r : Inputs s ts) :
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

-- A reusable operand may bind and consume its own linear inputs.
-- What matters is exactly the set of addresses escaping the row.
theorem reusable_iff {s : Scope} {a e js} {t : Route s a} (capture : t.Captures e js) :
    Usage.run (Quantitative.arg .many (e.flow s.grades)) [] = some [] ↔ t.demand = [] := by
  obtain ⟨reads,nd,es,inside,rfl⟩ := capture
  have typed := (t.filled reads nd inside).1
  simp [Quantitative.arg,Usage.run]
  constructor
  · intro ok
    have zero : Result s a (t.fill js es) ⟨0,0⟩ :=
      ⟨typed.1,typed.2.1,(UseCount.run_iff (support ((Footprint.exhausts 0 _).mp ok))).mpr ok⟩
    have eq := (uses_eq t.demand typed reads nd).symm.trans
      (uses_eq t.demand zero (js:=[]) (demand:=[]) .nil .nil)
    exact List.perm_nil.mp ((counts_perm (List.Subset.refl _) (List.nil_subset _)).mp eq)
  · intro empty
    rw [empty] at reads
    cases reads
    exact congrFun ((UseCount.sound typed.2.2).run_eq .skip) []

private def consInput {s : Scope} {a : Port} {ds} (ready : Ready s a.ty)
    (x : Route s a.ty) (free : a.grade = .many → x.demand = []) (xs : Inputs s ds) : Inputs s (a::ds) :=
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
    have cost : UseCount.Cert (Quantitative.arg a.grade ((x.fill left lf).flow s.grades))
        ⟨Permutation.powerSum left,left.length⟩ := by
      cases a with
      | linear => exact arg.2.2
      | shared =>
        have empty := free rfl
        rw [empty] at l
        cases l
        exact .many arg.2.2
    let op : Operand s := ⟨(a,x.fill left lf),Permutation.powerSum left,left.length,ready,arg,cost⟩
    refine ⟨⟨op::os,rfl,by simp [op,eq],?_,?_⟩,by simp [origL,origR]⟩
    · simpa [Permutation.powerSum,op] using congrArg (Permutation.powerSum left + ·) w
    · simpa [op] using congrArg (left.length + ·) c⟩

-- An argument partition is tagged by the live profile of the first
-- operand. Its siblings cannot borrow an address or use a global as
-- a fresh linear rank.
def firstUses (labels : List Label) (s : Scope) : List Arg → List Nat
  | [] => []
  | (_,e)::_ => uses labels s e

def prepend (labels : List Label) {s : Scope} {a : Port} {ds} (ready : Ready s a.ty) (x : Route s a.ty) (free : a.grade = .many → x.demand = []) (xs : Inputs s ds) :
    Tagged s (Arguments s (a::ds)) (firstUses labels s) :=
  ⟨consInput ready x free xs,[counts labels x.demand],by
    intro js es reads distinct picks
    obtain ⟨left,right,rfl,l,_⟩ := Permutation.Matches.append_iff.mp reads
    obtain ⟨lf,rt,rfl,fst,_⟩ := ChoiceTape.Within.append_iff.mp picks
    have nd := distinct.sublist (List.sublist_append_left left right)
    have typed := (x.filled l nd fst).1
    simp [consInput,firstUses,← l.length_eq,← fst.length_eq,uses_eq labels typed l nd]⟩

-- Multiplicative composition divides the actual address list. A
-- matching type total alone would not establish disjointness.
theorem prepend_iff (labels : List Label) {s : Scope} {a : Port} {ds e es js} {x : Route s a.ty} {xs : Inputs s ds}
    (ready : Ready s a.ty) (free : a.grade = .many → x.demand = []) :
    (prepend labels ready x free xs).toRow.Captures ((a,e)::es) js ↔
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

-- Two uses of the same row may select different addresses and
-- different internal choices. The only joint address condition is
-- disjointness, including the rest of the application.
theorem repeated_iff (labels : List Label) {s : Scope} {a : Port} {ds e f es js}
    {x : Route s a.ty} {tail : Inputs s ds}
    (ready : Ready s a.ty) (free : a.grade = .many → x.demand = []) :
    (prepend labels ready x free (prepend labels ready x free tail).toRow).toRow.Captures
        ((a,e)::(a,f)::es) js ↔
      js.Nodup ∧ ∃ us vs ws, js = us ++ (vs ++ ws) ∧
        x.Captures e us ∧ x.Captures f vs ∧ tail.Captures es ws := by
  rw [prepend_iff]
  constructor
  · rintro ⟨nd,us,xs,rfl,left,right⟩
    obtain ⟨_,vs,ws,rfl,mid,last⟩ := (prepend_iff labels ready free).mp right
    exact ⟨nd,us,vs,ws,rfl,left,mid,last⟩
  · rintro ⟨nd,us,vs,ws,rfl,left,mid,last⟩
    exact ⟨nd,us,vs++ws,rfl,left,(prepend_iff labels ready free).mpr
      ⟨nd.sublist (List.sublist_append_right _ _),vs,ws,rfl,mid,last⟩⟩

private def key (d : Head) := tag d.id d.steps

private def beginsMotive : List Step → Bool
  | .motiveArg .. :: _ => true
  | _ => false

def accepted (s : Scope) (goal : Ty) (h : Heads) : Bool :=
  ChoiceTape.ordered Head.id h.terms && h.terms.all fun d =>
    decide (levels d.steps = h.levels ∧
      Exchange.move (h.orders.getD d.id []) h.inputs = inputs d.steps ∧
      (d.id < s.objects.length+s.ordinary ∨ beginsMotive d.steps) ∧
      coherent s goal d.steps ∧
      Index.check s.context (required goal d.steps) (.localVar d.id) ∧
      Usage.run ((Proof.localVar d.id).flow s.grades) [] = some [])

-- The raw generated product retains the subject in the motive kind.
-- Only after an explicit, subject-independent instantiation does its
-- projected telescope describe an ordinary source application.
theorem projected_head {s goal h d} (ok : accepted s goal h)
    (mem : d ∈ h.terms) (later : s.objects.length+s.ordinary ≤ d.id) :
    ∃ k b p ts, d.steps = .motiveArg k b p :: ts ∧
      Index.check s.context (.allMotive k b) (.localVar d.id) ∧
      p.fitsIn s.motives s.types (s.indices+k) ∧ b.arityOk 0 k ∧
      required goal ts = normal (instMotive b p) := by
  have terms := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨_,_,allowed,valid,decl,_⟩ := of_decide_eq_true (List.all_eq_true.mp terms _ mem)
  have first := allowed.resolve_left (Nat.not_lt_of_ge later)
  unfold beginsMotive at first
  split at first <;> try contradiction
  rename_i k b p ts eq
  rw [eq] at valid decl
  simp only [coherent,Bool.and_eq_true,decide_eq_true_eq] at valid
  exact ⟨k,b,p,ts,eq,decl,valid.1.2⟩

private def realize (goal : Ty) (h : Heads) (index : Nat) (args : List Arg) :=
  let d := h.terms[index]?.getD ⟨0,[]⟩
  applyArgs goal d.steps (Exchange.move (h.orders.getD d.id []) args) (.localVar d.id)

private def recover (h : Heads) (e : Proof) : Option (Nat × List Arg) := do
  let j ← (h.terms.map Head.id).idxOf? (stamp e).1
  let d ← h.terms[j]?
  let (_,args) ← peel d.steps e
  return (j,Exchange.undo (h.orders.getD d.id []) args)

private theorem realized {s : Scope} {goal h j args used js}
    (ok : accepted s goal h) (inside : j < h.terms.length)
    (checked : Arguments s h.inputs args used)
    (reads : Permutation.Matches s.supply (h.levels.map Label.index) js) :
    let e := realize goal h j args
    Result s goal e ⟨Permutation.powerSum js + used.weight,js.length + used.count⟩ ∧
    recover h e = some (j,args) ∧ ranks s h.levels = some js ∧ stamp e ∈ h.terms.map key := by
  obtain ⟨os,types,rfl,w,c⟩ := checked
  let d := h.terms[j]
  have hit : h.terms[j]? = some d := List.getElem?_eq_getElem inside
  have mem : d ∈ h.terms := List.getElem_mem inside
  obtain ⟨ord,terms⟩ := Bool.and_eq_true_iff.mp ok
  have nd : (h.terms.map Head.id).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (ChoiceTape.sorted ord).imp fun h => Nat.ne_of_lt h
  have rank : (h.terms.map Head.id).idxOf? d.id = some j :=
    ChoiceTape.rank nd (by simp [hit])
  obtain ⟨fixed,domains,_,valid,decl,run⟩ := of_decide_eq_true (List.all_eq_true.mp terms _ mem)
  let ns := h.orders.getD d.id []
  have reordered := Exchange.perm ns os
  have back := recoverRanks reads
  rw [← types,Exchange.move_map] at domains
  rw [← fixed] at reads
  have base : Result s (required goal d.steps) (.localVar d.id) ⟨0,0⟩ :=
    ⟨rfl,decl,(UseCount.run_iff (support ((Footprint.exhausts 0 _).mp run))).mpr run⟩
  have assembled := apply_ok (Exchange.move ns os) valid domains reads base
  have len : (Exchange.move ns (os.map Operand.arg)).length = (inputs d.steps).length := by
    rw [Exchange.move_map,List.length_map,← domains,List.length_map]
  have mark := apply_stamp (goal:=goal) (id:=d.id) len
  simp only [realize,hit,Option.getD_some]
  refine ⟨?_,?_,back,by rw [mark]; exact List.mem_map_of_mem mem⟩
  · rw [Exchange.move_map]
    rw [← sum_eq (reordered.map Operand.weight),← sum_eq (reordered.map Operand.count),
      w,c,Nat.zero_add,Nat.zero_add] at assembled
    exact assembled
  · have read := peel_apply (goal:=goal) (e:=.localVar d.id) len
    simp [recover,mark,rank,hit,read,ns]

def invoke {s : Scope} {goal h} (ok : accepted s goal h) (args : Inputs s h.inputs) :
    Tagged s (Result s goal) stamp :=
  -- Distinguish the live addresses in declaration order, independently
  -- of the shared order used for the remaining operands.
  let pinned := h.levels.map Label.index
  let fill js (es : List Nat) :=
    realize goal h (es.headD 0) (args.fill (js.drop pinned.length) es.tail)
  let positions e := do
    let (j,xs) ← recover h e
    let (js,es) ← args.positions xs
    return ((← ranks s h.levels) ++ js,j::es)
  have valid : ∀ {js es}, Permutation.Matches s.supply (pinned ++ args.demand) js → js.Nodup →
      ChoiceTape.Within (h.terms.length::args.bases) es →
      (Result s goal (fill js es) ⟨Permutation.powerSum js,js.length⟩ ∧
        positions (fill js es) = some (js,es)) ∧ stamp (fill js es) ∈ h.terms.map key := by
    intro js es reads nd picks
    obtain ⟨left,right,rfl,pins,rest⟩ := Permutation.Matches.append_iff.mp reads
    cases picks with
    | cons inside choices =>
      obtain ⟨checked,origin⟩ :=
        args.filled rest (nd.sublist (List.sublist_append_right _ _)) choices
      obtain ⟨result,back,levels,tag⟩ := realized ok inside checked pins
      simp only [fill,← pins.length_eq,List.drop_left,List.headD_cons,List.tail_cons]
      exact ⟨⟨by simpa [Permutation.powerSum] using result,
        by simp [positions,back,origin,levels]⟩,tag⟩
  ⟨⟨pinned ++ args.demand,h.terms.length::args.bases,fill,positions,
    fun h nd c => (valid h nd c).1⟩,h.terms.map key,fun h nd c => (valid h nd c).2⟩

-- A reusable function or pair may already have the whole required
-- type. Distinguish the original variable from every introduction,
-- even when eta expansion would have the same empty footprint.
def bare : Proof → Bool
  | .localVar _ => true
  | _ => false

abbrev Formed (s : Scope) (a : Ty) := Tagged s (Result s a) bare

def introduced {s : Scope} {a} (t : Route s a)
    (shape : ∀ js es, bare (t.fill js es) = false) : Formed s a :=
  ⟨t,[false],by intro js es _ _ _; simp [shape]⟩

def variables (s : Scope) (a : Ty) (ids : List Nat) : Option (Formed s a) :=
  let h : Heads := ⟨[],[],ids.map (fun i => ⟨i,[]⟩),{},none⟩
  if ok : accepted s a h then
    some ⟨(invoke ok (noInputs s)).toRow,[true],by
      intro js es _ _ picks
      cases picks with
      | cons inside more =>
        cases more
        rename_i j
        have bound : j < ids.length := by simpa [h] using inside
        simp [invoke,h,realize,show ids[j]? = some ids[j] from List.getElem?_eq_getElem bound,
          applyArgs,bare]⟩
  else none

#print axioms origin_ok
#print axioms appendInputs
#print axioms reusable_iff
#print axioms prepend_iff
#print axioms repeated_iff
#print axioms ranks_iff
#print axioms projected_head
#print axioms invoke

end No.PlanTree
