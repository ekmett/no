import CaseFlow

/- Follow the eliminations that demand a head. An application inspects
   its function, a projection its pair, and a split its scrutinee.
   Extra arguments to a saturated case belong to this context. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

inductive Demand where
  | arg (x : Raw)
  | subject (fn : Raw)
  | proj (left : Bool)
  | cases (l r : Raw)

namespace Demand

def fill : Demand → Raw → Raw
  | .arg x,t => .app t x
  | .subject fn,t => .app fn t
  | .proj side,t => .proj side t
  | .cases l r,t => .cases t l r

def plug (fs : List Demand) (t : Raw) := fs.foldr fill t

theorem plug_cons (f fs t) : plug (f :: fs) t = f.fill (plug fs t) := rfl

-- Collect from the outside in. At the head the first frames are
-- exactly the argument positions of a possible registered call.
def path : Raw → List Demand → Raw × List Demand
  | .app f x, acc => path f (.arg x :: acc)
  | .proj left t, acc => path t (.proj left :: acc)
  | .cases t l r, acc => path t (.cases l r :: acc)
  | t, acc => (t,acc)

theorem path_plug (t : Raw) (acc : List Demand) :
    plug (path t acc).2.reverse (path t acc).1 = plug acc.reverse t := by
  induction t generalizing acc with
  | app f x ih => simpa [path,plug,fill] using ih (.arg x::acc)
  | proj l x ih => simpa [path,plug,fill] using ih (.proj l::acc)
  | cases t l r ih => simpa [path,plug,fill] using ih (.cases l r::acc)
  | _ => rfl

-- These are the frames followed before consulting the head. Only
-- the saturation check can introduce a subject position.
def outer : Demand → Bool
  | .subject _ => false
  | _ => true

theorem path_outer (t : Raw) (acc : List Demand) :
    (path t acc).2.all outer = acc.all outer := by
  induction t generalizing acc <;> simp_all [path,outer]

theorem path_context {fs : List Demand} (ok : fs.all outer) (t : Raw) (acc : List Demand) :
    path (plug fs t) acc = path t (fs.reverse ++ acc) := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    cases f <;> simp [plug_cons,fill,path,ih ok.2] <;> exact absurd ok.1 (by simp [outer])

theorem path_apps (op : Raw) (xs : List Raw) (acc : List Demand) :
    path (apps op xs) acc = path op (xs.map arg ++ acc) := by
  induction xs generalizing op with
  | nil => rfl
  | cons x xs ih =>
    change path (apps (.app op x) xs) acc = _
    rw [ih,path]; rfl

theorem plug_args (op : Raw) (xs : List Raw) :
    plug (xs.map arg).reverse op = apps op xs := by
  simp [plug,apps,List.foldl_map,fill]

private theorem map_forward {env x y} (step : Forward env x y) (fs : List Demand) :
    Forward env (plug fs x) (plug fs y) := by
  induction fs with
  | nil => exact step
  | cons f _ ih =>
    cases f with
    | arg => exact .app ih .refl
    | subject => exact .app .refl ih
    | proj => exact .proj ih
    | cases => exact .cases ih .refl .refl

theorem reduction {env x exact y} (step : CaseReduction env x exact y) (fs : List Demand) :
    CaseReduction env (plug fs x) (plug fs exact) (plug fs y) := by
  obtain ⟨⟨_,a,b⟩,c⟩ := step
  exact ⟨⟨_,map_forward a fs,map_forward b fs⟩,map_forward c fs⟩

theorem step_occurs {s m slot x y}
    (done : stepBy (List.map indexKey) s m (objectKey slot) x = some y)
    (fs : List Demand) (n : Nat) : Ref.global (objectKey slot) ∈ refs n (plug fs x) := by
  induction fs with
  | nil =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl,_⟩ := stepBy_shape done
    exact CaseFlow.head_ref (by simp [plug,spine_apps,spine]) n
  | cons f _ ih =>
    cases f <;> simp [plug_cons,fill,refs,ih]

theorem occurs {d : DataBlock} {x y} (done : d.fire x = some y) (fs : List Demand) (n : Nat) :
    Ref.global (objectKey d.caseSlot) ∈ refs n (plug fs x) :=
  step_occurs done fs n

-- The immediate graph operands stay in place. Only the child selected
-- for head reduction may be replaced.
def Source (g : Graph) (n k i : Nat) : Demand → Prop
  | .subject fn => ∃ j, g.code k = some (.app j i) ∧ g.expand n j = some fn
  | .arg x => ∃ j, g.code k = some (.app i j) ∧ g.expand n j = some x
  | .proj left => g.code k = some (.proj left i)
  | .cases l r => ∃ j k', g.code k = some (.cases i j k') ∧
      g.expand n j = some l ∧ g.expand n k' = some r

theorem expose {g : Graph} {n k slot t} (f : Demand)
    (hit : Ref.global (objectKey slot) ∈ refs 0 t)
    (exp : g.expand (n+1) k = some (f.fill t)) :
    ∃ i, g.expand n i = some t ∧ Source g n k i f := by
  rw [Graph.expand] at exp
  cases src : g.code k with
  | none =>
    have impossible : Ref.global (objectKey slot) ∈ refs 0 (f.fill t) := by
      cases f <;> simp [fill,refs,hit]
    rw [src] at exp
    cases idx : g.index k with
    | some z =>
      rw [idx] at exp
      have eq : indexRaw z = f.fill t := Option.some.inj exp
      exact (ix_not_object z slot _ (eq.symm ▸ impossible)).elim
    | none =>
      rw [idx] at exp
      obtain ⟨z,_,eq⟩ := Option.map_eq_some_iff.mp exp
      exact (z.not_object slot _ (eq.symm ▸ impossible)).elim
  | some node =>
    cases f <;> cases node <;> simp [src,fill,Source,Option.bind_eq_some_iff] at exp ⊢
    all_goals grind

-- Split once at the registered saturation arity. The subject must
-- already be a matching constructor. No beta step or unfolding is
-- silently performed to expose either the operator or its subject.
def atArity (n : Nat) (fire : Raw → Option Raw) (spine : Raw × List Demand) : Option Raw := do
  let (op,fs) := spine
  let redex := plug (fs.take n).reverse op
  return plug (fs.drop n).reverse (← fire redex)

theorem atArity_some {n fire t u} (done : atArity n fire (path t []) = some u) :
    ∃ fs lhs rhs, fs.all outer ∧ t = plug fs lhs ∧ u = plug fs rhs ∧ fire lhs = some rhs := by
  obtain ⟨rhs,step,out⟩ := Option.bind_eq_some_iff.mp done
  refine ⟨_,_,rhs,?_,?_,(Option.some.inj out).symm,step⟩
  · rw [List.all_reverse]
    have valid : (path t []).2.all outer := path_outer t []
    exact List.all_eq_true.mpr fun x hit =>
      List.all_eq_true.mp valid x (List.mem_of_mem_drop hit)
  have back := path_plug t []
  simp [plug] at back ⊢
  rw [← List.foldl_append,List.take_append_drop,back]

end Demand

def Header.demandCase (s : Header) (t : Raw) : Option Raw := do
  let path := Demand.path t []
  let d ← s.findCase path.1
  Demand.atArity (d.params.length+3) d.fire path

private theorem Header.demanded {s : Header} {t u} (done : s.demandCase t = some u) :
    ∃ d ∈ s.data, ∃ fs lhs rhs, fs.all Demand.outer ∧ t = Demand.plug fs lhs ∧ u = Demand.plug fs rhs ∧
      d.fire lhs = some rhs := by
  simp [Header.demandCase,Header.findCase,Option.bind_eq_some_iff] at done
  obtain ⟨d,hit,step⟩ := done
  exact ⟨d,List.mem_of_find?_eq_some hit,Demand.atArity_some step⟩

-- Conversely every registered case exposed by such a context is
-- selected. The arity used to split the path follows from the actual
-- constructor indices, and declaration order recovers the same block.
theorem Header.demanded_iff {s : Header} {t u} :
    s.demandCase t = some u ↔
      ∃ d ∈ s.data, ∃ fs lhs rhs, fs.all Demand.outer ∧ t = Demand.plug fs lhs ∧ u = Demand.plug fs rhs ∧
        d.fire lhs = some rhs := by
  refine ⟨Header.demanded,?_⟩
  rintro ⟨d,mem,fs,lhs,rhs,outer,rfl,rfl,done⟩
  have full : ∃ xs, lhs = apps (.atom (objectKey d.caseSlot)) xs ∧
      (xs.map Demand.arg).length = d.params.length + 3 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,shape,count,_⟩ := checked_conversion d.valid_products done
    exact ⟨_,shape,by simp [count,d.indexCount]⟩
  obtain ⟨xs,rfl,len⟩ := full
  simp [Header.demandCase,Demand.atArity,Demand.path_context outer,Demand.path_apps,List.append_nil,
    Demand.path,Header.findCase_eq mem,List.take_left' len,
    List.drop_left' len,List.reverse_reverse,Demand.plug_args,done]

#print axioms Demand.reduction
#print axioms Demand.expose
#print axioms Header.demanded_iff
end No.EventText
