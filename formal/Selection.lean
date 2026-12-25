import CaseDemand

/- Only a demanded projection may choose between additive alternatives.
   The operand must expose a real pair before either child is followed. -/
namespace No.EventText
open Eliminators
open Explicit (Raw)

inductive Selection : Raw → Raw → Prop where
  | same : Selection t t
  | left : Selection p (.pair a b) → Selection a u → Selection (.proj true p) u
  | right : Selection p (.pair a b) → Selection b u → Selection (.proj false p) u

theorem Selection.forward {t u} (step : Selection t u) (env) : Forward env t u := by
  induction step with
  | same => exact .refl
  | left _ _ p a => exact .trans (.proj p) (.trans .left a)
  | right _ _ p b => exact .trans (.proj p) (.trans .right b)

theorem Selection.refs {t u} (step : Selection t u) (d : Nat) :
    Eliminators.refs d u ⊆ Eliminators.refs d t := by
  induction step with
  | same => exact List.Subset.refl _
  | left _ _ p a =>
    simp only [Eliminators.refs] at p ⊢
    exact a.trans ((List.subset_append_left _ _).trans p)
  | right _ _ p b =>
    simp only [Eliminators.refs] at p ⊢
    exact b.trans ((List.subset_append_right _ _).trans p)

theorem Selection.size {t u} (step : Selection t u) : sizeOf u ≤ sizeOf t := by
  induction step <;> simp_all <;> omega

-- No arithmetic index or type expansion can be a pair or projection.
private theorem object_source {g : Graph} {n k t} (exp : g.expand (n+1) k = some t)
    (shape : (∃ x y, t = .pair x y) ∨ (∃ s x, t = .proj s x)) :
    ∃ node, g.code k = some node := by
  cases src : g.code k with
  | some node => exact ⟨_,rfl⟩
  | none =>
    rw [Graph.expand,src] at exp
    cases idx : g.index k with
    | some x =>
      rw [idx] at exp
      rcases shape with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> cases x <;> simp [indexRaw] at exp
    | none =>
      rw [idx] at exp
      obtain ⟨b,_,eq⟩ := Option.map_eq_some_iff.mp exp
      rcases shape with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> cases b with
      | atom j => cases j <;> simp [Form.dataRaw] at eq
      | motive =>
        have key := congrArg (fun t => (spine t).1) eq
        simp [Form.dataRaw,spine_apps,spine] at key
      | _ => simp [Form.dataRaw] at eq

theorem Graph.expand_pair {g : Graph} {n k x y} (exp : g.expand (n+1) k = some (.pair x y)) :
    ∃ i j, g.code k = some (.pair i j) ∧ g.expand n i = some x ∧ g.expand n j = some y := by
  obtain ⟨node,src⟩ := object_source exp (.inl ⟨_,_,rfl⟩)
  rw [Graph.expand,src] at exp
  cases node <;> simp [Option.bind_eq_some_iff] at exp
  exact ⟨_,_,src,exp⟩

theorem Graph.expand_proj {g : Graph} {n k side x}
    (exp : g.expand (n+1) k = some (.proj side x)) :
    ∃ i, g.code k = some (.proj side i) ∧ g.expand n i = some x := by
  obtain ⟨node,src⟩ := object_source exp (.inr ⟨_,_,rfl⟩)
  rw [Graph.expand,src] at exp
  cases node <;> simp [Option.bind_eq_some_iff] at exp
  exact ⟨_,exp.2 ▸ src,exp.1⟩

-- The result is a selected subterm of the operand. This bounds the
-- next recursive call even when further projections expose that pair.
private def selectPair : (t : Raw) → {u : Raw // Selection t u}
  | .proj side p =>
    match selectPair p with
    | ⟨.pair a b,hit⟩ =>
      match side with
      | true =>
        let u := selectPair a
        ⟨u.val,.left hit u.property⟩
      | false =>
        let u := selectPair b
        ⟨u.val,.right hit u.property⟩
    | _ => ⟨.proj side p,.same⟩
  | t => ⟨t,.same⟩
termination_by t => sizeOf t
decreasing_by
  all_goals first | simp; done | have s := hit.size; simp at s ⊢; omega

def exposePairs (t : Raw) : Raw := (selectPair t).val

theorem Selection.reached (t : Raw) : Selection t (exposePairs t) :=
  (selectPair t).property

theorem exposePairs_proj (side : Bool) (t : Raw) :
    exposePairs (.proj side t) =
      match exposePairs t with
      | .pair a b => exposePairs (if side then a else b)
      | _ => .proj side t := by
  unfold exposePairs
  rw [selectPair]
  obtain ⟨u,hit⟩ := selectPair t
  cases u <;> cases side <;> rfl

theorem exposePairs_fixed {t : Raw} (final : ∀ side x, t ≠ .proj side x) :
    exposePairs t = t := by
  rw [exposePairs,selectPair.eq_2 t final]

theorem Selection.complete {t u} (step : Selection t u)
    (final : ∀ side x, u ≠ .proj side x) : exposePairs t = u := by
  induction step with
  | same => exact exposePairs_fixed final
  | left _ _ operand arm =>
    rw [exposePairs_proj,operand (by simp)]
    exact arm final
  | right _ _ operand arm =>
    rw [exposePairs_proj,operand (by simp)]
    exact arm final

theorem Selection.equal {x y} (sel : Selection x y) : exposePairs x = exposePairs y := by
  induction sel with
  | same => rfl
  | left pair _ _ arm =>
    rw [exposePairs_proj,pair.complete (by simp)]
    exact arm
  | right pair _ _ arm =>
    rw [exposePairs_proj,pair.complete (by simp)]
    exact arm

#print axioms Selection.reached
#print axioms Selection.complete
#print axioms Selection.forward
#print axioms Selection.refs

-- Each function prefix may itself be selected from a pair. Keep its
-- actual arguments in order without inspecting them during selection.
inductive HeadPath (slot : Nat) : Raw → List Raw → Prop where
  | atom {t : Raw} : Selection t (.atom (objectKey slot)) → HeadPath slot t []
  | app {t f x : Raw} {xs : List Raw} :
      Selection t (.app f x) → HeadPath slot f xs → HeadPath slot t (xs ++ [x])

namespace HeadPath

theorem refs {slot t xs} (p : HeadPath slot t xs) (d : Nat) :
    Ref.global (objectKey slot) ∈ Eliminators.refs d t := by
  induction p with
  | atom sel => exact sel.refs d (by simp [Eliminators.refs])
  | app sel _ ih => exact sel.refs d (by simp [Eliminators.refs,ih])

theorem forward {slot t xs} (p : HeadPath slot t xs) (env) :
    Forward env t (apps (.atom (objectKey slot)) xs) := by
  induction p with
  | atom sel => exact sel.forward env
  | app sel _ ih =>
    simp only [apps,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact .trans (sel.forward env) (.app ih .refl)

theorem extend {slot t xs} (p : HeadPath slot t xs) (ys : List Raw) :
    HeadPath slot (apps t ys) (xs ++ ys) := by
  induction ys generalizing t xs with
  | nil => simpa [apps] using p
  | cons y ys ih =>
    simpa [apps] using ih (.app (x:=y) .same p)

theorem plain (slot : Nat) (xs : List Raw) :
    HeadPath slot (apps (.atom (objectKey slot)) xs) xs :=
  extend (.atom .same) xs

theorem pop {slot t xs x} (h : HeadPath slot t (xs ++ [x])) :
    ∃ f, Selection t (.app f x) ∧ HeadPath slot f xs := by
  generalize eq : xs ++ [x] = ys at h
  cases h with
  | atom => simp at eq
  | app sel path =>
    obtain ⟨rfl,arg⟩ := List.append_inj' eq rfl
    cases List.cons.inj arg |>.1
    exact ⟨_,sel,path⟩

theorem inj {slot j xs ys}
    (eq : apps (.atom (objectKey slot)) xs = apps (.atom (objectKey j)) ys) :
    slot = j ∧ xs = ys := by
  have hit := congrArg spine eq
  simp [spine_apps,spine,objectKey] at hit
  exact ⟨by omega,hit.2⟩

end HeadPath

#print axioms HeadPath.forward
#print axioms HeadPath.refs
#print axioms HeadPath.plain
#print axioms HeadPath.pop

-- The same source justifies the reached application and its method.
-- Either term can then be lifted through the enclosing demand frames.
def CaseVisit (fire : Raw → Option Raw) (lhs result : Raw) : Prop :=
  ∃ slot pre x y h rhs, HeadPath slot lhs (pre ++ [x,h]) ∧ Selection x y ∧
    fire (apps (.atom (objectKey slot)) (pre ++ [y,h])) = some rhs ∧
    (result = apps (.atom (objectKey slot)) (pre ++ [y,h]) ∨ result = rhs)

namespace CaseVisit

theorem direct {s m slot x y}
    (step : stepBy (List.map indexKey) s m (objectKey slot) x = some y) :
    CaseVisit (stepBy (List.map indexKey) s m (objectKey slot)) x y := by
  obtain ⟨_,c,p,h,xs,_,is,_,_,rfl,_⟩ := stepBy_shape step
  exact ⟨slot,[p] ++ is,_,_,_,_,.plain _ _,.same,step,.inr rfl⟩

theorem occurs {s m slot x y}
    (step : CaseVisit (stepBy (List.map indexKey) s m (objectKey slot)) x y)
    (fs : List Demand) (n : Nat) :
    Ref.global (objectKey slot) ∈ refs n (Demand.plug fs x) := by
  obtain ⟨_,_,_,_,_,_,path,_,checked,_⟩ := step
  obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := stepBy_shape checked
  obtain ⟨rfl,_⟩ := HeadPath.inj eq
  induction fs with
  | nil => exact path.refs n
  | cons f fs ih =>
    cases f <;> simp [Demand.plug_cons,Demand.fill,refs,ih]

theorem shape {d : DataBlock} {m slot lhs rhs}
    (done : CaseVisit (stepBy (List.map indexKey) d.family m (objectKey slot)) lhs rhs) :
    ∃ (i : Nat) (name : String) (ty : Form) (p h : Raw) (xs is : List Raw) (original : Raw),
      let c := (objectKey (d.first+i),ty.dataRaw)
      let subject := apps (.atom c.1) xs
      let call := fun x => apps (.atom (objectKey slot)) ([p] ++ is ++ [x,h])
      HeadPath slot lhs ([p] ++ is ++ [original,h]) ∧ Selection original subject ∧ is.length = d.params.length ∧
      d.ctors[i]? = some (name,ty) ∧ xs.length = (telescope ty.dataRaw).1.length ∧
      (rhs = call subject ∨ rhs = apps (CaseFlow.choose h i d.ctors.length)
        (arguments m d.family.id (objectKey slot) c p h xs)) := by
  obtain ⟨_,_,a,b,h,result,path,pick,step,either⟩ := done
  obtain ⟨i,c,p,_,xs,method,is,atCtor,fields,eq,count,_,_,selected,out,_⟩ :=
    checked_conversion d.valid_products step
  obtain ⟨name,ty,entry,rfl⟩ := actual_slot atCtor
  obtain ⟨rfl,spineEq⟩ := HeadPath.inj eq
  obtain ⟨rfl,args⟩ := List.append_inj' spineEq rfl
  obtain ⟨rfl,rfl,_⟩ := (by simpa only [List.cons.injEq] using args)
  have branch : method = CaseFlow.choose h i d.ctors.length := by
    simpa [DataBlock.family,dataFamily] using CaseFlow.projection selected
  rw [out,branch] at either
  exact ⟨i,name,ty,p,h,xs,is,a,path,pick,count.trans d.indexCount,entry,fields,either⟩

#print axioms occurs
#print axioms shape
end CaseVisit
end No.EventText
