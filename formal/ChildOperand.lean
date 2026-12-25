import CallerSpine
import ChildProjection
import CaseResource
import SubjectTagProof

/- A child's indices live in the prefix before its declaration. Read
   natural arguments there and reapply the same operator and algebra
   in the open caller context. -/
namespace No.EventText.Subject.Replay
open Eliminators Usage
open Explicit (Raw)
open Kernel (Grade)
open IndexEvents (readIx Roles)
variable {σ : Eliminators.Signature} {xs : List Raw} {us : List (Grade × Flow)}

private theorem arithmetic {x y} {p : Raw}
    (op : Has σ p (.pi .one .nat (.pi .one .nat .nat)) .skip)
    (l : ∃ u, Has σ x .nat u) (r : ∃ v, Has σ y .nat v) :
    ∃ w, Has σ (.app (.app p x) y) .nat w := by
  obtain ⟨_,a⟩ := l
  obtain ⟨_,b⟩ := r
  exact ⟨_,.app (.app op a) b⟩

private theorem natural {ks : Roles} {t z} {env : List Raw}
    (hit : readIx ks t = some z)
    (ready : ∀ {i : Nat}, ks[i]? = some .index →
      ∃ x u, env[i]? = some x ∧ Has σ x .nat u) :
    ∃ u, Has σ (instantiate env 0 (indexRaw t)) .nat u := by
  induction t generalizing z with
  | var i =>
    simp [readIx,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨x,u,got,typed⟩ := ready hit.1
    exact ⟨u,by simp [indexRaw,instantiate,Eliminators.read,got,typed]⟩
  | lit n =>
    exact ⟨.skip,synthesized (plain _) (by
      simp [synth,Signature.infer,Spine.ty,indexRaw,instantiate])⟩
  | add _ _ ih ik | mul _ _ ih ik =>
    simp [readIx,Option.bind_eq_some_iff] at hit
    obtain ⟨_,l,_,r,rfl⟩ := hit
    simp only [indexRaw,instantiate]
    exact arithmetic (synthesized (plain _) (by
      simp [synth,Signature.infer,Spine.ty,←serial_parallel [],serial])) (ih l) (ik r)

private theorem in_scope {ks : Roles} {bs}
    (given : Supplied σ [] bs xs us) (slots : MixedReduct.NaturalSlots ks bs)
    (bound : ks.length ≤ xs.length) {i : Nat} (rank : ks.reverse[i]? = some .index) :
    ∃ x u, (xs.take ks.length).reverse[i]? = some x ∧ Has σ x .nat u := by
  have width : (xs.take ks.length).length = ks.length := by simp [bound]
  have hi : i < ks.length := by simpa using (List.getElem?_eq_some_iff.mp rank).choose
  let j := ks.length-1-i
  have hj : j < ks.length := by unfold j;omega
  have below := Nat.lt_of_lt_of_le hj bound
  have source : ks[j]? = some .index := by
    rw [List.getElem?_eq_getElem hj]
    rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem_reverse] at rank
    exact rank
  obtain ⟨q,slot⟩ := slots source
  have typed := given.at_field slot (List.getElem?_eq_getElem below)
  refine ⟨xs[j],_,?_,typed⟩
  rw [List.getElem?_eq_getElem (by simpa [width] using hi),List.getElem_reverse]
  simp [width,j]

theorem child_indices {d : DataBlock} {f : Form} {j name out ty child}
    (projected : d.projected .induction = some out)
    (read : IndexEvents.readTy [] f = some ty)
    (slot : d.ctors[j]? = some (name,f))
    (given : Supplied σ [] (telescope f.dataRaw).1 xs us)
    (member : child ∈ children .induction d.family.id (objectKey (d.first+j),f.dataRaw)) :
    (childArgs xs child).length = d.params.length ∧
      ∀ x ∈ childArgs xs child, ∃ u, Has σ x .nat u := by
  obtain ⟨_,_,_,arms,_⟩ := DataBlock.projected_shape projected
  obtain ⟨_,arm,_⟩ := mapped_slot arms
    (show (d.ctors.map Prod.snd)[j]? = some f by simp [slot])
  obtain ⟨length,_,_,field,hit⟩ := child_slot (d.constructorAt slot).2 member
  have bound := (List.getElem?_eq_some_iff.mp field).choose
  refine ⟨by simp [childArgs,length],?_⟩
  obtain ⟨ks,rs,ys,len,shape,typed,_,slots⟩ :=
    MixedReduct.trace_child_slots read arm d.checkedCase.1 field hit
  unfold childArgs
  rw [shape]
  intro x val
  obtain ⟨_,t,rfl⟩ := List.mem_map.mp val
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp t
  obtain ⟨k,src⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,index,_⟩ := mapped_slot typed src
  have room : ks.length ≤ xs.length := len ▸ Nat.le_of_lt (by rwa [given.arity])
  simpa only [len] using natural index (in_scope given slots room)

private theorem indexes (env : List Raw) (typed : ∀ x ∈ xs, ∃ u, Has σ x .nat u) :
    ∃ us, Supplied σ env (List.replicate xs.length (.zero,.nat)) xs us ∧
      ∀ p ∈ us, p.1 = .zero := by
  induction xs generalizing env with
  | nil => exact ⟨[],⟨rfl,rfl,by simp⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨⟨u,term⟩,rest⟩ := List.forall_mem_cons.mp typed
    obtain ⟨us,args,free⟩ := ih (x::env) rest
    refine ⟨(.zero,u)::us,?_,List.forall_mem_cons.mpr ⟨rfl,free⟩⟩
    rw [List.length_cons,List.replicate_succ,supplied_cons]
    exact ⟨_,_,rfl,term,args⟩

-- Even a linear operand occurring inside an index is erased there.
-- The only visible charge is the child itself. The original algebra
-- is already typed at the new subject by reuse_handlers.
theorem reapply {d : DataBlock} {op p x h up u w}
    (nat : d.params = List.replicate d.params.length .nat)
    (global : σ.globals op = some (generated d.family .induction))
    (pred : Has σ p (motive d.family .induction) up)
    (len : xs.length = d.params.length)
    (indices : ∀ x ∈ xs, ∃ u, Has σ x .nat u)
    (child : Has σ x (instantiate (xs.reverse ++ [p]) 0 d.family.subject) u)
    (methods : Has σ h (instantiate (outer p xs x) 0 (handlers d.family .induction)) w)
    (empty : run w = run .skip) :
    ∃ v, Has σ (apps (.atom op) ([p] ++ xs ++ [x,h]))
      (resultAt (generated d.family .induction) p xs x h) v ∧ run v = run u := by
  let f := d.family
  let tail : Telescope := [(.one,f.subject),(.many,handlers f .induction)]
  obtain ⟨vs,typed,free⟩ := indexes [p] indices
  have first : Supplied σ [] [(.zero,motive f .induction)] [p] [(.zero,up)] := by
    rw [supplied_cons]
    exact ⟨_,[],rfl,by simpa [←serial_parallel [],serial] using pred,⟨rfl,rfl,by simp⟩⟩
  have erasedArgs : f.erased = List.replicate xs.length (.zero,.nat) := by
    simp [f,Family.erased,DataBlock.natural_indices nat,len]
  rw [←erasedArgs] at typed
  have more : Supplied σ (([p] ++ xs).reverse ++ []) tail [x,h] [(.one,u),(.many,w)] := by
    simp only [tail,List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_nil]
    rw [supplied_cons]
    refine ⟨_,[(_,_)],rfl,child,?_⟩
    rw [supplied_cons]
    exact ⟨_,[],rfl,methods,⟨rfl,rfl,by simp⟩⟩
  have terms := (first.append typed).append more
  let endTy := Eliminators.result f.indices.length .induction
  have args := (supplied_iff (endTy:=endTy) terms.arity).mpr ⟨terms,rfl⟩
  rw [←serial_parallel [],serial] at args
  have body := args.apply (of_global op global)
  have exact : (telescope (generated f .induction)).2 = endTy :=
    congrArg Prod.snd ((admissible d.valid_products).2.2 .induction).2.1
  refine ⟨charge .skip ([(.zero,up)] ++ vs ++ [(.one,u),(.many,w)]),?_,?_⟩
  · unfold resultAt
    rw [exact]
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_nil,
      List.append_assoc] using body
  · change run (charge .skip (([(Grade.zero,up)] ++ vs) ++ [(.one,u),(.many,w)])) = _
    have freeAt : ∀ a ∈ ([(Grade.zero,up)] ++ vs), a.1 = .zero :=
      List.forall_mem_cons.mpr ⟨rfl,free⟩
    rw [show charge .skip (([(Grade.zero,up)] ++ vs) ++ [(.one,u),(.many,w)]) =
      .seq (.seq (charge .skip ([(.zero,up)] ++ vs)) u) (.many w) by simp [charge,Quantitative.arg]]
    funext b
    simp only [run,erased freeAt,empty]
    simp

#print axioms child_indices
#print axioms reapply

def firstUses (m : Rule) (key : Nat) (c : Nat × Raw) (flows : Nat → Flow) :=
  (telescope c.2).1.zipIdx.map fun b => ((splitField m key b).1.1,flows b.2)

def callUses (cs : List Child) (flows : Nat → Flow) :=
  cs.zipIdx.map fun r => (r.1.grade,flows r.2)

-- Every field keeps its flow. The generated grade on a recursive
-- argument is zero. Its original grade now belongs to the matching
-- recursive call, whose run is exactly that field's run.
def Routes (m : Rule) (key : Nat) (c : Nat × Raw) (us vs : List (Grade × Flow)) :=
  ∃ calls : Nat → Flow,
    vs = firstUses m key c (flowAt us) ++ callUses (children m key c) calls ∧
    ∀ i child, (children m key c)[i]? = some child → run (calls i) = run (flowAt us child.level)

-- Regardless of field order or aliases, the original flow is erased
-- at its field slot and the hypothesis pays its original grade.
theorem Routes.child {d : DataBlock} {c vs i child}
    (route : Routes .induction d.family.id c us vs)
    (valid : ctorOK d.family.id d.params.length c.2)
    (given : Supplied σ [] (telescope c.2).1 xs us)
    (hit : (children .induction d.family.id c)[i]? = some child) :
    ∃ u v, us[child.level]? = some (child.grade,u) ∧
      vs[child.level]? = some (.zero,u) ∧
      vs[xs.length+i]? = some (child.grade,v) ∧ run v = run u := by
  obtain ⟨_,_,a,field,head⟩ := child_slot valid (List.mem_of_getElem? hit)
  have bound := (List.getElem?_eq_some_iff.mp field).choose
  have live : child.level < xs.length := by rwa [given.arity]
  obtain ⟨u,origin,_⟩ := given.field _ _ _ _ field (List.getElem?_eq_getElem live)
  obtain ⟨calls,rfl,same⟩ := route
  refine ⟨u,calls i,origin,?_,?_,by simpa [flowAt,origin] using same i child hit⟩
  · rw [List.getElem?_append_left (by simpa [firstUses] using bound)]
    simp [firstUses,List.getElem?_zipIdx,field,splitField,head,flowAt,origin]
  · rw [List.getElem?_append_right (by simp [firstUses,given.arity])]
    simp [given.arity,firstUses,callUses,List.getElem?_zipIdx,hit]

#print axioms Routes.child

private def cost (u : Grade × Flow) := Quantitative.arg u.1 u.2

private theorem costs (u : Flow) (vs : List (Grade × Flow)) :
    run (charge u vs) = run (.seq u (chain (vs.map cost))) := by
  induction vs generalizing u with
  | nil => funext b; simp [run,chain,charge]
  | cons v vs ih =>
    change run (charge (.seq u (cost v)) vs) = _
    rw [ih]
    exact append_call rfl _

private theorem append_runs (xs ys : List Flow) :
    run (chain (xs ++ ys)) = run (.seq (chain xs) (chain ys)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,chain]
    exact (congrArg (fun next b => (run x b).bind next) ih).trans (append_call rfl _).symm

private theorem calls_run {cs : List Child} {calls f : Nat → Flow}
    (same : ∀ i child, cs[i]? = some child → run (calls i) = run (f child.level)) :
    run (chain ((callUses cs calls).map cost)) = run (chain (cs.map (callFlow f .skip))) := by
  have congr {α} (l : List α) (p q : α → Flow) (step : ∀ x ∈ l, run (p x) = run (q x)) :
      run (chain (l.map p)) = run (chain (l.map q)) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨one,rest⟩ := List.forall_mem_cons.mp step
      funext b
      simp only [List.map_cons,chain,run,one,ih rest]
  have mapped : cs.map (callFlow f .skip) = cs.zipIdx.map (callFlow f .skip ∘ Prod.fst) := by
    rw [←List.map_map,List.zipIdx_map_fst]
  rw [mapped,callUses,List.map_map]
  apply congr
  rintro ⟨child,i⟩ mem
  obtain ⟨_,hi,eq⟩ := List.mem_zipIdx mem
  have hit : cs[i]? = some child := by simp [eq]
  have equal := same i _ hit
  cases tag : child.grade <;> funext b <;>
    simp [cost,callFlow,Quantitative.arg,tag,run,equal]

-- Convert the charged application spines to the existing elimination
-- cost law. The shared successful run fixes the entire footprint.
theorem Routes.paid {m key c vs} {i o : Usage.Env} (route : Routes m key c us vs)
    (given : Supplied σ [] (telescope c.2).1 xs us)
    (paid : run (charge .skip us) i = some o) :
    run (charge .skip vs) = run (charge .skip us) := by
  have before : run (charge .skip us) = run (redexFlow m c (flowAt us) .skip) := by
    rw [costs]
    conv => lhs; rw [given.charge_eq]
    cases m <;> funext b <;>
      simp [redexFlow,handlerGrade,charges,List.map_map,Quantitative.arg,run] <;> rfl
  have after : run (charge .skip vs) = run (reductFlow m key c (flowAt us) .skip) := by
    obtain ⟨calls,rfl,same⟩ := route
    rw [costs,List.map_append]
    funext b
    rw [run,append_runs,run,Option.bind_some,run,calls_run same,
      reductFlow,run,run,Option.bind_some,run]
    simp only [firstUses,List.map_map]
    rfl
  apply Usage.Simulates.run_eq _ paid
  intro b r ok
  rw [before] at ok
  rw [after]
  exact preserve_usage key ok

#print axioms Routes.paid
end No.EventText.Subject.Replay
