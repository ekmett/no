import RoutingDemand

/- The routing fragment ignores order between resources of the same
   type. Feasibility describes choices of rules and their costs. It
   does not prescribe a recipe or a particular search order. -/
namespace No.Routing.Proposal
set_option autoImplicit false
open Core

def Fits (s : Supply) (x : Counts) := ∀ k, x k ≤ limit s k

inductive Feasible : Supply → {Γ : Scope} → {a : Ty} → Rule Γ a → Counts → Prop where
  | many {s Γ a} : (a,false) ∈ Γ → Feasible s (Γ:=Γ) (a:=a) (.read false) (fun _ => 0)
  | linear {s Γ a k} : s.findIdx? (·.1 == a) = some k →
      Feasible s (Γ:=Γ) (a:=a) (.read true) (one k)
  | lam {s Γ a b x} {r : Rule ((a,false)::Γ) b} : Feasible s r x → Feasible s (.lam false r) x
  | bind {s t Γ a b k x} {r : Rule ((a,true)::Γ) b} : put s a = (k,t) →
      Feasible t r (fun j => x j + one k j) → Fits s x → Feasible s (.lam true r) x
  | app {s Γ a b q x y} {f : Rule Γ (.arr a b (grade q))} {r : Rule Γ a} :
      Feasible s f x → Feasible s r y → (q = false → y = fun _ => 0) →
      Fits s (fun j => x j + y j) → Feasible s (.app q f r) (fun j => x j + y j)
  | pair {s Γ a b x} {l : Rule Γ a} {r : Rule Γ b} :
      Feasible s l x → Feasible s r x → Feasible s (.pair l r) x
  | fst {s Γ a b x} {r : Rule Γ (.both a b)} : Feasible s r x → Feasible s (.fst r) x
  | snd {s Γ a b x} {r : Rule Γ (.both a b)} : Feasible s r x → Feasible s (.snd r) x
  | left {s Γ a x} {l r : Rule Γ a} : Feasible s l x → Feasible s (.choice l r) x
  | right {s Γ a x} {l r : Rule Γ a} : Feasible s r x → Feasible s (.choice l r) x

variable {s : Supply} {x y : Counts} {l r d : Demand}

-- Successful addition on all fitting vectors, including the empty
-- vector. Equal lengths prevent either stream from ending early.
private theorem finish {α β : Type} (P : Nat → β → Prop)
    {xs : List α} {i : Nat} {f : α → β → Option (ForInStep β)} {a : β}
    (start : P i a)
    (step : ∀ j x t, xs[j]? = some x → P (i+j) t →
      ∃ u, f x t = some (.yield u) ∧ P (i+j+1) u) :
    ∃ b, forIn xs a f = some b := by
  induction xs generalizing i a with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨u,ok,next⟩ := step 0 x a rfl start
    rw [List.forIn_cons,ok,Option.bind_eq_bind,Option.bind_some]
    refine ih next (fun j y t mem h => ?_)
    simpa [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      step (j+1) y t mem (by simpa [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using h)

private theorem sum_ok (lx : l.size = s.size) (ry : r.size = s.size)
    (room : Fits s (fun j => need l j + need r j)) :
    ∃ d, plus s l r = some d ∧ d.size = s.size ∧ need d = fun j => need l j + need r j := by
  suffices ∃ d, plus s l r = some d by
    obtain ⟨w,ok⟩ := this
    obtain ⟨size,eq,_⟩ := plus_ok lx ry ok
    exact ⟨w,ok,size,eq⟩
  unfold plus
  simp only [Option.bind_eq_bind,← Array.forIn_toList]
  have yield {α β : Type} {m : Option α} {g : α → Option β} (total : ∀ a, ∃ b, g a = some b)
      (h : ∃ a, m = some a) : ∃ b, m.bind g = some b := by
    obtain ⟨a,ok⟩ := h
    rw [ok,Option.bind_some]
    exact total _
  refine yield (fun a => ⟨_,rfl⟩) ?_
  let P := fun j (v : MProd (Subarray Nat) (MProd (Subarray Nat) (Array Nat))) =>
    v.1 = l.toSubarray j ∧ v.2.1 = r.toSubarray j
  refine finish P (i:=0) (by exact ⟨rfl,rfl⟩) ?_
  rintro j a ⟨u,v,acc⟩ mem ⟨rfl,rfl⟩
  rw [Array.getElem?_toList] at mem
  have lt := (Array.getElem?_eq_some_iff.mp mem).choose
  have lj : j < l.size := by omega
  have rj : j < r.size := by omega
  have cost := room j
  simp only [need,Array.getElem?_eq_getElem lj,Array.getElem?_eq_getElem rj,Option.getD_some,
    limit,mem,Option.map_some] at cost
  simp only [Nat.zero_add,advance _ _ lj,advance _ _ rj,guard,cost,if_true]
  exact ⟨_,rfl,rfl,rfl⟩

-- A table need only contain one recipe for each requested demand.
def Has (t : Table) (d : Demand) := ∃ p, (d,p) ∈ t
def Retains (s : Supply) (t : Table) (x : Counts) :=
  ∃ d, d.size = s.size ∧ need d = x ∧ Has t d

private def Mark (d : Demand) (a : Acc) := d ∈ a.seen → Has a.table d

private theorem Has.push {table : Table} {p : Pick} (q : Has table d ∨ l = d) :
    Has (table.push (l,p)) d := by
  rcases q with ⟨w,mem⟩|rfl
  · exact ⟨w,Array.mem_push.mpr (.inl mem)⟩
  exact ⟨p,Array.mem_push.mpr (.inr rfl)⟩

private theorem Mark.step {acc : Acc} {p : Pick} (old : Mark d acc) :
    Mark d (acc.add l p) ∧ (Has acc.table d ∨ l = d → Has (acc.add l p).table d) := by
  have keep : Has acc.table d ∨ l = d → Has (acc.add l p).table d := by
    intro hit
    simp only [Acc.add,Std.HashSet.containsThenInsert_fst]
    split
    · rename_i seen
      rcases hit with mem|rfl
      · exact mem
      exact old (Std.HashSet.mem_iff_contains.mpr seen)
    exact Has.push hit
  refine ⟨fun seen => keep ?_,keep⟩
  have ins : d ∈ acc.seen.insert l := by
    rw [← Std.HashSet.containsThenInsert_snd]
    exact seen
  rcases Std.HashSet.mem_insert.mp ins with same|earlier
  · exact .inr (beq_iff_eq.mp same)
  exact .inl (old earlier)

private theorem Mark.empty (d) : Mark d {} := by simp [Mark]

variable {fuel left : Nat}

-- Cover a specified target while visiting every arm. In the nested
-- application loops this is used first at the selected function row
-- and then at the selected operand row.
private theorem progress {α β : Type} {items : Array α} {initial result : β}
    {f : α → β → Work (ForInStep β)}
    (inv found : β → Prop) (adds : α → Prop) (start : inv initial)
    (step : ∀ x ∈ items, ∀ y, inv y → ∀ i z j, (f x y).run i = some (z,j) →
      ∃ out, z = .yield out ∧ inv out ∧ (found y ∨ adds x → found out))
    (hit : (forIn items initial f).run fuel = some (result,left)) :
    inv result ∧ (found initial ∨ (∃ x ∈ items, adds x) → found result) := by
  rw [← Array.forIn_toList] at hit
  simp only [← Array.mem_toList_iff] at step ⊢
  generalize items.toList = xs at *
  induction xs generalizing initial fuel with
  | nil => cases hit; simp [start]
  | cons x xs ih =>
    rw [List.forIn_cons,StateT.run_bind] at hit
    obtain ⟨⟨z,j⟩,ok,tick⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨out,rfl,proof,keep⟩ := step x List.mem_cons_self _ start _ _ _ ok
    obtain ⟨valid,more⟩ := ih proof tick (fun y hy => step y (List.mem_cons_of_mem x hy))
    refine ⟨valid,fun h => more ?_⟩
    rcases h with prior|⟨y,whereY,yes⟩
    · exact .inl (keep (.inl prior))
    rcases List.mem_cons.mp whereY with rfl|mem
    · exact .inl (keep (.inr yes))
    exact .inr ⟨y,mem,yes⟩

private theorem seen {a b : Acc} {items : Table} (start : Mark d a)
    (hit : (forIn items a fun row acc => do
      pure PUnit.unit
      return .yield (acc.add row.1 row.2) : Work Acc).run fuel = some (b,left)) :
    Mark d b ∧ (Has a.table d ∨ Has items d → Has b.table d) := by
  have carried : Mark d b ∧ (Has a.table d ∨ (∃ x ∈ items, x.1 = d) → Has b.table d) := by
    refine progress (Mark d) (fun v => Has v.table d) (fun x => x.1 = d) start ?_ hit
    rintro ⟨x,p⟩ mem acc ok _ _ _ done
    cases done
    exact ⟨_,rfl,ok.step⟩
  refine ⟨carried.1,fun h => carried.2 (h.imp_right ?_)⟩
  rintro ⟨p,mem⟩
  exact ⟨(d,p),mem,rfl⟩

private theorem Has.nonempty {t : Table} (h : Has t d) : ¬t.isEmpty := by
  rintro empty
  obtain ⟨p,inT⟩ := h
  simp [Array.isEmpty_iff.mp empty] at inT

private theorem Has.pair {ls rs : Table} (a : Has ls d) (b : Has rs d) :
    Has (agree ls rs) d := by
  obtain ⟨x,lx⟩ := a
  obtain ⟨y,ry⟩ := b
  rw [agree_ordered]
  cases found : rs.toList.find? (·.1 == d) with
  | none =>
    exact (List.find?_eq_none.mp found (d,y) (Array.mem_toList_iff.mpr ry) (beq_self_eq_true _)).elim
  | some p =>
    exact ⟨.pair x p.2,Array.mem_filterMap.mpr ⟨(d,x),lx,by simp only [found,Option.map_some]⟩⟩

private def lower (s : Supply) (k : Nat) (d : Demand) :=
  if k == s.size then d.pop else d.modify k (·-1)

private theorem lower_ok {a : Ty} {k : Nat} {t : Supply} (up : put s a = (k,t))
    (width : d.size = t.size) (eq : need d = fun j => x j + one k j) (valid : Fits s x) :
    (lower s k d).size = s.size ∧ need (lower s k d) = x := by
  obtain ⟨shape,_⟩ := grow up
  constructor
  · rcases shape with ⟨lt,size⟩|⟨e,size⟩
    · simp [lower,Nat.ne_of_lt lt,width,size]
    simp [lower,e,width,size]
  funext j
  have needAt := congrFun eq j
  by_cases eqK : k = s.size
  · have fresh := shape.resolve_left (by omega)
    by_cases inRange : j < s.size
    · have lt : j < d.size-1 := by omega
      have ne : j ≠ k := by omega
      simp only [lower,eqK,beq_self_eq_true,if_true,need,Array.getElem?_pop,if_pos lt]
      simpa only [need,one,if_neg ne,Nat.add_zero] using needAt
    have out := valid j
    simp [limit,Array.getElem?_eq_none (Nat.le_of_not_lt inRange)] at out
    simp [lower,eqK,need,Array.getElem?_eq_none (by simp [width,fresh.2]; omega : d.pop.size ≤ j),out]
  simp only [lower,if_neg (by simpa using eqK : ¬(k == s.size) = true),need,Array.getElem?_modify]
  by_cases same : j = k
  · subst j
    simp [need,one] at needAt
    cases h : d[k]? <;> simp [h] at * <;> omega
  simpa [one,need,same,Ne.symm same] using needAt

private theorem Retains.ne {rows : Table} (h : Retains s rows x) : ¬rows.isEmpty :=
  let ⟨_,_,_,has⟩ := h; has.nonempty

theorem retained {Γ : Scope} {a : Ty} {r : Rule Γ a} {rows : Table}
    (possible : Feasible s r x) (hit : (gather s r).run fuel = some (rows,left)) :
    Retains s rows x := by
  induction possible generalizing rows fuel left with
  | @many s Γ a present =>
    simp only [gather,StateT.run_bind,StateT.run_pure,Option.pure_def,
      Option.bind_eq_bind,Option.bind_eq_some_iff,Bool.false_eq_true,if_false] at hit
    obtain ⟨_,_,_,_,_,_,last⟩ := hit
    split at last
    · rename_i i _
      cases last
      refine ⟨Array.replicate s.size 0,by simp,?_,.unrestricted i,by simp⟩
      funext j
      by_cases h : j < s.size <;> simp [need,h]
    rename_i miss
    have none : Γ.findIdx? (· == (a,false)) = Option.none :=
      Option.eq_none_iff_forall_not_mem.mpr miss
    have := List.findIdx?_eq_none_iff.mp none (a,false) present
    simp at this
  | @linear s Γ a k key =>
    simp only [gather,StateT.run_bind,StateT.run_pure,Option.pure_def,
      Option.bind_eq_bind,Option.bind_eq_some_iff,if_true,key] at hit
    obtain ⟨_,_,last⟩ := hit
    cases last
    refine ⟨(Array.replicate s.size 0).setIfInBounds k 1,by simp,?_,.linear k,by simp⟩
    have inKey := (Array.findIdx?_eq_some_iff_findIdx_eq.mp key).1
    funext j
    by_cases same : j = k
    · subst j; simp [need,one,inKey]
    by_cases hj : j < s.size <;> simp [need,one,same,Ne.symm same,hj]
  | @lam s Γ a b x r _ ih =>
    simp only [gather,Bool.false_eq_true,if_false,StateT.run_bind,
      StateT.run_pure,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,_,⟨bs,_⟩,g,_,_,⟨out,_⟩,iter,rfl,_⟩ := hit
    obtain ⟨d,len,eq,⟨p,mem⟩⟩ := ih g
    refine ⟨d,len,eq,?_⟩
    have keeps : True ∧ (Has #[] d ∨ (∃ x ∈ bs, x.1 = d) → Has out d) := by
      refine progress (fun _ => True) (fun t => Has t d) (fun x => x.1 = d) trivial ?_ iter
      rintro ⟨e,z⟩ _ _ _ _ _ _ done
      cases done
      exact ⟨_,rfl,trivial,Has.push⟩
    exact keeps.2 (.inr ⟨_,mem,rfl⟩)
  | @bind s t Γ a b k x r up _ fits ih =>
    simp only [gather,if_true,up,StateT.run_bind,StateT.run_pure,Option.pure_def,
      Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,_,⟨bs,_⟩,g,_,_,⟨out,_⟩,iter,rfl,_⟩ := hit
    obtain ⟨d,len,eq,⟨p,mem⟩⟩ := ih g
    obtain ⟨size,needEq⟩ := lower_ok up len eq fits
    let saved := fun t => Has t (lower s k d)
    refine ⟨_,size,needEq,?_⟩
    have keeps : True ∧ (saved #[] ∨ (∃ x ∈ bs, x.1 = d) → saved out) := by
      refine progress (fun _ => True) saved (fun x => x.1 = d) trivial ?_ iter
      rintro ⟨e,z⟩ _ _ _ _ _ _ done
      split at done
      · rename_i zero
        cases done
        refine ⟨_,rfl,trivial,fun h => h.resolve_right ?_⟩
        intro same
        change e = d at same
        have large := congrFun eq k
        simp [need,one,← same,beq_iff_eq.mp zero] at large
      cases done
      refine ⟨_,rfl,trivial,fun h => Has.push (h.imp_right ?_)⟩
      intro same
      exact congrArg (lower s k) same
    exact keeps.2 (.inr ⟨_,mem,rfl⟩)
  | @left s Γ a x l r _ ih | @right s Γ a x l r _ ih =>
    simp only [gather,StateT.run_bind,StateT.run_pure,Option.pure_def,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,_,⟨xs,_⟩,lh,⟨ys,_⟩,rh,_,_,⟨m,_⟩,first,⟨out,_⟩,second,rfl,_⟩ := hit
    have arm : Retains s xs x ∨ Retains s ys x := by first | exact .inl (ih lh) | exact .inr (ih rh)
    rcases arm with ⟨d,len,eq,h⟩|⟨d,len,eq,h⟩
    · obtain ⟨valid,carry⟩ := seen (Mark.empty d) first
      exact ⟨d,len,eq,(seen valid second).2 (.inl (carry (.inr h)))⟩
    · exact ⟨d,len,eq,(seen (seen (Mark.empty d) first).1 second).2 (.inr h)⟩
  | fst _ ih | snd _ ih =>
    simp only [gather,StateT.run_bind,StateT.run_pure,Option.pure_def,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,_,⟨ts,_⟩,th,_,_,rfl,_⟩ := hit
    obtain ⟨d,len,eq,⟨p,mem⟩⟩ := ih th
    exact ⟨d,len,eq,_,Array.mem_map.mpr ⟨_,mem,rfl⟩⟩
  | pair _ _ l r =>
    rw [gather] at hit
    simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,⟨ls,_⟩,lh,more⟩ := hit
    have valid := l lh
    rw [if_neg valid.ne] at more
    simp only [StateT.run_bind,StateT.run_pure,Option.bind_eq_bind,Option.pure_def,
      Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at more
    obtain ⟨⟨rs,_⟩,rh,_,_,rfl,_⟩ := more
    obtain ⟨d,len,eq,has⟩ := valid
    obtain ⟨w,size,same,has'⟩ := r rh
    have equal : d = w := by
      apply Array.ext (by omega)
      intro j a b
      simpa [need,a,b] using congrFun (eq.trans same.symm) j
    subst w
    exact ⟨_,len,eq,has.pair has'⟩
  | @app s Γ a b q x y f arg _ _ reuse fits lf rx =>
    rw [gather] at hit
    simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,⟨fs,_⟩,fh,more⟩ := hit
    have F := lf fh
    rw [if_neg F.ne] at more
    simp only [StateT.run_bind,StateT.run_pure,Option.bind_eq_bind,Option.pure_def,
      Option.bind_some,Option.bind_eq_some_iff] at more
    obtain ⟨⟨xs,_⟩,xh,more⟩ := more
    have X := rx xh
    rw [if_neg X.ne] at more
    obtain ⟨l,szL,eqL,⟨fn,mf⟩⟩ := F
    obtain ⟨r,szR,eqR,⟨t,mx⟩⟩ := X
    cases q <;> simp only [Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_false,
      StateT.run_bind,StateT.run_pure,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at more
    · obtain ⟨_,_,last⟩ := more
      have zero : r.all (· == 0) := by
        apply Array.all_eq_true.mpr
        intro j hj
        have h := congrFun (eqR.trans (reuse rfl)) j
        simpa [need,hj] using h
      cases selected : xs.find? (fun row => row.1.all (· == 0)) with
      | none =>
        have bad := Array.find?_eq_none.mp selected _ mx
        exact (bad zero).elim
      | some value =>
        rw [selected] at last
        cases last
        exact ⟨l,szL,by simp [eqL,reuse rfl],_,Array.mem_map.mpr ⟨_,mf,rfl⟩⟩
    obtain ⟨_,_,⟨out,_⟩,outer,rfl,_⟩ := more
    obtain ⟨d,plusEq,size,h⟩ := sum_ok szL szR (by rw [eqL,eqR]; exact fits)
    refine ⟨d,size,by rw [h,eqL,eqR],?_⟩
    have all : Mark d out ∧ (Has #[] d ∨ (∃ z ∈ fs, z.1 = l) → Has out.table d) := by
      refine progress (Mark d) (fun y => Has y.table d) (fun z => z.1 = l) (Mark.empty d) ?_ outer
      rintro ⟨u,p⟩ mem acc ok _ _ _ step
      simp only [StateT.run_bind,StateT.run_pure,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
      obtain ⟨⟨next,_⟩,inner,rfl,_⟩ := step
      let adds := fun z : Demand × Pick => plus s u z.1 = some d
      have stored : Mark d next ∧ (Has acc.table d ∨ (∃ z ∈ xs, adds z) → Has next.table d) := by
        refine progress (Mark d) (fun y => Has y.table d) adds ok ?_ inner
        rintro ⟨v,g⟩ mem state prior _ _ _ done
        split at done
        · rename_i n atN
          cases done
          refine ⟨_,rfl,prior.step.1,fun hh => prior.step.2 (hh.imp_right ?_)⟩
          exact fun yes => Option.some.inj (atN.symm.trans yes)
        rename_i none
        cases done
        exact ⟨_,rfl,prior,fun hh => hh.resolve_right (fun yes => by
          change plus s u v = Option.some d at yes
          exact none _ yes)⟩
      refine ⟨_,rfl,stored.1,fun h => stored.2 (h.imp_right ?_)⟩
      rintro rfl
      exact ⟨_,mx,plusEq⟩
    exact all.2 (.inr ⟨_,mf,rfl⟩)

#print axioms retained
end No.Routing.Proposal
