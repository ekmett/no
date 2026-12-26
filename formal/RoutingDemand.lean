import RoutingAllocation

/- Check the demand vectors produced by the actual routing loops.
   We reason about the arrays copied into the successful table, including
   the first representative kept when two demands compare equal. -/
namespace No.Routing.Proposal
set_option autoImplicit false
open Core

def need (d : Demand) (k : Nat) := d[k]?.getD 0

private theorem through {α β : Type} (P : Nat → β → Prop)
    {xs : List α} {i : Nat} {f : α → β → Option (ForInStep β)} {a b : β}
    (start : P i a)
    (step : ∀ j x t r, xs[j]? = some x → P (i+j) t → f x t = some r →
      ∃ u, r = .yield u ∧ P (i+j+1) u)
    (done : forIn xs a f = some b) : P (i+xs.length) b := by
  induction xs generalizing i a with
  | nil => cases done; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨r,ok,tail⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨u,rfl,next⟩ := step 0 x a r rfl start ok
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    refine ih next (fun j y t r atJ haveP hit => ?_) tail
    simpa [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      step (j+1) y t r atJ (by simpa [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using haveP) hit

theorem advance (a : Array Nat) (j : Nat) (hj : j < a.size) :
    Stream.next? (a.toSubarray j) = some (a[j],a.toSubarray (j+1)) := by
  simp only [Array.toSubarray,dif_pos (Nat.le_refl _),dif_pos (Nat.le_of_lt hj),dif_pos (Nat.succ_le_of_lt hj)]
  simp only [Stream.next?,Subarray.start,Subarray.stop,dif_pos hj]
  rfl

private abbrev Cursor := MProd (Subarray Nat) (MProd (Subarray Nat) (Array Nat))
def limit (s : Supply) (k : Nat) := (s[k]?.map Prod.snd).getD 0

private def Added (s : Supply) (x y : Demand) (i : Nat) (v : Cursor) :=
  v.1 = x.toSubarray i ∧ v.2.1 = y.toSubarray i ∧ v.2.2.size = i ∧
  ∀ j < i, need v.2.2 j = need x j + need y j ∧ need v.2.2 j ≤ limit s j

theorem plus_ok {s : Supply} {x y d : Demand} (sx : x.size = s.size)
    (sy : y.size = s.size) (hit : plus s x y = some d) :
    d.size = s.size ∧ (need d = fun j => need x j + need y j) ∧
      ∀ j < d.size, need d j ≤ limit s j := by
  unfold plus at hit
  obtain ⟨v,loop,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  rw [← Array.forIn_toList] at loop
  have checked : Added s x y (0+s.toList.length) v := by
    refine through (Added s x y) ?_ ?_ loop
    · exact ⟨rfl,rfl,rfl,fun j lt => by omega⟩
    intro i a state step mem ok done
    rw [Array.getElem?_toList] at mem
    have lt := (Array.getElem?_eq_some_iff.mp mem).choose
    have lx : i < x.size := by omega
    have ly : i < y.size := by omega
    obtain ⟨u,v,w⟩ := state
    obtain ⟨rfl,rfl,sz,prior⟩ := ok
    simp only [Nat.zero_add] at sz prior done ⊢
    simp only [advance _ _ lx,advance _ _ ly,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
    obtain ⟨_,room,_,_,rfl⟩ := done
    simp [guard] at room
    refine ⟨_,rfl,rfl,rfl,by simp [sz],fun j hj => ?_⟩
    by_cases last : j = i
    · subst j
      simp only [need,Array.getElem?_push,sz,Array.getElem?_eq_getElem lx,
        Array.getElem?_eq_getElem ly,Option.getD_some,limit,mem,Option.map_some]
      exact ⟨rfl,room⟩
    simp only [need,Array.getElem?_push,sz,if_neg last]
    exact prior j (by omega)
  simp only [Array.length_toList,Nat.zero_add] at checked
  obtain ⟨_,_,size,same⟩ := checked
  refine ⟨size,funext (fun i => ?_),fun i hi => (same i (size ▸ hi)).2⟩
  by_cases h : i < s.size
  · exact (same i h).1
  simp [need,Array.getElem?_eq_none (show v.2.2.size ≤ i by omega),
    Array.getElem?_eq_none (show x.size ≤ i by omega),Array.getElem?_eq_none (show y.size ≤ i by omega)]

-- Keys are introduced by the same lookup used when gathering the body.
-- A linear read must carry its declared type at precisely that key.
inductive Scoped : Supply → Scope → Ty → Pick → Prop where
  | many {s Γ a j} : Γ[j]? = some (a,false) → Scoped s Γ a (.unrestricted j)
  | linear {s Γ a j n} : s[j]? = some (a,n) → Scoped s Γ a (.linear j)
  | lam {s Γ a b p} : Scoped s ((a,false)::Γ) b p →
      Scoped s Γ (.arr a b (grade false)) (.lam none p)
  | bind {s t Γ a b k p} : put s a = (k,t) → Scoped t ((a,true)::Γ) b p →
      Scoped s Γ (.arr a b (grade true)) (.lam (some k) p)
  | app {q s Γ a b f x} : Scoped s Γ (.arr a b (grade q)) f → Scoped s Γ a x →
      Scoped s Γ b (.app q a f x)

  | pair {s Γ a b l r} : Scoped s Γ a l → Scoped s Γ b r → Scoped s Γ (.both a b) (.pair l r)
  | fst {s Γ a b p} : Scoped s Γ (.both a b) p → Scoped s Γ a (.fst b p)
  | snd {s Γ a b p} : Scoped s Γ (.both a b) p → Scoped s Γ b (.snd a p)

def Positive (s : Supply) := ∀ k < s.size, 0 < limit s k

structure Good (s : Supply) (Γ : Scope) (a : Ty) (row : Demand × Pick) : Prop where
  size : row.1.size = s.size
  fits : ∀ i < row.1.size, need row.1 i ≤ limit s i
  needs : Needs row.2 (need row.1)
  typed : Scoped s Γ a row.2

def Valid (s : Supply) (Γ : Scope) (a : Ty) (t : Table) := ∀ r ∈ t, Good s Γ a r

-- Retain the branch that contributed the actual recipe. The demand
-- alone does not identify the head or the projection selected there.
inductive FitsRule : {Γ : Scope} → {a : Ty} → Rule Γ a → Pick → Prop where
  | many {Γ a j} : FitsRule (Γ:=Γ) (a:=a) (.read false) (.unrestricted j)
  | linear {Γ a j} : FitsRule (Γ:=Γ) (a:=a) (.read true) (.linear j)
  | lam {Γ : Scope} {a b p} {r : Rule ((a,false)::Γ) b} :
      FitsRule r p → FitsRule (.lam false r) (.lam none p)
  | bind {Γ : Scope} {a b p k} {r : Rule ((a,true)::Γ) b} :
      FitsRule r p → FitsRule (.lam true r) (.lam (some k) p)
  | app {Γ a b q p t} {f : Rule Γ (.arr a b (grade q))} {x : Rule Γ a} :
      FitsRule f p → FitsRule x t → FitsRule (.app q f x) (.app q a p t)
  | pair {Γ a b p t} {l : Rule Γ a} {r : Rule Γ b} :
      FitsRule l p → FitsRule r t → FitsRule (.pair l r) (.pair p t)
  | fst {Γ a b p} {r : Rule Γ (.both a b)} : FitsRule r p → FitsRule (.fst r) (.fst b p)
  | snd {Γ a b p} {r : Rule Γ (.both a b)} : FitsRule r p → FitsRule (.snd r) (.snd a p)
  | left {Γ a p} {l r : Rule Γ a} : FitsRule l p → FitsRule (.choice l r) p
  | right {Γ a p} {l r : Rule Γ a} : FitsRule r p → FitsRule (.choice l r) p

private def Kept (s : Supply) {Γ a} (r : Rule Γ a) (rows : Table) :=
  ∀ row ∈ rows, Good s Γ a row ∧ FitsRule r row.2

variable {s t : Supply} {Γ : Scope} {a b : Ty} {k fuel left : Nat} {p : Pick} {d : Demand}

private theorem fact {xs : List (Ty × Bool)} {j : Nat}
    (hit : xs.findIdx? (· == (a,false)) = some j) :
    xs[j]? = some (a,false) := by
  obtain ⟨lt,rfl⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp hit
  exact (List.getElem?_eq_getElem lt).trans
    (congrArg some (beq_iff_eq.mp (List.findIdx_getElem (w:=lt))))

private theorem key_at (hit : s.findIdx? (·.1 == a) = some k) :
    ∃ n, s[k]? = some (a,n) := by
  obtain ⟨lt,rfl⟩ := Array.findIdx?_eq_some_iff_findIdx_eq.mp hit
  have h := beq_iff_eq.mp (Array.findIdx_getElem (w:=lt))
  rw [Array.getElem?_eq_getElem lt]
  exact ⟨_,congrArg some (Prod.ext h rfl)⟩

private theorem loop {α β : Type} {items : Array α} {initial result : β}
    {f : α → β → Work (ForInStep β)} (P : β → Prop)
    (start : P initial)
    (step : ∀ x ∈ items, ∀ y, P y → ∀ i z j, (f x y).run i = some (z,j) →
      ∃ out, z = .yield out ∧ P out)
    (hit : (forIn items initial f).run fuel = some (result,left)) : P result := by
  rw [← Array.forIn_toList] at hit
  simp only [← Array.mem_toList_iff] at step
  generalize items.toList = xs at *
  induction xs generalizing initial fuel with
  | nil => cases hit; exact start
  | cons x xs ih =>
    rw [List.forIn_cons,StateT.run_bind] at hit
    obtain ⟨⟨z,j⟩,ok,tick⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨out,rfl,proof⟩ := step x List.mem_cons_self _ start _ _ _ ok
    exact ih proof tick (fun y hy => step y (List.mem_cons_of_mem x hy))

theorem grow (up : put s a = (k,t)) :
    (k < s.size ∧ t.size = s.size ∨ k = s.size ∧ t.size = s.size+1) ∧
    ∀ j, limit t j = limit s j + one k j := by
  unfold put at up
  split at up
  · rename_i i found
    obtain ⟨_,atI⟩ := key_at found
    have lt := (Array.getElem?_eq_some_iff.mp atI).choose
    cases up
    refine ⟨.inl ⟨lt,by simp⟩,fun j => ?_⟩
    by_cases eq : j = k
    · subst j; simp [limit,Array.getElem?_modify,atI,one]
    simp [limit,Array.getElem?_modify,one,eq,Ne.symm eq]
  · cases up
    refine ⟨.inr ⟨rfl,by simp⟩,fun j => ?_⟩
    by_cases eq : j = s.size
    · subst j; simp [limit,one]
    simp [limit,Array.getElem?_push,one,eq]

private theorem extend (pos : Positive s) (up : put s a = (k,t)) : Positive t := by
  intro j hi
  obtain ⟨shape,size⟩ := grow up
  rw [size,one]
  split
  · omega
  exact Nat.lt_of_lt_of_le (pos j (by omega)) (Nat.le_add_right ..)

private theorem discharge (up : put s a = (k,t))
    (ok : Good t ((a,true)::Γ) b (d,p)) (use : 0 < need d k) :
    Good s Γ (.arr a b .one) ((if k == s.size then d.pop else d.modify k (·-1)),
      .lam (some k) p) := by
  obtain ⟨shape,size⟩ := grow up
  obtain ⟨len,fit,child,scope⟩ := ok
  change d.size = t.size at len
  let r := if k == s.size then d.pop else d.modify k (·-1)
  have length : r.size = s.size := by
    rcases shape with ⟨lt,size⟩|⟨eq,size⟩
    · simp [r,Nat.ne_of_lt lt,len,size]
    simp [r,eq,len,size]
  have count : need d = fun j => need r j + one k j := by
    funext j
    unfold r one
    by_cases eq : k = s.size
    · simp only [eq,beq_self_eq_true,if_true]
      have fresh := shape.resolve_left (by omega)
      have hi := fit k (by change k < d.size; omega)
      change need d k ≤ _ at hi
      rw [size,one,if_pos rfl,limit,Array.getElem?_eq_none (by omega)] at hi
      simp only [Option.map_none,Option.getD_none] at hi
      by_cases atK : j = k
      · subst j; simp [need,len,fresh.2,eq] at *; omega
      by_cases lt : j < d.size-1
      · simp only [need,Array.getElem?_pop,if_pos lt,← eq,if_neg atK,Nat.add_zero]
      simp [need,lt,atK,← eq,Array.getElem?_eq_none (by omega : d.size ≤ j)]
    rw [if_neg (by simpa using eq)]
    by_cases atK : j = k
    · subst j; simp [need,Array.getElem?_modify] at *
      cases h : d[k]? <;> simp [h] at * <;> omega
    simp [need,Array.getElem?_modify,Ne.symm atK,atK]
  refine ⟨length,?_,.bind ?_,.bind up scope⟩
  · intro j hi
    change j < r.size at hi
    have bound := fit j (by change j < d.size; omega)
    change need d j ≤ _ at bound
    rw [count,size] at bound
    exact Nat.le_of_add_le_add_right bound
  · rw [count] at child
    exact child

private theorem push {r : Rule Γ a} {table : Table} (ok : Kept s r table)
    (row : Good s Γ a (d,p)) (origin : FitsRule r p) :
    Kept s r (table.push (d,p)) := by
  intro y hy
  rcases Array.mem_push.mp hy with mem|rfl
  · exact ok _ mem
  exact ⟨row,origin⟩

private theorem insert {r : Rule Γ a} {acc : Acc} (ok : Kept s r acc.table)
    (row : Good s Γ a (d,p)) (origin : FitsRule r p) :
    Kept s r (acc.add d p).table := by
  unfold Acc.add
  generalize acc.seen.containsThenInsert d = b
  obtain ⟨b,_⟩ := b
  cases b
  · exact push ok row origin
  · exact ok

private theorem empty (s : Supply) {Γ a} (r : Rule Γ a) : Kept s r #[] :=
  fun _ h => by simp at h

private theorem reusable {ds f x}
    (funOk : Good s Γ (.arr a b (grade false)) (ds,f))
    (argOk : Good s Γ a (d,x)) (zero : d.all (· == 0)) :
    Good s Γ b (ds,.app false a f x) := by
  have z (i) : need d i = 0 := by
    by_cases h : i < d.size
    · simp [need,h,beq_iff_eq.mp ((Array.all_eq_true.mp zero) _ h)]
    simp [need,Array.getElem?_eq_none (Nat.le_of_not_lt h)]
  refine ⟨funOk.size,funOk.fits,?_,.app funOk.typed argOk.typed⟩
  have app := Needs.app (q:=false) (a:=a) funOk.needs argOk.needs (fun _ => z)
  simpa only [z,Nat.add_zero] using app

private theorem variable_ok {i : Nat} (pos : Positive s)
    (found : s.findIdx? (·.1 == a) = some i) :
    Good s Γ a ((Array.replicate s.size 0).setIfInBounds i 1,.linear i) := by
  obtain ⟨_,atI⟩ := key_at found
  have hi := (Array.getElem?_eq_some_iff.mp atI).choose
  have eq : need ((Array.replicate s.size 0).setIfInBounds i 1) = one i := by
    funext j
    by_cases same : j = i
    · subst j; simp [need,one,hi]
    by_cases hj : j < s.size <;> simp [need,one,Ne.symm same,same,hj]
  refine ⟨by simp,?_,by rw [eq]; exact .linear i,.linear atI⟩
  intro j _
  rw [eq]
  unfold one
  split
  · subst j; exact pos _ hi
  exact Nat.zero_le _

private theorem unlimited_ok {i : Nat} (found : Γ.findIdx? (· == (a,false)) = some i) :
    Good s Γ a (Array.replicate s.size 0,.unrestricted i) := by
  have eq : need (Array.replicate s.size 0) = fun _ => 0 := by funext j; by_cases hj : j < s.size <;> simp [need,hj]
  refine ⟨by simp,?_,by rw [eq]; exact .unrestricted i,.many (fact found)⟩
  intro j _; rw [eq]; exact Nat.zero_le _

private theorem gathered_rows {r : Rule Γ a} {rows : Table}
    (pos : Positive s) (hit : (gather s r).run fuel = some (rows,left)) :
    Kept s r rows := by
  induction r generalizing s rows fuel left with
  | @read Γ a lin =>
    cases lin <;> simp only [gather,StateT.run_bind,StateT.run_pure,Option.pure_def,
        Option.bind_eq_bind,Option.bind_eq_some_iff,if_true,Bool.false_eq_true,if_false] at hit
    · obtain ⟨_,_,_,_,_,_,rest⟩ := hit
      split at rest
      · rename_i i yes
        cases rest
        exact push (empty s _) (unlimited_ok yes) .many
      cases rest; exact empty _ _
    obtain ⟨_,_,rest⟩ := hit
    split at rest
    · rename_i i yes
      cases rest; exact push (empty s _) (variable_ok pos yes) .linear
    cases rest; exact empty _ _
  | @lam a Γ b q body ih =>
    rw [gather] at hit
    cases growAt : put s a with
    | mk i t =>
      cases q <;> simp only [if_true,Bool.false_eq_true,if_false,growAt,
        StateT.run_bind,StateT.run_pure,Option.pure_def,Option.bind_eq_bind,
        Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hit
      all_goals
        obtain ⟨_,_,⟨bs,_⟩,g,_,_,⟨out,_⟩,iter,rfl,_⟩ := hit
        refine loop (Kept s _) (empty _ _) ?_ iter
        rintro ⟨d,p⟩ mem table valid fuel z j done
      · cases done
        obtain ⟨prior,fit⟩ := ih pos g _ mem
        exact ⟨_,rfl,push valid ⟨prior.size,prior.fits, .many prior.needs,.lam prior.typed⟩ (.lam fit)⟩
      obtain ⟨prior,fit⟩ := ih (extend pos growAt) g _ mem
      split at done
      · cases done; exact ⟨_,rfl,valid⟩
      rename_i live
      cases done
      exact ⟨_,rfl,push valid (discharge growAt prior
        (Nat.pos_of_ne_zero (by simpa [need] using live))) (.bind fit)⟩
  | @choice Γ a l r ihl ihr =>
    simp only [gather,StateT.run_bind,StateT.run_pure,Option.pure_def,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,_,⟨xs,_⟩,lh,⟨ys,_⟩,rh,_,_,⟨m,_⟩,first,⟨out,_⟩,second,rfl,_⟩ := hit
    have start : Kept s (.choice l r) m.table := by
      refine loop (fun acc : Acc => Kept s (.choice l r) acc.table) (empty _ _) ?_ first
      rintro ⟨d,p⟩ mem _ ok _ _ _ done
      cases done
      obtain ⟨row,fit⟩ := ihl pos lh _ mem
      exact ⟨_,rfl,insert ok row (.left fit)⟩
    refine loop (fun acc : Acc => Kept s (.choice l r) acc.table) start ?_ second
    rintro ⟨d,p⟩ mem _ ok _ _ _ done
    cases done
    obtain ⟨row,fit⟩ := ihr pos rh _ mem
    exact ⟨_,rfl,insert ok row (.right fit)⟩
  | @app Γ a b q fn x f arg =>
    rw [gather] at hit
    simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,⟨fs,_⟩,fh,more⟩ := hit
    split at more
    · cases more; exact empty _ _
    simp only [StateT.run_bind,StateT.run_pure,Option.bind_eq_bind,Option.pure_def,
      Option.bind_some,Option.bind_eq_some_iff] at more
    obtain ⟨⟨xs,_⟩,xh,more⟩ := more
    split at more
    · cases more; exact empty _ _
    cases q <;> simp only [Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_false,
      StateT.run_bind,StateT.run_pure,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at more
    · obtain ⟨_,_,last⟩ := more
      split at last
      · rename_i d p found
        cases last
        intro w mem
        obtain ⟨⟨l,f'⟩,fm,rfl⟩ := Array.mem_map.mp mem
        obtain ⟨left,fp⟩ := f pos fh _ fm
        obtain ⟨right,xp⟩ := arg pos xh _ (Array.mem_of_find?_eq_some found)
        exact ⟨reusable left right
          (Array.find?_some (p:=fun x : Demand × Pick => x.1.all (· == 0)) found),.app fp xp⟩
      cases last; exact empty _ _
    obtain ⟨_,_,⟨out,_⟩,outer,rfl,_⟩ := more
    refine loop (fun acc : Acc => Kept s (.app true fn x) acc.table) (empty _ _) ?_ outer
    rintro ⟨l,p⟩ lm acc ok _ _ _ step
    simp only [StateT.run_bind,StateT.run_pure,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨⟨next,_⟩,inner,rfl,_⟩ := step
    refine ⟨_,rfl,loop (fun acc : Acc => Kept s (.app true fn x) acc.table) ok ?_ inner⟩
    rintro ⟨r,t⟩ rm _ prior _ _ _ done
    split at done
    · rename_i d eq
      cases done
      obtain ⟨lhs,fp⟩ := f pos fh _ lm
      obtain ⟨rhs,xp⟩ := arg pos xh _ rm
      obtain ⟨size,plus',limit⟩ := plus_ok lhs.size rhs.size eq
      refine ⟨_,rfl,insert prior ⟨size,limit,?_,.app lhs.typed rhs.typed⟩ (.app fp xp)⟩
      rw [plus']
      exact .app lhs.needs rhs.needs (by simp)
    cases done
    exact ⟨_,rfl,prior⟩
  | pair l r leftOk rightOk =>
    rw [gather] at hit
    simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,⟨ls,_⟩,lh,more⟩ := hit
    split at more
    · cases more; exact empty _ _
    simp only [StateT.run_bind,StateT.run_pure,Option.bind_eq_bind,Option.pure_def,
      Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at more
    obtain ⟨⟨rs,_⟩,rh,_,_,rfl,_⟩ := more
    rintro ⟨d,p⟩ mem
    obtain ⟨_,_,eq,lm,rm⟩ := agree_mem mem
    cases eq
    obtain ⟨x,fx⟩ := leftOk pos lh _ lm
    obtain ⟨y,fy⟩ := rightOk pos rh _ rm
    exact ⟨⟨x.size,x.fits,.pair x.needs y.needs,.pair x.typed y.typed⟩,.pair fx fy⟩
  | fst t ih | snd t ih =>
    simp only [gather,StateT.run_bind,StateT.run_pure,Option.pure_def,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,_,⟨ts,_⟩,th,_,_,rfl,_⟩ := hit
    intro row mem
    obtain ⟨⟨d,p⟩,m,rfl⟩ := Array.mem_map.mp mem
    obtain ⟨x,fit⟩ := ih pos th _ m
    first
    | exact ⟨⟨x.size,x.fits,.fst x.needs,.fst x.typed⟩,.fst fit⟩
    | exact ⟨⟨x.size,x.fits,.snd x.needs,.snd x.typed⟩,.snd fit⟩
  | _ =>
    simp only [gather,StateT.run_bind,StateT.run_pure,Option.bind_eq_bind,Option.pure_def,
      Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,_,rfl,_⟩ := hit
    exact empty _ _

theorem gathered {r : Rule Γ a} {rows : Table}
    (pos : Positive s) (hit : (gather s r).run fuel = some (rows,left)) :
    Valid s Γ a rows :=
  fun row mem => (gathered_rows pos hit row mem).1

theorem gathered_fits {r : Rule Γ a} {rows : Table}
    (pos : Positive s) (hit : (gather s r).run fuel = some (rows,left))
    (kept : (d,p) ∈ rows) : FitsRule r p :=
  (gathered_rows pos hit _ kept).2

-- The empty root has distinct tokens. A linear binder introduces a
-- fresh level and either side of an application retains a sublist.
theorem gather_allocates {r : Rule Γ a} {rows : Table} {env : Tokens} {depth : Nat}
    (pos : Positive s) (hit : (gather s r).run fuel = some (rows,left))
    (kept : (d,p) ∈ rows) (valid : Before env depth) (nd : env.Nodup)
    (room : Enough env (need d)) :
    ∃ e rest, Takes (need d) env rest ∧ Assigned depth env p e rest ∧ ∀ extra,
      (fill depth env p).run (cost depth p + extra) = some ((e,rest),extra) :=
  (gathered pos hit _ kept).needs.allocate valid nd room


-- The other representative need not survive the membership test.
-- Its structural fuel charge may differ. Both fill calls spend the
-- same concrete linear slots in every sufficient input environment.
theorem exchange {r : Rule Γ a} {rows : Table} {env : Tokens} {depth : Nat} {q : Pick}
    (pos : Positive s) (hit : (gather s r).run fuel = some (rows,left))
    (kept : (d,p) ∈ rows) (other : Needs q (need d))
    (valid : Before env depth) (room : Enough env (need d)) (nd : env.Nodup) :
    ∃ e f rest, Takes (need d) env rest ∧ ∀ extra,
      (fill depth env p).run (cost depth p + extra) = some ((e,rest),extra) ∧
      (fill depth env q).run (cost depth q + extra) = some ((f,rest),extra) := by
  obtain ⟨e,rest,h,_,one⟩ := gather_allocates pos hit kept valid nd room
  obtain ⟨f,_,j,_,two⟩ := other.allocate valid nd room
  cases h.unique j nd
  exact ⟨e,f,rest,h,fun extra => ⟨one extra,two extra⟩⟩

-- Once the actual root table has an entry, choosing binder identities
-- needs only the charge for that entry. No second search is needed.
theorem closed {globals : Ctx} {r : Rule (outer globals) a} {rows : Table}
    (hit : (gather #[] r).run fuel = some (rows,left))
    (kept : rows[0]? = some (d,p)) (room : cost 0 p ≤ left) :
    ∃ e, propose r fuel = some e ∧ Scoped #[] (outer globals) a p ∧ Assigned 0 [] p e [] := by
  have pos : Positive #[] := by simp [Positive]
  have mem := Array.mem_of_getElem? kept
  have ok := gathered pos hit _ mem
  have none : d = #[] := Array.eq_empty_of_size_eq_zero ok.size
  subst d
  obtain ⟨e,rest,takes,trace,run⟩ := gather_allocates pos hit mem
    (show Before [] 0 by simp [Before]) List.nodup_nil (by simp [Enough,need])
  have eq : rest = [] := takes.unchanged (by simp [need])
  subst rest
  refine ⟨e,?_,ok.typed,trace⟩
  specialize run (left - cost 0 p)
  rw [Nat.add_sub_of_le room] at run
  unfold propose
  have showRun {α} (m : Work α) (i : Nat) : m.run' i = Prod.fst <$> m.run i := rfl
  rw [showRun,StateT.run_bind,hit]
  rw [Option.bind_eq_bind,Option.bind_some]
  rw [kept]
  change Prod.fst <$> (do
    let (z,[]) ← fill 0 [] p | failure
    return z : Work Evidence).run left = some e
  rw [StateT.run_bind,run]
  rfl

#print axioms gathered
#print axioms gathered_fits
#print axioms gather_allocates
#print axioms exchange
#print axioms closed
end No.Routing.Proposal
