import PlanRow

/- A binder discharges a read of its own domain. Both arms of an
   additive pair receive precisely the same set of outer addresses. -/
namespace No.PlanTree
open Index Pattern

abbrev Route (s : Scope) (a : Ty) := Row s (Result s a)

private theorem closeAt {s : Scope} {a b e w n}
    (body : Result (s.obj a) b e ⟨2*w+1,n+1⟩) :
    Result s (.arr .one a b) (.lam .one e) ⟨w,n⟩ := by
  refine ⟨body.1,Bool.and_eq_true_iff.mpr ⟨rfl,body.2.1⟩,?_⟩
  apply UseCount.Cert.bind
  simpa [Nat.two_mul] using body.2.2

private theorem full_step (n : Nat) :
    2^(n+1)-1 = 2*(2^n-1)+1 := by
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos n
  omega

theorem closeObject {s : Scope} {a b e} (body : Complete (s.obj a) b e) :
    Complete s (.arr .one a b) (.lam .one e) := by
  apply closeAt
  unfold Complete at body
  rw [show (s.obj a).locals.length = s.locals.length+1 from rfl,full_step] at body
  exact body

-- A reusable or erased binder changes the lexical context but leaves
-- the complete pair of linear weight and occurrence count untouched.
theorem untracked_object {s : Scope} {a b e q used} (h : q ≠ .one) :
    Result s (.arr q a b) (.lam q e) used ↔
      Result (s.underObject q a h) b e used := by
  cases q with
  | one => contradiction
  | zero | many =>
    simp [Result,Proof.fitsIn,Index.check,Proof.flow,Quantitative.scope,Scope.underObject,Scope.context]

theorem untracked_index {s : Scope} {b e q used} (h : q ≠ .one) :
    Result s (.pi q b) (.intro q e) used ↔ Result (s.underIndex q) b e used := by
  cases q with
  | one => contradiction
  | zero | many =>
    simp [Result,Proof.fitsIn,Index.check,Proof.flow,Quantitative.scope,Scope.underIndex,Scope.context]

theorem closeUntracked {s : Scope} {a b e q} (h : q ≠ .one)
    (body : Complete (s.underObject q a h) b e) :
    Complete s (.arr q a b) (.lam q e) :=
  (untracked_object h).mpr body

theorem untracked_type {s : Scope} {b e used} :
    Result s (.allTy b) (.introTy e) used ↔ Result s.underType b e used := by
  simp [Result,Proof.fitsIn,Index.check,Proof.flow,Scope.underType,Scope.context]

theorem untracked_motive {s : Scope} {k b e used} :
    Result s (.allMotive k b) (.introMotive e) used ↔ Result s.underMotive b e used := by
  simp [Result,Proof.fitsIn,Index.check,Proof.flow,Scope.underMotive,Scope.context]

theorem closeType {s : Scope} {b e} (body : Complete s.underType b e) :
    Complete s (.allTy b) (.introTy e) := by
  apply untracked_type.mpr
  simpa [Complete,Scope.underType] using body

theorem closeMotive {s : Scope} {k b e} (body : Complete s.underMotive b e) :
    Complete s (.allMotive k b) (.introMotive e) := by
  apply untracked_motive.mpr
  simpa [Complete,Scope.underMotive] using body

private theorem closeNatAt {s : Scope} {b e w n}
    (body : Result (s.underIndex .one) b e ⟨2*w+1,n+1⟩) :
    Result s (.pi .one b) (.intro .one e) ⟨w,n⟩ := by
  refine ⟨body.1,Bool.and_eq_true_iff.mpr ⟨rfl,?_⟩,?_⟩
  · simpa [Scope.context,Scope.underIndex] using body.2.1
  · apply UseCount.Cert.bind
    simpa [Nat.two_mul] using body.2.2

theorem closeIndex {s : Scope} {b e q} (body : Complete (s.underIndex q) b e) :
    Complete s (.pi q b) (.intro q e) := by
  by_cases lin : q = .one
  · subst q
    apply closeNatAt
    unfold Complete at body
    rw [show (s.underIndex .one).locals.length = s.locals.length+1 by simp [Scope.underIndex],
        full_step] at body
    exact body
  apply (untracked_index lin).mpr
  simpa [Complete,Scope.underIndex,lin] using body

theorem closePair {s : Scope} {a b x y used}
    (l : Result s a x used) (r : Result s b y used) :
    Result s (.both a b) (.pair x y) used :=
  ⟨Bool.and_eq_true_iff.mpr ⟨l.1,r.1⟩,
    Bool.and_eq_true_iff.mpr ⟨l.2.1,r.2.1⟩,.alt l.2.2 r.2.2⟩

private theorem inserted {js : List Nat} {j} (bound : j ≤ js.length) :
    ((js.map Nat.succ).insertIdx j 0).idxOf? 0 = some j := by
  induction js generalizing j with
  | nil =>
    have : j = 0 := by simpa using bound
    subst j
    rfl
  | cons a js ih =>
    cases j with
    | zero => simp [List.idxOf?_cons]
    | succ j =>
      have := ih (Nat.le_of_succ_le_succ bound)
      simp [List.idxOf?_cons,this]

-- The body may use a strict subset of the ambient context. Independent
-- of any other demands, its one local read contributes the new low bit.
theorem entered {supply : List Label} {c : Binding} {js j}
    (reads : Permutation.Matches supply c.captures js) (slot : j ≤ c.extra) :
    Permutation.Matches (c.domain :: supply)
      (Exchange.move c.order (c.domain::c.captures)) (c.enter j js) ∧
    c.leave (c.enter j js) = some (js,j) ∧
    Permutation.powerSum (c.enter j js) = 2 * Permutation.powerSum js + 1 ∧
    (c.enter j js).length = js.length+1 ∧ (js.Nodup → (c.enter j js).Nodup) := by
  have inside : j ≤ js.length := by
    rw [reads.length_eq]
    simp only [Binding.captures,List.length_append,List.length_replicate]
    omega
  have moved := Exchange.perm c.order ((js.map Nat.succ).insertIdx j 0)
  have order := moved.symm.trans (List.perm_insertIdx 0 _ (by simpa using inside))
  refine ⟨PlanTree.moved c.order (reads.bind slot),?_,?_,?_,?_⟩
  · simp [Binding.enter,Binding.leave,inserted inside,guard,slot,List.eraseIdx_insertIdx_self,
      Function.comp_def]
  · rw [Binding.enter,Permutation.sum_perm order]
    change 2^0 + Permutation.powerSum (js.map Nat.succ) = _
    rw [Permutation.powerSum_succ,Nat.pow_zero,Nat.add_comm]
  · simpa using order.length_eq
  · intro nd
    apply order.symm.nodup
    refine List.nodup_cons.mpr ⟨by simp,?_⟩
    rw [List.Nodup,List.pairwise_map]
    exact nd.imp (fun ne eq => ne (Nat.succ.inj eq))

private theorem map_matches {supply xs : List Label} {js}
    (f : Label → Label) (h : Permutation.Matches supply xs js) :
    Permutation.Matches (supply.map f) (xs.map f) js := by
  induction h with
  | nil => exact .nil
  | cons hit _ ih => exact .cons (by simp [hit]) ih

-- Any weakening with a left inverse preserves and reflects assignments
-- at the very same addresses. No permutation is chosen under the binder.
private theorem map_matches_iff {supply xs : List Label} {js} (f g : Ty → Ty)
    (left : ∀ a, g (f a) = a) :
    Permutation.Matches supply xs js ↔
      Permutation.Matches (supply.map (Label.map f)) (xs.map (Label.map f)) js := by
  refine ⟨map_matches (Label.map f),fun h => ?_⟩
  have prior := map_matches (Label.map g) h
  have cancel : Label.map g ∘ Label.map f = id := by
    funext a
    cases a <;> simp [Label.map,left]
  simpa [List.map_map,cancel] using prior

private theorem weaken_matches {supply xs : List Label} {js} :
    Permutation.Matches supply xs js ↔
      Permutation.Matches (supply.map (Label.map weaken)) (xs.map (Label.map weaken)) js :=
  map_matches_iff weaken (fun a => inst a (.var 0)) fun a => inst_weaken a _

private theorem type_matches {supply xs : List Label} {js} :
    Permutation.Matches supply xs js ↔
      Permutation.Matches (supply.map (Label.map weakenTy)) (xs.map (Label.map weakenTy)) js :=
  map_matches_iff weakenTy (fun a => instTy a (.tvar 0)) fun a => instTy_weakenTy a _

private theorem motive_matches {supply xs : List Label} {js} :
    Permutation.Matches supply xs js ↔
      Permutation.Matches (supply.map (Label.map weakenMotive)) (xs.map (Label.map weakenMotive)) js :=
  map_matches_iff weakenMotive (fun a => instMotive a (.tvar 0)) fun a => instMotive_weakenMotive a _

private theorem shifted_iff {supply xs : List Label} {js} :
    Permutation.Assigned supply xs js ↔
      Permutation.Assigned (supply.map (Label.map weaken)) (xs.map (Label.map weaken)) js := by
  rw [Permutation.Assigned,Permutation.Assigned,← weaken_matches,List.length_map]

variable {s : Scope} {a b : Ty}

theorem typed_port {s : Scope} {j : Nat} {a : Label} (hit : s.supply[j]? = some a) :
    Result s a.ty (s.read j) ⟨2^j,1⟩ ∧ s.address (s.read j) = some j := by
  apply port
  rw [← s.supply_ty,List.getElem?_map,hit]
  rfl

def direct (s : Scope) (a : Label) : Route s a.ty :=
  ⟨[a],[],fun js _ => s.read (js.headD 0),
    fun e => do return ([← s.address e],[]), by
      intro js es reads _ picks
      cases picks
      cases reads with
      | cons hit rest =>
        cases rest
        obtain ⟨typed,addr⟩ := typed_port (s:=s) hit
        exact ⟨by simpa [Permutation.powerSum] using typed,by simp [addr]⟩⟩

-- A binder without a linear address adds no radix or permutation.
-- Readback retains the binder sort and the grade where applicable.
private def untrackedRow {inner : Scope} {goal : Ty} (t : Route inner b)
    (xs : List Label) (wrap : Proof → Proof) (unwrap : Proof → Option Proof)
    (inv : ∀ e, unwrap (wrap e) = some e)
    (move : ∀ {js}, Permutation.Matches s.supply xs js →
      Permutation.Matches inner.supply t.demand js)
    (close : ∀ {e u}, Result inner b e u → Result s goal (wrap e) u) : Route s goal :=
  ⟨xs,t.bases,fun js es => wrap (t.fill js es),fun e => (unwrap e).bind t.positions,by
    intro js es reads distinct picks
    obtain ⟨good,back⟩ := t.filled (move reads) distinct picks
    exact ⟨close good,by simp [inv,back]⟩⟩

def bindUntracked {q : Kernel.Grade} (h : q ≠ .one)
    (t : Route (s.underObject q a h) b) : Route s (.arr q a b) :=
  untrackedRow t t.demand (.lam q)
    (fun | .lam r e => if r = q then some e else none | _ => none)
    (by simp) (by rw [Scope.supply_underObject]; exact fun h => h) (untracked_object h).mpr

def introUntracked {q : Kernel.Grade} (h : q ≠ .one) (t : Route (s.underIndex q) b)
    (xs : List Label) (order : xs.map (Label.map weaken) = t.demand) : Route s (.pi q b) :=
  untrackedRow t xs (.intro q)
    (fun | .intro r e => if r = q then some e else none | _ => none)
    (by simp) (by rw [Scope.supply_underIndex s h,← order]; exact weaken_matches.mp)
    (untracked_index h).mpr

def introType (t : Route s.underType b)
    (xs : List Label) (order : xs.map (Label.map weakenTy) = t.demand) : Route s (.allTy b) :=
  untrackedRow t xs .introTy (fun | .introTy e => some e | _ => none)
    (fun _ => rfl) (by rw [Scope.supply_underType,← order]; exact type_matches.mp)
    untracked_type.mpr

def introMotive (k : Nat) (t : Route s.underMotive b)
    (xs : List Label) (order : xs.map (Label.map weakenMotive) = t.demand) :
    Route s (.allMotive k b) :=
  untrackedRow t xs .introMotive (fun | .introMotive e => some e | _ => none)
    (fun _ => rfl) (by rw [Scope.supply_underMotive,← order]; exact motive_matches.mp)
    untracked_motive.mpr

theorem bindUntracked_captures {q : Kernel.Grade} {h : q ≠ .one}
    {t : Route (s.underObject q a h) b} {e js} :
    (bindUntracked h t).Captures (.lam q e) js ↔ t.Captures e js := by
  simp [Row.Captures,bindUntracked,untrackedRow,Scope.supply_underObject]

theorem introUntracked_captures {q : Kernel.Grade} {h : q ≠ .one}
    {t : Route (s.underIndex q) b} {xs order e js} :
    (introUntracked h t xs order).Captures (.intro q e) js ↔ t.Captures e js := by
  simp [Row.Captures,introUntracked,untrackedRow,Scope.supply_underIndex s h,← order,← weaken_matches]

theorem introType_captures {t : Route s.underType b} {xs order e js} :
    (introType t xs order).Captures (.introTy e) js ↔ t.Captures e js := by
  simp [Row.Captures,introType,untrackedRow,Scope.supply_underType,← order,← type_matches]

theorem introMotive_captures {k} {t : Route s.underMotive b} {xs order e js} :
    (introMotive k t xs order).Captures (.introMotive e) js ↔ t.Captures e js := by
  simp [Row.Captures,introMotive,untrackedRow,Scope.supply_underMotive,← order,← motive_matches]

theorem bindUntracked_iff {q : Kernel.Grade} {h : q ≠ .one}
    {t : Route (s.underObject q a h) b} {e} :
    (bindUntracked h t).Represents (.lam q e) ↔ t.Represents e := by
  simp [Row.Represents,bindUntracked,untrackedRow,Scope.supply_underObject]

theorem introUntracked_iff {q : Kernel.Grade} {h : q ≠ .one}
    {t : Route (s.underIndex q) b} {xs order e} :
    (introUntracked h t xs order).Represents (.intro q e) ↔ t.Represents e := by
  simp [Row.Represents,introUntracked,untrackedRow,Scope.supply_underIndex s h,← order,← shifted_iff]

theorem introType_iff {t : Route s.underType b} {xs order e} :
    (introType t xs order).Represents (.introTy e) ↔ t.Represents e := by
  simp [Row.Represents,introType,untrackedRow,Scope.supply_underType,← order,
    Permutation.Assigned,← type_matches]

theorem introMotive_iff {k} {t : Route s.underMotive b} {xs order e} :
    (introMotive k t xs order).Represents (.introMotive e) ↔ t.Represents e := by
  simp [Row.Represents,introMotive,untrackedRow,Scope.supply_underMotive,← order,
    Permutation.Assigned,← motive_matches]

-- The shared abstraction rule handles both proof and index binders.
private def abstractRow {inner : Scope} {goal : Ty}
    (c : Binding) (t : Route inner b) (wrap : Proof → Proof)
    (unwrap : Proof → Option Proof) (inv : ∀ e, unwrap (wrap e) = some e)
    (move : ∀ {js}, Permutation.Matches (c.domain :: s.supply)
      (Exchange.move c.order (c.domain::c.captures)) js →
      Permutation.Matches inner.supply t.demand js)
    (close : ∀ {e w n}, Result inner b e ⟨2*w+1,n+1⟩ → Result s goal (wrap e) ⟨w,n⟩) :
    Route s goal :=
  ⟨c.captures,(c.extra+1)::t.bases,fun js es =>
      wrap (t.fill (c.enter (es.headD 0) js) es.tail),
    fun e => do
      let (xs,es) ← t.positions (← unwrap e)
      let (js,j) ← c.leave xs
      return (js,j::es),by
    intro js es reads distinct picks
    cases picks with
    | cons pos more =>
      obtain ⟨hit,undo,weight,len,fresh⟩ := entered (c:=c) reads (Nat.le_of_lt_succ pos)
      obtain ⟨body,origin⟩ := t.filled (move hit) (fresh distinct) more
      rw [weight,len] at body
      exact ⟨close body,by simp [inv,origin,undo]⟩⟩

def bindObject (c : Binding) (t : Route (s.obj a) b)
    (dom : c.domain = .plain a)
    (order : Exchange.move c.order (c.domain::c.captures) = t.demand) :
    Route s (.arr .one a b) :=
  abstractRow c t (.lam .one) (fun | .lam .one e => some e | _ => none)
    (fun _ => rfl) (by intro js h; rw [order] at h; simpa [Scope.supply_obj,dom] using h) closeAt

private theorem fresh_weaken (s : Scope) : s.fresh.map weaken = s.fresh := by
  unfold Scope.fresh
  split <;> rfl

def bindIndex (c : Binding) (t : Route (s.underIndex .one) b)
    (dom : c.domain = s.fresh)
    (order : (Exchange.move c.order (c.domain::c.captures)).map (Label.map weaken) = t.demand) :
    Route s (.pi .one b) :=
  abstractRow c t (.intro .one) (fun | .intro .one e => some e | _ => none)
    (fun _ => rfl) (by
      intro js h
      rw [← order]
      simpa [Scope.supply_index,dom,fresh_weaken] using map_matches (Label.map weaken) h) closeNatAt

-- A complete assignment below either kind of lambda has one local
-- at a uniquely determined occurrence of its domain. All other
-- addresses are captures. An index lambda additionally weakens types.
private theorem under_iff {s inner : Scope} {c : Binding} {t : Route inner b} {e} {wrap : Route s a} {build : Proof → Proof}
    (ports : wrap.demand = c.captures)
    (radices : wrap.bases = (c.extra+1)::t.bases)
    (make : ∀ js j es, wrap.fill js (j::es) = build (t.fill (c.enter j js) es))
    (inj : Function.Injective build)
    (other : c.domain ∉ c.rest)
    (order : ∀ js, Permutation.Assigned (c.domain :: s.supply)
      (Exchange.move c.order (c.domain::c.captures)) js ↔
      Permutation.Assigned inner.supply (t.demand) js) :
    wrap.Represents (build e) ↔ t.Represents e := by
  constructor
  · rintro ⟨js,es,reads,picks,eq⟩
    rw [ports] at reads
    rw [radices] at picks
    cases picks with
    | cons pos more =>
      rename_i j es
      rw [make] at eq
      have entered := (assigned_iff (order:=c.order) rfl).mp
        ((Permutation.bind_iff (k:=c.extra) other).mpr ⟨j,js,Nat.le_of_lt_succ pos,reads,rfl⟩)
      exact ⟨_,_,(order _).mp entered,more,inj eq⟩
  · rintro ⟨ks,es,reads,picks,rfl⟩
    have mapped : Permutation.Assigned (c.domain::s.supply)
        (c.domain::c.captures) (Exchange.undo c.order ks) :=
      (assigned_iff (order:=c.order) rfl).mpr (by simpa using (order ks).mpr reads)
    obtain ⟨j,js,slot,outer,inv⟩ := (Permutation.bind_iff other).mp mapped
    refine ⟨js,j::es,by rwa [ports],by rw [radices]; exact .cons (Nat.lt_succ_of_le slot) picks,?_⟩
    simp [make,Binding.enter,← inv]

theorem binding_iff {c : Binding} {t : Route (s.obj a) b} {e}
    (dom : c.domain = .plain a)
    (order : Exchange.move c.order (c.domain::c.captures) = t.demand)
    (other : c.domain ∉ c.rest) :
    (bindObject c t dom order).Represents (.lam .one e) ↔ t.Represents e :=
  under_iff rfl rfl (fun _ _ _ => rfl)
    (by intro a b h; cases h; rfl) other (fun _ => by rw [order,dom,Scope.supply_obj])

theorem intro_iff {c : Binding} {t : Route (s.underIndex .one) b} {e}
    (dom : c.domain = s.fresh)
    (order : (Exchange.move c.order (c.domain::c.captures)).map (Label.map weaken) = t.demand)
    (other : c.domain ∉ c.rest) :
    (bindIndex c t dom order).Represents (.intro .one e) ↔ t.Represents e := by
  refine under_iff rfl rfl (fun _ _ _ => rfl)
    (by intro a b h; cases h; rfl) other ?_
  intro js
  rw [← order]
  simpa [dom,Scope.supply_index,fresh_weaken] using
    (shifted_iff (js:=js) (supply:=c.domain::s.supply)
      (xs:=Exchange.move c.order (c.domain::c.captures)))

def share (l : Route s a) (r : Route s b) (order : List Nat)
    (reorder : Exchange.move order l.demand = r.demand) : Route s (.both a b) :=
  let sizes := Relative.bases r.demand
  ⟨l.demand,sizes ++ (l.bases ++ r.bases),fun js es =>
      let ys := Relative.select r.demand (Exchange.move order js) (es.take sizes.length)
      let choices := es.drop sizes.length
      .pair (l.fill js (choices.take l.bases.length))
        (r.fill ys (choices.drop l.bases.length)),
    fun e => do
      let .pair x y := e | failure
      let (js,ls) ← l.positions x
      let (ys,rs) ← r.positions y
      let digits ← Relative.rank r.demand (Exchange.move order js) ys
      return (js,digits ++ (ls ++ rs)),by
    intro js es reads distinct picks
    obtain ⟨digits,both,rfl,selected,branches⟩ := ChoiceTape.Within.append_iff.mp picks
    obtain ⟨ls,rs,rfl,lp,rp⟩ := ChoiceTape.Within.append_iff.mp branches
    have start : Permutation.Matches s.supply r.demand (Exchange.move order js) :=
      reorder ▸ moved order reads
    have ex := Exchange.perm order js
    obtain ⟨mt,step,back⟩ := Relative.run start (ex.nodup distinct) selected
    have same := ex.trans step
    obtain ⟨left,origL⟩ := l.filled reads distinct lp
    obtain ⟨right,origR⟩ := r.filled mt (same.nodup distinct) rp
    rw [← Permutation.sum_perm same,← same.length_eq] at right
    simp only [← selected.length_eq,List.take_left,List.drop_left,← lp.length_eq]
    exact ⟨closePair left right,by simp [origL,origR,back]⟩⟩

-- Per-type agreement alone would allow borrowing from a sibling.
theorem pair_iff {l : Route s a} {r : Route s b} {x y js order}
    (reorder : Exchange.move order l.demand = r.demand) :
    (share l r order reorder).Captures (.pair x y) js ↔
      l.Captures x js ∧ ∃ ys, js.Perm ys ∧ r.Captures y ys := by
  have ex := Exchange.perm order js
  have start (h : Permutation.Matches s.supply l.demand js) :
      Permutation.Matches s.supply r.demand (Exchange.move order js) :=
    reorder ▸ moved order h
  constructor
  · rintro ⟨reads,nd,es,picks,eq⟩
    rw [share,ChoiceTape.Within.append_iff] at picks
    obtain ⟨digits,both,rfl,selected,branches⟩ := picks
    obtain ⟨ls,rs,rfl,lp,rp⟩ := ChoiceTape.Within.append_iff.mp branches
    obtain ⟨mt,step,_⟩ := Relative.run (start reads) (ex.nodup nd) selected
    have same := ex.trans step
    simp only [share,← selected.length_eq,List.take_left,List.drop_left,
      ← lp.length_eq,Proof.pair.injEq] at eq
    exact ⟨⟨reads,nd,ls,lp,eq.1⟩,_,same,mt,same.nodup nd,rs,rp,eq.2⟩
  · rintro ⟨⟨reads,nd,ls,lp,rfl⟩,ys,same,mt,_,rs,rp,rfl⟩
    obtain ⟨digits,selected,hit⟩ :=
      Relative.complete (start reads) mt (ex.nodup nd) (ex.symm.trans same)
    refine ⟨reads,nd,digits++(ls++rs),selected.append (lp.append rp),?_⟩
    simp only [share,← selected.length_eq,List.take_left,List.drop_left,
      ← lp.length_eq,hit]

#print axioms untracked_object
#print axioms untracked_index
#print axioms untracked_type
#print axioms untracked_motive
#print axioms introType_iff
#print axioms introMotive_iff
#print axioms introType_captures
#print axioms introMotive_captures
#print axioms bindUntracked_iff
#print axioms introUntracked_iff
#print axioms bindUntracked_captures
#print axioms introUntracked_captures
#print axioms entered
#print axioms binding_iff
#print axioms intro_iff
#print axioms pair_iff

end No.PlanTree
