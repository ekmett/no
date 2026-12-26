import ClassDispatch

/- The projected caller fixes its ordered type arguments and evidence
   slots. There can be several occurrences of one concrete dictionary,
   even though each symbolic demand is unique. -/
namespace No.ClassDispatch
set_option autoImplicit false

private theorem mapped {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} :
    xs.mapM f = some ys ↔ ys.length = xs.length ∧
      ∀ (i : Nat) a, xs[i]? = some a → ∃ b, f a = some b ∧ ys[i]? = some b := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.mapM_cons, Option.bind_eq_some_iff]
    | cons y ys =>
      rw [List.mapM_cons]
      simp [Option.bind_eq_some_iff, ih]
      constructor
      · rintro ⟨eq, len, tail⟩
        refine ⟨len, ?_⟩
        rintro (_|i) a h
        · cases h; exact ⟨y, eq, rfl⟩
        · exact tail i a h
      · rintro ⟨len, all⟩
        obtain ⟨_, e, hit⟩ := all 0 x rfl
        cases hit
        exact ⟨e, len, fun i a => all (i+1) a⟩

variable {c : Catalog} {n i j k a b : Nat} {ts ds : List Nat} {qs : List (Nat × Nat)}

-- Specialization retains one evidence argument per symbolic occurrence.
theorem expected_iff :
    expected c n ts qs = some ds ↔ ds.length = qs.length ∧
      ∀ (i cls j : Nat), qs[i]? = some (cls,j) →
        ∃ a d, ts[j]? = some a ∧ c.evidence cls a = some d ∧ ds[i]? = some (n+d) := by
  rw [expected_eq, mapped]
  simp [Option.bind_eq_some_iff]
  intro
  constructor
  · intro all i k j h
    obtain ⟨_, ⟨a, ha, slot, found, rfl⟩, out⟩ := all i k j h
    exact ⟨a, ha, slot, found, out⟩
  · intro all i k j h
    obtain ⟨a, ha, slot, found, out⟩ := all i k j h
    exact ⟨_, ⟨a, ha, slot, found, rfl⟩, out⟩

theorem expected_at (ok : expected c n ts qs = some ds)
    (demand : qs[i]? = some (k,j)) (actual : ts[j]? = some a) :
    ds[i]? = (c.evidence k a).map (n + ·) := by
  obtain ⟨a',d,h,found,put⟩ := (expected_iff.mp ok).2 i k j demand
  cases Option.some.inj (actual.symm.trans h)
  simp [put, found]

theorem expected_get {v : Nat} (ok : expected c n ts qs = some ds) :
    ds[i]? = some v ↔ ∃ k j a d, qs[i]? = some (k,j) ∧ ts[j]? = some a ∧
        c.evidence k a = some d ∧ v = n+d := by
  constructor
  · intro entry
    obtain ⟨len, all⟩ := expected_iff.mp ok
    have lt := (List.getElem?_eq_some_iff.mp entry).choose
    rw [len] at lt
    rcases eq : qs[i] with ⟨k,j⟩
    have demand := List.getElem?_eq_getElem lt
    rw [eq] at demand
    obtain ⟨a,d,ha,hd,hs⟩ := all i k j demand
    exact ⟨k,j,a,d,demand,ha,hd,Option.some.inj (entry.symm.trans hs)⟩
  · rintro ⟨k,j,a,d,demand,actual,found,rfl⟩
    rw [expected_at ok demand actual, found]
    rfl

variable {m : Nat} {e : Index.Proof} {d : Contract}

-- Reading the original head and arguments fixes the entire specialization.
theorem Call.specialized (left : Call c n e) (read : trace e = some (n+m,ts,ds)) :
    ∃ d, c.functions m = some d ∧ ts.length = d.arity ∧
      expected c n ts d.demands = some ds := by
  obtain ⟨m',ts',ds',d',read',rest⟩ := left
  have eq := Option.some.inj (read'.symm.trans read)
  simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  exact ⟨d',rest⟩

theorem call_iff (read : trace e = some (n+m,ts,ds)) (head : c.functions m = some d) :
    Call c n e ↔ ts.length = d.arity ∧ ds.length = d.demands.length ∧
      ∀ (i cls j : Nat), d.demands[i]? = some (cls,j) →
        ∃ a slot, ts[j]? = some a ∧ c.evidence cls a = some slot ∧ ds[i]? = some (n+slot) := by
  rw [← expected_iff]
  constructor
  · intro ok
    obtain ⟨d',atHead,rest⟩ := ok.specialized read
    cases Option.some.inj (atHead.symm.trans head)
    exact rest
  · exact fun h => ⟨m,ts,ds,d,read,head,h⟩

theorem Call.slot (ok : Call c n e)
    (read : trace e = some (n+m,ts,ds)) (head : c.functions m = some d)
    (demand : d.demands[i]? = some (k,j)) (actual : ts[j]? = some a) :
    ds[i]? = (c.evidence k a).map (n + ·) :=
  expected_at (expected_iff.mpr ((call_iff read head).mp ok).2) demand actual

-- The two requested positions can be distinct while their values agree.
theorem Call.coincident {i' j' : Nat} (ok : Call c n e)
    (read : trace e = some (n+m,ts,ds)) (head : c.functions m = some d)
    (q : d.demands[i]? = some (k,j)) (q' : d.demands[i']? = some (k,j'))
    (t : ts[j]? = some a) (t' : ts[j']? = some a) : ds[i]? = ds[i']? :=
  (ok.slot read head q t).trans (ok.slot read head q' t').symm

-- Neither changing the spelling of an annotation nor picking a second
-- caller with the same carriers can change the evidence vector.
theorem Call.unique {f : Index.Proof} {ds' : List Nat}
    (left : Call c n e) (right : Call c n f)
    (l : trace e = some (n+m,ts,ds)) (r : trace f = some (n+m,ts,ds')) : ds = ds' := by
  obtain ⟨d,fn,_,a⟩ := left.specialized l
  obtain ⟨_,fn',_,b⟩ := right.specialized r
  cases Option.some.inj (fn'.symm.trans fn)
  exact Option.some.inj (a.symm.trans b)

variable {first : Nat} {calls : Catalog.Calls} {providers : Catalog.Providers}

private theorem key_of_slot {key key' : Nat × Nat} {slot : Nat}
    (nd : (providers.map Prod.snd).Nodup)
    (p : providers.lookup key = some slot) (q : providers.lookup key' = some slot) :
    key = key' := by
  have member : ∀ {k}, providers.lookup k = some slot → (k,slot) ∈ providers := by
    intro k found
    obtain ⟨_,_,split,_⟩ := List.lookup_eq_some_iff.mp found
    simp [split]
  obtain ⟨i,x⟩ := List.mem_iff_getElem?.mp (member p)
  obtain ⟨j,y⟩ := List.mem_iff_getElem?.mp (member q)
  have same : i = j := by
    have hi := (List.getElem?_eq_some_iff.mp x).choose
    apply List.getElem?_inj (by simpa using hi) nd
    simp [x,y]
  subst j
  exact congrArg Prod.fst (Option.some.inj (x.symm.trans y))

theorem Catalog.evidence_inj {k' slot : Nat} (built : Catalog.make first calls providers = some c)
    (left : c.evidence k a = some slot) (right : c.evidence k' b = some slot) :
    k = k' ∧ a = b := by
  rw [(Catalog.made built).2.2] at left right
  exact Prod.mk.inj (key_of_slot (List.nodup_append.mp (Catalog.slots built)).2.1 left right)

-- The reverse direction uses uniqueness of provider slots, which
-- holds for constructed catalogs but need not hold for arbitrary maps.
theorem Call.slot_eq_iff {i' j' k' : Nat} (ok : Call c n e)
    (built : Catalog.make first calls providers = some c)
    (read : trace e = some (n+m,ts,ds)) (head : c.functions m = some d)
    (q : d.demands[i]? = some (k,j)) (q' : d.demands[i']? = some (k',j'))
    (t : ts[j]? = some a) (t' : ts[j']? = some b) :
    ds[i]? = ds[i']? ↔ k = k' ∧ a = b := by
  constructor
  · intro same
    have all := ((call_iff read head).mp ok).2.2
    obtain ⟨a',x,u,hx,put⟩ := all _ _ _ q
    obtain ⟨b',y,v,hy,put'⟩ := all _ _ _ q'
    cases Option.some.inj (t.symm.trans u)
    cases Option.some.inj (t'.symm.trans v)
    have eq := Nat.add_left_cancel (Option.some.inj (put.symm.trans (same.trans put')))
    exact Catalog.evidence_inj built hx (eq.symm ▸ hy)
  · rintro ⟨rfl,rfl⟩
    exact ok.coincident read head q q' t t'

private theorem declared (built : Catalog.make first calls providers = some c)
    (head : c.functions m = some d) : d.Valid := by
  rw [(Catalog.made built).2.1] at head
  obtain ⟨_,_,split,_⟩ := List.lookup_eq_some_iff.mp head
  exact Catalog.valid_calls built (m,d) (by simp [split])

-- Distinct occurrences with equal evidence come from two different
-- symbolic arguments instantiated with one concrete carrier.
theorem Call.repeated {i' v : Nat} (ok : Call c n e)
    (built : Catalog.make first calls providers = some c)
    (read : trace e = some (n+m,ts,ds)) (head : c.functions m = some d)
    (left : ds[i]? = some v) (right : ds[i']? = some v) (ne : i ≠ i') :
    ∃ cls j j' a slot, j ≠ j' ∧ d.demands[i]? = some (cls,j) ∧
      d.demands[i']? = some (cls,j') ∧ ts[j]? = some a ∧ ts[j']? = some a ∧
      c.evidence cls a = some slot ∧ v = n+slot := by
  have valid := expected_iff.mpr ((call_iff read head).mp ok).2
  obtain ⟨k,j,a,x,q,t,hx,vx⟩ := (expected_get valid).mp left
  obtain ⟨k',j',b,y,r,u,hy,vy⟩ := (expected_get valid).mp right
  have eq := Nat.add_left_cancel (vx.symm.trans vy)
  obtain ⟨rfl,rfl⟩ := Catalog.evidence_inj built hx (eq.symm ▸ hy)
  refine ⟨k,j,j',a,x,?_,q,r,t,u,hx,vx⟩
  intro same
  subst j'
  exact ne (List.getElem?_inj (List.getElem?_eq_some_iff.mp q).choose
    (declared built head).2.2.1 (q.trans r.symm))

-- No bare variable beyond the ordinary prefix can pose as a call.
theorem variable_iff (built : Catalog.make first calls providers = some c) :
    OK c n (.localVar i) ↔ i < n + first := by
  rw [← (Catalog.made built).1]
  constructor
  · intro ok
    cases ok with
    | atom h => exact h
    | call h =>
      obtain ⟨m,ts,ds,d,hit,found,size,_⟩ := h
      change some (i,[],[]) = some (n+m,ts,ds) at hit
      cases hit
      have pos := (declared built found).1
      simp [← size] at pos
  · exact .atom

theorem call_of_evidence {q : Kernel.Grade} {t : Index.Ty}
    (built : Catalog.make first calls providers = some c)
    (outside : n + first ≤ i)
    (ok : OK c n (.app q t e (.localVar i))) : Call c n (.app q t e (.localVar i)) := by
  cases ok with
  | call h => exact h
  | app _ x => exact False.elim (Nat.not_lt_of_ge outside ((variable_iff built).mp x))

-- A registered dictionary cannot be supplied as an ordinary operand.
theorem registered_iff {slot : Nat} {q : Kernel.Grade} {t : Index.Ty}
    (built : Catalog.make first calls providers = some c)
    (registered : c.evidence k a = some slot) :
    check c n (.app q t e (.localVar (n+slot))) = true ↔
      Call c n (.app q t e (.localVar (n+slot))) := by
  rw [check_iff]
  rw [(Catalog.made built).2.2] at registered
  obtain ⟨_,_,split,_⟩ := List.lookup_eq_some_iff.mp registered
  have lower : first ≤ slot := Catalog.lower built _ (by simp [split])
  exact ⟨call_of_evidence built (Nat.add_le_add_left lower n), .call⟩

#print axioms call_iff
#print axioms Call.unique
#print axioms Call.slot_eq_iff
#print axioms Call.repeated
#print axioms registered_iff

end No.ClassDispatch
