import ChoiceInvariant

namespace No.ChoiceRelation.Propagation
set_option autoImplicit false
open Std (TreeMap)

variable {ns : List Nat} {ts : List Observation} {a b : Endpoint}

-- The inverse built by classify can only return positions that
-- actually occur in the label list, even before the uniqueness test.
private theorem inverse (xs : List Nat) :
    let inv := xs.zipIdx.foldl (fun (m : TreeMap Nat Nat) p => m.insert p.1 p.2) ∅
    ∀ k i : Nat, inv[k]? = some i → xs[i]? = some k := by
  dsimp
  refine List.foldlRecOn (motive := fun m : TreeMap Nat Nat =>
      ∀ k i : Nat, m[k]? = some i → xs[i]? = some k) _ _ ?_ ?_
  · simp
  intro m ih p hp k i hi
  simp only [TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hi
  split at hi
  · rename_i eq
    cases eq
    cases hi
    exact List.mem_zipIdx_iff_getElem?.mp hp
  · exact ih k i hi

private theorem from_unique {xs : List Nat} {m : TreeMap Nat Nat} {back}
    (ok : classify xs = some (.unique m back)) :
    ∀ k i : Nat, m[k]? = some i → xs[i]? = some k := by
  cases hc : xs.head? with
  | none => simp [classify,hc] at ok
  | some c =>
    simp [classify,hc] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
      exact inverse xs
    · contradiction

variable {g : Graph ns ts} {e d : Arc ns ts} {i : Nat}

private theorem mem_post :
    e ∈ (post g d)[i]?.getD [] ↔ (i = d.src ∧ e = d) ∨ e ∈ g[i]?.getD [] := by
  simp only [post, TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
  split
  · subst i
    simp
  · rename_i ne
    simp [Ne.symm ne]

private theorem restrict {f : Assignment} (h : Closed (post g d) f) : Closed g f :=
  fun i j pick e he => h i j pick e (mem_post.mpr (.inr he))

private def Safe (e : Arc ns ts) :=
  ∀ j n k, ns[e.src]? = some n → j < n →
    e.next j = some k → ∃ m, ns[e.dst]? = some m ∧ k < m

private def Good (g : Graph ns ts) :=
  ∀ i : Nat, ∀ e ∈ g[i]?.getD [],
    e.src = i ∧ (∃ d ∈ g[e.dst]?.getD [], d.dst = i) ∧ Safe e

private theorem add_pin (ok : Good g) (self : e.src = e.dst) (safe : Safe e) :
    Good (post g e) := by
  intro i a ha
  rcases mem_post.mp ha with ⟨rfl,rfl⟩|old
  · exact ⟨rfl,⟨_,mem_post.mpr (.inl ⟨self.symm,rfl⟩),self.symm⟩,safe⟩
  obtain ⟨src,⟨b,hb,dst⟩,sa⟩ := ok i a old
  exact ⟨src,⟨b,mem_post.mpr (.inr hb),dst⟩,sa⟩

private theorem add_pair (ok : Good g) (hl : e.src = d.dst) (hr : d.src = e.dst)
    (se : Safe e) (sd : Safe d) : Good (post (post g e) d) := by
  intro i a ha
  rw [mem_post,mem_post] at ha
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|old
  · exact ⟨rfl,⟨_,mem_post.mpr (.inr (mem_post.mpr (.inl ⟨hl.symm,rfl⟩))),hr.symm⟩,sd⟩
  · exact ⟨rfl,⟨_,mem_post.mpr (.inl ⟨hr.symm,rfl⟩),hl.symm⟩,se⟩
  obtain ⟨src,⟨b,hb,dst⟩,sa⟩ := ok i a old
  exact ⟨src,⟨b,mem_post.mpr (.inr (mem_post.mpr (.inr hb))),dst⟩,sa⟩

-- Posting one observation preserves all old obligations. A complete
-- assignment closed under the enlarged graph also passes the new test.
private def Extends (g h : Graph ns ts) (a b : Endpoint) :=
  Good h ∧ (∀ f, Closed h f → Closed g f) ∧
  ∀ js : List Nat, ChoiceTape.Within ns js → Closed h (fun i => js[i]?) →
    ∃ k, a.lookup js = some k ∧ b.lookup js = some k

private theorem Extends.symm {h : Graph ns ts} (ok : Extends g h a b) : Extends g h b a := by
  refine ⟨ok.1,ok.2.1,?_⟩
  intro js picked closed
  obtain ⟨k,x,y⟩ := ok.2.2 js picked closed
  exact ⟨k,y,x⟩

private theorem pinned (ok : Good g) (fa : a.Fits ns) (fb : b.Fits ns)
    (eq : EqualAt ns ts a b) (c : Nat) (same : ∀ x ∈ a.labels, x = c) :
    Extends g (post g (pin eq c same)) a b := by
  refine ⟨add_pin ok rfl ?_,fun _ h => restrict h,?_⟩
  · intro j n k atRow lt hit
    simp [pin] at hit
    exact ⟨n,atRow,hit.2 ▸ lt⟩
  intro js picked closed
  obtain ⟨i,hi,ai⟩ := options picked fa
  obtain ⟨j,_,bj⟩ := options picked fb
  obtain ⟨k,hit,_⟩ := closed b.row j bj (pin eq c same) (mem_post.mpr (.inl ⟨rfl,rfl⟩))
  have val := List.getElem?_eq_getElem (List.mem_range.mp hi)
  rw [same _ (List.mem_of_getElem? val)] at val
  simp [pin] at hit
  exact ⟨c,by simp [Endpoint.lookup,ai,val],by simp [Endpoint.lookup,bj,hit.1]⟩

private theorem linked {m : TreeMap Nat Nat} {back} (eq : EqualAt ns ts a b)
    (ok : classify b.labels = some (.unique m back)) {j k : Nat}
    (hit : (link eq m back).next j = some k) :
    ∃ x, a.labels[j]? = some x ∧ b.labels[k]? = some x := by
  simp [link,Option.bind_eq_some_iff] at hit
  obtain ⟨x,found,i⟩ := hit
  exact ⟨x,found,from_unique ok _ _ i⟩

private theorem safe_link (fb : b.Fits ns) (eq : EqualAt ns ts a b)
    {m : TreeMap Nat Nat} {back} (ok : classify b.labels = some (.unique m back)) :
    Safe (link eq m back) := by
  intro j _ k _ _ hit
  obtain ⟨_,_,hb⟩ := linked eq ok hit
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hb
  exact ⟨_,fb,lt⟩

private theorem paired (ok : Good g) (fa : a.Fits ns) (fb : b.Fits ns)
    (eq : EqualAt ns ts a b) {u v : TreeMap Nat Nat} {hu hv}
    (l : classify a.labels = some (.unique u hu)) (r : classify b.labels = some (.unique v hv)) :
    Extends g (post (post g (link eq v hv)) (link eq.symm u hu)) a b := by
  refine ⟨add_pair ok rfl rfl (safe_link fb eq r) (safe_link fa eq.symm l),
    fun _ h => restrict (restrict h),?_⟩
  intro js picked closed
  obtain ⟨j,_,pick⟩ := options picked fa
  obtain ⟨k,hit,other⟩ := closed a.row j pick (link eq v hv)
    (mem_post.mpr (.inr (mem_post.mpr (.inl ⟨rfl,rfl⟩))))
  obtain ⟨x,left,right⟩ := linked eq r hit
  change js[b.row]? = some k at other
  exact ⟨x,by simp [Endpoint.lookup,pick,left],by simp [Endpoint.lookup,other,right]⟩

private theorem folded {step : Graph ns ts → {t // t ∈ ts} → Option (Graph ns ts)}
    {xs : List {t // t ∈ ts}} {h : Graph ns ts}
    (hit : xs.foldlM step g = some h) (start : Good g)
    (one : ∀ g t h, Good g → step g t = some h → Extends g h t.val.left t.val.right) :
    Good h ∧ ∀ js : List Nat, ChoiceTape.Within ns js → Closed h (fun i => js[i]?) →
      Closed g (fun i => js[i]?) ∧ ∀ t ∈ xs, t.val.Agrees js := by
  induction xs generalizing g with
  | nil =>
    cases hit
    exact ⟨start,fun _ _ c => ⟨c,by simp⟩⟩
  | cons t xs ih =>
    rw [List.foldlM_cons] at hit
    cases added : step g t with
    | none => simp [added] at hit
    | some next =>
      have ext := one g t next start added
      have rest := ih (g:=next) (by simpa [added] using hit) ext.1
      refine ⟨rest.1,?_⟩
      intro js picked closed
      obtain ⟨here,tail⟩ := rest.2 js picked closed
      exact ⟨ext.2.1 _ here,List.forall_mem_cons.mpr ⟨ext.2.2 js picked here,tail⟩⟩

theorem graph_ok (ok : WellFormed ns ts) (hit : graph ns ts = some g) : GraphOK g := by
  unfold graph at hit
  have facts := folded hit (by simp [Good]) (by
    intro prev t next valid added
    obtain ⟨fa,fb⟩ := ok.2 t.val t.property
    dsimp at added
    split at added
    · cases added
      exact pinned valid fa fb _ _ _
    · cases added
      exact (pinned valid fb fa _ _ _).symm
    · cases added
      apply paired valid fa fb <;> assumption
    · contradiction)
  refine ⟨fun i e he => (facts.1 i e he).1,fun i e he => (facts.1 i e he).2.1,
    ?_,fun js picked closed => ⟨picked,?_⟩⟩
  · intro i e he
    obtain ⟨rfl,_,safe⟩ := facts.1 i e he
    exact safe
  intro t ht
  exact (facts.2 js picked closed).2 ⟨t,ht⟩ (List.mem_attach ..)

#print axioms graph_ok
end No.ChoiceRelation.Propagation
