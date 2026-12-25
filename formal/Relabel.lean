import ExactSweep

/- Structural certificates for a hidden-destination permutation.
   Full values and commitments change physical order. Keep the supplied
   compact words unchanged. Arithmetic rows are compared in one field. -/
namespace No.Relabel
open Record Boundary
open AffineTape (Def)

def index (a : Array Nat) (i : Nat) := a[i]?.getD i

def gate (r : Nat → Nat) : Gate → Gate
  | .add x y z => .add (r x) (r y) (r z)
  | .mul x y z => .mul (r x) (r y) (r z)
  | .eq x y => .eq (r x) (r y)
  | .lt x y => .lt (r x) (r y)
  | .le x y => .le (r x) (r y)
  | .ne x y => .ne (r x) (r y)

def hidden (p : Plan) := (definitions .opening p).map AffineTape.Def.z

def valid (p q : Plan) (r s : Array Nat) : Bool :=
  let a := Std.HashSet.ofList (hidden p)
  let b := Std.HashSet.ofList (hidden q)
  decide (p.width = q.width ∧ p.slots = q.slots ∧
    q.gates = p.gates.map (gate (index r)) ∧
    residuals q = (residuals p).map (gate (index r)) ∧
    mask p.slots (definitions .opening p) = mask q.slots (definitions .opening q) ∧
    r.size = p.slots.length ∧ s.size = p.slots.length) &&
  (List.range p.slots.length).all fun i =>
    decide (index r i < p.slots.length ∧ index s (index r i) = i ∧
      (i ∉ b → i ∉ a ∧ index s i = i))

theorem valid_iff {p q : Plan} {r s : Array Nat} :
    valid p q r s = true ↔
    (p.width = q.width ∧ p.slots = q.slots ∧
      q.gates = p.gates.map (gate (index r)) ∧
      residuals q = (residuals p).map (gate (index r)) ∧
      mask p.slots (definitions .opening p) = mask q.slots (definitions .opening q) ∧
      r.size = p.slots.length ∧ s.size = p.slots.length) ∧
    ∀ i, i < p.slots.length → index r i < p.slots.length ∧
      index s (index r i) = i ∧ (i ∉ hidden q → i ∉ hidden p ∧ index s i = i) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Std.HashSet.mem_ofList,List.contains_iff_mem]

def accepted (p : Plan) (data xs : List Nat) :=
  ∃ full, reconstruct p data = some full ∧ prepare p full = some xs ∧ check p full = true

theorem reads (f g) : (gate f g).reads = g.reads.map f := by cases g <;> rfl

theorem scope {p data xs} (a : accepted p data xs) :
    ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length := by
  obtain ⟨_,_,ready,_⟩ := a
  obtain ⟨bound,_,scope⟩ := prepare_iff.mp ready
  rwa [bound.width] at scope

theorem stays {p q r s} (ok : valid p q r s = true) {i}
    (mem : i ∈ hidden p) : index s (index r i) = i ∧ index r i ∈ hidden q := by
  rw [valid_iff] at ok
  have inDomain := (List.getElem?_eq_some_iff.mp (Boundary.private_slot .opening p i mem)).choose
  obtain ⟨bound,back,_⟩ := ok.2 i inDomain
  refine ⟨back,?_⟩
  apply Classical.byContradiction
  intro miss
  obtain ⟨off,eq⟩ := (ok.2 _ bound).2.2 miss
  exact off ((eq.symm.trans back).symm ▸ mem)

def op (f : Nat → Nat) (d : Def) : Def := ⟨d.op,f d.x,f d.y,f d.z⟩

theorem select_eq {f : Nat → Nat} {slots : Array (Option Nat)} {seen next}
    (distinct : ∀ i j, f i = f j → i = j)
    (literal : ∀ i, slots[f i]? = slots[i]?)
    (prior : ∀ i, f i ∈ next ↔ i ∈ seen) (m g) :
    select m slots next (gate f g) = (select m slots seen g).map (op f) := by
  have program : candidate m slots (gate f g) = (candidate m slots g).map (op f) := by
    cases g <;> simp [gate,candidate,fixed,literal,op]
    split <;> simp [op]
  have eq (a b) : f a = f b ↔ a = b := ⟨distinct a b,congrArg f⟩
  unfold select
  rw [program]
  cases candidate m slots g with
  | none => rfl
  | some d =>
    simp [op,guard,literal,prior,eq]
    split <;> rfl

private theorem truth {f : Nat → Nat} {x y : Values} (h : ∀ i, y (f i) = x i) (g) :
    (gate f g).holds y ↔ g.holds x := by
  cases g <;> simp [gate,Gate.holds,h]

private theorem mapped {F : Type} [Lean.Grind.Field F] (cast : Nat → F)
    {f : Nat → Nat} {x y : Values} (h : ∀ i, y (f i) = x i) (gs : List Gate) :
    (gs.map (gate f)).filterMap (Air.lower (cast ∘ y)) =
      gs.filterMap (Air.lower (cast ∘ x)) := by
  rw [List.filterMap_map]
  congr 1
  funext g
  cases g <;> simp [gate,Air.lower,h,Function.comp_def]

theorem transport {p q a b data xs} (ok : valid p q a b = true)
    (yes : accepted p data xs) :
    ∃ ys, accepted q data ys ∧ (∀ i, values ys (index a i) = values xs i) ∧
      ∀ {F : Type} [Lean.Grind.Field F] (cast : Nat → F),
        q.gates.filterMap (Air.lower (cast ∘ values ys)) =
          p.gates.filterMap (Air.lower (cast ∘ values xs)) ∧
        (residuals q).filterMap (Air.lower (cast ∘ values ys)) =
          (residuals p).filterMap (Air.lower (cast ∘ values xs)) := by
  obtain ⟨⟨width,slots,renamed,resid,msk,ra,rb⟩,within⟩ := valid_iff.mp ok
  obtain ⟨full,decoded,ready,checked⟩ := yes
  obtain ⟨bind,lim⟩ := prepare_iff.mp ready
  have good : Accept p.gates (values xs) := by
    obtain ⟨zs,bind',_,test⟩ := check_iff.mp checked
    rw [← bind.unique bind'] at test; exact test
  have data_eq := (unique_payload ready checked data).mp decoded
  obtain ⟨seed,fill,agree⟩ := seed_exists .opening bind
  unfold pack at data_eq
  rw [← data_eq,msk] at fill
  let v := values xs ∘ index b
  have unchanged : AffineTape.Boundary (definitions .opening q) (values seed) v := by
    intro i miss
    have same : i ∉ hidden p ∧ index b i = i := by
      by_cases hi : i < p.slots.length
      · exact (within i hi).2.2 miss
      · constructor
        · intro h
          exact hi (List.getElem?_eq_some_iff.mp (private_slot .opening p i h)).choose
        · simp [index,show b.size ≤ i by omega]
    simpa [v,same.2] using agree i same.1
  obtain ⟨eq,⟨other,bind'⟩,payload⟩ := ExactSweep.readback fill unchanged
  let ys := (List.range q.slots.length).map v
  have linked : ∀ i, values ys (index a i) = values xs i := by
    intro i
    rw [show values ys = v from eq]
    by_cases hi : i < p.slots.length
    · simp [v,(within i hi).2.1]
    · simp [v,index,show a.size ≤ i by omega,show b.size ≤ i by omega]
  have ranges : InRange q ys := by
    constructor
    · intro y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      rw [← width]
      by_cases hi : index b i < xs.length
      · simpa [v,values,hi] using lim.1 _ (List.getElem_mem hi)
      · simp [v,values,show xs.length ≤ index b i by omega]
        exact Nat.two_pow_pos _
    · intro g hg i hi
      rw [renamed] at hg
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
      rw [reads] at hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      rw [show ys.length = p.slots.length by simp [ys,slots]]
      exact (within j (by simpa [bind.width] using lim.2 k hk j hj)).1
  have ready' := prepare_iff.mpr (And.intro bind' ranges)
  have checked' : check q other = true := by
    refine check_iff.mpr ⟨ys,bind',ranges,?_⟩
    rw [renamed]
    intro g hg
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
    exact (truth linked _).mpr (good k hk)
  refine ⟨ys,⟨other,(unique_payload ready' checked' data).mpr payload,ready',checked'⟩,linked,?_⟩
  intro F inst cast
  rw [renamed,resid]
  exact ⟨mapped cast linked _,mapped cast linked _⟩

theorem equivalent {p q a b}
    (ok : valid p q a b && valid q p b a)
    (data : List Nat) : (∃ xs, accepted p data xs) ↔ ∃ ys, accepted q data ys := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨ys,e,_⟩ := transport l h
    exact ⟨ys,e⟩
  · rintro ⟨_,h⟩
    obtain ⟨xs,e,_⟩ := transport r h
    exact ⟨xs,e⟩
#print axioms transport
#print axioms equivalent
end No.Relabel
