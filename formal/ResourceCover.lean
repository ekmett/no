import PermutationCover

/- Column 0 is the header. Only 1 through primary must be covered.
   Any column, including one outside that range, can be used at most once. -/
namespace No.DynamicReplay.Cover
open Tally

structure Incidence where
  rows : List Row
  primary : Nat
  columns : Row → List Nat

structure Covers (m : Incidence) (rs : List Row) : Prop where
  selected : rs ⊆ m.rows
  required : Once rs 1 m.primary m.columns
  distinct : rs.Nodup
  exclusive : ∀ r ∈ rs, ∀ q ∈ rs, ∀ c ∈ m.columns r, c ∈ m.columns q → r = q

variable {s : Store} {m : Incidence} {rs : List Row}

def Incidence.accept (m : Incidence) (rs : List Row) :=
  rs.all m.rows.contains &&
    ((List.range m.primary).all fun j => rs.countP (fun r => (m.columns r).contains (1+j)) == 1) &&
    decide rs.Nodup &&
    rs.all fun r => rs.all fun q =>
      r == q || (m.columns r).all fun c => decide (c ∉ m.columns q)

theorem Incidence.accept_iff : m.accept rs ↔ Covers m rs := by
  simp only [Incidence.accept,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    List.mem_range,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨⟨⟨sel,one⟩,distinct⟩,disj⟩
    exact ⟨sel,one,distinct,fun r hr q hq c hit also =>
      (disj r hr q hq).resolve_right (fun f => f c hit also)⟩
  · intro hit
    refine ⟨⟨⟨hit.selected,hit.required⟩,hit.distinct⟩,?_⟩
    intro r hr q hq
    by_cases ne : r = q
    · exact .inl ne
    · exact .inr fun c a b => ne (hit.exclusive r hr q hq c a b)

def Store.incidence (s : Store) : Incidence := ⟨s.rows,s.width,s.columns⟩

theorem pure_iff (ok : Ready s) : Covers s.incidence rs ↔ Exact s rs := by
  refine ⟨fun hit => ⟨hit.selected,hit.required⟩,fun hit => ?_⟩
  have one := ((exact_iff ok).mp hit).2.1.nodup_iff.mpr ok.once
  refine ⟨hit.1,hit.2,List.Pairwise.of_map Prod.fst (fun _ _ ne eq => ne (congrArg _ eq)) one,?_⟩
  intro r hr q hq c a b
  obtain ⟨lo,hi⟩ := (layout ok (hit.1 hr)).2 c a
  have count := hit.2 (c-1) (by omega)
  rw [List.countP_eq_length_filter,show 1 + (c-1) = c by omega] at count
  obtain ⟨z,eq⟩ := List.length_eq_one_iff.mp count
  have same (x : Row) (hx : x ∈ rs) (hc : c ∈ s.columns x) : x = z := by
    have mem : x ∈ rs.filter (fun a => (s.columns a).contains c) :=
      List.mem_filter.mpr ⟨hx,List.contains_iff_mem.mpr hc⟩
    rw [eq] at mem
    exact List.mem_singleton.mp mem
  exact (same r hr a).trans (same q hq b).symm

-- Every free resource member must have a permutation wire column.
-- Repetition across resources is allowed. Within one resource repeated
-- roots or repeated pins already violate unit capacity.
structure Resource where
  free : List Nat
  pins : List Nat

structure Projection where
  store : Store
  domains : Nat → BitVec 64
  sides : List Resource

namespace Projection
variable {p : Projection} {g : Resource} {i x : Nat}

structure Valid (p : Projection) : Prop where
  ready : Ready p.store
  sides : ∀ g ∈ p.sides, g.free ⊆ p.store.wires ∧ g.free.Nodup ∧ g.pins.Nodup

def Satisfies (p : Projection) (v : Values) :=
  Solves p.store.groups v ∧ ∀ g ∈ p.sides, (g.pins ++ g.free.map v).Nodup

def Fits (p : Projection) (v : Values) :=
  p.Satisfies v ∧ ∀ i ∈ p.store.wires, v i ∈ Distinct.values (p.domains i)

-- Intersect all incident permutation holes and the unary mask,
-- then remove every occupied resource date before counting support.
def mask (p : Projection) (i : Nat) :=
  p.sides.foldr (fun g bits => if i ∈ g.free then bits &&& ~~~(pack 64 g.pins) else bits)
    (allowed p.store.groups i &&& p.domains i)

def rows (p : Projection) :=
  p.store.wires.flatMap fun i => (Distinct.values (p.mask i)).map (i,·)

private theorem available (bound : x ∈ Distinct.slots) :
    has (p.mask i) x ↔ has (allowed p.store.groups i) x ∧ has (p.domains i) x ∧
      ∀ g ∈ p.sides, i ∈ g.free → x ∉ g.pins := by
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp bound
  obtain ⟨s,d,gs⟩ := p
  simp only [mask]
  induction gs with
  | nil => simp [has]
  | cons g gs ih =>
    have bit := has_pack (w:=64) lo (by omega) g.pins
    by_cases active : i ∈ g.free
    · simp only [List.foldr_cons,if_pos active,has,BitVec.getLsbD_and,
        BitVec.getLsbD_not,decide_eq_true (show x-1 < 64 by omega),Bool.and_eq_true,
        List.forall_mem_cons] at *
      simp [bit,active]
      grind
    · simpa [active] using ih

theorem row_iff :
    (i,x) ∈ p.rows ↔ (i,x) ∈ p.store.rows ∧ x ∈ Distinct.values (p.domains i) ∧
      ∀ g ∈ p.sides, i ∈ g.free → x ∉ g.pins := by
  simp [rows,Store.rows,Distinct.values]
  grind [available]

-- Distinct.push_shared identifies the complement of pending with
-- the union of the intersections accumulated by the Rust loop.
def shared (p : Projection) (g : Resource) :=
  Distinct.values (~~~(Distinct.tally p.mask g.free).pending)

theorem shared_iff (bound : x ∈ Distinct.slots) :
    x ∈ p.shared g ↔ 2 ≤ (hits (fun i => Distinct.values (p.mask i)) g.free x).length := by
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp bound
  have pack_eq (bits : BitVec 64) : pack 64 (Distinct.values bits) = bits := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h := has_pack (w:=64) (v:=j+1) (by omega) hj (Distinct.values bits)
    simpa [Distinct.values,Distinct.slots,List.mem_range'_1,has,hj,show j+1 < 65 by omega] using h
  have pending := (Distinct.tally_ok (fun i => Distinct.values (p.mask i)) g.free x lo
    (by omega)).2
  simp only [pack_eq,bound,true_and] at pending
  simp only [shared,Distinct.values,List.mem_filter,bound,true_and,has,
    BitVec.getLsbD_not,decide_eq_true (show x-1 < 64 by omega)] at *
  grind

def uses (p : Projection) (g : Resource) (r : Row) :=
  g.free.contains r.1 && (p.shared g).contains r.2

def extra (p : Projection) (base : Nat) : List Resource → Row → List Nat
  | [] => fun _ => []
  | g :: gs => block base (p.shared g) (p.uses g) Prod.snd
      (p.extra (base + (p.shared g).length) gs)

def incidence (p : Projection) : Incidence :=
  ⟨p.rows,p.store.width,fun r =>
    p.store.columns r ++ p.extra (p.store.width + 1) p.sides r⟩

private theorem after (base : Nat) (gs : List Resource) (r : Row) :
    ∀ c ∈ p.extra base gs r, base ≤ c := by
  induction gs generalizing base with
  | nil => simp [extra]
  | cons g gs ih =>
    intro c h
    have later := ih (base + (p.shared g).length) c
    simp only [extra,block] at h
    split at h <;> grind

def width (p : Projection) := p.store.width + (p.sides.map (fun g => (p.shared g).length)).sum

-- Optional blocks occupy disjoint intervals above all primaries.
theorem layout (ok : p.Valid) {r : Row} (row : r ∈ p.rows) :
    (p.incidence.columns r).Nodup ∧ ∀ c ∈ p.incidence.columns r, 1 ≤ c ∧ c ≤ p.width := by
  have bounds (base : Nat) (gs : List Resource) :
      (p.extra base gs r).Nodup ∧
        ∀ c ∈ p.extra base gs r, c < base + (gs.map (fun g => (p.shared g).length)).sum := by
    induction gs generalizing base with
    | nil => simp [extra]
    | cons g gs ih =>
      specialize ih (base + (p.shared g).length)
      rw [List.map_cons,List.sum_cons,← Nat.add_assoc,extra,block]
      split
      · rename_i hit
        have key := ranked (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hit).2)
        rw [List.nodup_cons,List.forall_mem_cons]
        exact ⟨⟨fun h => by have := after _ _ _ _ h; omega,ih.1⟩,by omega,ih.2⟩
      · exact ih
  obtain ⟨head,range⟩ := Cover.layout ok.ready (row_iff.mp row).1
  obtain ⟨tail,last⟩ := bounds (p.store.width+1) p.sides
  simp only [incidence,width,List.nodup_append,List.forall_mem_append]
  refine ⟨⟨head,tail,?_⟩,?_,?_⟩
  · intro c a d b
    have := range c a
    have := after _ _ _ _ b
    omega
  · intro c h
    have := range c h
    omega
  · intro c h
    have := last c h
    have := after _ _ _ _ h
    omega

private theorem overlap (base : Nat) (gs : List Resource) (r q : Row) :
    (∃ c ∈ p.extra base gs r, c ∈ p.extra base gs q) ↔
      r.2 = q.2 ∧ ∃ g ∈ gs, p.uses g r ∧ p.uses g q := by
  induction gs generalizing base with
  | nil => simp [extra]
  | cons g gs ih =>
    let next := base + (p.shared g).length
    have apart {a : Row} (chosen : p.uses g a) (b : Row) :
        base + rank (p.shared g) a.2 ∉ p.extra next gs b := by
      have bound := ranked (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp chosen).2)
      intro hit
      have := after next gs b _ hit
      unfold next at this
      omega
    specialize ih next
    have same (hr : p.uses g r) (hq : p.uses g q) :=
      same_rank (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hr).2)
        (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hq).2)
    have a := fun hr => apart (a:=r) hr q
    have b := fun hq => apart (a:=q) hq r
    unfold next at *
    rw [extra]
    by_cases hr : p.uses g r <;> by_cases hq : p.uses g q <;>
      simp only [block,hr,hq,↓reduceIte,List.mem_cons] <;> grind

private theorem asPrimary {r : Row} {c : Nat} (bound : c ≤ p.store.width) :
    c ∈ p.incidence.columns r ↔ c ∈ p.store.columns r := by
  simp only [incidence,List.mem_append]
  exact or_iff_left_of_imp (fun h => by have := after _ _ _ _ h; omega)

private theorem split (ok : p.Valid) :
    Covers p.incidence rs ↔ Exact p.store rs ∧ rs ⊆ p.rows ∧
      ∀ r ∈ rs, ∀ q ∈ rs, ∀ g ∈ p.sides, p.uses g r → p.uses g q → r.2 = q.2 → r = q := by
  have once :
      Once rs 1 p.store.width p.incidence.columns ↔ Once rs 1 p.store.width p.store.columns := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro bound
    have eq : rs.countP (fun r => (p.incidence.columns r).contains (1+j)) =
        rs.countP (fun r => (p.store.columns r).contains (1+j)) := by
      apply List.countP_congr
      intro r _
      simpa using asPrimary (p:=p) (r:=r) (c:=1+j) (by omega)
    rw [eq]
  constructor
  · intro hit
    refine ⟨⟨fun _ hr => (row_iff.mp (hit.selected hr)).1,once.mp hit.required⟩,
      hit.selected,?_⟩
    intro r hr q hq g mem a b eq
    obtain ⟨c,x,y⟩ := (overlap (p:=p) (p.store.width+1) p.sides r q).mpr ⟨eq,g,mem,a,b⟩
    exact hit.exclusive r hr q hq c (List.mem_append_right _ x) (List.mem_append_right _ y)
  · rintro ⟨primary,rows,unique⟩
    have old := (pure_iff ok.ready).mpr primary
    refine ⟨rows,once.mpr primary.2,old.distinct,?_⟩
    intro r hr q hq c a b
    by_cases low : c ≤ p.store.width
    · exact old.exclusive r hr q hq c ((asPrimary low).mp a)
        ((asPrimary low).mp b)
    have tail {r : Row} (h : r ∈ rs) (uses : c ∈ p.incidence.columns r) :
        c ∈ p.extra (p.store.width+1) p.sides r :=
      (List.mem_append.mp uses).resolve_left (fun h' => low ((Cover.layout ok.ready (primary.1 h)).2 c h').2)
    obtain ⟨eq,g,hg,x,y⟩ := (overlap _ _ _ _).mp ⟨c,tail hr a,tail hq b⟩
    exact unique r hr q hq g hg x y eq

-- A value omitted from the secondary block cannot cause a collision
-- between two admissible rows. Count supports after every intersection.
private theorem contested {i j : Nat} (left : i ∈ g.free) (right : j ∈ g.free) (ne : i ≠ j)
    (a : (i,x) ∈ p.rows) (b : (j,x) ∈ p.rows) : x ∈ p.shared g := by
  have candidate (k) (hit : (k,x) ∈ p.rows) : x ∈ Distinct.values (p.mask k) := by
    simp [rows] at hit
    exact hit.2
  apply (shared_iff (List.mem_filter.mp (candidate i a)).1).mpr
  let seen := hits (fun k => Distinct.values (p.mask k)) g.free x
  have hi : i ∈ seen := by simp [seen,hits,left,candidate i a]
  have hj : j ∈ seen := by simp [seen,hits,right,candidate j b]
  have pos := List.length_pos_of_mem hi
  have diff : seen.length ≠ 1 := by
    intro one
    obtain ⟨k,eq⟩ := List.length_eq_one_iff.mp one
    simp [eq] at hi hj
    exact ne (hi.trans hj.symm)
  change 2 ≤ seen.length
  omega

theorem project_iff (ok : p.Valid) (v : Values) :
    Covers p.incidence (p.store.project v) ↔ p.Fits v := by
  have mem (i) (hi : i ∈ p.store.wires) : (i,v i) ∈ p.store.project v :=
    List.mem_map.mpr ⟨i,hi,rfl⟩
  rw [split ok]
  constructor
  · rintro ⟨primary,rows,unique⟩
    refine ⟨⟨(Cover.project_iff ok.ready v).mp primary,?_⟩,fun i h =>
      (row_iff.mp (rows (mem i h))).2.1⟩
    intro g hg
    obtain ⟨sub,one,pins⟩ := ok.sides g hg
    rw [List.nodup_append]
    refine ⟨pins,List.pairwise_map.mpr (one.imp_of_mem ?_),?_⟩
    · intro i j a b ne eq
      have hi := mem i (sub a)
      have hj := mem j (sub b)
      have same : (j,v i) ∈ p.rows := eq.symm ▸ rows hj
      have shared := contested a b ne (rows hi) same
      have touch : p.uses g (i,v i) := by simp [uses,a,shared]
      have other : p.uses g (j,v j) := by simp [uses,b,← eq,shared]
      exact ne (congrArg Prod.fst (unique _ hi _ hj g hg touch other eq))
    · intro x pin y hy eq
      obtain ⟨i,h,rfl⟩ := List.mem_map.mp hy
      exact (row_iff.mp (rows (mem i (sub h)))).2.2 g hg h (eq ▸ pin)
  · rintro ⟨⟨solved,different⟩,allowed⟩
    have primary := (Cover.project_iff ok.ready v).mpr solved
    refine ⟨primary,?_,?_⟩
    · intro r hit
      obtain ⟨i,h,rfl⟩ := List.mem_map.mp hit
      apply row_iff.mpr
      refine ⟨primary.1 (mem i h),allowed i h,?_⟩
      intro g hg hi pin
      exact (List.nodup_append.mp (different g hg)).2.2 _ pin _ (List.mem_map_of_mem hi) rfl
    · intro r hr q hq g hg a b eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
      have pair : g.free.Pairwise (fun x y => v x ≠ v y) :=
        List.pairwise_map.mp (List.nodup_append.mp (different g hg)).2.1
      have inj := List.Pairwise.forall_of_forall_of_flip (R:=fun x y => v x = v y → x = y)
        (fun _ (_ : _ ∈ g.free) _ => rfl)
        (pair.imp fun ne same => (ne same).elim)
        (pair.imp fun ne same => (ne same.symm).elim)
      have ij : i = j := inj (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp a).1)
        (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp b).1) eq
      rw [ij]

-- Positive proposals recover exactly the represented conditions.
-- Other guards sharing a wire must still be checked on this assignment.
theorem replay_ok (ok : p.Valid) (hit : Covers p.incidence rs) (prior : Values) :
    p.Fits (replay rs prior) ∧ rs.Perm (p.store.project (replay rs prior)) ∧
      ∀ i ∉ p.store.wires, replay rs prior i = prior i := by
  obtain ⟨_,order,outside⟩ := Cover.replay_ok ok.ready ((split ok).mp hit).1 prior
  refine ⟨(project_iff ok _).mp ?_,order,outside⟩
  refine ⟨fun _ h => hit.selected (order.symm.subset h),?_,order.nodup_iff.mp hit.distinct,
    fun r hr q hq => hit.exclusive r (order.symm.subset hr) q (order.symm.subset hq)⟩
  intro j hj
  exact (order.countP_eq _).symm.trans (hit.required j hj)

-- Refutation needs only necessity of the domain intersections, even
-- when the omitted residuals share wires with the projection.
theorem reject (ready : Ready p.store) (inside : ∀ g ∈ p.sides, g.free ⊆ p.store.wires)
    (absent : ¬∃ rs, Covers p.incidence rs) (rest : Values → Prop)
    (necessary : ∀ v, p.Satisfies v → rest v →
      ∀ i ∈ p.store.wires, v i ∈ Distinct.values (p.domains i)) :
    ¬∃ v, p.Satisfies v ∧ rest v := by
  rintro ⟨v,solved,residual⟩
  have ok : p.Valid := by
    refine ⟨ready,fun g hg => ?_⟩
    obtain ⟨pins,one,_⟩ := List.nodup_append.mp (solved.2 g hg)
    exact ⟨inside g hg,List.Pairwise.of_map v (fun _ _ ne eq => ne (congrArg _ eq)) one,pins⟩
  exact absent ⟨_,(project_iff ok _).mpr ⟨solved,necessary v solved residual⟩⟩

#print axioms row_iff
#print axioms layout
#print axioms shared_iff
#print axioms project_iff
#print axioms replay_ok
#print axioms reject
end Projection
#print axioms pure_iff
#print axioms Incidence.accept_iff
end No.DynamicReplay.Cover
