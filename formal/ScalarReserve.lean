import MaskedWire

/- One distinguished reserve root carries a scalar fixed by the prior
   input. The other source of randomness is a full independent field
   value at every reserve root, including the distinguished one. -/
namespace No.ScalarReserve
open PaddingMask
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] (s : Schedule F)

def seed (b : F) (k : Column → F) : s.Coins :=
  fun i => if i.2.val = b then k i.1 else 0

def noise (d : s.Coins) (j : Column) (x : F) :=
  Opening.interpolate s.n (s.noise d j) s.roots x

theorem noise_add (d d' : s.Coins) (j : Column) (x : F) :
    noise s (fun i => d i + d' i) j x = noise s d j x + noise s d' j x := by
  unfold noise
  rw [← Schedule.additive]
  have same : s.noise (fun i => d i + d' i) j = fun a => s.noise d j a + s.noise d' j a := by
    funext a
    unfold Schedule.noise
    split <;> grind
  rw [same]

theorem noise_degree (d : s.Coins) (j : Column) :
    Polynomial.Degree (s.n-1) (noise s d j) := Opening.degree ..

theorem on_roots (valid : s.Valid) (d : s.Coins) (j : Column)
    (x : F) (hit : x ∈ s.roots) : noise s d j x = s.noise d j x :=
  (Opening.hits (s.noise d j) valid.domain.invertible valid.domain.distinct
    valid.domain.roots x (valid.domain.roots x hit)).1 hit

theorem vanishes (valid : s.Valid) (d : s.Coins) (j : Column) (x : F)
    (hit : x ∈ s.active ++ s.alignment) : noise s d j x = 0 := by
  have sep := List.nodup_append.mp valid.domain.distinct
  have inner := List.nodup_append.mp sep.1
  have away : x ∉ s.reserve := by
    intro bad
    rcases List.mem_append.mp hit with l | r
    · exact inner.2.2 _ l _ bad rfl
    · exact sep.2.2 _ (List.mem_append_right _ bad) _ r rfl
  rw [on_roots s valid d j x (by simp only [Schedule.roots,List.mem_append] at hit ⊢; grind)]
  exact dif_neg away

private theorem single (n : Nat) (b t x : F) (xs : List F) (sep : xs.Nodup) :
    Opening.barycentric n (fun a => if a = b then t else 0) xs x =
      if b ∈ xs then Wiring.weight n x b * t else 0 := by
  induction xs with
  | nil => simp [Opening.barycentric]
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp sep
    rw [Opening.barycentric,ih rest]
    simp only [List.mem_cons,Wiring.weight]
    split <;> split <;> split <;> grind

theorem seed_eq (valid : s.Valid) (b : F) (hit : b ∈ s.reserve)
    (k : Column → F) (j : Column) (x : F) (away : x^s.n ≠ 1) :
    noise s (seed s b k) j x = Wiring.weight s.n x b * k j := by
  have same : s.noise (seed s b k) j = fun a => if a = b then k j else 0 := by
    funext a
    unfold Schedule.noise seed
    split <;> split <;> grind
  rw [noise,same,← Opening.eval _ _ valid.domain.roots away,single _ _ _ _ _ valid.domain.distinct,
    if_pos (by simp [Schedule.roots,hit])]

theorem weight_ne (valid : s.Valid) (b : F) (hit : b ∈ s.reserve)
    (u : F) (away : u^s.n ≠ 1) : Wiring.weight s.n u b ≠ 0 := by
  have root := valid.domain.roots b (by simp [Schedule.roots,hit])
  have diff : u ≠ b := fun eq => away (eq.symm ▸ root)
  have nz : b ≠ 0 := by
    have pos : 2 ≤ s.n := Nat.le_max_left ..
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.n ≠ 0)
    rw [eq,Lean.Grind.Semiring.pow_succ] at root
    grind
  have sum := valid.domain.invertible
  unfold Wiring.weight
  grind

def total (b : F) (k : Column → F) (d : s.Coins) : s.Coins :=
  fun i => seed s b k i + d i

def wires (data : Schedule.Data F) (b : F) (k : Column → F) (d : s.Coins) :=
  s.extend data (total s b k d)

def coord (a : Air.Row F) : Column → F
  | .x => a.x
  | .y => a.y
  | .z => a.z

def subtract (a : Air.Row F) (ds : Column → F) : Air.Row F :=
  ⟨a.x - ds .x,a.y - ds .y,a.z - ds .z,a.add,a.mul⟩

def base (data : Schedule.Data F) (j : Column) :=
  Opening.interpolate s.n (s.activeData data j) s.roots

theorem cell (data : Schedule.Data F) (coins : s.Coins) (j : Column) (x : F) :
    coord (s.extend data coins x) j = base s data j x + noise s coins j x := by
  unfold base noise
  rw [← Schedule.additive]
  cases j <;> rfl

theorem cell_eq (valid : s.Valid) (data : Schedule.Data F) (b : F) (hit : b ∈ s.reserve)
    (k : Column → F) (d : s.Coins) (j : Column) (x : F) (away : x^s.n ≠ 1) :
    coord (wires s data b k d x) j =
      base s data j x + Wiring.weight s.n x b * k j + noise s d j x := by
  unfold wires total
  rw [cell,noise_add,seed_eq s valid b hit k j x away]
  grind

theorem difference (data : Schedule.Data F) (b : F) (k : Column → F) (d : s.Coins) (u : F) :
    subtract (wires s data b k d u) (fun j => noise s d j u) =
      s.extend data (seed s b k) u := by
  have eq (j : Column) : coord (wires s data b k d u) j - noise s d j u =
      coord (s.extend data (seed s b k) u) j := by
    unfold wires total
    rw [cell,cell,noise_add]
    grind
  have ext (a b : Air.Row F) (hx : a.x=b.x) (hy : a.y=b.y) (hz : a.z=b.z)
      (ha : a.add=b.add) (hm : a.mul=b.mul) : a=b := by cases a; cases b; grind
  exact ext _ _ (eq .x) (eq .y) (eq .z) rfl rfl

-- The value after subtraction gives exactly the old five claims for
-- a single occupied reserve coordinate. The actual D is unrestricted.
theorem claims {p : Rows} {q : Nat} (e : Air.Encoding F q)
    (valid : s.Valid) (order : s.active.map s.selectors = MaskedWire.selectors p)
    (r : Rows.Witness p) :
    ∃ data : Schedule.Data F, ∀ (b : F) (k : Column → F) (d : s.Coins) (u : F), u^s.n ≠ 1 →
      Rows.claims e.cast p s.n s.active u (MaskedWire.respond s r e.cast (seed s b k) u) =
        (fun j => Extraction.column (fun x => subtract (wires s data b k d x) (fun a => noise s d a x)) j u) := by
  obtain ⟨data,bridge⟩ := MaskedWire.bridge s valid order r e
  refine ⟨data,?_⟩
  intro b k d u away
  simp only [difference]
  exact funext ((bridge _).2.2.2 u away)

#print axioms seed_eq
#print axioms weight_ne
#print axioms vanishes
#print axioms cell_eq
#print axioms difference
#print axioms claims
end No.ScalarReserve
