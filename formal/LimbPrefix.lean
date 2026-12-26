import Compare

/- Keep all input slots and all gate operands, including destinations.
   Only an unused suffix of literals can be discarded. -/
namespace No.LimbPrefix
open Record
set_option autoImplicit false

private def inputEnd : Slots → Nat → Nat → Nat
  | [], _, keep => keep
  | none :: ws, i, _ => inputEnd ws (i+1) (i+1)
  | some _ :: ws, i, keep => inputEnd ws (i+1) keep

private theorem inputEnd_spec (ws : Slots) (i keep : Nat) (le : keep ≤ i) :
    keep ≤ inputEnd ws i keep ∧
    ∀ j, ws[j]? = some none → i + j < inputEnd ws i keep := by
  induction ws generalizing i keep with
  | nil => simp [inputEnd]
  | cons w ws ih =>
    cases w with
    | none =>
      obtain ⟨bound, rest⟩ := ih (i+1) (i+1) (Nat.le_refl _)
      simp only [inputEnd]
      refine ⟨by omega, ?_⟩
      rintro (_|j) hit
      · omega
      · have := rest j hit
        omega
    | some k =>
      obtain ⟨bound, rest⟩ := ih (i+1) keep (by omega)
      refine ⟨bound, ?_⟩
      rintro (_|j) hit
      · simp at hit
      · have := rest j hit
        simp only [inputEnd]
        omega

private def upper {α : Type} (f : α → Nat) (xs : List α) (k : Nat) :=
  xs.foldl (fun a x => max a (f x)) k

private theorem upper_spec {α : Type} (f : α → Nat) (xs : List α) (k : Nat) :
    k ≤ upper f xs k ∧ ∀ x ∈ xs, f x ≤ upper f xs k := by
  induction xs generalizing k with
  | nil => simp [upper]
  | cons a xs ih =>
    obtain ⟨bound, rest⟩ := ih (max k (f a))
    refine ⟨Nat.le_trans (Nat.le_max_left ..) bound, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right ..) bound
    · exact rest x hx

def cut (r : Plan) : Nat :=
  upper (fun g : Gate => upper Nat.succ g.reads 0) r.gates (inputEnd r.slots 0 0)

def trim (r : Plan) : Plan := { r with slots := r.slots.take (cut r) }

structure Keeps (r q : Plan) : Prop where
  w : q.width = r.width
  gates : q.gates = r.gates
  suffix : ∃ ks : List Nat, r.slots = q.slots ++ ks.map some
  scope : (∀ g ∈ r.gates, ∀ j ∈ g.reads, j < r.slots.length) →
    ∀ g ∈ q.gates, ∀ j ∈ g.reads, j < q.slots.length

theorem Keeps.refl (r : Plan) : Keeps r r :=
  ⟨rfl, rfl, ⟨[], by simp⟩, id⟩

private theorem literals_only (ws : Slots) (h : none ∉ ws) :
    ∃ ks : List Nat, ws = ks.map some := by
  induction ws with
  | nil => exact ⟨[], rfl⟩
  | cons w ws ih =>
    cases w with
    | none => simp at h
    | some k =>
      obtain ⟨ks, rfl⟩ := ih (by simpa using h)
      exact ⟨k :: ks, rfl⟩

theorem trim_keeps (r : Plan) : Keeps r (trim r) := by
  have bound := upper_spec (fun g : Gate => upper Nat.succ g.reads 0)
    r.gates (inputEnd r.slots 0 0)
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have fixed : none ∉ r.slots.drop (cut r) := by
      intro h
      obtain ⟨j, hit⟩ := List.mem_iff_getElem?.mp h
      rw [List.getElem?_drop] at hit
      have lt := (inputEnd_spec r.slots 0 0 (by decide)).2 _ hit
      have : inputEnd r.slots 0 0 ≤ cut r := bound.1
      omega
    obtain ⟨ks, eq⟩ := literals_only _ fixed
    exact ⟨ks, by rw [← eq]; exact (List.take_append_drop _ _).symm⟩
  · intro locality g hg j hj
    have lt : j < cut r := Nat.le_trans ((upper_spec Nat.succ g.reads 0).2 j hj)
      (bound.2 g hg)
    simp only [trim, List.length_take]
    exact Nat.lt_min.mpr ⟨lt, locality g hg j hj⟩

namespace Keeps
variable {r q : Plan} {ins xs ys : List Nat}

theorem count (h : Keeps r q) : q.slots.count none = r.slots.count none := by
  obtain ⟨ks, eq⟩ := h.suffix
  rw [eq, List.count_append, List.count_eq_zero_of_not_mem (show none ∉ ks.map some by simp)]
  simp

theorem literals (h : Keeps r q) (lit : ∀ k, some k ∈ r.slots → k < 2^r.width) :
    ∀ k, some k ∈ q.slots → k < 2^q.width := by
  obtain ⟨ks, eq⟩ := h.suffix
  rw [h.w]
  exact fun k hk => lit k (eq.symm ▸ List.mem_append_left (ks.map some) hk)

theorem take (h : Keeps r q) (full : Binds r.slots ins xs) :
    Binds q.slots ins (xs.take q.slots.length) := by
  have len := Compare.count full
  rw [← h.count] at len
  obtain ⟨ks, eq⟩ := h.suffix
  rw [eq] at full
  simpa only [← len, List.take_length] using Compare.take_binding full

private theorem append {ks : List Nat} (eq : r.slots = q.slots ++ ks.map some)
    (short : Binds q.slots ins ys) : Binds r.slots ins (ys ++ ks) := by
  rw [eq]
  simpa using Compare.append_binding short ks []

theorem extend (h : Keeps r q) (short : Binds q.slots ins ys) :
    ∃ xs, Binds r.slots ins xs := by
  obtain ⟨ks, eq⟩ := h.suffix
  exact ⟨_, append eq short⟩

theorem reads (h : Keeps r q)
    (locality : ∀ g ∈ r.gates, ∀ j ∈ g.reads, j < r.slots.length)
    (full : Binds r.slots ins xs) (short : Binds q.slots ins ys) :
    ∀ g ∈ r.gates, ∀ j ∈ g.reads, values xs j = values ys j := by
  obtain ⟨ks, eq⟩ := h.suffix
  intro g hg j hj
  have lt : j < ys.length := by
    rw [short.width]
    exact h.scope locality g (h.gates.symm ▸ hg) j hj
  rw [full.unique (append eq short)]
  simp only [values, List.getElem?_toArray, List.getElem?_append_left lt]

theorem range (h : Keeps r q) (full : Binds r.slots ins xs) (fit : InRange r xs) :
    InRange q (xs.take q.slots.length) := by
  constructor
  · rw [h.w]
    exact fun x hx => fit.1 x (List.mem_of_mem_take hx)
  · rw [(h.take full).width]
    exact h.scope (full.width ▸ fit.2)

theorem accept (h : Keeps r q) (full : Binds r.slots ins xs) (fit : InRange r xs)
    (good : Accept r.gates (values xs)) :
    Accept q.gates (values (xs.take q.slots.length)) := by
  have agree := h.reads (full.width ▸ fit.2) full (h.take full)
  rw [h.gates]
  exact fun g hg => (congr_gate g (agree g hg)).mp (good g hg)

theorem check_iff (h : Keeps r q)
    (locality : ∀ g ∈ r.gates, ∀ j ∈ g.reads, j < r.slots.length)
    (lit : ∀ k, some k ∈ r.slots → k < 2^r.width) :
    check r ins = true ↔ check q ins = true := by
  rw [Record.check_iff, Record.check_iff]
  constructor
  · rintro ⟨xs, full, fit, good⟩
    exact ⟨_, h.take full, h.range full fit, h.accept full fit good⟩
  · rintro ⟨ys, short, fit, good⟩
    obtain ⟨ks, eq⟩ := h.suffix
    have full := append eq short
    have agree := h.reads locality full short
    refine ⟨_, full, ⟨?_, full.width.symm ▸ locality⟩, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [← h.w]
        exact fit.1 x hx
      · apply lit
        rw [eq]
        exact List.mem_append_right _ (List.mem_map_of_mem hx)
    · rw [h.gates] at good
      exact fun g hg => (congr_gate g (agree g hg)).mpr (good g hg)

end Keeps

#print axioms trim_keeps
#print axioms Keeps.refl
#print axioms Keeps.count
#print axioms Keeps.literals
#print axioms Keeps.take
#print axioms Keeps.extend
#print axioms Keeps.reads
#print axioms Keeps.range
#print axioms Keeps.accept
#print axioms Keeps.check_iff
end No.LimbPrefix
