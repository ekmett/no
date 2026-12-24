import Agreement

/- Linear batching with a single shared error set for the quotient and
   every trace coordinate. The set must stay shared as we remove each
   random coefficient, otherwise the loss grows with the trace width. -/
namespace No.Batch
open No.Polynomial No.Distance
open Classical
variable {F : Type} [Lean.Grind.Field F]

abbrev Col (F : Type) := F → F

def FitsOn (xs : List F) (d : Nat) (bad : F → Prop) (v : Col F) :=
  ∃ p : Col F, Degree d p ∧ ∀ x ∈ xs, ¬ bad x → p x = v x

def Joint (xs : List F) (d r : Nat) (v : Col F) (rest : List (Col F)) :=
  ∃ bad : F → Prop, count xs bad ≤ r ∧ FitsOn xs d bad v ∧
    ∀ w ∈ rest, FitsOn xs d bad w

def mix (u v : Col F) (c : F) : Col F := fun x => u x + c*v x

theorem unique {xs : List F} {d r : Nat} {bad other : F → Prop}
    {v p q : Col F} (sep : xs.Nodup) (room : d+3*r < xs.length)
    (e : count xs bad ≤ r) (f : count xs other ≤ r)
    (hp : Degree d p) (hq : Degree d q)
    (a : ∀ x ∈ xs, ¬ bad x → p x = v x)
    (b : ∀ x ∈ xs, ¬ other x → q x = v x) : p = q := by
  have eq := Agreement.common (g := id) (by simpa) room e f f (hp.sub hq) (by
    intro x hx ha hb _
    change p x - q x = 0
    rw [a x hx ha, b x hx hb]
    grind)
  funext y
  have := eq y
  grind

theorem joint_gap {xs cs : List F} {d r : Nat} {u v : Col F} {rest : List (Col F)}
    (sep : xs.Nodup) (room : d+3*r < xs.length) (distinct : cs.Nodup)
    (far : ¬ Joint xs d r u (v :: rest))
    (success : ∀ c ∈ cs, Joint xs d r (mix u v c) rest) : cs.length ≤ r+1 := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨a,b,tail,eq⟩ : ∃ a b tail, cs = a :: b :: tail := by
    cases cs with
    | nil => simp at many
    | cons a t =>
      cases t with
      | nil => simp at many
      | cons b tail => exact ⟨_,_,_,rfl⟩
  have ha : a ∈ cs := by simp [eq]
  have hb : b ∈ cs := by simp [eq]
  have ne : a ≠ b := by rw [eq] at distinct; simp at distinct; exact distinct.1.1
  let bad := fun c => if h : c ∈ cs then (success c h).choose else fun _ => False
  have params : ∀ c ∈ cs, count xs (bad c) ≤ r ∧ FitsOn xs d (bad c) (mix u v c) ∧
      ∀ w ∈ rest, FitsOn xs d (bad c) w := by
    intro c hc
    simp only [bad, dif_pos hc]
    exact (success c hc).choose_spec
  let p := fun c => if h : c ∈ cs then (params c h).2.1.choose else fun _ => 0
  have fits : ∀ c ∈ cs, Degree d (p c) ∧ ∀ x ∈ xs, ¬ bad c x → p c x = mix u v c x := by
    intro c hc
    simp only [p, dif_pos hc]
    exact (params c hc).2.1.choose_spec
  -- Any close approximation for an unchanged column has the same polynomial
  -- across all successful challenges. Reuse the first witness for it.
  let fixed := fun w => if hw : w ∈ rest then ((params a ha).2.2 w hw).choose else fun _ => 0
  have fixed_ok : ∀ w ∈ rest, Degree d (fixed w) ∧
      ∀ c ∈ cs, ∀ x ∈ xs, ¬ bad c x → fixed w x = w x := by
    intro w hw
    have first := ((params a ha).2.2 w hw).choose_spec
    simp only [fixed, dif_pos hw]
    refine ⟨first.1, ?_⟩
    intro c hc
    obtain ⟨q, degree, at_c⟩ := (params c hc).2.2 w hw
    rw [unique sep room (params a ha).1 (params c hc).1 first.1 degree first.2 at_c]
    exact at_c
  let blocked := fun x => ∃ w ∈ rest, fixed w x ≠ w x
  have near : ∀ c ∈ cs, count xs (fun x => blocked x ∨ mix u v c x ≠ p c x) ≤ r := by
    intro c hc
    refine Nat.le_trans (mono ?_) (params c hc).1
    intro x hx err
    apply Classical.byContradiction
    intro good
    rcases err with ⟨w, hw, diff⟩ | diff
    · exact diff ((fixed_ok w hw).2 c hc x hx good)
    · exact diff ((fits c hc).2 x hx good).symm
  have close := Agreement.shared blocked (u:=u) (v:=v) (g:=id) (p:=p)
    (by simpa) room distinct many (fun c hc => (fits c hc).1) near ha hb ne
  let errors := fun x => blocked x ∨ mix u v a x ≠ p a x ∨ mix u v b x ≠ p b x
  let slope := fun x => (1/(a-b)) * (p a x - p b x)
  have hs : Degree d slope := ((fits a ha).1.sub (fits b hb).1).scale _
  have good : ∀ x, ¬ errors x → slope x = v x ∧ p a x - a*slope x = u x := by
    intro x ok
    have h1 : mix u v a x = p a x := not_not.mp (fun h => ok (.inr (.inl h)))
    have h2 : mix u v b x = p b x := not_not.mp (fun h => ok (.inr (.inr h)))
    unfold mix at h1 h2
    unfold slope
    grind
  apply far
  refine ⟨errors,close,⟨_, (fits a ha).1.sub (hs.scale a), fun x _ ok => (good x ok).2⟩, ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | tailMem
  · exact ⟨slope,hs,fun x _ ok => (good x ok).1⟩
  · exact ⟨fixed w,(fixed_ok w tailMem).1,fun x _ ok =>
      not_not.mp fun diff => ok (.inl ⟨w,tailMem,diff⟩)⟩

def sum (u : Col F) : List (Col F × F) → Col F
  | [] => u
  | (v,c) :: ws => sum (mix u v c) ws

def helpful (xs : List F) (d r : Nat) (u v : Col F) (rest : List (Col F)) (c : F) :=
  ¬Joint xs d r u (v :: rest) ∧ Joint xs d r (mix u v c) rest

theorem helpful_count {xs cs : List F} {d r : Nat} {u v : Col F} {rest : List (Col F)}
    (sep : xs.Nodup) (room : d+3*r < xs.length) (distinct : cs.Nodup)
    (exceptional : ∀ c ∈ cs, helpful xs d r u v rest c) :
    cs.length ≤ r+1 := by
  cases cs with
  | nil => exact Nat.zero_le _
  | cons a cs =>
    exact joint_gap sep room distinct (exceptional a (by simp)).1
      (fun c hc => (exceptional c hc).2)

-- Read weights in transcript order. Only previous weights appear in the
-- current accumulated column. Later columns are fixed before sampling.
def regular (xs : List F) (d r : Nat) (u : Col F) : List (Col F × F) → Prop
  | [] => True
  | (v,c) :: ws =>
    ¬ helpful xs d r u v (ws.map Prod.fst) c ∧ regular xs d r (mix u v c) ws

theorem recover {xs : List F} {d r : Nat} {u : Col F} {ws : List (Col F × F)}
    (ok : regular xs d r u ws) (near : Joint xs d r (sum u ws) []) :
    Joint xs d r u (ws.map Prod.fst) := by
  induction ws generalizing u with
  | nil => exact near
  | cons w ws ih =>
    obtain ⟨v,c⟩ := w
    apply Classical.byContradiction
    intro wrong
    exact ok.1 ⟨wrong, ih ok.2 near⟩

#print axioms helpful_count
#print axioms recover
#print axioms joint_gap
end No.Batch
