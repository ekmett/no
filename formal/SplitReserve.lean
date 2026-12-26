import ScalarReserve

namespace No.SplitReserve
open PaddingMask ScalarReserve
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]
    (s : Schedule F) (b u scale : F) (xs : List F)

structure Geometry : Prop where
  valid : s.Valid
  hit : b ∈ s.reserve
  away : u^s.n ≠ 1
  off : ∀ x ∈ xs, x^s.n ≠ 1 ∧ x ≠ u
  shifted : ∀ x ∈ xs, (scale*x)^s.n ≠ 1 ∧ scale*x ≠ u ∧ scale*x ∉ xs
  enough : 1 + 2*xs.length ≤ s.reserve.length

-- Include each observation in its original position. Repetitions do
-- not create conflicting interpolation constraints.
private def extended : Schedule F := {s with points := u :: xs ++ xs.map (scale * ·)}

omit [Lean.Grind.Field F] in
private theorem dedup (l : List F) : l.eraseDups.length ≤ l.length := by
  cases l with
  | nil => exact Nat.le_refl _
  | cons a as =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (dedup _) (List.length_filter_le ..))
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem valid (ok : Geometry s b u scale xs) :
    (extended s u scale xs).Valid := by
  refine ⟨ok.valid.domain,?_,Nat.le_trans (dedup _) ?_⟩
  · intro x mem
    simp only [extended,List.mem_append,List.mem_cons,List.mem_map] at mem
    rcases mem with (rfl | hx) | ⟨y,hy,rfl⟩
    · exact ok.away
    · exact (ok.off _ hx).1
    · exact (ok.shifted _ hy).1
  · simp only [extended,List.length_append,List.length_cons,List.length_map]
    have := ok.enough
    omega

-- The fresh polynomial contributes zero correction at u and at
-- the shifted points. The distinguished scalar handles u by itself.
def scalar (data : Schedule.Data F) (j : Column) :=
  (base s data j u - base s (fun _ _ => 0) j u) / Wiring.weight s.n u b

def correction (data : Schedule.Data F) (j : Column) (x : F) :=
  if x ∈ xs then base s data j x - base s (fun _ _ => 0) j x -
    Wiring.weight s.n x b * scalar s b u data j else 0

def delta (data : Schedule.Data F) : s.Coins :=
  (extended s u scale xs).lift fun i => correction s b u xs data i.1 i.2.val

private theorem adjusted (ok : Geometry s b u scale xs) (data : Schedule.Data F)
    (j : Column) (x : F) (mem : x ∈ (extended s u scale xs).points) :
    noise s (delta s b u scale xs data) j x = correction s b u xs data j x :=
  congrFun ((extended s u scale xs).observe_lift (valid s b u scale xs ok)
    (fun i => correction s b u xs data i.1 i.2.val)) (j,⟨x,mem⟩)

abbrev Seed (F : Type) := Column → F

def change (data : Schedule.Data F) (k : Seed F) : Seed F :=
  fun j => k j + scalar s b u data j

def move (data : Schedule.Data F) (d : s.Coins) : s.Coins :=
  fun i => d i + delta s b u scale xs data i

theorem unchanged (ok : Geometry s b u scale xs) (data : Schedule.Data F)
    (d : s.Coins) (x : F) (mem : x = u ∨ x ∈ xs.map (scale * ·)) :
    (fun j => noise s (move s b u scale xs data d) j x) =
      (fun j => noise s d j x) := by
  have off : x ∉ xs := by
    rcases mem with rfl | hit
    · exact fun hx => (ok.off _ hx).2 rfl
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hit
    exact (ok.shifted y hy).2.2
  have hit : x ∈ (extended s u scale xs).points := by
    simp only [extended,List.mem_append,List.mem_cons]
    grind
  funext j
  unfold move
  rw [noise_add,adjusted s b u scale xs ok data j x hit,correction,if_neg off]
  grind

theorem hidden (ok : Geometry s b u scale xs) (data : Schedule.Data F)
    (k : Seed F) (d : s.Coins) (x : F) (mem : x = u ∨ x ∈ xs) :
    wires s data b k d x =
      wires s (fun _ _ => 0) b (change s b u data k) (move s b u scale xs data d) x := by
  have away : x^s.n ≠ 1 := mem.elim (fun eq => eq.symm ▸ ok.away) (fun hx => (ok.off _ hx).1)
  have hit : x ∈ (extended s u scale xs).points :=
    List.mem_append_left _ (List.mem_cons.mpr mem)
  have same (j : Column) : coord (wires s data b k d x) j =
      coord (wires s (fun _ _ => 0) b (change s b u data k) (move s b u scale xs data d) x) j := by
    rw [cell_eq s ok.valid data b ok.hit k d j x away,
      cell_eq s ok.valid _ b ok.hit _ _ j x away]
    unfold change move
    rw [noise_add,adjusted s b u scale xs ok data j x hit,correction]
    split
    · grind
    next out =>
      obtain rfl := mem.resolve_right out
      have nz := weight_ne s ok.valid b ok.hit x ok.away
      unfold scalar
      grind
  apply Extraction.ext
  intro slot
  cases slot with
  | x => exact same .x
  | y => exact same .y
  | z => exact same .z
  | add | mul => rfl

structure View (F : Type) where
  outside : Air.Row F
  atOutside : Column → F
  samples : List (F × Air.Row F × (Column → F))

def view (data : Schedule.Data F) (k : Seed F) (d : s.Coins) : View F :=
  let X := wires s data b k d
  let D := fun x j => noise s d j x
  ⟨X u,D u,xs.map fun x => (x,X x,D (scale*x))⟩

def simulate := view s b u scale xs (fun _ _ => 0)

theorem coupled (ok : Geometry s b u scale xs) (data : Schedule.Data F)
    (k : Seed F) (d : s.Coins) :
    view s b u scale xs data k d =
    simulate s b u scale xs (change s b u data k) (move s b u scale xs data d) := by
  unfold simulate view
  dsimp only
  rw [hidden s b u scale xs ok data k d u (.inl rfl),
    unchanged s b u scale xs ok data d u (.inl rfl)]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [hidden s b u scale xs ok data k d x (.inr hx),
    unchanged s b u scale xs ok data d (scale*x) (.inr (List.mem_map.mpr ⟨_,hx,rfl⟩))]

-- The two independent translations have additive inverses. Their
-- dependence on the queried points is why this is a fixed-view result.
theorem uniform (ok : Geometry s b u scale xs) (data : Schedule.Data F)
    (ks : List (Seed F)) (ksOnce : ks.Nodup) (ksFull : ∀ k, k ∈ ks)
    (ds : List s.Coins) (dsOnce : ds.Nodup) (dsFull : ∀ d, d ∈ ds) :
    (ks.flatMap fun k => ds.map (view s b u scale xs data k)).Perm
      (ks.flatMap fun k => ds.map (simulate s b u scale xs k)) := by
  have seeds := Schedule.permute_coins ks ksOnce ksFull (f:=change s b u data)
    (g:=fun k j => k j - scalar s b u data j)
    (by intro k; funext j; unfold change; grind)
    (by intro k; funext j; unfold change; grind)
  have masks := Schedule.permute_coins ds dsOnce dsFull (f:=move s b u scale xs data)
    (g:=fun d i => d i - delta s b u scale xs data i)
    (by intro d; funext i; unfold move; grind)
    (by intro d; funext i; unfold move; grind)
  apply List.Perm.trans _ (seeds.flatMap_right fun k => ds.map (simulate s b u scale xs k))
  rw [List.flatMap_map]
  clear seeds ksOnce ksFull
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    apply List.Perm.append _ ih
    have same : view s b u scale xs data k =
        fun d => simulate s b u scale xs (change s b u data k) (move s b u scale xs data d) :=
      funext (coupled s b u scale xs ok data k)
    simp only [same]
    simpa only [List.map_map,Function.comp_def] using
      masks.map (simulate s b u scale xs (change s b u data k))

#print axioms unchanged
#print axioms hidden
#print axioms coupled
#print axioms uniform
end No.SplitReserve
