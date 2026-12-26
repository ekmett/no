import SimulationBatchMix

/- Group a product of uniform choices by its second coordinate.
   The conditional populations can vary in size at both levels. -/
namespace No.Series
set_option autoImplicit false
open DependentMixture (mix width pad)
open LateMask (Close)

variable {X Y A : Type}

theorem constant {m : Nat} (xs : List X) (f : X → List A)
    (live : ∀ x ∈ xs, 0 < (f x).length)
    (fixed : ∀ x ∈ xs, (f x).length = m) :
    Close 1 0 (xs.flatMap f) (mix xs f) :=
  ProtectedCounts.uniform_mix xs f f (fun x h => ⟨live x h,live x h⟩) fixed
    (fun _ _ event => by simp)

private theorem reorder {xs ys : List X} (perm : xs.Perm ys) (f : X → List A) :
    (mix xs f).Perm (mix ys f) := by
  have size : width xs f = width ys f := by
    induction perm with
    | nil => rfl
    | cons x _ ih =>
      simp only [width,List.foldr_cons] at ih ⊢
      rw [ih]
    | swap x y xs =>
      simp only [width,List.foldr_cons]
      rw [← Nat.lcm_assoc,← Nat.lcm_assoc,Nat.lcm_comm (f y).length (f x).length]
    | trans _ _ a b => exact a.trans b
  rw [mix,mix,size]
  exact perm.flatMap_right _

private theorem pairs (xs : List X) (ys : List Y) (lx : 0 < xs.length) :
    mix ys (fun y => xs.map (·,y)) = ys.flatMap (fun y => xs.map (·,y)) := by
  let r := fun y : Y => xs.map (·,y)
  have fixed (y : Y) (tail : List Y) : width (y::tail) r = xs.length := by
    induction tail with
    | nil => simp [width,r]
    | cons z zs ih =>
      simp only [width,r,List.foldr_cons,List.length_map] at ih ⊢
      rw [ih,Nat.lcm_self]
  cases ys with
  | nil => rfl
  | cons y tail =>
    change mix (y::tail) r = _
    simp only [mix,pad,fixed]
    simp [r,Nat.div_self lx]

theorem group (xs : List X) (ys : List Y) (f : X → Y → List A)
    (lx : 0 < xs.length) (ly : 0 < ys.length)
    (live : ∀ x ∈ xs, ∀ y ∈ ys, 0 < (f x y).length) :
    Close 1 0 (mix (xs.flatMap fun x => ys.map (x,·)) (fun z => f z.1 z.2))
      (mix ys (fun y => mix xs (fun x => f x y))) := by
  let r := fun y : Y => xs.map (·,y)
  let g := fun z : X × Y => f z.1 z.2
  have full (y) (_ : y ∈ ys) : 0 < (r y).length := by simpa [r] using lx
  have fiber (z) (hz : z ∈ mix ys r) : 0 < (g z).length := by
    rw [show mix ys r = _ from pairs xs ys lx] at hz
    obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact live x hx y hy
  have reg := SimulationBatch.associate ys r g ly full fiber
  rw [show mix ys r = _ from pairs xs ys lx] at reg
  have same (y : Y) : mix (r y) g = mix xs (fun x => f x y) := by
    simp only [mix,width,r,g,List.foldr_map,List.flatMap_map]
  simp only [same] at reg
  exact (FrameView.permute reg.symm (reorder (MaskedView.swap xs ys Prod.mk).symm g)).symm

theorem groupFirst (xs : List X) (ys : List Y) (f : X → Y → List A)
    (lx : 0 < xs.length) (ly : 0 < ys.length)
    (live : ∀ x ∈ xs, ∀ y ∈ ys, 0 < (f x y).length) :
    Close 1 0 (mix (xs.flatMap fun x => ys.map (x,·)) (fun z => f z.1 z.2))
      (mix xs (fun x => mix ys (f x))) := by
  have g := group ys xs (fun y x => f x y) ly lx (fun y hy x hx => live x hx y hy)
  have perm := (MaskedView.swap xs ys Prod.mk).map Prod.swap
  simp only [List.map_flatMap,List.map_map,Function.comp_def,Prod.swap] at perm
  have law := (FrameView.permute g.symm (reorder perm.symm (fun z => f z.2 z.1))).symm
  have same : (xs.flatMap fun x => ys.map (·,x)) =
      (xs.flatMap fun x => ys.map (x,·)).map Prod.swap := by
    simp only [List.map_flatMap,List.map_map,Function.comp_def,Prod.swap]
  rw [same] at law
  simpa only [mix,width,List.foldr_map,List.flatMap_map,Prod.swap] using law

#print axioms groupFirst
#print axioms constant
#print axioms group
end No.Series
