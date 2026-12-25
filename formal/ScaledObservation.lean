import Progression

/- A scaled observation records the exact signed equation d*x = a*t+b.
   The seed t and every original coordinate x are integers. Keeping d
   until a value is known avoids rounding during propagation. -/
namespace No.ScaledObservation

structure View where
  a : Int
  b : Int
  d : Int
  deriving DecidableEq

def View.holds (f : View) (t x : Int) := f.d * x = f.a * t + f.b
def seed : View := ⟨1,0,1⟩

@[simp] theorem seed_iff (t x) : seed.holds t x ↔ x = t := by simp [View.holds,seed]

private def positive (f : View) :=
  if f.d < 0 then (⟨-f.a,-f.b,-f.d⟩ : View) else f

private theorem positive_iff (f : View) (t x) : (positive f).holds t x ↔ f.holds t x := by
  unfold positive
  split
  · simp only [View.holds]
    grind
  · rfl

-- Reverse the edge by exchanging its two coefficients and ports.
def push (u v c : Int) (f : View) : View :=
  positive ⟨-u*f.a,-u*f.b-c*f.d,v*f.d⟩

theorem push_pos {f : View} (pos : 0 < f.d) (u : Int) {v : Int} (live : v ≠ 0) (c) :
    0 < (push u v c f).d := by
  have ne : v*f.d ≠ 0 := Int.mul_ne_zero live (by omega)
  simp only [push,positive]
  split <;> dsimp <;> omega

theorem push_iff {f : View} {t x : Int} (pos : 0 < f.d) (held : f.holds t x) (u v c y) :
    (push u v c f).holds t y ↔ u*x + v*y + c = 0 := by
  rw [push,positive_iff]
  have ne : f.d ≠ 0 := by omega
  have eq : v*f.d*y - (-u*f.a*t + (-u*f.b-c*f.d)) = f.d*(u*x+v*y+c) := by
    have h := congrArg (u * ·) held
    unfold View.holds at held
    grind
  change v*f.d*y = -u*f.a*t + (-u*f.b-c*f.d) ↔ _
  rw [←Int.sub_eq_zero,eq,Int.mul_eq_zero,or_iff_right ne]

-- A nonzero remainder is an obstruction, never a rounded candidate.
def exactQuotient (n d : Int) :=
  if n % d = 0 then some (n/d) else none

theorem quotient_iff {n d z : Int} (nonzero : d ≠ 0) :
    exactQuotient n d = some z ↔ d*z = n := by
  constructor
  · simp [exactQuotient]
    rintro h rfl
    exact Int.mul_ediv_cancel_of_emod_eq_zero h
  · rintro rfl
    simp [exactQuotient,Int.mul_ediv_cancel_left _ nonzero]

def View.read (f : View) (t : Int) := exactQuotient (f.a*t+f.b) f.d

theorem read_iff {f : View} (pos : 0 < f.d) (t x) :
    f.read t = some x ↔ f.holds t x :=
  quotient_iff (by omega)

inductive Constraint where
  | impossible
  | free
  | single (t : Int)
  deriving DecidableEq

def Constraint.accepts (t : Int) : Constraint → Prop
  | .impossible => False
  | .free => True
  | .single z => t = z

def solve (a b : Int) :=
  if a = 0 then if b = 0 then Constraint.free else .impossible
  else match exactQuotient b a with
    | none => .impossible
    | some t => .single t

theorem solve_iff (a b t) : (solve a b).accepts t ↔ a*t = b := by
  unfold solve
  split
  · subst a
    split <;> simp_all [Constraint.accepts] <;> omega
  · next ne =>
    rw [←quotient_iff ne]
    cases h : exactQuotient b a <;> simp [Constraint.accepts,eq_comm]

def meet (l r : View) := solve (l.a*r.d-r.a*l.d) (r.b*l.d-l.b*r.d)

theorem meet_iff {l : View} (r : View) {t x} (pos : 0 < l.d) (held : l.holds t x) :
    (meet l r).accepts t ↔ r.holds t x := by
  rw [meet,solve_iff]
  have h := congrArg (r.d * ·) held
  unfold View.holds at *
  have ne : l.d ≠ 0 := by omega
  have eq : (l.a*r.d-r.a*l.d)*t - (r.b*l.d-l.b*r.d) = l.d*(r.d*x-(r.a*t+r.b)) := by
    grind
  rw [← Int.sub_eq_zero,eq,Int.mul_eq_zero,or_iff_right ne,Int.sub_eq_zero]

-- Any positive common divisor is valid, even before taking the full
-- gcd. It must also divide the offset on every feasible assignment.
def cancel (f : View) (g : Int) : Option View := do
  return ⟨f.a/g,← exactQuotient f.b g,f.d/g⟩

theorem offset {f : View} {g t x} (slope : g ∣ f.a) (den : g ∣ f.d)
    (held : f.holds t x) : g ∣ f.b := by
  obtain ⟨p,hp⟩ := slope
  obtain ⟨q,hq⟩ := den
  unfold View.holds at held
  exact ⟨q*x-p*t,by grind⟩

theorem cancellation {f : View} {g} (pos : 0 < f.d) (good : 0 < g)
    (slope : g ∣ f.a) (den : g ∣ f.d) (t x) :
    f.holds t x ↔ ∃ r, cancel f g = some r ∧ 0 < r.d ∧ r.holds t x := by
  have ne : g ≠ 0 := by omega
  have ha := Int.mul_ediv_cancel_of_emod_eq_zero (Int.emod_eq_zero_of_dvd slope)
  have hd := Int.mul_ediv_cancel_of_emod_eq_zero (Int.emod_eq_zero_of_dvd den)
  have eq {b} (hb : g*b = f.b) :
      (f.d/g)*x = (f.a/g)*t+b ↔ f.holds t x := by
    unfold View.holds
    have cancel (x y : Int) : x = y ↔ g*x = g*y :=
      ⟨congrArg (g * ·),Int.eq_of_mul_eq_mul_left ne⟩
    rw [cancel]
    grind
  constructor
  · intro held
    have hb := Int.mul_ediv_cancel_of_emod_eq_zero
      (Int.emod_eq_zero_of_dvd (offset slope den held))
    refine ⟨_,Option.bind_eq_some_iff.mpr ⟨_,(quotient_iff ne).mpr hb,rfl⟩,?_,(eq hb).mpr held⟩
    exact Int.ediv_pos_of_pos_of_dvd pos (by omega) den
  · rintro ⟨r,hit,_,held⟩
    obtain ⟨b,test,rest⟩ := Option.bind_eq_some_iff.mp hit
    cases rest
    exact (eq ((quotient_iff ne).mp test)).mp held

-- Cancel just the factors introduced by the new edge. Either pair
-- supplies a common divisor of the new slope and denominator, even
-- when the sign of the observation was reversed.
def divisor (f : View) (u v : Int) : Int :=
  if v.natAbs = 1 then Int.gcd f.d u else Int.gcd f.a v

theorem divisor_ok {f : View} (pos : 0 < f.d) (u) {v} (live : v ≠ 0) (c) :
    let n := push u v c f
    let g := divisor f u v
    0 < g ∧ g ∣ n.a ∧ g ∣ n.d := by
  have both : 0 < divisor f u v ∧ divisor f u v ∣ -u*f.a ∧ divisor f u v ∣ v*f.d := by
    unfold divisor
    split
    · have nz := Int.gcd_pos_of_ne_zero_left u (show f.d ≠ 0 by omega)
      obtain ⟨j,h⟩ := Int.gcd_dvd_left f.d u
      obtain ⟨k,e⟩ := Int.gcd_dvd_right f.d u
      exact ⟨by omega,⟨-k*f.a,by grind⟩,⟨v*j,by grind⟩⟩
    · have nz := Int.gcd_pos_of_ne_zero_right f.a live
      obtain ⟨j,h⟩ := Int.gcd_dvd_left f.a v
      obtain ⟨k,e⟩ := Int.gcd_dvd_right f.a v
      exact ⟨by omega,⟨-u*j,by grind⟩,⟨k*f.d,by grind⟩⟩
  simp only [push,positive]
  split <;> simpa only [Int.dvd_neg] using both

def follow (u v c : Int) (f : View) := cancel (push u v c f) (divisor f u v)

theorem follow_iff {f : View} {t x : Int} (pos : 0 < f.d) (held : f.holds t x)
    (u) {v} (live : v ≠ 0) (c y) :
    u*x + v*y + c = 0 ↔ ∃ r, follow u v c f = some r ∧ 0 < r.d ∧ r.holds t y := by
  obtain ⟨good,slope,den⟩ := divisor_ok pos u live c
  exact (push_iff pos held u v c y).symm.trans
    (cancellation (push_pos pos u live c) good slope den t y)

-- Following another edge to a previously seen root checks a real
-- cycle constraint without requiring either coefficient to be a unit.
theorem collision {u v c t x y : Int} {l r : View}
    (left : 0 < l.d) (right : 0 < r.d) (hx : l.holds t x) (hy : r.holds t y) :
    (meet r (push u v c l)).accepts t ↔ u*x + v*y + c = 0 :=
  (meet_iff _ right hy).trans (push_iff left hx u v c y)

-- Decode in the supplied original order. Every denominator must
-- divide its evaluated numerator, including on duplicate reads.
def recover (xs : List (Nat × View)) (t : Int) :=
  xs.mapM fun row => row.2.read t

theorem recover_iff {xs : List (Nat × View)} (pos : ∀ row ∈ xs, 0 < row.2.d)
    (t : Int) (w : Nat → Int) :
    recover xs t = some (xs.map fun row => w row.1) ↔
      ∀ row ∈ xs, row.2.holds t (w row.1) := by
  induction xs with
  | nil => simp [recover]
  | cons row xs ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp pos
    rw [List.forall_mem_cons,← read_iff h,← ih rest]
    simp [recover,List.mapM_cons,Option.bind_eq_some_iff]

-- A nonconstant observation is reversible on precisely its integral
-- domain and image. Recover the seed by the other exact division.
theorem read_inverse {f : View} (pos : 0 < f.d) (live : f.a ≠ 0) (t x : Int) :
    f.read t = some x ↔ exactQuotient (f.d*x-f.b) f.a = some t := by
  rw [read_iff pos,quotient_iff live,View.holds]
  omega

theorem read_injective {f : View} (pos : 0 < f.d) (live : f.a ≠ 0) {s t x : Int}
    (l : f.read s = some x) (r : f.read t = some x) : s = t := by
  rw [read_inverse pos live] at l r
  exact Option.some.inj (l.symm.trans r)

theorem read_domain {f : View} (pos : 0 < f.d) (t : Int) :
    (f.read t).isSome ↔ f.d ∣ f.a*t+f.b := by
  rw [Option.isSome_iff_exists]
  simp only [read_iff pos,View.holds,Int.dvd_def,eq_comm]

theorem read_image {f : View} (pos : 0 < f.d) (live : f.a ≠ 0) (x : Int) :
    (∃ t, f.read t = some x) ↔ f.a ∣ f.d*x-f.b := by
  simp only [read_inverse pos live,quotient_iff live,Int.dvd_def,eq_comm]

def compose (l p : Progression) : Progression := ⟨l.step*p.step,l.eval p.offset⟩

theorem compose_eval (l p : Progression) (k : Int) :
    (compose l p).eval k = l.eval (p.eval k) := by
  simp [compose,Progression.eval,Int.mul_add,Int.mul_assoc,Int.add_assoc]

variable {l p q : Progression} {f : View} {limit : Nat} {w : Progression.Bezout}

private theorem substitute (pos : 0 < f.d) (k x : Int) :
    f.read (l.eval k) = some x ↔
      (f.a*l.step)*k + (f.a*l.offset+f.b) = f.d*x+0 := by
  rw [read_iff pos,View.holds,Progression.eval,Int.mul_add,Int.mul_assoc,Int.add_assoc,
    Int.add_zero,eq_comm]

-- Preserve the signed unit shortcut in the progression solver. The
-- unrestricted parameter changes direction when the slopes oppose.
def View.restrict (f : View) (l : Progression) (limit : Nat) (w : Progression.Bezout) :
    Option (Option (Progression × Progression)) := do
  let a := f.a*l.step
  let b := f.a*l.offset+f.b
  guard (Progression.admissible limit a b f.d 0)
  if a = f.d ∨ a = -f.d then
    return (exactQuotient (-b) a).map fun x => (⟨if a = f.d then 1 else -1,x⟩,⟨1,0⟩)
  Progression.solve limit a b f.d 0 w

private theorem restricted (pos : 0 < f.d) {out}
    (hit : f.restrict l limit w = some out) (k x : Int) :
    f.read (l.eval k) = some x ↔
      ∃ pair, out = some pair ∧ ∃ j, pair.1.eval j = k ∧ pair.2.eval j = x := by
  rw [substitute pos]
  unfold View.restrict at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at hit
  split at hit
  · next sign =>
    cases hit
    have ne : f.a*l.step ≠ 0 := by omega
    simp only [Option.map_eq_some_iff,quotient_iff ne]
    constructor
    · intro h
      let i : Int := if f.a*l.step = f.d then 1 else -1
      refine ⟨_,⟨k-i*x,?_,rfl⟩,x,?_,?_⟩
      · unfold i
        split <;> grind
      · change i*x+(k-i*x) = k
        omega
      · simp [Progression.eval]
    · rintro ⟨_,⟨z,h,rfl⟩,t,rfl,rfl⟩
      simp only [Progression.eval]
      split <;> grind
  · cases out with
    | none => rw [iff_false_intro (Progression.solve_none hit k x)]; simp
    | some pair =>
      obtain ⟨p,q⟩ := pair
      simp only [Option.some.injEq,exists_eq_left']
      exact (Progression.solve_ok hit).2.2 k x

-- Solve in the parameter of the current seed progression. An outer
-- refusal yields no conclusion. Only a checked empty family refutes.
theorem restrict_none (pos : 0 < f.d)
    (empty : f.restrict l limit w = some none)
    (k : Int) : f.read (l.eval k) = none := by
  exact Option.eq_none_iff_forall_not_mem.mpr fun x h => by
    have := (restricted pos empty k x).mp h
    simp at this

theorem restrict_iff (pos : 0 < f.d)
    (hit : f.restrict l limit w = some (some (p,q))) (t x : Int) :
    ((∃ k, l.eval k = t) ∧ f.read t = some x) ↔
      ∃ j, (compose l p).eval j = t ∧ q.eval j = x := by
  have both (k : Int) : f.read (l.eval k) = some x ↔ ∃ j, p.eval j = k ∧ q.eval j = x := by
    simpa only [Option.some.injEq,exists_eq_left'] using restricted pos hit k x
  constructor
  · rintro ⟨⟨k,rfl⟩,read⟩
    obtain ⟨j,prior,now⟩ := (both k).mp read
    exact ⟨j,by rw [compose_eval,prior],now⟩
  · rintro ⟨j,rfl,now⟩
    rw [compose_eval]
    exact ⟨⟨_,rfl⟩,(both _).mpr ⟨j,rfl,now⟩⟩

-- Starting with all seeds, each successful step retains every earlier
-- readback requirement as well as the new one.
theorem recover_step {rows : List (Nat × View)}
    (prior : ∀ t, (recover rows t).isSome ↔ ∃ k, l.eval k = t)
    (pos : 0 < f.d)
    (hit : f.restrict l limit w = some (some (p,q))) (i : Nat) (t : Int) :
    (recover ((i,f)::rows) t).isSome ↔ ∃ j, (compose l p).eval j = t := by
  have step : (recover ((i,f)::rows) t).isSome ↔ (recover rows t).isSome ∧ (f.read t).isSome := by
    unfold recover
    rw [List.mapM_cons]
    cases f.read t <;> cases rows.mapM (fun row => row.2.read t) <;> simp
  rw [step,prior,Option.isSome_iff_exists]
  constructor
  · rintro ⟨old,x,read⟩
    obtain ⟨j,mem,_⟩ := (restrict_iff pos hit t x).mp ⟨old,read⟩
    exact ⟨j,mem⟩
  · rintro ⟨j,mem⟩
    have pair := (restrict_iff pos hit t (q.eval j)).mpr ⟨j,mem,rfl⟩
    exact ⟨pair.1,_,pair.2⟩

-- Two exact divisions recover the coordinate at every parameter.
-- Conversely, evaluating at zero and one forces both quotients.
def View.project (f : View) (l : Progression) : Option Progression := do
  return ⟨← exactQuotient (f.a*l.step) f.d,← exactQuotient (f.a*l.offset+f.b) f.d⟩

theorem project_iff (pos : 0 < f.d) :
    f.project l = some p ↔ ∀ k, f.read (l.eval k) = some (p.eval k) := by
  have nz := Int.ne_of_gt pos
  simp only [View.project,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,quotient_iff nz,
    substitute pos,Int.add_zero]
  constructor
  · rintro ⟨step,eq,offset,base,rfl⟩ k
    simp [Progression.eval,Int.mul_add,← Int.mul_assoc,eq,base]
  · intro all
    have first := all 0
    have next := all 1
    simp [Progression.eval,Int.mul_add] at first next
    exact ⟨p.step,by omega,p.offset,by omega,rfl⟩

theorem project_some_iff (pos : 0 < f.d) :
    (f.project l).isSome ↔ ∀ k, (f.read (l.eval k)).isSome := by
  simp only [Option.isSome_iff_exists]
  constructor
  · rintro ⟨p,hit⟩ k
    exact ⟨_,(project_iff pos).mp hit k⟩
  · intro all
    obtain ⟨x,first⟩ := all 0
    obtain ⟨y,next⟩ := all 1
    simp [substitute pos] at first next
    refine ⟨⟨y-x,x⟩, (project_iff pos).mpr ?_⟩
    intro k
    rw [substitute pos]
    have eq : f.a*l.step = f.d*(y-x) := by rw [Int.mul_sub]; omega
    simp [Progression.eval,Int.mul_add,←Int.mul_assoc,←eq,first]

-- On odd seeds, 3x = t-2 leaves t = 6j+5. Reading (1-t)/2 in the
-- opposite direction reverses the stride. Neither division rounds.
#guard Id.run do
  let odd : Progression := ⟨2,1⟩
  let f : View := ⟨1,-2,3⟩
  let g : View := ⟨-1,1,2⟩
  let w : Progression.Bezout := ⟨1,-1,1⟩
  let some (some (p,q)) := f.restrict odd 16 w | return false
  let line := compose odd p
  let some x := f.project line | return false
  let some (some (r,_)) := g.restrict odd 16 w | return false
  let impossible : View := ⟨1,0,4⟩
  return line.step == 6 && line.offset == 5 && x.step == 2 && x.offset == 1 &&
    q.eval (-2) == x.eval (-2) && (compose odd r).step == -2 &&
    (f.project odd).isNone && (f.restrict odd 1 w).isNone &&
    (impossible.restrict odd 16 ⟨2,1,0⟩).any Option.isNone

#print axioms read_inverse
#print axioms read_injective
#print axioms read_domain
#print axioms read_image
#print axioms compose_eval
#print axioms restrict_none
#print axioms restrict_iff
#print axioms recover_step
#print axioms project_iff
#print axioms project_some_iff

-- 2x = 3y, 5y = 7z, 11z = 13x−163 fixes the seed x.
#guard Id.run do
  let y := push 2 (-3) 0 seed
  let z := push 5 (-7) 0 y
  let last := push 11 (-13) 163 z
  return decide (meet seed last = .single 21) &&
    recover [(2,z),(0,seed),(1,y),(2,z)] 21 == some [10,21,14,10] &&
    (recover [(0,seed),(1,y)] 20).isNone

#guard Id.run do
  let h : Int := 2^270 + 3
  let wide := push (2*h) (-1) 0 seed
  let some small := follow 1 (-3*h) (2*h) wide | return false
  return decide (small = ⟨2,2,3⟩) && (follow 1 (-3*h) 1 wide).isNone &&
    decide (meet small small = .free) && decide (meet small ⟨2,3,3⟩ = .impossible)

#print axioms push_iff
#print axioms meet_iff
#print axioms cancellation
#print axioms divisor_ok
#print axioms follow_iff
#print axioms collision
#print axioms recover_iff
end No.ScaledObservation
