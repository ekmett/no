import WordRoots

/- A typed query may invert a square at a signed intermediate even
   when an earlier operand comes from a natural input. -/
namespace No.AffineView.Square
open WordPool WordPool.Views

def exact (z : Int) : Option Int :=
  let r := ScalarBounds.radius z
  if z = r*r then some r else none

theorem solve {h s w c} (live : History h s) (seen : WordPool.read s.values w false = some c) :
    Root.solve h s w true = (exact c.value).map (Arithmetic.issue h s) := by
  rw [Root.solve_eq live seen,exact]
  split
  · next ok =>
    rw [if_pos (WordPool.Product.square (ok.2 rfl)).2]; rfl
  · next miss =>
    split
    · next hit =>
      have sq : ∃ n : Nat, c.value = ↑(n*n) :=
        ⟨_,hit.trans Int.natAbs_mul_self.symm⟩
      obtain ⟨n,eq⟩ := sq
      exact (miss ⟨by omega,fun _ => ⟨n,eq⟩⟩).elim
    · rfl

private theorem signs (x r : Int) : x*x = r*r ↔ x = -r ∨ x = r := by
  have eq := View.identity.roots_iff x (r*r) (2*r) (by
    simp [View.identity,View.discriminant,View.inverse,View.eval]; grind)
  simp [View.identity,View.inverse,View.eval] at eq
  rw [eq]
  omega

inductive Origin where
  | input | computed | signed
  deriving DecidableEq

-- The projection is taken before recovering a lower endpoint. Only
-- an input with an absent lower bound can acquire a negative one.
def recover (o : Origin) (d : Domain) (image : Option Domain) : Domain :=
  match o,d.low,image.bind Domain.low with
  | .input,none,some n => if n < 0 then {d with low := some n} else d
  | _,_,_ => d

private theorem recovered {o : Origin} {d image : Domain} {x : Int}
    (direct : d.allows x) (through : image.allows x) :
    (recover o d (some image)).allows x := by
  unfold recover
  split
  · rename_i n _ _ h
    split
    · exact ⟨fun l hit => through.1 l (Eq.trans h hit),
        direct.2⟩
    · exact direct
  · exact direct

-- A singleton takes no decoder split. The late fallback still assigns
-- the principal root even when another constraint may reject it.
-- typed marks an original ANF expression inside the query prefix
-- with registered computed inputs. Only the extra sign uses this gate.
def choices (o : Origin) (d : Domain) (image : Option Domain) (typed : Bool) (z : Int) :=
  let early := decide (o = .signed) || d.low.any (· < 0)
  match exact z with
  | none => []
  | some r =>
    let positive := if d.allows r then [r] else []
    let extra := typed && d.low.isNone && image.any (fun (a : Domain) => decide (a.allows (-r)))
    if r ≠ 0 ∧ d.allows (-r) ∧ (early || extra) then -r :: positive
    else if early then positive else [r]

private theorem choices_iff {d image : Domain} {x : Int}
    (direct : d.allows x) (through : image.allows x) (o : Origin) (z : Int) :
    x ∈ choices o d (some image) true z ↔ x*x = z := by
  have admitted : x < 0 → d.low.any (· < 0) ∨ d.low.isNone := by
    intro negative
    cases low : d.low with
    | none => simp
    | some n =>
      have := direct.1 n low
      simp; omega
  have pos : 0 ≤ ScalarBounds.radius z := Int.ofNat_zero_le _
  by_cases ok : z = ScalarBounds.radius z * ScalarBounds.radius z
  · simp only [choices,exact,if_pos ok]
    have eq := signs x (ScalarBounds.radius z)
    rw [←ok] at eq
    rw [eq]
    simp only [Option.any_some,Bool.true_and]
    grind
  · simp only [choices,exact,if_neg ok,List.not_mem_nil,false_iff]
    intro eq
    exact ok (WordPool.Product.square ⟨x.natAbs,eq.symm.trans Int.natAbs_mul_self.symm⟩).2

theorem ordered (o d image typed z) :
    let xs := choices o d image typed z
    xs.Pairwise (· < ·) ∧ xs.length ≤ 2 := by
  have pos : 0 ≤ ScalarBounds.radius z := Int.ofNat_zero_le _
  by_cases ok : z = ScalarBounds.radius z * ScalarBounds.radius z
  · simp only [choices,exact,if_pos ok]
    split
    · split <;> simp <;> omega
    · split
      · split <;> simp
      · simp
  · simp [choices,exact,ok]

-- At the late site a second decoder edge costs a choice only when
-- both operand signs survive. A projected alias may exclude the
-- negative even though the direct domain has no lower bound.
theorem charged {o : Origin} {d : Domain} {z r : Int} (image : Domain)
    (late : o ≠ .signed) (low : d.low = none) (hit : exact z = some r) :
    1 < (choices o d (some image) true z).length ↔
      r ≠ 0 ∧ d.allows (-r) ∧ image.allows (-r) ∧ d.allows r := by
  simp [choices,hit,late,low]
  split <;> simp <;> grind

-- A direct natural demand takes the ordinary principal-root route.
theorem natural {d : Domain} (low : d.low = some 0) (image typed z) :
    choices .input d image typed z = (exact z).toList := by
  cases h : exact z <;> simp [choices,low,h]

-- A pending window retains its original wire and full ordered
-- sequence of addresses. No square test is due at that point.
abbrev Window := Nat × List Int
inductive Decision
  | pending (old : Window)
  | roots (wire : Nat) (values : List Int)
  deriving DecidableEq

def choose (o : Origin) (d : Domain) (image : Option Domain) (typed : Bool)
    (i : Nat) (z : Int) (best : Option Window) :=
  match o,d.low,best with
  | .computed,none,some old => Decision.pending old
  | _,_,_ => Decision.roots i (choices o (recover o d image) image typed z)

theorem deferred (o d image typed i z best old) :
    choose o d image typed i z best = .pending old ↔
      o = .computed ∧ d.low = none ∧ best = some old := by
  unfold choose
  split <;> grind

-- A missing table indicates a failed projection. A missing *key*
-- in a valid table denotes the unrestricted root domain.
def projected (steps : List Projection.Step) (ids : List Nat)
    (d : Nat → Domain) (i : Nat) : Option Domain :=
  let s := Projection.build steps
  (Projection.project false s ids d).map fun t =>
    (Projection.read t (s.forest.root i)).image (s.forest.view i)

-- At an original typed square site, keep the witness and all other
-- obligations on the same original coordinates.
theorem retained {steps ids i} (cover : Projection.Covers ids steps) (member : i ∈ ids)
    (d : Nat → Domain) (o : Origin) (z : Int) (best : Option Window)
    (w : Assignment) (rest : Assignment → Prop) :
    let valid := (∀ p ∈ steps, p.1.holds w) ∧ (∀ j ∈ ids, (d j).allows (w j))
    match choose o (d i) (projected steps ids d i) true i z best with
    | .pending old => best = some old
    | .roots j xs => j = i ∧
        ((valid ∧ w i * w i = z ∧ rest w) ↔ (valid ∧ w j ∈ xs ∧ rest w)) := by
  cases decision : choose o (d i) (projected steps ids d i) true i z best with
  | pending old => exact ((deferred ..).mp decision).2.2
  | roots j xs =>
    unfold choose at decision
    split at decision <;> try contradiction
    cases decision
    refine ⟨rfl,and_congr_right fun valid => and_congr_left fun _ => ?_⟩
    have direct := valid.2 i member
    obtain ⟨t,r,found,permitted,lifted⟩ := (Projection.reconstruct cover d w).mp valid
    simp only [projected,found,Option.map_some]
    let f := (Projection.build steps).forest
    have through : ((Projection.read t (f.root i)).image (f.view i)).allows (w i) := by
      rw [Domain.image_iff,←lifted]
      simpa [Forest.lift,f] using permitted (f.root i)
    exact (choices_iff (recovered direct through) through _ z).symm

-- The source input at 0 is natural. The squared operand at 1 can
-- be negative. A reflected view reverses the order of the preimages.
#guard Id.run do
  let natural : Domain := ⟨some 0,none,[]⟩
  let test := fun (f : View) (holes : List Int) =>
    let d := fun i : Nat => if i = 0 then {natural with excluded := holes} else Domain.unrestricted
    let image := projected [(⟨1,0,f⟩,false)] [0,1] d 1
    match choose .computed (d 1) image true 1 4 none with
    | .roots i xs => if i = 1 then xs.map f.inverse.eval else []
    | _ => []
  return test ⟨false,-5⟩ [] == [3,7] && test ⟨true,5⟩ [] == [7,3] &&
    test ⟨false,-5⟩ [3] == [7] && test View.identity [] == [2] &&
    choices .input natural none true 4 == [2] &&
    choices .signed .unrestricted none true 0 == [0]

#print axioms solve
#print axioms ordered
#print axioms charged
#print axioms natural
#print axioms deferred
#print axioms retained
end No.AffineView.Square
