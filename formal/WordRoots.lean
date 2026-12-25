import WordViews
import IntegerRoot

/- The exact product branch from affine.rs. Both candidates remain
   in the first input's coordinates. Bounds, holes and duplicate tests
   all use addresses in the same live store. -/
namespace No.WordPool.Product
open SharedCalc.Pooled Centered Views AffineView SignedText

variable {h : Hash} {s : Store} {r : Region} {d : Domain} {w : Word} {x : Int}

-- The two stored words are the center u and discriminant D.
-- A translation uses the opposite offset for the center. A reflected
-- view is its own inverse. Evaluating either at zero adds no shift.
def origin (h : Hash) (s : Store) (reflected : Bool) (offset : Word) := do
  let (n,t) ← inverse h s reflected offset
  Views.eval h t reflected n (single 0)

theorem origin_ok (live : History h s) (room : s.values.size + 2 ≤ radix)
    {f : View} (offset : Live s w f.offset) :
    ∃ u t, origin h s f.reflected w = some (u,t) ∧
      Live t u (f.inverse.eval 0) ∧ Growth h s t 2 := by
  obtain ⟨n,t,first,seen,more⟩ := inverse_ok live (by omega) offset
  have limit := more.limit
  obtain ⟨u,q,second,result,extra⟩ := eval_ok more.live (by omega) seen (literal t 0)
  change Views.eval h t f.reflected n (single 0) = some (u,q) at second
  exact ⟨u,q,by simp [origin,first,second],result,more.compose extra⟩

def discriminant (h : Hash) (s : Store) (reflected : Bool) (offset target : Word) := do
  let (u,t) ← origin h s reflected offset
  let (square,v) ← operation h t .mul u u
  let (four,q) ← operation h v .mul target (single 4)
  let (disc,last) ← operation h q (if reflected then .sub else .add) square four
  return (u,disc,last)

theorem discriminant_ok (live : History h s) (room : s.values.size + 5 ≤ radix)
    {f : View} (offset : Live s w f.offset) {output z} (target : Live s output z) :
    ∃ u disc t, discriminant h s f.reflected w output = some (u,disc,t) ∧
      Live t u (f.inverse.eval 0) ∧ Live t disc (f.discriminant z) ∧ Growth h s t 5 := by
  obtain ⟨u,t,orig,held,one⟩ := origin_ok live (by omega) offset
  have size := one.limit
  obtain ⟨sq,v,first,power,two⟩ := applied one.live (by omega) .mul held held
  have stage := one.compose two
  have next := stage.limit
  have unit : Live v (single 4) 4 := literal _ _
  obtain ⟨four,q,second,scale,three⟩ := applied two.live (by omega) .mul (target.kept stage.same) unit
  have later := stage.compose three
  have count := later.limit
  obtain ⟨disc,last,third,result,finish⟩ := applied three.live (by omega)
    (if f.reflected then .sub else .add) (power.kept three.same) scale
  refine ⟨u,disc,last,by simp [discriminant,orig,first,second,third],
    held.kept ((two.compose three).compose finish).same,?_,later.compose finish⟩
  have eq : (if f.reflected then Op.sub else Op.add).eval
      (Op.mul.eval (f.inverse.eval 0) (f.inverse.eval 0)) (Op.mul.eval z 4) = f.discriminant z := by
    cases flag : f.reflected <;> simp [Op.eval,View.discriminant,flag] <;> omega
  exact eq ▸ result

private def half (d : Domain) (n : Int) : Option Int :=
  if n%2 = 0 ∧ d.allows (n/2) then some (n/2) else none

private theorem half_iff (d : Domain) (x n : Int) :
    half d n = some x ↔ d.allows x ∧ 2*x = n := by
  rw [half]
  by_cases even : n%2 = 0
  · split
    · next yes =>
      have eq : n/2 = x ↔ 2*x = n := by omega
      rw [Option.some.injEq]
      constructor
      · rintro rfl;exact ⟨yes.2,by omega⟩
      · exact fun h => eq.mpr h.2
    · next no =>
      have : ¬(d.allows x ∧ 2*x = n) := by
        rintro ⟨ok,e⟩
        exact no ⟨even,by rwa [show n/2 = x by omega]⟩
      simp [this]
  · simp [even,show 2*x ≠ n by omega]

def candidate (h : Hash) (s : Store) (r : Region) (center delta : Word) :
    Option (Option Word × Store) := do
  let (numerator,t) ← operation h s .add delta center
  let (x,rem,u) ← Arithmetic.divide Binary.wide h t numerator (single 2)
  if rem = single 0 then
    let keep ← allows u r x
    return (if keep then some x else none,u)
  else return (none,u)

theorem candidate_ok (live : History h s) (room : s.values.size + 4 ≤ radix)
    (region : Views.Represents s r d) {u y : Word} {center delta}
    (origin : Live s u center) (shift : Live s y delta) :
    ∃ a t, candidate h s r u y = some (a,t) ∧
      Views.Reads t a (half d (delta+center)) ∧ Growth h s t 4 := by
  obtain ⟨n,t,first,sum,one⟩ := applied live (by omega) .add shift origin
  have q := one.limit
  have two : Live t (single 2) 2 := literal _ _
  obtain ⟨a,rest,b,second,value,rem,last⟩ := divided one.live (by omega) sum two (by decide)
  have grow := one.compose last
  have zero : Live b (single 0) 0 := literal _ _
  have exact : rest = single 0 ↔ (delta+center)%2 = 0 := SharedCalc.Pooled.same grow.live rem zero
  have good : Live b a ((delta+center)/2) := value
  have allowed := allows_eq (region.kept grow.same) grow.live good
  by_cases even : (delta+center)%2 = 0
  · by_cases keep : d.allows ((delta+center)/2)
    · exact ⟨some a,b,by simp [candidate,first,second,exact.mpr even,allowed,keep],
        by simpa [half,even,keep,Views.Reads] using good,grow⟩
    · exact ⟨none,b,by simp [candidate,first,second,exact.mpr even,allowed,keep],
        by simp [half,keep,Views.Reads],grow⟩
  · exact ⟨none,b,by simp [candidate,first,second,mt exact.mp even],by simp [half,even,Views.Reads],grow⟩

private def combine {α} [DecidableEq α] (a b : Option α) : List α :=
  if a = b then a.toList else a.toList ++ b.toList

private theorem joined {α} [DecidableEq α] (a b : Option α) (x) :
    x ∈ combine a b ↔ a = some x ∨ b = some x := by
  by_cases same : a = b <;> simp [combine,same]

private theorem aligned {a b l u} (ok : History h s)
    (first : Views.Reads s a l) (second : Views.Reads s b u) :
    Aligned s (combine a b) (combine l u) := by
  intro i
  cases a <;> cases l <;> cases b <;> cases u <;> try contradiction
  · simp [combine,Views.Reads]
  · cases i <;> simp [combine,Views.Reads] <;> exact second
  · cases i <;> simp [combine,Views.Reads] <;> exact first
  · have eq := SharedCalc.Pooled.same ok first second
    dsimp only at eq
    match i with
    | 0 | 1 | _+2 =>
      simp only [combine,Option.some.injEq,eq]
      split <;> simp [Views.Reads] <;> first | exact first | exact second

private theorem ordered (d : Domain) (c rad : Int) (pos : 0 ≤ rad) :
    let xs := combine (half d (-rad+c)) (half d (rad+c))
    xs.length ≤ 2 ∧ xs.Pairwise (· < ·) := by
  dsimp only
  cases a : half d (-rad+c) <;> cases b : half d (rad+c) <;>
    try simp [combine]
  obtain ⟨_,first⟩ := (half_iff ..).mp a
  obtain ⟨_,second⟩ := (half_iff ..).mp b
  split <;> simp <;> omega

private theorem square {D : Int} (hit : ∃ n : Nat, D = (n*n : Nat)) :
    0 ≤ ScalarBounds.radius D ∧ D = ScalarBounds.radius D * ScalarBounds.radius D := by
  obtain ⟨n,rfl⟩ := hit
  have pos : 0 ≤ ((n*n : Nat) : Int) := by omega
  have first := (ScalarBounds.radius_iff n pos).mp (by simp)
  have bound := (ScalarBounds.radius_iff (ScalarBounds.radius ((n*n : Nat) : Int)) pos).mpr
    (by omega)
  have rev := Int.mul_le_mul first.2 first.2 (by omega) (by omega)
  rw [← Int.natCast_mul] at rev
  exact ⟨by omega,Int.le_antisymm rev bound⟩

def run (h : Hash) (s : Store) (reflected : Bool) (offset : Word) (r : Region) (z : Word) :
    Option (List Word × Store) := do
  let (u,disc,t) ← discriminant h s reflected offset z
  match Root.solve h t disc true with
  | none => return ([],t)
  | some (rad,v) =>
    let (neg,q) ← operation h v .sub (single 0) rad
    let (first,p) ← candidate h q r u neg
    let (second,last) ← candidate h p r u rad
    return (combine first second,last)

-- All and only admissible *original* coordinates in strict order. The
-- two sign choices at a repeated root collapse to a single word.
theorem roots (ok : History h s) (room : s.values.size + 15 ≤ radix)
    {f : View} (offset : Live s w f.offset) {output z} (target : Live s output z)
    (region : Views.Represents s r d) :
    ∃ ws xs t, run h s f.reflected w r output = some (ws,t) ∧ Growth h s t 15 ∧
      Aligned t ws xs ∧ xs.length ≤ 2 ∧ xs.Pairwise (· < ·) ∧
      ∀ x, x ∈ xs ↔ d.allows x ∧ x*f.eval x = z := by
  obtain ⟨u,disc,t,made,center,held,stage⟩ := discriminant_ok ok (by omega) offset target
  have capacity := stage.limit
  obtain ⟨_,c,seen,eq⟩ := held
  have value : c.value = f.discriminant z := congrArg Prod.fst eq
  rw [run,made]
  simp only [bind,Option.bind]
  cases solved : Root.solve h t disc true with
  | none =>
    refine ⟨[],[],t,rfl,⟨stage.live,stage.same,stage.monotone,by omega,stage.rewind⟩,
      by intro i;simp [Views.Reads],by decide,List.Pairwise.nil,?_⟩
    intro x
    simp only [List.not_mem_nil,false_iff,not_and]
    intro _ product
    have witness := (f.square_iff x z).mp product
    rw [Root.solve_eq stage.live seen,value,← witness,← Int.natAbs_mul_self] at solved
    split at solved
    · contradiction
    · next impossible => exact impossible ⟨by omega,fun _ => ⟨_,rfl⟩⟩
  | some answer =>
    obtain ⟨rad,v⟩ := answer
    have hit : ∃ n : Nat, f.discriminant z = (n*n : Nat) := by
      rw [Root.solve_eq stage.live seen,value] at solved
      split at solved
      · next yes => exact yes.2 rfl
      · contradiction
    obtain ⟨nonnegative,perfect⟩ := square hit
    obtain ⟨one,radius⟩ := Root.issued stage.live (by omega) seen solved
    rw [value] at radius
    have size := one.limit
    obtain ⟨neg,q,minus,delta,two⟩ := applied one.live (by omega) .sub (literal v 0) radius
    have opposite : Live q neg (-ScalarBounds.radius (f.discriminant z)) := by
      simpa [Op.eval] using delta
    have shift := one.compose two
    have next := stage.compose shift
    have limit := next.limit
    obtain ⟨a,p,first,lo,three⟩ := candidate_ok two.live (by omega) (region.kept next.same)
      (center.kept shift.same) opposite
    have grew := next.compose three
    have space := grew.limit
    obtain ⟨b,last,second,hi,four⟩ := candidate_ok three.live (by omega) (region.kept grew.same)
      (center.kept (shift.compose three).same) (radius.kept (two.compose three).same)
    obtain ⟨bound,order⟩ := ordered d (f.inverse.eval 0) _ nonnegative
    refine ⟨_,_,last,by simp [minus,first,second],grew.compose four,
      aligned four.live (lo.kept four.same) hi,bound,order,?_⟩
    intro x
    rw [joined,half_iff,half_iff,f.roots_iff _ _ _ perfect]
    constructor
    · rintro (⟨left,h⟩|⟨left,h⟩) <;> exact ⟨left,by omega⟩
    · rintro ⟨left,h|h⟩
      · exact Or.inl ⟨left,by omega⟩
      · exact Or.inr ⟨left,by omega⟩

#print axioms discriminant_ok
#print axioms candidate_ok
#print axioms roots
end No.WordPool.Product
