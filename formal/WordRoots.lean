import WordWindow

/- The exact product branch from affine.rs. Both candidates remain
   in the first input's coordinates. Bounds, holes and duplicate tests
   all use addresses in the same live store. -/
namespace No.WordPool.Product
open SharedCalc.Pooled Centered AffineView SignedText

def Reads (s : Store) : Option Word → Option Int → Prop
  | none,none => True
  | some w,some x => Live s w x
  | _,_ => False

def Aligned (s : Store) (ws : List Word) (xs : List Int) :=
  ∀ i : Nat, Reads s ws[i]? xs[i]?

structure Region where
  low : Option Word
  high : Option Word
  excluded : List Word

structure Represents (s : Store) (r : Region) (d : Domain) : Prop where
  low : Reads s r.low d.low
  high : Reads s r.high d.high
  excluded : Aligned s r.excluded d.excluded

variable {h : Hash} {s t : Store} {r : Region} {d : Domain} {w : Word} {x : Int}

private theorem Reads.kept {a b} (ok : Reads s a b) (old : Preserves s.values t.values) :
    Reads t a b := by
  cases a <;> cases b <;> try contradiction
  · trivial
  · exact Holds.kept ok old

theorem Represents.kept (ok : Represents s r d) (old : Preserves s.values t.values) :
    Represents t r d :=
  ⟨ok.low.kept old,ok.high.kept old,fun i => (ok.excluded i).kept old⟩

private theorem Reads.origin {a b} (ok : Reads s a b) (live : History h s) (value : Live s w x) :
    a = some w ↔ b = some x := by
  cases a <;> cases b <;> try contradiction
  · simp
  · rw [Option.some.injEq,Option.some.injEq]
    exact SharedCalc.Pooled.same live ok value

theorem Aligned.member {ws xs} (ok : Aligned s ws xs) (live : History h s)
    (value : Live s w x) : w ∈ ws ↔ x ∈ xs := by
  rw [List.mem_iff_getElem?,List.mem_iff_getElem?]
  exact exists_congr fun i => (ok i).origin live value

def bound (s : Store) (w : Word) (low : Bool) : Option Word → Option Bool
  | none => some true
  | some y => (if low then Arithmetic.lessSigned s w y else Arithmetic.lessSigned s y w).map (!·)

private theorem bound_eq {a b} (ok : Reads s a b) (live : History h s)
    (value : Live s w x) (low : Bool) :
    bound s w low a = some (decide (∀ y ∈ b, if low then y ≤ x else x ≤ y)) := by
  cases a <;> cases b <;> try contradiction
  · simp [bound]
  · cases low <;> simp [bound,Centered.less live value ok,Centered.less live ok value] <;>
      apply Bool.eq_iff_iff.mpr <;> simp

def allows (s : Store) (r : Region) (w : Word) : Option Bool := do
  unless ← bound s w true r.low do return false
  unless ← bound s w false r.high do return false
  return !r.excluded.contains w

private instance (d : Domain) (x : Int) : Decidable (d.allows x) := by
  unfold Domain.allows;infer_instance

theorem allows_eq (ok : Represents s r d) (live : History h s) (value : Live s w x) :
    allows s r w = some (decide (d.allows x)) := by
  rw [allows,bound_eq ok.low live value,bound_eq ok.high live value]
  have excluded : r.excluded.contains w = decide (x ∈ d.excluded) :=
    Bool.eq_iff_iff.mpr (by simp [ok.excluded.member live value])
  simp only [bind,Option.bind,pure,Domain.allows,excluded,Bool.decide_and,decide_not,if_false,
    if_true,Bool.false_eq_true]
  cases decide (∀ l ∈ d.low, l ≤ x) <;> cases decide (∀ h ∈ d.high, x ≤ h) <;> rfl

-- The two stored words are the center u and discriminant D.
-- A translation uses the opposite offset for the center. A reflected
-- view is its own inverse. Evaluating either at zero adds no shift.
def origin (h : Hash) (s : Store) (reflected : Bool) (offset : Word) :=
  if reflected then operation h s .sub offset (single 0)
  else do
    let (n,t) ← operation h s .sub (single 0) offset
    operation h t .add n (single 0)

private theorem origin_ok (live : History h s) (room : s.values.size + 2 ≤ radix)
    {f : View} (offset : Live s w f.offset) :
    ∃ u t, origin h s f.reflected w = some (u,t) ∧
      Live t u (f.inverse.eval 0) ∧ Growth h s t 2 := by
  have zero : Live s (single 0) 0 := literal _ _
  rw [origin]
  split
  · next reflected =>
    obtain ⟨u,t,step,got,more⟩ := applied live (by omega) .sub offset zero
    exact ⟨u,t,step,by simpa [Op.eval,View.inverse,View.eval,reflected] using got,
      ⟨more.live,more.same,more.monotone,Nat.le_trans more.limit (by omega),more.rewind⟩⟩
  · next shifted =>
    obtain ⟨n,t,step,got,more⟩ := applied live (by omega) .sub zero offset
    have limit := more.limit
    obtain ⟨u,q,second,result,extra⟩ := applied more.live (by omega) .add got (zero.kept more.same)
    exact ⟨u,q,by simp [step,second],by
      simpa [Op.eval,View.inverse,View.eval,shifted] using result,more.compose extra⟩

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
    (region : Represents s r d) {u y : Word} {center delta}
    (origin : Live s u center) (shift : Live s y delta) :
    ∃ a t, candidate h s r u y = some (a,t) ∧
      Reads t a (half d (delta+center)) ∧ Growth h s t 4 := by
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
        by simpa [half,even,keep,Reads] using good,grow⟩
    · exact ⟨none,b,by simp [candidate,first,second,exact.mpr even,allowed,keep],
        by simp [half,keep,Reads],grow⟩
  · exact ⟨none,b,by simp [candidate,first,second,mt exact.mp even],by simp [half,even,Reads],grow⟩

private def combine {α} [DecidableEq α] (a b : Option α) : List α :=
  if a = b then a.toList else a.toList ++ b.toList

private theorem joined {α} [DecidableEq α] (a b : Option α) (x) :
    x ∈ combine a b ↔ a = some x ∨ b = some x := by
  by_cases same : a = b <;> simp [combine,same]

private theorem aligned {a b l u} (ok : History h s)
    (first : Reads s a l) (second : Reads s b u) :
    Aligned s (combine a b) (combine l u) := by
  intro i
  cases a <;> cases l <;> cases b <;> cases u <;> try contradiction
  · simp [combine,Reads]
  · cases i <;> simp [combine,Reads] <;> exact second
  · cases i <;> simp [combine,Reads] <;> exact first
  · have eq := SharedCalc.Pooled.same ok first second
    dsimp only at eq
    match i with
    | 0 | 1 | _+2 =>
      simp only [combine,Option.some.injEq,eq]
      split <;> simp [Reads] <;> first | exact first | exact second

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
    (region : Represents s r d) :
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
      by intro i;simp [Reads],by decide,List.Pairwise.nil,?_⟩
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

#print axioms Represents.kept
#print axioms Aligned.member
#print axioms allows_eq
#print axioms discriminant_ok
#print axioms candidate_ok
#print axioms roots
end No.WordPool.Product
