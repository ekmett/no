import RetainedOpening
import CompareWidths
import FirstFailure

/- A fixed byte string supplies the integer input to the sampled-trace
   argument. Frequency is a hypothesis about many challenges to a fixed
   oracle. Authentication and transcript security are separate obligations. -/
namespace No.RetainedSound
open Record Compare RetainedRecord RetainedOpening
open Encoding (Bytes)

-- The field can change, but the bytes, omission policy and gate order
-- cannot. The function direct evaluates the three prescribed requests on those bytes.
def Frequent (K : Type) [Lean.Grind.Field K] (p : Plan) (b : Bytes) (q : Nat) :=
  let ring := compile p
  let c := CompareWidths.profile p
  ∃ (e : Air.Encoding K q) (n : Nat) (rs pad pairs us : List K) (t : K → Air.Row K),
    (2:K) ≠ 0 ∧ rs.length = (Residual.active (AffinePartition.residuals ring c.allow)).length ∧
    Extraction.Roots n (rs ++ pad) ∧ pairs.length = 2*n ∧
    Extraction.Domain n (Combined.domain pairs) ∧
    us.Nodup ∧ n ≤ us.length ∧
    (∀ u ∈ us, u^n ≠ 1 ∧ ∀ x ∈ Combined.domain pairs, x ≠ u) ∧
    ∀ u ∈ us, SampledTrace.Heavy n pairs t u
      (claims ring c.allow e.cast n rs u (direct ring c.allow c.bytes e.cast n rs u b))

def FrequentAt (p : Plan) (b : Bytes) (q : Nat) :=
  ∃ (K : Type) (field : Lean.Grind.Field K), @Frequent K field p b q

variable {p : Plan} {b : Bytes} {ins xs qs : List Nat}

-- Use the original compiled gate list for the modular conclusion.
-- All compiled side conditions are trivial, since comparisons were
-- replaced by equations involving the same reconstructed scratch.
theorem pass {q} (ok : Valid p)
    (read : reconstructWith (compile p) (CompareWidths.profile p) b = some (ins,xs))
    (frequent : FrequentAt p b q) :
    Bridge.Pass (compile p).gates (values xs) (fun i => values xs i % q) q := by
  obtain ⟨K,field,e,n,rs,pad,pairs,us,t,odd,count,roots,arity,dom,sep,many,away,heavy⟩ := frequent
  let ring := compile p
  let c := CompareWidths.profile p
  let gs := AffinePartition.residuals ring c.allow
  let w := e.cast ∘ values xs
  have room : (Residual.active gs).length ≤ n := by
    rw [← count,← roots.length,List.length_append]
    omega
  obtain ⟨prescribed,order⟩ := ForwardSweep.prescribe
    (rows := table ring c.allow w n) roots.distinct (by
      rw [roots.length]
      simp only [table,List.length_append,List.length_map,List.length_replicate]
      exact (Nat.add_sub_of_le room).symm)
  have valid : Air.Valid ((rs ++ pad).map prescribed) := by
    apply SampledTrace.valid_of_heavy (t:=t) odd roots arity dom sep many away
    intro u hu
    have outside := (away u hu).1
    have eq := reconstructed e read count roots prescribed order outside
    have expected : Extraction.expected n (rs ++ pad) prescribed u = _ :=
      funext fun j => Opening.eval (Extraction.column prescribed j) u roots.roots outside
    rw [expected,← eq]
    exact heavy u hu
  have link : Bridge.Linked ring.gates (values xs) (fun i => values xs i % q) q :=
    fun _ _ _ _ => rfl
  apply (Residual.split_pass_iff (AffinePartition.partition ring c.allow)
    (residualWith read).1 link).mpr
  have side := (compiledWith ok read).2.1
  let zeros := List.replicate (n - (Residual.active gs).length) (Air.idle (0:K) 0 0)
  refine (Air.trace_iff e (gs:=gs) (fun _ _ _ _ => rfl) zeros ?_).mpr ⟨side,?_⟩
  · intro r hr
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hr
    exact ⟨rfl,rfl⟩
  · have same : e.cast ∘ (fun i => values xs i % q) = w :=
      funext fun _ => (e.eq _ _).mpr (Nat.mod_mod _ _)
    rw [same,← Wiring.layout_agrees]
    rw [order] at valid
    exact valid

-- The first-failure scan in residual mode would assume every eligible
-- affine definition. Some are retained here, so charge the expanded
-- compiled plan, with no exact-definition premise.
theorem count (ok : Valid p)
    (read : reconstructWith (compile p) (CompareWidths.profile p) b = some (ins,xs))
    (bad : ¬(check p (ins.take (p.slots.count none)) = true ∧
      ins.drop (p.slots.count none) = witness (values (xs.take p.slots.length)) p.gates))
    (distinct : qs.Nodup) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, FrequentAt p b q) :
    qs.length ≤ FirstFailure.cap .expanded (compile p) := by
  have failed : check (compile p) ins = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    exact bad ((compiledWith ok read).2.2.mp ((residualWith read).2.mp accepted))
  obtain ⟨sep,large⟩ := Candidates.bounds distinct cert
  exact FirstFailure.accepted_count (m:=.expanded) (priorWith read).2.1 failed
    (by intro h; contradiction) sep large (fun q h => ⟨_,pass ok read (passes q h)⟩)

-- No original inputs or scratch values are supplied as premises.
theorem accepted (ok : Valid p)
    (len : b.length = (widths (compile p) (CompareWidths.profile p)).sum)
    (distinct : qs.Nodup) (cert : ∀ q ∈ qs, Candidates.Certified q)
    (passes : ∀ q ∈ qs, FrequentAt p b q)
    (many : FirstFailure.cap .expanded (compile p) < qs.length) :
    ∃ ins xs, reconstructWith (compile p) (CompareWidths.profile p) b = some (ins,xs) ∧
      check p (ins.take (p.slots.count none)) = true ∧
      ins.drop (p.slots.count none) = witness (values (xs.take p.slots.length)) p.gates := by
  obtain ⟨⟨ins,xs⟩,read⟩ := Option.isSome_iff_exists.mp (exact_sizeWith.mpr ⟨ok.compile,len⟩)
  refine ⟨ins,xs,read,?_⟩
  exact Classical.byContradiction fun bad =>
    Nat.not_le.mpr many (count ok read bad distinct cert passes)

-- Each payload has the right length. The second violates the source
-- comparison. The third has a valid source prefix but an incorrect slack.
private def ordered : Plan := ⟨16,[none,none],[.lt 0 1]⟩

#guard FirstFailure.cap .expanded (compile ordered) == 0
#guard Id.run do
  let r := compile ordered
  let c := CompareWidths.profile ordered
  for (b,source,compiled) in [([3,0,4,0,1,0,0,0],true,true),
      ([3,0,3,0,0,0,0,0],false,false),([3,0,4,0,1,0,1,0],true,false)] do
    let some (inputs,_) := reconstructWith r c b | return false
    if check ordered (inputs.take 2) != source || check r inputs != compiled then return false
  return true

#guard
  let p := Lowering.compile (Triangle.program 256)
  let r := compile p
  (widths r (CompareWidths.profile p)).sum == 10 &&
    FirstFailure.bits .expanded r == 512 && FirstFailure.cap .expanded r == 2

#print axioms pass
#print axioms count
#print axioms accepted
end No.RetainedSound
