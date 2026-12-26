import GoldRetry
import BoundedCRT

/- Deterministic coverage by certified characteristics. Use one fixed
   early profile and pin for every projection. The fields, their order and the
   completed attempts may all be chosen after observing the cache. -/
namespace No.GoldCRT
open Record RetainedRecord GoldSample GoldTrial LinkedTrial LinkedRetry
open Projection (product)

def bits (P : Plan) :=
  min (RetainedBound.bits (Compare.compile P) (CompareWidths.profile P))
    (FirstFailure.bits .expanded (Compare.compile P))

variable {P : Plan} {qs : List Nat}

theorem capacity (large : ∀ q ∈ qs, 2^253 ≤ q) (many : cap P < qs.length) :
    2^bits P ≤ product qs := by
  apply BoundedCRT.capacity (by decide : 0 < 253) large
  unfold cap RetainedBound.cap FirstFailure.cap at many
  unfold bits
  omega

-- The full product can meet the bound even when a calculation using
-- only the minimum prime size would require another prime.
theorem exact {b : Encoding.Bytes} {ins xs : List Nat}
    (read : reconstructWith (Compare.compile P) (CompareWidths.profile P) b = some (ins,xs))
    (live : qs ≠ []) (sep : qs.Pairwise Nat.Coprime) (enough : 2^bits P ≤ product qs)
    (passes : ∀ q ∈ qs, ∃ f, Bridge.Pass (Compare.compile P).gates (values xs) f q) :
    check (Compare.compile P) ins = true := by
  unfold bits at enough
  rcases Nat.le_total (RetainedBound.bits (Compare.compile P) (CompareWidths.profile P))
      (FirstFailure.bits .expanded (Compare.compile P)) with retained | prefixBound
  · rw [Nat.min_eq_left retained] at enough
    apply (residualWith read).2.mpr
    apply (BoundedCRT.of_bound live sep (RetainedBound.residual read) enough).mpr
    intro q mem
    obtain ⟨f,pass⟩ := passes q mem
    exact ⟨f,(Residual.split_pass_iff (AffinePartition.partition _ _)
      (residualWith read).1 pass.1).mp pass⟩
  · rw [Nat.min_eq_right prefixBound] at enough
    cases fail : check (Compare.compile P) ins with
    | true => rfl
    | false =>
      obtain ⟨g,_,_,small,test⟩ := FirstFailure.first (m:=.expanded) (priorWith read).2.1
        fail (by intro h; contradiction)
      have all (q) (mem : q ∈ qs) :
          0 < Bridge.residual (values xs) g ∧ q ∣ Bridge.residual (values xs) g := by
        obtain ⟨f,pass⟩ := passes q mem
        exact test q f pass
      obtain ⟨q,mem⟩ := qs.exists_mem_of_ne_nil live
      exact False.elim (Nat.ne_of_gt (all q mem).1
        (BoundedCRT.zero sep (Nat.lt_of_lt_of_le small enough) fun p hp => (all p hp).2))

variable {F Ω : Type} [Lean.Grind.Field F] {e : Air.Encoding F Goldilocks.p}
  {mode : GoldSample.Mode} {h N : Nat} {first : First F} {log : History (GoldRetry.params mode P h N)}

-- No candidate request is required. Selection itself certifies the
-- characteristic. The table and outside draw still precede batching.
def Projected (e : Air.Encoding F Goldilocks.p) (mode : GoldSample.Mode) (P : Plan) (h N : Nat)
    (log : History (GoldRetry.params mode P h N)) (first : First F) (q : Nat) :=
  GoldRetry.AcceptedWith e mode P h N log first (fun _ sel => sel.field.q = q)

set_option exponentiation.threshold 520 in
theorem frequent {q : Nat} (safe : Safe log)
    (game : Projected e mode P h N log first q) :
    ∃ sel : NativeProjection.Selection, sel.field.q = q ∧ Trials e mode P h first sel := by
  obtain ⟨m,sel,L,u,msg,rfl,point,eligible,eq,late,early⟩ := game
  apply GoldTrial.trials (Ω:=Unit) (N:=N) (m:=m)
  apply Classical.byContradiction
  intro ordinary
  have heavy := safe.heavy (i:=.late) L.arity
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) L.dom.size) late
  exact safe.read point ⟨ordinary,eligible,msg,⟨msg.2,GoldRetry.sampled safe early,eq⟩,heavy⟩

-- Require a nonempty distinct set of certified moduli. Either the
-- public count or the actual product can certify sufficient coverage.
def Enough (P : Plan) (qs : List Nat) :=
  cap P < qs.length ∨ (qs ≠ [] ∧ 2^bits P ≤ product qs)

theorem enough_iff (large : ∀ q ∈ qs, 2^253 ≤ q) :
    Enough P qs ↔ qs ≠ [] ∧ 2^bits P ≤ product qs := by
  constructor
  · rintro (count | bound)
    · exact ⟨fun eq => Nat.not_lt_zero _ (eq ▸ count),capacity large count⟩
    · exact bound
  · exact Or.inr

def Accepted (e : Air.Encoding F Goldilocks.p) (mode : GoldSample.Mode) (P : Plan) (h N : Nat)
    (log : History (GoldRetry.params mode P h N)) (first : First F) :=
  ∃ qs, qs.Nodup ∧ Enough P qs ∧ ∀ q ∈ qs, Projected e mode P h N log first q

theorem counted (distinct : qs.Nodup) (many : cap P < qs.length)
    (checks : ∀ q ∈ qs, Projected e mode P h N log first q) : Accepted e mode P h N log first :=
  ⟨qs,distinct,.inl many,checks⟩

theorem source (ok : Valid P) (header : Encoding.Bytes) (limit : bytes P h ≤ 2^20)
    (fits : mode.width (bytes P h) < 2^30)
    (safe : Safe log) (game : Accepted e mode P h N log first) :
    GoldSound.Source e P h header (prior e mode P h first) := by
  obtain ⟨qs,distinct,enough,checks⟩ := game
  have cert (q) (mem : q ∈ qs) : Candidates.Certified q := by
    obtain ⟨sel,rfl,_⟩ := frequent safe (checks q mem)
    exact MaskedSound.selection sel
  obtain ⟨sep,large⟩ := Candidates.bounds distinct cert
  have coverage := (enough_iff large).mp enough
  obtain ⟨q,mem⟩ := qs.exists_mem_of_ne_nil coverage.1
  obtain ⟨_,_,trial⟩ := frequent safe (checks q mem)
  obtain ⟨b,x,bits,hit,_⟩ := GoldSample.coherent ok header limit fits trial
  have read := GoldOpening.retained hit
  refine ⟨b,x,bits,hit,(compiledWith ok read).2.2.mp ((residualWith read).2.mp ?_)⟩
  apply exact read coverage.1 sep coverage.2
  intro q hq
  obtain ⟨sel,rfl,pass⟩ := frequent safe (checks q hq)
  exact ⟨_,GoldSound.pass ok hit bits (by unfold bytes at limit; omega) (runs limit fits pass)⟩

variable {z : List Stage} {tapes : List Ω} {result : Ω → History (GoldRetry.params mode P h N)}

def cost (p : Parameters) (z : List Stage) :=
  z.count .outside * price p .outside + sideCost p z .late + sideCost p z .early

-- The stage caps include failed and abandoned attempts across all
-- primes. No random prime choice or candidate charge enters this rate.
theorem sound (e : Air.Encoding F Goldilocks.p)
    (ok : Valid P) (header : Encoding.Bytes) (limit : bytes P h ≤ 2^20)
    (fits : mode.width (bytes P h) < 2^30)
    (positive : 0 < N) (room : 0 < outsideSize (rows P h))
    (noDraw : Stage.candidate ∉ z) (search : Search z tapes result) :
    let p := GoldRetry.params mode P h N
    p.den * Distance.count tapes (fun ω =>
      ∃ first, Accepted e mode P h N (result ω) first ∧
        ¬ GoldSound.Source e P h header (prior e mode P h first)) ≤
      cost p z * tapes.length := by
  have bound := unsafe_bound positive room search
  rw [total_eq,List.count_eq_zero_of_not_mem noDraw,Nat.zero_mul,Nat.zero_add] at bound
  apply Nat.le_trans _ bound
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨_,game,bad⟩ safe
  exact bad (source ok header limit fits safe game)

-- A multiplication with no earlier constraints can consume two full
-- input widths. At width 256 the count test asks for three
-- different moduli. At width 1024 it asks for nine.
#guard
  let report := fun w =>
    let p : Plan := ⟨w,[none,none,none],[.mul 0 1 2]⟩
    (bits p,cap p+1)
  report 256 == (512,3) && report 1024 == (2048,9)

#print axioms capacity
#print axioms exact
#print axioms frequent
#print axioms enough_iff
#print axioms source
#print axioms sound
end No.GoldCRT
