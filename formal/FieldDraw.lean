import SingleRun

/- Ideal conditional draws for field/fold.rs and field/deep.rs.
   A raw word denotes the little-endian integer read from 32 bytes.
   Freshness at each surviving history is an assumption about ideal
   words. We assume the Rust canonical test is equivalent to < q
   and conversion implements Encoding.cast. We do not model the XOF,
   byte decoder, Montgomery code or termination of the inner loop. -/
namespace No.FieldDraw
open Classical Distance FreshDraw SingleRun
variable {Ω α : Type} {F : Type} [Lean.Grind.Field F] {q n : Nat} {s : List Ω}

abbrev Raw := Fin (2^256)

-- Clearing the two high bits in byte 31 retains the low 254 bits.
def mask (x : Raw) : Nat := x.val &&& (2^254-1)

private theorem fit {xs : List α} (unique : xs.Nodup) (code : α → Nat)
    {m : Nat} (small : ∀ a ∈ xs, code a < m)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, code a = code b → a = b) : xs.length ≤ m := by
  have one (a : α) (ha : a ∈ xs) : 1 ≤ count (List.range m) (fun i => code a = i) := by
    rw [← filter_count]
    exact List.length_pos_of_mem (a:=code a)
      (List.mem_filter.mpr ⟨List.mem_range.mpr (small a ha),by simp⟩)
  have lo := sum_lower (P:=fun _ => True) (xs:=xs) (fun a ha _ => one a ha)
  rw [← filter_count,List.filter_eq_self.mpr (by simp),Nat.mul_one,
    exchange xs (List.range m) (fun a i => code a = i)] at lo
  have hi := sum_upper (xs:=List.range m) (f:=fun i => count xs (fun a => code a = i))
    (r:=1) (fun _ _ => Distance.unique unique fun a ha b hb x y => inj a ha b hb (x.trans y.symm))
  simpa using Nat.le_trans lo hi

theorem masked {w : Ω → Raw} (law : Fresh s w (2^256)) :
    Fresh s (fun ω => mask (w ω)) (2^254) := by
  intro x
  have few : ∀ xs : List Raw, xs.Nodup → (∀ a ∈ xs, mask a = x) → xs.length ≤ 4 := by
    intro xs nd ok
    apply fit nd (fun a => a.val / 2^254)
    · intro a _
      have := a.isLt
      omega
    intro a ha b hb eq
    have same := (ok a ha).trans (ok b hb).symm
    simp only [mask,Nat.and_two_pow_sub_one_eq_mod] at same
    apply Fin.ext
    omega
  have mass := rare (bad:=fun a => mask a = x) law few
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [← Nat.mul_assoc]
  exact mass

noncomputable def keep (s : List Ω) (ok : Ω → Prop) := s.filter fun ω => decide (ok ω)
noncomputable def drop (s : List Ω) (ok : Ω → Prop) := s.filter fun ω => !decide (ok ω)

private theorem partition (s : List Ω) (ok : Ω → Prop) :
    s.Perm (keep s ok ++ drop s ok) := (List.filter_append_perm _ _).symm

-- At most r representatives fail the test. Keep the original
-- population for the refusal bound before restricting the next law.
private theorem restrict {read : Ω → α} {d r : Nat} (pos : 0 < d)
    (law : Fresh s read d) (ok : Ω → Prop)
    (refuse : d * count s (fun ω => ¬ok ω) ≤ r * s.length) :
    Fresh (keep s ok) read (d-r) := by
  intro x
  have fewer : count (keep s ok) (fun ω => read ω = x) ≤ count s (fun ω => read ω = x) := by
    rw [← filter_count,← filter_count]
    exact List.Sublist.length_le (List.Sublist.filter _ List.filter_sublist)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ fewer) (law x)))
  rw [keep,filter_count,Nat.sub_mul]
  have split := congrArg (d * ·) (complement s ok)
  dsimp only at split
  rw [Nat.mul_add] at split
  omega

theorem noncanonical {w : Ω → Raw} (law : Fresh s w (2^256)) :
    2^254 * count s (fun ω => ¬mask (w ω) < q) ≤ (2^254-q) * s.length := by
  have bounded (x : Raw) : mask x < 2^254 := by
    rw [mask,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have mass := rare (bad:=fun a => ¬a < q ∧ a < 2^254) (limit:=2^254-q) (masked law)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (mono (fun ω _ h => And.intro h (bounded (w ω)))))
  apply mass
  intro xs nd bad
  apply fit nd (fun a => a - q)
  · intro a ha
    have := bad a ha
    omega
  intro a ha b hb eq
  have := bad a ha
  have := bad b hb
  omega

-- Encoding.eq makes the q integers 0,...,q-1 distinct in F, and every
-- possible reply is represented by one of them. For a q-element field
-- this exhausts F. The bound also holds in a larger ambient field.
theorem challenge (e : Air.Encoding F q) (cap : q ≤ 2^254)
    {w : Ω → Raw} (law : Fresh s w (2^256)) :
    Fresh (keep s (fun ω => mask (w ω) < q)) (fun ω => e.cast (mask (w ω))) q := by
  have refuse := noncanonical (q:=q) law
  have h := restrict (Nat.two_pow_pos _) (masked law) _ refuse
  rw [Nat.sub_sub_self cap] at h
  have lt (ω) (mem : ω ∈ keep s (fun t => mask (w t) < q)) : mask (w ω) < q := by
    simpa [keep] using (List.mem_filter.mp mem).2
  intro x
  by_cases hit : ∃ ω ∈ keep s (fun ω => mask (w ω) < q), e.cast (mask (w ω)) = x
  · obtain ⟨ω,mem,rfl⟩ := hit
    apply Nat.le_trans _ (h (mask (w ω)))
    apply Nat.mul_le_mul_left
    apply mono
    intro t ht eq
    have same := (e.eq _ _).mp eq
    rwa [Nat.mod_eq_of_lt (lt t ht),
      Nat.mod_eq_of_lt (lt ω mem)] at same
  rw [count_zero (fun ω mem eq => hit ⟨ω,mem,eq⟩),Nat.mul_zero]
  exact Nat.zero_le _

-- For size = 4*n, these are the three tests in outside_point.
def eligible (n : Nat) (shift u : F) :=
  u ≠ 0 ∧ u^n ≠ 1 ∧ u^(4*n) ≠ shift^(4*n)

private theorem powers {read : Ω → F} (law : Fresh s read q) (c : F) (pos : 0 < n) :
    q * count s (fun ω => (read ω)^n = c) ≤ n * s.length := by
  apply rare (bad:=fun a => a^n = c) law
  intro xs nd yes
  apply Nat.le_of_not_gt
  intro large
  have all := ((Polynomial.power n).sub (Polynomial.const n c)).zeros xs nd large
    (by intro x h; rw [yes x h]; grind)
  have a := all 0
  have b := all 1
  have unit (i : Nat) : (1:F)^i = 1 := by
    induction i with
    | zero => grind
    | succ i ih => rw [Lean.Grind.Semiring.pow_succ,ih]; grind
  rw [unit] at b
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [Lean.Grind.Semiring.pow_succ] at a
  grind

theorem excluded (shift : F) {read : Ω → F} (law : Fresh s read q)
    (pos : 0 < n) :
    q * count s (fun ω => ¬eligible n shift (read ω)) ≤ (1+5*n) * s.length := by
  have a := law 0
  have b := powers law 1 pos
  have c := powers (n:=4*n) law (shift^(4*n)) (by omega)
  have excluded (x : F) : ¬eligible n shift x ↔ x = 0 ∨ x^n = 1 ∨ x^(4*n) = shift^(4*n) := by
    unfold eligible; grind
  simp only [excluded]
  apply Nat.le_trans (Nat.mul_le_mul_left q (union s))
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  apply Nat.add_le_add a
  apply Nat.le_trans (Nat.mul_le_mul_left q (union s))
  rw [Nat.mul_add,show 5*n = n+4*n by omega,Nat.add_mul]
  exact Nat.add_le_add b c

theorem point (shift : F) {read : Ω → F} (law : Fresh s read q)
    (pos : 0 < n) (positive : 0 < q) :
    Fresh (keep s (fun ω => eligible n shift (read ω))) read (q-1-5*n) := by
  rw [Nat.sub_sub]
  apply restrict positive law
  exact excluded shift law pos

omit [Lean.Grind.Field F] in
private theorem join {l t : List Ω} {read : Ω → F} {d : Nat}
    (left : Fresh l read d) (right : Fresh t read d) : Fresh (l ++ t) read d := by
  intro x
  rw [Proximity.count_append,Nat.mul_add,List.length_append]
  exact Nat.add_le_add (left x) (right x)

omit [Lean.Grind.Field F] in
private theorem copy {a read : Ω → F} {d : Nat}
    (law : Fresh s a d) (same : ∀ ω ∈ s, read ω = a ω) : Fresh s read d := by
  intro x
  apply Nat.le_trans _ (law x)
  exact Nat.mul_le_mul_left _ (mono fun ω h eq => (same ω h).symm.trans eq)

-- Every finite prefix of the unbounded XOF loop. A prefix ending
-- before a canonical word contributes no accepted tapes at that depth.
-- The two output lists are completed and pending tapes respectively.
inductive Challenge (e : Air.Encoding F q) (read : Ω → F) :
    List Ω → List Ω → List Ω → Prop where
  | pending {s} : Challenge e read s [] s
  | draw {s yes no} (w : Ω → Raw) (law : Fresh s w (2^256))
      (same : ∀ ω ∈ keep s (fun t => mask (w t) < q), read ω = e.cast (mask (w ω)))
      (next : Challenge e read (drop s (fun t => mask (w t) < q)) yes no) :
      Challenge e read s (keep s (fun t => mask (w t) < q) ++ yes) no

theorem Challenge.bound {e : Air.Encoding F q} {read : Ω → F} {yes no}
    (cap : q ≤ 2^254) (tree : Challenge e read s yes no) :
    s.Perm (yes ++ no) ∧ Fresh yes read q := by
  induction tree with
  | pending => exact ⟨List.Perm.refl _,fun _ => Nat.le_refl _⟩
  | draw w law same _ ih =>
    refine ⟨?_,join (copy (challenge e cap law) same) ih.2⟩
    rw [List.append_assoc]
    exact (partition _ _).trans (List.Perm.append_left _ ih.1)

-- Only a completed field draw spends one of the 128 counters.
-- Tapes with an unfinished inner prefix or no counters left are
-- retained separately. Each recursive call needs its own fresh laws.
inductive Attempts (e : Air.Encoding F q) (n : Nat) (shift : F) (read : Ω → F) :
    Nat → List Ω → List Ω → List Ω → Prop where
  | exhausted {s} : Attempts e n shift read 0 s [] s
  | step {s done pending yes no left} (z : Ω → F)
      (draw : Challenge e z s done pending)
      (same : ∀ ω ∈ keep done (fun t => eligible n shift (z t)), read ω = z ω)
      (next : Attempts e n shift read left (drop done (fun t => eligible n shift (z t))) yes no) :
      Attempts e n shift read (left+1) s
        (keep done (fun t => eligible n shift (z t)) ++ yes) (no ++ pending)

theorem Attempts.bound {e : Air.Encoding F q} {read : Ω → F} {yes no shift left}
    (cap : q ≤ 2^254) (pos : 0 < n) (positive : 0 < q)
    (tree : Attempts e n shift read left s yes no) :
    s.Perm (yes ++ no) ∧ Fresh yes read (q-1-5*n) := by
  induction tree with
  | exhausted => exact ⟨List.Perm.refl _,fun _ => Nat.le_refl _⟩
  | step z draw same _ ih =>
    obtain ⟨all,law⟩ := draw.bound cap
    refine ⟨?_,join (copy (point _ law pos positive) same) ih.2⟩
    rw [← List.append_assoc, List.append_assoc (keep _ _)]
    exact all.trans (List.Perm.append_right _ ((partition _ _).trans
      (List.Perm.append_left _ ih.1)))

open Air SampledTrace Extraction
variable {gs : List Gate} {v : Values} {read : Ω → F} {out : Ω → Bool}

private theorem off (a : Table F n q gs v) (game : Reveal read (AfterPoint a out) s) :
    ∀ ω ∈ s, out ω = true →
      (read ω)^n ≠ 1 ∧ (∀ x ∈ Combined.domain a.pairs, x ≠ read ω) := by
  induction game with
  | split all _ _ l r =>
    intro ω h
    exact (List.mem_append.mp (all.mem_iff.mp h)).elim (l ω) (r ω)
  | answer same move =>
    intro ω h accept
    obtain ⟨claim,play⟩ := move
    rw [same ω h]
    split at play
    · next ok => exact ⟨ok.2.1,ok.2.2.1⟩
    · rw [play ω h] at accept
      contradiction

-- This is the heavy-point charge, before the later verifier stages.
-- AfterPoint checks exclusion from the actual extension domain. The
-- mass bound does not require identifying that domain with a coset.
-- Reject means an exhausted counter or an unfinished inner prefix has
-- no acceptance at this depth. We charge against the original tapes.
theorem outside (a : Table F n q gs v) {shift : F} {yes no}
    (cap : q ≤ 2^254) (pos : 0 < q)
    (checks : ∀ g ∈ gs, side v g) (ordinary : ¬FrequentAt gs v q)
    (tree : Attempts a.e n shift read 128 s yes no)
    (game : Reveal read (AfterPoint a out) yes) (refusal : Reject no out) :
    Outside a out yes ∧
    count s (fun ω => out ω = true) = count yes (fun ω => out ω = true) ∧
    (q-1-5*n) * count s (fun ω => out ω = true ∧
      Heavy n a.pairs a.t (read ω) (expected n a.rs a.w (read ω))) ≤ (n-1) * s.length := by
  obtain ⟨all,law⟩ := tree.bound cap (by have := a.domain.size; omega) pos
  have unchanged (P : Ω → Prop) (ok : ∀ ω, P ω → out ω = true) :
      count s P = count yes P := by
    rw [← filter_count,(all.filter _).length_eq,filter_count,Proximity.count_append,
      count_zero (xs:=no) (fun ω h hit => by have := ok ω hit; rw [refusal ω h] at this; contradiction),
      Nat.add_zero]
  refine ⟨⟨read,law,game⟩,unchanged _ (fun _ h => h),?_⟩
  rw [unchanged _ (fun _ h => h.1)]
  have mass := FreshDraw.outside (t:=a.t) ordinary a.e a.odd a.linked checks
    a.order a.idle a.roots a.arity a.domain law
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (show yes.length ≤ s.length by
    rw [all.length_eq,List.length_append]; omega))
  apply Nat.le_trans _ mass
  apply Nat.mul_le_mul_left
  apply mono
  intro ω h hit
  have ok := off a game ω h hit.1
  exact ⟨ok.1,ok.2,hit.2⟩

#print axioms masked
#print axioms challenge
#print axioms point
#print axioms Challenge.bound
#print axioms Attempts.bound
#print axioms outside
end No.FieldDraw
