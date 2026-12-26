import SingleRelease

/- Every possible continuation in the compiled observer asks only
   for keys in the proof's finite support. That support is needed
   for the equality of laws, never by the on-demand interpreter. -/
namespace No.SimulationCoverage
open NativeCalls NativeOwnership NativeLift
open SaltedBatch (Word Key)
open OrdinaryPrivacy (queries)
open ProtectedPrefix (Prefix height gold)
open SingleRelease (Source Space Index Allocated Logs)
variable {P : Record.Plan} {A B : Type} {p : Prefix} {support : NativeRaw.Support}
    {ks : List Key}

-- The manifest also covers the requested message when its address
-- belongs to a group with forced predecessors.
private theorem listed {m : Encoding.Bytes} {width : Nat}
    (known : Listed support ⟨.blake,m,width⟩) : (.blake,m) ∈ support := by
  unfold Listed at known
  dsimp only at known
  cases h : owner .blake m with
  | none => rw [h] at known; exact known rfl
  | some a =>
    rw [h] at known
    obtain ⟨ok,blake,group⟩ := canonical h
    have atEnd := List.mem_of_getLast? (forced_last blake)
    have inside := (blake_iff ok).mp (group.symm ▸ h)
    rw [group] at atEnd
    cases a <;> first | contradiction | exact known.2 _ atEnd _ inside

theorem asks {q : Request} {k : Key}
    (manifest : (ProtectedXof.Manifest.mk p.nonce (height P) (gold P) support ks).Covers)
    (known : Listed support q) (hit : RawPrivacy.key p P q = some k) : k ∈ ks := by
  rcases q with ⟨e,m,n⟩
  cases e with
  | shake => contradiction
  | blake =>
    by_cases empty : n = 0
    · subst n; contradiction
    have same : (if n = 0 then none else
        ProtectedOverlay.lookup p.nonce (height P) (gold P) m) = some k := hit
    rw [if_neg empty] at same
    exact manifest m k same (listed known)

theorem width (law : NativeJoint.Xof p.hash) {q : Request} {k : Key}
    (hit : RawPrivacy.key p P q = some k) (w : Word) :
    (RawPrivacy.answer p q w).length = q.width := by
  let o : SaltedOracle.Oracle := fun _ => w
  have eq := RawPrivacy.lookup p P law o q
  rw [hit] at eq
  exact (congrArg List.length eq.symm).trans
    ((ProtectedOverlay.xof _ _ _ _ o law).size _ _ _)

theorem translates (law : NativeJoint.Xof p.hash)
    (manifest : (ProtectedXof.Manifest.mk p.nonce (height P) (gold P) support ks).Covers)
    (t : Program A) (all : Covers support t) (n : Nat) :
    queries (RawPrivacy.translate p P t n) ⊆ ks := by
  induction t generalizing n with
  | done => exact List.nil_subset _
  | ask q next ih =>
    rw [RawPrivacy.translate]
    cases h : RawPrivacy.key p P q with
    | none =>
      simp only [RawPrivacy.post_queries]
      exact ih _ (all.2 _ (law.size _ _ _)) _
    | some k =>
      cases n with
      | zero => exact List.nil_subset _
      | succ n =>
        rw [queries]
        intro j mem
        rcases List.mem_cons.mp mem with rfl|later
        · exact asks manifest all.1 h
        obtain ⟨w,_,mem⟩ := List.mem_flatMap.mp later
        rw [RawPrivacy.post_queries] at mem
        exact ih _ (all.2 _ (width law h w)) n mem

theorem covered {c : Source P} {s : Space P} {i : Index} {a k}
    {before : Program B} {after : List Entry × B → RawPrivacy.Observer A}
    (f : RawManifest.Profile before after) (ok : Allocated c s a k) (hit : i ∈ s.indices)
    (logs : Logs f s) :
    OrdinaryPrivacy.Supported
      (RawPrivacy.compile (c.start i) P (after (before.run (c.start i).hash)) f.N)
      (s.keys i.2) := by
  intro v short
  rw [RawPrivacy.compile,RawPrivacy.post_queries]
  have law := (c.setup i).xof
  have valid := s.nonce i hit
  have cover := (ok.table _ valid).2
  have len : i.2.length = 32 := LateMask.draw_length valid
  have nonce : (c.start i).nonce = i.2 := by
    simp only [SingleRelease.Source.start,NativeMerkle.pin,dif_pos len]
  apply translates law _ _ (logs.2 _ law v short).1
  rw [nonce]
  exact fun m j h => (cover m j h).mp

#print axioms asks
#print axioms width
#print axioms translates
#print axioms covered
end No.SimulationCoverage
