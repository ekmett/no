import SingleRelease
import GoldOutputSupport

/- Finite dependence of the honest source writer, including aborts.
   Fix just the bytes of the manifest up to the stated width. The
   prover and both observers may share any coherent extension. -/
namespace No.SingleRelease
open Encoding NativeCalls
open ProtectedPrefix (Prefix field outside word)
open ProtectedOracle (Instance parents)
open ProtectedCausal (Tape base)
open OrdinaryPrivacy (Setup RecordInput prior)
open PublicSupport (Agree)
open NativeFri (Suite)
open SaltedBatch (Word Salts)
open SaltedOracle (Oracle)
noncomputable section

variable {P : Record.Plan} {p : Prefix} {full : Suite}
    (d : Setup p P) (e : Setup {p with hash := full} P) (w : RecordInput P)
    (t : Tape P) (salt : Salts)

private theorem nodes (nonce : p.nonce.length = 32) (agree : Agree 128 p.hash full) :
    parents {p with hash := full} = parents p := by
  funext tag left right
  let m := "No/gold/salted-node/v3".toUTF8.data.toList ++
    (p.nonce ++ [tag.stage.toUInt8,tag.purpose.toUInt8]) ++ (word left ++ word right)
  have short : m.length ≤ 128 := by
    simp only [m,List.length_append,List.length_cons,nonce,word,little_length]
    decide
  exact congrArg (fun b => (⟨decode b % 2^256,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Word))
    (agree.b3 m 32 short (by decide))

private def Written (p : Prefix) (full : Suite) (limit : ProtectedSetup.Limits P) :=
  ∀ {sel : NativeProjection.Selection} {u : LinkedComplete.Field sel}
    (ok : ProtectedSetup.Chosen P sel u) z data roots input coins,
    GoldHonest.output {p with hash:=full} limit ok z data roots input coins =
      GoldHonest.output p limit ok z data roots input coins

private theorem step {A B : Type} {x y : Option A} {f g : A → Option B}
    (same : x = y) (next : ∀ a, f a = g a) : (x >>= f) = (y >>= g) := by
  rw [same,funext next]

private theorem issue (h : Written p full d.plan.limits)
    (first : ∀ b, field {p with hash := full} P b = field p P b)
    (second : ∀ s b x y, outside {p with hash := full} P s b x y = outside p P s b x y)
    (node : parents {p with hash := full} = parents p)
    (labels : Salts) (o : Oracle) :
    (prior e w t salt).issue labels o = (prior d w t salt).issue labels o := by
  unfold Instance.issue
  simp only [node]
  refine step (first _) (fun sel => ?_)
  refine step (second sel _ _ _) (fun u => ?_)
  split
  · rename_i yes
    exact h yes _ _ _ _ _
  · rfl

private theorem same_rows
    (first : ∀ b, field {p with hash := full} P b = field p P b)
    (second : ∀ s b x y, outside {p with hash := full} P s b x y = outside p P s b x y)
    (node : parents {p with hash := full} = parents p) :
    (prior e w t salt).rows = (prior d w t salt).rows := by
  unfold Instance.rows
  rw [node]
  exact ProtectedCausal.congruent p d.plan.limits d.nonce w.r (prior d w t salt).valid
    t (parents p) full first second

private theorem produce (h : Written p full d.plan.limits)
    (first : ∀ b, field {p with hash := full} P b = field p P b)
    (second : ∀ s b x y, outside {p with hash := full} P s b x y = outside p P s b x y)
    (node : parents {p with hash := full} = parents p) (o : Oracle) :
    (prior e w t salt).ordinary o = (prior d w t salt).ordinary o := by
  have equal : (prior e w t salt).labels o = (prior d w t salt).labels o := by
    unfold Instance.labels
    rw [same_rows d e w t salt first second node]
    rfl
  rw [Instance.ordinary,equal]
  exact issue d e w t salt h first second node _ o

-- Changing other protected leaf tables leaves the producer unchanged
-- when its own table is fixed. Parent hashes, selection and refusal
-- all use the same public replies.
theorem protected_parents (same : ProtectedSuite.Agrees p.hash full) :
    parents {p with hash := full} = parents p := by
  funext tag left right
  let tail := (p.nonce ++ [tag.stage.toUInt8,tag.purpose.toUInt8]) ++ (word left ++ word right)
  have equal := same.tagged "No/gold/salted-node/v3"
    (by unfold ProtectedSuite.Reserved; decide) tail 32
  unfold tail at equal
  rw [← List.append_assoc] at equal
  exact congrArg (fun b => (⟨decode b % 2^256,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Word)) equal

theorem protected_eq (same : ProtectedSuite.Agrees p.hash full)
    (r : RecordInput P) (a : Tape P) (u : Salts) (o : Oracle) :
    (prior e r a u).ordinary o = (prior d r a u).ordinary o :=
  produce d e r a u (fun ok => same.output d.plan.parsed _ ok)
    (same.field d.plan.parsed) (same.outside d.plan.parsed) (protected_parents same) o

theorem protected_uniform (same : ProtectedSuite.Agrees p.hash full) (ts : List (Tape P))
    (balance : OrdinaryPrivacy.Uniform d ts) : OrdinaryPrivacy.Uniform e ts := by
  refine ⟨balance.1,?_⟩
  intro labels mem sel hit u ok
  simp only [OrdinaryPrivacy.select,OrdinaryPrivacy.atRoots,protected_parents same,
    same.field d.plan.parsed] at hit
  exact balance.2 labels mem sel hit u ok

theorem protected_covers (same : ProtectedSuite.Agrees p.hash full)
    (r : RecordInput P) (ts : List (Tape P)) (ks : List SaltedBatch.Key)
    (covered : OrdinaryPrivacy.Covers d r ts ks) : OrdinaryPrivacy.Covers e r ts ks := by
  intro a ha u hu
  rw [same_rows d e r a u (same.field d.plan.parsed) (same.outside d.plan.parsed)
    (protected_parents same)]
  exact covered a ha u hu

#print axioms protected_parents
#print axioms protected_eq
#print axioms protected_uniform
#print axioms protected_covers

variable (c : Source P)

-- The threshold is independent of selectors, prover tapes, witness
-- data, salts, row labels, and every outside call to either stream.
theorem threshold : ∃ L, ∀ (p : Prefix) (full : Suite), p.source = c.text → p.fuel = c.fuel →
    ∀ (d : Setup p P) (e : Setup {p with hash:=full} P), Agree L p.hash full →
      ∀ (w : RecordInput P) t salt o,
        (prior e w t salt).ordinary o = (prior d w t salt).ordinary o := by
  obtain ⟨a,inputs⟩ := PublicSupport.prefix_bound P c.text c.fuel c.parsed
  obtain ⟨b,outputs⟩ := PublicSupport.output_bound P c.text c.fuel c.parsed c.limits
  refine ⟨max 128 (max a b),?_⟩
  intro p full source fuel d e same r tape salts o
  have choice := inputs p full source fuel d.nonce (same.mono (by omega))
  have fixed : Written p full c.limits := outputs p full source fuel d.nonce (same.mono (by omega))
  exact produce d e r tape salts fixed choice.1 choice.2
    (nodes d.nonce (same.mono (Nat.le_max_left ..))) o

-- Compare arbitrary coherent completions of a fixed manifest. For
-- protected inputs the same independently sampled leaf table supplies
-- the first 32 bytes. Only the underlying public streams can differ.
def Matches (s : Space P) (left right : Suite) :=
  ∀ g m, (g,m) ∈ s.support →
    NativeJoint.stream right g m (32*s.blocks) = NativeJoint.stream left g m (32*s.blocks)

variable {s : Space P} {A B : Type} {pre : Program B}
    {post : List Entry × B → RawPrivacy.Observer A}

private theorem program {x y : Suite} {q : Program A} {n}
    (law : NativeJoint.Xof x) (alt : NativeJoint.Xof y) (same : Matches s x y)
    (fits : NativeManifest.Fits q s.support n s.blocks) : q.run y = q.run x := by
  apply Program.replay
  intro entry seen
  obtain ⟨known,short⟩ := (fits.2 _ law).2 _ seen
  rw [← q.agrees entry seen]
  rw [Nat.mul_comm] at short
  unfold Request.answer
  rw [← alt.coherent _ _ _ _ short,← law.coherent _ _ _ _ short,same _ _ known]

private theorem installed (same : Matches s p.hash full) (o : Oracle) :
    Matches s (Instance.install p P o).hash (Instance.install {p with hash:=full} P o).hash := by
  intro g m mem
  have h := same g m mem
  cases g with
  | shake => exact h
  | blake =>
    simp only [NativeJoint.stream,Instance.install,ProtectedOverlay.install] at h ⊢
    rw [h]

noncomputable def sample (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (o : Oracle) : Observation B A :=
  let hash := (Instance.install p P o).hash
  let first := before.run hash
  let v := (prior d w t salt).ordinary o
  (first,v,(after first v).run hash)

theorem actual_samples (s : Space P) (j : Index) :
    actual c s j pre post w =
      s.tapes.flatMap fun a => (base P).independent.flatMap fun u =>
        (SaltedOracle.population (base P) (s.keys j.2)).map fun world =>
          sample (c.setup j) w a u pre post world.2 := rfl

private theorem observe {f : RawManifest.Profile pre post}
    (logs : Logs f s) (same : Matches s p.hash full) (o : Oracle)
    (bytes : (prior e w t salt).ordinary o = (prior d w t salt).ordinary o) :
    sample e w t salt pre post o = sample d w t salt pre post o := by
  let hash := (Instance.install p P o).hash
  let v := (prior d w t salt).ordinary o
  have short : ∀ b, v = some b → b.length ≤ 8*2^20 := by
    intro b issued
    obtain ⟨_,_,_,_,read,_⟩ := GoldVerifier.verify_iff.mp ((prior d w t salt).verifies o issued)
    obtain ⟨_,_,_,_,_,_,_,parsed,_⟩ := GoldProtocol.linked read
    exact (GoldProtocol.canonical parsed).2.1
  have baseLaw := (prior d w t salt).xof_installed o
  have newLaw := (prior e w t salt).xof_installed o
  have first := program baseLaw newLaw (installed same o) logs.1
  have last := program baseLaw newLaw (installed same o) (logs.2 hash baseLaw v short)
  simp only [sample,first,bytes]
  exact congrArg (fun rest => (pre.run hash,v,rest)) last

def Stable (s : Space P) (before : Program B) (after : List Entry × B → RawPrivacy.Observer A) :=
  ∀ (p : Prefix) (full : Suite), p.source = c.text → p.fuel = c.fuel →
    ∀ (d : Setup p P) (e : Setup {p with hash:=full} P), Matches s p.hash full →
      ∀ (w : RecordInput P) t salt o, sample e w t salt before after o = sample d w t salt before after o

theorem sufficient (f : RawManifest.Profile pre post) :
    ∃ L, ∀ space, Allocated c space (f.support ++ PublicSupport.addresses L) (max f.W L) →
      Logs f space → Stable c space pre post := by
  obtain ⟨L,issued⟩ := threshold c
  refine ⟨L,?_⟩
  intro space ok logs
  intro p full text fuel d e matchStreams r tape salts o
  have width : L ≤ 32*space.blocks := by
    have le := Nat.le_trans (Nat.le_max_right ..) ok.widths
    omega
  have law := PublicSupport.of_width d.xof e.xof width
    (fun g m mem => matchStreams g m (ok.addresses (List.mem_append_right _ mem)))
  exact observe d e r tape salts logs matchStreams o
    (issued p full text fuel d e law r tape salts o)

theorem complete (history : List Bytes) (f : RawManifest.Profile pre post) :
    ∃ L s, Allocated c s (f.support ++ PublicSupport.addresses L) (max f.W L) ∧
      Conclusion c s history f ∧ Stable c s pre post := by
  obtain ⟨L,stable⟩ := sufficient c f
  obtain ⟨space,ok,done⟩ := experiment c history f (PublicSupport.addresses L) L
  exact ⟨L,space,ok,done,stable space ok done.2.1⟩

/-- All supports, widths and query budgets exist before sampling or
    choosing an assignment. The public suite may be completed arbitrarily
    beyond the finite coordinates without changing the observation. -/
theorem finite (history : List Bytes) (before : Program B)
    (after : List Entry × B → RawPrivacy.Observer A) :
    let f := RawManifest.plan before after
    ∃ L s, Allocated c s (f.support ++ PublicSupport.addresses L) (max f.W L) ∧
      Conclusion c s history f ∧ Stable c s before after :=
  complete c history (RawManifest.plan before after)

#print axioms threshold
#print axioms actual_samples
#print axioms observe
#print axioms sufficient
#print axioms complete
#print axioms finite
end
end No.SingleRelease
