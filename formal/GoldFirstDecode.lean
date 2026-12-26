import GoldFirst
import GoldJournal

/- Concrete first issues for the linked history. The outside-point
   group reserves the full support of the bounded counter loop.
   Rejections never depend on the later verifier verdict. -/
namespace No.GoldFirstDecode
open GoldFirst GoldAgenda GoldJournal LinkedRetry LinkedTrial
open NativeJoint (Engine blocks)
open NativeRaw (Support Laws)
open NativeAddress (Address scope)
open NativeProjection (Selection)
open Encoding (Bytes little)
open PriorFixation (Pin Counter)
variable {Ω : Type} {p : Parameters} {E : Experiment Unit} {sel : Selection}
  {s pool : List Ω} {hashes : Ω → NativeFri.Suite} {keys support used : Support}
  {cache : Cache p} {z rest : List Stage} {fuel : Nat}

def suite (r : Reply) : NativeFri.Suite := ⟨r .blake,r .shake⟩

def key (pin : Pin) (i : Counter) : Key := ⟨.shake,PriorFixation.projection pin i,0⟩

theorem candidate_read (pin : Pin) (i : Counter) (E : Experiment Unit)
    (owned : ((key pin i).engine,(key pin i).message) ∈ keys) (ω : Ω) :
    candidate p (suite (observe hashes keys ω)) E pin i = candidate p (hashes ω) E pin i := by
  have hit : (Engine.shake,PriorFixation.projection pin i) ∈ keys := owned
  simp only [candidate,suite,observe,if_pos hit,NativeJoint.stream]

theorem candidate_decode (pin : Pin) (i : Counter) (E : Experiment Unit)
    (law : Laws hashes pool fuel support)
    (prior : GoldBlind.Scoped hashes pool s used)
    (owned : ((key pin i).engine,(key pin i).message) ∈ keys)
    (allowed : keys ⊆ support) (unseen : ∀ k ∈ keys, k ∉ used)
    (new : ∀ d ∈ cache, d.key ≠ key pin i)
    (spent : z.Perm (.candidate::rest)) :
    Decode (observe hashes keys) keys (fun r => candidate p (suite r) E pin i :: cache)
      (fun _ => rest) s cache z := by
  let msg := PriorFixation.projection pin i
  let answer := fun r : Reply => NativeRetry.pair (r .shake msg 32)
  apply Decode.issue (key pin i) (.candidate E) answer owned new spent
  · have same : answer ∘ observe hashes keys =
        fun ω => NativeRetry.pair ((hashes ω).shake msg 32) := by
      funext ω
      have hit : (Engine.shake,msg) ∈ keys := owned
      simp only [answer,Function.comp_def,observe,if_pos hit,NativeJoint.stream]
    rw [same]
    exact candidate_law (pin:=pin) (i:=i) (fun ω _ => (law.xof ω).size .shake _ _)
      (law.first (allowed owned) (prior _ _ (unseen _ owned)))
  · intro a
    apply Decode.done
    intro ω mem
    rw [← (NativeRaw.member.mp mem).2]
    exact ⟨rfl,rfl⟩

variable {pin : Bytes} {head : NativeFri.Public} {shift : FieldOf sel}

def outsideKey (pin : Bytes) (head : NativeFri.Public) (shift : FieldOf sel) : Key :=
  ⟨.blake,(Address.outside (scope pin head shift) 0).bytes,0⟩

def group (pin : Bytes) (head : NativeFri.Public) (shift : FieldOf sel) : Support :=
  (blocks (.outside (scope pin head shift) 0)).map (Engine.blake,·)

theorem member (i : Nat) (hi : i < 128) :
    (Engine.blake,(Address.outside (scope pin head shift) i).bytes) ∈ group pin head shift :=
  List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,rfl⟩

private theorem counters (law : Laws hashes pool fuel support) (n : Nat)
    (sel : Selection) (msg : Bytes) (shift : FieldOf sel) (is : List Nat)
    (sep : (is.map fun i => msg ++ little 4 i).Nodup)
    (free : ∀ b ∈ is.map (fun i => msg ++ little 4 i),
      (Engine.blake,b) ∈ support ∧ (NativeOwnership.owner .blake b).isSome ∧
      NativeRaw.Blind hashes pool s .blake b 0) :
    NativeRefusal.Counters hashes fuel sel.field msg n shift is s := by
  induction is generalizing s with
  | nil => exact .stop
  | cons i is ih =>
    rw [List.map_cons,List.nodup_cons] at sep
    rw [List.map_cons,List.forall_mem_cons] at free
    refine .step (law.words free.1.1 free.1.2.1 sel.field (by simp) free.1.2.2)
      (ih sep.2 ?_)
    intro b hb
    obtain ⟨inside,owner,blind⟩ := free.2 b hb
    refine ⟨inside,owner,blind.filter (Nat.le_refl _) _ ?_⟩
    intro x y same
    have ne : msg ++ little 4 i ≠ b := fun eq => sep.1 (eq.symm ▸ hb)
    have eq := NativeFri.challenge_eq (msg:=msg ++ little 4 i) (hash:=hashes x) (alt:=hashes y)
      (fun j => same .blake _ j (.inl (by simp [ne]))) fuel sel.field
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    apply iff_of_eq
    congr 1

theorem raw (law : Laws hashes pool fuel support)
    (prior : GoldBlind.Scoped hashes pool s used)
    (ok : NativeOwnership.Admitted (.outside (scope pin head shift) 0))
    (allowed : group pin head shift ⊆ support)
    (unseen : ∀ k ∈ group pin head shift, k ∉ used) (n : Nat) :
    GoldFirst.Raw s hashes fuel sel pin head shift n := by
  have eq : (List.range' 0 128).map
      (fun i => NativeRefusal.pointMessage sel.field pin head shift ++ little 4 i) =
      blocks (.outside (scope pin head shift) 0) := by
    rw [← List.range_eq_range']
    rfl
  apply counters law
  · rw [eq]
    exact NativeOwnership.nodup ok.1
  · rw [eq]
    intro b hb
    have mem : (Engine.blake,b) ∈ group pin head shift := List.mem_map.mpr ⟨b,hb,rfl⟩
    exact ⟨allowed mem,by rw [(NativeOwnership.blake_iff ok).mpr hb]; rfl,
      prior _ _ (unseen _ mem)⟩

variable (L : Late E p.late sel)

def sample (fuel : Nat) (sel : Selection) (pin : Bytes) (head : NativeFri.Public)
    (shift : FieldOf sel) (rotation : Option (FieldOf sel)) (r : Reply) :=
  match rotation with
  | none => readPoint (suite r) fuel sel pin head shift
  | some scale => rotated (suite r) fuel sel pin head shift scale

def result (fuel : Nat) (sel : Selection) (pin : Bytes) (head : NativeFri.Public)
    (shift : FieldOf sel) (rotation : Option (FieldOf sel)) (hash : NativeFri.Suite) :=
  match rotation with
  | none => readPoint hash fuel sel pin head shift
  | some scale => rotated hash fuel sel pin head shift scale

theorem point_read (covered : group pin head shift ⊆ keys)
    (aligned : NativeFri.cosetShift sel.field head.size = some shift)
    (rotation : Option (FieldOf sel)) (ω : Ω) :
    sample fuel sel pin head shift rotation (observe hashes keys ω) =
      result fuel sel pin head shift rotation (hashes ω) := by
  have same : readPoint (suite (observe hashes keys ω)) fuel sel pin head shift =
      readPoint (hashes ω) fuel sel pin head shift := by
    apply point_agrees aligned
    intro i hi n
    simp only [suite,observe,if_pos (covered (member i hi)),NativeJoint.stream]
  cases rotation <;> simp only [sample,result,rotated,same]

-- On a refusal, the raw streams are still disclosed to the joint log,
-- but there is no successful field element to cache. Only a successful
-- sampler result consumes the typed outside-point entry.
theorem point_decode {rotation : Option (FieldOf sel)}
    (covered : group pin head shift ⊆ keys)
    (aligned : NativeFri.cosetShift sel.field head.size = some shift)
    (new : ∀ d ∈ cache, d.key ≠ outsideKey pin head shift)
    (spent : z.Perm (.outside::rest))
    (law : Law L s (result fuel sel pin head shift rotation ∘ hashes)) :
    let read := sample fuel sel pin head shift rotation
    Decode (observe hashes keys) keys
      (fun r => if (read r).isSome then point p L pin head shift ((read r).getD 0) :: cache else cache)
      (fun r => if (read r).isSome then rest else z) s cache z := by
  intro read
  have eq : read ∘ observe hashes keys = result fuel sel pin head shift rotation ∘ hashes :=
    funext (point_read covered aligned rotation)
  rw [← eq] at law
  apply Decode.split (fun r => (read r).isSome)
  · apply Decode.issue (outsideKey pin head shift) (.outside L)
      (fun r => (read r).getD 0) (covered (member 0 (by decide))) new spent (Law.issued L law)
    intro a
    apply Decode.done
    intro ω mem
    obtain ⟨hit,answer⟩ := NativeRaw.member.mp mem
    have yes : (read (observe hashes keys ω)).isSome := (List.mem_filter.mp hit).2
    change (read (observe hashes keys ω)).getD 0 = a at answer
    rw [if_pos yes,if_pos yes,answer]
    exact ⟨rfl,rfl⟩
  · apply Decode.done
    intro ω mem
    have no : ¬ (read (observe hashes keys ω)).isSome := by
      simpa using (List.mem_filter.mp mem).2
    rw [if_neg no,if_neg no]
    exact ⟨rfl,rfl⟩

-- Decode an entire fresh point group from the raw stream laws. The
-- additional v2 geometry test runs after, not inside, the sampler.
theorem outside_decode (rotation : Option (FieldOf sel))
    (cost : match rotation with
      | none => 5 ≤ p.exclusions
      | some scale => p.exclusions = 9 ∧ scale ≠ 0)
    (width : head.size = 4*p.late)
    (size : NativeOwnership.Admitted (.outside (scope pin head shift) 0))
    (aligned : NativeFri.cosetShift sel.field head.size = some shift)
    (law : Laws hashes pool fuel support)
    (prior : GoldBlind.Scoped hashes pool s used)
    (allowed : group pin head shift ⊆ support)
    (unseen : ∀ k ∈ group pin head shift, k ∉ used)
    (new : ∀ d ∈ cache, d.key ≠ outsideKey pin head shift)
    (spent : z.Perm (.outside::rest)) :
    let read := sample fuel sel pin head shift rotation
    Decode (observe hashes (group pin head shift)) (group pin head shift)
      (fun r => if (read r).isSome then point p L pin head shift ((read r).getD 0) :: cache else cache)
      (fun r => if (read r).isSome then rest else z) s cache z := by
  apply point_decode L (fun _ h => h) aligned new spent
  have draws := raw law prior size allowed unseen p.late
  cases rotation with
  | none => exact outside_law L cost width draws
  | some scale =>
    obtain ⟨eq,nz⟩ := cost
    have hi : head.size ≤ 2^17 := size.2.2.1
    exact rotated_law L eq width (by omega) nz draws

omit L in
theorem group_nodup (size : NativeOwnership.Admitted (.outside (scope pin head shift) 0)) :
    (group pin head shift).Nodup := by
  apply List.pairwise_map.mpr
  exact (NativeOwnership.nodup size.1).imp fun ne eq => ne (congrArg Prod.snd eq)

#print axioms candidate_read
#print axioms candidate_decode
#print axioms point_read
#print axioms point_decode
#print axioms outside_decode
#print axioms group_nodup
end No.GoldFirstDecode
