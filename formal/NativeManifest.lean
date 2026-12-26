import NativeLift

/- Finiteness before any oracle is chosen. Each branch ranges over all
   replies of the exact length requested, including invalid encodings,
   failed attempts and requests made only after a refusal. -/
namespace No.NativeManifest
open NativeCalls NativeJoint NativeRaw NativeLift NativeOwnership NativeExposure Encoding
noncomputable section
variable {A : Type} {s t : Support} {p : Program A}

private theorem listed_mono {q : Request} (covered : Listed s q) (sub : s ⊆ t) :
    Listed t q := by
  unfold Listed at *
  split at covered
  · exact fun h => sub (covered h)
  · exact sub covered
  · exact ⟨fun i hi => sub (covered.1 i hi),fun a ha m hm => sub (covered.2 a ha m hm)⟩

theorem extend (covered : Covers s p) (sub : s ⊆ t) : Covers t p := by
  induction p with
  | done => trivial
  | ask q next ih =>
    exact ⟨listed_mono covered.1 sub,fun bs h => ih bs (covered.2 bs h)⟩

-- A grouped address can force the candidate scan and the earlier
-- address groups needed for the public interpretation.
private theorem listed (q : Request) : ∃ support, Listed support q := by
  unfold Listed
  cases owner q.engine q.input with
  | none =>
    cases alg : q.engine with
    | blake => exact ⟨[(.blake,q.input)],fun _ => List.mem_cons_self⟩
    | shake => exact ⟨[],by intro h; contradiction⟩
  | some addr =>
    have all (a : NativeAddress.Address) :
        ∃ support : Support,
          (∀ i : PriorFixation.Counter, i.val < NativeProjection.limit →
            (.shake,PriorFixation.projection (NativeMerkle.pin (root a)) i) ∈ support) ∧
          ∀ b ∈ forced a, ∀ msg ∈ blocks b, (.blake,msg) ∈ support := by
      let candidates := (List.range NativeProjection.limit).map fun i =>
        (Engine.shake,PriorFixation.projection (NativeMerkle.pin (root a)) (Fin.ofNat _ i))
      let groups := (forced a).flatMap fun b => (blocks b).map fun msg => (Engine.blake,msg)
      refine ⟨candidates ++ groups,?_,?_⟩
      · intro i hi
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr hi,by simp⟩
      · intro b hb msg hm
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨msg,hm,rfl⟩⟩
    cases addr with
    | candidate pin i => exact ⟨[(.shake,PriorFixation.projection pin i)],List.mem_cons_self⟩
    | _ => exact all _

private def bytes : Nat → List Bytes
  | 0 => [[]]
  | n+1 => (List.range 256).flatMap fun b => (bytes n).map (b.toUInt8 :: ·)

private theorem exhaustive {xs : Bytes} {n} (width : xs.length = n) : xs ∈ bytes n := by
  subst n
  induction xs with
  | nil => exact List.mem_cons_self
  | cons b xs ih =>
    rw [List.length_cons,bytes]
    exact List.mem_flatMap.mpr ⟨b.toNat,List.mem_range.mpr b.toNat_lt,
      List.mem_map.mpr ⟨xs,ih,by simp⟩⟩

-- Include every observer request itself, including unowned SHAKE
-- messages, in addition to all the addresses forced by normalization.
def Fits (p : Program A) (s : Support) (Q W : Nat) :=
  Covers s p ∧ ∀ hash, Xof hash → (p.run hash).1.length ≤ Q ∧
    ∀ e ∈ (p.run hash).1, (e.query.engine,e.query.input) ∈ s ∧ e.query.width ≤ W*32

private theorem grow {L R W V : Nat} (fit : Fits p s L W)
    (sub : s ⊆ t) (cap : L ≤ R) (width : W ≤ V) : Fits p t R V := by
  refine ⟨extend fit.1 sub,?_⟩
  intro hash law
  obtain ⟨len,each⟩ := fit.2 hash law
  exact ⟨Nat.le_trans len cap,fun e mem => ⟨sub (each e mem).1,
    Nat.le_trans (each e mem).2 (Nat.mul_le_mul_right 32 width)⟩⟩

private theorem merge {next : Bytes → Program A}
    (each : ∀ bs, ∃ s Q W, Fits (next bs) s Q W) (answers : List Bytes) :
    ∃ t Q W, ∀ bs ∈ answers, Fits (next bs) t Q W := by
  induction answers with
  | nil => exact ⟨[],0,0,by simp⟩
  | cons b bs ih =>
    obtain ⟨left,L,W,first⟩ := each b
    obtain ⟨right,R,V,rest⟩ := ih
    refine ⟨left ++ right,max L R,max W V,?_⟩
    exact List.forall_mem_cons.mpr
      ⟨grow first (fun _ h => List.mem_append_left _ h) (Nat.le_max_left ..) (Nat.le_max_left ..),
       fun y hy => grow (rest y hy) (fun _ h => List.mem_append_right _ h)
         (Nat.le_max_right ..) (Nat.le_max_right ..)⟩

/-- The observer itself determines a finite manifest and prior bounds.
    The checker never enumerates the response space. -/
theorem finite (program : Program A) : ∃ support Q W, Fits program support Q W := by
  induction program with
  | done => exact ⟨[],0,0,trivial,fun _ _ => ⟨Nat.le_refl _,by simp [Program.run]⟩⟩
  | ask q next ih =>
    obtain ⟨first,hit⟩ := listed q
    obtain ⟨rest,Q,W,all⟩ := merge ih (bytes q.width)
    let s := (q.engine,q.input) :: (first ++ rest)
    have sub : rest ⊆ s := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    refine ⟨s,Q+1,max W ((q.width+31)/32),⟨listed_mono hit
      (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)),
      fun bs size => extend (all bs (exhaustive size)).1 sub⟩,?_⟩
    intro hash xof
    have size : (q.answer hash).length = q.width := xof.size _ _ _
    have fit := grow (all _ (exhaustive size)) sub (Nat.le_refl Q)
      (Nat.le_max_left W ((q.width+31)/32))
    obtain ⟨len,tail⟩ := fit.2 hash xof
    refine ⟨Nat.succ_le_succ len,List.forall_mem_cons.mpr ⟨⟨List.mem_cons_self,?_⟩,tail⟩⟩
    change q.width ≤ _
    omega

structure Plan (program : Program A) where
  support : Support
  queries : Nat
  blocks : Nat
  covered : Fits program support queries blocks

def plan (program : Program A) : Plan program :=
  let hs := finite program
  ⟨hs.choose,hs.choose_spec.choose,hs.choose_spec.choose_spec.choose,
    hs.choose_spec.choose_spec.choose_spec⟩

#print axioms extend
#print axioms finite
#print axioms plan
end
end No.NativeManifest
