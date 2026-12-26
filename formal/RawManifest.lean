import RawPrivacy

/- A single finite manifest before either observer runs. Retain both
   the first observer's transcript and its result, including the lengths
   of every reply. The later observer may branch on both and on any
   admissible file or refusal. The lists below are never executed. -/
namespace No.RawManifest
open Encoding NativeCalls NativeJoint
open NativeManifest (Fits)
open NativeRaw (Support)
noncomputable section

variable {A B : Type}

structure Profile (pre : Program B) (post : List Entry × B → Option Bytes → Program A) where
  support : Support
  Q : Nat
  W : Nat
  N : Nat
  before : Fits pre support Q W
  after : ∀ h, Xof h → ∀ v, (∀ b, v = some b → b.length ≤ 8*2^20) →
    Fits (post (pre.run h) v) support N W

-- Collect every answer of the requested width at each step. This
-- overapproximates the possible transcripts of any one coherent XOF.
noncomputable def histories : Program B → List (List Entry × B)
  | .done x => [([],x)]
  | .ask q k => (ProverBytes.tape q.width).flatMap fun b =>
      (histories (k b)).map fun (rest,x) => (⟨q,b⟩ :: rest,x)

theorem history (pre : Program B) {h : NativeFri.Suite} (law : Xof h) :
    pre.run h ∈ histories pre := by
  induction pre with
  | done => exact List.mem_cons_self
  | ask q k ih =>
    have size : (q.answer h).length = q.width := law.size q.engine q.input q.width
    have answer : q.answer h ∈ ProverBytes.tape q.width := size ▸ ProverBytes.all _
    rw [histories,Program.run]
    exact List.mem_flatMap.mpr ⟨q.answer h,answer,List.mem_map.mpr ⟨_,ih _,rfl⟩⟩

variable (pre : Program B) (post : List Entry × B → Option Bytes → Program A)

noncomputable def continuations : List (Program A) :=
  (histories pre).flatMap fun result => RawPrivacy.visible.map (post result)

theorem reached {h : NativeFri.Suite} (law : Xof h) {v : Option Bytes}
    (short : ∀ b, v = some b → b.length ≤ 8*2^20) :
    post (pre.run h) v ∈ continuations pre post :=
  List.mem_flatMap.mpr ⟨_,history pre law,List.mem_map.mpr ⟨_,RawPrivacy.visible_mem short,rfl⟩⟩

private theorem extend {p : Program A} {s t : Support} {q w r u : Nat}
    (fits : Fits p s q w) (incl : s ⊆ t) (queries : q ≤ r) (blocks : w ≤ u) :
    Fits p t r u := by
  refine ⟨NativeManifest.extend fits.1 incl,fun h law => ?_⟩
  obtain ⟨len,all⟩ := fits.2 h law
  exact ⟨Nat.le_trans len queries,fun e mem => ⟨incl (all e mem).1,
    Nat.le_trans (all e mem).2 (Nat.mul_le_mul_right 32 blocks)⟩⟩

private structure Envelope (ps : List (Program A)) where
  support : Support
  queries : Nat
  blocks : Nat
  covered : ∀ p ∈ ps, Fits p support queries blocks

private def merge : (ps : List (Program A)) → Envelope ps
  | [] => ⟨[],0,0,by simp⟩
  | p::ps =>
    let x := NativeManifest.plan p
    let y := merge ps
    ⟨x.support ++ y.support, max x.queries y.queries, max x.blocks y.blocks,
      List.forall_mem_cons.mpr ⟨
        extend x.covered (fun _ h => List.mem_append_left _ h)
          (Nat.le_max_left ..) (Nat.le_max_left ..),
        fun a ha => extend (y.covered a ha) (fun _ h => List.mem_append_right _ h)
          (Nat.le_max_right ..) (Nat.le_max_right ..)⟩⟩

def plan : Profile pre post :=
  let x := NativeManifest.plan pre
  let y := merge (continuations pre post)
  ⟨x.support ++ y.support, x.queries, max x.blocks y.blocks, y.queries,
    extend x.covered (fun _ h => List.mem_append_left _ h)
      (Nat.le_refl _) (Nat.le_max_left ..),
    fun _ law _ short => extend (y.covered _ (reached pre post law short))
      (fun _ h => List.mem_append_right _ h)
      (Nat.le_refl _) (Nat.le_max_right ..)⟩

variable {pre post}

-- Larger manifests can include public requests made by the enclosing
-- experiment without changing either program.
def Profile.grow (profile : Profile pre post) (s : Support) (q w n : Nat)
    (incl : profile.support ⊆ s) (before : profile.Q ≤ q)
    (wide : profile.W ≤ w) (after : profile.N ≤ n) : Profile pre post :=
  ⟨s,q,w,n,extend profile.before incl before wide,
    fun h law v short => extend (profile.after h law v short) incl after wide⟩

theorem Profile.bounded (profile : Profile pre post) {h : NativeFri.Suite} (law : Xof h)
    (p : ProtectedPrefix.Prefix) (P : Record.Plan) (base : Xof p.hash) :
    RawPrivacy.Bounded p P (post (pre.run h)) profile.N := by
  intro v short o
  have xof : Xof (ProtectedOracle.Instance.install p P o).hash :=
    ProtectedOverlay.xof _ _ _ _ _ base
  exact Nat.le_trans (RawPrivacy.spent_le ..) (((profile.after h law v short).2 _ xof).1)

#print axioms history
#print axioms reached
#print axioms plan
#print axioms Profile.bounded
end
end No.RawManifest
