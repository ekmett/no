import RawManifest

/- Choose a single finite support and two query budgets before the
   first request. Every continuation uses the whole observed history
   and an ordered list of frames and refusals of the given length. -/
namespace No.BatchManifest
open Encoding NativeCalls NativeJoint
open NativeManifest (Fits)
open NativeRaw (Support)
noncomputable section

variable {A B : Type}

def Short (vs : List (Option Bytes)) :=
  ∀ v ∈ vs, ∀ b, v = some b → b.length ≤ 8*2^20

structure Profile (r : Nat) (pre : Program B)
    (post : List Entry × B → List (Option Bytes) → Program A) where
  support : Support
  Q : Nat
  W : Nat
  N : Nat
  before : Fits pre support Q W
  after : ∀ h, Xof h → ∀ vs, vs.length = r → Short vs →
    Fits (post (pre.run h) vs) support N W

-- Include none independently at every position, including the first.
theorem visible {vs : List (Option Bytes)} (short : Short vs) :
    vs ∈ Sampling.draws RawPrivacy.visible vs.length := by
  induction vs with
  | nil => exact List.mem_cons_self
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp short
    exact List.mem_flatMap.mpr ⟨v,RawPrivacy.visible_mem head,List.mem_map.mpr ⟨_,ih tail,rfl⟩⟩

variable (r : Nat) (pre : Program B) (post : List Entry × B → List (Option Bytes) → Program A)

def continuations :=
  (RawManifest.histories pre).flatMap fun result =>
    (Sampling.draws RawPrivacy.visible r).map (post result)

theorem reached {h : NativeFri.Suite} (law : Xof h) {vs : List (Option Bytes)}
    (len : vs.length = r) (short : Short vs) :
    post (pre.run h) vs ∈ continuations r pre post :=
  List.mem_flatMap.mpr ⟨_,RawManifest.history pre law,
    List.mem_map.mpr ⟨_,len ▸ visible short,rfl⟩⟩

def plan : Profile r pre post :=
  let x := NativeManifest.plan pre
  let y := RawManifest.merge (continuations r pre post)
  ⟨x.support ++ y.support,x.queries,max x.blocks y.blocks,y.queries,
    RawManifest.extend x.covered (fun _ hit => List.mem_append_left _ hit)
      (Nat.le_refl _) (Nat.le_max_left ..),
    fun _ law _ len short =>
      RawManifest.extend (y.covered _ (reached r pre post law len short))
        (fun _ hit => List.mem_append_right _ hit) (Nat.le_refl _) (Nat.le_max_right ..)⟩

variable {r pre post}

def Profile.grow (f : Profile r pre post) (s : Support) (q w n : Nat)
    (incl : f.support ⊆ s) (before : f.Q ≤ q) (wide : f.W ≤ w) (after : f.N ≤ n) :
    Profile r pre post :=
  ⟨s,q,w,n,RawManifest.extend f.before incl before wide,
    fun h law vs len short => RawManifest.extend (f.after h law vs len short) incl after wide⟩

-- Fix all but one release, without changing either budget or the
-- block horizon. The distinguished release may still be a refusal.
def Profile.position (f : Profile r pre post) {l r' : List (Option Bytes)}
    (len : (l ++ r').length + 1 = r) (short : Short (l ++ r')) :
    RawManifest.Profile pre (fun history v => post history (l ++ v :: r')) where
  support := f.support
  Q := f.Q
  W := f.W
  N := f.N
  before := f.before
  after := by
    intro h law v hv
    apply f.after h law
    · simp only [List.length_append,List.length_cons] at len ⊢
      omega
    obtain ⟨left,right⟩ := List.forall_mem_append.mp short
    exact List.forall_mem_append.mpr ⟨left,List.forall_mem_cons.mpr ⟨hv,right⟩⟩

theorem Profile.bounded (f : Profile r pre post) {h : NativeFri.Suite} (law : Xof h)
    (p : ProtectedPrefix.Prefix) (P : Record.Plan) (base : Xof p.hash)
    {l r' : List (Option Bytes)} (len : (l ++ r').length + 1 = r) (short : Short (l ++ r')) :
    RawPrivacy.Bounded p P (fun v => post (pre.run h) (l ++ v :: r')) f.N :=
  (f.position len short).bounded law p P base

#print axioms visible
#print axioms reached
#print axioms plan
#print axioms Profile.grow
#print axioms Profile.position
#print axioms Profile.bounded
end
end No.BatchManifest
