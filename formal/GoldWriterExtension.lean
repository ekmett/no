import GoldWriterPrivacy

/- Enlarge a fixed writer allocation to an exact raw support and
   horizon. Extend the typed key sets while continuing to draw
   from the original population of common and per-field tapes. -/
namespace No.GoldWriterExtension
open Encoding (Bytes)
open SingleRelease (Source Space Allocated)
open GoldWriterSpace (Supply population Covered)
open NativeRaw (Support)
open ProtectedPrefix (height gold)
open ProtectedOverlay (lookup lookup_iff)
open Classical
noncomputable section

variable {P : Record.Plan} {c : Source P} {s : Space P} {supply : Supply P}
    {a support : Support} {n horizon : Nat}

private def expanded (s : Space P) (support : Support) (horizon : Nat) : Space P :=
  let extra := fun b => support.filterMap fun x => match x.1 with
    | .blake => lookup b (height P) (gold P) x.2
    | .shake => none
  ⟨support,horizon,fun b => (s.keys b ++ extra b).eraseDups,s.tapes⟩

private theorem contains (b : Bytes) :
    s.keys b ⊆ (expanded s support horizon).keys b :=
  fun _ mem => Permutation.mem_eraseDups.mpr (List.mem_append_left _ mem)

-- An extra key cannot refer to another raw address. Conversely the
-- old manifest already contains every address of an old typed key.
private theorem table (sub : s.support ⊆ support) {b : Bytes}
    (closed : (s.manifest b).Closed) :
    ((expanded s support horizon).keys b).Nodup ∧
    ((expanded s support horizon).manifest b).Closed := by
  refine ⟨Permutation.nodup_eraseDups _,?_⟩
  intro m k hit
  constructor
  · intro mem
    exact Permutation.mem_eraseDups.mpr (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨_,mem,hit⟩))
  · intro mem
    rcases List.mem_append.mp (Permutation.mem_eraseDups.mp mem) with old | extra
    · exact sub ((closed m k hit).mpr old)
    obtain ⟨⟨g,msg⟩,inside,found⟩ := List.mem_filterMap.mp extra
    cases g with
    | shake => contradiction
    | blake =>
      change lookup b (height P) (gold P) msg = some k at found
      have eq := ProtectedOverlay.injective (lookup_iff.mp hit) (lookup_iff.mp found)
      exact eq.symm ▸ inside

theorem enlarge (ok : Allocated c s a n) (same : s.tapes = population c.limits supply)
    (covered : Covered s) (sub : s.support ⊆ support) (room : s.blocks ≤ horizon) :
    ∃ s' : Space P, s'.support = support ∧ s'.blocks = horizon ∧
      Allocated c s' a n ∧ s'.tapes = population c.limits supply := by
  let next := expanded s support horizon
  refine ⟨next,rfl,rfl,GoldWriterSpace.allocate (s:=next) same
    (ok.addresses.trans sub) (Nat.le_trans ok.widths room) ?_ ?_,same⟩
  · exact fun b h => table sub (ok.table b h).2
  · intro b h p i labels site live
    exact contains b (covered b h p i labels site live)

open NativeCalls (Program Entry)
open GoldWriterRelease (Bound)
variable {A B : Type} {pre : Program B} {post : List Entry × B → RawPrivacy.Observer A}

-- Fix the two programs and all writer randomness before enlarging
-- either oracle coordinate. The extension uses exactly the requested
-- support and block count, with the original privacy cost.
theorem privacy (c : Source P) (history : List Bytes) (f : RawManifest.Profile pre post) :
    ∃ L, ∃ s : Space P, Allocated c s (f.support ++ PublicSupport.addresses L) (max f.W L) ∧
      ∀ {support horizon}, s.support ⊆ support → s.blocks ≤ horizon →
      ∃ t : Space P, t.support = support ∧ t.blocks = horizon ∧ t.tapes = s.tapes ∧
        Allocated c t (f.support ++ PublicSupport.addresses L) (max f.W L) ∧
        SingleRelease.Stable c t pre post ∧ SingleRelease.Conclusion c t history f ∧
        Bound c history f t := by
  obtain ⟨L,stable⟩ := SingleRelease.sufficient c f
  obtain ⟨supply,s,ok,same,covered⟩ :=
    GoldWriterSpace.prepare_global c (f.support ++ PublicSupport.addresses L) (max f.W L)
  refine ⟨L,s,ok,?_⟩
  intro support horizon sub room
  obtain ⟨t,raw,count,alloc,fixed⟩ := enlarge ok same covered sub room
  have law := SingleRelease.combine c t history f alloc
    (fun _ mem => List.mem_append_left _ mem) (Nat.le_max_left ..)
  exact ⟨t,raw,count,fixed.trans same.symm,alloc,stable t alloc law.2.1,law,
    GoldWriterRelease.transfer c history f (GoldWriterOrdinary.align c supply) alloc fixed law⟩

theorem extend (c : Source P) (history : List Bytes) (f : RawManifest.Profile pre post) :
    ∃ a n, ∀ {support horizon}, a ⊆ support → n ≤ horizon →
      ∃ s : Space P, s.support = support ∧ s.blocks = horizon ∧ Bound c history f s := by
  obtain ⟨_,s,_,all⟩ := privacy c history f
  refine ⟨s.support,s.blocks,?_⟩
  intro support horizon sub room
  obtain ⟨t,raw,count,_,_,_,_,bound⟩ := all sub room
  exact ⟨t,raw,count,bound⟩

#print axioms enlarge
#print axioms privacy
#print axioms extend
end
end No.GoldWriterExtension
