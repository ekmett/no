import ProtectedXof

/- Any prescribed subset of the syntactically framed messages may be
   backed by the typed table. Swapping the remaining coordinates fixes
   the raw suite outside the leaf domain and every retained key. -/
namespace No.ProtectedXof.Manifest
open Classical Encoding
open NativeWorld (hashes)
open SaltedBatch (Key Schedule)
open ProtectedOverlay (lookup)
noncomputable section

variable (d : Manifest) (keep : Bytes → Prop) (s : Schedule) (h : Nat)

def Retained (k : Key) :=
  ∀ m, lookup d.nonce d.l d.g m = some k → keep m

private def extra : Manifest :=
  {d with support := d.support.filter fun a => decide (¬ keep a.2)}

def partialSuite (w : World) : NativeFri.Suite :=
  ⟨fun m => if keep m then (d.installed w).b3 m else (hashes w.1).b3 m,
    (hashes w.1).shake⟩

private theorem covered (closed : d.Closed) : (d.extra keep).Covers :=
  fun m k hit mem => (closed m k hit).mp (List.mem_filter.mp mem).1

private theorem outside (w : World) :
    ProtectedSuite.Agrees (hashes w.1) (hashes ((d.extra keep).swap w).1) := by
  let r := d.extra keep
  constructor
  · rfl
  · intro m n safe
    by_cases mem : (.blake,m) ∈ r.support
    · exact (r.stream w .blake m n mem).symm.trans
        ((ProtectedOverlay.agrees ..).other m n safe)
    · exact r.untouched w mem n

private theorem fixed (w : World) (k : Key) (ok : d.Retained keep k) :
    ((d.extra keep).swap w).2.2 k = w.2.2 k := by
  apply unchanged
  intro m hit mem
  exact of_decide_eq_true (List.mem_filter.mp mem).2 (ok m hit)

private theorem installed_partial (closed : d.Closed) {w : World} (mem : w ∈ d.pool s h) :
    d.partialSuite keep ((d.extra keep).swap w) = d.installed w := by
  let r := d.extra keep
  suffices ∀ m n, (d.partialSuite keep (r.swap w)).b3 m n = (d.installed w).b3 m n from
    congrArg (fun f => NativeFri.Suite.mk f (hashes w.1).shake) (funext fun m => funext (this m))
  intro m n
  by_cases active : keep m
  · have off : (.blake,m) ∉ r.support := by simp [r,extra,active]
    simp only [partialSuite,if_pos active,installed,ProtectedOverlay.install,r.untouched w off]
    split
    · rfl
    · rename_i k hit
      have retain : d.Retained keep k := by
        intro b query
        rw [ProtectedOverlay.injective (ProtectedOverlay.lookup_iff.mp query)
          (ProtectedOverlay.lookup_iff.mp hit)]
        exact active
      rw [show (r.swap w).2.2 k = w.2.2 k from d.fixed keep w k retain]
  · simp only [partialSuite,if_neg active]
    by_cases known : (.blake,m) ∈ d.support
    · have found : (.blake,m) ∈ r.support := List.mem_filter.mpr ⟨known,decide_eq_true active⟩
      exact (r.stream w .blake m n found).symm
    · rw [r.untouched w (fun hit => known (List.mem_filter.mp hit).1),d.installed_eq s h closed mem]
      exact (d.untouched w known n).symm

-- The observer sees the whole suite. It can run arbitrary adaptive
-- programs before and after the response, including on refusals.
theorem routing {A B : Type} (closed : d.Closed) (nd : d.leaves.Nodup)
    (response : World → A)
    (fixed : ∀ x y, ProtectedSuite.Agrees (hashes x.1) (hashes y.1) →
      (∀ k, d.Retained keep k → y.2.2 k = x.2.2 k) → response y = response x)
    (see : NativeFri.Suite → A → B) :
    ((d.pool s h).map fun w => see (d.installed w) (response w)).Perm
    ((d.pool s h).map fun w => see (d.partialSuite keep w) (response w)) := by
  let r := d.extra keep
  have perm : ((d.pool s h).map r.swap).Perm (d.pool s h) :=
    r.perm_on s h (d.covered keep closed) nd (fun _ hit => (List.mem_filter.mp hit).1)
  have law := perm.map (fun w => see (d.partialSuite keep w) (response w))
  rw [List.map_map] at law
  apply List.Perm.trans _ law
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro w mem
  dsimp only [Function.comp_apply]
  rw [d.installed_partial keep s h closed mem,
    fixed _ _ (d.outside keep w) (d.fixed keep w)]

theorem partial_uniform {A : Type} (closed : d.Closed) (nd : d.leaves.Nodup)
    (see : NativeFri.Suite → A) :
    ((d.pool s h).map fun w => see (d.partialSuite keep w)).Perm
    ((d.pool s h).map fun w => see (hashes w.1)) := by
  apply (d.routing keep s h closed nd (fun _ => ()) (fun _ _ _ _ => rfl) (fun a _ => see a)).symm.trans
  simpa only [List.map_map,Function.comp_def] using (d.uniform s h closed nd).map see

#print axioms routing
#print axioms partial_uniform
end
end No.ProtectedXof.Manifest
