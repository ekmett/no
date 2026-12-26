import BatchStep

/- Each overlay uses the heights of its own plan. Even across
   different shapes, overlapping lookups force equal nonces. -/
namespace No.Series
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program Entry)
open NativeWorld (Tape hashes)
open ProtectedPrefix (height gold)
open ProtectedSelection.Protocol (cost)
open SingleRelease (Source Space Allocated nonces)
open BatchRows (Item Slot real ideal)
noncomputable section

abbrev Layer := Record.Plan × BatchSuite.Overlay

def install (h : Suite) : List Layer → Suite
  | [] => h
  | (P,b,o)::xs => ProtectedOverlay.install (install h xs) b (height P) (gold P) o

theorem xof (base : Suite) (xs : List Layer) (law : NativeJoint.Xof base) :
    NativeJoint.Xof (install base xs) := by
  induction xs with
  | nil => exact law
  | cons x xs ih => exact ProtectedOverlay.xof _ _ _ _ _ ih

theorem append (base : Suite) (l r : List Layer) :
    install base (l ++ r) = install (install base r) l := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x; rw [List.cons_append,install,ih,install]

theorem agrees (base : Suite) (xs : List Layer) :
    ProtectedSuite.Agrees base (install base xs) := by
  induction xs with
  | nil => exact ⟨rfl,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨_,b,o⟩ := x
    rw [install]
    refine ⟨ih.shake,fun m n safe => ?_⟩
    exact ((ProtectedOverlay.agrees ..).other m n safe).trans (ih.other m n safe)

theorem separate {l r : List Layer} {v : Layer}
    (nd : ((l ++ v::r).map (·.2.1)).Nodup) :
    ∀ y ∈ l ++ r, y.2.1 ≠ v.2.1 := by
  rw [List.map_append,List.map_cons,List.nodup_append] at nd
  intro y hit
  rcases List.mem_append.mp hit with a|b
  · exact nd.2.2 _ (List.mem_map_of_mem a) _ List.mem_cons_self
  · intro eq
    exact (List.nodup_cons.mp nd.2.1).1 (eq ▸ List.mem_map_of_mem b)

private theorem commute (h : Suite) (u v : Layer) (apart : u.2.1 ≠ v.2.1) :
    install h [u,v] = install h [v,u] := by
  obtain ⟨P,b,o⟩ := u
  obtain ⟨Q,c,q⟩ := v
  have same : (install h [(P,b,o),(Q,c,q)]).b3 = (install h [(Q,c,q),(P,b,o)]).b3 := by
    funext msg n
    simp only [install,ProtectedOverlay.install]
    cases l : ProtectedOverlay.lookup b (height P) (gold P) msg <;>
      cases r : ProtectedOverlay.lookup c (height Q) (gold Q) msg <;> try rfl
    exact False.elim (apart (ProtectedOverlay.same_nonce l r))
  exact congrArg (fun f => NativeFri.Suite.mk f h.shake) same

theorem focus (h : Suite) (l r : List Layer) (v : Layer)
    (fresh : ∀ a ∈ l ++ r, a.2.1 ≠ v.2.1) :
    install h (l ++ v::r) =
      ProtectedOverlay.install (install h (l++r)) v.2.1 (height v.1) (gold v.1) v.2.2 := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have ne := fresh u List.mem_cons_self
    obtain ⟨P,b,o⟩ := u
    rw [List.cons_append,List.cons_append,install,
      ih (fun y hit => fresh y (List.mem_cons_of_mem _ hit))]
    exact commute (install h (l++r)) (P,b,o) v ne

theorem preserve (base : Suite) (xs : List Layer)
    {es : List Entry} {old : List Bytes} {e : Entry}
    (safe : ∀ x ∈ xs, ProtectedNonce.Safe x.2.1 es old) (seen : e ∈ es) (n : Nat) :
    NativeJoint.stream (install base xs) e.query.engine e.query.input n =
      NativeJoint.stream base e.query.engine e.query.input n := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_,b,o⟩ := x
    rw [install]
    exact ((safe _ List.mem_cons_self).preserve seen _ _ _ _ n).trans
      (ih (fun y h => safe y (List.mem_cons_of_mem _ h)))

theorem replay {A : Type} (base : Suite) (xs : List Layer)
    (prog : Program A) {old : List Bytes}
    (safe : ∀ x ∈ xs, ProtectedNonce.Safe x.2.1 (prog.run base).1 old) :
    prog.run (install base xs) = prog.run base := by
  apply prog.replay
  intro e seen
  exact (preserve base xs safe seen e.query.width).trans (prog.agrees e seen)

variable {P : Record.Plan} {c : Source P} {s : Space P} {x : Tape}
  {i : Item P} {A : Type} {a : NativeRaw.Support} {w n : Nat}

def observeAt (c : Source P) (x : Tape) (b : Bytes) (others : List Layer)
    (observe : RawPrivacy.Observer A) (slot : Slot) : RawPrivacy.Result A :=
  BatchRows.observeOn c x b (install (hashes x) others) observe slot

theorem one (ok : Allocated c s a w) (hx : x ∈ s.suites) (inside : i.1 ∈ nonces)
    (others : List Layer) (obs : RawPrivacy.Observer A)
    (bound : RawPrivacy.Bounded
      {(c.start (x,i.1)) with hash := install (hashes x) others} P obs n) :
    0 < (real c s x i).length ∧ 0 < (ideal c s x i.1).length ∧
    LateMask.Close 1 (cost n)
      ((real c s x i).map (observeAt c x i.1 others obs))
      ((ideal c s x i.1).map (observeAt c x i.1 others obs)) :=
  BatchRows.oneAt ok hx inside _ (agrees ..)
    (xof _ _ (NativeWorld.xof x)) obs bound

#print axioms xof
#print axioms agrees
#print axioms append
#print axioms separate
#print axioms focus
#print axioms preserve
#print axioms replay
#print axioms one
end
end No.Series
