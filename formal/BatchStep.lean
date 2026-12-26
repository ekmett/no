import BatchRows
import BatchModelCongruence

/- Freeze all but one record and all the other installed nonce
   tables. The remaining observer reads the entire shared suite,
   including public answers and the suffixes of protected inputs. -/
namespace No.BatchRows
open Encoding (Bytes)
open NativeWorld (Tape hashes)
open NativeCalls (Program Entry)
open SingleRelease (Source Space Allocated nonces)
open ProtectedCausal (base)
open ProtectedOracle (Instance)
open ProtectedSelection.Protocol (cost)
open BatchHybrid (product)
open BatchSuite (Overlay)
open BatchManifest (Profile Short)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {c : Source P} {s : Space P} {x : Tape}
  {i : Item P} {A B : Type} {a : NativeRaw.Support} {w n r : Nat}

theorem ideal_short {b : Bytes} {v : Slot} (hit : v ∈ ideal c s x b) {bs}
    (emitted : v.file = some bs) : bs.length ≤ 8*2^20 := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
  exact BatchModel.short _ _ z hz bs emitted

def observeOn (c : Source P) (x : Tape) (b : Bytes) (h : NativeFri.Suite)
    (observe : RawPrivacy.Observer A) (slot : Slot) : RawPrivacy.Result A :=
  let p := c.start (x,b)
  let q := {p with hash := h}
  (slot.file,(observe slot.file).run (Instance.install q P slot.table).hash)

theorem oneAt (ok : Allocated c s a w) (hx : x ∈ s.suites) (inside : i.1 ∈ nonces)
    (h : NativeFri.Suite) (eq : ProtectedSuite.Agrees (hashes x) h) (lawful : NativeJoint.Xof h)
    (obs : RawPrivacy.Observer A)
    (bound : RawPrivacy.Bounded
      {(c.start (x,i.1)) with hash := h} P obs n) :
    0 < (real c s x i).length ∧ 0 < (ideal c s x i.1).length ∧
    LateMask.Close 1 (cost n)
      ((real c s x i).map (observeOn c x i.1 h obs))
      ((ideal c s x i.1).map (observeOn c x i.1 h obs)) := by
  let d := c.setup (x,i.1)
  let e : OrdinaryPrivacy.Setup {(c.start (x,i.1)) with hash := h} P :=
    ⟨⟨c.parsed,c.supported,c.zero,c.limits⟩,d.nonce,lawful⟩
  have mem : (x,i.1) ∈ s.indices :=
    List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨i.1,inside,rfl⟩⟩
  have law := OrdinaryPrivacy.bound e i.2 (RawPrivacy.compile {(c.start (x,i.1)) with hash := h} P obs n) s.tapes (s.keys i.1)
    (SingleRelease.protected_uniform d e eq _ (ok.balance _ mem))
    (ok.table i.1 inside).1
    (SingleRelease.protected_covers d e eq _ _ _ (ok.included _ mem i.2))
  erw [← RawPrivacy.release_eq obs n e i.2 bound] at law
  have model := BatchModel.simulated e (s.keys i.1) obs n bound
  rw [BatchModel.congruent d e eq] at model
  unfold RawPrivacy.model at model
  erw [model] at law
  have realEq : RawPrivacy.released e i.2 obs s.tapes (s.keys i.1) =
      (real c s x i).map (observeOn c x i.1 h obs) := by
    simp only [RawPrivacy.released,SingleRelease.protected_eq d e eq,real,List.map_flatMap,
      List.map_map,Function.comp_def]
    rfl
  rw [realEq] at law
  refine ⟨by simpa only [List.length_map] using law.1,
    by simpa only [ideal,List.length_map] using law.2.1,?_⟩
  rw [ideal,List.map_map]
  exact law.2.2

def observeAt (c : Source P) (x : Tape) (b : Bytes) (others : List Overlay)
    (observe : RawPrivacy.Observer A) (slot : Slot) : RawPrivacy.Result A :=
  observeOn c x b (BatchSuite.install P (hashes x) others) observe slot

theorem one (ok : Allocated c s a w) (hx : x ∈ s.suites) (inside : i.1 ∈ nonces)
    (others : List Overlay) (obs : RawPrivacy.Observer A)
    (bound : RawPrivacy.Bounded
      {(c.start (x,i.1)) with hash := BatchSuite.install P (hashes x) others} P obs n) :
    0 < (real c s x i).length ∧ 0 < (ideal c s x i.1).length ∧
    LateMask.Close 1 (cost n)
      ((real c s x i).map (observeAt c x i.1 others obs))
      ((ideal c s x i.1).map (observeAt c x i.1 others obs)) :=
  oneAt ok hx inside _ (BatchSuite.agrees ..)
    (BatchSuite.xof _ _ _ (NativeWorld.xof x)) obs bound

theorem positive (ok : Allocated c s a w) (hx : x ∈ s.suites) (inside : i.1 ∈ nonces) :
    0 < (real c s x i).length ∧ 0 < (ideal c s x i.1).length := by
  let obs : RawPrivacy.Observer Unit := fun _ => .done ()
  have law := one (n:=0) ok hx inside [] obs (by intro _ _ _; exact Nat.le_refl _)
  exact ⟨law.1,law.2.1⟩

abbrev After (B A : Type) := List Entry × B → List (Option Bytes) → Program A
abbrev View (B A : Type) := (List Entry × B) × List (Option Bytes) × List Entry × A

def view (P : Record.Plan) (x : Tape) (pre : Program B) (post : After B A)
    (vs : List Slot) : View B A :=
  let h := full P x vs
  let first := pre.run h
  let out := files vs
  (first,out,(post first out).run h)

def replace (first : List Entry × B) (l r : List Slot) (v : RawPrivacy.Result A) :
    View B A :=
  (first,l.map Slot.file ++ v.1 :: r.map Slot.file,v.2)

variable {pre : Program B} {post : After B A} {old bs : List Bytes}
    {l right vs : List Slot} {slot : Slot}

theorem preserve (good : BatchNonce.Good (pre.run (hashes x)).1 old (vs.map Slot.nonce)) :
    pre.run (full P x vs) = pre.run (hashes x) := by
  apply BatchSuite.replay (old:=old)
  intro t hit
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
  exact good.2 _ (List.mem_map_of_mem hv)

theorem focus (good : BatchNonce.Good (pre.run (hashes x)).1 old
      ((l ++ slot::right).map Slot.nonce))
    (size : slot.nonce.length = 32) (c : Source P) (post : After B A) :
    let first := pre.run (hashes x)
    let obs := fun v => post first (l.map Slot.file ++ v::right.map Slot.file)
    view P x pre post (l ++ slot::right) =
      replace first l right (observeAt c x slot.nonce (layers l ++ layers right) obs slot) := by
  have sep := separate good.1
  let others := layers l ++ layers right
  let p := c.start (x,slot.nonce)
  have eq : full P x (l ++ slot::right) =
      (Instance.install {p with hash := BatchSuite.install P (hashes x) others} P slot.table).hash := by
    have width : p.nonce = slot.nonce := by
      simp [p,SingleRelease.Source.start,NativeMerkle.pin,size]
    unfold full layers
    rw [List.map_append,List.map_cons,Slot.layer]
    unfold layers at sep
    rw [BatchSuite.focus _ _ _ _ _ _ sep]
    simp only [Instance.install,width]
    rfl
  rw [view,preserve (P:=P) good,clean good.1,List.map_append,List.map_cons,eq]
  rfl

theorem conditional (ok : Allocated c s a w) (hx : x ∈ s.suites)
    (f : Profile r pre post) (is : List (Item P)) (size : is.length = r)
    (inside : is.map Prod.fst ⊆ nonces)
    (good : BatchNonce.Good (pre.run (hashes x)).1 old (is.map Prod.fst)) :
    LateMask.Close 1 (r * cost f.N)
      ((product (is.map (real c s x))).map (view P x pre post))
      ((product ((is.map Prod.fst).map (ideal c s x))).map (view P x pre post)) := by
  let sim := fun j : Item P => ideal c s x j.1
  have live (j) (hj : j ∈ is) :=
    positive (i:=j) ok hx (inside (List.mem_map_of_mem hj))
  rw [List.map_map,← congrArg (· * cost f.N) size]
  simp only [Function.comp_def]
  apply BatchHybrid.hybrid is (real c s x) sim _ live
  intro before j after eq l hl right hr
  have mem := inside (List.mem_map_of_mem (a:=j) (by rw [eq]; simp))
  have len := LateMask.draw_length mem
  have leftEq := names hl (fun _ _ hit => ideal_nonce (c:=c) (s:=s) (x:=x) hit)
  have rightEq := names hr (fun _ _ hit => real_nonce hit)
  have n : (l.map Slot.file ++ right.map Slot.file).length + 1 = r := by
    have lsize := congrArg List.length leftEq
    have rsize := congrArg List.length rightEq
    rw [eq] at size
    simp only [List.length_map,List.length_append,List.length_cons] at lsize rsize size ⊢
    omega
  have short : Short (l.map Slot.file ++ right.map Slot.file) := by
    intro v hit bytes emitted
    rcases List.mem_append.mp hit with left | later
    · obtain ⟨u,yes,rfl⟩ := List.mem_map.mp left
      obtain ⟨k,_,origin⟩ := each (BatchHybrid.mem.mp hl) yes
      exact ideal_short (c:=c) (s:=s) (x:=x) (b:=k.1) origin emitted
    · obtain ⟨u,yes,rfl⟩ := List.mem_map.mp later
      obtain ⟨k,_,origin⟩ := each (BatchHybrid.mem.mp hr) yes
      exact real_short origin emitted
  let first := pre.run (hashes x)
  let obs := fun v => post first (l.map Slot.file ++ v :: right.map Slot.file)
  let others := layers l ++ layers right
  let p := c.start (x,j.1)
  let full := {p with hash := BatchSuite.install P (hashes x) others}
  have law := f.bounded (NativeWorld.xof x) full P
    (BatchSuite.xof P (hashes x) others (NativeWorld.xof x)) (l:=l.map Slot.file) (r':=right.map Slot.file) n short
  have swap (slot : Slot) (same : slot.nonce = j.1) :
      view P x pre post (l ++ slot::right) =
        replace first l right (observeAt c x j.1 others obs slot) := by
    have safe : BatchNonce.Good (pre.run (hashes x)).1 old ((l ++ slot::right).map Slot.nonce) := by
      rw [List.map_append,List.map_cons,leftEq,rightEq,same]
      rwa [eq,List.map_append,List.map_cons] at good
    rw [focus safe (same.symm ▸ len) c post,same]
  have close := ((one (i:=j) ok hx mem others obs law).2.2).map (replace first l right)
  rw [List.map_map,List.map_map] at close
  have honest := List.map_congr_left (l:=real c s x j)
    (fun t ht => swap t (real_nonce ht))
  have simulated := List.map_congr_left (l:=sim j)
    (fun t ht => swap t (ideal_nonce (c:=c) (s:=s) (x:=x) (b:=j.1) ht))
  rw [honest,simulated]
  exact close

#print axioms oneAt
#print axioms one
#print axioms positive
#print axioms focus
#print axioms conditional
end
end No.BatchRows
