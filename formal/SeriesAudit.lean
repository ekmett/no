import SeriesCaller
import SeriesPrivacy

/- Fix the public statements before the oracle prelude. Each private
   list supplies exactly one input per statement. The client can adapt
   its oracle traffic, consume a prefix, and branch on every verdict. -/
namespace No.Series
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open NativeCalls (Program)
open NativeFri (Suite)
open NativeWorld (pool hashes)
open NativeRaw (Support)
open LinkedBatch (Caller Link Calls Result View released)
open LateMask (Close)
variable {A B : Type} (cs : List Link) (pre : Program B) (caller : Caller B A)

-- Keep each link's own public type. The list of links fixes the order
-- and dimensions without requiring all public statements to have one type.
def Public : List Link → Type
  | [] => Unit
  | c::rest => (c.X × ByteArray) × Public rest

def statements : (links : List Link) → Public links
  | [] => ()
  | c::rest => ((c.publicData,c.text.toUTF8),statements rest)

def disclose (cs : List Link) (out : View B A) := (statements cs,out)

noncomputable section

def present (h : Suite) (fs : List (Option Bytes)) : View B A :=
  let first := pre.run h
  (first,online h (caller first) cs fs [])

def publication (support : Support) (horizon : Nat) (vs : List ByteArray) :=
  (pool support horizon).flatMap fun x =>
    (emitted cs vs (hashes x)).map (present cs pre caller (hashes x))

-- The returned events expose the ordered prefix of releases and the
-- complete intervening oracle traffic, including the physical readers.
def Honest (support : Support) (horizon : Nat) (vs : List ByteArray) (out : View B A) :=
  ∃ x ∈ pool support horizon, ∃ fs ∈ emitted cs vs (hashes x),
    out = present cs pre caller (hashes x) fs ∧ Verified (hashes x) cs fs ∧
    ∃ result rest, fs = released out.2.1 ++ rest ∧
      out.2.2 = some ((released out.2.1).map Option.isSome,result) ∧
      (result = none → rest = [])

def margin (r Q N prior : Nat) :=
  2 * (BatchRelease.error r Q N prior + r*(3*2^256))

def Privacy (e : Nat) (support : Support) (horizon : Nat) :=
  let real := publication cs pre caller support horizon
  (∀ vs, Issued cs vs → 0 < (real vs).length ∧ ∀ out ∈ real vs,
    Honest cs pre caller support horizon vs out) ∧
  ∀ left right, Issued cs left → Issued cs right → Close 1 e (real left) (real right)

variable {cs pre caller} {support : Support} {horizon : Nat} {ss : List Station}
    {vs : List ByteArray}

theorem Privacy.disclosed {e : Nat} (ok : Privacy cs pre caller e support horizon)
    {left right : List ByteArray} (a : Issued cs left) (b : Issued cs right) :
    Close 1 e
      ((publication cs pre caller support horizon left).map (disclose cs))
      ((publication cs pre caller support horizon right).map (disclose cs)) :=
  (ok.2 left right a b).map (disclose cs)

theorem recorded (ready : Issued cs vs) {out : View B A}
    (hit : out ∈ publication cs pre caller support horizon vs) :
    Honest cs pre caller support horizon vs out := by
  obtain ⟨x,mem,inside⟩ := List.mem_flatMap.mp hit
  obtain ⟨fs,files,rfl⟩ := List.mem_map.mp inside
  have good := verified (NativeWorld.xof x) ready files
  exact ⟨x,mem,fs,files,rfl,good,summary good (caller (pre.run (hashes x))) []⟩

theorem publication_eq (pre : Program B) (caller : Caller B A) {rs : List Row}
    (same : ∀ h, emitted cs vs h = streams rs h) :
    publication cs pre caller support horizon vs =
      (runs support horizon pre (BatchAdaptive.post (strategy cs caller)) rs).map
        BatchAdaptive.project := by
  rw [publication,runs,List.map_flatMap]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x _
  rw [same,List.map_map]
  apply List.map_congr_left
  intro files _
  exact congrArg (pre.run (hashes x),·)
    (audit_eq (NativeWorld.xof x) (caller (pre.run (hashes x))) cs files []).symm

theorem positive (pre : Program B) (caller : Caller B A) {rs : List Row}
    (same : ∀ h, emitted cs vs h = streams rs h) :
    0 < (publication cs pre caller support horizon vs).length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro x
  rw [List.length_map,same]
  exact streams_positive ..

variable (cs : List Link) (pre : Program B) (caller : Caller B A) (old : List Bytes)

-- The oracle product and all public writer stations are provisioned
-- before either private list. The lists may differ in every coordinate.
theorem bounded (f : BatchManifest.Profile cs.length pre
      (BatchAdaptive.post (strategy cs caller))) :
    GoldShared.Eventually (fun s h => f.support ⊆ s ∧ f.W ≤ h ∧
      (∃ ss, Fitted f s h cs ss) ∧
      Privacy cs pre caller (margin cs.length f.Q f.N old.length) s h) := by
  obtain ⟨names,width,all⟩ := allocate f cs
  refine ⟨names,width,?_⟩
  intro s h sub room
  obtain ⟨base,size,ss,fixed⟩ := all sub room
  refine ⟨base,size,⟨ss,fixed⟩,?_,?_⟩
  · intro vs ready
    obtain ⟨_,_,_,_,same⟩ := rows fixed ready
    exact ⟨positive pre caller same,fun _ hit => recorded ready hit⟩
  · intro left right l r
    obtain ⟨rs,hs,len,ok,one⟩ := rows fixed l
    obtain ⟨ts,ht,_,valid,two⟩ := rows fixed r
    change Close 1 _ (publication _ _ _ _ _ _) (publication _ _ _ _ _ _)
    rw [publication_eq pre caller one,publication_eq pre caller two]
    exact (pairwise old f ok valid len (hs.trans ht.symm)).map _

theorem adaptive :
    let f := BatchManifest.plan cs.length pre (BatchAdaptive.post (strategy cs caller))
    GoldShared.Eventually (Privacy cs pre caller (margin cs.length f.Q f.N old.length)) := by
  intro f
  obtain ⟨names,width,all⟩ := bounded cs pre caller old f
  exact ⟨names,width,fun sub room => (all sub room).2.2.2⟩

-- The caller's own limit excludes verifier work. Charge one reader
-- allowance per potential release, including refusals and early stops.
theorem audited {Q N : Nat} (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) cs.length N) :
    GoldShared.Eventually (Privacy cs pre caller
      (margin cs.length Q (N+cs.length*GoldFinish.perFile 256) old.length)) := by
  obtain ⟨names,width,all⟩ := bounded cs pre caller old (priced cs early later)
  exact ⟨names,width,fun sub room => (all sub room).2.2.2⟩

#print axioms Privacy.disclosed
#print axioms recorded
#print axioms publication_eq
#print axioms positive
#print axioms bounded
#print axioms adaptive
#print axioms audited
end
end No.Series
