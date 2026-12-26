import GoldAgenda
import NativeDraw
import NativeRefusal
import GoldRotatedPaths

/- The selector consumes every SHAKE prefix through the winning
   counter. One outside-point entry owns the whole rejection sampler,
   with the first counter as its canonical group address. -/
namespace No.GoldFirst
open GoldAgenda LinkedRetry LinkedTrial NativeFri
open NativeProjection (Selection First)
open PriorFixation (Pin Counter)
open NativeAddress (Address scope)
open Encoding (Bytes)

def candidate (p : Parameters) (hash : Suite) (E : Experiment Unit)
    (pin : Pin) (i : Counter) : Draw p :=
  let msg := PriorFixation.projection pin i
  .issued ⟨.shake,msg,0⟩ (.candidate E) (NativeRetry.pair (hash.shake msg 32))

def candidates (p : Parameters) (hash : Suite) (E : Experiment Unit)
    (pin : Pin) (sel : Selection) : List (Draw p) :=
  (List.range (sel.counter+1)).map fun i => candidate p hash E pin (Fin.ofNat _ i)

def point (p : Parameters) {E : Experiment Unit} {sel : Selection}
    (L : Late E p.late sel) (pin : Bytes) (head : Public)
    (shift u : FieldOf sel) : Draw p :=
  let msg := (Address.outside (scope pin head shift) 0).bytes
  .issued ⟨.blake,msg,0⟩ (.outside L) u

variable {p : Parameters} {hash : Suite} {E : Experiment Unit}
    {pin : Pin} {sel : Selection} {log : History p}

theorem candidates_seen (recorded : Recorded log (candidates p hash E pin sel))
    (i : Counter) (le : i.val ≤ sel.counter) :
    Seen log (.candidate E) (NativeRetry.pair (hash.shake (PriorFixation.projection pin i) 32)) := by
  apply recorded (candidate p hash E pin i)
  apply List.mem_map.mpr
  refine ⟨i.val,List.mem_range.mpr (Nat.lt_succ_of_le le),?_⟩
  have eq : Fin.ofNat (256^4) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [eq]

-- For a real first success the bounded counter encoding never wraps.
theorem distinct (p : Parameters) (E : Experiment Unit) (first : First hash pin.val sel) :
    ((candidates p hash E pin sel).map Draw.key).Nodup := by
  rw [candidates,List.map_map]
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j hi hj diff eq
  have bound : sel.counter < 256^4 := Nat.lt_trans first.1 (by decide)
  have small (n : Nat) (mem : n ∈ List.range (sel.counter+1)) : n < 256^4 :=
    Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (List.mem_range.mp mem)) bound
  have same : PriorFixation.projection pin (Fin.ofNat _ i) =
      PriorFixation.projection pin (Fin.ofNat _ j) := congrArg Key.message eq
  have equal := congrArg Fin.val (PriorFixation.distinct same).2
  rw [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt (small i hi),Nat.mod_eq_of_lt (small j hj)] at equal
  exact diff equal

theorem selected (first : First hash pin.val sel)
    (recorded : Recorded log (candidates p hash E pin sel)) :
    Selected log E sel := by
  have hit := NativeRetry.first_pair first
  exact ⟨_,candidates_seen recorded first.counter (Nat.le_refl _),Prod.mk.inj hit⟩

theorem point_seen {L : Late E p.late sel} {root : Bytes} {head : Public} {shift u : FieldOf sel}
    (recorded : Recorded log [point p L root head shift u]) :
    Seen log (.outside L) u :=
  recorded _ List.mem_cons_self

-- Freshness is required on the full first-issue population, including
-- unsuccessful candidate tests. Only 124 bits index the modulus.
theorem candidate_law {Ω : Type} {s : List Ω} {hashes : Ω → Suite} {i : Counter}
    (size : ∀ ω ∈ s, ((hashes ω).shake (PriorFixation.projection pin i) 32).length = 32)
    (raw : FreshDraw.Fresh s (fun ω => (hashes ω).shake (PriorFixation.projection pin i) 32)
      (256^32)) :
    (Query.candidate (p:=p) E).law s (fun ω =>
      NativeRetry.pair ((hashes ω).shake (PriorFixation.projection pin i) 32)) := by
  exact NativeDraw.candidate (pin:=pin) (i:=i) (p:=E.rows.plan) (n:=p.late) size raw [] []

theorem scanned (p : Parameters) (E : Experiment Unit) (first : First hash pin.val sel)
    (i : Nat) (le : i ≤ sel.counter) :
    ∃ j : Counter, j.val = i ∧ candidate p hash E pin j ∈ candidates p hash E pin sel ∧
      let bs := hash.shake (PriorFixation.projection pin j) 32
      bs.length = 32 ∧ PrimeCheck.test (CandidateMask.key (Encoding.decode (bs.take 16)))
        (Encoding.decode (bs.drop 16)) = if i = sel.counter then some sel.w else none := by
  obtain ⟨j,rfl,len,answers⟩ := NativeAddress.candidates first i le
  refine ⟨j,rfl,?_,len,answers⟩
  apply List.mem_map.mpr
  refine ⟨j.val,List.mem_range.mpr (Nat.lt_succ_of_le le),?_⟩
  rw [show Fin.ofNat (256^4) j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]

variable {root : Bytes} {head : Public} {fuel : Nat} {shift u : FieldOf sel}

-- The counter-zero key names all 128 possible inputs, not only
-- the first XOF block. Earlier failed counters and the winning value
-- are determined by these streams.
theorem point_key (L : Late E p.late sel) (root : Bytes) (head : Public)
    (shift u : FieldOf sel) :
    (point p L root head shift u).key =
      ⟨.blake,NativeRefusal.pointMessage sel.field root head shift ++ Encoding.little 4 0,0⟩ := rfl

def FromGroup (hash : Suite) (fuel : Nat) (sel : Selection) (root : Bytes)
    (head : Public) (shift u : FieldOf sel) :=
  outsidePoint hash fuel sel.field root head shift = .ok u ∧
  NativeAddress.Outside hash fuel (scope root head shift) head shift u ∧
  ∀ alt : Suite, (∀ i < 128, ∀ n, hash.b3 (Address.outside (scope root head shift) i).bytes n =
    alt.b3 (Address.outside (scope root head shift) i).bytes n) →
    outsidePoint alt fuel sel.field root head shift = .ok u

theorem point_agrees {alt : Suite} (aligned : cosetShift sel.field head.size = some shift)
    (same : ∀ i < 128, ∀ n, hash.b3 (Address.outside (scope root head shift) i).bytes n =
      alt.b3 (Address.outside (scope root head shift) i).bytes n) :
    (outsidePoint hash fuel sel.field root head shift).toOption =
      (outsidePoint alt fuel sel.field root head shift).toOption := by
  let sc := scope root head shift
  have base : NativeExposure.startShift sel sc = shift := by
    change (cosetShift sel.field head.size).getD 0 = shift
    rw [aligned]; rfl
  have shape : NativeSearch.Aligned sc sel := by rw [NativeSearch.Aligned,base]; rfl
  have agree : NativeSearch.reply hash (.outside sc 0) = NativeSearch.reply alt (.outside sc 0) :=
    funext fun i => funext fun n => same (i%128) (Nat.mod_lt _ (by decide)) n
  have eq := NativeHistory.outside_eq (fuel:=fuel) agree shape
  rw [base] at eq
  change (outsidePoint hash fuel sel.field root head shift).toOption =
    (outsidePoint alt fuel sel.field root head shift).toOption at eq
  exact eq

theorem from_group (aligned : cosetShift sel.field head.size = some shift)
    (ok : outsidePoint hash fuel sel.field root head shift = .ok u) :
    FromGroup hash fuel sel root head shift u := by
  refine ⟨ok,NativeAddress.outside ok,?_⟩
  intro alt same
  have eq := point_agrees (fuel:=fuel) aligned same
  rw [ok] at eq
  cases h : outsidePoint alt fuel sel.field root head shift with
  | error => rw [h] at eq; contradiction
  | ok v => rw [h] at eq; exact congrArg Except.ok (Option.some.inj eq).symm

-- Completion is a partition of the current history. The failing
-- population includes sampler exhaustion and never supplies a point.
variable {Ω : Type} {s : List Ω} {hashes : Ω → Suite} (L : Late E p.late sel)

def Law (s : List Ω) (result : Ω → Option (FieldOf sel)) :=
  let read := fun ω => (result ω).getD 0
  ∃ yes no, s.Perm (yes ++ no) ∧ (Query.outside (p:=p) L).law yes read ∧
    (∀ ω ∈ yes, result ω = some (read ω)) ∧ (∀ ω ∈ no, result ω = none)

theorem Law.issued {result : Ω → Option (FieldOf sel)} (law : Law L s result) :
    (Query.outside (p:=p) L).law (s.filter fun ω => (result ω).isSome)
      (fun ω => (result ω).getD 0) := by
  obtain ⟨yes,no,perm,fresh,hit,miss⟩ := law
  have sub := perm.filter fun ω => (result ω).isSome
  have kept : (yes.filter fun ω => (result ω).isSome) = yes :=
    List.filter_eq_self.mpr (fun ω h => by rw [hit ω h]; rfl)
  have refused : (no.filter fun ω => (result ω).isSome) = [] :=
    List.filter_eq_nil_iff.mpr (by intro ω h; simp [miss ω h])
  rw [List.filter_append,kept,refused,List.append_nil] at sub
  intro x
  have eq := (sub.filter fun ω => @decide ((result ω).getD 0 = x) (Classical.propDecidable _)).length_eq
  rw [← Distance.filter_count,eq,Distance.filter_count,sub.length_eq]
  exact fresh x

def Raw (s : List Ω) (hashes : Ω → Suite) (fuel : Nat) (sel : Selection)
    (root : Bytes) (head : Public) (shift : FieldOf sel) (n : Nat) :=
  NativeRefusal.Counters hashes fuel sel.field
    (NativeRefusal.pointMessage sel.field root head shift)
    n shift (List.range' 0 128) s

def readPoint (hash : Suite) (fuel : Nat) (sel : Selection) (root : Bytes)
    (head : Public) (shift : FieldOf sel) :=
  (outsidePoint hash fuel sel.field root head shift).toOption

-- In particular v1 takes exclusions=5. If the v2 history records
-- the point even on a later rotation failure, the same law suffices.
theorem outside_law (cost : 5 ≤ p.exclusions) (width : head.size = 4*p.late)
    (raw : Raw s hashes fuel sel root head shift p.late) :
    Law L s (fun ω => readPoint (hashes ω) fuel sel root head shift) := by
  obtain ⟨yes,no,perm,fresh,ok,fail⟩ :=
    NativeRefusal.outside_law (hash:=hashes) (integer:=root) sel.passed width
      (by have := L.dom.size; omega) shift raw
  refine ⟨yes,no,perm,?_,?_,?_⟩
  · have big : 2^253 < sel.field.q := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).1
    have le : outsideSize p.late p.exclusions ≤ sel.field.q-1-5*p.late := by
      have := Nat.mul_le_mul_right p.late cost
      unfold outsideSize
      omega
    exact fun x => Nat.le_trans (Nat.mul_le_mul_right _ le) (fresh x)
  · exact fun ω mem => congrArg Except.toOption (ok ω mem)
  · intro ω mem
    dsimp only [readPoint]
    cases h : outsidePoint (hashes ω) fuel sel.field root head shift with
    | error => rfl
    | ok v => exact False.elim (fail ω mem v h)

-- In v2 the extra coset test is applied exactly once to a completed
-- point. A failure rejects rather than advancing the outside counter.
def rotated (hash : Suite) (fuel : Nat) (sel : Selection) (root : Bytes)
    (head : Public) (shift scale : FieldOf sel) : Option (FieldOf sel) := do
  let u ← readPoint hash fuel sel root head shift
  guard ((u / scale)^head.size ≠ shift^head.size)
  return u

private theorem divided {F : Type} [Lean.Grind.Field F] {r : Ω → F} {den : Nat}
    (fresh : FreshDraw.Fresh s r den) {scale : F} (nz : scale ≠ 0) :
    FreshDraw.Fresh s (fun ω => r ω / scale) den := by
  intro x
  apply Nat.le_trans _ (fresh (x*scale))
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro ω _ eq
  change r ω / scale = x at eq
  grind

theorem rotated_law (cost : p.exclusions = 9) (width : head.size = 4*p.late)
    (small : p.late ≤ 2^15) {scale : FieldOf sel} (nz : scale ≠ 0)
    (raw : Raw s hashes fuel sel root head shift p.late) :
    Law L s (fun ω => rotated (hashes ω) fuel sel root head shift scale) := by
  classical
  have pos : 0 < p.late := by have := L.dom.size; omega
  let read := fun ω => (readPoint (hashes ω) fuel sel root head shift).getD 0
  let pass := fun ω => (read ω / scale)^head.size ≠ shift^head.size
  let step := fun ω => rotated (hashes ω) fuel sel root head shift scale
  obtain ⟨yes,no,perm,fresh,ok,fail⟩ :=
    NativeRefusal.outside_law (hash:=hashes) (integer:=root) sel.passed width pos shift raw
  have big : 2^253 < sel.field.q := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).1
  have mass := FieldDraw.powers (divided (r:=read) fresh nz) (shift^head.size)
    (show 0 < head.size by omega)
  have cut : FreshDraw.Fresh (FieldDraw.keep yes pass) read
      (sel.field.q-1-5*p.late-head.size) :=
    FieldDraw.restrict (by omega : 0 < sel.field.q-1-5*p.late) fresh pass
      (by simpa only [pass,Classical.not_not,ne_eq] using mass)
  have done (ω) (mem : ω ∈ yes) :
      step ω = if pass ω then some (read ω) else none := by
    have yes : readPoint (hashes ω) fuel sel root head shift = some (read ω) :=
      congrArg Except.toOption (ok ω mem)
    simp [step,rotated,yes,guard,pass]; split <;> rfl
  have same (ω) (mem : ω ∈ FieldDraw.keep yes pass) : step ω = some (read ω) := by
    obtain ⟨my,h⟩ := List.mem_filter.mp mem
    have keep : pass ω := by simpa using h
    exact (done ω my).trans (if_pos keep)
  have part : yes.Perm (FieldDraw.keep yes pass ++ FieldDraw.drop yes pass) :=
    (List.filter_append_perm _ _).symm
  refine ⟨FieldDraw.keep yes pass, FieldDraw.drop yes pass ++ no,
    perm.trans (by rw [← List.append_assoc]; exact part.append_right _),?_,?_,?_⟩
  · have le : outsideSize p.late p.exclusions ≤ sel.field.q-1-5*p.late-head.size := by
      rw [cost]; unfold outsideSize; omega
    intro x
    apply Nat.le_trans _ (cut x)
    apply Nat.mul_le_mul le
    exact Distance.mono fun ω mem eq => by
      change (step ω).getD 0 = x at eq
      rw [same ω mem] at eq
      exact eq
  · intro ω mem
    change step ω = some ((step ω).getD 0)
    rw [same ω mem]; rfl
  · intro ω mem
    change step ω = none
    rcases List.mem_append.mp mem with my | mn
    · obtain ⟨inYes,h⟩ := List.mem_filter.mp my
      exact (done ω inYes).trans (if_neg (by simpa using h))
    · have no : readPoint (hashes ω) fuel sel root head shift = none := by
        unfold readPoint
        cases eq : outsidePoint (hashes ω) fuel sel.field root head shift with
        | error => rfl
        | ok v => exact False.elim (fail ω mn v eq)
      simp [step,rotated,no]

variable {sourceDigest compiledDigest : Bytes} {packet : GoldLate.Packet}
    {active h bytes : Nat}

-- The plain transcript uses the paired commitment as its table.
theorem v1 {r : GoldLate.Result}
    (pass : GoldLate.verify hash fuel sourceDigest compiledDigest root active h bytes packet = some r) :
    let t := r.transcript
    First hash root r.sel ∧
    GoldLate.binding hash sourceDigest compiledDigest root active h bytes packet = some t.header.table ∧
    FromGroup hash fuel r.sel root t.header t.shift t.outside := by
  obtain ⟨selected,_,_,_,_,derive⟩ := GoldLate.sources pass
  obtain ⟨_,_,_,shift,_,point,_⟩ := NativeFri.sources derive
  exact ⟨NativeProjection.first selected,(GoldLate.header pass).2.1,from_group shift point⟩

-- Before the rotation check v3 uses the paired commitment B. The
-- replacement digest covering all eight openings is not available yet.
def base (r : GoldRotatedLate.Result) (table : Bytes) : Public :=
  let t := r.late.transcript
  ⟨none,t.header.size,table,t.header.initial⟩

theorem v3 {r : GoldRotatedLate.Result} {nonce : Bytes} {earlyRows : Nat} {plan : Record.Plan}
    (pass : GoldRotatedLate.verify hash fuel sourceDigest compiledDigest root nonce
      active h bytes earlyRows packet plan = some r) :
    let t := r.late.transcript
    First hash root r.late.sel ∧ ∃ table,
      GoldRotatedLate.binding hash sourceDigest compiledDigest root active h bytes packet = some table ∧
      FromGroup hash fuel r.late.sel root (base r table) t.shift t.outside ∧
      rotated hash fuel r.late.sel root (base r table) t.shift r.scale = some t.outside := by
  intro t
  obtain ⟨_,_,_,table,bind,derive⟩ := GoldRotatedLate.sources pass
  obtain ⟨size,initial,_,shift,point,_,_,_,away,_⟩ := GoldRotatedLate.derived derive
  refine ⟨NativeProjection.first (GoldRotatedLate.pinned pass).1,table,bind,?_,?_⟩
  · unfold base
    dsimp only
    rw [size,initial]
    exact from_group shift point
  · unfold rotated readPoint base GoldRotatedLate.Result.scale t
    dsimp only
    rw [size,initial,point]
    simp [Except.toOption,guard,away]

#print axioms distinct
#print axioms selected
#print axioms scanned
#print axioms candidate_law
#print axioms from_group
#print axioms Law.issued
#print axioms outside_law
#print axioms rotated_law
#print axioms v1
#print axioms v3
end No.GoldFirst
