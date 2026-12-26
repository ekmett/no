import ProtectedPool
import ProtectedNonce
import OrdinarySource
import RawManifest
import MixtureExceptions

/- One finite ideal experiment. A public source, all address support
   and tape populations are fixed before the satisfying assignment.
   The pre-release program receives the same suite as the producer
   and its continuation. No filter discards an unsafe nonce. -/
namespace No.SingleRelease
open Encoding NativeCalls
open ProtectedPrefix (Prefix height gold)
open ProtectedCausal (Tape base)
open OrdinaryPrivacy (Setup RecordInput prior)
open ProtectedOracle (Instance)
open NativeRaw (Support)
open SaltedBatch (Key)
open DependentMixture (mix)
noncomputable section
set_option exponentiation.threshold 520

structure Source (P : Record.Plan) where
  text : String
  fuel : Nat
  parsed : TextRecord.decodePlan text = some P
  supported : Compare.supported P = true
  zero : GoldRequest.zeroCap P = true
  limits : ProtectedSetup.Limits P

abbrev Index := NativeWorld.Tape × Bytes

noncomputable def nonces := ProverBytes.tape 32

structure Space (P : Record.Plan) where
  support : Support
  blocks : Nat
  keys : Bytes → List Key
  tapes : List (Tape P)

variable {P : Record.Plan} (c : Source P) (s : Space P) (i : Index)

noncomputable def Space.suites := NativeWorld.pool s.support s.blocks

noncomputable def Space.indices := s.suites.flatMap fun x => nonces.map (x,·)

noncomputable def Space.manifest (nonce : Bytes) : ProtectedXof.Manifest :=
  ⟨nonce,height P,gold P,s.support,s.keys nonce⟩

noncomputable def Source.start : Prefix :=
  ⟨NativeWorld.hashes i.1,c.fuel,c.text,(NativeMerkle.pin i.2).val⟩

noncomputable def Source.setup : Setup (c.start i) P :=
  ⟨⟨c.parsed,c.supported,c.zero,c.limits⟩,(NativeMerkle.pin i.2).property,NativeWorld.xof i.1⟩

theorem Space.nonce (mem : i ∈ s.indices) : i.2 ∈ nonces := by
  obtain ⟨_,_,rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,inside,rfl⟩ := List.mem_map.mp rest
  exact inside

theorem Space.live : 0 < s.indices.length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [List.length_map,nonces,ProverBytes.size]
  exact Nat.pow_pos (by decide)

structure Allocated (support : Support) (blocks : Nat) : Prop where
  addresses : support ⊆ s.support
  widths : blocks ≤ s.blocks
  table : ∀ b ∈ nonces, (s.keys b).Nodup ∧ (s.manifest b).Closed
  balance : ∀ j ∈ s.indices, OrdinaryPrivacy.Uniform (c.setup j) s.tapes
  included : ∀ j ∈ s.indices, ∀ w : RecordInput P,
    OrdinaryPrivacy.Covers (c.setup j) w s.tapes (s.keys j.2)

open ProtectedSetup in
private theorem tapes (p : Prefix) (l : Limits P) (fields : List NativeProjection.Selection) :
    ∃ ts : List (Tape P), 0 < ts.length ∧
      ∀ sel ∈ fields, ∀ (u : LinkedComplete.Field sel) (ok : Chosen P sel u), ∃ m, 0 < m ∧
        (ts.map (fun t => t.input l ok)).Perm
          (ProverBytes.Draw.copiesOf m ((script l ok).inputs
            (ProtectedRandom.draws (script l ok)) (LateMask.raw 3))) := by
  obtain ⟨ts,pos,law⟩ := ProtectedTapes.exists_tapes p l fields
  refine ⟨ts,pos,?_⟩
  intro sel hit u ok
  obtain ⟨m,live,same⟩ := law sel hit u ok
  exact ⟨m,live,same⟩
-- Enumerate the reachable selectors across the *whole* public product.
-- Their joint tape has the prescribed marginal for each chosen field.
theorem prepare (addresses : Support) (blocks : Nat) : ∃ space, Allocated c space addresses blocks := by
  obtain ⟨support,keys,sub,complete⟩ := ProtectedXof.ordinary P nonces addresses []
  let empty : Space P := ⟨support,blocks,keys,[]⟩
  let fields := empty.indices.flatMap fun j =>
    (base P).independent.filterMap (OrdinaryPrivacy.select (c.start j) P)
  obtain ⟨ts,pos,law⟩ :=
    tapes (c.start (fun _ => 0,[])) c.limits fields
  let space : Space P := ⟨support,blocks,keys,ts⟩
  refine ⟨space,sub,Nat.le_refl _,?_,?_,?_⟩
  · intro b mem
    exact ⟨(complete b mem).2.1,(complete b mem).2.2.1⟩
  · intro j mem
    refine ⟨pos,?_⟩
    intro labels inside sel hit u ok
    have enroll : sel ∈ fields := by
      change j ∈ empty.indices at mem
      unfold fields
      rw [List.mem_flatMap]
      exact ⟨j,mem,List.mem_filterMap.mpr ⟨labels,inside,hit⟩⟩
    obtain ⟨m,live,same⟩ := law sel enroll u ok
    exact ⟨m,live,same⟩
  · intro j mem w t _ salt _
    exact (complete _ (empty.nonce j mem)).2.2.2.1 _ (prior (c.setup j) w t salt)

noncomputable def UniformSuite :=
  ∀ b ∈ nonces,
    let d := s.manifest b
    let pool := d.pool (base P) s.blocks
    let k := (SaltedOracle.population (base P) (s.keys b)).length
    0 < k ∧ (pool.map d.installed).Perm
      (ProverBytes.Draw.copiesOf k (s.suites.map NativeWorld.hashes))

theorem Allocated.uniform {c : Source P} {s : Space P} {a k} (ok : Allocated c s a k) :
    UniformSuite s := by
  intro b mem
  exact (s.manifest b).copies (base P) s.blocks (ok.table b mem).2 (ok.table b mem).1

variable {A B : Type} (pre : Program B) (post : List Entry × B → RawPrivacy.Observer A)
    (n : Nat) (old : List Bytes) (w : RecordInput P)

abbrev Observation (B A : Type) := (List Entry × B) × RawPrivacy.Result A

-- The two chronological logs include each requested byte count, its
-- answer and all repetition. The second program sees the entire first
-- transcript and the optional file, and can continue after refusal.
noncomputable def actual : List (Observation B A) :=
  s.tapes.flatMap fun t => (base P).independent.flatMap fun salts =>
    (SaltedOracle.population (base P) (s.keys i.2)).map fun world =>
      let hash := (Instance.install (c.start i) P world.2).hash
      let first := pre.run hash
      let v := (prior (c.setup i) w t salts).ordinary world.2
      (first,v,((post first) v).run hash)

noncomputable def model : List (Observation B A) :=
  let first := pre.run (NativeWorld.hashes i.1)
  (RawPrivacy.model (c.setup i) (post first) n (s.keys i.2)).map (first,·)

noncomputable def real := mix s.indices (fun j => actual c s j pre post w)
noncomputable def ideal := mix s.indices (fun j => model c s j pre post n)

noncomputable def bad := ¬ ProtectedNonce.Safe i.2 (pre.run (NativeWorld.hashes i.1)).1 old

variable {pre post} (f : RawManifest.Profile pre post)

theorem budget : 2^256 * Distance.count s.indices (fun j => bad j pre old) ≤
    (f.Q + old.length) * s.indices.length := by
  apply ProtectedNonce.product s.suites
    (fun x => (pre.run (NativeWorld.hashes x)).1) (fun _ => old)
  intro x _
  rw [ProtectedNonce.targets,List.length_append]
  exact Nat.add_le_add_right (Nat.le_trans (List.length_filterMap_le ..)
    (f.before.2 _ (NativeWorld.xof x)).1) _

theorem replay (good : ¬bad i pre old) (o : SaltedOracle.Oracle) :
    pre.run (Instance.install (c.start i) P o).hash = pre.run (NativeWorld.hashes i.1) := by
  have safe := Classical.byContradiction good
  have width := safe.1
  simp only [Instance.install,Source.start,NativeMerkle.pin,dif_pos width]
  exact safe.replay ..

private theorem actual_eq (good : ¬bad i pre old) :
    let first := pre.run (NativeWorld.hashes i.1)
    actual c s i pre post w =
      (RawPrivacy.released (c.setup i) w (post first) s.tapes (s.keys i.2)).map (first,·) := by
  intro first
  simp only [actual,replay c i old good,RawPrivacy.released,List.map_flatMap,List.map_map,
    Function.comp_def,first]

theorem conditional {a k} (ok : Allocated c s a k) (inside : i ∈ s.indices) :
    0 < (actual c s i pre post w).length ∧ 0 < (model c s i pre post f.N).length ∧
    (¬bad i pre old → LateMask.Close 1 (3*2^254 + 2^256*f.N)
      (actual c s i pre post w) (model c s i pre post f.N)) := by
  let first := pre.run (NativeWorld.hashes i.1)
  let obs := post first
  let d := c.setup i
  have limit : RawPrivacy.Bounded (c.start i) P obs f.N :=
    f.bounded (NativeWorld.xof i.1) (c.start i) P d.xof
  have raw := OrdinaryPrivacy.bound d w (RawPrivacy.compile (c.start i) P obs f.N)
    s.tapes (s.keys i.2) (ok.balance i inside) (ok.table _ (s.nonce i inside)).1
    (ok.included i inside w)
  rw [← RawPrivacy.release_eq obs f.N d w limit] at raw
  refine ⟨?_,?_,?_⟩
  · simpa only [actual,RawPrivacy.released,List.length_flatMap,List.length_map,
      List.map_const',List.sum_replicate_nat] using raw.1
  · rw [model,List.length_map]
    exact raw.2.1
  intro good
  rw [actual_eq c s i old w good]
  exact raw.2.2.map (first,·)


-- The accepted source assignment is independent of every random draw.
noncomputable def Original (xs : List Nat) :=
  Compare.expand P xs = some w.r.inputs ∧
  w.r.inputs.take (P.slots.count none) = xs ∧
  Record.prepare P xs = some (w.r.words.take P.slots.length)

include c in
theorem checked (xs : List Nat) (valid : Record.check P xs = true) :
    ∃ r : RecordInput P, Original r xs := by
  obtain ⟨_,_,_,_,_,all⟩ := OrdinaryPrivacy.source (c.setup (fun _ => 0,[]))
    ProtectedPrivacy.identity [] (by simp)
  obtain ⟨r,expanded,inputs,prepared,_⟩ := all xs valid
  exact ⟨r,expanded,inputs,prepared⟩

-- The two program manifests cover every request on every coherent
-- suite, including suffix reads after the first 32 bytes.
noncomputable def Logs (s : Space P) :=
  NativeManifest.Fits pre s.support f.Q s.blocks ∧
  ∀ h, NativeJoint.Xof h → ∀ v, (∀ b, v = some b → b.length ≤ 8*2^20) →
    NativeManifest.Fits (post (pre.run h) v) s.support f.N s.blocks

noncomputable def Verified :=
  ∀ j ∈ s.indices, ∀ t ∈ s.tapes, ∀ salt ∈ (base P).independent,
    ∀ world ∈ SaltedOracle.population (base P) (s.keys j.2),
      let q := Instance.install (c.start j) P world.2
      let out := (prior (c.setup j) w t salt).ordinary world.2
      NativeJoint.Xof q.hash ∧
        (∀ b, out = some b → GoldCRTReader.verify q.hash c.fuel .padded c.text b = true) ∧
        (¬bad j pre old → j.2 ∉ old ∧ pre.run q.hash = pre.run (NativeWorld.hashes j.1) ∧
          ∀ e ∈ (pre.run q.hash).1, ∀ width,
            NativeJoint.stream q.hash e.query.engine e.query.input width =
              NativeJoint.stream (NativeWorld.hashes j.1) e.query.engine e.query.input width)

theorem verified : Verified c s (pre:=pre) old w := by
  intro j mem t _ salt _ world _ q out
  let x := prior (c.setup j) w t salt
  refine ⟨x.xof_installed _,?_,?_⟩
  · intro b emitted
    rw [GoldCRTReader.raw .padded (.inl rfl)]
    exact x.verifies _ emitted
  intro good
  have safe : ProtectedNonce.Safe j.2 (pre.run (NativeWorld.hashes j.1)).1 old :=
    Classical.byContradiction good
  have first : pre.run q.hash = pre.run (NativeWorld.hashes j.1) :=
    replay c j old good _
  refine ⟨safe.unused,first,?_⟩
  rw [first]
  intro e hit width
  have len : j.2.length = 32 := LateMask.draw_length (s.nonce j mem)
  simp only [q,Instance.install,Source.start,NativeMerkle.pin,dif_pos len]
  exact safe.preserve hit _ _ _ _ _

noncomputable def Conclusion :=
  UniformSuite s ∧ Logs f s ∧
  2^256 * Distance.count s.indices (fun j => bad j pre old) ≤
    (f.Q + old.length) * s.indices.length ∧
  ∀ xs, Record.check P xs = true → ∃ r : RecordInput P,
    Original r xs ∧ Verified c s (pre:=pre) old r ∧
    0 < (real c s pre post r).length ∧ 0 < (ideal c s pre post f.N).length ∧
    LateMask.Close 1 (3*2^254 + 2^256*f.N + 2^256*(f.Q + old.length))
      (real c s pre post r) (ideal c s pre post f.N)

theorem combine {a k} (ok : Allocated c s a k)
    (addr : f.support ⊆ a) (wide : f.W ≤ k) : Conclusion c s old f := by
  let g := f.grow s.support f.Q s.blocks f.N (List.Subset.trans addr ok.addresses)
    (Nat.le_refl _) (Nat.le_trans wide ok.widths) (Nat.le_refl _)
  refine ⟨ok.uniform,⟨g.before,g.after⟩,budget s old f,?_⟩
  intro xs valid
  obtain ⟨r,source⟩ := checked c xs valid
  have rows := fun j inside => conditional c s j old r f ok inside
  refine ⟨r,source,verified c s old r,
    DependentMixture.positive s.live (fun j inside => (rows j inside).1),
    DependentMixture.positive s.live (fun j inside => (rows j inside).2.1),?_⟩
  exact DependentMixture.except s.indices _ _ _ (budget s old f)
    (fun j inside => ⟨(rows j inside).1,(rows j inside).2.1⟩)
    (fun j inside => (rows j inside).2.2)

/-- Supply any additional public stream addresses and block width.
    The same finite product is used for every supported assignment,
    including all outcomes after a repeated or prequeried nonce. -/
theorem experiment (extra : Support) (blocks : Nat) :
    ∃ space, Allocated c space (f.support ++ extra) (max f.W blocks) ∧
      Conclusion c space old f := by
  obtain ⟨space,ok⟩ := prepare c (f.support ++ extra) (max f.W blocks)
  exact ⟨space,ok,combine c space old f ok (fun _ h => List.mem_append_left _ h)
    (Nat.le_max_left ..)⟩

/-- The observer programs determine their own finite support and
    budgets before any oracle, nonce or prover tape is sampled. -/
theorem single (pre : Program B) (post : List Entry × B → RawPrivacy.Observer A)
    (extra : Support) (blocks : Nat) :
    let f := RawManifest.plan pre post
    ∃ space, Allocated c space (f.support ++ extra) (max f.W blocks) ∧
      Conclusion c space old f :=
  experiment c old (RawManifest.plan pre post) extra blocks

#print axioms prepare
#print axioms Allocated.uniform
#print axioms conditional
#print axioms verified
#print axioms combine
#print axioms experiment
#print axioms single
end
end No.SingleRelease
