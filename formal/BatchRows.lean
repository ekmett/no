import BatchOrdinary
import BatchModel
import BatchManifest
import BatchNonce

/- One padded source with a fixed list of records. Each coordinate
   has its own nonce, private tape, salt vector and table draw.
   On repeated nonces the first installed table supplies *all* the
   corresponding producers. No collision or refusal removes a tape. -/
namespace No.BatchRows
open Encoding (Bytes)
open ProtectedCausal (base)
open NativeWorld (Tape hashes)
open SingleRelease (Source Space Allocated nonces)
open OrdinaryPrivacy (RecordInput prior)
open BatchHybrid (product Picks)
open BatchSuite (Overlay install oracleAt)
open SaltedOracle (Oracle)
open NativeCalls (Program Entry)
noncomputable section
set_option exponentiation.threshold 520

structure Slot where
  nonce : Bytes
  table : Oracle
  emit : Oracle → Option Bytes

def Slot.file (v : Slot) := v.emit v.table
def Slot.layer (v : Slot) : Overlay := (v.nonce,v.table)
def layers (vs : List Slot) := vs.map Slot.layer
def full (P : Record.Plan) (x : Tape) (vs : List Slot) := install P (hashes x) (layers vs)
def files (vs : List Slot) :=
  vs.map fun v => v.emit (oracleAt v.nonce (layers vs))

abbrev Item (P : Record.Plan) := Bytes × RecordInput P

variable {P : Record.Plan} (c : Source P) (s : Space P) (x : Tape)

def real (i : Item P) : List Slot :=
  let d := c.setup (x,i.1)
  s.tapes.flatMap fun t => (base P).independent.flatMap fun u =>
    (SaltedOracle.population (base P) (s.keys i.1)).map fun w =>
      ⟨i.1,w.2,(prior d i.2 t u).ordinary⟩

def ideal (b : Bytes) : List Slot :=
  (BatchModel.states (c.setup (x,b)) (s.keys b)).map fun z =>
    ⟨b,z.2,fun _ => z.1⟩

variable {c s x} {i : Item P} {b : Bytes} {v : Slot}

theorem real_nonce (hit : v ∈ real c s x i) : v.nonce = i.1 := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem ideal_nonce (hit : v ∈ ideal c s x b) : v.nonce = b := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  rfl

theorem real_short (hit : v ∈ real c s x i) {bs} (emitted : v.file = some bs) :
    bs.length ≤ 8*2^20 := by
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
  have issued := (prior (c.setup (x,i.1)) i.2 t u).verifies w.2 emitted
  obtain ⟨_,_,_,_,read,_⟩ := GoldVerifier.verify_iff.mp issued
  obtain ⟨_,_,_,_,_,_,_,parsed,_⟩ := GoldProtocol.linked read
  exact (GoldProtocol.canonical parsed).2.1

theorem verify_slot {vs : List Slot} {bs} (hit : v ∈ real c s x i)
    (size : i.1.length = 32) (present : v ∈ vs)
    (emitted : v.emit (oracleAt v.nonce (layers vs)) = some bs) :
    GoldCRTReader.verify (full P x vs) c.fuel .padded c.text bs = true := by
  have member : i.1 ∈ (layers vs).map Prod.fst :=
    List.mem_map.mpr ⟨v.layer,List.mem_map_of_mem present,real_nonce hit⟩
  let d := c.setup (x,i.1)
  let e := BatchSuite.setup d (layers vs)
  let active := oracleAt i.1 (layers vs)
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  have yes : (prior e i.2 t u).ordinary active = some bs := by
    rw [SingleRelease.protected_eq d e (BatchSuite.agrees ..)]
    exact emitted
  have verify := (prior e i.2 t u).verifies active yes
  have same : (c.start (x,i.1)).nonce = i.1 := by
    simp [SingleRelease.Source.start,NativeMerkle.pin,size]
  change GoldVerifier.verify
    (ProtectedOverlay.install (full P x vs) (c.start (x,i.1)).nonce
      (ProtectedPrefix.height P) (ProtectedPrefix.gold P) active) c.fuel .padded c.text bs = true at verify
  rw [same] at verify
  rw [GoldCRTReader.raw .padded (.inl rfl)]
  rw [full,← BatchSuite.active P (hashes x) (layers vs) i.1 member]
  exact verify

variable {is : List (Item P)} {vs : List Slot}

theorem each {I : Type} {rows : I → List Slot} {indices : List I}
    (picks : Picks rows indices vs) (hit : v ∈ vs) :
    ∃ j ∈ indices, v ∈ rows j := by
  induction picks with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp hit with rfl | tail
    · exact ⟨_,List.mem_cons_self,head⟩
    obtain ⟨j,mem,yes⟩ := ih tail
    exact ⟨j,List.mem_cons_of_mem _ mem,yes⟩

theorem verified (hit : vs ∈ product (is.map (real c s x)))
    (sized : ∀ j ∈ is, j.1 ∈ nonces) :
    ∀ f ∈ files vs, ∀ bs, f = some bs → GoldCRTReader.verify (full P x vs)
      c.fuel .padded c.text bs = true := by
  intro f mem bs yes
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,hj,member⟩ := each (BatchHybrid.mem.mp hit) hv
  exact verify_slot member (LateMask.draw_length (sized j hj)) hv yes

theorem names {rows : Item P → List Slot} (chosen : vs ∈ product (is.map rows))
    (fixed : ∀ i v, v ∈ rows i → v.nonce = i.1) :
    vs.map Slot.nonce = is.map Prod.fst := by
  induction BatchHybrid.mem.mp chosen with
  | nil => rfl
  | cons hit tail ih => rw [List.map_cons,List.map_cons,fixed _ _ hit,ih (BatchHybrid.mem.mpr tail)]

theorem separate {l right : List Slot} {slot : Slot} (nd : ((l ++ slot::right).map Slot.nonce).Nodup) :
    ∀ y ∈ layers l ++ layers right, y.1 ≠ slot.nonce := by
  rw [List.map_append,List.map_cons,List.nodup_append] at nd
  intro y hit
  rcases List.mem_append.mp hit with a|b
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp a
    exact nd.2.2 _ (List.mem_map_of_mem hv) _ List.mem_cons_self
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp b
    intro eq
    exact (List.nodup_cons.mp nd.2.1).1 (eq ▸ List.mem_map_of_mem hv)

theorem clean (nd : (vs.map Slot.nonce).Nodup) :
    files vs = vs.map Slot.file := by
  apply List.map_congr_left
  intro t mem
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  have free := separate nd
  unfold layers at free
  rw [layers,List.map_append,List.map_cons,Slot.layer,BatchSuite.focused _ _ _ _ free]
  rfl

theorem projection (c : Source P) (s : Space P) (x : Tape) (is : List (Item P)) :
    (product (is.map (real c s x))).map layers =
      product ((is.map Prod.fst).map (BatchSuite.draws s)) := by
  unfold layers
  rw [BatchHybrid.map_product,List.map_map]
  simp only [real,BatchSuite.draws,BatchSuite.coins,List.map_flatMap,List.map_map,
    Function.comp_def,Slot.layer]

-- For each complete tuple of nonce choices, the projection onto the
-- full installed suite has exactly the finite product law. This
-- includes repeated nonces and all outcomes of every sampler.
theorem uniform {support blocks} (ok : Allocated c s support blocks)
    (sub : is.map Prod.fst ⊆ nonces) :
    (s.suites.flatMap fun x =>
      (product (is.map (real c s x))).map (full P x)).Perm
      (ProverBytes.Draw.copiesOf
        (product ((is.map Prod.fst).map (BatchSuite.draws s))).length
        (s.suites.map hashes)) := by
  apply List.Perm.trans _ (BatchSuite.uniform_ordinary ok sub)
  have eq (x : Tape) : (product (is.map (real c s x))).map (full P x) =
      (product ((is.map Prod.fst).map (BatchSuite.draws s))).map (install P (hashes x)) := by
    rw [← projection c s x is,List.map_map]
    rfl
  simp only [eq]
  exact MaskedView.swap _ _ (fun x os => install P (hashes x) os)

#print axioms verified
#print axioms clean
#print axioms projection
#print axioms uniform
end
end No.BatchRows
