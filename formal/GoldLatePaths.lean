import NativeRetry
import GoldLate
import MaskedMix

/- A successful native late read implies the checked paths for one
   sixteen-weight masked composition. The binding hypotheses specify
   committed oracles and local hash calls, never accepting equations. -/
namespace No.GoldLate
open Encoding PrimeField CheckedPaths Extraction Merkle.Batch
variable {p : Modulus} {t : NativeFri.Transcript p}
  {folds : Sampling.Transcript (Residue p)}
  {a : Residue p → Air.Row (Residue p)} {M : Batch.Col (Residue p)}
  {h : Nat} {c : Residue p}

def terms (t : NativeFri.Transcript p) (a : Residue p → Air.Row (Residue p)) (c : Residue p) :=
  (quotient (t.header.size/4) a,c) ::
    (components (t.header.size/4) t.outside a t.claimAt).zip t.weights

theorem columns (len : t.weights.length = 15) :
    (terms t a c).map Prod.fst = MaskedMix.columns (t.header.size/4) t.outside a t.claimAt ∧
    (terms t a c).map Prod.snd = c :: t.weights := by
  unfold terms MaskedMix.columns
  rw [List.map_cons,List.map_cons,List.map_fst_zip (by rw [len]; exact Nat.le_refl 15),
    List.map_snd_zip (by rw [len]; exact Nat.le_refl 15)]
  exact ⟨rfl,rfl⟩

private theorem equation (len : t.weights.length = 15) (x : Residue p) :
    M x + (compose (t.header.size/4) t.outside t.claimAt t.weights x (a x) +
      (c-1)*quotient (t.header.size/4) a x) = Batch.sum M (terms t a c) x := by
  let n := t.header.size/4
  let ws := (components n t.outside a t.claimAt).zip t.weights
  have cols : ws.map Prod.fst = components n t.outside a t.claimAt :=
    List.map_fst_zip (by rw [len]; exact Nat.le_refl 15)
  have weights : ws.map Prod.snd = t.weights :=
    List.map_snd_zip (by rw [len]; exact Nat.le_refl 15)
  have eq := compose_eq cols x
  rw [weights] at eq
  rw [eq,terms,Batch.sum,MaskedMix.sum_eq (Batch.mix M _ _),MaskedMix.sum_eq (quotient n a)]
  simp only [Batch.mix]
  grind

theorem checked {layers : Openings (Residue p)}
    {rows : Rows (Air.Row (Residue p))} {mask : Rows (Residue p)}
    (auth : Auth t.ids t.g t.shift folds layers)
    (trace : Matches (paired (depth layers) t.ids) rows (fun i => a (t.shift*t.g^i)))
    (blind : Matches (paired (depth layers) t.ids) mask (fun i => M (t.shift*t.g^i)))
    (cert : t.g^(2*(t.header.size/4)) = -1)
    (range : ∀ i ∈ t.ids, i < 2*(t.header.size/4))
    (ok : check t h c layers rows mask = true) :
    Sampling.bound folds + 1 = 2*(t.header.size/4) ∧ t.weights.length = 15 ∧
    ∀ i ∈ t.ids, Combined.Checked folds (Batch.sum M (terms t a c)) (t.shift*t.g^i) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,layers_iff auth,
    List.all_eq_true,mem_ordered] at ok
  obtain ⟨⟨⟨width,len⟩,paths⟩,checks⟩ := ok
  have rate := auth.rate.trans width
  refine ⟨rate,len,?_⟩
  intro i hi
  have path := paths i hi
  rw [Coset.indexed_iff (by rw [rate]; exact cert),rate,Nat.mod_eq_of_lt (range i hi)] at path
  have read (j : Nat) (hj : j ∈ paired (depth layers) t.ids) :
      Sampling.values folds (t.shift*t.g^j) = Batch.sum M (terms t a c) (t.shift*t.g^j) := by
    have test := checks j hj
    rw [auth.read hj,trace j hj,blind j hj] at test
    exact (of_decide_eq_true test).2.trans (equation len _)
  have both : i ∈ paired (depth layers) t.ids ∧ 2*(t.header.size/4)+i ∈ paired (depth layers) t.ids := by
    constructor <;> apply List.mem_flatMap.mpr <;> exact ⟨i,hi,by
      simp [width,Nat.mod_eq_of_lt (range i hi),Nat.add_comm]⟩
  have right := read _ both.2
  rw [Coset.paired_index cert] at right
  exact ⟨path,read _ both.1,right⟩

variable {hash : NativeFri.Suite} {fuel : Nat} {pin : Bytes} {packet : Packet}

-- The two prior oracles describe every sign. Local collision resistance
-- is needed only at the nodes used by the actual authentication paths.
def BoundAt {A : Type} (b : BatchBytes.Batch A) (d : Digests A Bytes) (k : Nat)
    (ids : List Nat) (root : Bytes) (row : Nat → A) :=
  root = Merkle.root d (segment row 0 k) ∧ Bound d row k ids b.rows b.path

theorem BoundAt.matches {A : Type} {b : BatchBytes.Batch A} {d : Digests A Bytes}
    {k : Nat} {ids : List Nat} {root : Bytes} {row : Nat → A}
    (bound : BoundAt b d k ids root row) (ok : b.root d k ids = some root) :
    Matches ids (b.index ids) row := by
  rw [bound.1] at ok
  exact Matches.recovered bound.2 (BatchBytes.root_iff.mp ok)

def Fixed (hash : NativeFri.Suite) (pin : Bytes) (packet : Packet) (t : NativeFri.Transcript p)
    (folds : Sampling.Transcript (Residue p))
    (a : Residue p → Air.Row (Residue p)) (M : Batch.Col (Residue p)) :=
  let commit := NativeFri.commitments hash p pin t.header
  ∀ opened tail blind,
    BatchBytes.proof p.q (encoding p).cast packet.initial t.betas t.ids packet.proof =
      some (opened,tail) →
    let k := opened.layers.rounds
    let signs := paired k t.ids
    BatchBytes.exactRead
      (BatchBytes.readBatch (BatchBytes.readCell p.q (encoding p).cast) (k+1) signs) tail =
        some blind →
    BatchBytes.Fixed commit.scalar t.ids t.g t.shift folds opened.layers ∧
      BoundAt opened.table commit.trace (k+1) signs packet.trace (fun i => a (t.shift*t.g^i)) ∧
      BoundAt blind (commit.scalar (k+1)) (k+1) signs packet.mask (fun i => M (t.shift*t.g^i))

theorem valid_paths (fixed : Fixed hash pin packet t folds a M)
    (cert : t.g^(2*(t.header.size/4)) = -1)
    (range : ∀ i ∈ t.ids, i < 2*(t.header.size/4))
    (ok : valid hash fuel pin h packet t = some ()) :
    ∃ c, quotientWeight hash fuel t = some c ∧
      Sampling.bound folds + 1 = 2*(t.header.size/4) ∧ t.weights.length = 15 ∧
      ∀ i ∈ t.ids, Combined.Checked folds (Batch.sum M (terms t a c)) (t.shift*t.g^i) := by
  unfold valid at ok
  obtain ⟨c,weight,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨opened,tail⟩,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨blind,parsedMask,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,auth,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,rows,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,mask,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at auth rows mask ok
  obtain ⟨prior,trace,bound⟩ := fixed opened tail blind parsed parsedMask
  refine ⟨c,weight,checked (prior.auth auth) ?_ ?_ cert range ok⟩
  · rw [BatchBytes.depth_eq]
    exact trace.matches rows
  · rw [BatchBytes.depth_eq]
    exact bound.matches mask

variable {sourceDigest compiledDigest : Bytes} {active bytes : Nat} {r : Result}

/-- Acceptance, with binding of the prior trace, mask and committed fold
    layers, implies the path tests of MaskedMix for every actual draw.
    This supplies no frequency or regularity assumption. -/
theorem verify_paths
    {f : Sampling.Transcript (Residue r.sel.field)}
    {row : Residue r.sel.field → Air.Row (Residue r.sel.field)}
    {mask : Batch.Col (Residue r.sel.field)}
    (ok : verify hash fuel sourceDigest compiledDigest pin active h bytes packet = some r)
    (fixed : Fixed hash pin packet r.transcript f row mask) :
    let t := r.transcript
    let n := t.header.size/4
    NativeProjection.First hash pin r.sel ∧
    ∃ c ws, quotientWeight hash fuel t = some c ∧
      ws.map Prod.fst = MaskedMix.columns n t.outside row t.claimAt ∧
      ws.map Prod.snd = c :: t.weights ∧ Sampling.bound f = 2*n-1 ∧
      ∀ i ∈ t.ids, Combined.Checked f (Batch.sum mask ws) (t.shift*t.g^i) := by
  obtain ⟨selected,_,tested,_,_,derived⟩ := sources ok
  obtain ⟨_,_,half,cert,_⟩ := NativeFri.derived_domain derived
  obtain ⟨c,weight,rate,len,paths⟩ :=
    valid_paths fixed cert (by rw [← half]; exact picked_lt _ _) tested
  obtain ⟨cols,weights⟩ := columns (a:=row) (c:=c) len
  exact ⟨NativeProjection.first selected,c,_,weight,cols,weights,by omega,paths⟩

-- Use the original ordered draw list, before deduplicating Merkle indices.
theorem parameters
    (ok : verify hash fuel sourceDigest compiledDigest pin active h bytes packet = some r) :
    let t := r.transcript
    t.ids.length = 512 ∧
      t.outside ≠ 0 ∧ t.outside^(t.header.size/4) ≠ 1 ∧
      t.outside^t.header.size ≠ t.shift^t.header.size := by
  obtain ⟨_,_,_,_,_,derived⟩ := sources ok
  obtain ⟨_,_,_,_,_,point,_,calls⟩ := NativeFri.sources derived
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,draws⟩ := calls
  have len := NativeMerkle.many_length (BatchBytes.exact_iff.mp draws)
  refine ⟨?_,NativeRetry.eligible point⟩
  simp [NativeFri.Transcript.ids,CheckedPaths.picked,len]

#print axioms columns
#print axioms checked
#print axioms valid_paths
#print axioms verify_paths
#print axioms parameters
end No.GoldLate
