import GoldLatePaths
import GoldLateHonest

/- Ordinary plain native proof. The five-column table uses the initial
   scalar's signed query set. The final scalar table uses that same set
   and commits to the zero function. Both batches omit the public roots. -/
namespace No.GoldPlainTables
open Encoding PrimeField HonestFri Merkle.Batch
open CheckedPaths (Matches)

variable {p : Modulus}

def make (hash : NativeFri.Suite) (pin : Bytes) (t : NativeFri.Transcript p)
    (a : Residue p → Air.Row (Residue p)) (fold : Sampling.Transcript (Residue p)) :
    GoldLate.Packet :=
  let h := CausalFri.hashes hash p pin t.header
  let k := (betas fold).length
  let mask := opened (h.scalar (k+1)) (fun _ => 0) (k+1) (paired k t.ids)
  ⟨root h.trace (atIndex t.g t.shift a) (k+1),root (h.scalar (k+1)) (fun _ => 0) (k+1),
    commitment h t.g t.shift fold,write (CausalFri.emit p) h t.ids t.g t.shift t.outside a fold ++
      payload (CausalFri.emit p) mask⟩

variable {hash : NativeFri.Suite} {fuel : Nat} {pin : Bytes} {t : NativeFri.Transcript p}
    {a : Residue p → Air.Row (Residue p)} {fold : Sampling.Transcript (Residue p)}
    {c : Residue p}

-- The mask vanishes at every queried address. Match the 16 weights
-- against exactly the ordinary verifier's adjusted quotient equation.
private theorem checked {k : Nat}
    {cells : CheckedPaths.Openings (Residue p)}
    {rows : CheckedPaths.Rows (Air.Row (Residue p))} {mask : CheckedPaths.Rows (Residue p)}
    (rate : 2^k = 2*(t.header.size/4)) (len : t.weights.length = 15)
    (depth : CheckedPaths.depth cells = k)
    (auth : CheckedPaths.Auth t.ids t.g t.shift fold cells)
    (trace : Matches (paired k t.ids) rows (atIndex t.g t.shift a))
    (blind : Matches (paired k t.ids) mask (fun _ => 0))
    (paths : ∀ i ∈ t.ids, Coset.indexed t.g t.shift i fold)
    (mixed : ∀ i ∈ paired k t.ids, Sampling.values fold (t.shift*t.g^i) =
      Batch.sum (fun _ => 0) (GoldLate.terms t a c) (t.shift*t.g^i)) :
    GoldLate.check t 0 c cells rows mask = true := by
  have layers := (CheckedPaths.layers_iff auth).mpr paths
  simp only [GoldLate.check,depth,rate,len,and_self,decide_true,layers,Bool.true_and,
    List.all_eq_true,mem_ordered]
  intro i hi
  rw [auth.read (by rw [depth]; exact hi),trace _ hi,blind _ hi,mixed _ hi]
  exact decide_eq_true ⟨fun _ => rfl,
    (GoldLate.equation (M:=fun _ => 0) (a:=a) (c:=c) len _).symm⟩

private theorem passed {test : Prop} [Decidable test] (yes : test) :
    (guard test : Option Unit) = some () := by simp [guard,yes]

theorem valid (size : NativeMerkle.Proper hash) (fit : p.q ≤ 256^32)
    (betasEq : t.betas = betas fold) (rate : 2^(betas fold).length = 2*(t.header.size/4))
    (len : t.weights.length = 15) (live : ∃ i, i ∈ t.ids)
    (weight : GoldLate.quotientWeight hash fuel t = some c)
    (paths : ∀ i ∈ t.ids, Coset.indexed t.g t.shift i fold)
    (mixed : ∀ i ∈ paired (betas fold).length t.ids, Sampling.values fold (t.shift*t.g^i) =
      Batch.sum (fun _ => 0) (GoldLate.terms t a c) (t.shift*t.g^i)) :
    GoldLate.valid hash fuel pin 0 (make hash pin t a fold) t = some () := by
  let h := CausalFri.hashes hash p pin t.header
  let k := (betas fold).length
  let signs := paired k t.ids
  let rows := opened h.trace (atIndex t.g t.shift a) (k+1) signs
  let mask := opened (h.scalar (k+1)) (fun _ => 0) (k+1) signs
  let layers := scalar h t.ids t.g t.shift fold
  have nonempty : betas fold ≠ [] := by
    intro empty
    simp [empty] at rate
    omega
  have cell (x : Residue p) : BatchBytes.RoundTrip
      (BatchBytes.readCell p.q (encoding p).cast) (CausalFri.emit p) x :=
    BatchBytes.cell_roundtrip fit (val_lt p x) (cast_val p x)
  have scalarSize : ∀ j, Sized (h.scalar j) := fun _ => NativeHeader.sized size _ _ _ _
  have traceSize : Sized h.trace := NativeHeader.sized size _ _ _ _
  have first := read_write scalarSize traceSize cell nonempty t.ids t.g t.shift t.outside a
    (payload (CausalFri.emit p) mask)
  have last : BatchBytes.exactRead
      (BatchBytes.readBatch (BatchBytes.readCell p.q (encoding p).cast) (k+1) signs)
      (payload (CausalFri.emit p) mask) = some mask := by
    apply BatchBytes.exact_iff.mpr
    simpa only [List.append_nil] using
      decode_batch (scalarSize (k+1)) cell (fun _ => 0) (k+1) signs []
  obtain ⟨count,dep,_⟩ := dimensions h t.ids t.g t.shift fold
  obtain ⟨authenticated,auth⟩ := HonestFri.authenticated h t.g t.shift fold live
  have trace : rows.root h.trace (k+1) signs = some (make hash pin t a fold).trace :=
    recovers _ (paired_range _ _) (pair_live _ live)
  have blind : mask.root (h.scalar (k+1)) (k+1) signs = some (make hash pin t a fold).mask :=
    recovers _ (paired_range _ _) (pair_live _ live)
  have arithmetic : GoldLate.check t 0 c (layers.openings t.ids) (rows.index signs) (mask.index signs) :=
    checked rate len dep auth indexed indexed paths mixed
  unfold GoldLate.valid
  rw [betasEq]
  refine Option.bind_eq_some_iff.mpr ⟨_,weight,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,first,?_⟩
  dsimp only [HonestFri.make]
  rw [count]
  refine Option.bind_eq_some_iff.mpr ⟨_,last,?_⟩
  simp only [BatchBytes.Proof.raw,count]
  refine Option.bind_eq_some_iff.mpr ⟨(),passed authenticated,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(),passed trace,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨(),passed blind,?_⟩
  exact passed arithmetic

open GoldLateHonest (draw folded transcript scheme Tape)

-- The arithmetic relation on the initial vector is only used on the
-- extension domain. Outside that domain the folded interpolant may differ.
theorem paths {sel : NativeProjection.Selection} {l : Nat} {table : Bytes}
    {g z u c : Residue sel.field} {ws : List (Residue sel.field)}
    {a : Residue sel.field → Air.Row (Residue sel.field)}
    {V : Residue sel.field → Residue sel.field} {tape : Tape sel.field (l+1)}
    (size : NativeMerkle.Proper hash) (cert : g^(2*2^l) = -1) (nz : z ≠ 0)
    (hit : draw hash fuel sel pin table l g z (a u) V = some tape)
    (mix : V = Batch.sum (fun _ => 0) (GoldLate.terms
      (transcript hash sel pin table l g z (a u) V tape u ws) a c)) :
    let f := folded sel l g z V tape
    let t := transcript hash sel pin table l g z (a u) V tape u ws
    (∀ i ∈ t.ids, Coset.indexed t.g t.shift i f) ∧
    (∀ i ∈ paired (betas f).length t.ids, Sampling.values f (t.shift*t.g^i) =
      Batch.sum (fun _ => 0) (GoldLate.terms t a c) (t.shift*t.g^i)) := by
  intro f t
  have ids : t.ids = tape.ids :=
    (GoldLateHonest.generated (u:=u) (weights:=ws) cert nz hit).1
  have live : ∃ i, i ∈ tape.ids := List.exists_mem_of_ne_nil _ (by
    intro empty
    have := tape.count
    rw [empty] at this
    contradiction)
  obtain ⟨bs,agree,_⟩ := GoldLateHonest.replay cert nz hit
  have auth := (authenticated (scheme hash sel.field pin table l) g z f live).2
  rw [ids]
  refine ⟨(CheckedPaths.layers_iff auth).mp (GoldLateHonest.decode size cert nz hit []).2.2,?_⟩
  intro i hi
  refine (agree _ ?_).trans (congrFun mix _)
  rw [CausalFri.extension,← Coset.opposite _ cert]
  refine List.mem_map.mpr ⟨i,List.mem_range.mpr ?_,rfl⟩
  have lt := paired_range _ _ i hi
  rw [show betas f = tape.betas from bs,tape.depth,Nat.pow_succ',Nat.pow_succ'] at lt
  exact lt

#print axioms paths
#print axioms valid
end No.GoldPlainTables
