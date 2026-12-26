import GoldRotatedLate
import GoldLatePaths
import ScaledMix
import TwoCoset

/- The scalar-reserve packet uses the same native trace check with
   nine additional terms, drawn only after all eight claims are fixed. -/
namespace No.GoldRotatedLate
open Encoding PrimeField CheckedPaths Merkle.Batch
open PaddingMask (Column)
variable {p : Modulus} {n h : Nat} {z c : Residue p}
    {r : Column → Residue p} {w : Weights p} {t : NativeFri.Transcript p}
    {a : Residue p → Air.Row (Residue p)} {M : Batch.Col (Residue p)}
    {U : Column → Batch.Col (Residue p)}

def coefficients (w : Weights p) :=
  [Column.x,.y,.z].flatMap fun j => [(w j).1,(w j).2.1,(w j).2.2]

def extra (n h : Nat) (z : Residue p) (U : Column → Batch.Col (Residue p))
    (r : Column → Residue p) (w : Weights p) :=
  ([Column.x,.y,.z].flatMap fun j => ScaledMix.tests n h z (U j) (r j)).zip (coefficients w)

def aux (M : Batch.Col (Residue p)) (U : Column → Batch.Col (Residue p))
    (x : Residue p) : Aux p :=
  (M x,fun j => U j x)

private theorem extra_sum :
    Batch.sum M (extra n h z U r w) =
      fun x => added n h z r w x (aux M U x) := by
  funext x
  unfold extra coefficients ScaledMix.tests
  simp only [List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
    List.zip_cons_cons,List.zip_nil_left,Batch.sum,Batch.mix,added,aux]
  grind

private theorem append (xs ys : List (Batch.Col (Residue p) × Residue p)) :
    Batch.sum M (xs ++ ys) = Batch.sum (Batch.sum M xs) ys := by
  induction xs generalizing M with
  | nil => rfl
  | cons x xs ih => obtain ⟨_,_⟩ := x; exact ih

theorem sum :
    Batch.sum M (GoldLate.terms t a c ++ extra (t.header.size/4) h z U r w) =
      Batch.sum (fun x => added (t.header.size/4) h z r w x (aux M U x)) (GoldLate.terms t a c) := by
  rw [append,← extra_sum]
  generalize GoldLate.terms t a c = xs
  generalize extra (t.header.size/4) h z U r w = ys
  rw [MaskedMix.sum_eq (Batch.sum M xs),MaskedMix.sum_eq (Batch.sum M ys),
    MaskedMix.sum_eq M xs,MaskedMix.sum_eq M ys]
  funext x
  grind

private theorem lookup {A B : Type} {i : Nat} {cells : CheckedPaths.Rows A} {v : A}
    (hit : cells.lookup i = some v) (f : Nat → A → B) :
    (cells.map fun (j,a) => (j,f j a)).lookup i = some (f i v) := by
  induction cells with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨j,b⟩ := x
    by_cases eq : i = j
    · subst j
      simp at hit
      simp [hit]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at hit ⊢
      exact ih hit

theorem adjusted {ids : List Nat} {cells : CheckedPaths.Rows (Aux p)}
    (matchAux : Matches ids cells (fun i => aux M U (t.shift*t.g^i))) :
    Matches ids (adjust t h z r w cells)
      (fun i => added (t.header.size/4) h z r w (t.shift*t.g^i) (aux M U (t.shift*t.g^i))) :=
  fun i hi => lookup (matchAux i hi) (fun j => added (t.header.size/4) h z r w (t.shift*t.g^j))

variable {rot : Residue p} {folds : Sampling.Transcript (Residue p)}

theorem checked {layers : Openings (Residue p)}
    {rows : CheckedPaths.Rows (Air.Row (Residue p))} {cells : CheckedPaths.Rows (Aux p)}
    (auth : Auth t.ids t.g t.shift folds layers)
    (trace : Matches (paired (depth layers) t.ids) rows (fun i => a (t.shift*t.g^i)))
    (blind : Matches (paired (depth layers) t.ids) cells (fun i => aux M U (t.shift*t.g^i)))
    (cert : t.g^(2*(t.header.size/4)) = -1)
    (range : ∀ i ∈ t.ids, i < 2*(t.header.size/4))
    (ok : GoldLate.check t h c layers rows (adjust t h (t.outside/rot) r w cells) = true) :
    let n := t.header.size/4
    ∃ ws, ws.map Prod.fst = ScaledMix.columns n h t.outside rot a U t.claimAt r ∧
      ws.map Prod.snd = c :: (t.weights ++ coefficients w) ∧ Sampling.bound folds = 2*n-1 ∧
      ∀ i ∈ t.ids, Combined.Checked folds (Batch.sum M ws) (t.shift*t.g^i) := by
  obtain ⟨rate,len,paths⟩ :=
    GoldLate.checked (M:=fun x => added (t.header.size/4) h (t.outside/rot) r w x (aux M U x)) auth trace (adjusted blind) cert range ok
  obtain ⟨cols,weights⟩ := GoldLate.columns (a:=a) (c:=c) len
  refine ⟨GoldLate.terms t a c ++ extra (t.header.size/4) h (t.outside/rot) U r w,?_,?_,
    by omega,?_⟩
  · rw [List.map_append,cols]; rfl
  · rw [List.map_append,weights]; rfl
  · rw [sum]
    exact paths

variable {hash : NativeFri.Suite} {fuel active bytes earlyRows : Nat} {nonce : Bytes} {plan : Record.Plan}
    {pin table sourceDigest compiledDigest : Bytes} {packet : GoldLate.Packet}

def Prefix (tr : NativeFri.Transcript p) (proof tail : Bytes) :=
  ∃ b d ds, BatchBytes.readRow p.q (encoding p).cast proof = some (tr.claim,b) ∧
    BatchBytes.many BatchBytes.block (tr.header.size.log2-1-1) b = some (ds,d) ∧
    tr.roots = tr.header.initial :: ds ∧
    BatchBytes.readCell p.q (encoding p).cast d = some (tr.terminal,tail) ∧
    tr.betas.length = tr.roots.length

-- Authentication covers the salt and payload together. Only then
-- discard the first component before checking the field equations.
theorem payload {A : Type} {b : BatchBytes.Batch (SaltedMerkle.Row A)} {ids : List Nat}
    {f : Nat → SaltedMerkle.Row A} (hit : Matches ids (b.index ids) f) :
    Matches ids (openedRows b ids) (fun i => (f i).2) :=
  fun i hi => lookup (hit i hi) (fun _ v => v.2)

def Fixed (hash : NativeFri.Suite) (pin nonce : Bytes) (packet : GoldLate.Packet)
    (t : NativeFri.Transcript p) (r : Column → Residue p)
    (folds : Sampling.Transcript (Residue p))
    (a : Residue p → Air.Row (Residue p)) (M : Batch.Col (Residue p))
    (U : Column → Batch.Col (Residue p)) :=
  let commit := NativeFri.commitments hash p pin t.header
  ∃ traceSalt auxSalt : Nat → MerklePrefix.Pin, ∀ proof tail opened,
    readThree p packet.proof = some (r,proof) →
    Prefix t proof tail → openings t tail = some opened →
    let k := opened.layers.rounds
    let signs := paired k t.ids
    BatchBytes.Fixed commit.scalar t.ids t.g t.shift folds opened.layers ∧
      GoldLate.BoundAt opened.table (traceDigests hash nonce p (k+1)) (k+1) signs packet.trace
        (fun i => (traceSalt i,a (t.shift*t.g^i))) ∧
      GoldLate.BoundAt opened.blind (auxDigests hash nonce p (k+1)) (k+1) signs packet.mask
        (fun i => (auxSalt i,aux M U (t.shift*t.g^i)))

def Checked (t : NativeFri.Transcript p) (h : Nat) (rot : Residue p)
    (r : Column → Residue p) (w : Weights p) (c : Residue p)
    (folds : Sampling.Transcript (Residue p))
    (a : Residue p → Air.Row (Residue p)) (M : Batch.Col (Residue p))
    (U : Column → Batch.Col (Residue p)) :=
  let n := t.header.size/4
  ∃ ws, ws.map Prod.fst = ScaledMix.columns n h t.outside rot a U t.claimAt r ∧
    ws.map Prod.snd = c :: (t.weights ++ coefficients w) ∧ Sampling.bound folds = 2*n-1 ∧
    ∀ i ∈ t.ids, Combined.Checked folds (Batch.sum M ws) (t.shift*t.g^i)

theorem valid_paths {proof tail}
    (fixed : Fixed hash pin nonce packet t r folds a M U)
    (cert : t.g^(2*(t.header.size/4)) = -1)
    (range : ∀ i ∈ t.ids, i < 2*(t.header.size/4))
    (read : readThree p packet.proof = some (r,proof))
    (pre : Prefix t proof tail)
    (ok : valid hash fuel pin nonce h packet t r w (t.outside/rot) tail = some ()) :
    ∃ c, GoldLate.quotientWeight hash fuel t = some c ∧ Checked t h rot r w c folds a M U := by
  unfold valid at ok
  obtain ⟨c,weight,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨opened,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,auth,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,rows,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,mask,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at auth rows mask ok
  obtain ⟨_,_,given⟩ := fixed
  obtain ⟨prior,trace,bound⟩ := given proof tail opened read pre parsed
  refine ⟨c,weight,checked (prior.auth auth) ?_ ?_ cert range ok⟩
  · rw [BatchBytes.depth_eq]
    exact payload (trace.matches rows)
  · rw [BatchBytes.depth_eq]
    exact payload (bound.matches mask)

variable {result : Result}

theorem sources
    (ok : verify hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan = some result) :
    let n := NativeProjection.size (active+2049)
    active+h = n ∧ 2049 ≤ h ∧ n ≤ 2^15 ∧ ∃ table,
      binding hash sourceDigest compiledDigest pin active h bytes packet = some table ∧
      derive hash fuel result.late.sel pin nonce table (4*n) h packet =
        some (result.late.transcript,result.values) := by
  unfold verify at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,shape,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,bind,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp [guard] at shape
  simp only [NativeProjection.size,Nat.max_eq_right (show 2 ≤ (active+2049).nextPowerOfTwo by omega)]
  exact ⟨shape.1,shape.2.1,shape.2.2,_,bind,hit⟩

variable {sel : NativeProjection.Selection}
    {tr : NativeFri.Transcript sel.field} {claims : Column → Residue sel.field}

private theorem of_some {A B : Type} {v : Except A B} {b : B}
    (hit : v.toOption = some b) : v = .ok b := by
  cases v <;> simp_all [Except.toOption]

theorem derived
    (ok : derive hash fuel sel pin nonce table (4*n) h packet = some (tr,claims)) :
    let l := rotation sel (4*n) tr.shift
    tr.header.size = 4*n ∧ tr.header.initial = packet.initial ∧
      tr.g = radix sel.passed ((4*n).log2-1) ∧
      NativeFri.cosetShift sel.field (4*n) = some tr.shift ∧
      NativeFri.outsidePoint hash fuel sel.field pin ⟨none,4*n,table,packet.initial⟩ tr.shift =
        .ok tr.outside ∧
      tr.shift ≠ 0 ∧ tr.ids.length = 512 ∧
      l ≠ 0 ∧ (tr.outside/l)^(4*n) ≠ tr.shift^(4*n) ∧
      ∃ proof tail w, readThree sel.field packet.proof = some (claims,proof) ∧
        extraWeights hash fuel sel.field (message table tr.outside l tr.claim claims) = some w ∧
        NativeFri.mix hash fuel sel.field pin tr.header tr.shift tr.claim = .ok tr.weights ∧
        Prefix tr proof tail ∧ valid hash fuel pin nonce h packet tr claims w (tr.outside/l) tail = some () := by
  unfold derive at ok
  obtain ⟨shift,shiftRead,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,nz,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u,out,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,extra,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨r,proof⟩,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,claim,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,mix,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w,weights,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,roots,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,terminal,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,folds,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,draws,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨⟩,tested,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp [guard] at nz extra
  have length := NativeMerkle.many_length (BatchBytes.exact_iff.mp draws)
  refine ⟨rfl,rfl,rfl,shiftRead,of_some out,nz,?_,extra.1,extra.2.2.2,proof,_,w,
    read,weights,of_some mix,?_,tested⟩
  · simp only [NativeFri.Transcript.ids,picked,List.length_map,length]
  · exact ⟨_,_,_,claim,roots,rfl,terminal,NativeMerkle.fold_length (of_some folds)⟩

def Result.scale (result : Result) :=
  let t := result.late.transcript
  rotation result.late.sel t.header.size t.shift

theorem header_size
    (ok : verify hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan = some result) :
    result.late.transcript.header.size = 4*(active+h) := by
  obtain ⟨size,_,_,_,_,read⟩ := sources ok
  rw [size]
  exact (derived read).1

theorem parameters
    (ok : verify hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan = some result) :
    let t := result.late.transcript
    let n := active+h
    t.ids.length = 512 ∧ t.shift ≠ 0 ∧ t.shift^(4*n) ≠ 1 ∧
      result.scale ≠ 0 ∧ TwoCoset.eligible n t.shift result.scale t.outside ∧
      t.g = LinkedComplete.generator result.late.sel (active+2049) ∧
      result.scale = TwoCoset.scale result.late.sel (active+2049) t.shift := by
  obtain ⟨size,_,cap,_,_,read⟩ := sources ok
  obtain ⟨sz,_,gen,shift,point,nz,len,ne,off,_⟩ := derived read
  have eq := (LinkedComplete.dimensions _ cap).2.2.2
  obtain ⟨nonzero,away,outside⟩ := NativeRetry.eligible point
  dsimp only at away outside
  rw [Nat.mul_div_cancel_left _ (by decide)] at away
  dsimp only [Result.scale]
  rw [size,sz]
  refine ⟨len,nz,?_,ne,⟨⟨nonzero,away,outside⟩,?_⟩,?_,?_⟩
  · obtain ⟨i,_,hit⟩ := List.exists_of_findSome?_eq_some shift
    dsimp only at hit
    split at hit
    · contradiction
    · rw [← Option.some.inj hit]; assumption
  · intro bad
    apply off
    rw [Lean.Grind.Field.div_eq_mul_inv,Coset.product_power,bad]
    have inv := congrArg (fun x => x^(4*NativeProjection.size (active+2049)))
      (Lean.Grind.Field.mul_inv_cancel ne)
    dsimp only at inv
    have one (k : Nat) : (1 : Residue result.late.sel.field)^k = 1 := by
      induction k with
      | zero => grind
      | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; grind
    rw [Coset.product_power,one] at inv
    grind
  · rw [gen,eq]; rfl
  · unfold rotation TwoCoset.scale
    have low : 2 ≤ NativeProjection.size (active+2049) := Nat.le_max_left _ _
    have pos : 1 ≤ (4*NativeProjection.size (active+2049)).log2 :=
      (Nat.le_log2 (by omega)).mpr (by omega)
    split <;> congr 1 <;> omega

theorem domain (ok : verify hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan = some result) :
    let t := result.late.transcript
    let n := t.header.size/4
    8 ≤ t.header.size ∧ t.header.size ≤ 2^17 ∧ 2^t.header.size.log2 = t.header.size ∧
    2^(t.header.size.log2-1) = 2*n ∧ t.g^(2*n) = -1 ∧
    ∀ i ∈ t.ids, i < 2*n := by
  obtain ⟨size,_,cap,_,_,hit⟩ := sources ok
  obtain ⟨sz,_,gen,_⟩ := derived hit
  obtain ⟨_,bound,width,depth⟩ := LinkedComplete.dimensions _ cap
  have lo : 2 ≤ NativeProjection.size (active+2049) := Nat.le_max_left _ _
  dsimp only [NativeFri.Transcript.ids]
  rw [sz,depth,Nat.mul_div_cancel_left _ (by decide),gen,depth]
  refine ⟨by omega,by omega,?_,width,?_,?_⟩
  · rw [← Nat.sub_add_cancel (show 1 ≤ (4*NativeProjection.size (active+2049)).log2 by
      apply (Nat.le_log2 (by omega)).mpr
      omega),depth,Nat.pow_succ,width]
    omega
  · rw [← width]; exact checked_radix _ bound
  · rw [← width]; exact picked_lt _ _

def Verdict (hash : NativeFri.Suite) (fuel : Nat)
    (sourceDigest compiledDigest pin : Bytes) (active h bytes : Nat) (packet : GoldLate.Packet)
    (result : Result) (folds : Sampling.Transcript (Residue result.late.sel.field))
    (a : Residue result.late.sel.field → Air.Row (Residue result.late.sel.field))
    (M : Batch.Col (Residue result.late.sel.field))
    (U : Column → Batch.Col (Residue result.late.sel.field)) :=
  let t := result.late.transcript
  NativeProjection.First hash pin result.late.sel ∧
  ∃ table w c, binding hash sourceDigest compiledDigest pin active h bytes packet = some table ∧
    extraWeights hash fuel result.late.sel.field
      (message table t.outside result.scale t.claim result.values) = some w ∧
    NativeFri.mix hash fuel result.late.sel.field pin t.header t.shift t.claim = .ok t.weights ∧
    GoldLate.quotientWeight hash fuel t = some c ∧
    Checked t h result.scale result.values w c folds a M U

theorem verify_paths
    {f : Sampling.Transcript (Residue result.late.sel.field)}
    {row : Residue result.late.sel.field → Air.Row (Residue result.late.sel.field)}
    {mask : Batch.Col (Residue result.late.sel.field)}
    {table : Column → Batch.Col (Residue result.late.sel.field)}
    (ok : verify hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan = some result)
    (fixed : Fixed hash pin nonce packet result.late.transcript result.values f row mask table) :
    Verdict hash fuel sourceDigest compiledDigest pin active h bytes packet result f row mask table := by
  obtain ⟨_,_,_,_,bind,hit⟩ := sources ok
  obtain ⟨sz,_,_,_,_,_,_,_,_,_,_,w,read,extra,mix,pre,checks⟩ := derived hit
  obtain ⟨_,_,_,_,cert,range⟩ := domain ok
  obtain ⟨c,weight,paths⟩ := valid_paths fixed cert range read pre checks
  dsimp only [Verdict,Result.scale]
  rw [sz]
  exact ⟨NativeProjection.first (pinned ok).1,_,w,c,bind,extra,mix,weight,paths⟩


-- Re-encoding the native prefix excludes exactly the authentication
-- batches. Canonical field encoding makes this equality byte-for-byte.
private theorem read_cell {q : Modulus} {x : Residue q} {b tail : Bytes}
    (fit : q.q ≤ 256^32) (hit : BatchBytes.readCell q.q (encoding q).cast b = some (x,tail)) :
    b = little 32 (val q x) ++ tail := by
  obtain ⟨k,lt,rfl,eq⟩ := (BatchBytes.cell_iff fit).mp hit
  rw [val_cast,Nat.mod_eq_of_lt lt,eq]

private theorem read_three {b tail : Bytes}
    (fit : p.q ≤ 256^32) (ok : readThree p b = some (r,tail)) :
    b = threeBytes r ++ tail := by
  obtain ⟨⟨_,_⟩,x,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,y,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,z,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  rw [read_cell fit x,read_cell fit y,read_cell fit z]
  simp only [threeBytes,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rfl

private theorem read_row {b tail : Bytes} {row : Air.Row (Residue p)}
    (fit : p.q ≤ 256^32)
    (ok : BatchBytes.readRow p.q (encoding p).cast b = some (row,tail)) :
    b = rowBytes row ++ tail := by
  obtain ⟨⟨_,_⟩,x,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,y,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,z,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,add,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,mul,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  rw [read_cell fit x,read_cell fit y,read_cell fit z,read_cell fit add,read_cell fit mul]
  simp only [rowBytes,BatchBytes.rowBytes,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc]
  rfl

private theorem blocks {b tail : Bytes} {ds : List Bytes}
    (ok : BatchBytes.many BatchBytes.block n b = some (ds,tail)) :
    b = ds.flatten ++ tail ∧ ds.flatten.length = 32*n := by
  induction n generalizing b ds tail with
  | zero => cases ok; simp
  | succ n ih =>
    obtain ⟨⟨_,_⟩,one,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_,_⟩,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨len,head⟩ := BatchBytes.block_iff.mp one
    obtain ⟨eq,count⟩ := ih rest
    cases ok
    simp [List.flatten_cons,head,eq,len,count,Nat.mul_succ,Nat.add_comm]

theorem native_prefix
    (ok : verify hash fuel sourceDigest compiledDigest pin nonce active h bytes earlyRows packet plan =
      some result) :
    let t := result.late.transcript
    let pre := nativePrefix t result.values
    pre.length = (t.header.size.log2+7)*32 ∧
      ∃ tail opened, packet.proof = pre ++ tail ∧ openings t tail = some opened := by
  obtain ⟨_,_,_,_,_,hit⟩ := sources ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,tail,_,read,_,_,pre,tested⟩ := derived hit
  obtain ⟨_,_,_,claim,roots,head,terminal,_⟩ := pre
  obtain ⟨_,_,tested⟩ := Option.bind_eq_some_iff.mp tested
  obtain ⟨opened,parsed,_⟩ := Option.bind_eq_some_iff.mp tested
  have fit := Nat.le_of_lt (NativeMerkle.codec result.late.sel.passed).fits
  obtain ⟨parts,count⟩ := blocks roots
  have lo := (domain ok).1
  have low : 3 ≤ result.late.transcript.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  intro t bytes
  refine ⟨?_,tail,opened,?_,parsed⟩
  · dsimp only [bytes,nativePrefix,t]
    rw [head]
    simp only [List.tail_cons,List.length_append,count,threeBytes,rowBytes,BatchBytes.rowBytes,
      List.flatMap_cons,List.flatMap_nil,List.length_nil]
    change 32 + (32 + (32 + 0)) + (32 + (32 + (32 + (32 + (32 + 0))))) +
      32 * (result.late.transcript.header.size.log2-1-1) + 32 = _
    omega
  · rw [read_three fit read,read_row fit claim,parts,read_cell fit terminal]
    dsimp only [bytes,nativePrefix,t]
    rw [head]
    simp only [List.tail_cons,List.append_assoc]
    rfl

#print axioms checked
#print axioms sources
#print axioms derived
#print axioms parameters
#print axioms domain
#print axioms verify_paths
#print axioms native_prefix
end No.GoldRotatedLate
