import GoldLateRegistry
import GoldReaders
import GoldLateReplay

/- First-exposure rules for the public late descriptors. All geometry
   and fuel checks below refer to data fixed before the current reply. -/
namespace No.GoldLateRegistry
open GoldJournal GoldReaders LinkedRetry
open NativeProjection (Selection)
open GoldLateAgenda (key)
open Encoding (Bytes)

variable {s : Selection} {p : Parameters} {fuel : Nat} {z rest : List Stage}

def stage (d : Descriptor p) : Stage :=
  match d.kind with
  | .weight .. => .weight .late
  | .fold .. => .fold .late
  | .paths .. => .paths .late

def left (d : Descriptor p) (z rest : List Stage) (r : Reply) :=
  match d.kind with
  | .weight _ _ k | .fold _ _ _ _ k =>
    if (GoldLateDecode.challenge k d.sel d.msg r).isSome then rest else z
  | .paths .. => rest

def Geometry (fuel : Nat) (d : Descriptor p) :=
  match d.kind with
  | .weight f prior k =>
    k = fuel ∧ Extraction.Domain p.late (Combined.domain (f.pairs p)) ∧
      prior.length < if f.extra.isSome then 25 else 16
  | .fold g shift _ k budget =>
    budget = fuel ∧ 2^k ≤ p.late ∧ g^(2*2^k) = -1 ∧ shift ≠ 0
  | .paths f .. =>
    f.depth-1 ≤ 32 ∧ 2*p.late = 2^(f.depth-1) ∧ (f.pairs p).Nodup

private theorem length (f : Frame s) (p : Parameters) (tree : Tree) :
    (f.table p tree).2.length = if f.extra.isSome then 25 else 16 := by
  unfold Frame.table
  split <;> simp_all <;> rfl

private theorem pending {A : Type} [Lean.Grind.Field A]
    (u : Batch.Col A) (vs : List (Batch.Col A)) (prior : List A) (room : prior.length < vs.length) :
    ∃ w v xs, consume u vs prior = (w,v::xs) := by
  induction prior generalizing u vs with
  | nil =>
    cases vs with
    | nil => simp at room
    | cons v xs => exact ⟨u,v,xs,rfl⟩
  | cons a prior ih =>
    cases vs with
    | nil => simp at room
    | cons v xs => exact ih (Batch.mix u v a) xs (Nat.succ_lt_succ_iff.mp room)

private theorem append_update (cache : Cache p) (fuel : Nat) (msg : Bytes) {j}
    (q : Query p (F s) j) :
    (fun r => GoldLateDecode.update fuel s msg q [] r ++ cache) =
      GoldLateDecode.update fuel s msg q cache := by
  funext r
  unfold GoldLateDecode.update
  split <;> rfl

private theorem square {A : Type} [Lean.Grind.Field A] {x : A} (nz : x ≠ 0) : x*x ≠ 0 := by grind

def Fresh (cache : Cache p) (d : Descriptor p) := FreshKey cache (key d.msg)
def budget (d : Descriptor p) (rest : List Stage) := stage d :: rest

theorem reader (d : Descriptor p) (tree : Tree) {cache : Cache p}
    (valid : Geometry fuel d) (fresh : Fresh cache d)
    (spent : z.Perm (budget d rest)) :
    Reader fuel cache z (inputs d) (fun r => added d tree r ++ cache) (left d z rest) := by
  obtain ⟨sel,msg,kind⟩ := d
  cases kind with
  | weight f prior k =>
    simp only [Geometry] at valid
    obtain ⟨rfl,dom,size⟩ := valid
    rw [← length f p tree] at size
    obtain ⟨w,v,vs,eq⟩ := pending (f.table p tree).1 _ _ size
    simp only [inputs,added,eq,append_update]
    exact .lateWeight sel msg _ w v vs dom fresh spent
  | fold g shift root k budget =>
    simp only [Geometry] at valid
    obtain ⟨rfl,room,cert,nz⟩ := valid
    simp only [inputs,added,append_update]
    have odd := PrimeField.checked_odd sel.passed
    refine .lateFold sel msg _ _ _ ?_ ?_ ?_ ?_ fresh spent
    · rw [Coset.length]; omega
    · intro x hx
      apply Coset.nonzero cert odd nz
      rw [Coset.opposite _ cert]
      exact List.mem_append_left _ hx
    · rw [Coset.square_half]
      exact Coset.distinct (Coset.squared_certificate cert) odd (square nz)
    · rw [Coset.length]; have := Nat.two_pow_pos k; omega
  | paths f ws layers terminal =>
    simp only [Geometry,Frame.pairs] at valid
    obtain ⟨fit,width,sep⟩ := valid
    rw [width] at sep
    simp only [inputs,added,Frame.pairs,width,List.singleton_append]
    exact .paths .late msg _ _ _ _ _ fit sep fresh spent
#print axioms reader

def Ready (fuel : Nat) (decl : Tree) (d : Descriptor p) :=
  Geometry fuel d ∧ ∀ root ∈ roots d, MerklePrefix.Event.declare root ∈ decl

private theorem weight_schedule {f : Frame s} {decl : Tree} {msgs : List Bytes}
    {prior ws : List (F s)}
    (dom : Extraction.Domain p.late (Combined.domain (f.pairs p)))
    (known : ∀ root ∈ f.roots, MerklePrefix.Event.declare root ∈ decl)
    (len : prior.length + msgs.length ≤ if f.extra.isSome then 25 else 16) :
    ∀ d ∈ weights p fuel f prior msgs ws, Ready fuel decl d := by
  induction msgs generalizing prior ws with
  | nil => simp [weights]
  | cons msg msgs ih =>
    cases ws with
    | nil => simp [weights]
    | cons w ws =>
      rw [weights,List.forall_mem_cons]
      rw [List.length_cons] at len
      refine ⟨⟨?_,known⟩,ih ?_⟩
      · exact ⟨rfl,dom,by omega⟩
      · rw [List.length_append,List.length_singleton]; omega

private theorem fold_schedule {decl : Tree} (g shift : F s)
    (msgs : List Bytes) (layers : List (Bytes × F s))
    (room : 2^layers.length ≤ 2*p.late) (cert : g^(2^layers.length) = -1)
    (nz : shift ≠ 0)
    (known : ∀ root ∈ layers.map (fun x => NativeMerkle.pin x.1),
      MerklePrefix.Event.declare root ∈ decl) :
    ∀ d ∈ folds p fuel s g shift msgs layers, Ready fuel decl d := by
  induction layers generalizing g shift msgs with
  | nil => cases msgs <;> simp [folds]
  | cons x layers ih =>
    obtain ⟨root,c⟩ := x
    rw [List.map_cons,List.forall_mem_cons] at known
    rw [List.length_cons,Nat.pow_succ'] at room cert
    cases msgs with
    | nil => simp [folds]
    | cons msg msgs =>
      rw [folds,List.forall_mem_cons]
      refine ⟨⟨?_,?_⟩,ih _ _ msgs (by omega) (Coset.squared_certificate cert) (square nz) known.2⟩
      · exact ⟨rfl,by omega,cert,nz⟩
      · simp only [roots,List.forall_mem_singleton]
        exact known.1

open GoldRequest (active spares scalarBytes)
variable {P : Record.Plan} {h nbytes : Nat} {packet : GoldLate.Packet} {res : GoldLate.Result}
  {raw compiled pin nonce : Bytes} {hash : NativeFri.Suite}

private theorem schedule (geo : GoldPaths.Shape P h res)
    (same : p.late = GoldTrial.rows P h)
    (size : res.transcript.header.size ≤ 2^17)
    (align : res.transcript.betas.length = res.transcript.roots.length)
    (len : res.transcript.roots.length = res.transcript.header.size.log2-1)
    (aux : Option (Extra res.sel))
    (msgs : List Bytes) (ws : List (F res.sel))
    (count : msgs.length = if aux.isSome then 25 else 16) :
    ∀ d ∈ requests p fuel pin res (frame packet res aux) msgs ws,
        Ready fuel (GoldLate.declarations packet res) d := by
  let f := frame packet res aux
  let t := res.transcript
  let pairs := t.roots.zip t.betas
  have dom : Extraction.Domain p.late (Combined.domain (f.pairs p)) := by
    unfold Frame.pairs
    rw [same]; exact geo.domain
  have known : ∀ root ∈ f.roots, MerklePrefix.Event.declare root ∈ GoldLate.declarations packet res := by
    simp [f,frame,Frame.roots,GoldLate.declarations]
  have saved : ∀ root ∈ pairs.map (fun x => NativeMerkle.pin x.1),
      MerklePrefix.Event.declare root ∈ GoldLate.declarations packet res := by
    change ∀ root ∈ (t.roots.zip t.betas).map (NativeMerkle.pin ∘ Prod.fst),
      MerklePrefix.Event.declare root ∈ GoldLate.declarations packet res
    rw [← List.map_map,List.map_fst_zip (Nat.le_of_eq align.symm)]
    intro root hit
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨d,.tail _ (.tail _ hd),rfl⟩
  have radix : 2*p.late = 2^(t.header.size.log2-1) := by
    have rs := geo.radix
    rw [GoldPaths.pairs,Coset.length] at rs
    rw [same]; exact rs
  have idx : 2^pairs.length = 2*p.late := by
    unfold pairs
    rw [List.length_zip,align,Nat.min_self,len,radix]
  have cert : t.g^(2*p.late) = -1 := by rw [same]; exact geo.degree
  have depth : t.header.size.log2-1 ≤ 32 := by
    apply Nat.le_of_not_gt
    intro bad
    have huge := (Nat.le_log2 (show t.header.size ≠ 0 from by
      have low := geo.domain.size
      change 2 ≤ GoldTrial.rows P h at low
      have eq := geo.height
      unfold t; omega)).mp (show 18 ≤ t.header.size.log2 by omega)
    unfold t at huge; omega
  rw [requests,List.forall_mem_append,List.forall_mem_append]
  refine ⟨⟨weight_schedule dom known (by simp [frame,count]),
    fold_schedule _ _ _ pairs (Nat.le_of_eq idx) (idx.symm ▸ cert) geo.nonzero saved⟩,?_⟩
  rw [List.forall_mem_singleton]
  exact ⟨⟨depth,radix,(List.pairwise_append.mp dom.distinct).1⟩,
    List.forall_mem_append.mpr ⟨known,saved⟩⟩

theorem plain_ready
    (ok : GoldLate.verify hash fuel raw compiled pin (active P) h nbytes packet = some res)
    (same : p.late = GoldTrial.rows P h) :
    ∀ d ∈ plain p hash fuel pin packet res, Ready fuel (GoldLate.declarations packet res) d := by
  obtain ⟨_,_,_,_,_,derived⟩ := GoldLate.sources ok
  have size := (NativeFri.parse_size (NativeFri.sources derived).2.1).2.1
  have lengths := NativeMerkle.derived_lengths derived
  obtain ⟨_,hit,_⟩ := GoldLateAgenda.plain_sources (hist:=[]) (p:=p) ok
  simp only [plain,hit]
  exact schedule (GoldPaths.shape ok) same size lengths.1 lengths.2 none _ _ rfl

theorem padded_ready {r : GoldRotatedLate.Result} {earlyRows : Nat}
    (ok : GoldRotatedLate.verify hash fuel raw compiled pin nonce (active P) (spares P)
      (scalarBytes P) earlyRows packet P = some r)
    (same : p.late = GoldTrial.rows P (spares P)) :
    ∀ d ∈ padded p hash fuel nonce P raw compiled pin packet r,
      Ready fuel (GoldRotatedLate.declarations packet r) d := by
  obtain ⟨_,_,cap,_,_,derive⟩ := GoldRotatedLate.sources ok
  obtain ⟨sz,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pre,_⟩ := GoldRotatedLate.derived derive
  obtain ⟨_,_,_,_,blocks,roots,_,aligned⟩ := pre
  have size : r.late.transcript.header.size ≤ 2^17 := by omega
  have low : 3 ≤ r.late.transcript.header.size.log2 := by
    have min : 2 ≤ GoldTrial.rows P (spares P) := (GoldRotation.geometry ok).shape.domain.size
    have height := (GoldRotation.geometry ok).shape.height
    apply (Nat.le_log2 (by omega)).mpr
    omega
  have len : r.late.transcript.roots.length = r.late.transcript.header.size.log2-1 := by
    rw [roots,List.length_cons,NativeMerkle.many_length blocks]
    omega
  obtain ⟨_,_,_,bind,_,draw,hit,_⟩ :=
    GoldLateAgenda.padded_sources (hist:=[]) (p:=p) ok
  simp only [padded,bind,draw,hit]
  exact schedule (GoldRotation.geometry ok).shape same size aligned len
    (some (rotated nonce P r)) _ _ rfl

#print axioms plain_ready
#print axioms padded_ready
end No.GoldLateRegistry
