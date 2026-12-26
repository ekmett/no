import SupportBytes
import ByteRound
import SupportImage

/- The compact selector input and the expanded matrix use different
   orders. Evaluate on the compact body by gathering the public weights
   in exactly the order of the byte reader. The header stays outside. -/
namespace No.SupportDot
open Encoding RetainedRecord SupportImage PublicMatrix
variable {P : Record.Plan} {c : Profile P} {h i : Nat} {header b : Bytes}
  {x : Witness (.retained P c) h}

-- The reader accepts every body of this size. In particular it
-- accepts the indicator vectors used below, without any gate premise.
private theorem total (ok : Valid P) (len : b.length = SupportBody.size P c h) :
    ∃ x, SupportBody.read P c h [] b = some x :=
  Option.isSome_iff_exists.mp (SupportBody.exact_length.mpr ⟨ok,len⟩)

theorem size (ok : Valid P) : (addresses P c h).length = SupportBody.size P c h := by
  obtain ⟨x,hit⟩ := total (c:=c) (h:=h) (b:=List.replicate (SupportBody.size P c h) 0) ok (by simp)
  have eq := congrArg List.length (pull_frame hit)
  simpa [pull_eq] using eq

theorem distinct (ok : Valid P) : (addresses P c h).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro j k hj hk lt same
  let bs := List.ofFn fun t : Fin (addresses P c h).length =>
    if t.val = j then (1 : UInt8) else 0
  obtain ⟨x,hit⟩ := total (c:=c) (h:=h) (b:=bs) ok (by rw [List.length_ofFn,size ok])
  have eq : bs[j]? = bs[k]? := by
    rw [← pull_frame hit,pull_eq,List.getElem?_map,List.getElem?_map,
      List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,same]
  simp [bs,hj,hk,Nat.ne_of_gt lt] at eq

private theorem inside (ok : Valid P) (mem : i ∈ addresses P c h) :
    i < count (.retained P c) h ∧ active (.retained P c) h i := by
  let bs := List.replicate (SupportBody.size P c h) (1 : UInt8)
  obtain ⟨x,hit⟩ := total (c:=c) (h:=h) (b:=bs) ok (by simp [bs])
  have read : (frame x).read i ∈ bs := by
    rw [← pull_frame hit,pull_eq]
    exact List.mem_map_of_mem mem
  have one : (frame x).read i = 1 := (List.mem_replicate.mp read).2
  unfold Frame.read at one
  split at one
  · rename_i live
    refine ⟨live,?_⟩
    cases eq : active (.retained P c) h i
    · have zero := zeros (SupportBody.read_iff.mp hit).2.2.1 ⟨i,live⟩ eq
      rw [one] at zero
      contradiction
    · rfl
  · contradiction

-- A missing active coordinate would make the indicator at this
-- coordinate indistinguishable from the zero frame under pull.
theorem address_iff (ok : Valid P) :
    i ∈ addresses P c h ↔ i < count (.retained P c) h ∧ active (.retained P c) h i := by
  refine ⟨inside ok,?_⟩
  rintro ⟨lt,on⟩
  apply Classical.byContradiction
  intro miss
  let delta : Frame (.retained P c) h := ⟨[],fun j => if j.val = i then 1 else 0⟩
  let blank : Frame (.retained P c) h := ⟨[],fun _ => 0⟩
  have same : pull delta = pull blank := by
    apply List.map_congr_left
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [Frame.read,delta,blank,ne]
  have pad : Zeros delta := by
    intro j off
    exact if_neg (by intro eq; rw [eq,on] at off; contradiction)
  obtain ⟨x,read,one⟩ := recover (m:=delta) ok rfl pad
  obtain ⟨y,zero,emp⟩ := recover (m:=blank) ok rfl (fun _ _ => rfl)
  rw [same] at read
  obtain rfl := Option.some.inj (read.symm.trans zero)
  have wrong := congrArg (fun m => Frame.body m ⟨i,lt⟩) (one.symm.trans emp)
  simp [delta,blank] at wrong

theorem permutation (ok : Valid P) :
    (addresses P c h).Perm
      ((List.range (count (.retained P c) h)).filter (active (.retained P c) h)) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [(distinct ok).count,List.Nodup.count (List.nodup_range.filter _)]
  simp [address_iff ok]

open Wiring (dot)
open WireSumcheck (evaluate)
variable {F : Type} [Lean.Grind.Field F] {q : Nat}

private def tally (v : Nat → F) : List Nat → F
  | [] => 0
  | i::is => v i + tally v is

private theorem tally_perm (v : Nat → F) {is js : List Nat} (eq : is.Perm js) :
    tally v is = tally v js := by
  induction eq with
  | nil => rfl
  | cons i h ih => rw [tally,tally,ih]
  | swap i j is => simp only [tally]; grind
  | trans _ _ a b => exact a.trans b

private theorem append_one (v : Nat → F) (is : List Nat) (j : Nat) :
    tally v (is ++ [j]) = tally v is + v j := by
  induction is <;> simp_all only [List.nil_append,List.cons_append,tally] <;> grind

private theorem expand (v w : Nat → F) (n : Nat) :
    dot v w n = tally (fun i => w i * v i) (List.range n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot,ih,List.range_succ,append_one]

private theorem restrict (v : Nat → F) (keep : Nat → Bool) (is : List Nat)
    (skip : ∀ i ∈ is, keep i = false → v i = 0) :
    tally v (is.filter keep) = tally v is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp skip
    cases h : keep i <;> simp [tally,h,ih tail] <;> grind

private theorem gather (cast : Nat → F) (bs : Nat → UInt8)
    (w : Nat → F) (is : List Nat) :
    WireOpening.linear cast (is.map w) (is.map bs) =
      tally (fun i => w i * cast (bs i).toNat) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,List.map_cons,WireOpening.linear,ih,tally]

def request (P : Record.Plan) (c : Profile P) (h : Nat) (path : List F) :=
  WireSumcheck.vector ((addresses P c h).map (ByteRound.eqWeights path))

theorem request_padding (ok : Valid P) (path : List F) (off : SupportBody.size P c h ≤ i) :
    request P c h path i = 0 := by
  rw [request,WireSumcheck.vector,List.getElem?_eq_none
    (by rw [List.length_map,size ok]; exact off)]
  rfl

-- Scatter has a public transpose for arbitrary linear observations.
-- This proof uses no equations on the retained words.
theorem transpose (hit : SupportBody.read P c h header b = some x) (e : Air.Encoding F q)
    (w : Nat → F) {n : Nat} (fit : SupportBody.size P c h ≤ n) :
    dot (matrix e.cast (frame x)) w (count (.retained P c) h) =
      dot (bytes e.cast b) (WireSumcheck.vector ((addresses P c h).map w)) n := by
  have ok := (SupportBody.read_iff.mp hit).1
  have len := (SupportBody.exact_length.mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)).2
  have pad := zeros (SupportBody.read_iff.mp hit).2.2.1
  unfold bytes
  rw [WireSumcheck.linear_dot e.cast b ((addresses P c h).map w) n (by rw [len]; exact fit)
    (by rw [List.length_map,size ok,len]),← pull_frame hit,pull_eq,gather,expand]
  rw [tally_perm _ (permutation ok)]
  symm
  apply restrict
  intro i hi off
  have lt := List.mem_range.mp hi
  have eq : (frame x).read i = 0 := by
    rw [Frame.read,dif_pos lt]
    exact pad ⟨i,lt⟩ off
  rw [eq,show (0:UInt8).toNat = 0 by decide,WireOpening.zero_cast]
  grind

theorem exact_point (hit : SupportBody.read P c h header b = some x) (e : Air.Encoding F q)
    {path : List F} (len : path.length = 6 + (PublicMatrix.depth P h + 3)) :
    evaluate (matrix e.cast (frame x)) path =
      dot (bytes e.cast b) (request P c h path) (2^depth P c h) := by
  rw [← ByteRound.evaluate,len,Nat.pow_add]
  exact transpose hit e _ (fits P c h)

theorem terminal (hit : SupportBody.read P c h header b = some x) (e : Air.Encoding F q)
    {zs : List F} (len : zs.length = PublicMatrix.depth P h + 3) :
    let pt := WireMatrix.point 6 (e.cast 256) ++ zs
    evaluate (matrix e.cast (frame x)) pt =
      dot (bytes e.cast b) (request P c h pt) (2^depth P c h) :=
  exact_point hit e (by rw [List.length_append,WireMatrix.length,len])

variable {K A : Type} {auth : PublicCheck.Authenticator F K A} {key : K}

-- This is the only authentication premise. Its statement must be
-- fixed for the same plan, profile, header, body and key as the read.
def CompactBinding (P : Record.Plan) (c : Profile P) (h : Nat) (b : Bytes)
    (cast : Nat → F) (auth : PublicCheck.Authenticator F K A) (key : K) :=
  ∀ zs : List F, zs.length = PublicMatrix.depth P h + 3 →
    let pt := WireMatrix.point 6 (cast 256) ++ zs
    ∀ v token, auth key pt v token = true →
      v = dot (bytes cast b) (request P c h pt) (2^depth P c h)

theorem binding_iff (hit : SupportBody.read P c h header b = some x) (e : Air.Encoding F q) :
    CompactBinding P c h b e.cast auth key ↔ MaskedSound.Binding x e.cast auth key := by
  unfold CompactBinding MaskedSound.Binding
  apply forall_congr'
  intro zs
  apply forall_congr'
  intro len
  dsimp only [Rows.retained]
  rw [terminal hit e len]

open PrimeField in
theorem bound {fixed : K → Bytes → Prop} {sel : NativeProjection.Selection}
    {auth : PublicCheck.Authenticator (Residue sel.field) K A}
    (compact : ∀ bytes, fixed key (header ++ bytes) →
      bytes.length = SupportBody.size (Compare.compile P) (CompareWidths.profile P) h →
      CompactBinding (Compare.compile P) (CompareWidths.profile P) h bytes
        (encoding sel.field).cast auth key) :
    SupportBody.Bound P h header fixed key sel auth := by
  intro bytes w prior hit
  exact (binding_iff hit (encoding sel.field)).mp
    (compact bytes prior (SupportBody.exact_length.mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)).2)

-- A zero-byte word, a literal and an omitted add precede a
-- two-byte zero. The first lane coin follows all three reserve
-- columns physically but precedes them in the matrix. Exercise the
-- high digit of every coin at a non-Boolean point.
#guard Id.run do
  let P : Record.Plan := ⟨16,[none,some 0,none,none],[.le 0 1,.add 0 1 2]⟩
  let c := Profile.honest P
  let bs : Bytes := [0,0] ++ (List.range 7).flatMap fun i =>
    List.replicate 63 0 ++ [(i+1).toUInt8]
  let some x := SupportBody.read P c 1 [23] bs | return false
  let cast : Nat → Rat := fun n => n
  let pt := WireMatrix.point 6 (cast 256) ++ [2,3,5,7,11]
  let ys := addresses P c 1
  let weights := request P c 1 pt
  let value := evaluate (matrix cast (frame x)) pt
  return widths P c == [0,2] && bs.length == 450 && depth P c 1 == 9 &&
    ys[0]? == some 384 && ys[2]? == some 512 && ys[194]? == some 448 &&
    ys[449]? == some 1663 && weights 450 == 0 && value != 0 &&
    No.scale 6 (cast 256) * value == 3656 * (cast 256)^63 &&
    value == dot (bytes cast bs) weights 512 &&
    value != dot (bytes cast (bs.set 449 0)) weights 512

-- The prefix may be empty, with one padded cell and no variables.
#guard Id.run do
  let P : Record.Plan := ⟨16,[none,some 0],[.le 0 1]⟩
  let c := Profile.honest P
  return (SupportBody.read P c 0 [] []).isSome && (addresses P c 0).isEmpty &&
    depth P c 0 == 0 && support Rat P c 0 0 == 0 &&
    request P c 0 (List.replicate 10 (1 : Rat)) 0 == 0

#print axioms distinct
#print axioms address_iff
#print axioms permutation
#print axioms transpose
#print axioms exact_point
#print axioms terminal
#print axioms binding_iff
#print axioms bound
end No.SupportDot
