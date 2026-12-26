import GoldEarlyRegistry
import GoldReaders

namespace No.GoldEarlyRegistry
open GoldAgenda GoldJournal GoldReaders
open LinkedRetry (Parameters Stage)
open GoldCubic (E)
open GoldMerkle (enc)
open EarlyGeometry (depth outer)
open GoldTables (Roots Packet)
open Encoding (Bytes)

variable {p : Parameters} {fuel : Nat} {cache : Cache p} {z rest : List Stage}

def Geometry : Descriptor p → Prop
  | .weight _ b => p.early = 2^depth b.w
  | .fold _ k _ g shift =>
      k+2 ≤ 32 ∧ 2^k ≤ p.early ∧ g^(2*2^k : Nat) = -1 ∧ shift ≠ 0
  | .paths .. => True

def Fresh (cache : Cache p) : Descriptor p → Prop
  | .weight msg _ => GoldWeightDecode.FreshFrom cache msg 0
  | .fold msg .. | .paths msg .. => FreshKey cache (GoldPathDecode.key msg)

def budget (d : Descriptor p) (rest : List Stage) :=
  match d with
  | .weight .. => GoldWeightDecode.budget rest
  | .fold .. => .fold .early :: rest
  | .paths .. => .paths .early :: rest

def left (d : Descriptor p) (z rest : List Stage) (r : Reply) :=
  match d with
  | .weight msg _ => GoldWeightDecode.left msg z rest r
  | .fold msg .. => if (GoldPathDecode.beta msg r).isSome then rest else z
  | .paths .. => rest

private theorem geom {ls : List GoldFri.Layer} {g shift : E}
    (size : ls.length ≤ 31) (room : 2^ls.length ≤ 2*p.early)
    (cert : g^(2^ls.length : Nat) = -1) (nz : shift ≠ 0)
    (state : Bytes) :
    ∀ d ∈ foldRequests p state g shift ls, Geometry d := by
  induction ls generalizing state g shift with
  | nil => simp [foldRequests]
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    rw [List.length_cons] at size
    rw [List.length_cons,Nat.pow_succ'] at cert room
    rw [foldRequests,List.forall_mem_cons]
    refine ⟨⟨by omega,by omega,cert,nz⟩,?_⟩
    exact ih (by omega) (by omega) (Coset.squared_certificate cert) (by grind) _

theorem geometry {hash : NativeFri.Suite} {r : Roots} {pkt : Packet} {ctx opening : Bytes}
    {reserve : Nat} {st : GoldMix.Spec}
    (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt)
    (height : p.early = 2^depth (GoldMix.width reserve st)) :
    ∀ d ∈ requests p hash r pkt ctx reserve st, Geometry d := by
  obtain ⟨fit,_,len,_⟩ := GoldEarlyAgenda.inputs read
  unfold requests
  dsimp only
  rw [dif_pos fit,List.forall_mem_cons,List.forall_mem_append]
  refine ⟨height,geom (by omega) (by rw [len,Nat.pow_succ',height]; exact Nat.le_refl _)
    (by rw [len,Nat.pow_succ']; exact EarlyGeometry.half enc _ fit)
    (EarlyGeometry.shift_nonzero enc) _,?_⟩
  simp [Geometry]

theorem reader (d : Descriptor p) (tree : Tree) (valid : Geometry d)
    (new : Fresh cache d) (spent : z.Perm (budget d rest)) :
    Reader fuel cache z (inputs d) (fun r => added d tree r ++ cache) (left d z rest) := by
  cases d with
  | weight msg b =>
    have dom : Extraction.Domain p.early (Combined.domain b.pairs) := by
      rw [show p.early = 2^depth b.w from valid]
      exact EarlyGeometry.domain enc b.w b.fit
    have result := Reader.earlyWeights (fuel:=fuel) (cache:=cache) msg _
      (b.mask tree) (b.cols tree) dom (GoldMix.term_count ..) new spent
    simpa only [added,inputs,GoldWeightDecode.output,List.append_nil] using result
  | fold msg k pin g shift =>
    obtain ⟨_,room,cert,nz⟩ := valid
    let xs := Coset.points (2*2^k) g shift
    have width : xs.length = 2*2^k := Coset.length ..
    have live (x : E) (hx : x ∈ xs) : x ≠ 0 := by
      apply Coset.nonzero cert GoldCubic.odd nz
      rw [Coset.opposite _ cert]
      exact List.mem_append_left _ hx
    have sep : (Sampling.square xs).Nodup := by
      rw [show xs = Coset.points (2*2^k) g shift from rfl,Coset.square_half]
      exact Coset.distinct (Coset.squared_certificate cert) GoldCubic.odd (by grind)
    have fit := Proximity.room_at_half_rate (d:=2^k-1)
      (show xs.length = 2*((2^k-1)+1) by have := Nat.two_pow_pos k; omega)
    have same : (fun r => GoldPathDecode.update msg xs (layer k pin g shift tree)
        (2^k-1) ([] : Cache p) r ++ cache) =
        (GoldPathDecode.update msg xs (layer k pin g shift tree) (2^k-1) cache) := by
      funext r
      unfold GoldPathDecode.update
      split <;> rfl
    simp only [added,inputs]
    rw [same]
    exact Reader.earlyFold msg xs _ _ (by omega) live sep fit new spent
  | paths msg b ws layers terminal =>
    have fit := b.fit
    have sep : (Coset.points (2^(depth b.w+1)) (outer enc b.w) GoldFri.shift).Nodup := by
      rw [Nat.pow_succ']
      exact (List.pairwise_append.mp (EarlyGeometry.domain enc b.w fit).distinct).1
    simp only [added,inputs,Base.pairs,EarlyGeometry.pairs,← Nat.pow_succ']
    exact Reader.paths .early msg _ _ _ _ _ (by omega) sep new spent

#print axioms geometry
#print axioms reader
end No.GoldEarlyRegistry
