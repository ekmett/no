import GoldPlainTables
import GoldSizes

/- Plain packets transmit the trace and a genuine opening of the
   all-zero scalar mask. Both trees use unsalted native leaves. -/
namespace No.GoldPlainLateSize
open PrimeField Encoding HonestFri Merkle.Batch GoldSizes
variable {hash : NativeFri.Suite} {p : Modulus}

private theorem cell_length (x : Residue p) : (CausalFri.emit p x).length = 32 :=
  little_length ..

private theorem row_length (x : Air.Row (Residue p)) :
    (BatchBytes.rowBytes (CausalFri.emit p) x).length = 160 := by
  simp [BatchBytes.rowBytes,cell_length]

private theorem flat {xs : List Bytes} (width : ∀ x ∈ xs, x.length = 32) :
    xs.flatten.length = xs.length * 32 := by
  rw [List.length_flatten,List.map_congr_left (g:=fun _ => 32) width,
    List.map_const',List.sum_replicate_nat]

theorem bound (proper : NativeMerkle.Proper hash) (pin : Bytes) (t : NativeFri.Transcript p)
    (a : Residue p → Air.Row (Residue p)) (fold : Sampling.Transcript (Residue p))
    (count : t.ids.length = 512) (depth : 1 ≤ (betas fold).length)
    (cap : (betas fold).length ≤ 16) :
    let packet := GoldPlainTables.make hash pin t a fold
    6*32 ≤ packet.proof.length ∧ packet.proof.length ≤ 3*2^20 ∧
      packet.proof.length % 32 = 0 := by
  let h := CausalFri.hashes hash p pin t.header
  let k := (betas fold).length
  have size (j : Nat) : Sized (h.scalar j) := NativeHeader.sized proper p _ _ _
  have table : Sized h.trace := NativeHeader.sized proper p _ _ _
  have live : (paired k t.ids).length ≤ 1024 := by rw [paired_length,count]; decide
  have limit : k+1 ≤ 17 := Nat.succ_le_succ cap
  have tr := payload_le table _ row_length (atIndex t.g t.shift a) _
    (paired_range k t.ids) live
  have trsize := Nat.le_trans tr (batch_mono limit)
  have trmod := payload_mod (d:=32) table _ row_length (atIndex t.g t.shift a) (k+1)
    (paired k t.ids) rfl rfl
  have mask := payload_le (size (k+1)) _ cell_length (fun _ => 0) _ (paired_range k t.ids) live
  have msize := Nat.le_trans mask (batch_mono limit)
  have mmod := payload_mod (d:=32) (size (k+1)) _ cell_length (fun _ => 0) (k+1)
    (paired k t.ids) rfl rfl
  have layers := late h size t.ids count t.g t.shift fold _ cell_length cap
  have prefixLen := flat (xs:=(roots h t.g t.shift fold).tail) (fun x hx =>
    later_roots size t.g t.shift fold x (List.mem_of_mem_tail hx))
  rw [List.length_tail,(dimensions h t.ids t.g t.shift fold).2.2] at prefixLen
  rw [show batch 17 1024 160 = 425952 by decide] at trsize
  rw [show batch 17 1024 32 = 294880 by decide] at msize
  simp only [GoldPlainTables.make,write,make,List.length_append,row_length,cell_length]
  unfold k at trsize trmod msize mmod
  unfold h at trsize trmod msize mmod layers prefixLen
  omega

#print axioms bound
end No.GoldPlainLateSize
