import GoldWriterInput
import RecordBytes
import Ascii

/- Canonical full assignment records at the writer's byte boundary.
   The values are the original unsigned cells, including the cells
   used to encode a signed assignment. Comparison rows are computed
   later by the writer. -/
namespace No.GoldValues
open Encoding (Bytes)
set_option exponentiation.threshold 520
open TapeRevision.RecordText (Fields space)
open DecimalText (spaced)
open GoldWriterInput (parse planLimit recordLimit)

def render (xs : List Nat) := Compare.words xs ++ "\n"
def encode (xs : List Nat) := (render xs).toUTF8

private theorem subset {slots inputs xs} (bound : Record.Binds slots inputs xs) :
    inputs ⊆ xs := by
  induction bound with
  | nil => exact List.Subset.refl _
  | constant _ ih => exact fun _ h => .tail _ (ih h)
  | variableSlot _ ih => exact List.cons_subset_cons _ ih

variable {P : Record.Plan} {source : String} {xs : List Nat}

theorem limits (parsed : TextRecord.decodePlan source = some P)
    (checked : Record.check P xs = true) :
    xs.length ≤ 4096 ∧ ∀ x ∈ xs, x < 10^155 := by
  obtain ⟨n,size,_,hi,amount,_⟩ := TextRecord.decoded_layout parsed
  obtain ⟨_,bind,range,_⟩ := Record.check_iff.mp checked
  constructor
  · rw [Compare.count bind]
    exact Nat.le_trans List.count_le_length amount
  intro x h
  have le : P.width ≤ 512 := by omega
  exact Nat.lt_trans (range.1 _ (subset bind h))
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) le) (by decide))

private theorem digits {c : Char} (h : c.isDigit = true) :
    c.toNat < 128 ∧ c ≠ '\n' ∧ space c = false := by
  obtain ⟨small,eq,_⟩ := DecimalText.digitChar h
  have all : ∀ i : Fin 10, (Nat.digitChar i).toNat < 128 ∧
      Nat.digitChar i ≠ '\n' ∧ space (Nat.digitChar i) = false := by decide
  exact eq ▸ all ⟨_,small⟩

private theorem gap (forms : List String) :
    ∀ c ∈ (spaced forms).head?, space c = true := by
  cases forms <;> simp [spaced]
  decide

private theorem fields (xs : List Nat) (small : ∀ n ∈ xs, n < 10^155) :
    let forms := xs.map toString
    Fields (spaced forms) forms ∧ forms.mapM TextRecord.number = some xs ∧
    (spaced forms).length ≤ 156*xs.length ∧
    (∀ c ∈ spaced forms, c.toNat < 128 ∧ c ≠ '\n') := by
  induction xs with
  | nil => exact ⟨.done (by simp [spaced]),rfl,Nat.le_refl _,by simp [spaced]⟩
  | cons x xs ih =>
    obtain ⟨size,rest⟩ := List.forall_mem_cons.mp small
    obtain ⟨parsed,decoded,len,letters⟩ := ih rest
    obtain ⟨nonempty,width,word,_⟩ := DecimalText.spelling (by decide) size
    have small' : x < 10^160 := Nat.lt_of_lt_of_le size (Nat.pow_le_pow_right (by decide) (by decide))
    have token := (RecordLimbs.printed small').1
    let forms := xs.map toString
    have split : spaced (toString x::forms) = ' ' :: ((toString x).data ++ spaced forms) := by
      simp [spaced]
    dsimp only
    rw [List.map_cons,split]
    refine ⟨?_,by simp [List.mapM_cons,token,decoded],?_,?_⟩
    · generalize eq : toString x = str at word nonempty ⊢
      obtain ⟨cs⟩ := str
      cases cs with
      | nil => contradiction
      | cons c cs =>
        obtain ⟨lead,tail⟩ := List.forall_mem_cons.mp word
        exact .more (gap:=[' ']) (by decide) (digits lead).2.2
          (fun a h => (digits (tail a h)).2.2) (gap forms) parsed
    · rw [List.length_cons,List.length_append,List.length_cons]
      unfold forms
      omega
    · rw [List.forall_mem_cons]
      exact ⟨by decide,List.forall_mem_append.mpr ⟨fun a h =>
        ⟨(digits (word a h)).1,(digits (word a h)).2.1⟩,letters⟩⟩

private theorem bytes (s : String) (ascii : ∀ c ∈ s.data, c.toNat < 128) :
    s.utf8ByteSize = s.data.length := by
  change String.utf8ByteSize.go s.data = s.data.length
  generalize s.data = cs at *
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ascii
    have one : c.utf8Size = 1 := by
      have h : c.val.toNat ≤ 127 := Nat.le_of_lt_succ head
      rw [Char.utf8Size]
      split
      · rfl
      · rename_i no
        exact False.elim (no (UInt32.le_iff_toNat_le.mpr h))
    rw [String.utf8ByteSize.go,one,ih tail,List.length_cons,Nat.add_comm]

theorem encoded (parsed : TextRecord.decodePlan source = some P)
    (checked : Record.check P xs = true) :
    (encode xs).size ≤ 638984 ∧ String.fromUTF8? (encode xs) = some (render xs) ∧
      GoldPlainReceipt.assignment (render xs) = some xs := by
  obtain ⟨slots,small⟩ := limits parsed checked
  obtain ⟨tokens,read,len,all⟩ := fields xs small
  let forms := xs.map toString
  let line := "$values".data ++ spaced forms
  have body : ∀ c ∈ line, c.toNat < 128 ∧ c ≠ '\n' :=
    List.forall_mem_append.mpr ⟨by decide,all⟩
  have eq : (render xs).data = line ++ ['\n'] := by
    rw [render,Compare.words,String.data_append,DecimalText.separated]
  have ascii : ∀ c ∈ (render xs).data, c.toNat < 128 := by
    rw [eq]
    exact List.forall_mem_append.mpr ⟨fun c h => (body c h).1,by decide⟩
  have cap : (render xs).utf8ByteSize ≤ 638984 := by
    rw [bytes _ ascii,eq,List.length_append]
    dsimp only [line,forms]
    rw [List.length_append]
    change 7 + _ + 1 ≤ _
    omega
  refine ⟨by rwa [encode,String.size_toUTF8],Ascii.roundtrip ascii,?_⟩
  apply GoldPlainReceipt.assignment_iff.mpr
  refine ⟨Nat.le_trans cap (by decide),line,forms,fun h => (body _ h).2 rfl,.inr eq,?_,read⟩
  exact .more (gap:=[]) (c:='$') (body:="values".data) (by simp) (by decide) (by decide)
    (gap forms) tokens

theorem plan_size (parsed : TextRecord.decodePlan source = some P) :
    source.toUTF8.size ≤ planLimit := by
  obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp parsed
  rw [String.size_toUTF8]
  simpa [guard,planLimit] using h

theorem accepted {plan : ByteArray} (fit : plan.size ≤ planLimit)
    (read : String.fromUTF8? plan = some source)
    (parsed : TextRecord.decodePlan source = some P)
    (checked : Record.check P xs = true) :
    parse plan (encode xs) = .ok (source,xs) := by
  obtain ⟨size,utf,values⟩ := encoded parsed checked
  exact GoldWriterInput.parse_iff.mpr
    ⟨fit,Nat.le_trans size (by decide),read,_,utf,values⟩

#print axioms limits
#print axioms encoded
#print axioms plan_size
#print axioms accepted
end No.GoldValues
