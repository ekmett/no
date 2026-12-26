import ProtectedSuite
import ProtectedPrefix

/- The checked source and compiled plan start in the plan domain. Both
   selectors and the root-binding chain use only public input streams. -/
namespace No.ProtectedSuite
open Encoding ProtectedPrefix

private theorem extract (s : String) (e : String.Pos) :
    (s.extract 0 e).data <+: s.data := by
  have go (xs : List Char) (i : String.Pos) : String.extract.go₂ xs i e <+: xs := by
    induction xs generalizing i with
    | nil => exact List.nil_prefix
    | cons c cs ih =>
      rw [String.extract.go₂]
      split
      · exact List.nil_prefix
      · exact List.cons_prefix_cons.mpr ⟨rfl,ih _⟩
  rcases s with ⟨_|⟨c,cs⟩⟩
  · simp [String.extract,String.extract.go₁]
  simp only [String.extract]
  split
  · exact List.nil_prefix
  · rw [String.extract.go₁,if_pos rfl]
    exact go _ 0

private theorem initial (s sep : String) :
    ∃ head tail, s.splitOn sep = head::tail ∧ head.data <+: s.data := by
  let first := fun (xs : List String) => ∃ a as', xs = a::as' ∧ a.data <+: s.data
  have push (b i : String.Pos) (r : List String) (hr : b = 0 ∧ r = [] ∨ first r.reverse) :
      first (s.extract b i :: r).reverse := by
    rw [List.reverse_cons]
    rcases hr with ⟨rfl,rfl⟩ | ⟨a,as',eq,h⟩
    · exact ⟨_,[],rfl,extract _ _⟩
    · rw [eq]
      exact ⟨a,_,rfl,h⟩
  have aux (b i j : String.Pos) (r : List String) (hr : b = 0 ∧ r = [] ∨ first r.reverse) :
      first (s.splitOnAux sep b i j r) := by
    induction b,i,j,r using String.splitOnAux.induct s sep with
    | case1 b i j r done => rw [String.splitOnAux,if_pos done]; exact push _ _ _ hr
    | case2 b i j r more eq _ _ stop ih =>
      rw [String.splitOnAux,if_neg more,if_pos eq,if_pos stop]
      exact ih (.inr (push _ _ _ hr))
    | case3 b i j r more eq _ _ step ih =>
      rw [String.splitOnAux,if_neg more,if_pos eq,if_neg step]
      exact ih hr
    | case4 b i j r more ne ih =>
      rw [String.splitOnAux,if_neg more,if_neg ne]
      exact ih hr
  rw [String.splitOn]
  split
  · exact ⟨_,[],rfl,⟨[],by simp⟩⟩
  · exact aux _ _ _ _ (.inl ⟨rfl,rfl⟩)

private theorem plan_start {s : String} {P : Record.Plan}
    (parsed : TextRecord.decodePlan s = some P) : "NO-NAT-1".data <+: s.data := by
  obtain ⟨a,as',form,pre⟩ := initial s "\n"
  have first : TextRecord.lines s <+: s.splitOn "\n" := by
    unfold TextRecord.lines
    split
    · exact List.dropLast_prefix _
    · exact ⟨[],by simp⟩
  unfold TextRecord.decodePlan at parsed
  obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  split at parsed <;> try contradiction
  rename_i head tail line
  rw [line,form] at first
  obtain rfl := (List.cons_prefix_cons.mp first).1
  obtain ⟨word,rest,eq,prefixOf⟩ := initial head " "
  split at parsed <;> try contradiction
  rename_i width fields
  rw [fields] at eq
  exact (List.cons.inj eq).1.symm ▸ prefixOf.trans pre

private theorem intercalate (sep s : String) (xs : List String) :
    s.data <+: (String.intercalate sep (s :: xs)).data := by
  induction xs generalizing s with
  | nil => exact ⟨[],by simp; rfl⟩
  | cons x xs ih =>
    apply List.IsPrefix.trans _ (ih (s ++ sep ++ x))
    exact ⟨sep.data ++ x.data, by simp⟩

private theorem public_plan {s : String} (start : "NO-NAT-1".data <+: s.data) :
    ¬ Reserved (tag s) := by
  have hit : tag "NO-NAT-1" <+: tag s := by
    obtain ⟨more,h⟩ := start
    change _ <+: s.data.flatMap String.utf8EncodeChar
    rw [← h, List.flatMap_append]
    exact List.prefix_append ..
  intro reserved
  exact (by decide : ¬ (tag "NO-NAT-1" <+: tag "No/gold/salted-row/v3" ∨
    tag "No/gold/salted-row/v3" <+: tag "NO-NAT-1"))
      (List.prefix_or_prefix_of_prefix hit reserved)

namespace Agrees
variable {p : Prefix} {full : NativeFri.Suite} (eq : Agrees p.hash full)
  {P : Record.Plan} (parsed : TextRecord.decodePlan p.source = some P)
include eq

include parsed in
theorem raw : ProtectedPrefix.raw {p with hash := full} = ProtectedPrefix.raw p :=
  eq.other _ _ (public_plan (plan_start parsed))

theorem compiled (P : Record.Plan) :
    ProtectedPrefix.compiled {p with hash := full} P = ProtectedPrefix.compiled p P := by
  apply eq.other
  apply public_plan
  unfold Compare.render
  rw [String.data_append]
  dsimp only [List.cons_append]
  apply List.IsPrefix.trans _ (List.prefix_append ..)
  apply List.IsPrefix.trans _ (intercalate _ _ _)
  rw [String.data_append]
  exact List.IsPrefix.trans (show "NO-NAT-1".data <+: "NO-NAT-1 ".data from ⟨[' '],rfl⟩)
    (List.prefix_append ..)

include parsed in
theorem pin (bits : Bytes) : ProtectedPrefix.pin {p with hash := full} P bits =
    ProtectedPrefix.pin p P bits := by
  unfold ProtectedPrefix.pin
  rw [eq.raw parsed,eq.compiled P]
  apply eq.preserve "No/gold/early-masked/v3" (by unfold Reserved; decide)
  simp only [GoldProtocol.preimage,List.append_assoc]
  exact List.prefix_append ..

theorem selector (root : Bytes) :
    NativeProjection.select full root = NativeProjection.select p.hash root := by
  have same : NativeProjection.candidate full = NativeProjection.candidate p.hash := by
    funext a i
    unfold NativeProjection.candidate
    rw [eq.shake]
  rw [NativeProjection.select,NativeProjection.select,same]

include parsed in
theorem field (bits : SaltedBatch.Word) :
    ProtectedPrefix.field {p with hash := full} P bits = ProtectedPrefix.field p P bits := by
  rw [ProtectedPrefix.field,ProtectedPrefix.field,eq.pin parsed]
  exact eq.selector _

private def block (hash : NativeFri.Suite) (m : Bytes) : Option Bytes := do
  let d := hash.b3 m 32
  guard (d.length = 32)
  return d

private theorem keep (t : String)
    (safe : ¬ Reserved (tag t) ∧ ¬ tag t <+: tag "No/gold/salted-row/v3")
    (tail : Bytes) : block full (tag t ++ tail) = block p.hash (tag t ++ tail) := by
  unfold block
  rw [eq.tagged _ safe]

include parsed in
theorem binding (root trace aux : Bytes) :
    ProtectedPrefix.binding {p with hash := full} P root trace aux =
      ProtectedPrefix.binding p P root trace aux := by
  unfold ProtectedPrefix.binding
  rw [eq.raw parsed,eq.compiled P]
  let chain (h : NativeFri.Suite) : Option Bytes := do
    let profile ← block h (tag "No/gold/late-profile/v3" ++ (ProtectedPrefix.raw p ++
      ProtectedPrefix.compiled p P ++ little 8 (GoldRequest.scalarBytes P)))
    let base ← block h (tag "No/trace/residual/v1" ++ (root ++
      little 8 (GoldRequest.active P) ++ trace))
    block h (tag "No/gold/masked-pair/v3" ++ (profile ++ base ++
      little 8 (GoldRequest.spares P) ++ aux))
  have law : chain full = chain p.hash := by
    simp only [chain,eq.keep "No/gold/late-profile/v3" (by unfold Reserved; decide),
      eq.keep "No/trace/residual/v1" (by unfold Reserved; decide),
      eq.keep "No/gold/masked-pair/v3" (by unfold Reserved; decide)]
  simp only [chain,List.append_assoc] at law
  simp only [GoldRotatedLate.binding,List.append_assoc]
  exact law

theorem outsidePoint (m : PrimeField.Modulus) (root : Bytes) (h : NativeFri.Public)
    (s : PrimeField.Residue m) :
    NativeFri.outsidePoint full p.fuel m root h s =
      NativeFri.outsidePoint p.hash p.fuel m root h s := by
  unfold NativeFri.outsidePoint
  dsimp only
  congr 2
  funext i _
  congr 1
  apply NativeFri.challenge_eq
  intro n
  simp only [List.append_assoc]
  exact eq.tagged "No/trace/open/v1" (by unfold Reserved; decide) _ _

theorem outsideDraw (P : Record.Plan) (sel : NativeProjection.Selection) (root table : Bytes) :
    ProtectedPrefix.draw {p with hash := full} P sel root table =
      ProtectedPrefix.draw p P sel root table := by
  simp only [ProtectedPrefix.draw,eq.outsidePoint]

include parsed in
theorem outside (sel : NativeProjection.Selection) (bits trace aux : SaltedBatch.Word) :
    ProtectedPrefix.outside {p with hash := full} P sel bits trace aux =
      ProtectedPrefix.outside p P sel bits trace aux := by
  simp only [ProtectedPrefix.outside,eq.pin parsed,eq.binding parsed,eq.outsideDraw]

#print axioms raw
#print axioms compiled
#print axioms field
#print axioms binding
#print axioms outside
end Agrees
end No.ProtectedSuite
