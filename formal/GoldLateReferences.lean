import GoldLateRoles
import GoldPublication

/- The quotient and rotated-column calls reference just one table.
   Native calls also carry the integer pin. Every reference is a
   contiguous digest window in the parsed input. -/
namespace No.GoldLateRoles
open Encoding MerklePrefix NativeAddress

def Role.table : Role → Bytes
  | .outside s _ | .weight s .. | .fri s .. => s.table
  | .quotient t .. | .extra t .. => t

def Role.scoped : Role → Option Scope
  | .outside s _ | .weight s .. | .fri s .. => some s
  | .quotient .. | .extra .. => none

def Role.refs (a : Role) : List Pin :=
  NativeMerkle.pin a.table :: a.scoped.toList.map (fun s => NativeMerkle.pin s.pin)

def references (bs : Bytes) : List Pin :=
  ((parse bs).map Role.refs).getD []

theorem bound (bs : Bytes) : (references bs).length ≤ 2 := by
  unfold references
  cases parse bs with
  | none => decide
  | some a => cases a <;> simp [Role.refs,Role.scoped]

variable {bs : Bytes} {a : Role} {s : Scope}

theorem table_mem (ok : parse bs = some a) : NativeMerkle.pin a.table ∈ references bs := by
  rw [references,ok]
  exact List.mem_cons_self

theorem pin_mem (ok : parse bs = some a) (scope : a.scoped = some s) :
    NativeMerkle.pin s.pin ∈ references bs := by
  simp [references,ok,Role.refs,scope]

theorem table_length (ok : a.Valid) : a.table.length = 32 := by
  cases a <;> first | exact ok.1.1.2.2.2.2 | exact ok.1

theorem scope_valid (ok : a.Valid) (scope : a.scoped = some s) :
    s.Valid ∧ NativeOwnership.Size s.size := by
  cases a <;> simp only [Role.scoped] at scope <;> cases scope
  all_goals exact ⟨ok.1.1,ok.2⟩

private theorem window {m d : Bytes} (len : d.length = 32) (x y : Bytes)
    (eq : m = x ++ d ++ y) : NativeMerkle.pin d ∈ GoldPublication.windows m := by
  rw [eq,NativeMerkle.pin,dif_pos len]
  exact GoldPublication.contains x y ⟨d,len⟩

theorem table_window (ok : a.Valid) :
    NativeMerkle.pin a.table ∈ GoldPublication.windows a.bytes := by
  apply window (table_length ok)
    (match a with
    | .outside s _ => a.tag.toUTF8.data.toList ++ s.pin ++ s.modulus ++ s.shift ++ little 8 s.size
    | .weight s .. => a.tag.toUTF8.data.toList ++ s.pin ++ s.modulus
    | .fri s .. => a.tag.toUTF8.data.toList ++ s.pin ++ s.modulus ++ s.shift ++
        little 8 s.size ++ little 8 512
    | _ => a.tag.toUTF8.data.toList)
    (match a with
    | .outside _ i => little 4 i
    | .weight s c i => little 8 s.size ++ s.shift ++ c ++ [i.toUInt8]
    | .fri _ c xs z => c ++ flatten xs ++ z.bytes
    | .quotient _ u c => u ++ c
    | .extra _ u r c v i j => u ++ r ++ c ++ v ++ [i,j])
  cases a <;> simp only [Role.bytes,Role.table,Role.tag,Address.bytes,Scope.base,List.append_assoc] <;> rfl

theorem pin_window (ok : a.Valid) (scope : a.scoped = some s) :
    NativeMerkle.pin s.pin ∈ GoldPublication.windows a.bytes := by
  have len := (scope_valid ok scope).1.1
  apply window len a.tag.toUTF8.data.toList
    (match a with
    | .outside sc i => sc.modulus ++ sc.shift ++ little 8 sc.size ++ sc.table ++ little 4 i
    | .weight sc c i => sc.modulus ++ sc.table ++ little 8 sc.size ++ sc.shift ++ c ++ [i.toUInt8]
    | .fri sc c xs z => sc.modulus ++ sc.shift ++ little 8 sc.size ++ little 8 512 ++ sc.table ++
        c ++ flatten xs ++ z.bytes
    | _ => [])
  cases a <;> simp only [Role.scoped] at scope <;> cases scope
  all_goals simp only [Role.bytes,Role.tag,Address.bytes,Scope.base,List.append_assoc] <;> rfl

theorem subset (bs : Bytes) : references bs ⊆ GoldPublication.windows bs := by
  unfold references
  cases hit : parse bs with
  | none => simp
  | some a =>
    obtain ⟨ok,rfl⟩ := parse_iff.mp hit
    intro p hp
    rcases List.mem_cons.mp hp with eq|h
    · exact eq.symm ▸ table_window ok
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp h
    exact pin_window ok (Option.mem_toList.mp mem)

#print axioms bound
#print axioms table_mem
#print axioms pin_mem
#print axioms subset
end No.GoldLateRoles
