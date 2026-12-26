import ModuleApplications
import ObservationHorizon
import PlanLayout

/- The refined module compiler fixes the transition table, the ordered
   constructor observations and the public snapshot. The only
   remaining choice here is a private filling of its actual tape. -/
namespace No.ModuleClassPath
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram)

open EventText.ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)
open ModuleClassTransitions (Inventory)
open PathTape (Path)

variable {a : Assembly} {c : Certificate a.probe} {inv : Inventory a c}

private theorem labels_used {i j : Nat} {xs : List Nat} (path : Path inv.edges i xs j) :
    xs ⊆ inv.labels := by
  induction path with
  | nil => simp
  | @cons e _ _ edge _ ih =>
    refine List.cons_subset.mpr ⟨?_,ih⟩
    have key : (e.src,e.label) ∈ inv.edges.map (fun u => (u.src,u.label)) :=
      List.mem_map_of_mem edge
    rw [inv.keys] at key
    obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp key
    obtain ⟨_,mem,eq⟩ := List.mem_map.mp hit
    exact (Prod.mk.inj eq).2 ▸ mem

-- Every action used at a requested point is defined at every state.
theorem covers {xs : List Nat} (paths : Paths inv xs) :
    ObservationHorizon.Covers inv.edges inv.d.ctors.length xs := by
  obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil _ inv.nonempty
  have used := labels_used (inv:=inv) (paths p mem)
  exact fun _ h _ ha => inv.total h (used ha)

#print axioms covers

theorem shorten {xs : List Nat} (positive : xs ≠ [])
    (paths : ∀ p ∈ inv.samples.pairs, Path inv.edges p.1 xs p.2) :
    ∃ ys, ys.Sublist xs ∧ ys ≠ [] ∧ ys.length ≤ inv.horizon ∧
      ys.head? = xs.head? ∧ ∀ p ∈ inv.samples.pairs, Path inv.edges p.1 ys p.2 := by
  obtain ⟨ys,sub,ne,len,first,joint⟩ := ObservationHorizon.joint_tight
    (fun _ _ => inv.deterministic) (fun e hit => (inv.bounds e hit).2)
    (covers paths) (fun p hit => (inv.limits p hit).1) positive paths
  exact ⟨ys,sub,ne,Nat.le_trans len inv.tight_le,first,joint⟩

#print axioms shorten

private theorem synchronized_iff {form : PathTape.FormBlock} {data : List Nat}
    (built : SyncPath.buildForm inv.d.ctors.length inv.horizon inv.samples.pairs
      inv.edges inv.labels 0 = some form)
    (fit : ∀ x ∈ [] ++ data, x < 2^256) (short : Bool) :
    (∃ full cells, Record.prepare (PathTape.framed 256 [] form.toBlock data) full = some cells ∧
      Record.check (PathTape.framed 256 [] form.toBlock data) full = true ∧
      form.short (Record.values cells) = short) ↔
    ∃ xs, (∀ p ∈ inv.samples.pairs, Path inv.edges p.1 xs p.2) ∧
      xs ≠ [] ∧ (short = true → xs.length = 1) := by
  constructor
  · rintro ⟨full,cells,ready,checked,rfl⟩
    have binding := (Record.prepare_iff.mp ready).1
    obtain ⟨_,other,_,accepted⟩ := Record.check_iff.mp checked
    obtain rfl := binding.unique other
    obtain ⟨paths,ne,_,shape,_⟩ :=
      SyncPath.soundForm built (PathTape.frame_fixed binding) accepted
    exact ⟨_,paths,ne,shape⟩
  · rintro ⟨xs,paths,ne,allowed⟩
    obtain ⟨ys,sub,positive,len,_,joint⟩ := shorten (inv:=inv) ne paths
    have one (h : short = true) : ys.length = 1 := by
      have small := sub.length_le
      have size := allowed h
      have := List.length_pos_iff.mpr positive
      omega
    obtain ⟨full,body,_,binding,small,run⟩ :=
      SyncPath.completeForm_bits built joint positive len short one
    obtain ⟨accepted,_,shape⟩ := run _ (PermutationTape.stored [] body data)
    obtain ⟨ready,ok⟩ := PathTape.frame_ok (b:=form.toBlock) (pre:=[]) (by decide) fit
      (by simpa using SyncPath.addressesForm built) binding small accepted
    exact ⟨_,_,ready,ok,shape⟩

variable {snap : Snapshot} {t : Target snap} {r : RefinedProgram snap t.src}

-- Keep the two final tag literals in the filled assignment. The recovered
-- LF term uses the form bit and action sequence from those very cells.
theorem snapshot_forms (front : t.front = .refined r) :
    ∃ b, SyncPath.buildForm r.request.data.ctors.length r.inventory.horizon
        r.request.samples.pairs r.inventory.edges r.inventory.labels 0 = some b ∧
      (∀ v, r.typed.q.evidence v = typed r.inventory (b.choices v) (b.short v)) ∧
      ∀ short : Bool,
        (∃ full cells, Record.prepare t.tape full = some cells ∧
          Record.check t.tape full = true ∧ b.short (Record.values cells) = short) ↔
        ∃ xs, (∀ p ∈ r.request.samples.pairs, Path r.inventory.edges p.1 xs p.2) ∧
          xs ≠ [] ∧ (short = true → xs.length = 1) := by
  obtain ⟨b,built,slots,gates,term⟩ := compile_ok r.built
  obtain ⟨_,carrier,samples⟩ := r.endpoints
  refine ⟨b,by rw [← carrier,← samples]; exact built,term,fun short => ?_⟩
  let data := Compare.publicData (ModuleFrame.frame snap) ++ [ModuleApplications.size snap,1]
  have shape : t.tape = PathTape.framed 256 [] b.toBlock data := by
    rw [t.tagged,front]
    change ModuleTag.tag (r.typed.q.plan (ModuleFrame.frame snap)) _ = _
    rw [PlanTree.Program.plan,slots,gates]
    simp [ModuleTag.tag,PublicExtend.plan,PublicExtend.Op.slot,PathTape.framed,
      data,Compare.publicWords,List.append_assoc]
    rfl
  have fit : ∀ x ∈ [] ++ data, x < 2^256 := by
    have decoded := t.decoded
    rw [shape] at decoded
    intro x mem
    apply TextRecord.decoded_literal decoded
    exact List.mem_append_right _ (List.mem_map_of_mem mem)
  rw [shape,← samples]
  exact synchronized_iff (inv:=r.inventory) built fit short

-- The expanded form is available for every positive path.
theorem snapshot_iff (front : t.front = .refined r) :
    (∃ full, Record.check t.tape full = true) ↔
      ∃ xs, (∀ p ∈ r.request.samples.pairs, Path r.inventory.edges p.1 xs p.2) ∧
        xs ≠ [] := by
  obtain ⟨b,_,_,forms⟩ := snapshot_forms front
  constructor
  · rintro ⟨full,checked⟩
    obtain ⟨cells,binding,range,_⟩ := Record.check_iff.mp checked
    have ready := Record.prepare_iff.mpr ⟨binding,range⟩
    obtain ⟨_,path,ne,_⟩ := (forms _).mp ⟨_,_,ready,checked,rfl⟩
    exact ⟨_,path,ne⟩
  · rintro ⟨xs,path,ne⟩
    obtain ⟨_,_,_,checked,_⟩ := (forms false).mpr ⟨xs,path,ne,by simp⟩
    exact ⟨_,checked⟩

#print axioms snapshot_forms
#print axioms snapshot_iff
end No.ModuleClassPath
