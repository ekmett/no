import MixedAssignmentSound

/- Interpret words against the unfiltered class declarations and the
   original constructor keys. No assumption that the full transition
   table fits or that a caller was supplied is required. -/
namespace No.MixedTransitions
set_option autoImplicit false
open EventText.ModuleSource (Source)
open EventText.ModuleClassAssembly.Grouped (Assembly)
open ModuleClassDeclarations.Grouped (Certificate)
open MixedSource (Request)
open ModuleClassTransitions (fuelPerAction stateTy)
open UnitFlow (Edge)
open Explicit (Raw)
open Index (Proof)

variable {src : Source} {q : Request src} {c : Certificate q.assembly}
    {a : Assembly} {t u : Table q c} {xs : List Nat}

-- Follow the actual selected layout back to the complete source
-- table. A different outcome from full placement needs a public
-- obstruction, independent of the chosen label sequence and graph.
theorem framed_origin {inv : Inventory q c} {reserve}
    (hit : framed q c reserve = some inv) :
    ∃ m, initial q c = some m ∧ inv.original = m.table ∧
      inv.space.blocks.Sublist m.space.blocks ∧
      ((inv.space = m.space ∧ inv.table = m.table) ∨ Filtered m inv.space inv.table) ∧
      (full q c = some inv ∨ Oversized m ∨ ∃ p, budget m = some p ∧
        4096 < minimum m.space.n p.horizon p.lanes m.table.ids.length p.keys + reserve) := by
  obtain ⟨m,start,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨pick,_,done⟩ := Option.bind_eq_some_iff.mp rest
  iterate 4 obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp done
  dsimp only at done
  split at done <;> try contradiction
  cases done
  refine ⟨m,start,rfl,pick.ordered,?_,?_⟩
  · rcases pick.cause with ⟨same,_⟩ | trimmed
    · exact .inl ⟨congrArg Layout.space same,congrArg Layout.table same⟩
    exact .inr trimmed
  · by_cases same : framed q c reserve = full q c
    · exact .inl (same.symm.trans hit)
    exact .inr (barrier start same)

#print axioms framed_origin

def Table.run (t : Table q c) (fuel : Nat) (arg : Raw) (xs : List Nat) :=
  xs.foldlM (fun x j => ClassEvaluation.reduce (Env q) fuel (.app (t.get j).raw x)) arg

def Table.Word (t : Table q c) (fuel : Nat) (xs : List Nat) :=
  xs ≠ [] ∧ SortTrim.Path t.ids t.dom t.cod q.input.atom xs q.output.atom ∧
    ∀ p ∈ q.keys.pairs, t.run fuel (.atom p.1) xs = some (.atom p.2)

-- Pure sort trimming preserves each word at every common allowance.
-- The label lookup remains the same even inside a forwarding helper.
theorem Restriction.word_iff (h : Restriction t u) (fuel : Nat) (xs : List Nat) :
    u.Word fuel xs ↔ t.Word fuel xs := by
  unfold Table.Word
  rw [h.path]
  simp only [Table.run,h.get]

theorem Space.unique (s : Space a) {i j} (hi : i < s.n) (hj : j < s.n)
    (eq : s.state i = s.state j) : i = j := by
  apply List.getElem?_inj (xs:=s.cells.toList.map Prod.snd) (by simpa [Space.n] using hi) s.names
  change i < s.cells.size at hi
  change j < s.cells.size at hj
  simpa [Space.state,Space.key,Space.atKey,hi,hj] using eq

namespace Inventory
variable (inv : Inventory q c)

def fuel := fuelPerAction (max inv.edges.length (inv.points.length * inv.horizon))

-- Every constructor of each surviving domain is evaluated. In
-- particular an absent transition cannot be treated as an identity.
theorem edge {i j} (inside : i < inv.space.n) (member : j ∈ inv.table.ids)
    (matchSort : inv.space.sortOf i = inv.table.dom j) :
    ∃ e ∈ inv.edges, e.src = i ∧ e.label = j := by
  have source : (inv.space.atKey i,i) ∈ inv.space.cells.toList.zipIdx := by
    change i < inv.space.cells.size at inside
    apply List.mem_zipIdx_iff_getElem?.mpr
    simp [Space.atKey,inside]
  have pair : (i,j) ∈ required inv.space inv.table := by
    unfold required
    refine List.mem_flatMap.mpr ⟨j,member,?_⟩
    dsimp only
    rw [sources,Grouped.lookup]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨source,beq_iff_eq.mpr matchSort⟩,rfl⟩
  rw [← inv.keys] at pair
  simpa only [List.mem_map,Prod.mk.injEq] using pair

-- Use the charged allowance of the selected inventory. No evaluation
-- of deleted labels is needed to establish this bidirectional result.
theorem path_iff {i k} (left : i < inv.space.n) (right : k < inv.space.n) :
    PathTape.Path inv.edges i xs k ↔
      SortTrim.Path inv.table.ids inv.table.dom inv.table.cod
        (inv.space.sortOf i) xs (inv.space.sortOf k) ∧
      inv.table.run inv.fuel (inv.space.state i) xs = some (inv.space.state k) := by
  induction xs generalizing i with
  | nil =>
    constructor
    · intro path
      cases path
      exact ⟨rfl,rfl⟩
    · rintro ⟨_,eq⟩
      change some (inv.space.state i) = some (inv.space.state k) at eq
      cases inv.space.unique left right (Option.some.inj eq)
      exact .nil
  | cons j js ih =>
    constructor
    · intro path
      cases path with
      | @cons e _ _ member tail =>
        obtain ⟨_,inside,dom,cod⟩ := inv.sorted _ member
        obtain ⟨typed,steps⟩ := (ih inside).mp tail
        rw [cod] at typed
        refine ⟨⟨inv.label member,dom,typed⟩,?_⟩
        rw [Table.run,List.foldlM_cons]
        exact Option.bind_eq_some_iff.mpr ⟨_,inv.computed _ member,steps⟩
    · rintro ⟨⟨active,same,next⟩,run⟩
      obtain ⟨e,member,rfl,rfl⟩ := inv.edge left active same
      obtain ⟨_,inside,_,cod⟩ := inv.sorted _ member
      unfold Table.run at run
      rw [List.foldlM_cons] at run
      obtain ⟨v,hit,rest⟩ := Option.bind_eq_some_iff.mp run
      have eq : v = inv.space.state e.dst := Option.some.inj (hit.symm.trans (inv.computed e member))
      subst v
      exact .cons member ((ih inside).mpr ⟨cod.symm ▸ next,rest⟩)

theorem original_iff (xs : List Nat) :
    inv.Reaches xs ↔ inv.original.Word inv.fuel xs := by
  rw [← inv.kept.word_iff]
  constructor
  · rintro ⟨ne,paths⟩
    obtain ⟨p,hit⟩ := List.exists_mem_of_ne_nil _ inv.nonempty
    obtain ⟨left,right,start,stop⟩ := inv.endpoints p hit
    have sorts := ((inv.path_iff left right).mp (paths p hit)).1
    rw [start,stop] at sorts
    refine ⟨ne,sorts,?_⟩
    intro xy seen
    rw [← inv.mapped] at seen
    obtain ⟨point,member,rfl⟩ := List.mem_map.mp seen
    obtain ⟨l,r,_⟩ := inv.endpoints point member
    exact ((inv.path_iff l r).mp (paths point member)).2
  · rintro ⟨ne,sorts,steps⟩
    refine ⟨ne,?_⟩
    intro p member
    obtain ⟨left,right,start,stop⟩ := inv.endpoints p member
    refine (inv.path_iff left right).mpr ⟨by rw [start,stop]; exact sorts,?_⟩
    exact steps (inv.space.rawPair p) (by rw [← inv.mapped]; exact List.mem_map_of_mem member)

#print axioms path_iff
#print axioms original_iff

private theorem body (t : Proof) :
    MixedPath.body inv t xs = xs.foldl (fun e j =>
      let l := inv.original.get j
      Proof.app .one (stateTy l.dom) l.opened e) t := by
  induction xs generalizing t with
  | nil => rfl
  | cons j js ih => rw [MixedPath.body,List.foldl_cons,ih,inv.kept.get]

end Inventory

def Table.caller (t : Table q c) (xs : List Nat) (short : Bool) : Proof :=
  match short,xs with
      | true,[j] => (t.get j).closed
      | _,_ => Proof.lam .one (xs.foldl (fun e j =>
          let l := t.get j
          Proof.app .one (stateTy l.dom) l.opened e) (.localVar 0))

namespace Inventory
variable (inv : Inventory q c)
-- Recover the unfiltered caller from the label sequence, keeping
-- erased arguments, dictionary order, grades and bare syntax exact.
theorem original_caller (xs : List Nat) (short : Bool) :
    MixedPath.typed inv xs short = inv.original.caller xs short := by
  unfold MixedPath.typed Table.caller
  split <;> simp only [inv.kept.get,body]

theorem original_search {result : Shortest.Result} (hit : inv.search = some result) :
    PartialProduct.Correct (inv.original.Word inv.fuel) result ∧
      PartialProduct.probes inv.problem result ≤ 16384 := by
  rw [show inv.original.Word inv.fuel = inv.Reaches by
    funext xs; exact propext (inv.original_iff xs).symm]
  exact inv.checked hit

#print axioms Restriction.word_iff
#print axioms edge
#print axioms original_caller
#print axioms original_search
end Inventory
end No.MixedTransitions

namespace No.MixedAssignment
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target MixedProgram)
variable {snap : Snapshot} {t : Target snap} {m : MixedProgram snap t.src}
    {xs words : List Nat} {short : Bool}

-- Even after an exact-size adjustment, the head checks and word
-- semantics concern the complete label table of this source.
theorem original_table {src} (m : MixedProgram snap src) :
    ∃ layout, MixedTransitions.initial m.request m.certificate = some layout ∧
      m.inventory.original = layout.table ∧ MixedHead.Prepared layout.table := by
  obtain ⟨old,hit,cause⟩ := MixedTransitions.placed_origin m.inventoried
  obtain ⟨layout,loaded,eq,_⟩ := MixedTransitions.framed_origin hit
  have same : m.inventory.original = layout.table := by
    rcases cause with rfl|⟨_,_,retained,_⟩
    · exact eq
    exact retained.trans eq
  exact ⟨layout,loaded,same,same ▸ m.originalHeads⟩

#print axioms original_table

-- Every valid original word inside the plan horizon still has
-- exactly its requested form and inverse, including a bare call.
theorem original_exact (front : t.front = .mixed m)
    (bound : xs.length ≤ m.inventory.horizon) (form : short = true → xs.length = 1) :
    m.inventory.original.Word m.inventory.fuel xs ↔ ∃ ws, Exact t m xs short ws := by
  rw [← m.inventory.original_iff]
  constructor
  · intro valid
    exact complete front valid bound short form
  · rintro ⟨_,ok⟩
    exact ok.path

theorem Exact.original (ok : Exact t m xs short words) :
    let caller := m.inventory.original.caller xs short
    m.program.tree.inputs caller = some words ∧
      GoldModules.MixedEvidence m.request m.certificate m.inventory caller
        (ModuleClassPath.erase 0 caller) := by
  dsimp only
  rw [← m.inventory.original_caller,MixedPath.typed_erased ok.path.2]
  exact ⟨ok.input,ok.evidence⟩

-- Neither the impossibility statement nor the shortest-word
-- comparison is restricted to programs within the plan horizon.
theorem original_none (front : t.front = .mixed m) :
    solve m = none ↔ ¬∃ js, m.inventory.original.Word m.inventory.fuel js := by
  simp only [none_iff front,← m.inventory.original_iff]

theorem original_shortest (front : t.front = .mixed m) (hit : solve m = some words) :
    ∃ js, Exact t m js (js.length == 1) words ∧
      ∀ ys, m.inventory.original.Word m.inventory.fuel ys → js.length ≤ ys.length := by
  simpa only [← m.inventory.original_iff] using solved front hit

#print axioms original_exact
#print axioms Exact.original
#print axioms original_none
#print axioms original_shortest
end No.MixedAssignment
