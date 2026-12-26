import ModuleClassReachability
import Shortest
import ProductGeometry

/- Find a shortest nonempty word for a checked inventory. Every label
   acts on all coordinates, including when an input is repeated. -/
namespace No.ModuleClassSearch
set_option autoImplicit false
open EventText.ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)
open ModuleClassTransitions (Inventory)
open ModuleClassPath (Paths)
open ProductGeometry (Geometry)
open ObservationHorizon (next tight)
open PathTape (Path)
open Shortest (Graph Result)
open UnitFlow (Edge)

variable {a : Assembly} {c : Certificate a.probe} {inv : Inventory a c}
    {g : Geometry} {js ys : List Nat}

-- Build one index before traversing the frontier. On a miss retain
-- the input, as in the reference lookup. Every reachable call hits.
private def index (inv : Inventory a c) :=
  Std.HashMap.ofList (inv.edges.map fun e => ((e.src,e.label),e.dst))

private def fastStep (table : Std.HashMap (Nat × Nat) Nat) (i j : Nat) :=
  table[(i,j)]?.getD i

def graph (inv : Inventory a c) (g : Geometry) : Graph (List Nat) :=
  let table := index inv
  ⟨inv.labels,ProductGeometry.update (fastStep table),g.valid,g.start,g.target⟩

def search (inv : Inventory a c) : Result :=
  match ProductGeometry.build inv.d.ctors.length inv.samples.pairs with
  | none => ⟨none,0⟩
  | some g => Shortest.search (graph inv g) inv.horizon

private theorem indexed (inv : Inventory a c) : fastStep (index inv) = next inv.edges := by
  funext i j
  unfold fastStep index next
  cases found : inv.edges.find? (fun e => e.src == i && e.label == j) with
  | some e =>
    have member := List.mem_of_find?_eq_some found
    have key := List.find?_some found
    obtain ⟨src,label⟩ := Bool.and_eq_true_iff.mp key
    obtain rfl := beq_iff_eq.mp src
    obtain rfl := beq_iff_eq.mp label
    have hit : (index inv)[(e.src,e.label)]? = some e.dst := by
      apply Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true (e.src,e.label)) _
        (List.mem_map_of_mem (f:=fun u : Edge => ((u.src,u.label),u.dst)) member)
      simpa only [List.Nodup,List.pairwise_map,beq_eq_false_iff_ne] using inv.distinct
    change (index inv)[(e.src,e.label)]?.getD e.src = e.dst
    rw [hit]
    rfl
  | none =>
    have miss : (index inv)[(i,j)]? = none := by
      apply Std.HashMap.getElem?_ofList_of_contains_eq_false
      apply Bool.eq_false_iff.mpr
      intro present
      obtain ⟨e,mem,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp present)
      obtain ⟨edge,h,rfl⟩ := List.mem_map.mp mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact (List.find?_eq_none.mp found edge h) (by simp)
    change (index inv)[(i,j)]?.getD i = i
    rw [miss]
    rfl

private theorem inputs (inv : Inventory a c) :
    ∀ p ∈ inv.samples.pairs, p.1 < inv.d.ctors.length :=
  fun p h => (inv.limits p h).1

private theorem closed (labels : js ⊆ inv.labels) :
    ∀ i, i < inv.d.ctors.length → ∀ j ∈ js, next inv.edges i j < inv.d.ctors.length := by
  intro i hi j hj
  obtain ⟨e,hit,rfl,rfl⟩ := inv.total hi (labels hj)
  have reach : Path inv.edges e.src [e.label] e.dst := .cons hit .nil
  have eq : next inv.edges e.src e.label = e.dst :=
    ObservationHorizon.run_eq (fun _ _ => inv.deterministic) reach
  rw [eq]
  exact (inv.bounds e hit).2

private theorem from_paths (paths : Paths inv js) :
    js ⊆ inv.labels ∧ ∀ p ∈ inv.samples.pairs, js.foldl (next inv.edges) p.1 = p.2 := by
  obtain ⟨p,hit⟩ := List.exists_mem_of_ne_nil _ inv.nonempty
  exact ⟨ModuleClassPath.labels_used (inv:=inv) (paths p hit),fun t h =>
    ObservationHorizon.run_eq (fun _ _ => inv.deterministic) (paths t h)⟩

private theorem to_paths (labels : js ⊆ inv.labels)
    (hit : ∀ p ∈ inv.samples.pairs, js.foldl (next inv.edges) p.1 = p.2) : Paths inv js := by
  intro p h
  rw [← hit _ h]
  exact ObservationHorizon.path_of_run (fun _ _ => inv.deterministic)
    (fun e he => (inv.bounds e he).2) (fun _ hi _ hj => inv.total hi (labels hj)) (inputs inv p h)

theorem accepts_iff
    (built : ProductGeometry.build inv.d.ctors.length inv.samples.pairs = some g) :
    (graph inv g).Accepts js ↔ js ≠ [] ∧ Paths inv js := by
  simp only [Graph.Accepts,graph,indexed,ProductGeometry.agrees built (inputs inv)]
  exact and_congr_right fun _ => ⟨fun h => to_paths h.1 h.2,from_paths⟩

theorem viable (built : ProductGeometry.build inv.d.ctors.length inv.samples.pairs = some g) :
    (graph inv g).Viable := by
  intro xs ys hit
  simp only [Graph.Accepts,graph,indexed] at hit ⊢
  have labels : xs ⊆ inv.labels := fun _ mem => hit.2.1 (List.mem_append_left _ mem)
  exact ProductGeometry.viable built (inputs inv) (closed labels) hit.2.2

theorem sound (hit : (search inv).word = some js) :
    Paths inv js ∧ js ≠ [] ∧ js.length ≤ inv.horizon := by
  unfold search at hit
  split at hit
  · contradiction
  rename_i g built
  obtain ⟨accepted,len⟩ := Shortest.sound hit
  obtain ⟨ne,paths⟩ := (accepts_iff built).mp accepted
  exact ⟨paths,ne,len⟩

theorem optimal (hit : (search inv).word = some js)
    (other : Paths inv ys) (ne : ys ≠ []) : js.length ≤ ys.length := by
  unfold search at hit
  split at hit
  · contradiction
  rename_i g built
  exact Shortest.optimal (viable built) hit ((accepts_iff built).mpr ⟨ne,other⟩)

theorem complete (paths : Paths inv js) (ne : js ≠ []) : (search inv).word ≠ none := by
  unfold search
  split
  · rename_i no
    exact False.elim (ProductGeometry.conflict no (from_paths paths).2)
  rename_i g built
  obtain ⟨ys,_,positive,len,_,same⟩ := ModuleClassPath.shorten (inv:=inv) ne paths
  exact Shortest.complete (viable built) ((accepts_iff built).mpr ⟨positive,same⟩) len

theorem none_iff : (search inv).word = none ↔ ¬∃ js, Paths inv js ∧ js ≠ [] := by
  constructor
  · rintro no ⟨js,paths,positive⟩
    exact complete paths positive no
  · intro no
    cases hit : (search inv).word with
    | none => rfl
    | some js =>
      obtain ⟨paths,ne,_⟩ := sound hit
      exact False.elim (no ⟨js,paths,ne⟩)

-- One expansion tries every public label. Each candidate performs
-- exactly one indexed transition per coordinate. The finite bound
-- counts probes, independent of the hash table's collision pattern.
def candidates (inv : Inventory a c) := (search inv).expanded * inv.labels.length

def lookups (inv : Inventory a c) :=
  match ProductGeometry.build inv.d.ctors.length inv.samples.pairs with
  | none => 0
  | some g => candidates inv * g.start.length

theorem move_width (inv : Inventory a c) (g : Geometry) (xs js : List Nat) :
    (js.foldl (graph inv g).move xs).length = xs.length := by
  induction js generalizing xs with
  | nil => rfl
  | cons j js ih => rw [List.foldl_cons,ih]; exact List.length_map ..

theorem expanded (inv : Inventory a c) :
    (search inv).expanded ≤ tight inv.d.ctors.length inv.samples.pairs + 1 := by
  unfold search
  split
  · exact Nat.zero_le _
  rename_i g built
  obtain ⟨pool,len,inside⟩ := ProductGeometry.finite built (inputs inv)
  rw [← len]
  exact Shortest.work (g:=graph inv g) inside inv.horizon

theorem work (inv : Inventory a c) :
    candidates inv ≤ (inv.horizon+1) * inv.labels.length ∧
    lookups inv ≤ (inv.horizon+1) * inv.edges.length := by
  have actions := Nat.mul_le_mul_right inv.labels.length
    (Nat.le_trans (expanded inv) (Nat.add_le_add_right inv.tight_le 1))
  refine ⟨actions,?_⟩
  unfold lookups
  split
  · exact Nat.zero_le _
  rename_i g built
  rw [inv.edge_count,Nat.mul_comm inv.d.ctors.length,← Nat.mul_assoc]
  exact Nat.mul_le_mul actions (ProductGeometry.width built)

-- Every admitted synchronized tape reserves at least one cell per
-- (layer, edge) pair. A single distinct input uses the original tape
-- with horizon equal to the number of constructors.
theorem capacity {f : PathTape.FormBlock}
    (built : SyncPath.buildForm inv.d.ctors.length inv.horizon inv.samples.pairs
      inv.edges inv.labels 0 = some f) : inv.horizon * inv.edges.length ≤ 4096 := by
  rcases SyncPath.built built with ⟨_,_,same,_⟩ | ⟨many,fit,_⟩
  · rw [same,inv.edge_count]
    have := inv.size
    omega
  · unfold SyncPath.capacity at fit
    rw [Nat.mul_add,Nat.mul_add] at fit
    have large := Nat.mul_le_mul_right (inv.horizon * inv.edges.length) many
    omega

theorem admitted {f : PathTape.FormBlock}
    (built : SyncPath.buildForm inv.d.ctors.length inv.horizon inv.samples.pairs
      inv.edges inv.labels 0 = some f) :
    candidates inv ≤ 8192 ∧ lookups inv ≤ 8192 := by
  obtain ⟨acts,reads⟩ := work inv
  have cap := capacity (inv:=inv) built
  have mul := Nat.mul_le_mul_right inv.edges.length inv.positive
  have labels : inv.labels.length ≤ inv.edges.length := by
    rw [inv.edge_count]
    exact Nat.le_mul_of_pos_left _ inv.states
  have total : (inv.horizon + 1) * inv.edges.length ≤ 8192 := by
    rw [Nat.add_mul]
    omega
  exact ⟨Nat.le_trans acts (Nat.le_trans (Nat.mul_le_mul_left _ labels) total),Nat.le_trans reads total⟩

theorem compiled_work {snap src} (r : ModuleApplications.RefinedProgram snap src) :
    r.inventory.edges.length ≤ 4096 ∧ (search r.inventory).expanded ≤ 4097 ∧
      candidates r.inventory ≤ 8192 ∧ lookups r.inventory ≤ 8192 := by
  obtain ⟨_,built,_⟩ := ModuleClassPath.compile_ok r.built
  have steps : r.inventory.horizon ≤ 4096 := r.inventory.capped
  have count := Nat.le_trans r.inventory.tight_le steps
  exact ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ r.inventory.positive) (capacity built),
    Nat.le_trans (expanded _) (Nat.add_le_add_right count 1),admitted built⟩

#print axioms indexed
#print axioms accepts_iff
#print axioms viable
#print axioms sound
#print axioms optimal
#print axioms complete
#print axioms none_iff
#print axioms move_width
#print axioms expanded
#print axioms work
#print axioms capacity
#print axioms admitted
#print axioms compiled_work

end No.ModuleClassSearch
