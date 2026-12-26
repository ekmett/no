import RoutingImage
import ApplicationReadBounds

/- A local or global occurrence has one actual grade. Translate its
   index to the dense rank used by that read, then place its words. -/
namespace No.Routing
set_option autoImplicit false
open Core Footprint
open Applications (LocalBounds mask_fits)
variable {Γ : Scope} {a : Ty} {lin : Bool} {on i n j : Nat}
    {e : Option Evidence} {u : Usage.Counts}

def rankAt (Γ : Scope) (lin : Bool) (j : Nat) :=
  ((Γ.take j).filter fun entry => entry.2 == lin).length

theorem rank_at (slot : Γ[j]? = some (a,lin)) :
    rankAt Γ lin j ∈ available Γ lin a ∧ restore lin Γ (rankAt Γ lin j) = j := by
  rw [available,Permutation.mem_positions]
  induction Γ generalizing j with
  | nil => simp at slot
  | cons head Γ ih =>
    obtain ⟨b,q⟩ := head
    cases j with
    | zero =>
      simp at slot
      obtain ⟨rfl,rfl⟩ := slot
      simp [rankAt,members,restore]
    | succ j =>
      obtain ⟨found,atJ⟩ := ih (j:=j) slot
      by_cases eq : q = lin
      · have step : rankAt ((b,q)::Γ) lin (j+1) = rankAt Γ lin j + 1 := by
          simp [rankAt,eq]
        rw [step]; simp [eq,members,restore,found,atJ]
      have step : rankAt ((b,q)::Γ) lin (j+1) = rankAt Γ lin j := by simp [rankAt,eq]
      simp [step,members,restore,eq,found,atJ]

private theorem linear_flow (slot : Γ[j]? = some (a,true)) :
    Quantitative.flow (grades Γ) a (.var j) = .read (rankAt Γ true j) := by
  obtain ⟨mem,rank⟩ := rank_at slot
  obtain ⟨_,value,dense⟩ := restore_hit (Permutation.mem_positions.mp mem)
  rw [rank] at value dense
  simp [Quantitative.flow,Quantitative.lookup,value,grade,dense rfl]

private theorem linear (size : (members true Γ).length ≤ 256)
    (small : n ≤ 256) (fit : ReadMask.bits (Permutation.mask (available Γ true a)) ≤ n)
    (use : Request (Γ:=Γ) (a:=a) (.read true) on e u) :
    Produces n on i (Routing.read (n-1) Γ a true on i) e u := by
  let mask := Permutation.mask (available Γ true a)
  let q := ReadMask.lookup mask on i
  have paid {rank : Option Nat} (off : rank = none → on ≠ 1)
      (valid : ∀ j, rank = some j → mask.testBit j = true) :=
    ReadMask.lookup_complete (i:=i) (d:=n-1) (mask_fits size a) (by omega)
      (by omega) off valid
  cases use with
  | off h =>
    obtain ⟨cells,bound,range,valid⟩ := paid (rank:=none) (fun _ => h) (by simp)
    refine ⟨⟨q.inputs (n-1) none,0,0⟩,rfl,⟨UseCount.bits_zero,UseCount.pop_zero,
      Nat.two_pow_pos _⟩,cells,bound,range,?_⟩
    intro v pins stored live
    obtain ⟨accept,w⟩ := valid v pins.unit (fun h => pins.power (by omega)) live stored
    exact ⟨accept,w,live,fun _ eq => nomatch eq⟩
  | live mem usage =>
    cases mem with
    | @read _ _ _ j slot =>
      let k := rankAt Γ true j
      obtain ⟨atK,restoreK⟩ := rank_at slot
      have bit : mask.testBit k = true := (Permutation.lookup _ _).mpr atK
      obtain ⟨cells,bound,range,valid⟩ := paid (rank:=some k) (by simp)
        (fun _ eq => Option.some.inj eq ▸ bit)
      rw [linear_flow slot] at usage
      cases usage
      refine ⟨⟨q.inputs (n-1) (some k),2^k,1⟩,?_,
        ⟨UseCount.bits_pow k,UseCount.pop_pow k,Nat.pow_lt_pow_right (by decide)
          (Nat.lt_of_lt_of_le (Permutation.positions_subset atK) size)⟩,
        cells,bound,range,?_⟩
      · simp [Routing.read,access,Option.mapM,slot,guard,q,k,mask,rankAt]
      intro v pins stored live
      obtain ⟨accept,w⟩ := valid v pins.unit (fun h => pins.power (by omega)) live stored
      refine ⟨accept,w,live,?_⟩
      intro z eq; cases eq
      change Evidence.var (restore true Γ (v q.weight).log2) = _
      change v q.weight = 2^k at w
      rw [w,Nat.log2_two_pow,restoreK]

private theorem reusable (size : (available Γ false a).length ≤ 2^256)
    (use : Request (Γ:=Γ) (a:=a) (.read false) on e u) :
    Produces n on i (Routing.read (n-1) Γ a false on i) e u := by
  let positions := available Γ false a
  let q := ChoiceTape.lookup positions on i
  have paid {rank : Option Nat} (off : rank = none → on ≠ 1)
      (valid : ∀ j, rank = some j → j ∈ positions) :=
    ChoiceTape.lookup_complete (i:=i) (Permutation.positions_nodup _ _) size
      off valid
  cases use with
  | off h =>
    obtain ⟨ws,cells,hit,bound,range,valid⟩ := paid (rank:=none) (fun _ => h) (by simp)
    refine ⟨⟨ws,0,0⟩,?_,⟨UseCount.bits_zero,UseCount.pop_zero,Nat.two_pow_pos _⟩,
      cells,bound,range,?_⟩
    · change (ChoiceTape.lookup (available Γ false a) on i).inputs none = some ws at hit
      simp [Routing.read,access,Option.mapM,hit]
    intro v pins stored live
    exact ⟨(valid v pins.lo pins.unit live stored).1,pins.lo,pins.lo,fun _ eq => nomatch eq⟩
  | live mem usage =>
    cases mem with
    | @read _ _ _ j slot =>
      let k := rankAt Γ false j
      obtain ⟨atK,restoreK⟩ := rank_at slot
      obtain ⟨ws,cells,hit,bound,range,valid⟩ := paid (rank:=some k) (by simp)
        (fun _ eq => Option.some.inj eq ▸ atK)
      simp [Quantitative.flow,Quantitative.lookup,grades,slot,grade] at usage
      cases usage
      refine ⟨⟨ws,0,0⟩,?_,⟨UseCount.bits_zero,UseCount.pop_zero,Nat.two_pow_pos _⟩,
        cells,bound,range,?_⟩
      · change q.inputs (some k) = some ws at hit
        simp [q,positions,k,rankAt] at hit
        simp [Routing.read,access,Option.mapM,slot,guard,hit]
      intro v pins stored live
      obtain ⟨accept,pick⟩ := valid v pins.lo pins.unit live stored
      refine ⟨accept,pins.lo,pins.lo,?_⟩
      intro z eq; cases eq
      change Evidence.var (restore false Γ (q.pick v)) = _
      rw [show q.pick v = k from pick _ rfl,restoreK]

theorem read_produces (bounds : LocalBounds (Γ:=Γ) (a:=a) (.read lin))
    (small : n ≤ 256) (width : (Rule.read (Γ:=Γ) (a:=a) lin).bits ≤ n)
    (use : Request (Γ:=Γ) (a:=a) (.read lin) on e u) :
    Produces n on i (Routing.read (n-1) Γ a lin on i) e u := by
  rw [LocalBounds,Applications.ScopeBounds] at bounds
  cases lin
  · exact reusable (bounds.2 rfl) use
  exact linear bounds.1 small width use

#print axioms read_produces
end No.Routing
