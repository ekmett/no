import ConflictRanks
import InverseDiscovery

/- A multiplier that could not yet give an inverse can still nominate
   a rank for a conflict check. Nomination alone never removes a rank.
   The retry uses the original arithmetic and a fresh divisor cache. -/
namespace No.ConflictRanks
open DirectedBounds.InverseQueue (Input Report profile discover)
open QuadraticMinimum (positions zeroPositions)
open ZeroProbe (Snapshot Satisfies)

abbrev Ranks := List (Nat × Nat)

def proposal (axes : Table) (fields : DirectedBounds.Divisor.Fields) (id : Nat) : Ranks × Nat :=
  match fields id with
  | some (some owner,f) =>
    match axes[owner]? with
    | some runs =>
      ((zeroPositions f runs).map (owner,·),
        1 + profile f runs + (positions f runs).length)
    | none => ([],1)
  | _ => ([],1)

variable {axes : Table} {fields : DirectedBounds.Divisor.Fields}
  {pending : Ranks} {waiting : List Nat} {n work : Nat}

theorem proposed {id i h} (hit : (i,h) ∈ (proposal axes fields id).1) :
    ∃ f rs x, fields id = some (some i,f) ∧ axes[i]? = some rs ∧
      RankedRuns.select rs h = some x ∧ f.read x = 0 := by
  unfold proposal at hit
  split at hit <;> try contradiction
  next root f read =>
    split at hit <;> try contradiction
    next runs cover =>
      obtain ⟨k,member,eq⟩ := List.mem_map.mp hit
      cases eq
      obtain ⟨_,x,rank,zero⟩ := QuadraticMinimum.zeroPositions_iff.mp member
      exact ⟨_,_,_,read,cover,rank,zero⟩

theorem few (normal : Normalized axes) (fields id) :
    (proposal axes fields id).1.length ≤ 2 := by
  unfold proposal
  split
  · next root f _ =>
    split
    · next rs read =>
      simpa using QuadraticMinimum.zeroPositions_length (normal _ _ read) f
    · simp
  · simp

-- Charge the original physical id first. Exhausting the remaining
-- work never publishes the requests already collected for a prefix.
def gather (axes : Table) (fields : DirectedBounds.Divisor.Fields) :
    List Nat → Ranks → Nat → Ranks × Nat
  | [],qs,n => (qs,n)
  | i::rest,qs,n =>
    if n ≤ 1 then ([],0) else
    let offer := proposal axes fields i
    if n < offer.2 then ([],0) else gather axes fields rest (offer.1 ++ qs) (n-offer.2)

theorem gathered (axes fields waiting pending work) :
    (gather axes fields waiting pending work).2 =
      work - (waiting.map fun i => (proposal axes fields i).2).sum := by
  induction waiting generalizing work pending with
  | nil => simp [gather]
  | cons i rest ih =>
    have positive : 0 < (proposal axes fields i).2 := by
      unfold proposal
      split
      · split <;> simp <;> omega
      · simp
    rw [gather,List.map_cons,List.sum_cons]
    split
    · omega
    simp only
    split
    · omega
    · rw [ih]; simp [Nat.sub_sub]

def revisit (axes : Table) (fields : DirectedBounds.Divisor.Fields)
    (seeds : Ranks) (waiting : List Nat) (n : Nat) :=
  gather axes fields (Std.TreeSet.ofList waiting).toList seeds (n - axes.size)

def retry (s : Snapshot) (axes : Table) (fields : DirectedBounds.Divisor.Fields)
    (seeds : Ranks) (waiting : List Nat) (work : Nat) :=
  if seeds.isEmpty then (Decision.unresolved,work) else
  let (requests,left) := revisit axes fields seeds waiting work
  probe s axes requests left

theorem retry_ok (s : Snapshot) (normal : Normalized axes) :
    Safe s axes (retry s axes fields pending waiting work).1 := by
  simp only [retry]
  split
  · trivial
  · exact probed s normal _ _

-- Keep each pivot address unchanged. Recompute the signed extrema
-- on the surviving runs before any rerun can authorize an inverse.
def refresh (p : Input) (fresh : Table) : Input :=
  {p with runs := fun i => fresh[i]?.getD []}

theorem refreshed {s : Snapshot} {fresh left} {p : Input} {r : Report}
    (normal : Normalized axes)
    (change : retry s axes fields pending waiting work = (.changed fresh,left))
    (funded : n ≤ left)
    (ok : discover (refresh p fresh) n = some r) :
    (∀ v, Satisfies s v → (Within fresh v ↔ Within axes v)) ∧
    DirectedBounds.InverseQueue.Sound (refresh p fresh) r.state.memo ∧
    DirectedBounds.InverseQueue.take r.state.queue = none ∧
    r.events.length + r.state.work ≤ left := by
  have safe := retry_ok (fields:=fields) (pending:=pending) (waiting:=waiting)
    (work:=work) s normal
  rw [change] at safe
  have valid : ∀ i, RankedRuns.Normal ((refresh p fresh).runs i) := by
    intro i
    cases read : fresh[i]? with
    | some rs => simpa [refresh,read] using safe.1 i rs read
    | none => simp [refresh,read,RankedRuns.Normal]
  have issued := DirectedBounds.InverseQueue.discovered valid ok
  have debit := issued.2.2.2.cost
  exact ⟨safe.2,issued.2.2.1,issued.1,by omega⟩

#print axioms proposed
#print axioms few
#print axioms gathered
#print axioms retry_ok
#print axioms refreshed
end No.ConflictRanks
