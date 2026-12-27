import LFRelativeSignature
import RawPreflight

/- The size pass consumes one unit per raw node. Reserve additional
   passes before a traversal that can copy the tree. All obligations
   about the original kernel operations live in erased proof fields. -/
namespace No.LFRelative.Meter
set_option autoImplicit false
open Explicit (Raw)
open EventText.CoreReduct (visit visit_ok dimensions expansion expansion_eq)
open Eliminators (instantiate lift aliases expose contract)

abbrev Paid {α : Type} (fuel : Nat) (answer : Option α) :=
  Option {z : α × Nat // z.2 ≤ fuel ∧ answer = some z.1}

-- The caller uses the prepaid traversal for equality, local lifting,
-- shape classification or walking the input spine.
def reserve (t : Raw) (fuel : Nat) : Option {left : Nat // left < fuel} := do
  let ⟨n,hit⟩ ← (visit t fuel).attach
  let work := fuel - n
  if work ≤ n then
    return ⟨n-work,Nat.lt_of_le_of_lt (Nat.sub_le ..) (visit_ok hit).1⟩
  failure

private def arguments : List Raw → Nat → Option Nat
  | [],fuel => some fuel
  | a::as,fuel => (visit a fuel).bind (arguments as)

private theorem arguments_le {as n m} (ok : arguments as n = some m) : m ≤ n := by
  induction as generalizing n with
  | nil => cases ok; exact Nat.le_refl _
  | cons a as ih =>
    obtain ⟨_,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact Nat.le_trans (ih rest) (Nat.le_of_lt (visit_ok hit).1)

-- Measure open substitutions in the original mixed binder space.
-- Besides traversing the body and measuring its arguments, allow
-- three complete argument-list walks per node for the dimension
-- lookup, substitution lookup and default index. Pay for every
-- lifted copy in the output, even if an argument is repeated.
def subst (args : List Raw) (body : Raw) (fuel : Nat) :
    Paid fuel (some (instantiate args 0 body)) := do
  let ⟨n,paid⟩ ← (arguments args fuel).attach
  let ⟨m,read⟩ ← (visit body n).attach
  let scan := 2*(fuel-n) + (n-m)*(2+3*args.length)
  if scan ≤ m then
    let d := expansion args body
    if d.1 ≤ m-scan ∧ d.1 ≤ 32768 ∧ d.2 ≤ 256 then
      return ⟨(instantiate args 0 body,m-scan-d.1),
        Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..)
          (Nat.le_trans (Nat.le_of_lt (visit_ok read).1) (arguments_le paid))),rfl⟩
  failure

theorem subst_ok {args body fuel result left}
    (hit : (subst args body fuel).map Subtype.val = some (result,left)) :
    result = instantiate args 0 body ∧
    (dimensions result).1 ≤ 32768 ∧ (dimensions result).2 ≤ 256 ∧
    left + (dimensions result).1 + (dimensions body).1 ≤ fuel := by
  unfold subst at hit
  obtain ⟨v,ok,out⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨⟨n,paid⟩,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨m,read⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at done
  split at done <;> try contradiction
  split at done <;> try contradiction
  rename_i bounds
  cases done
  cases out
  rw [expansion_eq] at bounds ⊢
  have := arguments_le paid
  have := (visit_ok read).2.1
  exact ⟨rfl,bounds.2.1,bounds.2.2,by omega⟩

private def applyOne (x : Raw) (fuel : Nat) : (f : Raw) → Paid fuel (some (contract f x))
  | .lam b => subst [x] b fuel
  | f => some ⟨(contract f x,fuel),Nat.le_refl _,rfl⟩

-- A full input scan was prepaid by normalizeAt. A beta step may still
-- create a new lambda for a later application, so check every such
-- substitution separately before making any copies.
private def walk (p : Eliminators.Prefix) : (t : Raw) → (fuel : Nat) → Paid fuel (some (aliases p 1 t))
  | .app f x,fuel => do
    let ⟨(head,n),a,left⟩ ← walk p f fuel
    let ⟨(arg,m),b,right⟩ ← walk p x n
    let ⟨(ty,r),c,out⟩ ← applyOne arg m head
    return ⟨(ty,r),Nat.le_trans c (Nat.le_trans b a),by
      rw [aliases,Option.some.inj left,Option.some.inj right]
      exact out⟩
  | .pi q x y,fuel => do
    let ⟨(dom,n),a,left⟩ ← walk p x fuel
    let ⟨(cod,m),b,right⟩ ← walk p y n
    return ⟨(.pi q dom cod,m),Nat.le_trans b a,by
      rw [aliases,Option.some.inj left,Option.some.inj right]⟩
  | .both x y,fuel => do
    let ⟨(l,n),a,left⟩ ← walk p x fuel
    let ⟨(r,m),b,right⟩ ← walk p y n
    return ⟨(.both l r,m),Nat.le_trans b a,by
      rw [aliases,Option.some.inj left,Option.some.inj right]⟩
  | .neg x,fuel => do
    let ⟨(t,n),a,left⟩ ← walk p x fuel
    return ⟨(.neg t,n),a,by rw [aliases,Option.some.inj left]⟩
  | t,fuel => some ⟨(aliases p 1 t,fuel),Nat.le_refl _,rfl⟩

-- Check both before the alias walk and before inspecting its result.
-- In particular, equality on a folded DAG must pay for the full tree.
def normalizeAt (p : Eliminators.Prefix) (t : Raw) (fuel : Nat) : Paid fuel (some (aliases p 1 t)) := do
  let ⟨n,start⟩ ← reserve t fuel
  let ⟨(a,m),le,eq⟩ ← walk p t n
  let ⟨r,final⟩ ← reserve a m
  return ⟨(a,r),Nat.le_trans (Nat.le_of_lt final) (Nat.le_trans le (Nat.le_of_lt start)),eq⟩

def normalize (t : Raw) (fuel : Nat) : Paid fuel (some (aliases primitive 1 t)) :=
  normalizeAt primitive t fuel

open EventText.CoreReduct (visitCost visit_cost)

theorem reserve_cost (t : Raw) (fuel : Nat) :
    visitCost t fuel ≤ fuel ∧ ∀ {r}, reserve t fuel = some r →
      fuel = r.val + 2*(dimensions t).1 ∧
        (dimensions t).1 ≤ 32768 ∧ (dimensions t).2 ≤ 256 := by
  refine ⟨Nat.le_trans (visit_cost ..).1 (Nat.min_le_left ..),?_⟩
  intro r ok
  obtain ⟨⟨n,read⟩,_,done⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at done
  split at done <;> try contradiction
  cases done
  have := visit_ok read
  dsimp only
  omega

-- Cost of the argument scans up to and including the first rejection.
private noncomputable def inspected : List Raw → Nat → Nat
  | [],_ => 0
  | t::ts,n =>
    visitCost t n + match visit t n with
      | none => 0
      | some m => inspected ts m

private theorem balance (ts : List Raw) (n : Nat) :
    inspected ts n ≤ n ∧ ∀ r, arguments ts n = some r →
      inspected ts n + r = n ∧ ts.length ≤ inspected ts n := by
  induction ts generalizing n with
  | nil => simp [inspected,arguments]
  | cons t ts ih =>
    obtain ⟨le,_,exactVisit⟩ := visit_cost t n
    rw [inspected,arguments]
    cases h : visit t n with
    | none => simp; omega
    | some m =>
      have step := visit_ok h
      have cost := exactVisit _ h
      obtain ⟨bound,later⟩ := ih m
      simp only [Option.bind_some,List.length_cons]
      exact ⟨by omega,fun r hit => by have := later r hit; omega⟩

-- Charge scans through the point of refusal, and the exact number of
-- nodes of a permitted copy. A failed preflight never needs the copy.
noncomputable def attempted (as : List Raw) (b : Raw) (n : Nat) :=
  inspected as n + match arguments as n with
  | none => 0
  | some a =>
    visitCost b a + match visit b a with
    | none => 0
    | some k =>
      let scan := 2*(n-a)+(a-k)*(2+3*as.length)
      if scan ≤ k then
        scan + match subst as b n with
        | none => 0
        | some out => (dimensions out.val.1).1
      else 0


private theorem accounted {args : List Raw} {body : Raw} {fuel : Nat} {out}
    (hit : subst args body fuel = some out) : attempted args body fuel + out.val.2 = fuel := by
  have run := hit
  obtain ⟨⟨n,paid⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨m,read⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at done
  split at done <;> try contradiction
  rename_i enough
  split at done <;> try contradiction
  rename_i fits
  cases done
  simp only [attempted,paid,read,if_pos enough,run]
  have used := (balance args fuel).2 _ paid
  have size := visit_ok read
  have scan := (visit_cost body n).2.2 _ read
  rw [expansion_eq] at fits ⊢
  simp only [scan]
  generalize 2 * (fuel - n) + (n - m) * (2 + 3 * args.length) = fee at enough fits ⊢
  have rest : fee + (dimensions (instantiate args 0 body)).1 +
      (m-fee-(dimensions (instantiate args 0 body)).1) = m := by omega
  rw [Nat.add_assoc,Nat.add_assoc (dimensions body).1,rest,
    Nat.add_comm _ m,← size.2.1,used.1]

theorem subst_cost (args : List Raw) (body : Raw) (fuel : Nat) :
    attempted args body fuel ≤ fuel ∧ ∀ out, subst args body fuel = some out →
      attempted args body fuel + out.val.2 = fuel := by
  refine ⟨?_,fun _ => accounted⟩
  cases result : subst args body fuel with
  | some out => exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq (accounted result))
  | none =>
    obtain ⟨bound,success⟩ := balance args fuel
    unfold attempted
    cases paid : arguments args fuel with
    | none => simpa
    | some n =>
      have := success n paid
      have le := (visit_cost body n).1
      cases read : visit body n with
      | none => simp only [read,Nat.add_zero]; omega
      | some m =>
        have good := visit_ok read
        have cost := (visit_cost body n).2.2 _ read
        simp only [read,result,cost,Nat.add_zero]
        split
        · rename_i step
          have le : (dimensions body).1 + (2*(fuel-n)+(n-m)*(2+3*args.length)) ≤ n := by omega
          exact Nat.le_trans (Nat.add_le_add_left le _) (Nat.le_of_eq this.1)
        · rw [Nat.add_zero]; omega

theorem normalizeAt_cost {p t fuel result left}
    (ok : (normalizeAt p t fuel).map Subtype.val = some (result,left)) :
    result = aliases p 1 t ∧
    (dimensions result).1 ≤ 32768 ∧ (dimensions result).2 ≤ 256 ∧
    left + 2*(dimensions result).1 + 2*(dimensions t).1 ≤ fuel := by
  obtain ⟨_,hit,done⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨⟨n,a⟩,first,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨⟨v,m⟩,le,eq⟩,_,rest⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨r,b⟩,last,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  cases done
  have h := (reserve_cost ..).2 first
  have k := (reserve_cost ..).2 last
  dsimp only at h k le
  exact ⟨(Option.some.inj eq).symm,k.2.1,k.2.2,by omega⟩

theorem normalize_cost {t fuel result left}
    (ok : (normalize t fuel).map Subtype.val = some (result,left)) :
    result = aliases primitive 1 t ∧
    (dimensions result).1 ≤ 32768 ∧ (dimensions result).2 ≤ 256 ∧
    left + 2*(dimensions result).1 + 2*(dimensions t).1 ≤ fuel :=
  normalizeAt_cost ok

-- A one-step atom lookup shares the stored body. The initial traversal
-- pays for the lookup and the result is scanned before it is compared.
theorem normalizeAt_atom {p : Eliminators.Prefix} {i b fuel result left}
    (body : p.body i = some b)
    (ok : (normalizeAt p (.atom i) fuel).map Subtype.val = some (result,left)) :
    result = b ∧ fuel = left + 2*(dimensions b).1 + 2 := by
  have same : aliases p 1 (.atom i) = b := by
    simp [aliases,expose,Eliminators.spine,body,Eliminators.apps]
  obtain ⟨_,hit,done⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨⟨n,a⟩,first,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨⟨v,m⟩,le,eq⟩,found,rest⟩ := Option.bind_eq_some_iff.mp more
  rw [walk] at found <;> try (intros; contradiction)
  cases found
  obtain ⟨⟨r,paid⟩,last,out⟩ := Option.bind_eq_some_iff.mp rest
  cases out
  cases done
  have h := (reserve_cost ..).2 first
  have k := (reserve_cost ..).2 last
  dsimp only at h k
  rw [same] at k ⊢
  have one : (dimensions (.atom i)).1 = 1 := rfl
  exact ⟨rfl,by omega⟩

#print axioms normalizeAt_cost
#print axioms normalizeAt_atom
#print axioms reserve_cost
#print axioms subst_cost
#print axioms normalize_cost
#print axioms reserve
#print axioms subst_ok
#print axioms normalize
end No.LFRelative.Meter
