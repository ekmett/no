import PointReplay

/- Charge a grouped retry after the first attempt has already spent
   its own work. Preserve the observed order of local audits and the
   common limit on point checks. Earlier work is never refunded. -/
namespace No.DirectedBounds.TrialLedger
open PointReplay (Plan)

def price (p : Plan) := RankedRuns.size p.source.runs * p.cost

def total (ps : List Plan) := (ps.map price).sum

@[simp] theorem cons_total (q ps) : total (q :: ps) = price q + total ps := by simp [total]

private def each : List Plan → Nat → Bool × Nat
  | [], work => (true,work)
  | p::ps, work =>
    let result := PointReplay.run p (price p) work
    if result.1 then each ps result.2 else result

-- A successful audit unblocks the next one with its actual balance.
-- A rejected audit is final even if a later group would be cheap.
inductive Paid : List Plan → Nat → Nat → Prop where
  | nil (n) : Paid [] n n
  | cons {p ps n m k} : PointReplay.run p (price p) n = (true,m) →
      Paid ps m k → Paid (p::ps) n k

variable {ps : List Plan} {work left cap : Nat}

theorem Paid.checked (steps : Paid ps work left) :
    work = total ps + left ∧
    ∀ p ∈ ps, ∀ x ∈ RankedRuns.values p.source.runs, ∃ w, PointReplay.Compatible p x w := by
  induction steps with
  | nil => simp [total]
  | cons done _ ih =>
    have cert := PointReplay.checked done
    refine ⟨by rw [cons_total,Nat.add_assoc,←ih.1]; exact cert.spent,?_⟩
    exact List.forall_mem_cons.mpr ⟨cert.complete,ih.2⟩

private theorem paid (ok : each ps work = (true,left)) : Paid ps work left := by
  induction ps generalizing work with
  | nil => cases ok; exact .nil _
  | cons p ps ih =>
    cases hit : PointReplay.run p (price p) work with
    | mk b n =>
      cases b <;> simp [each,hit] at ok
      exact .cons hit (ih ok)

-- A stopped scan identifies the first failed group. The suffix
-- contributes nothing to its debit, including at step exhaustion.
private theorem stopped (hit : each ps work = (false,left)) :
    ∃ l p r n, ps = l ++ p :: r ∧ Paid l work n ∧
      PointReplay.run p (price p) n = (false,left) ∧ left ≤ n ∧ n - left ≤ price p := by
  induction ps generalizing work with
  | nil => simp [each] at hit
  | cons p ps ih =>
    cases done : PointReplay.run p (price p) work with
    | mk b k =>
      cases b with
      | false =>
        simp [each,done] at hit
        subst k
        refine ⟨[],p,ps,work,rfl,.nil _,done,?_⟩
        simpa [done] using PointReplay.debit p (price p) work
      | true =>
        simp [each,done] at hit
        obtain ⟨l,q,r,n,eq,earlier,stop,rest⟩ := ih hit
        exact ⟨p::l,q,r,n,by simp [eq],.cons done earlier,stop,rest⟩

-- Only deferred components appear in ps. The preflight cost is their
-- sum, independent of the product of their rank counts.
def batch (ps : List Plan) (cap work : Nat) :=
  if total ps ≤ cap then each ps work else (false,work)

theorem admitted (ok : batch ps cap work = (true,left)) :
    total ps ≤ cap ∧ Paid ps work left := by
  unfold batch at ok
  split at ok
  · next h => exact ⟨h,paid ok⟩
  · simp at ok

theorem refused (hit : batch ps cap work = (false,left)) :
    (cap < total ps ∧ left = work) ∨
    (total ps ≤ cap ∧ ∃ l p r n, ps = l ++ p :: r ∧ Paid l work n ∧
      PointReplay.run p (price p) n = (false,left) ∧ left ≤ n ∧ n - left ≤ price p) := by
  unfold batch at hit
  split at hit
  · next ok => exact .inr ⟨ok,stopped hit⟩
  · simp at hit; exact .inl (by omega)

-- Record only phases actually reached. A pop is charged before a
-- transfer is tried. Partitioning reads all original equations once,
-- then each visited component pays for its own stable subarray.
inductive Phase where
  | heap (slots : Nat)
  | start (equations axes : Nat)
  | pop (position : Nat)
  | group (equations : Nat)
  | audit (seed count : Nat)

def Phase.cost : Phase → Nat
  | .heap n | .group n | .audit _ n => n
  | .start e a => e+a
  | .pop _ => 1

def balance (work : Nat) (steps : List Phase) :=
  steps.foldl (fun n e => n - e.cost) work

theorem charged (steps : List Phase) (work : Nat) :
    balance work steps = work - (steps.map Phase.cost).sum := by
  induction steps generalizing work with
  | nil => simp [balance]
  | cons s ss ih =>
    change balance (work-s.cost) ss = _
    rw [ih]
    simp [Nat.sub_sub]

theorem exhausted {early late : List Phase} {next : Phase}
    (stop : balance work early ≤ next.cost) :
    balance work (early ++ next::late) = 0 := by
  unfold balance
  rw [List.foldl_append,List.foldl_cons]
  change balance (balance work early - next.cost) late = 0
  rw [Nat.sub_eq_zero_of_le stop,charged,Nat.zero_sub]

-- An absent pending list means the observed setup or audit stopped.
-- No point is visited on that path or after budget exhaustion.
def retry (steps : List Phase) (pending : Option (List Plan)) (cap work : Nat) :=
  let remaining := balance work steps
  if remaining = 0 then (false,0)
  else match pending with
    | none => (false,remaining)
    | some plans => batch plans cap remaining

private theorem split_total (xs ys : List Plan) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons p ps ih => simp [ih,Nat.add_assoc]

-- The point ceiling applies even on a failed group or a rejected
-- aggregate estimate. Prior setup debits stay outside that ceiling.
theorem debit (steps : List Phase) (pending : Option (List Plan)) (cap work : Nat) :
    let left := (retry steps pending cap work).2
    left ≤ balance work steps ∧ balance work steps - left ≤ cap := by
  simp only [retry]
  split
  · next empty => simp [empty]
  cases pending with
  | none => simp
  | some plans =>
    dsimp only
    cases hit : batch plans cap (balance work steps) with
    | mk yes remain =>
      cases yes
      · rcases refused hit with over | ⟨limit,l,p,r,n,eq,paid,_,bound,spent⟩
        · simp [over.2]
        rw [eq,split_total,cons_total] at limit
        have before := paid.checked.1
        omega
      · obtain ⟨limit,paid⟩ := admitted hit
        have before := paid.checked.1
        omega

theorem accepted {steps pending} (hit : retry steps pending cap work = (true,left)) :
    ∃ plans, pending = some plans ∧ total plans ≤ cap ∧
      work = (steps.map Phase.cost).sum + total plans + left ∧
      Paid plans (balance work steps) left := by
  simp only [retry] at hit
  split at hit
  · simp at hit
  next alive =>
    cases pending with
    | none => simp at hit
    | some plans =>
      obtain ⟨ok,paid⟩ := admitted hit
      refine ⟨plans,rfl,ok,?_,paid⟩
      have spent := paid.checked.1
      rw [charged] at spent alive
      omega

-- Two three-point groups owe 24 jobs. A failed inverse in the
-- second group consumes its two visited ranks and stops before the
-- third group. Rejecting the aggregate price spends no point jobs.
#guard Id.run do
  let phases : List Phase := [.heap 4,.start 3 2,.pop 2,.pop 0,.pop 1,.group 3,.audit 0 2,.audit 2 1]
  let q : Plan := ⟨⟨0,[⟨-1,1⟩],∅⟩,#[⟨.mul,0,0,1⟩,⟨.mul,0,0,1⟩],[(0,1)],3⟩
  let r : Plan := ⟨⟨2,[⟨-1,1⟩],∅⟩,#[⟨.mul,2,2,3⟩,⟨.mul,2,2,3⟩],[(0,3)],3⟩
  let odd : Plan := ⟨⟨4,[⟨0,1⟩],∅⟩,#[⟨.add,5,5,4⟩,⟨.mul,5,5,4⟩],[(0,5)],3⟩
  return retry phases (some [q,r]) 24 60 == (true,18) &&
    retry phases (some [q,r]) 23 60 == (false,42) &&
    retry phases (some [q,odd,r]) 32 60 == (false,22) &&
    retry phases none 32 60 == (false,42) &&
    retry phases (some [q,r]) 24 18 == (false,0)

#print axioms Paid.checked
#print axioms refused
#print axioms accepted
#print axioms debit
#print axioms exhausted
end No.DirectedBounds.TrialLedger
