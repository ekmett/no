import GoldDrawCost
import GoldZero

/- A single exposure may spend the entire early vector budget.
   All reads of one outside sampler share the same group price. -/
namespace No.GoldCharge
open GoldJournal GoldAgenda GoldTyped GoldLink LinkedRetry
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open NativeJoint (Engine)
open GoldProtocol (Mode)

def rate (p : Parameters) :=
  max (price p .outside) (max (price p (.weight .late))
    (max (price p (.fold .late)) (max (177*price p (.weight .early))
    (max (price p (.fold .early)) (price p (.paths .early))))))

variable {p : Parameters} {m : Mode} {P : Record.Plan}
  {id : Request m P} {fuel horizon : Nat} {s : List Tape}
  {used support : Support}

def cost (d : Request m P) := total (params m P) (budget d [])

private theorem prices (p : Parameters) :
    price p .outside ≤ rate p ∧
    price p (.weight .late) ≤ rate p ∧
    price p (.fold .late) ≤ rate p ∧
    177 * price p (.weight .early) ≤ rate p ∧
    price p (.fold .early) ≤ rate p ∧ price p (.paths .early) ≤ rate p := by
  unfold rate
  omega

private theorem vector (p : Parameters) (n : Nat) :
    total p (List.replicate n (.weight .early) ++ []) = n * price p (.weight .early) := by
  rw [total,List.append_nil,List.map_replicate,List.sum_replicate_nat]

private theorem earlyPrice (p : Parameters) (d : GoldEarlyRegistry.Descriptor p) :
    total p (GoldEarlyRegistry.budget d []) ≤ rate p := by
  obtain ⟨_,_,_,wide,a,q⟩ := prices p
  cases d with
  | weight => exact Nat.le_trans (Nat.le_of_eq (vector p 177)) wide
  | fold | paths =>
    simp only [GoldEarlyRegistry.budget,total,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero]
    assumption

private theorem latePrice (p : Parameters) (d : GoldLateRegistry.Descriptor p) :
    total p (GoldLateRegistry.budget d []) ≤ rate p := by
  obtain ⟨outside,w,b,wide,a,q⟩ := prices p
  simp only [GoldLateRegistry.budget,total,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,GoldLateRegistry.stage]
  split
  · exact w
  · exact b
  · exact q

def Later : Request m P → Prop
  | .candidate _ => False
  | _ => True

theorem after_selection {source proof hash v} (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (hit : id ∈ GoldZero.requests parsed read) : Later id := by
  rcases List.mem_append.mp hit with head|tail
  · rcases List.mem_cons.mp head with rfl|mem
    · trivial
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem; trivial
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp tail; trivial

theorem cost_bound (id : Request m P) (after : Later id) :
    cost id ≤ rate (params m P) := by
  obtain ⟨outside,w,b,wide,a,q⟩ := prices (params m P)
  cases id with
  | observeOnly => exact Nat.zero_le _
  | candidate => exact False.elim after
  | outside =>
    simp only [cost,budget,total,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero]
    exact outside
  | late d => exact latePrice _ d
  | early d => exact earlyPrice _ d

def Exceptional (d : Request m P) (tree : Tree) (ω : Tape) :=
  ∃ a ∈ added d tree (observe hashes (inputs d) ω), a.bad

private theorem unsafeEntry {cache : Cache p} (hit : ∃ a ∈ cache, a.bad) :
    ¬ Safe (entries cache) := by
  intro good
  obtain ⟨a,mem,bad⟩ := hit
  cases a
  exact good.read (recorded cache _ mem) bad

theorem single (tree : Tree) (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (prior : GoldBlind.Scoped hashes (pool support horizon) s used)
    (allowed : inputs id ⊆ support) (unseen : ∀ k ∈ inputs id, k ∉ used)
    (valid : GoldTyped.Valid fuel id) (after : Later id)
    (enough : 0 < LinkedTrial.outsideSize (params m P).late (params m P).exclusions) :
    (params m P).den * Distance.count s (Exceptional id tree) ≤ rate (params m P)*s.length := by
  have reader := (rules m P).reader id tree (cache:=[]) (rest:=[]) valid
    (by simp) (List.Perm.refl _)
  have run := GoldReaders.decode reader fit room rfl allowed unseen s prior
  have bound := unsafe_bound (by exact (by decide : 0 < GoldRate.N)) enough run.search
  apply Nat.le_trans _ (Nat.le_trans bound (Nat.mul_le_mul_right _ (cost_bound id after)))
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro ω _ bad
  change ¬ Safe (entries (added id tree (observe hashes (inputs id) ω) ++ []))
  rw [List.append_nil]
  exact unsafeEntry bad

#print axioms cost_bound
#print axioms single
end No.GoldCharge
