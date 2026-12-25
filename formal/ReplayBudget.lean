import ComputedReplay
import SourceComponents

/- Costs of the fixed decide reader. Repeated uses are distinct visits,
   but every nonconstant charge depends on just one original slot. -/
namespace No.ReplayBudget
open SignedText ReplayTrace
open AnswerPhases (Shape Program sites)
open AnswerSupport.Components

structure Fee where
  slot : Nat
  cost : Int → Nat

def Fee.atRow (vs : Array Int) (f : Fee) := f.cost (vs[f.slot]?.getD 0)

def bill (fs : List Fee) (vs : Array Int) := (fs.map (Fee.atRow vs)).sum

private def literal (site : Visit → List Nat) (binding : Ref × Bool) : Fee :=
  ⟨binding.1.slot,fun z => (walk site binding.1 (elaborate binding.2 z)).length⟩

private def charges (rate : Sites) (code : List Step) :=
  code.flatMap fun step => step.reads.map (literal (rate step.phase step.site))

private def fixed (rate : Sites) (code : List Step) :=
  (code.map fun step => (rate step.phase step.site .fixed).length).sum

private theorem step_cost (rate : Sites) (op : Step) (vs : Array Int) :
    (trace rate [op] vs).length = (rate op.phase op.site .fixed).length +
      bill (op.reads.map (literal (rate op.phase op.site))) vs := by
  let site := rate op.phase op.site
  let field := fun r : Ref × Bool => walk site r.1 (elaborate r.2 (vs[r.1.slot]?.getD 0))
  change (((site .fixed ++ op.reads.flatMap field).map (op.phase,·)) ++ []).length = _
  simp [List.length_flatMap,field,site,bill,Function.comp_def,literal,Fee.atRow]

private theorem trace_cost (rate : Sites) (code : List Step) (vs) :
    (trace rate code vs).length = fixed rate code + bill (charges rate code) vs := by
  induction code with
  | nil => rfl
  | cons t code ih =>
    rw [← List.singleton_append,AnswerPhases.trace_append,List.length_append,step_cost,ih]
    simp [fixed,charges,bill]
    omega

private def inputs (d : Application) :=
  (List.range (d.args.size-d.arity)).map fun i =>
    (⟨d.arity+i,fun z => (toString z.natAbs).length⟩ : Fee)

private theorem input_cost {d : Application} {vs : Array Int} (size : d.args.size = vs.size) :
    InputCharge.count d vs = bill (inputs d) vs := by
  unfold InputCharge.count bill
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases ok : i < d.args.size-d.arity
  · have hit : d.arity+i < vs.size := by omega
    simp only [InputCharge.widths,Application.hidden,inputs,List.getElem?_map,
      Array.getElem?_toList,Array.getElem?_extract,List.getElem?_range ok,
      if_pos (show i < min vs.size vs.size - d.arity by omega),Option.map_some]
    simp [Fee.atRow,hit]
  · rw [List.getElem?_eq_none,List.getElem?_eq_none] <;>
      simp [InputCharge.widths,Application.hidden,inputs] <;> omega

def constant (s : Shape) (b : Program) := fixed (sites s) (b.before ++ b.after)

def fees (d : Application) (s : Shape) (b : Program) :=
  charges (sites s) (b.before ++ b.after) ++ inputs d

def cost (d : Application) (s : Shape) (b : Program) (vs : Array Int) :=
  (ComputedReplay.ticks s b vs (InputCharge.visits d vs)).length

theorem additive {d : Application} (s b) {vs : Array Int} (size : d.args.size = vs.size) :
    cost d s b vs = constant s b + bill (fees d s b) vs := by
  have h := trace_cost (sites s) (b.before ++ b.after) vs
  rw [AnswerPhases.trace_append,List.length_append] at h
  simp only [cost,ComputedReplay.ticks,constant,List.length_append,List.length_map,
    InputCharge.visits_length,input_cost size,fees]
  simp [bill] at h ⊢
  omega

-- Test one class in the common full reference row. Each position
-- still refers to the original declaration, including hidden aliases.
def single (q : Query) (p : Partition) (seed : Array Int) (k : Nat) (row : Array Int) :=
  assemble q p fun j => if j = k then row else seed

variable {q : Query} {p : Partition} {seed : Array Int}

private theorem once {ks : List Nat} (nd : ks.Nodup) (k a b : Nat) :
    (ks.map fun i => if k = i then a else b).sum + b =
      (if k ∈ ks then a else b) + ks.length*b := by
  induction ks with
  | nil => simp
  | cons j js ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have tail := ih rest
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    by_cases h : k = j
    · subst k; simp [fresh] at tail ⊢; omega
    · simp [h]; omega

private theorem fee_total (size : q.args.size = seed.size)
    (p : Partition) (rows : Nat → Array Int) (f : Fee) :
    f.atRow (assemble q p rows) + (keys q p).length * f.atRow seed =
      f.atRow seed + ((keys q p).map fun k => f.atRow (single q p seed k (rows k))).sum := by
  have swap (k : Nat) : f.atRow (single q p seed k (rows k)) =
      if p.owner f.slot = k then f.atRow (assemble q p rows) else f.atRow seed := by
    by_cases live : f.slot < q.args.size
    · have valid : f.slot < seed.size := by omega
      by_cases own : p.owner f.slot = k <;>
        simp [Fee.atRow,single,assemble,live,valid,own]
    · have outside : seed.size ≤ f.slot := by omega
      simp [Fee.atRow,single,assemble,live,Array.getElem?_eq_none outside]
  have sum := once (keys_nodup q p) (p.owner f.slot) (f.atRow (assemble q p rows)) (f.atRow seed)
  simp only [swap]
  rw [Nat.add_comm (f.atRow seed),sum]
  split
  · rfl
  · next absent =>
    have outside : q.args.size ≤ f.slot := Nat.le_of_not_gt (mt key_mem absent)
    have outside' : seed.size ≤ f.slot := by omega
    simp [Fee.atRow,assemble,Nat.not_lt.mpr outside,Array.getElem?_eq_none outside']

private theorem sum_add {α : Type} (ks : List α) (a b : α → Nat) :
    (ks.map fun k => a k + b k).sum = (ks.map a).sum + (ks.map b).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [ih]; omega

private theorem bill_total (size : q.args.size = seed.size)
    (p : Partition) (rows : Nat → Array Int) (fs : List Fee) :
    bill fs (assemble q p rows) + (keys q p).length * bill fs seed =
      bill fs seed + ((keys q p).map fun k => bill fs (single q p seed k (rows k))).sum := by
  induction fs with
  | nil => simp [bill,List.map_const',List.sum_replicate_nat]
  | cons f fs ih =>
    have add (vs) : bill (f::fs) vs = f.atRow vs + bill fs vs := by simp [bill]
    simp only [add,Nat.mul_add]
    rw [sum_add]
    have := fee_total size p rows f
    omega

-- The joint total plus N baseline costs equals the sum of N local
-- trials plus one baseline. No signed subtraction or distinct-size
-- assumption about the independent classes is required.
theorem reference {d : Application} (s b) (size : d.args.size = seed.size)
    (p : Partition) (rows : Nat → Array Int) :
    let ks := keys d.query p
    cost d s b (assemble d.query p rows) + ks.length * cost d s b seed =
      cost d s b seed + (ks.map fun k => cost d s b (single d.query p seed k (rows k))).sum := by
  have joined : d.args.size = (assemble d.query p rows).size := by simp [assemble,Application.query]
  have localSize (k : Nat) : d.args.size = (single d.query p seed k (rows k)).size := by
    simp [single,assemble,Application.query]
  dsimp only
  simp only [additive s b joined,additive s b size,additive s b (localSize _),Nat.mul_add]
  rw [sum_add]
  simp only [List.map_const',List.sum_replicate_nat]
  have := bill_total (q:=d.query) size p rows (fees d s b)
  omega

private theorem sum_le {ks : List Nat} {f g : Nat → Nat}
    (below : ∀ i ∈ ks, f i ≤ g i) : (ks.map f).sum ≤ (ks.map g).sum := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp below
    simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add first (ih rest)

private theorem sum_extra {ks : List Nat} {f : Nat → Nat} {base : Nat}
    (covered : ∀ i ∈ ks, base ≤ f i) :
    (ks.map f).sum = ks.length * base + (ks.map fun i => f i - base).sum := by
  induction ks with
  | nil => simp
  | cons i ks ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp covered
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih rest]
    omega

theorem assembled_le {d : Application} {s b}
    (size : d.args.size = seed.size)
    {rows peaks : Nat → Array Int}
    (bound : ∀ k ∈ keys d.query p,
      cost d s b (single d.query p seed k (rows k)) ≤
      cost d s b (single d.query p seed k (peaks k))) :
    cost d s b (assemble d.query p rows) ≤ cost d s b (assemble d.query p peaks) := by
  have le := sum_le bound
  have a := reference s b size p rows
  have b' := reference s b size p peaks
  dsimp only at a b'
  omega

-- A local peak equal to the baseline contributes exactly zero.
theorem increments {d : Application} {s b}
    (size : d.args.size = seed.size)
    {peaks : Nat → Array Int}
    (atLeast : ∀ k ∈ keys d.query p,
      cost d s b seed ≤ cost d s b (single d.query p seed k (peaks k))) :
    cost d s b (assemble d.query p peaks) =
      cost d s b seed + ((keys d.query p).map fun k =>
        cost d s b (single d.query p seed k (peaks k)) - cost d s b seed).sum := by
  have a := reference s b size p peaks
  dsimp only at a
  rw [sum_extra atLeast] at a
  omega

theorem uniform (p : Partition) (size : q.args.size = seed.size) :
    assemble q p (fun _ => seed) = seed := by
  apply Array.ext (by simp [assemble,size])
  intro i _ hi
  simp [assemble,hi]

theorem single_self (p : Partition) (size : q.args.size = seed.size) (k : Nat) :
    single q p seed k seed = seed := by
  simpa only [single,ite_self] using uniform p size

-- The maximum is a full source witness, not just an upper bound on
-- summed costs. Ownership controls arithmetic, additivity controls
-- the reader, and aliases stay linked to their original slots.
theorem maximum {source all d s b peaks}
    (parsed : Application.parse source all = some d)
    (isolated : Independent d.query p)
    (base : d.Realizes seed)
    (valid : ∀ k ∈ keys d.query p, Statement (part d.query p k) (peaks k))
    (greatest : ∀ k ∈ keys d.query p, ∀ vs, d.Realizes vs →
      cost d s b (single d.query p seed k vs) ≤ cost d s b (single d.query p seed k (peaks k))) :
    let joint := assemble d.query p peaks
    d.Realizes joint ∧
      cost d s b joint = cost d s b seed + ((keys d.query p).map fun k =>
        cost d s b (single d.query p seed k (peaks k)) - cost d s b seed).sum ∧
      ∀ vs, d.Realizes vs → cost d s b vs ≤ cost d s b joint := by
  have scope := Application.wellScoped (Application.legal parsed).2
  refine ⟨(Application.realizes_iff parsed).mp (assemble_by scope isolated valid),
    increments base.1 ?_,?_⟩
  · intro k h
    have le := greatest k h seed base
    rwa [single_self p (q:=d.query) base.1] at le
  intro vs ok
  have le := assembled_le base.1 (rows:=fun _ => vs) (peaks:=peaks) (p:=p) (s:=s) (b:=b)
    (fun k h => greatest k h vs ok)
  rwa [uniform p (q:=d.query) ok.1] at le

#print axioms additive
#print axioms reference
#print axioms increments
#print axioms maximum
end No.ReplayBudget
