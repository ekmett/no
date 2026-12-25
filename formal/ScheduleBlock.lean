import ScheduleBalance
import ScheduleFit
import OpenBlocks

/- Specialize a first-order block against actual fields in a complete
   context. Lexical levels in the schema run from the outside in. The
   context is in de Bruijn order, with every field in the same scope. -/
namespace No.Coverage.Schedule.Data.Live
open Kernel (Grade)

abbrev Context := List (Grade × P)

def env (ctx : Context) : Env := fun i => ctx[i]?.map Prod.snd

def locals (b : Schema) := b.telescope.drop b.parameters

def patterns (b : Schema) := (locals b).map Argument.domain

def formals (b : Schema) := (b.telescope.take b.parameters).map fun t =>
  Parameter.mk t.grade true t.domain

-- The whole local row determines the erased arguments. A declared
-- parameter with no occurrence cannot be supplied by guessing it.
def supported (d : Checked) (b : Schema) :=
  let gamma := fun i : Nat => b.telescope[i]?.map Argument.domain
  decide (b.parameters < b.telescope.length) &&
  ((formals b).all fun t => decide (t.grade = .zero)) &&
  (b.telescope.all fun t => inScope t.level t.domain && domain d.sorts d.sig gamma t.domain) &&
  ((learn (patterns b)).all fun i => decide (i < 4096)) &&
  (List.range b.parameters).all (learn (patterns b)).contains

-- Only the earlier prefix can supply parameters. Fields bound inside
-- this block are replaced by their exact references in the whole row.
def prior (ctx : Context) (start : Nat) : Env :=
  fun i => if ctx.length ≤ start + i then env ctx i else none

def replace (ctx : Context) (start : Nat) (b : Schema) (args : Row) : Sub :=
  fun i => if i < b.parameters then assignment args i
    else .var (ctx.length - 1 - (start + (i-b.parameters)))

def slice (ctx : Context) (start : Nat) (b : Schema) :=
  (ctx.reverse.drop start).take (locals b).length

def Instance (d : Checked) (ctx : Context) (start : Nat) (b : Schema) (args : Row) :=
  args.length = b.parameters ∧
  start + (locals b).length ≤ ctx.length ∧
  (∀ i ∈ learn args, i < ctx.length ∧ ctx.length ≤ start + i) ∧
  argumentsAt d.sig (prior ctx start) (formals b) args ∧
  No.Stlc.Hoas.OpenBlocks.instantiate b (replace ctx start b args) = slice ctx start b

instance (d ctx start b args) : Decidable (Instance d ctx start b args) := by
  unfold Instance
  infer_instance

def specialize (d : Checked) (ctx : Context) (start : Nat) (b : Schema) : Option Row := do
  let terms := (slice ctx start b).map Prod.snd
  let learned ← fit terms (patterns b)
  let args := (List.range b.parameters).map (assignment learned)
  guard (Instance d ctx start b args)
  return args

theorem parameter {b ctx start args} {i : Nat} (index : i < b.parameters) :
    replace ctx start b args i = assignment args i := if_pos index

theorem local_slot (ctx start b args) (i : Nat) :
    replace ctx start b args (b.parameters+i) = .var (ctx.length-1-(start+i)) := by
  simp [replace,Nat.not_lt_of_ge (Nat.le_add_right b.parameters i)]

theorem specialize_iff {d ctx start b args} (ok : supported d b) :
    specialize d ctx start b = some args ↔ Instance d ctx start b args := by
  constructor
  · intro hit
    unfold specialize at hit
    obtain ⟨xs,_,step⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,valid,done⟩ := Option.bind_eq_some_iff.mp step
    cases done
    simpa [guard] using valid
  · intro actual
    simp only [supported,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.contains_iff] at ok
    let σ := replace ctx start b args
    have same : (slice ctx start b).map Prod.snd = request σ (patterns b) := by
      rw [← actual.2.2.2.2]
      simp [No.Stlc.Hoas.OpenBlocks.instantiate,locals,request,patterns,List.map_map,Function.comp_def,σ]
    obtain ⟨values,hit,agree,_⟩ := Fold.fit_exact σ (patterns b) ok.1.2
    have found : (List.range b.parameters).map (assignment values) = args := by
      apply List.ext_getElem?; intro i
      by_cases h : i < b.parameters
      · have read := agree i (ok.2 i (List.mem_range.mpr h))
        rw [show σ i = assignment args i from parameter h] at read
        have lt : i < args.length := actual.1.symm ▸ h
        rw [List.getElem?_map,List.getElem?_range h,Option.map_some,read]
        simp [assignment,lt]
      · have size := actual.1
        simp [show args.length ≤ i by omega,show b.parameters ≤ i by omega]
    simp [specialize,same,hit,found,guard,actual]

theorem unique {d ctx start b a a'} (ok : supported d b)
    (left : Instance d ctx start b a) (right : Instance d ctx start b a') : a = a' :=
  Option.some.inj (((specialize_iff ok).mpr left).symm.trans ((specialize_iff ok).mpr right))

-- Convert the oldest-first field index to an actual local address.
-- A field's domain includes the same parameter values as every sibling.
theorem Instance.field {d ctx start b args} (ok : Instance d ctx start b args)
    {j : Nat} {t} (hit : (locals b)[j]? = some t) :
    ctx[ctx.length-1-(start+j)]? =
      some (t.grade,act (replace ctx start b args) t.domain) := by
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  have size := ok.2.1
  have read := congrArg (fun xs => xs[j]?) ok.2.2.2.2
  change (((locals b).map _)[j]?) = (slice ctx start b)[j]? at read
  rw [List.getElem?_map,hit,Option.map_some,slice,List.getElem?_take_of_lt bound,
    List.getElem?_drop,List.getElem?_reverse (by omega)] at read
  exact read.symm

theorem Instance.prefix {d ctx start b args} (ok : Instance d ctx start b args)
    {p i} (arg : p ∈ args) (used : i ∈ vars p) :
    i < ctx.length ∧ ctx.length ≤ start+i :=
  ok.2.2.1 i (List.mem_flatMap.mpr ⟨p,arg,used⟩)

def blocks (d : Checked) (ctx : Context) (bs : List Schema) : Worlds.World :=
  bs.filterMap fun b =>
    if h : 0 < (locals b).length then
      some ⟨_,h,fun start => (specialize d ctx start b).isSome⟩
    else none

def admits (d : Checked) (ctx : Context) (p : OrderedPlan) :=
  Worlds.accepts (blocks d ctx p.world) 0 ctx.length

theorem admits_iff (d ctx p) :
    admits d ctx p ↔ Worlds.Extends (blocks d ctx p.world) 0 ctx.length := by
  simp [admits,Worlds.accepts_iff]

-- Every actual field belongs to a whole matched block. Uniqueness is
-- for the specialization at that starting position, regardless of alternative segmentations.
theorem instance_at {d ctx} {p : OrderedPlan} (schemas : p.world.all (supported d))
    (accepted : admits d ctx p) {i} (bound : i < ctx.length) :
    ∃ b ∈ p.world, ∃ start args, start ≤ i ∧ i < start + (locals b).length ∧
      Instance d ctx start b args ∧ ∀ ys, Instance d ctx start b ys → ys = args := by
  obtain ⟨start,x,_,member,fits,lo,hi⟩ :=
    ((admits_iff ..).mp accepted).covers (Nat.zero_le i) bound
  obtain ⟨b,known,entry⟩ := List.mem_filterMap.mp member
  split at entry
  · cases entry
    obtain ⟨args,read⟩ := Option.isSome_iff_exists.mp fits
    have ok := List.all_eq_true.mp schemas b known
    have inst := (specialize_iff ok).mp read
    exact ⟨b,known,start,args,lo,hi,inst,fun _ h => unique ok h inst⟩
  · contradiction

private theorem origin {σ : Sub} {x i} (used : i ∈ vars (act σ x)) :
    ∃ j ∈ vars x, i ∈ vars (σ j) := by
  induction x with
  | var j => exact ⟨j,List.mem_singleton_self _,used⟩
  | symbol => contradiction
  | app f a ih jh =>
    rcases List.mem_append.mp used with left | right
    · obtain ⟨j,mem,hit⟩ := ih left
      exact ⟨j,List.mem_append_left _ mem,hit⟩
    · obtain ⟨j,mem,hit⟩ := jh right
      exact ⟨j,List.mem_append_right _ mem,hit⟩

-- In every admitted context a domain can mention only older fields,
-- whether through an inferred parameter or directly within its block.
theorem older {d ctx} {p : OrderedPlan} (schemas : p.world.all (supported d))
    (accepted : admits d ctx p) {i j : Nat} {field}
    (atField : ctx[i]? = some field) (used : j ∈ vars field.2) :
    i < j ∧ j < ctx.length := by
  have within := (List.getElem?_eq_some_iff.mp atField).choose
  let pos := ctx.length-1-i
  have hpos : pos < ctx.length := by unfold pos; omega
  obtain ⟨b,hb,start,args,lo,hi,inst,_⟩ := instance_at schemas accepted hpos
  have sub : pos-start < (locals b).length := by omega
  have read := List.getElem?_eq_getElem sub
  have slot := inst.field read
  rw [show ctx.length-1-(start+(pos-start)) = i by unfold pos at *; omega,atField] at slot
  cases slot
  obtain ⟨k,mem,occurs⟩ := origin used
  have level : b.telescope[b.parameters+(pos-start)]? = some (locals b)[pos-start] := by
    rw [← List.getElem?_drop]; exact read
  have ok := List.all_eq_true.mp schemas b hb
  simp only [supported,Bool.and_eq_true,List.all_eq_true] at ok
  have scope := (ok.1.1.2 _ (List.mem_of_getElem? level)).1
  rw [b.levels _ _ level] at scope
  have limit := of_decide_eq_true (List.all_eq_true.mp scope k mem)
  rw [replace] at occurs
  split at occurs
  · next h =>
    have bound : k < args.length := inst.1.symm ▸ h
    simp [assignment,bound] at occurs
    have earlier := inst.prefix (List.getElem_mem bound) occurs
    unfold pos at lo
    omega
  · simp [vars] at occurs
    unfold pos at limit
    omega

-- Compatibility with a parameter-free telescope of nullary sorts.
def fields (b : Schema) : Context :=
  b.telescope.map fun f => (f.grade,f.domain)

def fixed (d : Checked) (b : Schema) :=
  b.parameters == 0 && !b.telescope.isEmpty && b.telescope.all fun t =>
    match t.domain with
    | .symbol k => (d.sorts.lookup k).any List.isEmpty
    | _ => false

private theorem atomic {d b} (ok : fixed d b) :
    b.parameters = 0 ∧ 0 < b.telescope.length ∧
    ∀ t ∈ b.telescope, ∃ k, t.domain = .symbol k ∧ d.sorts.lookup k = some [] := by
  simp [fixed,List.all_eq_true] at ok
  refine ⟨ok.1.1,List.length_pos_iff.mpr ok.1.2,?_⟩
  intro t member
  have h := ok.2 t member
  split at h <;> try contradiction
  next k hit =>
    exact ⟨k,hit,by simpa [Option.any_eq_true] using h⟩

theorem fixed_supported {d b} (ok : fixed d b) : supported d b := by
  obtain ⟨zero,positive,constants⟩ := atomic ok
  have none : learn (patterns b) = [] := by
    simp only [learn,patterns,locals,zero,List.drop_zero,List.flatMap_map]
    apply List.flatMap_eq_nil_iff.mpr
    intro t ht
    obtain ⟨_,h,_⟩ := constants t ht
    simp [h,vars]
  simp [supported,zero,positive,none,formals,List.all_eq_true]
  intro t ht
  obtain ⟨k,h,atSort⟩ := constants t ht
  rw [h]
  refine ⟨by simp [inScope,vars],?_⟩
  change ((d.sorts.lookup k).any fun ps =>
    argumentsAt d.sig (fun i => b.telescope[i]?.map Argument.domain) ps []) = true
  rw [atSort]
  rfl

-- On the original fragment the new test is precisely the old slice
-- comparison. A missing field cannot complete the block.
theorem fixed_iff {d b} (ok : fixed d b) (ctx : Context) (start : Nat) :
    (specialize d ctx start b).isSome ↔
      (ctx.reverse.drop start).take (fields b).length = fields b := by
  obtain ⟨zero,positive,constants⟩ := atomic ok
  have identical (σ) : No.Stlc.Hoas.OpenBlocks.instantiate b σ = fields b := by
    rw [No.Stlc.Hoas.OpenBlocks.instantiate,zero,List.drop_zero,fields]
    apply List.map_congr_left
    intro t ht
    obtain ⟨_,h,_⟩ := constants t ht
    simp [h,act]
  have size : (fields b).length = (locals b).length := by simp [fields,locals,zero]
  rw [Option.isSome_iff_exists,size]
  constructor
  · rintro ⟨args,found⟩
    have h := ((specialize_iff (fixed_supported ok)).mp found).2.2.2.2
    rw [identical] at h
    exact h.symm
  · intro same
    have bound := congrArg List.length same
    simp [locals,zero,fields] at bound
    refine ⟨[],(specialize_iff (fixed_supported ok)).mpr
      ⟨zero.symm,by simp [locals,zero]; omega,by simp [learn],?_,?_⟩⟩
    · simp [argumentsAt,formals,zero]
    · rw [identical]; exact same.symm

#print axioms fixed_iff
#print axioms specialize_iff
#print axioms unique
#print axioms Instance.field
#print axioms Instance.prefix
#print axioms instance_at
#print axioms older
end No.Coverage.Schedule.Data.Live
