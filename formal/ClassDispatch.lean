import Indexed
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/- Ordered implicit applications in the annotated caller. A demand
   links a class family to one of the supplied type argument positions.
   Repeated carrier values need not give distinct evidence slots. -/
namespace No.ClassDispatch
set_option autoImplicit false
open Index (Proof)
open Std (HashMap HashSet)

structure Contract where
  arity : Nat
  demands : List (Nat × Nat)
  deriving DecidableEq, Repr

def Contract.Valid (d : Contract) : Prop :=
  0 < d.arity ∧ d.demands ≠ [] ∧ d.demands.Nodup ∧
    ∀ q ∈ d.demands, q.2 < d.arity

-- Only source-supplied roles are indexed. A successful make checks
-- disjoint object slots and unique ordered demands before indexing.
structure Catalog where
  private mk ::
  first : Nat
  functions : Nat → Option Contract
  evidence : Nat → Nat → Option Nat

namespace Catalog
abbrev Calls := List (Nat × Contract)
abbrev Providers := List ((Nat × Nat) × Nat)

private def distinct {α : Type} [BEq α] [Hashable α] (xs : List α) :=
  (HashSet.ofList xs).size == xs.length

private def valid (d : Contract) :=
  0 < d.arity && !d.demands.isEmpty && distinct d.demands &&
    d.demands.all fun q => decide (q.2 < d.arity)

private def index {α β : Type} [BEq α] [Hashable α] (xs : List (α × β)) : HashMap α β :=
  xs.foldr (fun p acc => acc.insert p.1 p.2) ∅

def make (first : Nat) (calls : Calls) (providers : Providers) : Option Catalog := do
  let os := calls.map Prod.fst ++ providers.map Prod.snd
  guard (distinct os && os.all (fun j => decide (first ≤ j)) &&
    distinct (providers.map Prod.fst) && calls.all fun f => valid f.2)
  let heads := index calls
  let dicts := index providers
  return ⟨first,fun j => heads[j]?,fun cls k => dicts[(cls,k)]?⟩

end Catalog

-- Traverse the demands in order, preserving multiplicity even when
-- two distinct parameter positions specialize to a single carrier.
def expected (c : Catalog) (n : Nat) (ts : List Nat) (qs : List (Nat × Nat)) :=
  let carriers := ts.toArray
  qs.mapM fun q => do return n + (← c.evidence q.1 (← carriers[q.2]?))

theorem expected_eq (c : Catalog) (n : Nat) (ts : List Nat) (qs : List (Nat × Nat)) :
    expected c n ts qs = qs.mapM (fun q => do return n + (← c.evidence q.1 (← ts[q.2]?))) := by
  simp only [expected,List.getElem?_toArray]

theorem expected_one (c : Catalog) (n k cls : Nat) :
    expected c n [k] [(cls,0)] = (c.evidence cls k).map fun d => [n+d] := by
  rw [expected_eq]
  cases h : c.evidence cls k <;> simp [List.mapM_cons,h]

abbrev Trace := Nat × List Nat × List Nat

private def typeArgs (ds : List Nat) : Proof → List Nat → Option Trace
  | .localVar m,ts => some (m,ts,ds)
  | .atTy _ (.base (.atom k)) f,ts => typeArgs ds f (k::ts)
  | _,_ => none

private def arguments : Proof → List Nat → Option Trace
  | .app .many _ f (.localVar d),ds => arguments f (d::ds)
  | f,ds => typeArgs ds f []

def trace (e : Proof) : Option Trace := arguments e []

def Call (c : Catalog) (n : Nat) (e : Proof) : Prop :=
  ∃ m ts ds d, trace e = some (n+m,ts,ds) ∧ c.functions m = some d ∧
    ts.length = d.arity ∧ expected c n ts d.demands = some ds

set_option autoImplicit true in
inductive OK (c : Catalog) : Nat → Proof → Prop where
  | atom : i < n + c.first → OK c n (.localVar i)
  | call : Call c n e → OK c n e
  | lam : OK c (n+1) t → OK c n (.lam q t)
  | app : OK c n f → OK c n x → OK c n (.app q a f x)
  | pair : OK c n x → OK c n y → OK c n (.pair x y)
  | fst : OK c n x → OK c n (.fst b x)
  | snd : OK c n x → OK c n (.snd a x)

private def accepts (c : Catalog) (n : Nat) (e : Proof) : Bool :=
  (trace e).any fun (i,ts,ds) =>
    n ≤ i && (c.functions (i-n)).any fun d =>
      ts.length == d.arity && expected c n ts d.demands == some ds

-- A visible application may wrap a complete dispatch. When the
-- whole term is not a dispatch, descend into both operands instead.
-- The scan follows at most the caller depth at any one node.
def check (c : Catalog) (n : Nat) (e : Proof) : Bool :=
  accepts c n e || match e with
    | .localVar i => i < n + c.first
    | .lam _ t => check c (n+1) t
    | .app _ _ f x | .pair f x => check c n f && check c n x
    | .fst _ x | .snd _ x => check c n x
    | _ => false

namespace Catalog

private theorem distinct_iff {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (xs : List α) :
    distinct xs = true ↔ xs.Nodup := by
  rw [distinct,beq_iff_eq]
  constructor
  · induction xs with
    | nil => simp
    | cons x xs ih =>
      intro ok
      have eq : (HashSet.ofList (x::xs)).size = ((HashSet.ofList xs).insert x).size :=
        HashSet.Equiv.size_eq (HashSet.Equiv.of_forall_mem_iff (by
          intro y
          simp only [HashSet.mem_ofList,HashSet.mem_insert,List.contains_iff_mem,List.mem_cons,
            beq_iff_eq,eq_comm (a:=y) (b:=x)]))
      simp only [eq,HashSet.size_insert,HashSet.mem_ofList,List.contains_iff_mem,
        List.length_cons] at ok
      have bound : (HashSet.ofList xs).size ≤ xs.length := HashSet.size_ofList_le
      split at ok
      · omega
      · exact List.nodup_cons.mpr ⟨by assumption,ih (Nat.succ.inj ok)⟩
  · exact fun h => HashSet.size_ofList (h.imp (fun ne => beq_eq_false_iff_ne.mpr ne))

private theorem valid_iff (d : Contract) : valid d = true ↔ d.Valid := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,distinct_iff,List.all_eq_true,Contract.Valid,and_assoc]

private theorem index_eq {α β : Type} [BEq α] [LawfulBEq α] [Hashable α]
    (xs : List (α × β)) (k : α) : (index xs)[k]? = xs.lookup k := by
  induction xs with
  | nil => simp [index]
  | cons p xs ih =>
    obtain ⟨x,v⟩ := p
    simp only [index,List.foldr_cons,HashMap.getElem?_insert,List.lookup_cons]
    by_cases same : x = k
    · simp [same]
    · simpa [beq_eq_false_iff_ne.mpr (Ne.symm same),same,index] using ih

-- Use the same source-order lookup for role and provider tables.
def slotIndex {α : Type} (xs : List (Nat × α)) := index xs

theorem slotIndex_eq {α : Type} (xs : List (Nat × α)) (slot : Nat) :
    (slotIndex xs)[slot]? = xs.lookup slot := index_eq xs slot

variable {first : Nat} {calls : Calls} {providers : Providers} {c : Catalog}

theorem made (hit : make first calls providers = some c) :
    c.first = first ∧ (∀ m, c.functions m = calls.lookup m) ∧
    ∀ cls k, c.evidence cls k = providers.lookup (cls,k) := by
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp hit
  cases out
  exact ⟨rfl,index_eq calls,fun cls k => index_eq providers (cls,k)⟩

theorem make_iff :
    (make first calls providers).isSome ↔
      (calls.map Prod.fst ++ providers.map Prod.snd).Nodup ∧
      (∀ j ∈ calls.map Prod.fst ++ providers.map Prod.snd, first ≤ j) ∧
      (providers.map Prod.fst).Nodup ∧ ∀ f ∈ calls, f.2.Valid := by
  unfold make guard
  dsimp only
  split <;> rename_i cond <;>
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,distinct_iff,valid_iff,and_assoc] at cond
  · exact iff_of_true rfl cond
  · exact iff_of_false (by intro h; contradiction) cond

theorem slots (hit : make first calls providers = some c) :
    (calls.map Prod.fst ++ providers.map Prod.snd).Nodup :=
  (make_iff.mp (Option.isSome_iff_exists.mpr ⟨c,hit⟩)).1

theorem lower (hit : make first calls providers = some c) :
    ∀ j ∈ calls.map Prod.fst ++ providers.map Prod.snd, first ≤ j :=
  (make_iff.mp (Option.isSome_iff_exists.mpr ⟨c,hit⟩)).2.1

theorem keys (hit : make first calls providers = some c) :
    (providers.map Prod.fst).Nodup :=
  (make_iff.mp (Option.isSome_iff_exists.mpr ⟨c,hit⟩)).2.2.1

theorem valid_calls (hit : make first calls providers = some c) :
    ∀ f ∈ calls, f.2.Valid :=
  (make_iff.mp (Option.isSome_iff_exists.mpr ⟨c,hit⟩)).2.2.2

theorem make_isSome (first : Nat) (calls : Calls) (providers : Providers)
    (slots : (calls.map Prod.fst ++ providers.map Prod.snd).Nodup)
    (lower : ∀ j ∈ calls.map Prod.fst ++ providers.map Prod.snd, first ≤ j)
    (keys : (providers.map Prod.fst).Nodup)
    (valid : ∀ f ∈ calls, f.2.Valid) : (make first calls providers).isSome :=
  make_iff.mpr ⟨slots,lower,keys,valid⟩
end Catalog

-- The extracted positions are counted in source order. The proof
-- itself retains every original type annotation and every application.
set_option autoImplicit true in
inductive Applied (m : Nat) : List Nat → List Nat → Proof → Prop where
  | head : Applied m [] [] (.localVar m)
  | carrier : Applied m ts [] f →
      Applied m (ts ++ [k]) [] (.atTy b (.base (.atom k)) f)
  | evidence : Applied m ts ds f →
      Applied m ts (ds ++ [d]) (.app .many a f (.localVar d))

variable {e : Proof} {m k d n : Nat} {c : Catalog}
    {xs ys ts ds : List Nat}

private theorem type_inv (ok : typeArgs ds e xs = some (m,ts,ys)) :
    ∃ ks, Applied m ks [] e ∧ ts = ks ++ xs ∧ ys = ds := by
  induction e,xs using typeArgs.induct with
  | case1 =>
    rw [typeArgs] at ok
    cases ok
    exact ⟨[],.head,rfl,rfl⟩
  | case2 a j f xs ih =>
    rw [typeArgs] at ok
    obtain ⟨_,h,rfl,rfl⟩ := ih ok
    exact ⟨_,.carrier h,by simp,rfl⟩
  | case3 => simp_all [typeArgs]

private theorem arg_inv (ok : arguments e ds = some (m,ts,ys)) :
    ∃ es, Applied m ts es e ∧ ys = es ++ ds := by
  induction e,ds using arguments.induct with
  | case1 a f j ds ih =>
    rw [arguments] at ok
    obtain ⟨_,h,rfl⟩ := ih ok
    exact ⟨_,.evidence h,by simp⟩
  | case2 =>
    rw [arguments] at ok
    · obtain ⟨_,h,rfl,rfl⟩ := type_inv ok
      exact ⟨[],by simpa using h,rfl⟩
    · assumption

private theorem Applied.extract (h : Applied m ts ds e) :
    (∀ ys, arguments e ys = some (m,ts,ds ++ ys)) ∧
    (ds = [] → ∀ es xs, typeArgs es e xs = some (m,ts ++ xs,es)) := by
  induction h with
  | head => exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  | carrier _ ih =>
    constructor
    · intro ys
      rw [arguments.eq_2 _ _ (by simp),typeArgs]
      exact ih.2 rfl ys _
    · intro _ es xs
      rw [typeArgs,List.append_assoc,List.singleton_append]
      exact ih.2 rfl es _
  | evidence _ ih =>
    constructor
    · intro ys
      rw [arguments,List.append_assoc,List.singleton_append]
      exact ih.1 _
    · simp

theorem trace_iff : trace e = some (m,ts,ds) ↔ Applied m ts ds e := by
  constructor
  · intro read
    obtain ⟨_,h,rfl⟩ := arg_inv read
    simpa using h
  · intro h
    simpa only [trace,List.append_nil] using h.extract.1 []

private theorem Applied.empty (h : Applied m ts ds e) (ht : ts = []) (hd : ds = []) :
    e = .localVar m := by
  cases h <;> simp_all

private theorem Applied.one_type (h : Applied m ts ds e) (ht : ts = [k]) (hd : ds = []) :
    ∃ b, e = .atTy b (.base (.atom k)) (.localVar m) := by
  cases h with
  | carrier h =>
    simp [List.append_eq_singleton_iff] at ht
    obtain ⟨empty,rfl⟩ := ht
    rw [h.empty empty rfl]
    exact ⟨_,rfl⟩
  | _ => simp_all

theorem trace_singleton_iff : trace e = some (m,[k],[d]) ↔
    ∃ a b, e = .app .many a (.atTy b (.base (.atom k)) (.localVar m)) (.localVar d) := by
  constructor
  · intro ok
    have h := trace_iff.mp ok
    generalize ty : [k] = ts at h
    generalize eq : [d] = ds at h
    cases h with
    | evidence h =>
      simp [List.singleton_eq_append_iff] at eq
      obtain ⟨empty,rfl⟩ := eq
      obtain ⟨_,rfl⟩ := h.one_type ty.symm empty
      exact ⟨_,_,rfl⟩
    | _ => contradiction
  · rintro ⟨_,_,rfl⟩
    rfl

private theorem accepts_iff : accepts c n e = true ↔ Call c n e := by
  unfold accepts Call
  simp only [Option.any_eq_true,Prod.exists,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨i,ts,ds,head,le,sig,found,len,expect⟩
    exact ⟨i-n,ts,ds,sig,by rw [Nat.add_sub_of_le le]; exact head,found,len,expect⟩
  · rintro ⟨i,ts,ds,sig,head,found,len,expect⟩
    exact ⟨n+i,ts,ds,head,Nat.le_add_right ..,sig,by simpa using found,len,expect⟩

private theorem accepted (ok : check c n e) : OK c n e := by
  induction n,e using check.induct with
  | _ =>
    rw [check.eq_def,Bool.or_eq_true] at ok
    rcases ok with good|rest
    · exact .call (accepts_iff.mp good)
    rename_i t n ih
    cases t <;> try contradiction
    · exact .atom (of_decide_eq_true rest)
    · exact .lam (ih rest)
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp rest
      exact .app (ih.1 a) (ih.2 b)
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp rest
      exact .pair (ih.1 a) (ih.2 b)
    · exact .fst (ih rest)
    · exact .snd (ih rest)

theorem check_iff : check c n e = true ↔ OK c n e := by
  refine ⟨accepted,?_⟩
  intro h
  induction h with
  | call ok => rw [check.eq_def,Bool.or_eq_true]; exact .inl (accepts_iff.mpr ok)
  | _ => rw [check.eq_def,Bool.or_eq_true]; exact .inr (by simp_all)

#print axioms Catalog.make_iff
#print axioms Catalog.made
#print axioms expected_eq
#print axioms trace_iff
#print axioms trace_singleton_iff
#print axioms check_iff

end No.ClassDispatch
