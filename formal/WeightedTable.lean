import Exposure
import GroupedDraw
import SwapRemove

/- Weighted traversal and public sampling have different identities.
   A callback supplies a terminal proof and its original row. Keep all
   terminal occurrences, including repeated proofs. Check the support
   against complete source rows before using the sorted public deck. -/
namespace No.WeightedTable
open SignedText AnswerSupport Exposure
open AnswerShuffle (Key)

variable {α : Type} {d : Application} {row : α → Key} {depth : Nat}
    {xs ys : List (Path α)}

def wins (xs : List (Path α)) := xs.filter fun p => p.answer.isSome

def value (row : α → Key) (p : Path α) := (p.answer.map row).getD []

def rows (row : α → Key) (xs : List (Path α)) := (wins xs).map (value row)

def shown (d : Application) (row : α → Key) (p : Path α) :=
  select (display d) (value row p)

def classKey (d : Application) (row : α → Key) (a : α) :=
  select (display d) (row a)

def classOf (d : Application) (row : α → Key) (k : Key) (answer : Option α) :=
  answer.any fun a => classKey d row a == k

def bucket (d : Application) (row : α → Key) (xs : List (Path α)) (k : Key) :=
  (wins xs).filter fun p => shown d row p == k

-- Neither enumeration order nor duplicate proofs affect set equality.
private def subset (a b : List Key) :=
  let members := Std.HashSet.ofList b
  a.all members.contains

private theorem subset_iff {a b} : subset a b = true ↔ a ⊆ b := by
  simp [subset,List.all_eq_true,List.subset_def]

def census (d : Application) := computed d <|> LateChoice.rows d.query

def matchesCensus (d : Application) (row : α → Key) (xs : List (Path α)) : Bool :=
  (census d).any fun base =>
    let actual := rows row xs
    subset base actual && subset actual base

theorem matchesCensus_iff : matchesCensus d row xs = true ↔
    ∃ base, census d = some base ∧ ∀ v, v ∈ rows row xs ↔ v ∈ base := by
  simp only [matchesCensus,Bool.and_eq_true,Option.any_eq_true,subset_iff,List.subset_def]
  grind

def complete (d : Application) (row : α → Key) (depth : Nat) (xs : List (Path α)) : Bool :=
  closed depth xs && matchesCensus d row xs

theorem complete_iff : complete d row depth xs = true ↔ closed depth xs = true ∧
    ∃ base, census d = some base ∧ ∀ v, v ∈ rows row xs ↔ v ∈ base := by
  rw [complete,Bool.and_eq_true,matchesCensus_iff]

def Exact (d : Application) (rs : List Key) := ∀ v, v ∈ rs ↔ Statement d.query v.toArray

theorem source {text all} (parsed : Application.parse text all = some d) {base}
    (ok : census d = some base) : Exact d base := by
  cases prior : computed d with
  | some _ =>
    simp [census,prior] at ok
    subst base
    exact (computed_exact prior).2.2
  | none =>
    simp [census,prior] at ok
    exact (LateChoice.rows_ok (Application.wellScoped (Application.legal parsed).2) ok).2

theorem exact {text all} (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) : Exact d (rows row xs) := by
  obtain ⟨_,base,checked,present⟩ := complete_iff.mp ok
  exact fun v => (present v).trans (source parsed checked v)

theorem row_iff {v} : v ∈ rows row xs ↔
    ∃ p ∈ xs, ∃ a, p.answer = some a ∧ row a = v := by
  simp only [rows,wins,List.mem_map,List.mem_filter,Option.isSome_iff_exists]
  constructor
  · rintro ⟨p,⟨mem,a,hit⟩,rfl⟩
    exact ⟨p,mem,a,hit,by simp [value,hit]⟩
  · rintro ⟨p,mem,a,hit,rfl⟩
    exact ⟨p,⟨mem,a,hit⟩,by simp [value,hit]⟩

-- A bucket is ordered by callback arrival. Its unfiltered private
-- offsets refer to exactly those original rows, without deduplication.
theorem group (d : Application) (row : α → Key) (xs : List (Path α)) (k) :
    preimages d (rows row xs) k = (bucket d row xs k).map (value row) := by
  change ((rows row xs).groupByKey (select (display d)))[k]?.getD [] = _
  rw [Grouped.lookup,rows,List.filter_map]
  rfl

theorem bucket_iff {p k} : p ∈ bucket d row xs k ↔
    p ∈ xs ∧ ∃ a, p.answer = some a ∧ select (display d) (row a) = k := by
  cases h : p.answer <;> simp [bucket,shown,value,wins,h]

theorem tally (d : Application) (row : α → Key) (xs : List (Path α)) (k) :
    count (classOf d row k) xs = (bucket d row xs k).length ∧
    mass (classOf d row k) xs = ((bucket d row xs k).map Path.width).sum := by
  induction xs with
  | nil => simp [count,mass,bucket,wins]
  | cons p xs ih =>
    cases h : p.answer with
    | none => simpa [count,mass,bucket,wins,h,classOf] using ih
    | some payload =>
      by_cases yes : select (display d) (row payload) = k <;>
        simp [count,mass,bucket,wins,shown,value,h,classOf,classKey,yes] at ih ⊢ <;> omega

private theorem keys_iff {rs} (valid : Exact d rs) (key : Key) :
    key ∈ (index d rs (fun _ => true)).keys ↔
      ∃ v ∈ rs, select (display d) v = key := by
  rw [← index_all d rs,(index_exact valid _).exact]
  simp only [valid _,true_and]

theorem present {text all} (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) (k) :
    k ∈ (index d (rows row xs) (fun _ => true)).keys ↔
      ∃ p, p ∈ bucket d row xs k := by
  rw [keys_iff (exact parsed ok)]
  constructor
  · rintro ⟨v,mem,eq⟩
    obtain ⟨p,inside,a,hit,rfl⟩ := row_iff.mp mem
    exact ⟨_,bucket_iff.mpr ⟨inside,a,hit,eq⟩⟩
  · rintro ⟨p,mem⟩
    obtain ⟨inside,a,hit,eq⟩ := bucket_iff.mp mem
    exact ⟨_,row_iff.mpr ⟨p,inside,a,hit,rfl⟩,eq⟩

theorem support {text all} (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) (k) :
    k ∈ (index d (rows row xs) (fun _ => true)).keys ↔
      0 < mass (classOf d row k) xs := by
  rw [present parsed ok,(tally ..).2]
  cases shape : bucket d row xs k with
  | nil => simp
  | cons p ps =>
    have mem : p ∈ bucket d row xs k := by simp [shape]
    have positive := (bounds (complete_iff.mp ok).1 (bucket_iff.mp mem).1).1
    constructor
    · intro _
      simp only [List.map_cons,List.sum_cons,Path.width]
      omega
    · exact fun _ => ⟨_,List.mem_cons_self⟩

-- Count all interval occurrences within each class.
theorem accounts {text all} (parsed : Application.parse text all = some d)
    (ok : complete d row depth xs) :
    let ks := (index d (rows row xs) (fun _ => true)).keys
    (ks.flatMap (bucket d row xs)).Perm (wins xs) ∧
    (ks.map (fun k => mass (classOf d row k) xs)).sum + mass Option.isNone xs = 2^depth := by
  intro ks
  have combined : (ks.flatMap (bucket d row xs)).Perm (wins xs) := by
    apply Grouped.gather (shown d row) ks (index_order ..).1 (wins xs)
    intro p mem
    exact (keys_iff (exact parsed ok) _).mpr ⟨value row p,List.mem_map_of_mem mem,rfl⟩
  have rest : ((wins xs).map Path.width).sum = mass Option.isSome xs := by
    clear ok combined ks
    induction xs with
    | nil => rfl
    | cons a xs ih => cases h : a.answer <;> simp [wins,mass,h] at ih ⊢ <;> omega
  have allMass := (partition Option.isSome xs).2
  have other : (fun p : Option α => !p.isSome) = Option.isNone := by
    funext p; cases p <;> rfl
  rw [other,totals (complete_iff.mp ok).1,←rest,←(combined.map Path.width).sum_nat] at allMass
  refine ⟨combined,?_⟩
  have sum (ks : List Key) :
      (ks.map (fun k => mass (classOf d row k) xs)).sum =
        ((ks.flatMap (bucket d row xs)).map Path.width).sum := by
    induction ks with
    | nil => rfl
    | cons k ks ih => rw [List.map_cons,List.sum_cons,(tally d row xs k).2,ih,
        List.flatMap_cons,List.map_append,List.sum_append_nat]
  rwa [sum]

private theorem accepted {rs} (ok : Exact d rs) allow k :
    (index d rs allow).accepts k = true ↔
      ∃ v, Statement d.query v.toArray ∧ allow v.toArray = true ∧ select (display d) v = k := by
  have valid := index_exact ok allow
  constructor
  · intro yes
    obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨v,valid.witness hit⟩
  · exact fun h => (List.mem_filter.mp ((valid.exact k).mpr h)).2

theorem same_keys {rs ss} (first : Exact d rs) (second : Exact d ss) allow :
    (index d rs allow).keys = (index d ss allow).keys := by
  rw [index_keys,index_keys,←index_keys d rs (fun _ => true),←index_keys d ss (fun _ => true)]
  obtain ⟨nd,sorted⟩ := index_order d rs (fun _ => true)
  obtain ⟨other,order⟩ := index_order d ss (fun _ => true)
  apply List.Perm.eq_of_sorted (fun _ _ _ _ => List.le_antisymm) sorted order
  rw [List.perm_iff_count]
  intro k
  rw [List.Nodup.count nd,List.Nodup.count other]
  have eq : k ∈ (index d rs (fun _ => true)).keys ↔ k ∈ (index d ss (fun _ => true)).keys := by
    simp only [keys_iff first,keys_iff second,first _,second _]
  simp only [eq]

theorem same_draw {rs ss} (first : Exact d rs) (second : Exact d ss) allow ts :
    AnswerShuffle.sample (index d rs allow) ts =
      AnswerShuffle.sample (index d ss allow) ts := by
  have accept : (index d rs allow).accepts = (index d ss allow).accepts := by
    funext k
    exact Bool.eq_iff_iff.mpr ((accepted first allow k).trans (accepted second allow k).symm)
  rw [AnswerShuffle.sampled,AnswerShuffle.sampled,←SwapRemove.census,←SwapRemove.census,
    same_keys first second allow,accept]

#print axioms complete_iff
#print axioms exact
#print axioms group
#print axioms tally
#print axioms present
#print axioms support
#print axioms accounts
#print axioms same_keys
#print axioms same_draw
end No.WeightedTable
