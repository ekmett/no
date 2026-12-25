import AnswerProbe
import LateRows

/- A reserved key sees its actual original rows before the additional
   acceptance predicate. A rejected row consumes one private position.
   Exhaustion never charges for a sibling's larger group. -/
namespace No.AnswerShuffle
open AnswerSupport SignedText

theorem group_size (d full allow key) :
    ((tabulate d full).privateRows allow).size key = (preimages d full key).length := by
  simp [KeyedRows.size,RowTable.privateRows,tabulate_group]

theorem group_inspect (d full allow key i) :
    ((tabulate d full).privateRows allow).inspect key i =
      (preimages d full key)[i]?.filter (allow ∘ List.toArray) := by
  simp [KeyedRows.inspect,RowTable.privateRows,tabulate_group]

theorem group_total (d full allow) :
    ((index d full allow).keys.map ((tabulate d full).privateRows allow).size).sum =
      full.length := by
  have sizes : ((tabulate d full).privateRows allow).size =
      List.length ∘ preimages d full := funext (group_size d full allow)
  rw [sizes]
  simpa only [List.length_flatMap,List.map_map] using (gather_preimages d full allow).length_eq

-- The canonical private order returns exactly the projection's chosen
-- original witness, even when several hidden inputs have the same key.
theorem group_finish (t : RowTable) (allow key) :
    let rows := t.privateRows allow
    advance rows key 0 (rows.size key) = .done ((t.project allow).witness key) := by
  intro rows
  have same (r) : advance rows key 0 (rows.size key) = .done (some r) ↔
      (t.project allow).witness key = some r := by
    rw [found_iff]
    change _ ↔ (t.group key).find? (allow ∘ List.toArray) = some r
    rw [Array.find?_eq_some_iff_getElem]
    constructor
    · rintro ⟨i,_,_,inside,seen,prior⟩
      have lt : i < (t.group key).size := inside
      have hit : (t.group key)[i]?.filter (allow ∘ List.toArray) = some r := seen
      obtain ⟨pos,pass⟩ := Option.filter_eq_some_iff.mp hit
      refine ⟨pass,i,lt,(Array.getElem?_eq_some_iff.mp pos).2,fun j hj => ?_⟩
      have miss : (t.group key)[j]?.filter (allow ∘ List.toArray) = none :=
        prior j (Nat.zero_le _) hj
      simpa [Array.getElem?_eq_getElem (Nat.lt_trans hj lt),Option.filter] using miss
    · rintro ⟨pass,i,lt,entry,prior⟩
      have bound : i < rows.size key := lt
      refine ⟨i,Nat.zero_le _,by simpa using bound,bound,?_,fun j _ hj => ?_⟩
      · change (t.group key)[i]?.filter (allow ∘ List.toArray) = some r
        exact Option.filter_eq_some_iff.mpr ⟨Array.getElem?_eq_some_iff.mpr ⟨lt,entry⟩,pass⟩
      · change (t.group key)[j]?.filter (allow ∘ List.toArray) = none
        simpa [Array.getElem?_eq_getElem (Nat.lt_trans hj lt),Option.filter] using prior j hj
  obtain ⟨result,done⟩ := advance_finite rows key 0 (rows.size key) (by omega)
  cases hit : (t.project allow).witness key with
  | some r => exact (same _).mpr hit
  | none =>
    cases result with
    | none => exact done
    | some r => rw [(same _).mp done] at hit; contradiction

variable {d : Application} {full : List Key} {allow : Array Int → Bool}

theorem group_exact (nd : full.Nodup)
    (exact : ∀ row, row ∈ full ↔ Statement d.query row.toArray) (allow) :
    ExactProbe d.query (display d) allow ((tabulate d full).privateRows allow) := by
  intro key row
  rw [group_size,display_eq]
  have mem := (preimages_rows nd exact key).2 row
  simp only [group_inspect,Option.filter_eq_some_iff,Function.comp_apply]
  constructor
  · rintro ⟨i,_,hit,pass⟩
    obtain ⟨stmt,shown⟩ := mem.mp (List.mem_of_getElem? hit)
    exact ⟨stmt,pass,shown⟩
  · rintro ⟨stmt,pass,shown⟩
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (mem.mpr ⟨stmt,shown⟩)
    exact ⟨i,(List.getElem?_eq_some_iff.mp hit).choose,hit,pass⟩

-- Private ordering only permutes the existing addresses of this key.
def LocalOrder (rows : KeyedRows) (order : Key → Nat → Nat) :=
  ∀ k, ((List.range (rows.size k)).map (order k)).Perm (List.range (rows.size k))

theorem charged_once {rows order} (ok : LocalOrder rows order) (key n) :
    let paid := ((List.range (rows.size key)).map (order key)).take n
    paid.Nodup ∧ paid.length = min n (rows.size key) := by
  exact ⟨((ok key).symm.nodup List.nodup_range).sublist (List.take_sublist n _),by simp⟩

theorem ordered_hit (t : RowTable) (allow order key i fuel row) :
    advance (reorder (t.privateRows allow) order) key i fuel = .done (some row) ↔
      ∃ j, i ≤ j ∧ j < i+fuel ∧ j < (t.group key).size ∧
        (t.group key)[order key j]?.filter (allow ∘ List.toArray) = some row ∧
        ∀ k, i ≤ k → k < j →
          (t.group key)[order key k]?.filter (allow ∘ List.toArray) = none :=
  found_iff

theorem group_miss {order key fuel} (nd : full.Nodup)
    (exact : ∀ row, row ∈ full ↔ Statement d.query row.toArray)
    (perm : LocalOrder ((tabulate d full).privateRows allow) order) :
    advance (reorder ((tabulate d full).privateRows allow) order) key 0 fuel = .done none ↔
      (preimages d full key).length ≤ fuel ∧
        ∀ row ∈ preimages d full key, allow row.toArray = false := by
  rw [negative_iff (permuted (group_exact nd exact allow) perm)]
  change ((tabulate d full).privateRows allow).size key ≤ fuel ∧ _ ↔ _
  rw [group_size]
  simp only [(preimages_rows nd exact key).2,display_eq]
  grind

-- The same table determines the deck, each private width, and every
-- original completion. A private permutation may change the first
-- witness, but cannot reintroduce a key after its slot was consumed.
theorem late_order {source all order ts}
    (read : Application.parse source all = some d)
    (built : LateChoice.rows d.query = some full)
    (schedule : LocalOrder ((tabulate d full).privateRows allow) order)
    (live : ts ∈ transcripts (index d full allow).size) (fuel : Nat) :
    let table := tabulate d full
    let p := table.project allow
    let rows := reorder (table.privateRows allow) order
    ∃ keys, (resume p (run p (probe rows fuel) ts)).keys? = some keys ∧
      sample p ts = some keys ∧ keys.Nodup ∧
      ∀ key, key ∈ keys ↔ ∃ row : Key, d.Realizes row.toArray ∧
        allow row.toArray = true ∧ (d.shown row.toArray).toList = key := by
  intro table p rows
  have scope := Application.wellScoped (Application.legal read).2
  have complete := (LateChoice.rows_ok scope built).2
  have exact := group_exact (LateChoice.rows_distinct scope built) complete allow
  have valid := index_exact complete allow
  obtain ⟨keys,sampled,nd,mem⟩ := exhaustive valid live
  refine ⟨keys,(probe_keys (permuted exact schedule) valid fuel ts).trans sampled,
    sampled,nd,fun key => ?_⟩
  simpa only [display_eq,Application.realizes_iff read] using mem key

theorem late_retry {source all order ts later key row fuel extra}
    (read : Application.parse source all = some d)
    (built : LateChoice.rows d.query = some full)
    (schedule : LocalOrder ((tabulate d full).privateRows allow) order)
    (live : ts ++ later ∈ transcripts (index d full allow).size)
    (hit : let table := tabulate d full
           let p := table.project allow
           let rows := reorder (table.privateRows allow) order
           retry p rows fuel extra (first p rows fuel (start p.size) ts) = .found key row) :
    (∃ tail, sample (index d full allow) (ts ++ later) = some (key :: tail)) ∧
      d.Realizes row.toArray ∧ allow row.toArray = true ∧
      key ++ (d.hidden row.toArray).toList = row := by
  have scope := Application.wellScoped (Application.legal read).2
  have complete := (LateChoice.rows_ok scope built).2
  have exact := group_exact (LateChoice.rows_distinct scope built) complete allow
  simp only [first_add] at hit
  obtain ⟨head,stmt,pass,shown⟩ :=
    first_prefix (permuted exact schedule) (index_exact complete allow) hit live
  refine ⟨head,(Application.realizes_iff read).mp stmt,pass,?_⟩
  rw [←shown,display_eq,←Array.toList_append,d.rejoin,List.toList_toArray]

-- T = 1 gives the visible square 0. T = 0,2 give the same visible 1.
-- A one-row denial advances to the next key. Its first private miss
-- must retain that key and the two remaining public slots.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> int -> type = x y z => " ++
    "lt (int_mul (int_add x x) (int_add x 2)) 30 & not (ne (int_mul 2 x) (int_mul 3 y)) & " ++
    "ne z (-1). %query p _ _ (int_add (int_mul 0 (of_nat (2-T))) " ++
    "(int_mul (sub T 1) (sub T 1))).") | return false
  let some full := LateChoice.rows d.query | return false
  let table := tabulate d full
  let allow := fun a : Array Int => a[3]? == some 2
  let p := table.project allow
  let rows := table.privateRows allow
  let slots := [0,1,0,0]
  unless p.keys.map rows.size == [1,2,1,2] do return false
  unless advance rows [9] 0 0 == .done none do return false
  let .done none := advance rows [-3,-2,0] 0 1 | return false
  let held := first p rows 1 (start p.size) slots
  let .waiting u i rest := held | return false
  unless i == 1 && u.key == [-3,-2,1] && u.tail.left == 2 && rest == [0,0] do return false
  let .found key row := retry p rows 1 1 held | return false
  unless key == u.key && row == [-3,-2,1,2] do return false
  let other := reorder rows fun k n => rows.size k - 1 - n
  let .found key' row' := first p other 1 (start p.size) slots | return false
  unless key == key' && row == row' do return false
  let wanted := some [[-3,-2,1],[0,0,1]]
  unless (resume p (run p (probe rows 1) slots)).keys? == wanted do return false
  unless (resume p (run p (probe other 1) slots)).keys? == wanted do return false
  let deny := table.privateRows fun _ => false
  let pending := first p deny 1 (start p.size) slots
  let .waiting .. := pending | return false
  let .empty := retry p deny 1 1 pending | return false
  return true

#print axioms group_total
#print axioms group_finish
#print axioms group_exact
#print axioms charged_once
#print axioms ordered_hit
#print axioms group_miss
#print axioms late_order
#print axioms late_retry
end No.AnswerShuffle
