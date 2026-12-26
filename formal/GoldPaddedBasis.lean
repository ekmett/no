import GoldPlainTrace
import GoldPaddedInput

/- At the native roots the active prefix contains the physical rows.
   The rest have zero selectors. Add the three prior keys on the first
   reserve row and the sampled vanishing terms across all reserve rows. -/
namespace No.GoldPaddedBasis
open GoldRequest (active spares schedule spares_spec)
open ProtectedSetup (Limits Chosen script)
open ProtectedPrefix (Prefix rows)
open OrdinaryPrivacy (RecordInput)
open PaddingMask (Column)
open NativeProjection (Selection)
open LinkedComplete (Field)
open Extraction (Slot column)
open GoldPadded (data input)
open LateMask (Coin)

abbrev g (P : Record.Plan) (sel : Selection) :=
  PrimeField.radix sel.passed (NativeProjection.depth (active P+2049))

@[macro_inline] def values (P : Record.Plan) (words : List Nat) (sel : Selection)
    (keys : List Coin) (noise : Column → Nat → Field sel) : Slot → Nat → Field sel :=
  let table := GoldPlainTrace.source P words sel
  let n := active P
  let key := ScalarView.secret sel keys
  fun j i =>
    if i < n then GoldPlainTrace.value table j i
    else
      let cell := fun c => (if i = n then key c else 0) + noise c i
      match j with
      | .x => cell .x
      | .y => cell .y
      | .z => cell .z
      | .add | .mul => 0

variable {P : Record.Plan} {sel : Selection} {u : Field sel}
  (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
  (w : RecordInput P) (keys : List Coin) (native : List (Field sel)) (pads : List Goldilocks.F)

theorem degree : Air.TraceDegree
    (GoldLateActual.trace lim ok (data p lim ok w) (input lim ok keys native pads)) (rows P) := by
  rw [← ProtectedSetup.count P sel]
  let a := script lim ok
  let cs := ScalarReserve.total a.late.s a.late.b (ScalarView.secret sel keys)
    (GoldLateCoins.decode a native).1
  have h := a.late.s.degree (data p lim ok w) cs
  exact ⟨h .x,h .y,h .z,h .add,h .mul⟩

private theorem grid (P : Record.Plan) (sel : Selection) :
    let s := schedule P (spares P) sel
    s.active ++ s.reserve = Coset.points (rows P) (g P sel) 1 := by
  let n := active P + spares P
  let rs := NativeProjection.roots sel n
  have size : NativeProjection.size n = rows P :=
    (spares_spec P).2.trans (ProtectedSetup.size_eq P)
  have count : rs.length = n := (Coset.length ..).trans (spares_spec P).2
  change rs.take (active P) ++ (rs.drop (active P)).take (spares P) = _
  have short : (rs.drop (active P)).length ≤ spares P := by
    rw [List.length_drop,count]; unfold n; omega
  rw [List.take_of_length_le short,List.take_append_drop]
  unfold rs NativeProjection.roots NativeProjection.depth
  rw [size]
  rfl

private theorem lengths (P : Record.Plan) (sel : Selection) :
    let s := schedule P (spares P) sel
    s.active.length = active P ∧ s.reserve.length = spares P :=
  GoldRequest.lengths _ _ _ (Nat.le_of_eq (spares_spec P).2.symm)

private theorem first {i : Nat} (hi : i < active P) (j : Slot) :
    GoldPlainTrace.value (GoldPlainTrace.source P w.r.words sel) j i = column
      (GoldLateActual.trace lim ok (data p lim ok w) (input lim ok keys native pads)) j
      (g P sel ^ i) := by
  let a := script lim ok
  let s := a.late.s
  let cs := ScalarReserve.total s a.late.b (ScalarView.secret sel keys)
    (GoldLateCoins.decode a native).1
  let d := data p lim ok w
  have count : s.active.length = active P := (lengths P sel).1
  have live : i < s.active.length := by rw [count]; exact hi
  have size : i < rows P := by rw [← ProtectedSetup.size_eq]; omega
  have loc : s.active[i]? = some (g P sel ^ i) := by
    have full : s.active ++ s.reserve = Coset.points (rows P) (g P sel) 1 := grid P sel
    rw [← List.getElem?_append_left (l₂:=s.reserve) live,full]
    simp [Coset.points,size,Lean.Grind.Semiring.one_mul]
  have bridge : s.active.map (s.table d cs) =
      (Residual.active (MaskedSound.layout P).residuals).map
        (Wiring.gather ((PrimeField.encoding sel.field).cast ∘ Record.values w.r.words)) :=
    ((MaskedWire.bridge s a.late.layout.valid a.order w.r
      (PrimeField.encoding sel.field)).choose_spec cs).1
  have hit : g P sel ^ i ∈ s.roots :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? loc))
  have row : (GoldPlainTrace.source P w.r.words sel)[i]? = some (s.extend d cs (g P sel ^ i)) := by
    unfold GoldPlainTrace.source
    rw [List.getElem?_toArray,← bridge,List.getElem?_append_left (by simpa using live),
      List.getElem?_map,loc,s.interpolates a.late.layout.valid d cs hit]
    rfl
  unfold GoldPlainTrace.value
  rw [row]
  cases j <;> rfl

private theorem seed (s : PaddingMask.Schedule (Field sel)) (valid : s.Valid) (b : Field sel)
    (head : ∃ tail, s.reserve = b :: tail) {i : Nat} (hi : i < s.reserve.length) :
    s.reserve[i] = b ↔ i = 0 := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp valid.domain.distinct).1).2.1
  obtain ⟨tail,h⟩ := head
  have first : s.reserve[0]'(by omega) = b := by simp [h]
  constructor
  · intro eq
    apply Classical.byContradiction
    intro ne
    exact List.pairwise_iff_getElem.mp nd 0 i (by omega) hi (by omega) (first.trans eq.symm)
  · rintro rfl
    exact first

theorem value (noise : Column → Nat → Field sel)
    (hnoise : ∀ j i, i < spares P → noise j (active P+i) =
      GoldLateCoins.scan (g P sel) (active P) i *
        GoldLateCoins.polynomial (script lim ok) native j (g P sel^(active P+i)))
    (j : Slot) {i : Nat} (hi : i < rows P) :
    values P w.r.words sel keys noise j i = column
      (GoldLateActual.trace lim ok (data p lim ok w) (input lim ok keys native pads)) j
      (g P sel ^ i) := by
  by_cases early : i < active P
  · simp only [values,if_pos early]
    exact first p lim ok w keys native pads early j
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
  let a := script lim ok
  let s := a.late.s
  let x := g P sel^(active P+r)
  let d := data p lim ok w
  let k := ScalarView.secret sel keys
  let cs := ScalarReserve.total s a.late.b k (GoldLateCoins.decode a native).1
  have live : r < spares P := by rw [← ProtectedSetup.size_eq] at hi; omega
  have len : s.active.length = active P := (lengths P sel).1
  have count : s.reserve.length = spares P := (lengths P sel).2
  have inside : r < s.reserve.length := by rwa [count]
  have all : s.active ++ s.reserve = Coset.points (rows P) (g P sel) 1 := grid P sel
  have grid' : s.active ++ s.reserve =
      Coset.points (s.active.length+s.reserve.length) (g P sel) 1 := by
    rwa [len,count,ProtectedSetup.size_eq]
  have pos : s.reserve[r] = x := by
    have atIndex := congrArg (fun l => l[active P+r]?) all
    simp only [List.getElem?_append_right (show s.active.length ≤ active P+r by omega),
      len,Nat.add_sub_cancel_left,List.getElem?_eq_getElem inside,Coset.points,
      List.getElem?_map,List.getElem?_range,hi,Option.map_some,
      Lean.Grind.Semiring.one_mul] at atIndex
    exact Option.some.inj atIndex
  have hit : x ∈ s.reserve := pos ▸ List.getElem_mem inside
  have coin (c : Column) : cs (c,⟨x,hit⟩) =
      (if active P+r = active P then k c else 0) + noise c (active P+r) := by
    have here : x = a.late.b ↔ active P+r = active P := by
      rw [← pos,seed s a.late.layout.valid a.late.b (GoldRequest.scalar_layout P sel).2 inside]
      omega
    have factor := GoldLateCoins.reserve_scan a (g P sel) grid'
      (GoldRequest.scalar_layout P sel).1 native c r inside
    change (GoldLateCoins.decode a native).1 (c,⟨s.reserve[r],_⟩) =
      GoldLateCoins.scan _ s.active.length r * GoldLateCoins.polynomial a native c s.reserve[r] at factor
    rw [hnoise c r live]
    simp only [cs,ScalarReserve.total,ScalarReserve.seed,here]
    simp only [pos,len] at factor
    rw [factor]
  have row : GoldLateActual.trace lim ok d (input lim ok keys native pads) x =
      Air.idle (cs (.x,⟨x,hit⟩)) (cs (.y,⟨x,hit⟩)) (cs (.z,⟨x,hit⟩)) := by
    change s.extend d cs x = _
    rw [s.interpolates a.late.layout.valid d cs
      (List.mem_append_left _ (List.mem_append_right _ hit)),
      s.reserved_row a.late.layout.valid d cs hit]
  simp only [values,if_neg early]
  change _ = column (GoldLateActual.trace lim ok d (input lim ok keys native pads)) j x
  cases j <;> simp only [column,row,coin] <;> rfl

#print axioms degree
#print axioms value
end No.GoldPaddedBasis
