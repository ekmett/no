import SecantSweep

/- The grouping key fixes the entire first axis and only the root of
   the second. It leaves the second zero free to index the columns. -/
namespace No.ProductBounds.Secants
open AffineView

abbrev Anchor := Axis × Nat
abbrev Group := Anchor × List Column
private abbrev Table := Std.HashMap Anchor (List Column)

private def atKey (table : Table) (k : Anchor) := table[k]?.getD []
private def insert (table : Table) (entry : Anchor × Column) :=
  table.insert entry.1 (entry.2 :: atKey table entry.1)

private def column (y : Axis) (d : Domain) : Column := ⟨y.zero,d.low,d.high⟩
private def useful (d : Domain) := d.low.isSome || d.high.isSome

private def entries (f : Fact) : List (Anchor × Column) :=
  let ((x,y),d) := f
  if useful d then
    let first := ((x,y.root),column y d)
    if x = y then [first] else [first,((y,x.root),column x d)]
  else []

private def groups (ps : List Fact) : Table := (ps.flatMap entries).foldl insert ∅

def columns (ps : List Fact) (x : Axis) (j : Nat) := atKey (groups ps) (x,j)

def observed (ps : List Fact) (x y : Axis) (d : Domain) :=
  ((x,y),d) ∈ ps ∨ ((y,x),d) ∈ ps

variable {ps : List Fact} {x y : Axis} {i j : Nat} {c : Column} {d : Domain}

private theorem table_iff (xs : List (Anchor × Column)) (m : Table) (k : Anchor) :
    c ∈ atKey (xs.foldl insert m) k ↔ c ∈ atKey m k ∨ (k,c) ∈ xs := by
  induction xs generalizing m with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    rcases e with ⟨a,b⟩
    simp only [insert,atKey,Std.HashMap.getElem?_insert,beq_iff_eq,List.mem_cons]
    split <;> simp_all <;> grind

private theorem entry_iff {f : Fact} :
    ((x,j),c) ∈ entries f ↔ ∃ y : Axis, y.root = j ∧
      (f.1 = (x,y) ∨ f.1 = (y,x)) ∧ c = column y f.2 ∧ useful f.2 = true := by
  rcases f with ⟨⟨a,b⟩,e⟩
  simp only [entries]
  split
  · split <;> simp_all <;> grind
  · simp_all

theorem columns_iff :
    c ∈ columns ps x j ↔ ∃ y d, observed ps x y d ∧ y.root = j ∧
      c = (⟨y.zero,d.low,d.high⟩ : Column) ∧ (d.low.isSome || d.high.isSome) = true := by
  rw [columns,groups,table_iff]
  simp only [atKey,Std.HashMap.getElem?_empty,Option.getD_none,List.not_mem_nil,false_or,
    List.mem_flatMap,entry_iff]
  constructor
  · rintro ⟨⟨k,d⟩,hit,y,root,eq,same,yes⟩
    refine ⟨y,d,?_,root,same,yes⟩
    change k = (x,y) ∨ k = (y,x) at eq
    rcases eq with rfl|rfl
    · exact .inl hit
    · exact .inr hit
  · rintro ⟨y,d,hit,root,same,yes⟩
    exact hit.elim (fun h => ⟨_,h,y,root,.inl rfl,same,yes⟩)
      (fun h => ⟨_,h,y,root,.inr rfl,same,yes⟩)

private def publish (g : Group) : Option (Nat × Domain) :=
  let ((x,_),cs) := g
  if cs.tail.isEmpty then none else
    let d := bounds x.zero cs
    if useful d then some (x.root,d) else none

def derive (ps : List Fact) := (groups ps).toList.filterMap publish

private theorem all_groups (ps : List Fact) (a : Assignment) :
    (∀ p ∈ derive ps, p.2.allows (a p.1)) ↔
      ∀ x j, (bounds x.zero (columns ps x j)).allows (a x.root) := by
  constructor
  · intro all x j
    cases h : (groups ps)[(x,j)]? with
    | none =>
      simp [columns,atKey,h,bounds_iff,pairs]
    | some cs =>
      have mem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h
      simp only [columns,atKey,h,Option.getD_some]
      by_cases skip : cs.tail.isEmpty
      · cases cs with
        | nil => simp [bounds_iff,pairs_iff]
        | cons c cs => simp at skip; subst cs; simp [bounds_iff,pairs_iff]
      by_cases yes : useful (bounds x.zero cs)
      · exact all (x.root,bounds x.zero cs)
          (List.mem_filterMap.mpr ⟨_,mem,by simp [publish,skip,yes]⟩)
      · have low : (bounds x.zero cs).low = none := by simp [useful] at yes; exact yes.1
        have high : (bounds x.zero cs).high = none := by simp [useful] at yes; exact yes.2
        simp [Domain.allows,low,high]
        simp [bounds]
  · intro all p hit
    obtain ⟨⟨⟨x,j⟩,cs⟩,mem,h⟩ := List.mem_filterMap.mp hit
    have atX := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
    have ok := all x j
    simp only [columns,atKey,atX,Option.getD_some] at ok
    simp only [publish] at h
    split at h
    · contradiction
    · split at h
      · cases h; exact ok
      · contradiction

-- The exhaustive test names only source observations. In particular
-- it contains no hull, sorting, lookup or materialized pair list.
def Exhaustive (ps : List Fact) (a : Assignment) :=
  ∀ x y z d e, observed ps x y d → observed ps x z e → y.root = z.root →
    ∀ l ∈ d.low, ∀ h ∈ e.high,
      (y.zero < z.zero → x.zero - (h-l)/(z.zero-y.zero) ≤ a x.root) ∧
      (z.zero < y.zero → a x.root ≤ x.zero + (h-l)/(y.zero-z.zero))

theorem derive_iff (ps : List Fact) (a : Assignment) :
    (∀ p ∈ derive ps, p.2.allows (a p.1)) ↔ Exhaustive ps a := by
  rw [all_groups]
  simp only [bounds_iff,pairs_iff]
  constructor
  · intro all x y z d e left right same l low h high
    have lo : column y d ∈ columns ps x y.root := columns_iff.mpr
      ⟨y,d,left,rfl,rfl,by simp [Option.mem_def.mp low]⟩
    have hi : column z e ∈ columns ps x y.root := columns_iff.mpr
      ⟨z,e,right,same.symm,rfl,by simp [Option.mem_def.mp high]⟩
    obtain ⟨forward,back⟩ := all x y.root
    constructor
    · intro lt
      have q : x.zero - a x.root ≤ (h-l)/(z.zero-y.zero) := forward _ lo _ hi lt l low h high
      omega
    · intro lt
      have q := back _ (List.mem_map_of_mem lo) _ (List.mem_map_of_mem hi)
        (by simp [column,Column.flip,lt]) l low h high
      simp only [Column.flip,column] at q
      rw [show -z.zero - -y.zero = y.zero - z.zero by omega] at q
      omega
  · intro all x j
    constructor
    · intro c h b k lt l lo u hi
      obtain ⟨y,d,first,r,rfl,_⟩ := columns_iff.mp h
      obtain ⟨z,e,second,t,rfl,_⟩ := columns_iff.mp k
      have q := (all _ _ _ _ _ first second (r.trans t.symm) l lo u hi).1 lt
      dsimp only; omega
    · intro c h b k lt l lo u hi
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp k
      obtain ⟨y,d,first,r,rfl,_⟩ := columns_iff.mp hc
      obtain ⟨z,e,second,t,rfl,_⟩ := columns_iff.mp hb
      simp only [Column.flip] at lt ⊢
      have q := (all _ _ _ _ _ first second (r.trans t.symm) l lo u hi).2 (by omega)
      rw [show -z.zero - -y.zero = y.zero - z.zero by omega]
      omega

-- A common shift in all output values cancels from every secant.
-- The shift may depend on the assignment itself.
def shifted (a : Assignment) (t : Int) (p : Fact) := p.2.allows (value p.1 a - t)

private theorem observed_ok {a : Assignment} {t : Int} (ok : ∀ p ∈ ps, shifted a t p)
    (hit : observed ps x y d) : d.allows (sample (a x.root) x.zero (a y.root) y.zero - t) := by
  rcases hit with left | right
  · simpa [shifted,value,Axis.view,AffineView.View.eval,sample] using ok _ left
  · simpa [shifted,value,Axis.view,AffineView.View.eval,sample,Int.mul_comm] using ok _ right

theorem shifted_ok {a : Assignment} {t : Int} (ok : ∀ p ∈ ps, shifted a t p)
    (hit : (i,d) ∈ derive ps) : d.allows (a i) := by
  apply (derive_iff ps a).mpr _ _ hit
  intro x y z d e left right same l lo h hi
  have low := (observed_ok ok left).1 l lo
  have high := (observed_ok ok right).2.1 h hi
  rw [← same] at high
  have lo' : l+t ≤ sample (a x.root) x.zero (a y.root) y.zero := by omega
  have hi' : sample (a x.root) x.zero (a y.root) z.zero ≤ h+t := by omega
  rw [show h-l = (h+t)-(l+t) by omega]
  exact ⟨fun lt => lower lt lo' hi',fun lt => upper lt hi' lo'⟩

theorem derive_ok {a : Assignment} (ok : ∀ p ∈ ps, holds a p)
    (hit : (i,d) ∈ derive ps) : d.allows (a i) := by
  apply shifted_ok (t:=0) _ hit
  simpa [shifted,holds] using ok

-- When one root is ready, consume its own columns without publishing
-- the opposite slopes until their suppliers have also been processed.
theorem columns_ok {a : Assignment} (ok : ∀ p ∈ ps, holds a p) (x : Axis) (j : Nat) :
    (bounds x.zero (columns ps x j)).allows (a x.root) := by
  apply (all_groups ps a).mp _ x j
  rintro ⟨i,d⟩ hit
  exact derive_ok ok hit

-- A reflected upper observation becomes the strongest lower one.
-- At its offset the other direction supplies the missing endpoint.
#guard
  let u := (2:Int)^270+1
  let x : Axis := ⟨7,u⟩
  let y : Axis := ⟨9,0⟩
  let z : Axis := ⟨9,2⟩
  let lo := ProductBounds.observe 9 7 ⟨false,0⟩ ⟨true,u⟩ ⟨none,some (-3000003),[]⟩
  let hi : Fact := ((x,y),⟨some 1,some 3000003,[]⟩)
  let both : Fact := ((z,x),⟨some 2999997,some 2999997,[]⟩)
  let other : Fact := ((x,⟨10,2⟩),⟨none,some 0,[]⟩)
  let endpoints := fun ps => (derive ps).map fun (i,d) => (i,d.low,d.high)
  endpoints [lo,hi,other] == [] &&
  endpoints [both,lo] == [(7,some (u+3),none)] &&
  endpoints [lo,other,both,hi,lo] == [(7,some (u+3),some (u+3))]

-- The lower point at 1 is discarded. The minimum tangent starts at
-- the interior point (3,50) and divides 15 by 2.
#guard
  let d := bounds 0 [⟨5,none,some 65⟩,⟨1,some (-20),none⟩,⟨0,some 0,none⟩,
    ⟨2,some 40,none⟩,⟨4,some 50,none⟩,⟨3,some 50,none⟩]
  d.low == some (-7) && d.high.isNone

-- Integer rounding in opposite directions exposes a contradiction.
#guard
  let d := bounds 0 [⟨0,some 8,some 8⟩,⟨3,some 1,some 1⟩]
  d.low == some 3 && d.high == some 2

#print axioms columns_ok
#print axioms columns_iff
#print axioms derive_iff
#print axioms shifted_ok
#print axioms derive_ok
end No.ProductBounds.Secants
