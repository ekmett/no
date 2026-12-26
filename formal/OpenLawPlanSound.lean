import OpenLawPlan
import OpenLawAssembly

/- Exact membership and recovery on the ordered component catalogs.
   No traversal of the Cartesian product is required. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open ChoiceTape (Within)
open EventText.CoreReduct (dimensions)
open Index.Dimensions (join Dim)

namespace Menu
variable {m : Menu} {t : Raw} {js : List Nat}

theorem ranked (ok : m.Allows t) : ∃ js, m.positions t = some js := by
  induction m generalizing t with
  | fixed =>
    obtain rfl := ok
    exact ⟨[],by simp [positions]⟩
  | row xs _ nd =>
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp ok
    exact ⟨[i],by simp [positions,ChoiceTape.rank nd hit]⟩
  | both l r hl hr =>
    cases t <;> try contradiction
    obtain ⟨left,right⟩ := ok
    obtain ⟨i,il⟩ := hl left
    obtain ⟨j,jr⟩ := hr right
    exact ⟨i++j,by simp [positions,il,jr]⟩

theorem located (hit : m.positions t = some js) :
    m.Allows t ∧ Within m.bases js ∧ ∀ tail, m.consume (js ++ tail) = some (t,tail) := by
  induction m generalizing t js with
  | fixed =>
    simp [positions] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨rfl,.nil,fun _ => rfl⟩
  | row xs many nd =>
    simp [positions,Option.bind_eq_some_iff] at hit
    obtain ⟨i,pos,rfl⟩ := hit
    have mem : t ∈ xs := by
      apply Classical.byContradiction; intro lost
      rw [List.idxOf?_eq_none_iff.mpr lost] at pos
      contradiction
    obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp mem
    cases Option.some.inj (pos.symm.trans (ChoiceTape.rank nd found))
    exact ⟨mem,.cons (List.getElem?_eq_some_iff.mp found).choose .nil,
      fun _ => by simp [consume,found]⟩
  | both l r hl hr =>
    cases t <;> try contradiction
    simp [positions,Option.bind_eq_some_iff] at hit
    obtain ⟨is,a,ks,b,rfl⟩ := hit
    obtain ⟨left,lc,lt⟩ := hl a
    obtain ⟨right,rc,rt⟩ := hr b
    exact ⟨⟨left,right⟩,lc.append rc,fun _ => by simp [consume,lt,rt]⟩

theorem offered (ok : Within m.bases js) : ∃ t, m.positions t = some js := by
  induction m generalizing js with
  | fixed x =>
    cases ok
    exact ⟨x,by simp [positions]⟩
  | row xs _ nd =>
    cases ok with
    | cons inside tail =>
      cases tail
      rename_i j
      exact ⟨xs[j],by simp [positions,ChoiceTape.rank nd (List.getElem?_eq_getElem inside)]⟩
  | both l r hl hr =>
    obtain ⟨is,ks,rfl,left,right⟩ := Within.append_iff.mp ok
    obtain ⟨x,hit⟩ := hl left
    obtain ⟨y,found⟩ := hr right
    exact ⟨.pair x y,by simp [positions,hit,found]⟩

theorem covered : (m.positions t).isSome ↔ m.Allows t :=
  Option.isSome_iff_exists.trans ⟨fun ⟨_,h⟩ => (located h).1,ranked⟩

theorem inverse (ok : Within m.bases js) :
    m.consume js = some (t,[]) ↔ m.positions t = some js := by
  obtain ⟨x,hit⟩ := offered ok
  have back := (located hit).2.2 []
  rw [List.append_nil] at back
  constructor
  · intro done
    cases Prod.mk.inj (Option.some.inj (back.symm.trans done)) |>.1
    exact hit
  intro found
  simpa using (located found).2.2 []

end Menu

variable {q : Request} {s : Service q} {a : Raw}

theorem Catalog.allows (c : Catalog s a) (t : Raw) : c.menu.Allows t ↔ t ∈ c.terms := by
  unfold menu
  split
  · contradiction
  · rename_i x h; simp [h,Menu.Allows]
  · rename_i x y ys h; simp [Menu.Allows,h]

theorem schedule_ok {provide : Supplier s} {d n fuel left} {m : Menu}
    (hit : schedule provide d n a fuel = some (m,left)) :
    left < fuel ∧ ∀ t, m.Allows t → n.Supplied s a t := by
  induction d,n,a,fuel using schedule.induct generalizing m left with
  | case1 | case2 | case7 =>
    rw [schedule] at hit <;> first | contradiction | assumption
  | case3 =>
    cases hit
    exact ⟨Nat.lt_succ_self _,fun _ allowed => Eq.symm allowed⟩
  | case4 _ _ _ _ l r | case5 _ _ _ _ _ _ l r =>
    rw [schedule] at hit
    obtain ⟨⟨x,i⟩,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨y,j⟩,two,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨first,hl⟩ := l one
    obtain ⟨second,hr⟩ := r _ two
    refine ⟨by omega,?_⟩
    intro t ok
    cases t <;> try contradiction
    obtain ⟨u,v⟩ := ok
    first
    | exact Service.Branch.pair (hl _ u) (hr _ v)
    | exact ⟨hl _ u,hr _ v⟩
  | case6 _ _ _ no =>
    rw [schedule.eq_6 _ _ _ _ no] at hit
    obtain ⟨⟨⟨c,k⟩,spent⟩,_,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact ⟨Nat.lt_succ_of_le spent,fun t ok => c.typed t ((c.allows t).mp ok)⟩

variable {src : EventText.ModuleSource.Source} {c : Constraints src}
    (p : Recipe c) {t : Raw}

theorem Recipe.certified (ok : p.menu.Allows t) : Certified c t := by
  obtain ⟨_,hit⟩ := p.origin
  exact c.assemble ((schedule_ok hit).2 t ok)

#print axioms Menu.inverse
#print axioms schedule_ok
#print axioms Recipe.certified

open EventText (closeLams)
open EventText.CoreReduct (extent)

private theorem max_bound (xs : List Raw) (start : Dim) :
    let d := xs.foldl (fun d t => (max d.1 (dimensions t).1,max d.2 (dimensions t).2)) start
    (start.1 ≤ d.1 ∧ start.2 ≤ d.2) ∧
    ∀ y ∈ xs, (dimensions y).1 ≤ d.1 ∧ (dimensions y).2 ≤ d.2 := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.forall_mem_cons]
    obtain ⟨⟨a,b⟩,rest⟩ :=
      ih (max start.1 (dimensions x).1,max start.2 (dimensions x).2)
    exact ⟨⟨(Nat.max_le.mp a).1,(Nat.max_le.mp b).1⟩,
      ⟨(Nat.max_le.mp a).2,(Nat.max_le.mp b).2⟩,rest⟩

theorem Menu.fits {m : Menu} (ok : m.Allows t) :
    (dimensions t).1 ≤ m.bound.1 ∧ (dimensions t).2 ≤ m.bound.2 := by
  induction m generalizing t with
  | fixed => cases ok; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | row xs _ _ => exact (max_bound xs (0,0)).2 t ok
  | both l r hl hr =>
    cases t <;> try contradiction
    obtain ⟨left,right⟩ := ok
    obtain ⟨x,i⟩ := hl left
    obtain ⟨y,j⟩ := hr right
    exact ⟨Nat.succ_le_succ (Nat.add_le_add x y),Nat.succ_le_succ (Nat.max_le.mpr ⟨Nat.le_trans i (Nat.le_max_left ..),Nat.le_trans j (Nat.le_max_right ..)⟩)⟩

private theorem extent_lams (n d : Nat) (x : Raw) :
    extent [] d (closeLams n x) = ((dimensions x).1+n,(dimensions x).2+n) := by
  induction n generalizing d with
  | zero =>
    rw [closeLams]
    have eq := EventText.CoreReduct.size_exact [] x 0 d
    rwa [← Eliminators.serial_parallel,Eliminators.serial,List.map_nil] at eq
  | succ n ih => rw [closeLams,extent,ih]; rfl

theorem Recipe.fits (ok : p.menu.Allows t) :
    let x := closeLams c.frame.binders.length t
    (dimensions x).1 ≤ 32768 ∧ (dimensions x).2 ≤ 256 := by
  obtain ⟨u,v⟩ := Menu.fits ok
  obtain ⟨size,depth⟩ := p.bounded
  dsimp only [dimensions]
  rw [extent_lams]
  exact ⟨Nat.le_trans (Nat.add_le_add_right u _) size,Nat.le_trans (Nat.add_le_add_right v _) depth⟩

#print axioms Recipe.fits
end No.OpenLaw
