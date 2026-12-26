import OpenLawPlanSound
import OpenLawPath

/- Keep a slot for every terminal path, including a zero digit for
   each fixed subtree. The caller tape can still omit these digits. -/
namespace No.OpenLaw.Menu
set_option autoImplicit false
open Explicit (Raw)
open ChoiceTape (Within)

def fields : Menu → List (List Raw)
  | .fixed x => [[x]]
  | .row xs .. => [xs]
  | .both l r => l.fields ++ r.fields

abbrev widths (m : Menu) := m.fields.map List.length

def rowAt : Menu → Path → Option Nat
  | .fixed _, [] | .row .., [] => some 0
  | .both l _, true::p => l.rowAt p
  | .both l r, false::p => (r.rowAt p).map (l.fields.length + ·)
  | _,_ => none

def choices : Menu → Raw → Option (List Nat)
  | .fixed x,t => if t = x then some [0] else none
  | .row xs ..,t => return [← xs.idxOf? t]
  | .both l r,.pair x y => return (← l.choices x) ++ (← r.choices y)
  | _,_ => none

private def readFields : Menu → List Nat → Option (Raw × List Nat)
  | .fixed x,0::js => some (x,js)
  | .row xs ..,j::js => return (← xs[j]?,js)
  | .both l r,js => do
    let (x,rest) ← readFields l js
    let (y,tail) ← readFields r rest
    return (.pair x y,tail)
  | _,_ => none

def construct (m : Menu) (js : List Nat) : Option Raw := do
  let (t,[]) ← readFields m js | none
  return t

variable {m : Menu} {t : Raw} {js : List Nat} {p : Path} {i : Nat} {items : List Raw}

theorem width_pos (m : Menu) : ∀ n ∈ m.widths, 0 < n := by
  induction m with
  | fixed => simp [widths,fields]
  | row xs many _ => simpa [widths,fields] using show 0 < xs.length by omega
  | both l r hl hr =>
    intro n h
    rw [widths,fields,List.map_append,List.mem_append] at h
    exact h.elim (hl n) (hr n)

private theorem recover (hit : m.choices t = some js) :
    m.Allows t ∧ Within m.widths js ∧ ∀ tail, readFields m (js ++ tail) = some (t,tail) := by
  induction m generalizing js t with
  | fixed =>
    simp [choices] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨rfl,.cons (by simp) .nil,fun _ => rfl⟩
  | row xs many nd =>
    obtain ⟨allowed,fit,back⟩ := located (m := .row xs many nd) hit
    refine ⟨allowed,fit,fun tail => ?_⟩
    specialize back tail
    generalize js ++ tail = rest at back ⊢
    cases rest <;> exact back
  | both l r hl hr =>
    cases t <;> try contradiction
    simp [choices,Option.bind_eq_some_iff] at hit
    obtain ⟨is,a,ks,b,rfl⟩ := hit
    obtain ⟨left,lc,lt⟩ := hl a
    obtain ⟨right,rc,rt⟩ := hr b
    refine ⟨⟨left,right⟩,?_,fun _ => by simp [readFields,lt,rt]⟩
    rw [widths,fields,List.map_append]
    exact lc.append rc

theorem chosen (hit : m.choices t = some js) : m.Allows t ∧ Within m.widths js :=
  ⟨(recover hit).1,(recover hit).2.1⟩

theorem choices_iff : (m.choices t).isSome ↔ m.Allows t := by
  refine Option.isSome_iff_exists.trans ⟨fun ⟨_,h⟩ => (chosen h).1,?_⟩
  intro ok
  induction m generalizing t with
  | fixed => obtain rfl := ok; exact ⟨[0],by simp [choices]⟩
  | row xs many nd => exact ranked (m := .row xs many nd) ok
  | both l r hl hr =>
    cases t <;> try contradiction
    obtain ⟨left,right⟩ := ok
    obtain ⟨is,a⟩ := hl left
    obtain ⟨ks,b⟩ := hr right
    exact ⟨is++ks,by simp [choices,a,b]⟩

theorem realized (fit : Within m.widths js) : ∃ t, m.choices t = some js := by
  induction m generalizing js with
  | fixed x =>
    change Within [1] js at fit
    cases fit with
    | cons lt tail =>
      cases tail
      cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
      exact ⟨x,by simp [choices]⟩
  | row xs many nd => exact offered (m := .row xs many nd) fit
  | both l r hl hr =>
    rw [widths,fields,List.map_append] at fit
    obtain ⟨is,ks,rfl,left,right⟩ := Within.append_iff.mp fit
    obtain ⟨x,a⟩ := hl left
    obtain ⟨y,b⟩ := hr right
    exact ⟨.pair x y,by simp [choices,a,b]⟩

theorem construct_iff (fit : Within m.widths js) : m.construct js = some t ↔ m.choices t = some js := by
  have back : ∀ {x}, m.choices x = some js → m.construct js = some x := by
    intro x h
    have eq := (recover h).2.2 []
    rw [List.append_nil] at eq
    simp [construct,eq]
  refine ⟨fun done => ?_,back⟩
  obtain ⟨x,hit⟩ := realized fit
  cases Option.some.inj ((back hit).symm.trans done)
  exact hit

theorem rowAt_lt (atRow : m.rowAt p = some i) : i < m.fields.length := by
  induction m generalizing p i with
  | fixed | row =>
    cases p <;> simp [rowAt] at atRow
    simp [atRow,fields]
  | both l r hl hr =>
    cases p with
    | nil => contradiction
    | cons side p =>
      simp only [fields,List.length_append]
      cases side
      · simp [rowAt] at atRow
        obtain ⟨j,h,rfl⟩ := atRow
        exact Nat.add_lt_add_left (hr h) _
      · exact Nat.lt_add_right _ (hl atRow)

theorem slot_selected (hit : m.choices t = some js) (atRow : m.rowAt p = some i)
    (atTable : m.fields[i]? = some items) :
    ∃ j, js[i]? = some j ∧ select p t = items[j]? := by
  induction m generalizing t js p i with
  | fixed =>
    cases p <;> try contradiction
    cases Option.some.inj atRow
    cases Option.some.inj atTable
    simp [choices] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨0,rfl,rfl⟩
  | row xs many nd =>
    cases p <;> try contradiction
    cases Option.some.inj atRow
    cases Option.some.inj atTable
    have back := (located (m := .row items many nd) hit).2.2 []
    simp [choices,Option.bind_eq_some_iff] at hit
    obtain ⟨j,_,rfl⟩ := hit
    simp [consume,Option.bind_eq_some_iff] at back
    exact ⟨j,rfl,back.symm⟩
  | both l r hl hr =>
    cases t <;> try contradiction
    simp [choices,Option.bind_eq_some_iff] at hit
    obtain ⟨is,a,ks,b,rfl⟩ := hit
    have len : is.length = l.fields.length := by
      simpa [widths] using (chosen a).2.length_eq
    rw [fields] at atTable
    cases p with
    | nil => contradiction
    | cons side p =>
      cases side
      · simp [rowAt] at atRow
        obtain ⟨k,h,rfl⟩ := atRow
        rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at atTable
        obtain ⟨j,d,e⟩ := hr b h atTable
        exact ⟨j,by rw [List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,d],e⟩
      · have lt := rowAt_lt (m := l) (p := p) atRow
        rw [List.getElem?_append_left lt] at atTable
        obtain ⟨j,d,e⟩ := hl a atRow atTable
        exact ⟨j,by rw [List.getElem?_append_left (by omega),d],e⟩

#print axioms width_pos
#print axioms choices_iff
#print axioms chosen
#print axioms realized
#print axioms construct_iff
#print axioms rowAt_lt
#print axioms slot_selected
end No.OpenLaw.Menu
