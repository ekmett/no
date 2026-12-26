import LFSyntax
import CompareText
import BoundaryPlan

/- The source reader maps displayed arguments to physical wires and
   checks their sorts. Making a wire public replaces its slot in place.
   Its defining gates and all references keep their original addresses. -/
namespace No.PublicValues
open Record

abbrev Claims := List (Nat × Int)
abbrev Pins := List (Nat × Nat)

def Distinct (pins : Pins) := (pins.map Prod.fst).Nodup

instance (pins : Pins) : Decidable (Distinct pins) := by unfold Distinct; infer_instance

def Valid (P : Plan) (pins : Pins) :=
  Distinct pins ∧ ∀ p ∈ pins, P.slots[p.1]? = some none ∧ p.2 < 2^P.width

instance (P : Plan) (pins : Pins) : Decidable (Valid P pins) := by
  unfold Valid
  infer_instance

def Matches (pins : Pins) (ws : List Nat) :=
  ∀ p ∈ pins, values ws p.1 = p.2

def specialize (P : Plan) (pins : Pins) : Plan :=
  let m := Std.HashMap.ofList pins
  { P with slots := P.slots.mapIdx fun i slot => m[i]?.orElse fun _ => slot }

structure Case where
  shown : Claims
  named : List (String × Int)
  deriving DecidableEq

-- Preserve declaration names, and convert displayed argument numbers
-- from one-based case syntax to zero-based positions.
private def entry (field : String) : Option (Sum Nat String × Int) := do
  let [arg,value] := field.splitOn "=" | failure
  guard (value.length ≤ 160)
  let n ← value.toInt?
  guard (!value.startsWith "-" || n < 0)
  match TextRecord.number arg with
  | some 0 => failure
  | some (i+1) => return (.inl i,n)
  | none =>
    guard (LFSyntax.identifier arg && arg.front.isLower)
    return (.inr arg,n)

def parseCase (text : String) : Option Case := do
  guard (text.utf8ByteSize ≤ 262144)
  let [line] := TextRecord.lines text | failure
  let fields := (line.split Char.isWhitespace).filter (!·.isEmpty)
  guard (0 < fields.length ∧ fields.length ≤ 4096)
  let mut shown := []
  let mut named := []
  for field in fields do
    match ← entry field with
    | (.inl i,n) => shown := (i,n)::shown
    | (.inr k,n) => named := (k,n)::named
  return ⟨shown.reverse,named.reverse⟩

def parse (text : String) : Option Claims := do
  let c ← parseCase text
  guard c.named.isEmpty
  return c.shown

theorem positional {text : String} {xs : Claims} :
    parse text = some xs ↔ parseCase text = some ⟨xs,[]⟩ := by
  cases h : parseCase text with
  | none => simp [parse,h]
  | some c =>
    cases c
    simp [parse,h,guard,Option.bind_eq_some_iff,and_comm]

-- Both the source plan and its comparison expansion must fit the
-- ordinary readers. Profile checks still apply to the new statement.
def render (P : Plan) (pins : Pins) : Option String := do
  guard (P.width ≤ 512 ∧ P.slots.length ≤ 4096 ∧ P.gates.length ≤ 16384 ∧
    pins.length ≤ P.slots.length)
  guard (Valid P pins)
  let plan := specialize P pins
  let text := Compare.render plan
  guard (TextRecord.decodePlan text = some plan ∧ Compare.supported plan = true)
  return text

variable {P : Plan} {pins : Pins} {xs ws : List Nat}

theorem render_ok {text : String} (ok : render P pins = some text) :
    Valid P pins ∧ Distinct pins ∧ text = Compare.render (specialize P pins) ∧
    TextRecord.decodePlan text = some (specialize P pins) ∧
    Compare.supported (specialize P pins) = true := by
  simp [render,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,v,h,rfl⟩ := ok
  exact ⟨v,v.1,rfl,h⟩

theorem pinned (ok : Valid P pins) {i n : Nat} (mem : (i,n) ∈ pins) :
    (specialize P pins).slots[i]? = some (some n) := by
  have nd : pins.Pairwise (fun a b => (a.1 == b.1) = false) := by
    simpa only [Distinct,List.Nodup,List.pairwise_map,beq_eq_false_iff_ne] using ok.1
  simp only [specialize,List.getElem?_mapIdx,(ok.2 _ mem).1,
    Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true i) nd mem]
  rfl

theorem unchanged {i : Nat} (miss : i ∉ pins.map Prod.fst) :
    (specialize P pins).slots[i]? = P.slots[i]? := by
  have skip : (pins.map Prod.fst).contains i = false := by simpa using miss
  simp only [specialize,List.getElem?_mapIdx,Std.HashMap.getElem?_ofList_of_contains_eq_false skip]
  cases P.slots[i]? <;> rfl

-- Exactly one full-record entry disappears per distinct pin. No
-- assumption on whether the wire is a gate destination is needed.
theorem count (ok : Valid P pins) :
    (specialize P pins).slots.count none + pins.length = P.slots.count none := by
  induction pins with
  | nil =>
    have eq : (specialize P []).slots = P.slots :=
      List.ext_getElem? (fun _ => unchanged (by simp))
    rw [eq,List.length_nil,Nat.add_zero]
  | cons p ps ih =>
    rcases p with ⟨i,n⟩
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp (show (i :: ps.map Prod.fst).Nodup from ok.1)
    have smaller : Valid P ps := ⟨tail,fun q mem => ok.2 q (List.mem_cons_of_mem _ mem)⟩
    have available : (specialize P ps).slots[i]? = some none :=
      (unchanged fresh).trans (ok.2 _ List.mem_cons_self).1
    obtain ⟨inside,fixed⟩ := List.getElem?_eq_some_iff.mp available
    have eq : (specialize P ((i,n)::ps)).slots = (specialize P ps).slots.set i (some n) := by
      apply List.ext_getElem?
      intro j
      by_cases same : i = j
      · subst j; rw [List.getElem?_set_self inside]; exact pinned ok List.mem_cons_self
      rw [List.getElem?_set_ne same]
      by_cases seen : j ∈ ps.map Prod.fst
      · obtain ⟨⟨k,v⟩,hit,rfl⟩ := List.mem_map.mp seen
        exact (pinned ok (List.mem_cons_of_mem _ hit)).trans (pinned smaller hit).symm
      · rw [unchanged (show j ∉ (((i,n)::ps : Pins).map Prod.fst) by simp [Ne.symm same,seen]),
          unchanged seen]
    have pos : 0 < (specialize P ps).slots.count none :=
      List.count_pos_iff.mpr (List.mem_of_getElem? available)
    rw [eq,List.count_set inside,fixed,List.length_cons]
    have h := ih smaller
    simp only [beq_self_eq_true,if_true]
    change _ - 1 + 0 + _ = _
    omega

private def Fits (slots : Slots) (ws : List Nat) :=
  ws.length = slots.length ∧ ∀ i n, slots[i]? = some (some n) → values ws i = n

private theorem collect {slots : Slots} {data : List Nat} (h : Binds slots data ws) :
    Boundary.collect slots ws = data := by
  induction h <;> simp_all [Boundary.collect]

private theorem bind {slots : Slots} (h : Fits slots ws) :
    Binds slots (Boundary.collect slots ws) ws := by
  induction slots generalizing ws with
  | nil => rw [List.eq_nil_of_length_eq_zero h.1]; exact .nil
  | cons s slots ih =>
    cases ws with
    | nil => exact Nat.noConfusion h.1
    | cons x ws =>
      have tail : Fits slots ws := by
        refine ⟨Nat.succ.inj h.1,fun i n eq => ?_⟩
        simpa [values] using h.2 (i+1) n eq
      cases s with
      | none => exact .variableSlot (ih tail)
      | some n =>
        have fixed : x = n := by simpa [values] using h.2 0 n rfl
        subst x
        exact .constant (ih tail)

private theorem fits_iff (ok : Valid P pins) :
    Fits (specialize P pins).slots ws ↔ Fits P.slots ws ∧ Matches pins ws := by
  have size : (specialize P pins).slots.length = P.slots.length := List.length_mapIdx
  constructor
  · intro h
    refine ⟨⟨h.1.trans size,fun i n eq => ?_⟩,fun p mem => h.2 _ _ (pinned ok mem)⟩
    apply h.2
    rw [unchanged,eq]
    intro used
    obtain ⟨⟨i,k⟩,hit,rfl⟩ := List.mem_map.mp used
    have clash := (ok.2 _ hit).1
    simp [eq] at clash
  · rintro ⟨h,agrees⟩
    refine ⟨h.1.trans size.symm,fun i n eq => ?_⟩
    by_cases used : i ∈ pins.map Prod.fst
    · obtain ⟨⟨i,k⟩,hit,rfl⟩ := List.mem_map.mp used
      obtain rfl := Option.some.inj (Option.some.inj ((pinned ok hit).symm.trans eq))
      exact agrees _ hit
    · rw [unchanged used] at eq
      exact h.2 i n eq

private def checked (P : Plan) (xs : List Nat) : Option (List Nat) := do
  let ws ← prepare P xs
  guard (P.gates.all (test (values ws)))
  return ws

-- Full records contain only variable slots. Always convert through the
-- same checked physical vector, including intermediate results.
def project (P : Plan) (pins : Pins) (xs : List Nat) : Option (List Nat) := do
  guard (Valid P pins)
  let ws ← checked P xs
  let v := values ws
  guard (pins.all fun p => v p.1 == p.2)
  return Boundary.collect (specialize P pins).slots ws

def restore (P : Plan) (pins : Pins) (ys : List Nat) : Option (List Nat) := do
  guard (Valid P pins)
  let ws ← checked (specialize P pins) ys
  return Boundary.collect P.slots ws

variable {ys : List Nat}

private theorem checked_iff :
    checked P xs = some ws ↔ prepare P xs = some ws ∧ Record.check P xs = true := by
  cases h : prepare P xs <;> simp [checked,h,Record.check,guard,Option.bind_eq_some_iff,and_comm]

private theorem accept_iff :
    checked P xs = some ws ↔
      Fits P.slots ws ∧ Boundary.collect P.slots ws = xs ∧ InRange P ws ∧ Accept P.gates (values ws) := by
  rw [checked_iff]
  constructor
  · rintro ⟨ready,yes⟩
    obtain ⟨bound,fit⟩ := prepare_iff.mp ready
    simp only [Record.check,ready,List.all_eq_true,test_iff] at yes
    exact ⟨⟨bound.width,fun _ _ hit => bound.literal hit⟩,collect bound,fit,yes⟩
  · rintro ⟨h,rfl,fit,yes⟩
    exact ⟨prepare_iff.mpr ⟨bind h,fit⟩,Record.check_iff.mpr ⟨ws,bind h,fit,yes⟩⟩

private theorem project_spec (ok : Valid P pins) :
    project P pins xs = some ys ↔
      ∃ ws, checked P xs = some ws ∧ Matches pins ws ∧
        Boundary.collect (specialize P pins).slots ws = ys := by
  simp [project,ok,guard,Matches,Option.bind_eq_some_iff,List.all_eq_true]

theorem projected (ok : Valid P pins) (hit : project P pins xs = some ys) :
    ys.length + pins.length = xs.length ∧
    ∃ ws, prepare P xs = some ws ∧ prepare (specialize P pins) ys = some ws := by
  obtain ⟨w,checked,agrees,rfl⟩ := (project_spec ok).mp hit
  have ready := (checked_iff.mp checked).1
  obtain ⟨fit,_,range,_⟩ := accept_iff.mp checked
  have specialized := bind ((fits_iff ok).mpr ⟨fit,agrees⟩)
  refine ⟨?_,w,ready,prepare_iff.mpr ⟨specialized,range⟩⟩
  rw [Compare.count specialized,Compare.count (prepare_iff.mp ready).1,count ok]

theorem project_some (ok : Valid P pins) :
    (project P pins xs).isSome = true ↔
      Record.check P xs = true ∧ ∃ ws, prepare P xs = some ws ∧ Matches pins ws := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨ws,good,values,_⟩ := (project_spec ok).mp hit
    exact ⟨(checked_iff.mp good).2,ws,(checked_iff.mp good).1,values⟩
  · rintro ⟨yes,ws,ready,values⟩
    exact ⟨_,(project_spec ok).mpr ⟨ws,checked_iff.mpr ⟨ready,yes⟩,values,rfl⟩⟩

theorem roundtrip (ok : Valid P pins) :
    project P pins xs = some ys ↔ restore P pins ys = some xs := by
  rw [project_spec ok]
  simp only [restore,guard,if_pos ok,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq]
  apply exists_congr
  intro w
  rw [accept_iff,accept_iff,fits_iff ok]
  change (_ ∧ _ ∧ _) ↔ (((_ ∧ _) ∧ _ ∧ InRange P w ∧ Accept P.gates (values w)) ∧ _)
  grind

theorem restore_some (ok : Valid P pins) :
    (restore P pins ys).isSome = true ↔ Record.check (specialize P pins) ys = true := by
  simp only [Option.isSome_iff_exists,restore,guard,if_pos ok,pure,
    Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,checked_iff]
  constructor
  · rintro ⟨_,_,⟨_,yes⟩,_⟩
    exact yes
  · intro yes
    obtain ⟨w,bound,fit,_⟩ := Record.check_iff.mp yes
    exact ⟨_,w,⟨prepare_iff.mpr ⟨bound,fit⟩,yes⟩,rfl⟩

theorem project_iff (ok : Valid P pins) :
    project P pins xs = some ys ↔
      restore P pins ys = some xs ∧ Record.check (specialize P pins) ys = true := by
  rw [roundtrip ok]
  exact ⟨fun h => ⟨h,(restore_some ok).mp (Option.isSome_iff_exists.mpr ⟨_,h⟩)⟩,And.left⟩

theorem check_iff (ok : Valid P pins) :
    Record.check (specialize P pins) ys = true ↔
      ∃ xs, restore P pins ys = some xs ∧ Record.check P xs = true ∧
        ∃ ws, prepare P xs = some ws ∧ Matches pins ws := by
  rw [← restore_some ok,Option.isSome_iff_exists]
  exact exists_congr fun _ => ⟨fun h => ⟨h,(project_some ok).mp
    (Option.isSome_iff_exists.mpr ⟨_,(roundtrip ok).mpr h⟩)⟩,And.left⟩

#guard parse "  2=001\t1=-2\n" == some [(1,1),(0,-2)]
#guard ["", "0=4", "1=-0", "1=4 2", "1=2\n2=4", "1=3=4"].all (parse · |>.isNone)

-- The result of the scale is now public. Both the multiplication
-- defining it and the subsequent use of the original operand stay live.
#guard Id.run do
  let p : Plan := ⟨16,[none,some 2,none,none],[.mul 0 1 2,.add 2 0 3]⟩
  let shown := [(2,6)]
  let some text := render p shown | return false
  return decide (TextRecord.decodePlan text =
    some {p with slots := [none,some 2,some 6,none]}) &&
    project p shown [3,6,9] == some [3,9] && restore p shown [3,9] == some [3,6,9] &&
    (project p shown [2,4,6]).isNone && (restore p shown [2,8]).isNone &&
    (restore p shown [3,8]).isNone && (render p [(1,2)]).isNone &&
    (render p [(0,3),(0,3)]).isNone && (render p [(3,65536)]).isNone &&
    (render p [(0,3),(2,6),(3,9)]).isNone

#print axioms render_ok
#print axioms projected
#print axioms project_some
#print axioms roundtrip
#print axioms restore_some
#print axioms check_iff
end No.PublicValues
