import LimbLayout
import LimbEmit
import LimbWidthChoice
import ModuleFrameRound

/- Preserve the original plan text, including whitespace and the final
   newline if present. Count physical output cells before expanding them. -/
namespace No.LimbSuffix

private def splitWords (ws : List Nat) :=
  ws.flatMap fun w => [w % 2^240, w / 2^240]

def words (text : String) :=
  let ws := Compare.publicData text
  splitWords ws ++ [ws.length, 2]

def slots (text : String) : Record.Slots := (words text).map some

private theorem split_length (ws : List Nat) : (splitWords ws).length = 2*ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih => simp [splitWords] at *; omega

theorem length (text : String) :
    (slots text).length = 2*((text.utf8ByteSize + 30)/31) + 2 := by
  simp [slots,words,split_length,ModuleFrame.public_length]

theorem words_bound {text : String} (bound : text.utf8ByteSize ≤ 262144) :
    ∀ x ∈ words text, x < 2^240 := by
  simp only [words,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
    false_implies,forall_const,and_true,ModuleFrame.public_length]
  refine ⟨?_,by omega,by decide⟩
  intro x hx
  obtain ⟨w,hw,hit⟩ := List.mem_flatMap.mp hx
  have := ModuleFrame.public_bound text w hw
  simp at hit
  omega

theorem bounded {text : String} (bound : text.utf8ByteSize ≤ 262144) :
    ∀ i ∈ slots text, ∃ n, i = some n ∧ n < 2^240 := by
  intro i hi
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hi
  exact ⟨n,rfl,words_bound bound n hn⟩

end No.LimbSuffix

-- The measured public rendering and the emitted plan share this layout.
namespace No.LimbCompiler
open Record (Plan)
open LimbDigits (count)
open LimbLayout (front boundGates)

def cost (m : Nat) (gs : List Gate) := (gs.map (LimbEmit.cost m)).sum

def blocks (m i : Nat) : List Gate → List Gate
  | [] => []
  | g :: gs => LimbEmit.emit m i g ++ blocks m (i + LimbEmit.cost m g) gs

def rawLayout (text : String) (r : Plan) : Plan :=
  let m := count r.width
  let bank := front r.width r.slots
  ⟨240,bank ++ List.replicate (cost m r.gates) none ++ LimbSuffix.slots text,
    boundGates r.width r.slots ++ blocks m bank.length r.gates⟩

end No.LimbCompiler

namespace No.LimbSuffix
open LimbCompiler (rawLayout)

-- Public lengths for the fixed 117-bit digit layout. The ring plan
-- already includes the wires and gates of the comparison compiler.
def charge (m : Nat) : Nat × Nat → Gate → Option (Nat × Nat) :=
  fun (s,g) op =>
    match op with
    | .eq .. => some (s,g+m)
    | .add .. => some (s+(5*m-4),g+(5*m-3))
    | .mul .. => some (s+(m*m+4*m-4),g+(m*m+m*(m+1)/2+3*m-3))
    | _ => none

def fullCost (text : String) (r : Record.Plan) : Option (Nat × Nat) :=
  let m := (r.width + 116)/117
  let priv := m * r.slots.count none
  let initial := (6 + m*r.slots.length + priv + 2*((text.utf8ByteSize + 30)/31) + 2, priv)
  r.gates.foldlM (init := initial) (charge m)

-- A missing price marks an unsupported gate. Only public resource
-- overflow permits considering another bank.
structure Price where
  sizes : Option (Nat × Nat)
  output : Option (Record.Plan × String)

def Price.overflow (p : Price) : Bool := p.sizes.isSome && p.output.isNone

private def render (text : String) (r : Record.Plan) (sizes : Option (Nat × Nat)) :
    Option (Record.Plan × String) := do
  let (s,g) ← sizes
  guard (s ≤ 4096 ∧ g ≤ 16384)
  let plan := rawLayout text r
  let bytes := Compare.render plan
  guard (bytes.utf8ByteSize ≤ 262144)
  return (plan,bytes)

private def price (text : String) (r : Record.Plan) : Price :=
  let sizes := fullCost text r
  ⟨sizes,render text r sizes⟩

def choose (text : String) (r : Record.Plan) : Record.Plan × Price :=
  let full := price text r
  if full.overflow then
    let q := LimbPrefix.trim r
    if q.slots.length < r.slots.length then (q,price text q) else (r,full)
  else (r,full)

@[inline] def selected (text : String) (r : Record.Plan) := (choose text r).1

theorem selected_keeps (text : String) (r : Record.Plan) :
    LimbPrefix.Keeps r (selected text r) := by
  simp only [selected,choose]
  split
  · split
    · exact LimbPrefix.trim_keeps _
    · exact LimbPrefix.Keeps.refl _
  · exact LimbPrefix.Keeps.refl _

theorem selected_width (text : String) (r : Record.Plan) :
    (selected text r).width = r.width := (selected_keeps text r).w

theorem selected_count (text : String) (r : Record.Plan) :
    (selected text r).slots.count none = r.slots.count none := (selected_keeps text r).count

-- Even one digit needs the fixed pool, retained cells, complements and
-- the whole binding. Rule out impossible banks before width propagation.
def room (text : String) (q : Record.Plan) : Bool :=
  decide (6 + q.slots.length + q.slots.count none + 2*((text.utf8ByteSize+30)/31) + 2 ≤ 4096)

private def resize (text : String) (q : Record.Plan) (sizes : Price) :
    Nat × Price :=
  if sizes.overflow && room text q then
    let w := LimbWidthChoice.width q
    if w < q.width then (w,price text {q with width := w}) else (q.width,sizes)
  else (q.width,sizes)

-- Share the actual public decision between sizing and emission.
def resolve (text : String) (r : Record.Plan) : Record.Plan × Price :=
  let first := choose text r
  let priced := resize text first.1 first.2
  ({first.1 with width := priced.1},priced.2)

@[inline] def effective (text : String) (r : Record.Plan) := (resolve text r).1
@[inline] def cost (text : String) (r : Record.Plan) := (resolve text r).2.sizes

private theorem prefix_price (text : String) (r : Record.Plan) :
    (choose text r).2 = price text (selected text r) := by
  simp only [selected,choose]
  split
  · split <;> rfl
  · rfl

private theorem resolved_price (text : String) (r : Record.Plan) :
    (resolve text r).2 = price text (effective text r) := by
  simp only [effective,resolve,resize]
  split
  · split
    · rfl
    · exact prefix_price text r
  · exact prefix_price text r

theorem cost_selected (text : String) (r : Record.Plan) :
    cost text r = fullCost text (effective text r) :=
  congrArg Price.sizes (resolved_price text r)

theorem output_iff {text : String} {r plan : Record.Plan} {bytes : String} :
    (resolve text r).2.output = some (plan,bytes) ↔
      (∃ s g, cost text r = some (s,g) ∧ s ≤ 4096 ∧ g ≤ 16384) ∧
      plan = rawLayout text (effective text r) ∧ bytes = Compare.render plan ∧
      bytes.utf8ByteSize ≤ 262144 := by
  rw [resolved_price, cost_selected]
  simp [price,render,Option.bind_eq_some_iff,guard]
  grind

theorem effective_slots (text : String) (r : Record.Plan) :
    (effective text r).slots = (selected text r).slots := rfl

theorem effective_gates (text : String) (r : Record.Plan) :
    (effective text r).gates = r.gates := (selected_keeps text r).gates

private theorem cases_width (text : String) (r : Record.Plan) :
    effective text r = selected text r ∨
      effective text r = LimbWidthChoice.narrow (selected text r) ∧
      LimbWidthChoice.width (selected text r) < (selected text r).width := by
  simp only [effective,resolve,selected,resize]
  split
  · split
    · exact .inr ⟨rfl,by assumption⟩
    · exact .inl rfl
  · exact .inl rfl

theorem effective_width_le (text : String) (r : Record.Plan) :
    (effective text r).width ≤ r.width := by
  rw [← selected_width text r]
  rcases cases_width text r with eq | ⟨eq,lt⟩
  · rw [eq]; exact Nat.le_refl _
  · rw [eq]; exact (Nat.le_of_lt lt)

theorem effective_pos (text : String) {r : Record.Plan} (pos : 0 < r.width) :
    0 < (effective text r).width := by
  rcases cases_width text r with eq | ⟨eq,_⟩
  · rwa [eq,selected_width]
  · rw [eq]; exact Nat.lt_of_lt_of_le (by decide : 0 < 16) (LimbWidthChoice.aligned _).1

theorem effective_check (text : String) (r : Record.Plan) (ins : List Nat) :
    Record.check (selected text r) ins = true ↔ Record.check (effective text r) ins = true := by
  rcases cases_width text r with eq | ⟨eq,lt⟩
  · rw [eq]
  · rw [eq]; exact LimbWidthChoice.check_iff (Nat.le_of_lt lt)

theorem effective_literals (text : String) {r : Record.Plan}
    (lit : ∀ k, some k ∈ r.slots → k < 2^r.width) :
    ∀ k, some k ∈ (effective text r).slots → k < 2^(effective text r).width := by
  rcases cases_width text r with eq | ⟨eq,_⟩
  · rw [eq]; exact (selected_keeps text r).literals lit
  · rw [eq]; exact LimbWidthChoice.literals _

private theorem no_overflow {text : String} {r : Record.Plan} {s g : Nat}
    (hit : fullCost text r = some (s,g)) (small : s ≤ 4096) (few : g ≤ 16384)
    (bytes : (Compare.render (rawLayout text r)).utf8ByteSize ≤ 262144) :
    (price text r).overflow = false := by
  simp [Price.overflow,price,render,hit,guard,small,few,bytes]

theorem prefix_preferred {text : String} {r : Record.Plan} {s g : Nat}
    (hit : fullCost text (selected text r) = some (s,g)) (small : s ≤ 4096) (few : g ≤ 16384)
    (bytes : (Compare.render (rawLayout text (selected text r))).utf8ByteSize ≤ 262144) :
    effective text r = selected text r := by
  simp only [effective,resolve,prefix_price,resize,no_overflow hit small few bytes,
    Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rfl

#print axioms effective_check
#print axioms prefix_preferred
#print axioms output_iff

theorem preferred {text : String} {r : Record.Plan} {s g : Nat}
    (hit : fullCost text r = some (s,g)) (small : s ≤ 4096) (few : g ≤ 16384)
    (bytes : (Compare.render (rawLayout text r)).utf8ByteSize ≤ 262144) :
    selected text r = r := by
  simp [selected,choose,no_overflow hit small few bytes]

#print axioms selected_keeps
#print axioms preferred

-- Compare.supported on the already compiled ring plan. Check the
-- cheap size limits before rendering and parsing the intermediate.
def supported (r : Record.Plan) : Bool :=
  r.slots.length ≤ 4096 && r.gates.length ≤ 16384 &&
    decide (TextRecord.decodePlan (Compare.render r) = some r)

theorem supported_compile (p : Record.Plan) :
    supported (Compare.compile p) = Compare.supported p := rfl

def ready (text : String) (r : Record.Plan) : Bool :=
  decide (text.utf8ByteSize ≤ 262144 ∧ 0 < r.width ∧ r.width ≤ 512) && supported r

def admit (text : String) (r : Record.Plan) : Bool :=
  ready text r && (resolve text r).2.output.isSome

theorem admit_valid {text r} (ok : admit text r = true) :
    text.utf8ByteSize ≤ 262144 ∧ 0 < r.width ∧ r.width ≤ 512 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem admit_supported {text p} (ok : admit text (Compare.compile p) = true) :
    Compare.supported p = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2

#print axioms supported_compile
#print axioms admit_supported
#print axioms length
#print axioms words_bound
#print axioms bounded
#print axioms admit_valid

-- Read the suffix from the end. A high part has at most nine bits.
private def join (acc : Record.Slots) : Record.Slots → Option Record.Slots
  | [] => some acc
  | some hi :: some lo :: rest =>
    if lo < 2^240 ∧ hi < 512 then join (some (lo + 2^240*hi) :: acc) rest else none
  | _ => none

def recover (s : Record.Slots) : Option String := do
  let some 2 :: some n :: rest := s.reverse | failure
  guard (n ≤ (262144+30)/31 ∧ 2*n ≤ rest.length)
  let packed ← join [] (rest.take (2*n))
  let text ← ModuleFrame.readWords packed
  guard (text.utf8ByteSize ≤ 262144 ∧
    (slots text).reverse = some 2 :: some n :: rest.take (2*n))
  return text

private theorem join_split (ws : List Nat) (bound : ∀ w ∈ ws, w < 2^249)
    (acc rest : Record.Slots) :
    join acc (((splitWords ws).map some).reverse ++ rest) =
      join (ws.map some ++ acc) rest := by
  induction ws generalizing rest with
  | nil => simp [splitWords]
  | cons w ws ih =>
    obtain ⟨small,tail⟩ := List.forall_mem_cons.mp bound
    rw [show splitWords (w::ws) = w%2^240 :: w/2^240 :: splitWords ws by rfl]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    rw [ih tail,join,if_pos (by omega),Nat.mod_add_div]

theorem recover_ok {text : String} (bound : text.utf8ByteSize ≤ 262144)
    (front : Record.Slots) : recover (front ++ slots text) = some text := by
  have le : (Compare.publicData text).length ≤ (262144+30)/31 := by
    rw [ModuleFrame.public_length]
    omega
  have take (ws : List Nat) :
      (((splitWords ws).map some).reverse ++ front.reverse).take (2*ws.length) =
        ((splitWords ws).map some).reverse := by
    rw [← split_length]
    simp
  have joined : join [] (((splitWords (Compare.publicData text)).map some).reverse) =
      some (Compare.publicWords text) := by
    simpa [join,Compare.publicWords] using
      join_split _ (ModuleFrame.public_bound text) [] []
  simp [recover,slots,words,le,split_length,take,joined,ModuleFrame.words_roundtrip,bound,guard]

theorem recover_iff {s : Record.Slots} {text : String} :
    recover s = some text ↔ text.utf8ByteSize ≤ 262144 ∧ ∃ front, s = front ++ slots text := by
  constructor
  · intro ok
    unfold recover at ok
    split at ok
    · rename_i n rest eq
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,bound,hit⟩ := ok
      refine ⟨bound,(rest.drop (2*n)).reverse,?_⟩
      apply List.reverse_inj.mp
      simp [eq,hit]
    · contradiction
  · rintro ⟨bound,front,rfl⟩
    exact recover_ok bound front

#print axioms recover_ok
#print axioms recover_iff

theorem admit_cost {text r} (ok : admit text r = true) :
    ∃ s g, cost text r = some (s,g) ∧ s ≤ 4096 ∧ g ≤ 16384 := by
  obtain ⟨⟨plan,bytes⟩,hit⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp ok).2
  exact (output_iff.mp hit).1

#print axioms admit_cost

-- A split can fall inside a UTF-8 character. Embedded and trailing NUL
-- bytes must survive the same framing as ordinary source characters.
#guard (List.range 64).all fun n =>
  let s := String.mk (List.replicate n 'a') ++ "🌍\x00λ\r\n\x00"
  recover (none :: some 1 :: slots s) == some s

#guard Id.run do
  let zeros := String.mk (List.replicate 30 '\x00')
  return words zeros == [0,1,1,2] && words (zeros ++ "\x00") == [0,256,1,2] &&
    words "a\n" != words "a" &&
    [[2^240,0,1,2],[0,512,1,2],[511,0,1,2],[353,0,2,2],[353,0,1,1],
      [353,0,354,0,2,2]].all fun ws => (recover (ws.map some)).isNone

#guard Id.run do
  let r : Record.Plan := ⟨240,[none,none,none],[.mul 0 1 2]⟩
  return admit "x" r &&
    !admit "x" { r with gates := [.lt 0 1] } &&
    !admit "x" { r with width := 513 } &&
    !admit "x" { r with slots := List.replicate 700 none }

-- Selection can shorten the arithmetic bank, never the scope or
-- width checks on the original ring.
#guard Id.run do
  let bank := [none, some 3, none, some 6]
  let r : Record.Plan := ⟨512,bank ++ List.replicate 850 (some 9),[.mul 0 1 3]⟩
  let late := { r with slots := r.slots ++ [none] }
  let wide := { r with slots := r.slots ++ [some (2^512)] }
  return (selected "x" r).slots == bank && admit "x" r &&
    !admit "x" late && !admit "x" wide &&
    !admit "x" { r with gates := [.add 0 1 (r.slots.length - 1)] }

end No.LimbSuffix
