import LFFields
import SignedText
import DecimalDigits

/- Input suffixes consume LF ticks on the ASCII magnitude digits in
   source order. This phase can spend the last available tick even
   though the enclosing answer trial requires positive fuel at exit. -/
namespace No.InputCharge
open SignedText

def widths (d : Application) (vs : Array Int) :=
  (d.hidden vs).toList.map fun z => (toString z.natAbs).length

def count (d vs) := (widths d vs).sum

def visitsAt (start : Nat) : List Nat → List Nat
  | [] => []
  | k::ks => List.replicate k start ++ visitsAt (start+1) ks

def visits (d vs) := visitsAt 0 (widths d vs)

private theorem visits_size (ks : List Nat) (i : Nat) : (visitsAt i ks).length = ks.sum := by
  induction ks generalizing i <;> simp [visitsAt, *]

theorem visits_length (d vs) : (visits d vs).length = count d vs :=
  visits_size _ _

theorem visits_eq {d a b} (eq : widths d a = widths d b) : visits d a = visits d b := by
  rw [visits,visits,eq]

abbrev claim := SignedText.shownText
abbrev suffix := SignedText.inputSuffix

theorem suffix_eq (p : Problem) (vs : Array Int) :
    certificate p vs = claim p vs ++ suffix p.call vs := rfl

def fields (xs : List Int) :=
  xs.flatMap fun z =>
    if z < 0 then ["-",toString z.natAbs] else [toString z.natAbs]

private theorem numeral (z : Int) :
    (toString z.natAbs).isEmpty = false ∧
    ∀ c ∈ (toString z.natAbs).data, c.isDigit = true := by
  have h := DecimalText.read_nat z.natAbs
  unfold String.toNat? at h
  split at h <;> try contradiction
  rename_i checked
  simp [String.isNat] at checked
  exact ⟨checked.1,(DecimalText.decimal z.natAbs).1⟩

private def words (xs : List Int) := xs.map fun z => (decide (z < 0),toString z.natAbs)

private theorem valid (xs) : ∀ t ∈ words xs,
    t.2.isEmpty = false ∧ ∀ c ∈ t.2.data, c.isDigit = true := by
  intro t mem
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
  exact numeral z

private theorem chars (xs) :
    (words xs).flatMap (fun t => ' ' :: (if t.1 then '-'::t.2.data else t.2.data)) =
      DecimalText.spaced (xs.map DecimalText.signed) := by
  have rendered (z : Int) : (DecimalText.signed z).data =
      if z < 0 then '-'::(toString z.natAbs).data else (toString z.natAbs).data := by
    rw [DecimalText.signed]; split <;> rfl
  simp [DecimalText.spaced,words,List.flatMap_map,rendered]

private theorem suffix_info (d : Application) (vs : Array Int) :
    LFSyntax.tokens (suffix d vs) =
      (if (d.hidden vs).isEmpty then []
       else "%inputs" :: fields (d.hidden vs).toList ++ [";"]) ∧
      LFSyntax.Following (suffix d vs) := by
  let xs := (d.hidden vs).toList
  have ok := LFSyntax.signed_directive _ (valid xs)
  rw [suffix,SignedText.inputSuffix]
  split
  · exact ⟨LFSyntax.tokens_empty,LFSyntax.after_empty⟩
  · next nonempty =>
    have neq : xs ≠ [] := by simpa [xs,Array.isEmpty] using nonempty
    have spell : ("\n%inputs " ++ String.intercalate " " (xs.map DecimalText.signed)).data =
        '\n' :: '%' :: ("inputs".data ++ DecimalText.spaced (xs.map DecimalText.signed)) := by
      cases hxs : xs with
      | nil => exact (neq hxs).elim
      | cons x xs => simp [DecimalText.separated,DecimalText.spaced]
    rw [chars,← spell] at ok
    simpa [fields,words,xs,List.flatMap_map] using ok

theorem lexical (d : Application) (vs : Array Int) :
    LFSyntax.tokens (suffix d vs) =
      if (d.hidden vs).isEmpty then []
      else "%inputs" :: fields (d.hidden vs).toList ++ [";"] := (suffix_info d vs).1

def header (p : Problem) (vs : Array Int) :=
  ["%check","decide",":","(",p.query.name] ++ fields (p.call.shown vs).toList ++ [")",";"]

private theorem identifier {width source p} (src : problem width source = some p) :
    LFSyntax.identifier p.query.name := by
  have name := (declaration_info (Application.legal (problem_ok src).1).1).1
  rw [p.source]
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp name).1).1

theorem whole {width source p} (src : problem width source = some p) (vs) :
    LFSyntax.tokens (certificate p vs) =
      header p vs ++ LFSyntax.tokens (suffix p.call vs) := by
  have parsed := LFSyntax.check_fields _ (identifier src) _ (valid (p.call.shown vs).toList)
    (suffix_info p.call vs).2
  rw [chars] at parsed
  have spell : (certificate p vs).data =
      "%check decide : (".data ++ p.query.name.data ++
         DecimalText.spaced ((p.call.shown vs).toList.map DecimalText.signed) ++
         ")".data ++ (suffix p.call vs).data := by
    simp [certificate,shownText,suffix,DecimalText.separated]
  rw [← spell] at parsed
  simpa [header,fields,words,List.flatMap_map] using parsed

-- Preserve the digit token through charging and conversion. Hidden
-- words allow signed zero. A visible -0 would be a signed literal,
-- distinct from the emitted widening of zero.
structure Literal where
  minus : Bool
  word : String
  valid : word.isNat = true

def Literal.amount (t : Literal) := DecimalText.decimalValue t.word.data

def Literal.value (t : Literal) : Int :=
  if t.minus then -(t.amount : Int) else t.amount

def Literal.width (t : Literal) := t.word.utf8ByteSize

theorem Literal.exact (t : Literal) : t.word.toNat? = some t.amount := by
  obtain ⟨_,_,fold⟩ := DecimalDigits.ascii t.valid
  rw [String.toNat?,if_pos t.valid,fold]
  rfl

private def takeWord (visible : Bool) (tokens : List String) : Option (Literal × List String) := do
  let (negative,words) := match tokens with
    | "-"::rest => (true,rest)
    | _ => (false,tokens)
  let word::rest := words | failure
  if ok : word.isNat then
    let lit := Literal.mk negative word ok
    if visible && negative && lit.amount == 0 then none else some (lit,rest)
  else none

-- A malformed word stops the scan after the preceding valid words.
-- Keep that prefix so its digit costs and allocations can be observed.
private def prefixWords (visible : Bool) :
    Nat → List String → List Literal × Option (List String)
  | 0,rest => ([],some rest)
  | n+1,tokens =>
    match takeWord visible tokens with
    | none => ([],none)
    | some (t,more) =>
      let (xs,tail) := prefixWords visible n more
      (t::xs,tail)

private theorem prefix_bound (visible n tokens) :
    let p := prefixWords visible n tokens
    p.1.length ≤ n ∧ (p.2.isSome → p.1.length = n) := by
  induction n generalizing tokens with
  | zero => exact ⟨.refl,fun _ => rfl⟩
  | succ n ih =>
    rw [prefixWords]
    cases step : takeWord visible tokens with
    | none => exact ⟨Nat.zero_le _,by simp⟩
    | some p =>
      obtain ⟨_,tail⟩ := p
      obtain ⟨size,exact⟩ := ih tail
      exact ⟨Nat.succ_le_succ size,fun h => congrArg Nat.succ (exact h)⟩

def input (n : Nat) (tokens : List String) : List Literal × Bool :=
  if n = 0 then ([],tokens.isEmpty)
  else match tokens with
    | "%inputs"::body =>
      let (xs,tail) := prefixWords false n body
      (xs,tail == some [";"])
    | _ => ([],false)

theorem input_bound (n tokens) :
    let p := input n tokens
    p.1.length ≤ n ∧ (p.2 → p.1.length = n) := by
  by_cases zero : n = 0
  · subst n;exact ⟨.refl,fun _ => rfl⟩
  cases tokens with
  | nil => simp [input,zero]
  | cons head body =>
    by_cases tag : head = "%inputs"
    · subst head
      obtain ⟨size,exact⟩ := prefix_bound false n body
      simp only [input,if_neg zero,beq_iff_eq]
      refine ⟨size,fun h => exact ?_⟩
      rw [h];rfl
    · simp [input,zero,tag]

def scan (n : Nat) (tokens : List String) : Option (Array Int × List Nat) := do
  let (xs,done) := input n tokens
  guard done
  return ((xs.map Literal.value).toArray,visitsAt 0 (xs.map Literal.width))

private def written (z : Int) : Literal :=
  ⟨decide (z < 0),toString z.natAbs,by
    have h := DecimalText.read_nat z.natAbs
    rw [String.toNat?] at h
    split at h <;> first | contradiction | assumption⟩

private theorem written_value (z : Int) : (written z).value = z := by
  have same : (written z).amount = z.natAbs :=
    Option.some.inj ((written z).exact.symm.trans (DecimalText.read_nat z.natAbs))
  rw [Literal.value,same]
  simp only [written,decide_eq_true_eq]
  split <;> omega

private theorem written_width (z : Int) :
    (written z).width = (toString z.natAbs).length :=
  ((DecimalText.cursor _).2 (numeral z).2).1

private theorem collect_eq (visible) (xs : List Int) (tail : List String) :
    prefixWords visible xs.length (fields xs ++ tail) = (xs.map written,some tail) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    have valid := (written z).valid
    change (toString z.natAbs).isNat = true at valid
    have notMinus : toString z.natAbs ≠ "-" := by
      intro bad
      have only := (numeral z).2
      rw [bad] at only
      exact (show ¬'-'.isDigit by decide) (only '-' (by decide))
    have word : takeWord visible (fields (z::xs) ++ tail) = some (written z,fields xs ++ tail) := by
      have amount := (DecimalText.decimal z.natAbs).2
      by_cases neg : z < 0
      · have nonzero : z.natAbs ≠ 0 := by omega
        simp [fields,takeWord,neg,valid,written,Literal.amount,amount,nonzero]
      · simp [fields,takeWord,neg,valid,written,notMinus]
    rw [List.length_cons,prefixWords,word]
    simp only [ih,List.map_cons]

theorem scan_eq (d : Application) (vs : Array Int) :
    scan (d.hidden vs).size (LFSyntax.tokens (suffix d vs)) =
      some (d.hidden vs,visits d vs) := by
  rw [lexical,visits,widths]
  generalize d.hidden vs = a
  cases a with
  | mk xs =>
    cases xs with
    | nil => rfl
    | cons z xs =>
      have run := collect_eq false (z::xs) [";"]
      simp only [List.length_cons] at run
      simp [scan,input,guard,Array.isEmpty,run,Function.comp_def,written_value,written_width]

-- Scan the real certificate, stopping just past the checked claim.
-- LF elaboration and any earlier tick costs remain with the caller.
theorem complete {width source p} (src : problem width source = some p) (vs) :
    scan (p.call.hidden vs).size
      ((LFSyntax.tokens (certificate p vs)).drop (header p vs).length) =
      some (p.call.hidden vs,visits p.call vs) := by
  rw [whole src,List.drop_left,scan_eq]

-- Take the arity from the source, independently of the supplied
-- lexical stream. Hidden inputs are the suffix after the telescope.
theorem declared {d : Application} {vs} (ready : d.Realizes vs) :
    scan (d.args.size - d.arity) (LFSyntax.tokens (suffix d vs)) =
      some (d.hidden vs,visits d vs) := by
  have size : (d.hidden vs).size = d.args.size - d.arity := by
    simp [Application.hidden,ready.1]
  rw [← size,scan_eq]

-- One cursor for the fixed decide syntax. Read the number of visible
-- and hidden words from the source, and consume the final declaration boundary.
def openWords (d : Application) (text : String) : Option (List Literal × List String) := do
  let "%check" :: "decide" :: ":" :: "(" :: family :: body := LFSyntax.tokens text | failure
  guard (family = d.family.name)
  let (shown,some (")" :: ";" :: tail)) := prefixWords true d.arity body | failure
  return (shown,tail)

private theorem minus {tokens x tail} (ok : takeWord true tokens = some (x,tail)) :
    x.minus = true ↔ x.value < 0 := by
  unfold takeWord at ok
  split at ok <;> split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    simp [Literal.value] at *
    split <;> simp_all <;> omega

private theorem prefix_sign (n tokens) :
    ∀ x ∈ (prefixWords true n tokens).1, x.minus = true ↔ x.value < 0 := by
  induction n generalizing tokens with
  | zero => simp [prefixWords]
  | succ n ih =>
    rw [prefixWords]
    cases hit : takeWord true tokens with
    | none => simp
    | some p =>
      obtain ⟨x,tail⟩ := p
      exact List.forall_mem_cons.mpr ⟨minus hit,ih tail⟩

theorem openWords_valid {d text xs tail} (ok : openWords d text = some (xs,tail)) :
    xs.length = d.arity ∧ ∀ x ∈ xs, x.minus = true ↔ x.value < 0 := by
  unfold openWords at ok
  split at ok <;> try contradiction
  next family body _ =>
    by_cases same : family = d.family.name
    · simp [same,guard] at ok
      split at ok <;> try contradiction
      next fields rest found =>
        cases ok
        have bound := prefix_bound true d.arity body
        rw [found] at bound
        have signs := prefix_sign d.arity body
        rw [found] at signs
        exact ⟨bound.2 rfl,signs⟩
    · simp [same,guard] at ok
      contradiction

theorem openWords_size {d text xs tail} (ok : openWords d text = some (xs,tail)) :
    xs.length = d.arity := (openWords_valid ok).1

theorem scan_size {n tokens xs labels} (ok : scan n tokens = some (xs,labels)) : xs.size = n := by
  have bound := input_bound n tokens
  rw [scan] at ok
  cases found : input n tokens with
  | mk row valid =>
    rw [found] at bound ok
    cases valid with
    | false => contradiction
    | true =>
      simp [guard] at ok
      obtain ⟨rfl,_⟩ := ok
      simpa using bound.2 rfl

def openClaim (d : Application) (text : String) : Option (Array Int × List String) :=
  (openWords d text).map fun p => ((p.1.map Literal.value).toArray,p.2)

def decode (d : Application) (text : String) : Option (Array Int × Array Int × List Nat) := do
  let (shown,tail) ← openClaim d text
  return (shown,← scan (d.args.size-d.arity) tail)

theorem opened {width source p vs} (src : problem width source = some p)
    (ready : p.call.Realizes vs) :
    openClaim p.call (certificate p vs) =
      some (p.call.shown vs,LFSyntax.tokens (suffix p.call vs)) := by
  have visible := collect_eq true (p.call.shown vs).toList
    (")" :: ";" :: LFSyntax.tokens (suffix p.call vs))
  rw [Array.length_toList,← ready.2.2.1.1] at visible
  have name : p.query.name = p.call.family.name := by rw [p.source]; rfl
  rw [openClaim,openWords,whole src]
  simp [header,List.append_assoc,name,guard,visible,Function.comp_def,written_value]

theorem decoded {width source p vs} (src : problem width source = some p)
    (ready : p.call.Realizes vs) :
    decode p.call (certificate p vs) =
      some (p.call.shown vs,p.call.hidden vs,visits p.call vs) := by
  simp [decode,opened src ready,declared ready]

-- Locate the first declaration boundary in the generated certificate. This only
-- determines the boundary. It does not validate an arbitrary claim.
def capture (d : Application) (text : String) : Option (Array Int × List Nat) := do
  let ";" :: rest := (LFSyntax.tokens text).dropWhile (· != ";") | failure
  scan (d.args.size - d.arity) rest

private theorem no_boundary (xs : List Int) : ";" ∉ fields xs := by
  intro hit
  obtain ⟨z,_,word⟩ := List.mem_flatMap.mp hit
  have safe : ";" ≠ toString z.natAbs := by
    intro same
    have valid := (numeral z).2
    rw [← same] at valid
    exact (show ¬';'.isDigit by decide) (valid ';' (by decide))
  split at word <;> simp [safe] at word

theorem checked {width source p vs} (src : problem width source = some p)
    (ready : p.call.Realizes vs) :
    capture p.call (certificate p vs) = some (p.call.hidden vs,visits p.call vs) := by
  have name : ";" ≠ p.query.name := by
    have id := identifier src
    intro same
    rw [← same] at id
    exact (show ¬LFSyntax.identifier ";" by decide) id
  let first := ["%check","decide",":","(",p.query.name] ++
    fields (p.call.shown vs).toList ++ [")"]
  have clean : ∀ t ∈ first, (t != ";") = true := by
    intro t mem
    apply bne_iff_ne.mpr
    rintro rfl
    simp [first,name,no_boundary] at mem
  have split : header p vs = first ++ [";"] := by simp [first,header]
  rw [capture,whole src,split,List.append_assoc,List.dropWhile_append_of_pos clean]
  simpa using declared ready

-- The input phase starts with the remainder of the answer allowance.
-- A failed tick spends nothing and keeps its source position.
structure Trace where
  paid : List Nat
  unpaid : Option Nat
  left : Nat

def charge : List Nat → Nat → Trace
  | [],fuel => ⟨[],none,fuel⟩
  | i::_,0 => ⟨[],some i,0⟩
  | i::xs,n+1 =>
    let t := charge xs n
    { t with paid := i :: t.paid }

theorem charged (xs : List Nat) (fuel : Nat) :
    charge xs fuel = ⟨xs.take fuel,xs[fuel]?,fuel-xs.length⟩ := by
  induction xs generalizing fuel with
  | nil => simp [charge]
  | cons i xs ih =>
    cases fuel with
    | zero => simp [charge]
    | succ n => simp [charge,ih]

def run (d : Application) (vs : Array Int) (fuel : Nat) : Option Trace :=
  (scan (d.hidden vs).size (LFSyntax.tokens (suffix d vs))).map fun (_,slots) => charge slots fuel

theorem budget (d vs fuel) :
    run d vs fuel = some ⟨(visits d vs).take fuel,(visits d vs)[fuel]?,fuel-count d vs⟩ := by
  simp [run,scan_eq,charged,visits_length]

-- Spending exactly the last tick finishes the words but leaves no
-- allowance for the rest of the trial or its final positive-fuel test.
theorem exhausted {d vs fuel t} (ok : run d vs fuel = some t) :
    (t.unpaid = none ↔ count d vs ≤ fuel) ∧ (0 < t.left ↔ count d vs < fuel) := by
  rw [budget] at ok
  cases ok
  simp [visits_length]; omega

private theorem sequence (prior more : List Nat) (start : Nat) :
    visitsAt start (prior ++ more) =
      visitsAt start prior ++ visitsAt (start+prior.length) more := by
  induction prior generalizing start with
  | nil => simp [visitsAt]
  | cons n prior ih =>
    simp [visitsAt,ih,show start+1+prior.length = start+(prior.length+1) by omega]

private theorem bound {j i ks} (hit : j ∈ visitsAt i ks) : i ≤ j ∧ j < i + ks.length := by
  induction ks generalizing i with
  | nil => contradiction
  | cons k ks ih =>
    rw [visitsAt] at hit
    rcases List.mem_append.mp hit with first|later
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp first
      simp
    · have := ih later
      simp
      omega

-- Count per input, including zero occurrences for an absent index.
theorem occurrences (d vs i) :
    (visits d vs).count i =
      ((d.hidden vs)[i]?.map (fun z => (toString z.natAbs).length)).getD 0 := by
  have countAt (start i : Nat) (ks : List Nat) :
      (visitsAt start ks).count (start+i) = ks[i]?.getD 0 := by
    induction ks generalizing i start with
    | nil => simp [visitsAt]
    | cons k ks ih =>
      have older : start ∉ visitsAt (start+1) ks := by
        intro bad
        have := bound bad
        omega
      cases i with
      | zero => simp [visitsAt,List.count_eq_zero_of_not_mem older]
      | succ i =>
        rw [visitsAt,List.count_append,List.count_replicate,
          show start + (i+1) = (start+1) + i by omega,ih]
        simp [show start ≠ start+1+i by omega]
  simpa [visits,widths] using countAt 0 i (widths d vs)

-- Paid positions and the current unpaid position always lie in
-- the source input list. Only a strict prefix of the latter's digits
-- can have been charged.
theorem reached {d vs fuel i}
    (visit : i ∈ (charge (visits d vs) fuel).paid ∨
      (charge (visits d vs) fuel).unpaid = some i) :
    let t := charge (visits d vs) fuel
    ∃ v, (d.hidden vs)[i]? = some v ∧
      (visits d vs).count i = (toString v.natAbs).length ∧
      t.paid.count i ≤ (toString v.natAbs).length ∧
      (t.unpaid = some i → t.paid.count i < (toString v.natAbs).length) := by
  rw [charged] at visit ⊢
  have present : i ∈ visits d vs := by
    rcases visit with paid|unpaid
    · exact List.mem_of_mem_take paid
    · exact List.mem_iff_getElem?.mpr ⟨fuel,unpaid⟩
  have cnt := occurrences d vs i
  cases hit : (d.hidden vs)[i]? with
  | none =>
    have pos := List.count_pos_iff.mpr present
    rw [hit] at cnt
    exact (Nat.ne_of_gt pos cnt).elim
  | some v =>
    rw [hit] at cnt
    have total := congrArg (List.count i) (List.take_append_drop fuel (visits d vs))
    rw [List.count_append] at total
    change _ = (toString v.natAbs).length at cnt
    refine ⟨v,rfl,cnt,?_,?_⟩
    · dsimp only; omega
    · dsimp only
      intro atNext
      obtain ⟨ready,eq⟩ := List.getElem?_eq_some_iff.mp atNext
      have later : i ∈ (visits d vs).drop fuel := by
        rw [List.drop_eq_getElem_cons ready]
        exact List.mem_cons.mpr (.inl eq.symm)
      have := List.count_pos_iff.mpr later
      omega

#print axioms occurrences
#print axioms reached

-- The unpaid position gives both the zero-based input ordinal
-- and, by counting its previous ticks, the next digit within it.
theorem shortfall {d vs prior k more j t}
    (width : widths d vs = prior ++ k::more) (short : j < k)
    (runOut : run d vs (prior.sum+j) = some t) :
    t.unpaid = some prior.length ∧ t.paid.count prior.length = j ∧ t.left = 0 := by
  rw [budget] at runOut
  cases runOut
  have miss : prior.length ∉ visitsAt 0 prior := by
    intro hit
    have := bound hit
    omega
  simp only [count,visits,width,sequence,visitsAt,Nat.zero_add,List.sum_append_nat,List.sum_cons]
  have le : (visitsAt 0 prior).length ≤ prior.sum+j := by rw [visits_size]; omega
  rw [List.getElem?_append_right le,List.take_append,List.take_of_length_le le,visits_size,
    Nat.add_sub_cancel_left,List.getElem?_append_left (by simpa using short),
    List.take_append_of_le_length (by simp;omega)]
  simp [short,List.count_eq_zero_of_not_mem miss,List.take_replicate,Nat.min_eq_left (Nat.le_of_lt short)]
  omega

private theorem append_bytes (s t : String) :
    (s ++ t).utf8ByteSize = s.utf8ByteSize + t.utf8ByteSize := by
  change String.utf8ByteSize.go (s.data ++ t.data) =
    String.utf8ByteSize.go s.data + String.utf8ByteSize.go t.data
  induction s.data with
  | nil => simp [String.utf8ByteSize.go]
  | cons c cs ih => simp [String.utf8ByteSize.go,ih]; omega

private theorem line_bytes (head : String) (xs : List String) :
    (String.intercalate " " (head::xs)).utf8ByteSize =
      head.utf8ByteSize + xs.length + (xs.map String.utf8ByteSize).sum := by
  induction xs generalizing head with
  | nil => exact (show head.utf8ByteSize = _ from by simp)
  | cons s xs ih =>
    change (String.intercalate " " ((head ++ " " ++ s)::xs)).utf8ByteSize = _
    rw [ih,append_bytes,append_bytes,show " ".utf8ByteSize = 1 by rfl]
    simp
    omega

theorem suffix_bytes (d : Application) (vs : Array Int) :
    let xs := (d.hidden vs).toList
    (suffix d vs).utf8ByteSize =
      if xs.isEmpty then 0 else
        "\n%inputs".utf8ByteSize + xs.length + xs.countP (fun z => decide (z < 0)) + count d vs := by
  have body (xs : List Int) :
      ((xs.map DecimalText.signed).map String.utf8ByteSize).sum =
        xs.countP (fun z => decide (z < 0)) + (xs.map fun z => (toString z.natAbs).length).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.countP_cons,ih,
        DecimalText.signed_bytes,DecimalText.signed_length]
      by_cases sign : x < 0 <;> simp [sign] <;> omega
  rw [suffix,SignedText.inputSuffix,count,widths]
  generalize d.hidden vs = a
  cases a with
  | mk xs =>
    cases xs with
    | nil => rfl
    | cons z xs =>
      have text := body (z::xs)
      simp only [List.map_cons,List.sum_cons] at text
      simp only [Array.isEmpty,Array.size,List.length_cons,Nat.succ_ne_zero,decide_false,
        Bool.false_eq_true,if_false,List.isEmpty_cons,List.map_cons,append_bytes,line_bytes,
        List.length_map,List.sum_cons]
      have marker : "\n%inputs".utf8ByteSize = "\n%inputs ".utf8ByteSize - 1 := rfl
      have pos : 0 < "\n%inputs ".utf8ByteSize := by decide
      omega

#print axioms declared
#print axioms checked
#print axioms whole
#print axioms complete
#print axioms charged
#print axioms budget
#print axioms exhausted
#print axioms shortfall
#print axioms suffix_bytes
#print axioms suffix_eq
#print axioms lexical
#print axioms decoded
#print axioms scan_eq
#print axioms visits_length
#print axioms visits_eq
end No.InputCharge
