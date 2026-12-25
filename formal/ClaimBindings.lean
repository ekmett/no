import PooledSource

/- Physical scalar binding checks after lexical loading. Equal payloads
   can share an address while the source still distinguishes the
   occurrences by ordinal and sort. -/
namespace No.ClaimBindings
open SignedText WordPool SharedCalc.Pooled PooledInput

structure Row (s : Store) (ws : Array Word) (vs : Array Int) : Prop where
  fixed : ∀ w ∈ ws, w.length = 4
  cells : readback s ws.toList = vs.toList.map some

variable {h : Hash} {s t : Store} {ws : Array Word} {vs : Array Int} {w : Word}
  {i : Nat} {x : AnswerKey.Cell}

theorem Row.size (row : Row s ws vs) : ws.size = vs.size := by
  simpa [readback] using congrArg List.length row.cells

theorem Row.atWord (row : Row s ws vs) (slot : ws[i]? = some w) :
    ∃ x, read s.values w false = some x ∧ vs[i]? = some x.value := by
  have within := (Array.getElem?_eq_some_iff.mp slot).choose
  have room : i < vs.size := row.size ▸ within
  have raw := congrArg (fun xs => xs[i]?) row.cells
  simp only [readback,List.getElem?_map,Array.getElem?_toList,slot,Option.map_some,
    Array.getElem?_eq_getElem room] at raw
  obtain ⟨c,hit,eq⟩ := Option.map_eq_some_iff.mp (Option.some.inj raw)
  exact ⟨_,hit,by rw [eq,Array.getElem?_eq_getElem room]⟩

theorem Row.kept (row : Row s ws vs) (old : Preserves s.values t.values) : Row t ws vs := by
  refine ⟨row.fixed,Eq.trans ?_ row.cells⟩
  apply List.map_congr_left
  intro a mem
  obtain ⟨j,slot⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp mem)
  obtain ⟨_,found,_⟩ := row.atWord slot
  rw [found,retained old found]

theorem Row.append (row : Row s ws vs) {more extra} (rest : Row s more extra) :
    Row s (ws ++ more) (vs ++ extra) := by
  refine ⟨?_,?_⟩
  · intro a mem
    exact (Array.mem_append.mp mem).elim (row.fixed a) (rest.fixed a)
  · have first := row.cells
    have later := rest.cells
    simp only [readback,Array.toList_append,List.map_append] at first later ⊢
    rw [first,later]

theorem Row.origin (row : Row s ws vs) (live : History h s)
    (fixed : w.length = 4) (found : read s.values w false = some x) (j : Nat) :
    ws[j]? = some w ↔ vs[j]? = some x.value := by
  cases slot : ws[j]? with
  | none =>
    have outside : vs.size ≤ j := by rw [← row.size];simpa using slot
    simp [outside]
  | some prior =>
    obtain ⟨c,seen,atJ⟩ := row.atWord slot
    have width := row.fixed _ (Array.mem_iff_getElem?.mpr ⟨_,slot⟩)
    rw [atJ,Option.some.injEq,Option.some.injEq,live.same width fixed seen found]

-- A pin lookup is read-only. If the proposed pin is absent, issuing
-- it in a temporary extension cannot alias a live word. A matching
-- pin leaves every existing entry and bucket unchanged.
theorem pin (live : History h s) (room : s.values.size < radix)
    (fixed : w.length = 4) (found : read s.values w false = some x) (z : Int) :
    (Arithmetic.issue h s z).1 = w ↔ z = x.value := by
  have issued := allocated live room (z,false)
  rw [materialize_eq] at issued
  obtain ⟨⟨size,c,atW,same⟩,growth⟩ := issued
  have value : c.value = z := congrArg Prod.fst same
  have agree := growth.live.same size fixed atW (retained growth.same found)
  rw [value] at agree
  exact agree

private def matchesAt (h : Hash) (s : Store) (ws : Array Word) (arg : Arg) (w : Word) :=
  (read s.values w false).any fun c =>
    (!arg.natural || !Arithmetic.negative c) &&
    ws[arg.origin]? == some w &&
    arg.value.all (fun z => (Arithmetic.issue h s z).1 == w)

def check (h : Hash) (s : Store) (args : Array Arg) (ws : Array Word) :=
  args.size == ws.size && (args.zip ws).all fun p => matchesAt h s ws p.1 p.2

private theorem matches_iff (live : History h s) (room : s.values.size < radix)
    (row : Row s ws vs) (fixed : w.length = 4) (found : read s.values w false = some x)
    (arg : Arg) :
    matchesAt h s ws arg w = true ↔
      (arg.natural = true → 0 ≤ x.value) ∧ vs[arg.origin]? = some x.value ∧
      (arg.value = none ∨ arg.value = some x.value) := by
  have sign : Arithmetic.negative x = false ↔ 0 ≤ x.value := by
    by_cases neg : x.tag = .negative
    · have pos := (live.canonical found).2 neg
      simp [Arithmetic.negative,AnswerKey.Cell.value,neg];omega
    · simp [Arithmetic.negative,AnswerKey.Cell.value,neg]
  rw [matchesAt,found]
  cases arg.value <;> cases arg.natural <;>
    simp [row.origin live fixed found,pin live room fixed found,sign,and_assoc]

theorem check_iff (live : History h s) (room : s.values.size < radix)
    (row : Row s ws vs) (args : Array Arg) :
    check h s args ws = true ↔ args.size = vs.size ∧ Bindings args vs := by
  rw [check,Bool.and_eq_true,beq_iff_eq,row.size,Array.all_eq_true_iff_forall_mem,Bindings]
  apply and_congr_right
  intro _
  constructor
  · rintro ok ⟨a,z⟩ mem
    obtain ⟨j,both⟩ := Array.mem_iff_getElem?.mp mem
    obtain ⟨arg,hit⟩ := Array.getElem?_zip_eq_some.mp both
    have inside : j < ws.size := by rw [row.size];exact (Array.getElem?_eq_some_iff.mp hit).choose
    have word := Array.getElem?_eq_getElem inside
    obtain ⟨c,seen,origin⟩ := row.atWord word
    obtain rfl := Option.some.inj (hit.symm.trans origin)
    have pair : (args.zip ws)[j]? = some (a,ws[j]) := Array.getElem?_zip_eq_some.mpr ⟨arg,word⟩
    exact (matches_iff live room row (row.fixed _ (Array.getElem_mem inside)) seen a).mp
      (ok _ (Array.mem_iff_getElem?.mpr ⟨_,pair⟩))
  · rintro ok ⟨a,w⟩ mem
    obtain ⟨j,both⟩ := Array.mem_iff_getElem?.mp mem
    obtain ⟨arg,hit⟩ := Array.getElem?_zip_eq_some.mp both
    obtain ⟨c,seen,value⟩ := row.atWord hit
    have fixed := row.fixed _ (Array.mem_iff_getElem?.mpr ⟨_,hit⟩)
    have pair : (args.zip vs)[j]? = some (a,c.value) := Array.getElem?_zip_eq_some.mpr ⟨arg,value⟩
    exact (matches_iff live room row fixed seen a).mpr
      (ok _ (Array.mem_iff_getElem?.mpr ⟨_,pair⟩))

-- A literal heading is local to one argument of the elaborated
-- application. No comparison or binding decision is supplied by
-- this interface. Bare signed zero is excluded by the claim lexer.
inductive Head where
  | nat (word : Word)
  | integer (word : Word)
  | cast (word : Word)

abbrev Reader := Head → Option Handle

def normalize : Reader
  | .nat w => some ⟨w,true⟩
  | .integer w | .cast w => some ⟨w,false⟩

-- The LF caller discharges these per-literal weak-head reductions
-- after declaration lookup and checking the family telescope.
structure Correct (reduce : Reader) : Prop where
  nat : ∀ w, reduce (.nat w) = some ⟨w,true⟩
  integer : ∀ w, reduce (.integer w) = some ⟨w,false⟩
  cast : ∀ w, reduce (.cast w) = some ⟨w,false⟩

theorem normalized : Correct normalize :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private def head (natural : Bool) (w : Word) (x : AnswerKey.Cell) :=
  if Arithmetic.negative x then Head.integer w
  else if natural then Head.nat w else Head.cast w

-- A negative integer cannot narrow to a natural. A nonnegative
-- integer supplied at a signed argument uses the inserted widening.
def checked (reduce : Reader) (s : Store) (d : Application) (ws : Array Word) :=
  d.arity == ws.size && (d.family.sorts.zip ws).all fun p =>
    (read s.values p.2 false).any fun x =>
      (reduce (head p.1 p.2 x)).any fun a => a.word == p.2 && a.natural == p.1

theorem sorted {source all d} (parsed : Application.parse source all = some d)
    {reduce} (faithful : Correct reduce) {h s} (live : History h s)
    {ws vs} (row : Row s ws vs) (width : vs.size = d.arity) {hidden : Array Int}
    (binds : Bindings d.args (vs ++ hidden)) : checked reduce s d ws = true := by
  rw [checked,Bool.and_eq_true,beq_iff_eq,row.size,width,Array.all_eq_true_iff_forall_mem]
  refine ⟨rfl,?_⟩
  rintro ⟨natural,w⟩ mem
  obtain ⟨i,seen⟩ := Array.mem_iff_getElem?.mp mem
  obtain ⟨declared,slot⟩ := Array.getElem?_zip_eq_some.mp seen
  obtain ⟨x,readable,atSlot⟩ := row.atWord slot
  have sign : natural = true → Arithmetic.negative x = false := by
    rintro rfl
    have nat := Application.declared_natural parsed declared
    have lo : (vs ++ hidden)[i]? = some x.value := by
      rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp atSlot).choose,atSlot]
    rw [Application.base] at nat
    cases hit : d.args[i]? with
    | none => simp [hit] at nat
    | some a =>
      simp [hit] at nat
      have pair : (d.args.zip (vs ++ hidden))[i]? = some (a,x.value) :=
        Array.getElem?_zip_eq_some.mpr ⟨hit,lo⟩
      have pos : 0 ≤ x.value := (binds _ (Array.mem_iff_getElem?.mpr ⟨_,pair⟩)).1 nat
      by_cases neg : x.tag = .negative
      · have strict := (live.canonical readable).2 neg
        simp [AnswerKey.Cell.value,neg] at pos;omega
      · simp [Arithmetic.negative,neg]
  cases natural
  · simp only [readable,Option.any_some,head]
    split <;> simp [faithful.integer,faithful.cast]
  · simp [readable,head,sign,faithful.nat]

#print axioms pin
#print axioms check_iff
#print axioms sorted
end No.ClaimBindings
