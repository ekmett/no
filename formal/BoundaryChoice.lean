import ScalarPropagation

/- Choose a bounded original coordinate before specialization. The
   interaction graph reads source argument origins. It never consults
   the affine forest or expands a candidate's values. -/
namespace No.AnswerSupport
open SignedText

-- Rows and branches in the bounded support search draw from one
-- allowance, measured in original argument cells.
abbrev cellLimit : Nat := 65536

structure Boundary where
  slot : Nat
  width : Nat
  value : Nat → Int
  -- A value already visible to coefficient analysis cannot unlock
  -- another ordinary pin. It can still separate original factors.
  settled : Bool

-- One visit per operand node. An argument also pays for its origin
-- in the factor's incidence list, which visits each origin at most once.
private def visits : Operand → Nat
  | .arg _ _ => 2
  | .lit _ _ => 1
  | .widen x => visits x + 1
  | .bin _ _ x y => visits x + visits y + 1

def setup (q : Query) : Nat :=
  q.atoms.foldl (fun n t => n + 1 + visits t.lhs + visits t.rhs) q.args.size + 1

theorem setup_pos (q : Query) : 0 < setup q := Nat.succ_pos _

private inductive Sources where
  | fixed
  | single (i : Nat)
  | several
  deriving DecidableEq

private def source (q : Query) (i : Nat) : Sources :=
  match q.args[i]? with
  | some a => if a.value.isSome then .fixed else .single a.origin
  | none => .fixed

private def combine : Sources → Sources → Sources
  | .fixed, a | a, .fixed => a
  | .single i, .single j => if i = j then .single i else .several
  | _,_ => .several

private abbrev Counts := Std.HashMap Nat Nat

private def add (m : Counts) (i : Nat) := m.alter i fun n => some (n.getD 0 + 1)

private structure Stats where
  products : Nat := 0
  grounded : Counts := {}
  incident : Counts := {}
  seen : Std.HashSet Nat := {}

private def mark (m : Counts) : Sources → Counts
  | .single i => add m i
  | _ => m

-- A product joining different variables loses its interaction when
-- either side becomes constant. Equal-origin squares do not count.
private def scan (q : Query) (s : Stats) : Operand → Sources × Stats
  | .lit .. => (.fixed,s)
  | .arg i _ =>
    let v := source q i
    match v with
    | .single j => (v,{s with seen := s.seen.insert j})
    | _ => (v,s)
  | .widen x => scan q s x
  | .bin op _ x y =>
    let (l,s) := scan q s x
    let (r,s) := scan q s y
    let both := combine l r
    if op = .mul ∧ both = .several ∧ l ≠ .fixed ∧ r ≠ .fixed then
      (both,{s with products := s.products+1, grounded := mark (mark s.grounded l) r})
    else (both,s)

private def factor (q : Query) (s : Stats) (t : Atom) : Stats :=
  let s := (scan q (scan q s t.lhs).2 t.rhs).2
  let degree := if s.seen.size > 1 then s.seen.fold add s.incident else s.incident
  {s with incident := degree,seen := {}}

private structure Priority where
  tier : Nat
  cost : Nat
  slot : Nat

def sourceIndex (q : Query) (i : Nat) := (q.args[i]?.map Arg.origin).getD i

def Boundary.productive (q : Query) (b : Boundary) :=
  decide (0 < (q.atoms.foldl (factor q) {}).grounded.getD (sourceIndex q b.slot) 0)

-- Prefer a split grounding a mixed product, then a specialization
-- that grounds one. Otherwise prefer an input shared by several factors.
private def priority (q : Query) (s : Stats) (b : Boundary) : Priority :=
  let i := sourceIndex q b.slot
  let removed := s.grounded.getD i 0
  let tier := if removed > 0 then (if 2 ≤ b.width then 0 else 1)
    else if s.incident.getD i 0 > 1 then 2 else 3
  ⟨tier, b.width * (1 + (s.products - removed)), b.slot⟩

private def earlier (a b : Priority) := decide
  (a.tier < b.tier ∨ a.tier = b.tier ∧
    (a.cost < b.cost ∨ a.cost = b.cost ∧ a.slot ≤ b.slot))

private def best (key : Boundary → Priority) (b : Boundary) : List Boundary → Boundary
  | [] => b
  | c :: cs => best key (if earlier (key b) (key c) then b else c) cs

def choose (q : Query) (bs : List Boundary) : Option Boundary :=
  match bs.filter (fun b => 1 ≤ b.width) with
  | [] => none
  | b :: rest =>
    let stats := q.atoms.foldl (factor q) {}
    some (best (priority q stats) b rest)

private theorem binding {q a} {i : Nat} {arg : Arg} (ok : Statement q a) (hit : q.args[i]? = some arg) :
    a[arg.origin]? = a[i]? ∧ (arg.value = none ∨ arg.value = a[i]?) := by
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  have hi : i < a.size := ok.1 ▸ lt
  have mem : (q.args[i],a[i]) ∈ q.args.zip a :=
    Array.mem_of_getElem (i:=i) (h:= by simp; omega) Array.getElem_zip
  rw [Array.getElem?_eq_getElem hi]
  exact (ok.2.1 _ mem).2

private def Agreement (a b : Array Int) : Sources → Prop
  | .fixed => True
  | .single i => a[i]? = b[i]?
  | .several => False

private theorem agree_parts {a b x y} (h : Agreement a b (combine x y)) :
    Agreement a b x ∧ Agreement a b y := by
  cases x <;> cases y <;> simp_all [combine, Agreement]
  rename_i i j
  by_cases eq : i = j <;> simp_all

private theorem scan_ok {q a b} (l : Statement q a) (r : Statement q b) (s : Stats) (e : Operand)
    (fixed : Agreement a b (scan q s e).1) : e.run a = e.run b := by
  induction e generalizing s with
  | lit => rfl
  | arg i n =>
    have same : (scan q s (.arg i n)).1 = source q i := by
      cases h : source q i <;> simp [scan,h]
    rw [same,source] at fixed
    have eq : a[i]? = b[i]? := by
      cases ha : q.args[i]? with
      | none =>
        have hi := Array.getElem?_eq_none_iff.mp ha
        rw [Array.getElem?_eq_none (l.1 ▸ hi),Array.getElem?_eq_none (r.1 ▸ hi)]
      | some arg =>
        obtain ⟨al,av⟩ := binding l ha
        obtain ⟨bl,bv⟩ := binding r ha
        by_cases free : arg.value = none
        · simp [ha,free, Agreement] at fixed
          exact al.symm.trans (fixed.trans bl)
        · exact (av.resolve_left free).symm.trans (bv.resolve_left free)
    simp [Operand.run,eq]
  | widen x ih => exact ih s fixed
  | bin op n x y ihl ihr =>
    have same : (scan q s (.bin op n x y)).1 =
        combine (scan q s x).1 (scan q (scan q s x).2 y).1 := by
      simp only [scan]
      split <;> rfl
    rw [same] at fixed
    obtain ⟨lx,ry⟩ := agree_parts fixed
    rw [Operand.run,Operand.run,ihl _ lx,ihr _ ry]

-- A side credited to this slot by the product scan becomes constant
-- throughout each slice, including uses through other named positions.
def Boundary.grounds (z : Boundary) (q : Query) (e : Operand) : Prop :=
  ∃ i, (q.args[z.slot]?.map Arg.origin) = some i ∧ ∃ s, (scan q s e).1 = .single i

theorem Boundary.grounded {z : Boundary} {q e a b} (credit : z.grounds q e)
    (l : Statement q a) (r : Statement q b) (same : a[z.slot]? = b[z.slot]?) :
    e.run a = e.run b := by
  obtain ⟨i,origin,s,side⟩ := credit
  obtain ⟨arg,hit,rfl⟩ := Option.map_eq_some_iff.mp origin
  apply scan_ok l r s
  rw [side]
  exact (binding l hit).1.trans (same.trans (binding r hit).1.symm)

def Boundary.precedes (q : Query) (b c : Boundary) : Bool :=
  let key := priority q (q.atoms.foldl (factor q) {})
  earlier (key b) (key c)

private theorem earlier_trans {a b c} (l : earlier a b) (r : earlier b c) : earlier a c := by
  simp only [earlier,decide_eq_true_eq] at l r ⊢
  omega

private theorem best_spec (key b bs) :
    best key b bs ∈ b::bs ∧ ∀ c ∈ b::bs, earlier (key (best key b bs)) (key c) = true := by
  induction bs generalizing b with
  | nil => simp [best,earlier]
  | cons c cs ih =>
    rw [best]
    split
    · rename_i h
      obtain ⟨mem,min⟩ := ih b
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp min
      have haveMem : best key b cs ∈ b::c::cs := by
        simp only [List.mem_cons] at mem ⊢
        exact Or.imp_right Or.inr mem
      exact ⟨haveMem,List.forall_mem_cons.mpr
        ⟨first,List.forall_mem_cons.mpr ⟨earlier_trans first h,rest⟩⟩⟩
    · rename_i h
      obtain ⟨mem,min⟩ := ih c
      have reversed : earlier (key c) (key b) = true := by
        simp only [earlier,decide_eq_true_eq] at h ⊢
        omega
      exact ⟨List.mem_cons_of_mem _ mem,List.forall_mem_cons.mpr
        ⟨earlier_trans (min c List.mem_cons_self) reversed,min⟩⟩

theorem choose_spec {q bs b} (hit : choose q bs = some b) :
    b ∈ bs ∧ 1 ≤ b.width ∧ ∀ c ∈ bs, 1 ≤ c.width → b.precedes q c = true := by
  unfold choose at hit
  split at hit <;> try contradiction
  rename_i first rest eq
  cases hit
  obtain ⟨mem,min⟩ := best_spec (priority q (q.atoms.foldl (factor q) {})) first rest
  rw [← eq] at mem min
  obtain ⟨inside,wide⟩ := List.mem_filter.mp mem
  exact ⟨inside,of_decide_eq_true wide,fun c hc w =>
    min c (List.mem_filter.mpr ⟨hc,decide_eq_true w⟩)⟩

theorem choose_mem {q bs b} (hit : choose q bs = some b) : b ∈ bs := (choose_spec hit).1

theorem choose_none {q bs} : choose q bs = none ↔ ∀ b ∈ bs, b.width < 1 := by
  simp [choose]
  split
  · rename_i h
    simpa [List.filter_eq_nil_iff, Nat.not_le] using h
  · rename_i x l h
    have hit := List.mem_cons_self (a:=x) (l:=l)
    rw [← h] at hit
    obtain ⟨mem,wide⟩ := List.mem_filter.mp hit
    have w := of_decide_eq_true wide
    exact ⟨by simp,fun empty => by have := empty x mem; omega⟩

-- Specialization can ground a product before inspecting an unrelated
-- axis. It never displaces an available multi-value product cut.
theorem choose_productive {q bs b c} (hit : choose q bs = some b)
    (mem : c ∈ bs) (wide : 2 ≤ c.width) (active : c.productive q = true) :
    2 ≤ b.width ∧ b.productive q = true := by
  have preferred := (choose_spec hit).2.2 c mem (by omega)
  simp only [Boundary.precedes,earlier,decide_eq_true_eq] at preferred
  let stats := q.atoms.foldl (factor q) {}
  have first : (priority q stats c).tier = 0 := by
    have h := of_decide_eq_true active
    simp only [priority,stats,gt_iff_lt,h,wide,if_true]
  have second : (priority q stats b).tier = 0 := by
    unfold stats at *
    omega
  simp only [priority,stats] at second
  split at second
  · rename_i positive
    split at second
    · exact ⟨by assumption,decide_eq_true positive⟩
    · contradiction
  · split at second <;> contradiction

-- Different traversals of the same domains select the same physical
-- coordinate. A tie cannot make it depend on candidate enumeration order.
theorem choose_slot {q} {bs cs : List Boundary} {b c} (perm : bs.Perm cs)
    (left : choose q bs = some b) (right : choose q cs = some c) : b.slot = c.slot := by
  obtain ⟨bl,bw,bestB⟩ := choose_spec left
  obtain ⟨cr,cw,bestC⟩ := choose_spec right
  have bc := bestB c (perm.mem_iff.mpr cr) cw
  have cb := bestC b (perm.mem_iff.mp bl) bw
  simp only [Boundary.precedes,earlier,decide_eq_true_eq] at bc cb
  have eq : (priority q (q.atoms.foldl (factor q) {}) b).slot =
      (priority q (q.atoms.foldl (factor q) {}) c).slot := by omega
  exact eq

#print axioms Boundary.grounded
#print axioms setup_pos
#print axioms choose_slot
#print axioms choose_spec
#print axioms choose_productive
#print axioms choose_none
end No.AnswerSupport
