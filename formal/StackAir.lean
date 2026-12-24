import Stack
import Selector

/- Constraints after selecting one public opcode for the additive
   per-slot mask layout. Each physical type identifier denotes one
   entry in the public type table. Slots past the top are omitted. -/
namespace No.StackAir
open No.Stack No.Postfix No.Core No.Footprint No.Usage
open Classical

variable {F : Type} [Lean.Grind.Field F]

structure CellF (F : Type) where
  tag : F
  live : F
  bit : Nat → F

def Codebook (sig : Signature) (id : Ty → F) :=
  ∀ a ∈ sig.types, ∀ b ∈ sig.types, id a = id b → a = b

def Valid (sig : Signature) (s : Machine) :=
  ∀ e ∈ s, e.1 ∈ sig.types ∧ ∀ i, e.2 i ≤ 1

noncomputable def live (m : Counts) : F := if m = zero then 0 else 1

noncomputable def encode (id : Ty → F) (v : Entry) : CellF F :=
  ⟨id v.1, live v.2, fun i => Selector.cast (v.2 i)⟩

noncomputable def pack (id : Ty → F) (s : Machine) := s.map (encode id)

def join (x y : F) := x+y-x*y

theorem join_live (f x : Counts) :
    (live (merge f x) : F) = join (live f) (live x) := by
  have both : merge f x = zero ↔ f = zero ∧ x = zero := by
    constructor
    · intro h
      have eq (i : Nat) : f i+x i = 0 := congrFun h i
      constructor <;> funext i <;> have := eq i <;> unfold zero <;> omega
    · rintro ⟨rfl,rfl⟩
      rfl
  unfold live join
  rw [both]
  split <;> split <;> split <;> grind

theorem bit_eq (x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (eq : (Selector.cast x : F) = Selector.cast y) : x=y := by
  have xx : x = 0 ∨ x = 1 := by omega
  have yy : y = 0 ∨ y = 1 := by omega
  rcases xx with rfl|rfl <;> rcases yy with rfl|rfl <;>
    simp only [Selector.cast] at eq <;> grind

theorem disjoint_of_product {f x : Counts} (hf : ∀ i, f i ≤ 1) (hx : ∀ i, x i ≤ 1)
    (eq : ∀ i, (Selector.cast (f i) : F) * Selector.cast (x i) = 0) :
    disjoint f x := by
  intro i
  have := hf i
  have := hx i
  have bad := eq i
  by_cases left : f i = 0
  · exact .inl left
  by_cases right : x i = 0
  · exact .inr right
  rw [show f i = 1 by omega,show x i = 1 by omega, Selector.cast, Selector.cast] at bad
  grind

theorem union_cell {id : Ty → F} {c : Ty} {f x : Counts} (sep : disjoint f x) :
    CellF.mk (id c) (join (live f) (live x))
      (fun i => Selector.cast (f i) + Selector.cast (x i)) = encode id (c,merge f x) := by
  rw [← join_live]
  have eq : (fun i => (Selector.cast (f i) : F) + Selector.cast (x i)) =
      fun i => Selector.cast (merge f x i) := by
    funext i
    unfold merge
    rcases sep i with h|h <;> simp [h,Selector.cast] <;> grind
  rw [eq]
  rfl

-- One selected row of the stack AIR. Control flags and empty-slot
-- checks are factored out. Equality constraints on the successor are
-- encoded directly by constructor indices.
inductive Row (sig : Signature) (id : Ty → F) :
    List (CellF F) → Op → List (CellF F) → Prop where
  | push : s.length < 12 → sig.context[i]? = some a → a ∈ sig.types → AtomMask sig i m →
      Row sig id s (.push i) (encode id (a,m) :: s)
  | app {a b : Ty} {q : Kernel.Grade} {f x : CellF F} {s} :
      q ≠ .zero → Ty.arr a b q ∈ sig.types → a ∈ sig.types → b ∈ sig.types →
      f.tag = id (.arr a b q) → x.tag = id a →
      (q = .many → x.live = 0) → (∀ i, f.bit i * x.bit i = 0) →
      Row sig id (f::x::s) .apply
        (⟨id b,join f.live x.live,fun i => f.bit i + x.bit i⟩::s)
  | pair {a b : Ty} {l r : CellF F} {s} :
      Ty.both a b ∈ sig.types → a ∈ sig.types → b ∈ sig.types →
      l.tag = id a → r.tag = id b → (∀ i, l.bit i = r.bit i) →
      Row sig id (l::r::s) .pair (⟨id (.both a b),join l.live r.live,l.bit⟩::s)
  | fst {a b : Ty} {p : CellF F} {s} :
      Ty.both a b ∈ sig.types → a ∈ sig.types → p.tag = id (.both a b) →
      Row sig id (p::s) .fst (⟨id a,p.live,p.bit⟩::s)
  | snd {a b : Ty} {p : CellF F} {s} :
      Ty.both a b ∈ sig.types → b ∈ sig.types → p.tag = id (.both a b) →
      Row sig id (p::s) .snd (⟨id b,p.live,p.bit⟩::s)

private theorem uncons {sig : Signature} {id : Ty → F} {s : Machine} {cell rest}
    (ok : Valid sig s) (h : pack id s = cell::rest) :
    ∃ a m tail, s = (a,m)::tail ∧ cell = encode id (a,m) ∧ rest = pack id tail ∧
      a ∈ sig.types ∧ (∀ i, m i ≤ 1) ∧ Valid sig tail := by
  cases s with
  | nil => contradiction
  | cons entry tail =>
    obtain ⟨a,m⟩ := entry
    have shape := List.cons.inj h
    obtain ⟨member,bits⟩ := ok (a,m) (by simp)
    exact ⟨a,m,tail,rfl,shape.1.symm,shape.2.symm,member,bits,
      fun v hv => ok v (List.mem_cons_of_mem _ hv)⟩

private theorem prepend {sig : Signature} {s a m}
    (tail : Valid sig s) (member : a ∈ sig.types) (bits : ∀ i, m i ≤ 1) :
    Valid sig ((a,m)::s) := by
  intro e h
  rcases List.mem_cons.mp h with rfl|rest
  · exact ⟨member,bits⟩
  · exact tail e rest

theorem decode {sig : Signature} {id : Ty → F} {s op out}
    (book : Codebook sig id) (before : Valid sig s)
    (row : Row sig id (pack id s) op out) :
    ∃ t, Step sig s op t ∧ Valid sig t ∧ out = pack id t := by
  generalize hs : pack id s = start at row
  cases row with
  | push room hit member mask =>
    subst start
    refine ⟨_, .push (by simpa [pack] using room) hit mask, prepend before member ?_, rfl⟩
    cases mask with
    | many => exact fun _ => Nat.zero_le _
    | linear => intro i; unfold Footprint.singleton; split <;> decide
  | @app a b q f x tail grade fnTy dom cod fEq xEq unrestricted noDup =>
    obtain ⟨ft,m,rest,rfl,rfl,tailEq,funType,left,ok⟩ := uncons before hs
    obtain ⟨xt,n,s,rfl,rfl,rfl,argType,right,last⟩ := uncons ok tailEq.symm
    have eqF := book _ funType _ fnTy fEq
    have eqX := book _ argType _ dom xEq
    subst ft xt
    have split := disjoint_of_product (F:=F) left right noDup
    have bits : ∀ i, merge m n i ≤ 1 := by
      intro i
      unfold merge
      have := left i
      have := right i
      rcases split i with h|h <;> omega
    refine ⟨(b,merge m n)::s,?_,prepend last cod bits,congrArg (· :: pack id s) (union_cell split)⟩
    cases q with
    | zero => contradiction
    | one => exact .linear split
    | many =>
      have eq : (live n : F) = 0 := unrestricted rfl
      unfold live at eq
      split at eq
      · rename_i empty
        subst n
        have identity : merge m zero = m := by funext i; simp [merge,zero]
        rw [identity]
        exact .many
      · grind
  | @pair a b l r tail prod dom cod le re eq =>
    obtain ⟨lt,m,rest,rfl,rfl,tailEq,ltag,left,ok⟩ := uncons before hs
    obtain ⟨rt,n,s,rfl,rfl,rfl,rtag,right,last⟩ := uncons ok tailEq.symm
    have hl := book _ ltag _ dom le
    have hr := book _ rtag _ cod re
    have same : m = n := funext fun i => bit_eq _ _ (left i) (right i) (eq i)
    subst lt rt n
    refine ⟨_,.pair prod,prepend last prod left,?_⟩
    have dup : join (live m : F) (live m) = live m := by
      unfold join live
      split <;> grind
    simp only [pack,List.map_cons,encode,dup]
  | fst prod mem tag =>
    obtain ⟨ty,m,rest,rfl,rfl,rfl,known,bits,last⟩ := uncons before hs
    have := book _ known _ prod tag
    subst ty
    exact ⟨_,.fst,prepend last mem bits,rfl⟩
  | snd prod mem tag =>
    obtain ⟨ty,m,rest,rfl,rfl,rfl,known,bits,last⟩ := uncons before hs
    have := book _ known _ prod tag
    subst ty
    exact ⟨_,.snd,prepend last mem bits,rfl⟩

-- Interspersed no-ops preserve the stack. They consume trace capacity
-- but do not contribute instructions to the decoded program.
inductive Rows (sig : Signature) (id : Ty → F) :
    List (CellF F) → List Op → List (CellF F) → Nat → Prop where
  | done : Rows sig id s [] s 0
  | idle : Rows sig id s ops t n → Rows sig id s ops t (n+1)
  | next : Row sig id s op u → Rows sig id u ops t n → Rows sig id s (op::ops) t (n+1)

theorem Rows.size {sig : Signature} {id : Ty → F} {start code finish n}
    (tr : Rows sig id start code finish n) : code.length ≤ n := by
  induction tr with
  | done => exact Nat.le_refl _
  | idle _ ih => exact Nat.le_succ_of_le ih
  | next _ _ ih => exact Nat.succ_le_succ ih

theorem simulate {sig : Signature} {id : Ty → F} {start code finish n}
    (book : Codebook sig id) (tr : Rows sig id start code finish n)
    {s : Machine} (ok : Valid sig s) (eq : start = pack id s) :
    ∃ t, Trace sig s code t ∧ Valid sig t ∧ finish = pack id t := by
  induction tr generalizing s with
  | done => exact ⟨s,.stop,ok,eq⟩
  | idle _ ih => exact ih ok eq
  | next step _ ih =>
    subst_vars
    obtain ⟨u,op,valid,stepEq⟩ := decode book ok step
    obtain ⟨t,path,last,target⟩ := ih valid stepEq
    exact ⟨t,.more op path,last,target⟩

theorem full_bit (n i : Nat) : full n i ≤ 1 := by
  unfold full units
  split <;> decide

-- The final live summary is unconstrained by the endpoint assertion.
-- Only the public goal type and per-resource membership are needed.
theorem accepted {sig : Signature} {id : Ty → F} {code : List Op} {summary : F} {n : Nat}
    (book : Codebook sig id) (goal : sig.goal ∈ sig.types)
    (header : sig.grades.length = sig.context.length) (size : n ≤ 65535)
    (trace : Rows sig id [] code
      [⟨id sig.goal,summary,fun i => Selector.cast (full (slots sig) i)⟩] n) :
    accept sig code = true := by
  obtain ⟨t, path, valid, eq⟩ := simulate book trace (s:=[]) (by simp [Valid]) rfl
  obtain ⟨a,m,rest,rfl,cell,empty,mem,bits,_⟩ := uncons valid eq.symm
  have ty := book _ goal _ mem (congrArg CellF.tag cell)
  have used : full (slots sig) = m := by
    funext i
    exact bit_eq _ _ (full_bit _ _) (bits i) (congrArg (fun c => c.bit i) cell)
  have nil : rest = [] := by simpa [pack] using empty.symm
  subst rest a m
  exact Stack.checked header (Nat.le_trans trace.size size) path

#print axioms simulate
#print axioms accepted
#print axioms decode
#print axioms disjoint_of_product
#print axioms join_live
end No.StackAir
