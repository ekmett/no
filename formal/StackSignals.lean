import StackAir

/- Column equations for a fixed-depth stack with additive resource sets.
   Public choices carry their validated type references. One selector
   bit gates each choice. Slots are indexed from zero at the top. -/
namespace No.StackSignals
open No.Postfix No.Stack No.StackAir No.Usage No.Core
variable {F : Type} [Lean.Grind.Field F]

structure Codes (sig : Signature) (F : Type) [Lean.Grind.Field F] where
  id : Ty → F
  injective : Codebook sig id
  nonempty : ∀ a ∈ sig.types, id a ≠ 0

inductive Action (s : Signature) where
  | push (i : Nat) (ty : Ty) (mask : Counts)
      (hit : s.context[i]? = some ty) (mem : ty ∈ s.types) (use : AtomMask s i mask)
  | app (a b : Ty) (q : Kernel.Grade) (positive : q ≠ .zero)
      (fnTy : Ty.arr a b q ∈ s.types) (dom : a ∈ s.types) (cod : b ∈ s.types)
  | pair (a b : Ty) (prod : Ty.both a b ∈ s.types) (l : a ∈ s.types) (r : b ∈ s.types)
  | fst (a b : Ty) (prod : Ty.both a b ∈ s.types) (l : a ∈ s.types)
  | snd (a b : Ty) (prod : Ty.both a b ∈ s.types) (r : b ∈ s.types)

structure Signals (F : Type) where
  push : F
  app : F
  pair : F
  proj : F
  many : F
  leaf : CellF F
  need : F
  arg : F
  result : F

def empty : CellF F := ⟨0,0,fun _ => 0⟩
def idle : Signals F := ⟨0,0,0,0,0,empty,0,0,0⟩

variable {sig : Signature}

noncomputable def control (c : Codes sig F) : Action sig → Signals F
  | .push _ ty mask _ _ _ => ⟨1,0,0,0,0,encode c.id (ty,mask),0,0,0⟩
  | .app a b q _ _ _ _ => ⟨0,1,0,0,if q = .many then 1 else 0,empty,
      c.id (.arr a b q),c.id a,c.id b⟩
  | .pair a b _ _ _ => ⟨0,0,1,0,0,empty,c.id a,c.id b,c.id (.both a b)⟩
  | .fst a b _ _ => ⟨0,0,0,1,0,empty,c.id (.both a b),0,c.id a⟩
  | .snd a b _ _ => ⟨0,0,0,1,0,empty,c.id (.both a b),0,c.id b⟩

noncomputable def combine (c : Codes sig F) (row : List (Action sig × F)) : Signals F :=
  let field := fun f => Selector.select (fun op => f (control c op)) row
  ⟨field Signals.push,field Signals.app,field Signals.pair,field Signals.proj,field Signals.many,
    ⟨field (fun s => s.leaf.tag),field (fun s => s.leaf.live),
      fun j => field (fun s => s.leaf.bit j)⟩,
    field Signals.need,field Signals.arg,field Signals.result⟩

def Selected (row : List (Action sig × F)) :=
  (∀ p ∈ row, Selector.bit p.2) ∧ Selector.bit (1-Selector.weight row) ∧
    ∀ i ≤ row.length, ∀ j ≤ 1, (Selector.cast i : F) = Selector.cast j → i=j

theorem resolve (c : Codes sig F) {row : List (Action sig × F)} (h : Selected row) :
    combine c row = idle ∨ ∃ a, combine c row = control c a := by
  rcases Selector.one_hot h.1 h.2.1 h.2.2 with ⟨_,none⟩ | ⟨a,_,_,one⟩
  · left
    simp [combine,none,idle,empty]
  · right
    exact ⟨a,by simp [combine,one]⟩

abbrev Slots (F : Type) := Nat → CellF F

def slot (s : List (CellF F)) (i : Nat) := s[i]?.getD empty

def Well (s : List (CellF F)) :=
  s.length ≤ 12 ∧ ∀ e ∈ s, e.tag ≠ 0

def Represents (s : List (CellF F)) (v : Slots F) :=
  Well s ∧ ∀ i, i < 12 → v i = slot s i

def Valid (s : Signals F) (a : Slots F) :=
  s.push * (a 11).tag = 0 ∧
  (s.app+s.pair+s.proj) * (a 0).tag = s.need ∧
  (s.app+s.pair) * (a 1).tag = s.arg ∧
  s.many * (a 1).live = 0 ∧
  (∀ j, s.app * (a 0).bit j * (a 1).bit j = 0) ∧
  (∀ j, s.pair * ((a 0).bit j - (a 1).bit j) = 0)

def top (s : Signals F) (a : Slots F) : CellF F :=
  let pop := s.app+s.pair
  let stay := 1-s.push-pop-s.proj
  let x := a 0
  let y := a 1
  ⟨s.leaf.tag + s.result + stay*x.tag,
   s.leaf.live + (pop*join x.live y.live + s.proj*x.live) + stay*x.live,
   fun j => s.leaf.bit j + s.app*(x.bit j + y.bit j) + (stay+s.proj+s.pair)*x.bit j⟩

def next (s : Signals F) (a : Slots F) (i : Nat) : CellF F :=
  let pop := s.app+s.pair
  let stay := 1-s.push-pop-s.proj
  let x := a i
  let y := a (i+1)
  let z := if i+2 < 12 then a (i+2) else empty
  ⟨s.push*x.tag + pop*z.tag + (stay+s.proj)*y.tag,
   s.push*x.live + pop*z.live + (stay+s.proj)*y.live,
   fun j => s.push*x.bit j + pop*z.bit j + (stay+s.proj)*y.bit j⟩

def Updates (s : Signals F) (a b : Slots F) :=
  b 0 = top s a ∧ ∀ i, i+1 < 12 → b (i+1) = next s a i

private theorem add_zero (x : F) : x+0=x := by grind
private theorem zero_add (x : F) : 0+x=x := by grind
private theorem sub_zero (x : F) : x-0=x := by grind
private theorem sub_self (x : F) : x-x=0 := by grind

attribute [local simp] add_zero zero_add sub_zero sub_self Lean.Grind.Semiring.one_mul
  Lean.Grind.Semiring.zero_mul

-- Separate the three shifts of the stack tail. In a pop, the slot just
-- beyond the physical end must be empty instead of an unconstrained read.
theorem tail_push {s : Signals F} {a b : Slots F} (out : Updates s a b)
    (push : s.push = 1) (app : s.app = 0) (pair : s.pair = 0) (proj : s.proj = 0) :
    ∀ i, i+1 < 12 → b (i+1) = a i := by
  intro i hi
  rw [out.2 i hi]
  simp [next,push,app,pair,proj]

theorem tail_keep {s : Signals F} {a b : Slots F} (out : Updates s a b)
    (push : s.push = 0) (app : s.app = 0) (pair : s.pair = 0)
    (proj : s.proj = 0 ∨ s.proj = 1) :
    ∀ i, i+1 < 12 → b (i+1) = a (i+1) := by
  intro i hi
  rw [out.2 i hi]
  rcases proj with h|h <;> simp [next,push,app,pair,h]

theorem tail_pop {s : Signals F} {a b : Slots F} (out : Updates s a b)
    (push : s.push = 0) (pop : s.app+s.pair = 1) (proj : s.proj = 0) :
    ∀ i, i+1 < 12 → b (i+1) = if i+2 < 12 then a (i+2) else empty := by
  intro i hi
  rw [out.2 i hi]
  simp [next,push,pop,proj]

theorem unchanged {s : List (CellF F)} {a b : Slots F} (rep : Represents s a)
    (out : Updates idle a b) : Represents s b := by
  refine ⟨rep.1,?_⟩
  intro i hi
  rw [← rep.2 i hi]
  cases i with
  | zero => rw [out.1]; simp [top,idle,empty]
  | succ i => exact tail_keep out rfl rfl rfl (.inl rfl) i hi

private theorem emit_pop {left right : CellF F} {xs : List (CellF F)} {a b : Slots F}
    {s : Signals F} (rep : Represents (left::right::xs) a) (out : Updates s a b)
    (push : s.push = 0) (pop : s.app+s.pair = 1) (proj : s.proj = 0)
    {head : CellF F} (nz : head.tag ≠ 0) (atTop : top s a = head) :
    Represents (head::xs) b := by
  obtain ⟨⟨size,all⟩,same⟩ := rep
  simp only [List.length_cons] at size
  refine ⟨⟨by simp; omega,?_⟩,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact nz
    · exact all x (by simp [h])
  intro i hi
  cases i with
  | zero => exact out.1.trans atTop
  | succ i =>
    rw [tail_pop out push pop proj i hi]
    split
    · rename_i valid
      exact same (i+2) valid
    · simp [slot,List.getElem?_eq_none (by omega : xs.length ≤ i)]

private theorem emit_proj {x : CellF F} {xs : List (CellF F)} {a b : Slots F}
    {s : Signals F} (rep : Represents (x::xs) a) (out : Updates s a b)
    (push : s.push = 0) (app : s.app = 0) (pair : s.pair = 0) (proj : s.proj = 1)
    {head : CellF F} (nz : head.tag ≠ 0) (atTop : top s a = head) :
    Represents (head::xs) b := by
  refine ⟨⟨rep.1.1,?_⟩,?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact nz
    · exact rep.1.2 y (by simp [h])
  intro i hi
  cases i with
  | zero => exact out.1.trans atTop
  | succ i => exact (tail_keep out push app pair (.inr proj) i hi).trans (rep.2 _ hi)

def op : Action sig → Op
  | .push i .. => .push i
  | .app .. => .apply
  | .pair .. => .pair
  | .fst .. => .fst
  | .snd .. => .snd

private theorem first_two {s : List (CellF F)} {a : Slots F}
    (rep : Represents s a) (second : (a 1).tag ≠ 0) :
    ∃ xs, s = a 0 :: a 1 :: xs := by
  have head := rep.2 0 (by decide)
  have next := rep.2 1 (by decide)
  cases s with
  | nil => rw [next] at second; contradiction
  | cons x xs =>
    cases xs with
    | nil => rw [next] at second; contradiction
    | cons y tail => exact ⟨tail,by rw [head,next]; rfl⟩

private theorem first {s : List (CellF F)} {a : Slots F}
    (rep : Represents s a) (nonzero : (a 0).tag ≠ 0) :
    ∃ xs, s = a 0 :: xs := by
  have head := rep.2 0 (by decide)
  cases s with
  | nil => rw [head] at nonzero; contradiction
  | cons x xs => exact ⟨xs,by rw [head]; rfl⟩

theorem active {s : List (CellF F)} {a b : Slots F} {book : Codes sig F} {action : Action sig}
    (rep : Represents s a) (ok : Valid (control book action) a)
    (out : Updates (control book action) a b) :
    ∃ t, Row sig book.id s (op action) t ∧ Represents t b := by
  cases action with
  | push i ty mask hit mem use =>
    have bottom : (a 11).tag = 0 := by simpa [control] using ok.1
    have room : s.length < 12 := by
      apply Nat.lt_of_not_ge
      intro full
      rw [rep.2 11 (by decide),slot,List.getElem?_eq_getElem full] at bottom
      exact rep.1.2 _ (List.getElem_mem full) bottom
    refine ⟨_, .push room hit mem use, ⟨⟨by rw [List.length_cons]; omega,?_⟩,?_⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact book.nonempty ty mem
      · exact rep.1.2 _ h
    intro k small
    cases k with
    | zero => rw [out.1]; simp [control,top,slot]
    | succ j => exact (tail_push out rfl rfl rfl rfl j small).trans (rep.2 j (by omega))
  | app dom cod q pos fnTy argTy codTy =>
    have fn : (a 0).tag = book.id (.arr dom cod q) := by simpa [control] using ok.2.1
    have arg : (a 1).tag = book.id dom := by simpa [control] using ok.2.2.1
    have live : q = .many → (a 1).live = 0 := by
      intro qeq
      simpa [control,qeq] using ok.2.2.2.1
    have separate : ∀ i, (a 0).bit i * (a 1).bit i = 0 := by simpa [control] using ok.2.2.2.2.1
    obtain ⟨xs,rfl⟩ := first_two rep (arg ▸ book.nonempty dom argTy)
    refine ⟨_,.app pos fnTy argTy codTy fn arg live separate,?_⟩
    exact emit_pop rep out rfl (by simp [control]) rfl (book.nonempty _ codTy)
      (by simp [top,control,empty])
  | pair x y prod l r =>
    have left : (a 0).tag = book.id x := by simpa [control] using ok.2.1
    have right : (a 1).tag = book.id y := by simpa [control] using ok.2.2.1
    have equal : ∀ i, (a 0).bit i = (a 1).bit i := by
      intro i
      have h := ok.2.2.2.2.2 i
      simp [control] at h
      grind
    obtain ⟨xs,rfl⟩ := first_two rep (right ▸ book.nonempty y r)
    refine ⟨_,.pair prod l r left right equal,?_⟩
    exact emit_pop rep out rfl (by simp [control]) rfl (book.nonempty _ prod)
      (by simp [top,control,empty])
  | fst x y prod l =>
    have tag : (a 0).tag = book.id (.both x y) := by simpa [control] using ok.2.1
    obtain ⟨xs,rfl⟩ := first rep (tag ▸ book.nonempty _ prod)
    refine ⟨_,.fst prod l tag,?_⟩
    exact emit_proj rep out rfl rfl rfl rfl (book.nonempty _ l) (by simp [top,control,empty])
  | snd x y prod r =>
    have tag : (a 0).tag = book.id (.both x y) := by simpa [control] using ok.2.1
    obtain ⟨xs,rfl⟩ := first rep (tag ▸ book.nonempty _ prod)
    refine ⟨_,.snd prod r tag,?_⟩
    exact emit_proj rep out rfl rfl rfl rfl (book.nonempty _ r) (by simp [top,control,empty])

inductive Physical (book : Codes sig F) : Slots F → Slots F → Nat → Prop where
  | terminal : Physical book a a 0
  | step {flags : List (Action sig × F)} {a b z : Slots F} {n : Nat} :
      Selected flags → Valid (combine book flags) a → Updates (combine book flags) a b →
      Physical book b z n → Physical book a z (n+1)

theorem decoded {book : Codes sig F} {a z n} (tr : Physical book a z n)
    {s : List (CellF F)} (start : Represents s a) :
    ∃ t code, Rows sig book.id s code t n ∧ Represents t z := by
  induction tr generalizing s with
  | terminal => exact ⟨s,[],.done,start⟩
  | @step flags a b z n selected valid out _ ih =>
    rcases resolve book selected with noOp | ⟨action, chosen⟩
    · rw [noOp] at out
      obtain ⟨t,code,tail,last⟩ := ih (unchanged start out)
      exact ⟨t,code,.idle tail,last⟩
    · rw [chosen] at valid out
      obtain ⟨r,head,rep⟩ := active start valid out
      obtain ⟨t,code,tail,last⟩ := ih rep
      exact ⟨t,op action :: code,.next head tail,last⟩

theorem evidence {book : Codes sig F} {a z n} (tr : Physical book a z n)
    (header : sig.grades.length = sig.context.length) (goal : sig.goal ∈ sig.types)
    (size : n ≤ 65535)
    (init : ∀ i, i < 12 → a i = empty)
    (target : (z 0).tag = book.id sig.goal) (bottom : (z 1).tag = 0)
    (used : ∀ j, (z 0).bit j = Selector.cast (Footprint.full (slots sig) j)) :
    ∃ code, accept sig code = true := by
  have start : Represents [] a := ⟨by simp [Well],fun i hi => init i hi⟩
  obtain ⟨t,code,path,rep⟩ := decoded tr start
  obtain ⟨rest,rfl⟩ := first rep (target ▸ book.nonempty _ goal)
  have nil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons x xs =>
      rw [rep.2 1 (by decide)] at bottom
      exact False.elim (rep.1.2 x (by simp) bottom)
  subst rest
  have cell : z 0 = ⟨book.id sig.goal,(z 0).live,fun j => Selector.cast (Footprint.full (slots sig) j)⟩ := by
    rw [← target,← funext used]
  rw [cell] at path
  exact ⟨code,StackAir.accepted book.injective goal header size path⟩

#print axioms decoded
#print axioms evidence
#print axioms active
#print axioms tail_pop
#print axioms resolve
end No.StackSignals
