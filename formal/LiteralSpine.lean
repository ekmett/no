import ClaimBindings

/- The scalar fragment of Kernel::reduce_head and visit_arguments.
   Immediates occupy one node. A widening is an application to the
   registered opaque of_nat constant. All earlier node IDs survive. -/
namespace No.LiteralSpine
open WordPool ClaimBindings SharedCalc.Pooled

inductive Node where
  | widening
  | family (name : String)
  | num (w : Word)
  | integer (w : Word)
  | app (fn arg : Nat)
  | other

abbrev Arena := Array Node

structure Extends (a b : Arena) : Prop where
  kept : ∀ {i : Nat} {x : Node}, a[i]? = some x → b[i]? = some x

theorem Extends.refl (a : Arena) : Extends a a := ⟨fun h => h⟩

theorem Extends.trans {a b c} (one : Extends a b) (two : Extends b c) :
    Extends a c := ⟨fun h => two.kept (one.kept h)⟩

theorem push (a : Arena) (x : Node) : Extends a (a.push x) := by
  constructor
  intro i y old
  have inside := (Array.getElem?_eq_some_iff.mp old).choose
  simp [Array.getElem?_push,Nat.ne_of_lt inside,old]

variable {a b : Arena} {ofNat family root : Nat} {x : Head}

-- A recognized application is identified by the registered constant
-- ID. An unrelated constant with the same display name is ineligible.
def At (a : Arena) (ofNat i : Nat) : Head → Prop
  | .nat w => a[i]? = some (.num w)
  | .integer w => a[i]? = some (.integer w)
  | .cast w => ∃ j, a[i]? = some (.app ofNat j) ∧ a[j]? = some (.num w)

theorem At.kept (ext : Extends a b) (seen : At a ofNat root x) : At b ofNat root x := by
  cases x with
  | nat | integer => exact ext.kept seen
  | cast =>
    obtain ⟨j,call,arg⟩ := seen
    exact ⟨j,ext.kept call,ext.kept arg⟩

def emit (a : Arena) (ofNat : Nat) : Head → Arena × Nat
  | .nat w => (a.push (.num w),a.size)
  | .integer w => (a.push (.integer w),a.size)
  | .cast w => ((a.push (.num w)).push (.app ofNat a.size),a.size+1)

theorem newest (a : Arena) (x : Node) : (a.push x)[a.size]? = some x := by simp

theorem emitted (a : Arena) (ofNat : Nat) (x : Head) :
    let (b,i) := emit a ofNat x
    Extends a b ∧ At b ofNat i x := by
  cases x with
  | nat => exact ⟨push ..,by simp [At]⟩
  | integer => exact ⟨push ..,by simp [At]⟩
  | cast w =>
    refine ⟨(push ..).trans (push ..),a.size,?_,?_⟩
    · simpa only [Array.size_push] using newest (a.push (.num w)) (.app ofNat a.size)
    · exact (push _ _).kept (newest ..)

def payload : Head → Handle
  | .nat w => ⟨w,true⟩
  | .integer w | .cast w => ⟨w,false⟩

def ticks : Head → Nat
  | .cast _ => 3
  | _ => 1

def next (a : Arena) : Head → Arena
  | .cast w => a.push (.integer w)
  | _ => a

theorem extends_next (a x) : Extends a (next a x) := by
  cases x
  · exact .refl _
  · exact .refl _
  · exact push ..

-- Descend to the application, then the primitive, then the suspended
-- argument. The integer result is pushed without another head descent.
def reduce (a : Arena) (ofNat root : Nat) : Nat → Option (Arena × Nat × Nat)
  | 0 => none
  | fuel+1 => do
    match ← a[root]? with
    | .num _ | .integer _ => return (a,root,fuel)
    | .app f i =>
      let n+1 := fuel | none
      let .widening ← a[f]? | none
      guard (f = ofNat)
      let rest+1 := n | none
      let .num w ← a[i]? | none
      return (a.push (.integer w),a.size,rest)
    | _ => none

def scalar (a : Arena) (i : Nat) : Option Handle := do
  match ← a[i]? with
  | .num w => return ⟨w,true⟩
  | .integer w => return ⟨w,false⟩
  | _ => none

def resultAt (a : Arena) (root : Nat) : Head → Nat
  | .cast _ => a.size
  | _ => root

theorem reduced (registered : a[ofNat]? = some .widening) (seen : At a ofNat root x)
    (fuel : Nat) :
    let b := next a x
    let i := resultAt a root x
    scalar b i = some (payload x) ∧
      reduce a ofNat root fuel =
        if ticks x ≤ fuel then some (b,i,fuel-ticks x) else none := by
  cases x with
  | nat w =>
    rw [At] at seen
    cases fuel <;> simp [scalar,next,resultAt,payload,reduce,seen,ticks]
  | integer w =>
    rw [At] at seen
    cases fuel <;> simp [scalar,next,resultAt,payload,reduce,seen,ticks]
  | cast w =>
    obtain ⟨i,call,arg⟩ := seen
    match fuel with
    | 0 | 1 | 2 | _+3 =>
      simp [scalar,next,resultAt,payload,reduce,call,registered,arg,ticks,guard]

def reader (a : Arena) (ofNat : Nat) : Reader := fun x => do
  let (b,i) := emit a ofNat x
  let (c,j,_) ← reduce b ofNat i (ticks x)
  scalar c j

theorem reader_eq (registered : a[ofNat]? = some .widening) (x : Head) :
    reader a ofNat x = some (payload x) := by
  have seen := emitted a ofNat x
  rw [reader]
  cases place : emit a ofNat x with
  | mk b i =>
    rw [place] at seen
    obtain ⟨direct,ok⟩ := reduced (seen.1.kept registered) seen.2 (ticks x)
    simp [ok,direct]

theorem faithful (registered : a[ofNat]? = some .widening) : Correct (reader a ofNat) :=
  ⟨fun w => reader_eq registered (.nat w),fun w => reader_eq registered (.integer w),
    fun w => reader_eq registered (.cast w)⟩

-- Traversal is rightmost first. A shared argument may be visited
-- repeatedly. No uniqueness hypothesis is imposed on the argument IDs.
inductive Spine (a : Arena) (ofNat family : Nat) : Nat → List Head → Prop
  | base {name} : a[family]? = some (.family name) → Spine a ofNat family family []
  | app {g f i x xs} : a[g]? = some (.app f i) → At a ofNat i x →
      Spine a ofNat family f xs → Spine a ofNat family g (x::xs)

variable {xs : List Head}

theorem Spine.kept (ext : Extends a b) (shape : Spine a ofNat family root xs) :
    Spine b ofNat family root xs := by
  induction shape with
  | base seen => exact .base (ext.kept seen)
  | app seen arg _ ih => exact .app (ext.kept seen) (arg.kept ext) ih

def build (a : Arena) (ofNat family : Nat) : List Head → Arena × Nat
  | [] => (a,family)
  | x::xs =>
    let (b,f) := build a ofNat family xs
    let (c,i) := emit b ofNat x
    (c.push (.app f i),c.size)

theorem built {name} (declared : a[family]? = some (.family name)) (ofNat) (xs) :
    let (b,i) := build a ofNat family xs
    Extends a b ∧ Spine b ofNat family i xs ∧ xs.length ≤ b.size := by
  induction xs with
  | nil => exact ⟨.refl _,.base declared,Nat.zero_le _⟩
  | cons x xs ih =>
    rw [build]
    cases initial : build a ofNat family xs with
    | mk b f =>
      rw [initial] at ih
      obtain ⟨older,spine,size⟩ := ih
      dsimp only
      have term := emitted b ofNat x
      have grows : b.size ≤ (emit b ofNat x).1.size := by cases x <;> simp [emit] <;> omega
      cases placed : emit b ofNat x with
      | mk c i =>
        rw [placed] at term grows
        dsimp only at grows
        obtain ⟨prev,seen⟩ := term
        let last := push c (.app f i)
        exact ⟨(older.trans prev).trans last,.app (newest c _) (seen.kept last)
          (spine.kept (prev.trans last)),by simp;omega⟩

def cost (xs : List Head) := (xs.map ticks).sum

def read (pool : Pool) (x : Head) :=
  WordPool.read pool (payload x).word (payload x).natural

-- A separate structural bound is supplied by the size of the arena.
-- Only reduce consumes LF fuel. The application walk itself is free.
def visit (pool : Pool) (ofNat : Nat) :
    Nat → Arena → Nat → Nat → Option (Arena × Nat × Nat × List AnswerKey.Part)
  | limit,a,g,fuel => do
    match ← a[g]? with
    | .family _ => return (a,g,fuel,[])
    | .app f i =>
      let n+1 := limit | none
      let (b,j,left) ← reduce a ofNat i fuel
      let r ← scalar b j
      let cell ← WordPool.read pool r.word r.natural
      let (c,k,rest,parts) ← visit pool ofNat n b f left
      return (c,k,rest,cell.append ++ parts)
    | _ => none

variable {pool : Pool} {cells : List AnswerKey.Cell} {n : Nat}

theorem visited (registered : a[ofNat]? = some .widening)
    (shape : Spine a ofNat family root xs) (limit : xs.length ≤ n)
    (loaded : xs.mapM (read pool) = some cells) (fuel) :
    visit pool ofNat n a root fuel =
      if cost xs ≤ fuel then
        some (xs.foldl next a,family,fuel-cost xs,cells.flatMap AnswerKey.Cell.append)
      else none := by
  induction xs generalizing a n root fuel cells with
  | nil =>
    cases shape with
    | base head =>
      cases loaded
      rw [visit]
      simp [head,cost]
  | cons x xs ih =>
    cases shape with
    | @app _ f i _ _ call arg rest =>
      cases n with
      | zero => contradiction
      | succ n =>
        simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at loaded
        obtain ⟨c,first,tail,more,rfl⟩ := loaded
        obtain ⟨literal,head⟩ := reduced registered arg fuel
        have extend := extends_next a x
        have after := ih (extend.kept registered) (rest.kept extend)
          (Nat.le_of_succ_le_succ limit) more (fuel-ticks x)
        have total : cost (x::xs) = ticks x + cost xs := by simp [cost]
        rw [visit,total]
        rw [read] at first
        by_cases ok : ticks x ≤ fuel
        · rw [if_pos ok] at head
          simp only [call,head,literal,first,after,bind,Option.bind,pure,List.foldl_cons,
            List.flatMap_cons]
          by_cases enough : cost xs ≤ fuel-ticks x
          · rw [if_pos enough,if_pos (by omega : ticks x + cost xs ≤ fuel)]
            simp [Nat.sub_sub]
          · rw [if_neg enough,if_neg (by omega : ¬ticks x + cost xs ≤ fuel)]
        · rw [if_neg ok] at head
          simp [call,head,show ¬ticks x + cost xs ≤ fuel by omega]

-- A suspended argument under a different constant is not a
-- widening, even when the observed argument is a valid numeral.
#guard Id.run do
  let nodes := #[Node.widening,.widening,.num (single 7),.app 1 2]
  return (reduce nodes 0 3 3).isNone && (reduce nodes 1 3 2).isNone &&
    (reduce nodes 1 3 3).isSome

#print axioms reduced
#print axioms faithful
#print axioms built
#print axioms visited
end No.LiteralSpine
