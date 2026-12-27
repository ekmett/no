import LFRelativeSource
import DecimalText

/- The source stores product tags in preorder, including products inside
   arguments of type families. Recover each domain separately before using
   its visibility to render applications of a locally bound function. -/
namespace No.LFRelative.Readback
set_option autoImplicit false
open Explicit (Raw)

inductive Shape where
  | leaf
  | rigid
  | pi (hidden : Bool) (domain body : Shape)
  deriving DecidableEq, Repr

-- A variable can be replaced by a product. The primitive void
-- unfolds to one. Other globals in this signature are opaque.
def Shape.global (i : Nat) : Shape := if i = 1 then .leaf else .rigid

def Shape.applied : Shape → Shape
  | .rigid => .rigid
  | _ => .leaf

def Shape.arity : Shape → Nat
  | .pi _ _ b => b.arity + 1
  | _ => 0

def Shape.fixed : Shape → Bool
  | .pi _ _ b => b.fixed
  | .rigid => true
  | .leaf => false

def split : Raw → List String → Option (Shape × List String)
  | .pi _ a b, tag :: ts => do
    guard (tag ∈ ["arrow","pi","implicit"])
    let (x,ts) ← split a ts
    let (y,ts) ← split b ts
    return (.pi (tag == "implicit") x y,ts)
  | .app f x,ts => do
    let (fn,ts) ← split f ts
    let (_,ts) ← split x ts
    return (fn.applied,ts)
  | .atom i,ts => some (.global i,ts)
  | .var _,ts => some (.leaf,ts)
  -- A bounded index in a declaration consumes no product marker.
  | .num n,ts => if n < 2^256 then some (.rigid,ts) else none
  -- The comparison head consumes no product tag. Its indices are
  -- ordinary applications, with their own syntax and scope checks.
  | .lt,ts | .ne,ts | .nat,ts | .universe,ts => some (.rigid,ts)
  | _,_ => none

def shape (ty : Raw) (binders : List String) : Option Shape := do
  let (s,[]) ← split ty binders | failure
  return s

-- A result headed by a variable is fixed only if the head refers
-- past all parameters of the local function to an earlier goal binder.
def ambientHead (depth outer : Nat) : Raw → Bool
  | .var i => decide (depth ≤ i ∧ i < depth + outer)
  | .app f _ => ambientHead depth outer f
  | _ => false

def ambient (outer : Nat) (t : Raw) :=
  let (bs,result) := Eliminators.telescope t
  ambientHead bs.length outer result

def Shape.pin : Shape → Shape
  | .pi h a b => .pi h a b.pin
  | _ => .rigid

-- Check the entire type at the introduction of each goal binder.
-- A residual codomain of a partial application never gains a pin.
def localShapes (outer : Nat) : Raw → Shape → Shape
  | .pi _ a b,.pi h x y =>
    .pi h (if ambient outer a then x.pin else x) (localShapes (outer+1) b y)
  | _,v => v

def goalShape (s : Source) :=
  (shape s.goal s.binders).map (localShapes 0 s.goal)

-- The source may repeat or shadow a binder. Use the depth of its
-- introduction, independent of the spelling in the source declaration.
def binder (depth : Nat) : String := "X" ++ toString depth

private theorem binder_front (i : Nat) : (binder i).front = 'X' := rfl

private theorem upper_avoid {xs : List String} (lower : xs.all (·.front.isLower) = true)
    (i : Nat) : binder i ∉ xs := by
  intro h
  have bad := List.all_eq_true.mp lower _ h
  rw [binder_front] at bad
  contradiction

theorem binder_valid (i : Nat) : LFSyntax.identifier (binder i) = true := by
  simp only [LFSyntax.identifier,Bool.and_eq_true,binder_front,Bool.not_eq_true']
  refine ⟨⟨⟨?_,by decide⟩,?_⟩,?_⟩
  · rw [String.isEmpty,beq_eq_false_iff_ne]
    intro eq
    have h := congrArg String.Pos.byteIdx eq
    change String.utf8ByteSize.go ('X' :: (toString i).data) = 0 at h
    rw [String.utf8ByteSize.go,show 'X'.utf8Size = 1 by rfl] at h
    omega
  · apply List.all_eq_true.mpr
    intro c hit
    change c ∈ 'X' :: (toString i).data at hit
    rcases List.mem_cons.mp hit with rfl|inTail
    · decide
    · simp [LFSyntax.Lexer.part,Char.isAlphanum,(DecimalText.decimal i).1 c inTail]
  · exact Bool.eq_false_iff.mpr (fun mem => upper_avoid (by decide) i (List.contains_iff_mem.mp mem))

theorem binder_distinct (i j : Nat) : binder i = binder j ↔ i = j := by
  refine ⟨fun e => ?_, fun e => congrArg binder e⟩
  have same := congrArg (fun t : String => DecimalText.decimalValue t.data.tail) e
  change DecimalText.decimalValue (toString i).data = DecimalText.decimalValue (toString j).data at same
  rwa [(DecimalText.decimal i).2,(DecimalText.decimal j).2] at same

theorem binder_global {n : String} (valid : LFSyntax.constantName n = true) (i : Nat) :
    binder i ≠ n := by
  rintro rfl
  have low := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
  rw [binder_front] at low
  contradiction

theorem binder_builtin (i : Nat) : binder i ∉ ["nat","int","void","of_nat","type"] :=
  upper_avoid (by decide) i

theorem binder_slot {n i : Nat} (hi : i < n) :
    ((List.range n).reverse.map binder).idxOf? (binder (n-1-i)) = some i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.reverse_append,show [n].reverse = [n] by rfl,List.singleton_append,
      List.map_cons,List.idxOf?_cons]
    cases i with
    | zero => simp
    | succ i =>
      rw [show n+1-1-(i+1) = n-1-i by omega]
      rw [ih (i:=i) (by omega)]
      simp [binder_distinct,show n ≠ n-1-i by omega]

theorem binder_lookup {locals : Syntax.Locals} {n i : Nat} {p : String × Syntax.Parameters}
    (g : Syntax.Globals) (names : locals.map Prod.fst = (List.range n).reverse.map binder)
    (hi : i < n) (slot : locals[i]? = some p) :
    Syntax.lookup g locals (binder (n-1-i)) = some {raw := .var i, pending := p.2} := by
  rw [Syntax.lookup,names,binder_slot hi]
  simp [slot]

theorem binder_disjoint {name : String} (ok : LFSyntax.constantName name = true) (n : Nat) :
    name ∉ (List.range n).reverse.map binder := by
  intro h
  obtain ⟨j,_,same⟩ := List.mem_map.mp h
  exact binder_global ok j same

theorem binder_disjoint_builtin (name : String) (ok : name ∈ ["nat","int","void","of_nat"])
    (n : Nat) : name ∉ (List.range n).reverse.map binder := by
  intro h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact upper_avoid (by decide) j ok

theorem symbols_names (s : Source) :
    s.symbols.map Prod.fst = ["nat","int","void","of_nat"] ++ s.decls.map Entry.name := by
  rw [Source.symbols,List.map_append]
  congr 1
  have h := congrArg (List.map Entry.name) (List.zipIdx_map_fst 0 s.decls)
  rw [List.map_map] at h ⊢
  exact h

theorem symbols_unique {src : String} {s : Source} (ok : parse src = some s) :
    (s.symbols.map Prod.fst).Nodup := by
  rw [symbols_names]
  have parsed := parse_iff.mp ok
  refine List.nodup_append.mpr ⟨by decide,(List.nodup_cons.mp parsed.names).2,?_⟩
  rintro a ha b hb rfl
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hd
  obtain ⟨_,_,_,_,_,_,_,_,row,_⟩ := parsed.declaration hi
  have legal := row.legal
  simp at ha
  rcases ha with h|h|h|h <;> rw [h] at legal <;> revert legal <;> decide

/-- Each product consumes its own marker, then those of the domain,
    then those of the body. Applications have no product to offer, but
    the markers of both children still belong to this subtree. -/
inductive Marked : Raw → List String → Shape → Prop where
  | atom (i) : Marked (.atom i) [] (.global i)
  | var (i) : Marked (.var i) [] .leaf
  | num {n} (bounded : n < 2^256) : Marked (.num n) [] .rigid
  | less : Marked .lt [] .rigid
  | different : Marked .ne [] .rigid
  | nat : Marked .nat [] .rigid
  | universe : Marked .universe [] .rigid
  | pi {q a b tag xs ys x y} (valid : tag ∈ ["arrow","pi","implicit"])
      (dom : Marked a xs x) (body : Marked b ys y) :
      Marked (.pi q a b) (tag :: (xs ++ ys)) (.pi (tag == "implicit") x y)
  | app {f a xs ys x y} (fn : Marked f xs x) (arg : Marked a ys y) :
      Marked (.app f a) (xs ++ ys) x.applied

variable {t : Raw} {ts rest : List String} {v : Shape}

theorem Marked.split_append (h : Marked t ts v) (tail : List String) :
    split t (ts ++ tail) = some (v,tail) := by
  induction h generalizing tail with
  | pi ok _ _ a b => simp [split,guard,ok,a,b]
  | app _ _ f a => simp [split,f,a]
  | num small => simp [split,small]
  | _ => rfl

private theorem consumed (hit : split t ts = some (v,rest)) :
    ∃ xs, ts = xs ++ rest ∧ Marked t xs v := by
  induction t generalizing ts rest v with
  | pi q a b aih bih =>
    cases ts with
    | nil => contradiction
    | cons tag ts =>
      rw [split] at hit
      obtain ⟨_,ok,more⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨⟨x,mid⟩,left,more⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨⟨y,tail⟩,right,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      obtain ⟨as,rfl,dom⟩ := aih left
      obtain ⟨bs,rfl,body⟩ := bih right
      have valid : tag ∈ ["arrow","pi","implicit"] := by
        by_cases h : tag ∈ ["arrow","pi","implicit"]
        · exact h
        · simp only [guard,if_neg h] at ok
          contradiction
      exact ⟨_,by simp,.pi valid dom body⟩
  | app f a fih aih =>
    rw [split] at hit
    obtain ⟨⟨x,mid⟩,left,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨y,tail⟩,right,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨as,rfl,fn⟩ := fih left
    obtain ⟨bs,rfl,arg⟩ := aih right
    exact ⟨_,by simp,.app fn arg⟩
  | num n =>
    rw [split] at hit
    split at hit
    · cases hit
      exact ⟨[],rfl,.num (by assumption)⟩
    contradiction
  | _ => first | contradiction | (cases hit; exact ⟨[],rfl,by constructor⟩)

theorem shape_iff : shape t ts = some v ↔ Marked t ts v := by
  constructor
  · intro hit
    unfold shape at hit
    obtain ⟨⟨x,tail⟩,found,last⟩ := Option.bind_eq_some_iff.mp hit
    cases tail with
    | nil =>
      cases last
      obtain ⟨_,rfl,ok⟩ := consumed found
      simpa using ok
    | cons => contradiction
  · intro ok
    have full := ok.split_append []
    rw [List.append_nil] at full
    rw [shape,full]
    rfl

theorem split_lift (n d : Nat) (a : Raw) (tags : List String) :
    split (Eliminators.lift n d a) tags = split a tags := by
  induction a generalizing d tags with
  | var i => rw [Eliminators.lift]; split <;> rfl
  | pi q a b ia ib => cases tags <;> simp [Eliminators.lift,split,ia,ib]
  | app f x fi xi => simp [Eliminators.lift,split,fi,xi]
  | _ => rfl

-- A hidden argument inside a function domain does not change the
-- visibility of the following argument to the enclosing function.
#guard Id.run do
  let some s := parse "p' : {0 n : nat} -> type\n%synth g : (0 f : {0 x : nat} -> type, 0 int : nat) -> f {int}"
    | return false
  let expected := Shape.pi false (.pi true .rigid .rigid) (.pi false .rigid .leaf)
  return shape s.goal s.binders == some expected &&
    (shape s.goal s.binders.tail).isNone && (shape s.goal ("pi" :: s.binders)).isNone

#print axioms binder_valid
#print axioms binder_distinct
#print axioms binder_global
#print axioms binder_builtin
#print axioms binder_slot
#print axioms binder_lookup
#print axioms binder_disjoint
#print axioms binder_disjoint_builtin
#print axioms symbols_names
#print axioms symbols_unique
#print axioms Marked.split_append
#print axioms shape_iff
#print axioms split_lift

end No.LFRelative.Readback
