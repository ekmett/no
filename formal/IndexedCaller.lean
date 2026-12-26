import CoreCaller

/- An indexed record fixes a proof in separate de Bruijn stacks.
   Recover its variables in the single lexical order of the source. -/
namespace No.LFProducer.IndexedCaller
set_option autoImplicit false
open Explicit (Raw)
open Applications (Target Program)
open Index (Kind Proof Ix)
open IndexEvents (Roles)
open Recovery (Node)
variable {source path : String}

-- A type or index argument occupies a node of its own, so it shares
-- the height and occurrence limits of the rest of the caller.
inductive Item where
  | proof (roles : Roles) (e : Proof)
  | argument (roles : Roles) (ty : Index.Ty)
  -- Curried arithmetic has two applications and a primitive head.
  -- Expose one node at a time, before descending into either operand.
  | partialOp (roles : Roles) (add : Bool) (x : Ix)
  | operator (add : Bool)

-- Consume each binder in lexical order, decrementing the rank only
-- at binders of the requested kind. Only proof slots can continue
-- past the local telescope into the original object declarations.
def slot (kind : Kind) : Roles → Nat → Nat → Node Item
  | [], i, depth => if kind = .proof then .ref (depth+i) else .unsupported
  | k::ks, i, depth =>
    if k = kind then
      match i with
      | 0 => .ref depth
      | j+1 => slot kind ks j (depth+1)
    else slot kind ks i (depth+1)

def view : Item → Node Item
  | .argument ks (.tvar i) => slot .typeVar ks i 0
  -- These positions refer to Header.atoms. Slot zero denotes nat
  -- uniquely, so an embedded Core atom zero cannot use it.
  | .argument _ (.base .nat) => .primitive (.typeSlot 0)
  | .argument _ (.base (.atom (i+1))) => .primitive (.typeSlot (i+1))
  | .proof ks (.localVar i) => slot .proof ks i 0
  | .proof ks (.natural (.var i)) => slot .index ks i 0
  | .proof _ (.natural (.lit n)) => if n < 2^256 then .primitive (.num n) else .unsupported
  | .proof ks (.natural (.add x y)) => .app (.partialOp ks true x) (.proof ks (.natural y))
  | .proof ks (.natural (.mul x y)) => .app (.partialOp ks false x) (.proof ks (.natural y))
  | .partialOp ks add x => .app (.operator add) (.proof ks (.natural x))
  | .operator add => .primitive (if add then .add else .mul)
  | .proof ks (.intro _ b) => .lam (.proof (.index::ks) b)
  | .proof ks (.introTy b) => .lam (.proof (.typeVar::ks) b)
  | .proof ks (.lam _ b) => .lam (.proof (.proof::ks) b)
  | .proof ks (.atNat _ _ f x) => .app (.proof ks f) (.proof ks (.natural x))
  | .proof ks (.atTy _ a f) => .app (.proof ks f) (.argument ks a)
  | .proof ks (.app _ _ f x) => .app (.proof ks f) (.proof ks x)
  | .proof ks (.pair x y) => .pair (.proof ks x) (.proof ks y)
  | .proof ks (.fst _ p) => .proj true (.proof ks p)
  | .proof ks (.snd _ p) => .proj false (.proof ks p)
  | _ => .unsupported

def decoder {h : EventText.Header} : Program source h → Option (Values → Proof)
  | .core .. => none
  | .mixed c => some c.evidence

def recover (old : Target source path) (words : List Nat) : Option Raw := do
  let decode ← decoder old.program
  let cells ← Record.checkedValues old.program.tape words
  let e := decode fun i => cells[i]?.getD 0
  let (t,_) ← Recovery.walk view 256 32768 0 (.proof [] e)
  let g ← EventText.sourceGraph old.header t
  let o ← old.program.openGraph g
  guard (o.words = words)
  return t

-- A shared argument still costs both occurrences, including each
-- curried application and operator. No prefix is a complete index.
#guard (do
  let x := Ix.mul (.var 0) (.lit 2)
  let e := Item.proof [.index] (.natural (.add x x))
  let (_,left) ← Recovery.walk view 5 13 1 e
  guard (left = 0)
  guard ((Recovery.walk view 5 12 1 e).isNone)
  guard ((Recovery.walk view 4 13 1 e).isNone)
  guard ((Recovery.walk view 1 1 0 (.proof [] (.natural (.lit (2^256))))).isNone) :
    Option Unit).isSome

#print axioms recover

-- The lexical variable rank is independent of the declared
-- name table. Slot 0 is reserved for nat, never Core.atom 0.
#guard (do
  let ty := fun a => Recovery.walk view 1 1 1 (.argument [.typeVar] a)
  guard (ty (.tvar 0) == some (.var 0,0) && (ty (.tvar 1)).isNone)
  guard (ty (.base .nat) == some (.atom 0,0) && (ty (.base (.atom 0))).isNone)
  guard (ty (.base (.atom 1)) == some (.atom 3,0))
  guard ((ty (.family 0 .nil)).isNone) : Option Unit).isSome
end No.LFProducer.IndexedCaller
