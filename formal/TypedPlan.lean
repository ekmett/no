import PlanTree
import ChoiceBest

/- A typed row fixes its usage footprint at planning time. Its ordinal
   choices may still select many terms. Every term satisfies an extra
   predicate and recovers exactly its own choices. -/
namespace No.TypedPlan
set_option autoImplicit false
open Index
open PlanTree (Scope Result)
open Kernel (Grade)
open UseCount (Pair)

abbrev Key := Option (Nat × Option Nat)

def key : Proof → Key
  | .localVar i => some (i,none)
  | .atTy _ (.base (.atom c)) (.localVar i) => some (i,some c)
  | .app _ _ f _ => key f
  | _ => none

-- Count nodes of a class caller after implicit insertion. The erased
-- carrier introduced by a class call adds an application and an atom.
-- The annotations on an application do not count as separate terms.
def nodes : Proof → Nat
  | .lam _ e => nodes e + 1
  | .app _ _ f x | .pair f x => nodes f + nodes x + 1
  | .atTy _ _ f => nodes f + 2
  | _ => 1

structure Route (s : Scope) (a : Ty) (u : Pair) (G : Proof → Prop) where
  row : PlanTree.Tagged s (fun e _ => Result s a e u ∧ G e) key
  fixed : row.demand = []
  best : ChoiceTape.Best row.bases (fun es => nodes (row.fill [] es))

def plus (u w : Pair) : Pair := ⟨u.weight + w.weight,u.count + w.count⟩
def under (u : Pair) : Pair := ⟨2*u.weight+1,u.count+1⟩
def full (s : Scope) : Pair := ⟨2^s.locals.length-1,s.locals.length⟩

variable {s : Scope} {a b c : Ty} {q : Grade} {u w z : Pair} {G H I : Proof → Prop}

def Route.bases (r : Route s a u G) := r.row.bases
def Route.keys (r : Route s a u G) := r.row.keys
def Route.fill (r : Route s a u G) (es : List Nat) := r.row.fill [] es
def Route.positions (r : Route s a u G) (e : Proof) := (r.row.positions e).map Prod.snd

theorem Route.filled (r : Route s a u G) {es} (ok : ChoiceTape.Within r.bases es) :
    (Result s a (r.fill es) u ∧ G (r.fill es)) ∧
    r.positions (r.fill es) = some es ∧ key (r.fill es) ∈ r.keys := by
  have ready : Permutation.Matches s.supply r.row.demand [] := r.fixed.symm ▸ .nil
  obtain ⟨valid,back⟩ := r.row.filled ready (by simp) ok
  exact ⟨valid,by simp [positions,fill,back],r.row.tag ready (by simp) ok⟩

private def make (bases : List Nat) (keys : List Key) (fill : List Nat → Proof)
    (positions : Proof → Option (List Nat))
    (sound : ∀ {es}, ChoiceTape.Within bases es →
      (Result s a (fill es) u ∧ G (fill es)) ∧
      positions (fill es) = some es ∧ key (fill es) ∈ keys)
    (best : ChoiceTape.Best bases (fun es => nodes (fill es))) : Route s a u G :=
  ⟨⟨⟨[],bases,fun _ => fill,fun e => (positions e).map ([],·),by
    intro js es reads _ ok
    cases reads
    exact ⟨(sound ok).1,by simp [(sound ok).2.1]⟩⟩,keys,
    fun _ _ ok => (sound ok).2.2⟩,rfl,best⟩

private def reprove (r : Route s a u G) (h : ∀ {e}, Result s a e u → G e → H e) : Route s a u H :=
  ⟨⟨⟨r.row.demand,r.bases,r.row.fill,r.row.positions,by
    intro js es reads nd ok
    obtain ⟨⟨valid,good⟩,back⟩ := r.row.filled reads nd ok
    exact ⟨⟨valid,h valid good⟩,back⟩⟩,r.keys,r.row.tag⟩,r.fixed,r.best⟩

def weaken (r : Route s a u G) (h : ∀ {e}, G e → H e) : Route s a u H :=
  reprove r (fun _ => h)

def strengthen (r : Route s a u G) : Route s a u (fun e => Result s a e u ∧ G e) :=
  reprove r (fun typed good => ⟨typed,good⟩)

def leaf (e : Proof) (valid : Result s a e u) (good : G e) : Route s a u G :=
  make [] [key e] (fun _ => e) (fun x => if x = e then some [] else none) (by
    intro es ok
    cases ok
    exact ⟨⟨valid,good⟩,by simp⟩)
    ⟨nodes e,id,fun _ => rfl,.nil,rfl,fun _ _ => Nat.le_refl _⟩

-- Independent children keep their own ordinal bases. Only their lists
-- of choices are split, with no table of pairs of alternatives.
private def compose (l : Route s a u G) (r : Route s b w H)
    (join : Proof → Proof → Proof) (split : Proof → Option (Proof × Proof))
    (size : ∀ x y, nodes (join x y) = nodes x + nodes y + 1)
    (inverse : ∀ x y, split (join x y) = some (x,y))
    (keys : List Key) (tag : ∀ x y, key x ∈ l.keys → key (join x y) ∈ keys)
    (valid : ∀ {x y}, Result s a x u → Result s b y w → Result s c (join x y) z)
    (good : ∀ {x y}, G x → H y → I (join x y)) : Route s c z I :=
  let cut := l.bases.length
  make (l.bases ++ r.bases) keys
    (fun es => join (l.fill (es.take cut)) (r.fill (es.drop cut)))
    (fun e => do
      let (x,y) ← split e
      return (← l.positions x) ++ (← r.positions y)) (by
    intro es ok
    obtain ⟨xs,ys,rfl,left,right⟩ := ChoiceTape.Within.append_iff.mp ok
    obtain ⟨⟨vx,gx⟩,rx,tx⟩ := l.filled left
    obtain ⟨⟨vy,gy⟩,ry,_⟩ := r.filled right
    simp only [cut,← left.length_eq,List.take_left,List.drop_left]
    exact ⟨⟨valid vx vy,good gx gy⟩,by simp [inverse,rx,ry],tag _ _ tx⟩)
    (l.best.append r.best (by
      intro xs ys left _
      simp only [cut,Route.bases,← left.length_eq,List.take_left,List.drop_left,size]
      rfl))

def pair (l : Route s a u G) (r : Route s b u H)
    (good : ∀ {x y}, G x → H y → I (.pair x y)) : Route s (.both a b) u I :=
  compose l r .pair (fun | .pair x y => some (x,y) | _ => none)
    (fun _ _ => rfl) (fun _ _ => rfl) [none] (fun _ _ _ => List.mem_cons_self) PlanTree.closePair good

private theorem app_result (domain : a ≠ .base .nat) (fit : a.fitsIn s.motives s.types s.indices)
    (allowed : q ≠ .one → w = ⟨0,0⟩) :
    ∀ {e y}, Result s (.arr q a b) e u → Result s a y w → Result s b (.app q a e y) (plus u w) := by
  intro e y ve vy
  refine ⟨by simp [Proof.fitsIn,fit,ve.1,vy.1],
    by simp [Index.check,arrow,domain,ve.2.1,vy.2.1],?_⟩
  rw [Proof.flow]
  apply UseCount.Cert.seq ve.2.2
  cases q with
  | one => exact vy.2.2
  | zero => cases allowed (by decide); exact .erased
  | many => cases allowed (by decide); exact .many vy.2.2

def app (f : Route s (.arr q a b) u G) (x : Route s a w H)
    (domain : a ≠ .base .nat) (fit : a.fitsIn s.motives s.types s.indices)
    (allowed : q ≠ .one → w = ⟨0,0⟩)
    (good : ∀ {e y}, G e → H y → I (.app q a e y)) : Route s b (plus u w) I :=
  compose f x (.app q a) (fun
    | .app p t e y => if p = q ∧ t = a then some (e,y) else none
    | _ => none)
    (fun _ _ => rfl) (by simp) f.keys (fun _ _ t => t) (app_result domain fit allowed) good

private def abstractBody {inner : Scope} (body : Route inner b w G)
    (valid : ∀ {e}, Result inner b e w → Result s (.arr q a b) (.lam q e) u)
    (good : ∀ {e}, G e → H (.lam q e)) : Route s (.arr q a b) u H :=
  make body.bases [none] (fun es => .lam q (body.fill es)) (fun
    | .lam r e => if r = q then body.positions e else none
    | _ => none) (by
      intro es ok
      obtain ⟨⟨typed,g⟩,back,_⟩ := body.filled ok
      exact ⟨⟨valid typed,good g⟩,by simp [back],List.mem_cons_self⟩)
    ⟨body.best.weight+1,body.best.digits,body.best.suffix,body.best.valid,
      congrArg Nat.succ body.best.measured,fun _ ok => Nat.succ_le_succ (body.best.minimal _ ok)⟩

def lam (body : Route (s.obj a) b (under u) G)
    (good : ∀ {e}, G e → H (.lam .one e)) : Route s (.arr .one a b) u H :=
  abstractBody body (by
    intro e valid
    refine ⟨valid.1,Bool.and_eq_true_iff.mpr ⟨rfl,valid.2.1⟩,?_⟩
    apply UseCount.Cert.bind
    simpa [under,Nat.two_mul] using valid.2.2) good

def lamOther (hq : q ≠ .one) (body : Route (s.underObject q a hq) b u G)
    (good : ∀ {e}, G e → H (.lam q e)) : Route s (.arr q a b) u H :=
  abstractBody body (PlanTree.untracked_object hq).mpr good

-- Union aligns the (empty) address demands and uses disjoint head keys
-- to recover the selected branch. Its ordinal also encodes that branch's
-- internal choices, so no unused sibling inputs enter the tape.
private theorem fixed_union {β : Type} [DecidableEq β] {k : Proof → β}
    {P : Proof → Pair → Prop} {l r t : PlanTree.Tagged s P k}
    (ok : l.union r = some t) (fixed : l.demand = []) : t.demand = [] := by
  unfold PlanTree.Tagged.union at ok
  split at ok <;> try contradiction
  simp only [Option.pbind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  cases ok
  exact fixed

-- UnionBy classifies rows temporarily, so lift the actual union
-- equation independently of the choice of tag.
private def combine {β : Type} [DecidableEq β] {k : Proof → β}
    {P : Proof → Pair → Prop} {l r t : PlanTree.Tagged s P k}
    (ok : l.union r = some t)
    (a : ChoiceTape.Best l.bases (fun es => nodes (l.fill [] es)))
    (b : ChoiceTape.Best r.bases (fun es => nodes (r.fill [] es))) :
    ChoiceTape.Best t.bases (fun es => nodes (t.fill [] es)) := by
  have rule := PlanTree.Tagged.union_code ok
  rw [rule.1]
  exact ChoiceTape.Best.merge a b (fun j => by rw [rule.2 j]; split <;> rfl)

def union (l r : Route s a u G) : Option (Route s a u G) :=
  (l.row.union r.row).pbind fun t hit => some ⟨t,fixed_union hit l.fixed,combine hit l.best r.best⟩

-- For products, a head key alone may not identify the chosen layout.
-- A test on the reconstructed term can still partition the alternatives.
-- Use it only during this union, then restore the original head keys so
-- the resulting route can participate in ordinary head selection.
private def classify (test : Proof → Bool) (side : Bool) (r : Route s a u H)
    (ok : ∀ {e}, H e → test e = side ∧ G e) :
    PlanTree.Tagged s (fun e _ => Result s a e u ∧ G e) test :=
  ⟨(weaken r (fun h => (ok h).2)).row.toRow,[side],by
    intro js es reads nd picks
    exact List.mem_singleton.mpr (ok (r.row.filled reads nd picks).1.2).1⟩

private def restore {test : Proof → Bool} {l : Route s a u H} {r : Route s a u I}
    {left : ∀ {e}, H e → test e = true ∧ G e}
    {right : ∀ {e}, I e → test e = false ∧ G e}
    {t} (hit : (classify test true l left).union (classify test false r right) = some t) :
    Route s a u G :=
  ⟨⟨t.toRow,(Std.HashSet.ofList (l.keys ++ r.keys)).toList,by
    intro js es reads nd picks
    obtain ⟨_,_,which⟩ := PlanTree.Tagged.captures_iff hit
    rw [Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_append]
    rcases (which _ js).mp ⟨reads,nd,es,picks,rfl⟩ with
      ⟨ms,unique,choices,ok,eq⟩ | ⟨ms,unique,choices,ok,eq⟩
    · rw [eq]
      exact .inl (l.row.tag ms unique ok)
    · rw [eq]
      exact .inr (r.row.tag ms unique ok)⟩,
    fixed_union (l := classify test true l left) hit l.fixed,
    combine (l:=classify test true l left) (r:=classify test false r right) hit l.best r.best⟩

def unionBy (test : Proof → Bool) (l : Route s a u H) (r : Route s a u I)
    (left : ∀ {e}, H e → test e = true ∧ G e)
    (right : ∀ {e}, I e → test e = false ∧ G e) : Option (Route s a u G) :=
  ((classify test true l left).union (classify test false r right)).pbind fun _ hit =>
    some (restore (left := left) (right := right) hit)

-- Reconstruct the winning digits only when the source-only producer
-- asks. The ordinary plan and every explicit record use the same rows.
@[noinline] private def encode (inputs : List Nat → Option (List Nat))
    (digits : List Nat → List Nat) (_ : Unit) := inputs (digits [])

structure Block (s : Scope) (a : Ty) (i : Nat) (G : Proof → Prop)
    extends PlanTree.Block s a i where
  preferred : Unit → Option (List Nat)
  good : ∀ {v}, PlanTree.Pinned v i slots → Accept gates v → G (term v)

private def pack (r : Route s a (full s) G) {i : Nat} {block}
    (built : ChoiceTape.build r.bases i = some block) : Block s a i G :=
  ⟨⟨block.slots,block.gates,fun v => r.fill (block.choices v),
    fun e => (r.positions e).bind block.inputs,by
    intro v pins ok
    have cert := r.filled (ChoiceTape.sound built pins ok)
    exact ⟨cert.1.1,by simp [cert.2.1,ChoiceTape.canonical built pins ok]⟩⟩,
    encode block.inputs r.best.digits,
    fun pins ok => (r.filled (ChoiceTape.sound built pins ok)).1.2⟩

def emit (r : Route s a (full s) G) (i : Nat) : Option (Block s a i G) :=
  (ChoiceTape.build r.bases i).pbind fun _ built => some (pack r built)

def Route.Represents (r : Route s a u G) (e : Proof) :=
  ∃ es, ChoiceTape.Within r.bases es ∧ r.fill es = e

-- Every accepting valuation of this block decodes to a caller at
-- least as large as the selected one. This includes every branch of
-- the final bounded search, regardless of the number of ordinal rows.
theorem selected {r : Route s a (full s) G} {i b} (hit : emit r i = some b) :
    let e := r.fill (r.best.digits [])
    r.Represents e ∧ (b.preferred ()).isSome ∧ b.inputs e = b.preferred () ∧
    ∀ v, PlanTree.Pinned v i b.slots → Accept b.gates v → nodes e ≤ nodes (b.term v) := by
  intro e
  simp only [emit,Option.pbind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨block,built,rfl⟩ := hit
  refine ⟨⟨_,r.best.valid,rfl⟩,(ChoiceTape.encodable built).mpr r.best.valid,?_,?_⟩
  · change (r.positions (r.fill (r.best.digits []))).bind block.inputs =
      block.inputs (r.best.digits [])
    rw [(r.filled r.best.valid).2.1,Option.bind_some]
  · intro v fixed ok
    exact Nat.le_trans (Nat.le_of_eq r.best.measured)
      (r.best.minimal _ (ChoiceTape.sound built fixed ok))

#print axioms selected

theorem Route.unique (r : Route s a u G) {xs ys}
    (left : ChoiceTape.Within r.bases xs) (right : ChoiceTape.Within r.bases ys) :
    r.fill xs = r.fill ys ↔ xs = ys := by
  constructor
  · intro eq
    have back := (r.filled left).2.1
    rw [eq,(r.filled right).2.1] at back
    exact Option.some.inj back.symm
  · exact congrArg _

private theorem captures (r : Route s a u G) (e : Proof) :
    r.Represents e ↔ r.row.toRow.Captures e [] := by
  have ready : Permutation.Matches s.supply r.row.demand [] := r.fixed.symm ▸ .nil
  constructor
  · rintro ⟨es,within,rfl⟩
    exact ⟨ready,by simp,es,within,rfl⟩
  · rintro ⟨_,_,es,within,rfl⟩
    exact ⟨es,within,rfl⟩

private theorem empty_union {β : Type} [DecidableEq β] {k : Proof → β}
    {P : Proof → Pair → Prop} {l r t : PlanTree.Tagged s P k}
    (ok : l.union r = some t) (e : Proof) :
    t.toRow.Captures e [] ↔ l.toRow.Captures e [] ∨ r.toRow.Captures e [] := by
  obtain ⟨order,_,choices⟩ := PlanTree.Tagged.captures_iff ok
  have empty : Pattern.Exchange.move order ([] : List Nat) = [] := by
    exact List.length_eq_zero_iff.mp (Pattern.Exchange.perm order []).length_eq.symm
  simpa only [empty] using choices e []

theorem union_iff {l r t : Route s a u G} (ok : union l r = some t) (e : Proof) :
    t.Represents e ↔ l.Represents e ∨ r.Represents e := by
  simp only [union,Option.pbind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨row,hit,rfl⟩ := ok
  rw [captures,captures,captures]
  exact empty_union hit e

theorem unionBy_iff {test : Proof → Bool} {l : Route s a u H} {r : Route s a u I}
    {left : ∀ {e}, H e → test e = true ∧ G e}
    {right : ∀ {e}, I e → test e = false ∧ G e}
    {t} (ok : unionBy test l r left right = some t) (e : Proof) :
    t.Represents e ↔ l.Represents e ∨ r.Represents e := by
  simp only [unionBy,Option.pbind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨row,hit,rfl⟩ := ok
  rw [captures,captures,captures]
  exact empty_union hit e

theorem unionBy_keys {test : Proof → Bool} {l : Route s a u H} {r : Route s a u I}
    {left : ∀ {e}, H e → test e = true ∧ G e}
    {right : ∀ {e}, I e → test e = false ∧ G e}
    {t} (ok : unionBy test l r left right = some t) (k : Key) :
    k ∈ t.keys ↔ k ∈ l.keys ∨ k ∈ r.keys := by
  simp only [unionBy,Option.pbind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨row,hit,rfl⟩ := ok
  change k ∈ (Std.HashSet.ofList (l.keys ++ r.keys)).toList ↔ _
  rw [Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_append]

-- Any pair of legal child selections gives one selection of the
-- combined route and conversely. Concatenation preserves their sizes.
private theorem compose_iff (l : Route s a u G) (r : Route s b w H)
    {join split size inverse keys tag}
    {valid : ∀ {x y}, Result s a x u → Result s b y w → Result s c (join x y) z}
    {good : ∀ {x y}, G x → H y → I (join x y)} (e : Proof) :
    (compose l r join split size inverse keys tag valid good).Represents e ↔
      ∃ x y, l.Represents x ∧ r.Represents y ∧ join x y = e := by
  change (∃ es, ChoiceTape.Within (l.bases ++ r.bases) es ∧
    join (l.fill (es.take l.bases.length)) (r.fill (es.drop l.bases.length)) = e) ↔ _
  constructor
  · rintro ⟨es,within,rfl⟩
    obtain ⟨xs,ys,rfl,left,right⟩ := ChoiceTape.Within.append_iff.mp within
    refine ⟨_,_,⟨xs,left,rfl⟩,⟨ys,right,rfl⟩,?_⟩
    simp only [← left.length_eq,List.take_left,List.drop_left]
  · rintro ⟨_,_,⟨xs,left,rfl⟩,⟨ys,right,rfl⟩,rfl⟩
    exact ⟨_,left.append right,by simp only [← left.length_eq,List.take_left,List.drop_left]⟩

theorem pair_iff (l : Route s a u G) (r : Route s b u H)
    (good : ∀ {x y}, G x → H y → I (.pair x y)) (e : Proof) :
    (pair l r good).Represents e ↔
      ∃ x y, l.Represents x ∧ r.Represents y ∧ Proof.pair x y = e := by
  unfold pair
  exact compose_iff l r e

theorem app_iff (f : Route s (.arr q a b) u G) (x : Route s a w H)
    {domain fit allowed} (good : ∀ {e y}, G e → H y → I (.app q a e y)) (t : Proof) :
    (app f x domain fit allowed good).Represents t ↔
      ∃ e y, f.Represents e ∧ x.Represents y ∧ Proof.app q a e y = t := by
  unfold app
  exact compose_iff f x (valid := app_result domain fit allowed) t

-- At any absolute offset, every represented term has bounded input
-- words. Storing them anywhere in a larger tape recovers that term.
theorem complete {r : Route s a (full s) G} {i b e}
    (built : emit r i = some b) (represented : r.Represents e) :
    ∃ words xs, b.inputs e = some words ∧ Record.Binds b.slots words xs ∧
      (∀ x ∈ xs, x < 2^256) ∧
      ∀ v, Compare.Stores v i xs → Accept b.gates v ∧ b.term v = e := by
  simp only [emit,Option.pbind_eq_some_iff,Option.some.injEq] at built
  obtain ⟨block,hit,rfl⟩ := built
  obtain ⟨es,within,rfl⟩ := represented
  obtain ⟨words,xs,back,bound,small,put⟩ := ChoiceTape.complete hit within
  refine ⟨words,xs,?_,bound,small,?_⟩
  · simp [pack,(r.filled within).2.1,back]
  · intro v store
    obtain ⟨accepted,choices⟩ := put v store
    exact ⟨accepted,congrArg r.fill choices⟩

-- Disjoint keys give the inverse a deterministic first branch.
theorem distinct {l r t : Route s a u G} (ok : union l r = some t) {e : Proof}
    (left : l.Represents e) : ¬r.Represents e := by
  simp only [union,Option.pbind_eq_some_iff] at ok
  obtain ⟨_,hit,_⟩ := ok
  unfold PlanTree.Tagged.union at hit
  split at hit <;> try contradiction
  rename_i apart
  obtain ⟨xs,lh,rfl⟩ := left
  rintro ⟨ys,rh,eq⟩
  have right := (r.filled rh).2.2
  rw [eq] at right
  exact apart _ right (l.filled lh).2.2

theorem leaf_iff (e : Proof) (valid : Result s a e u) (good : G e) (x : Proof) :
    (leaf e valid good).Represents x ↔ e = x :=
  ⟨fun ⟨_,_,eq⟩ => eq,fun eq => ⟨[],.nil,eq⟩⟩

theorem lam_iff (body : Route (s.obj a) b (under u) G)
    (good : ∀ {e}, G e → H (.lam .one e)) (x : Proof) :
    (lam body good).Represents x ↔ ∃ e, body.Represents e ∧ Proof.lam .one e = x := by
  constructor
  · rintro ⟨es,ok,rfl⟩
    exact ⟨_,⟨es,ok,rfl⟩,rfl⟩
  · rintro ⟨_,⟨es,ok,rfl⟩,rfl⟩
    exact ⟨es,ok,rfl⟩

theorem lamOther_iff (hq : q ≠ .one) (body : Route (s.underObject q a hq) b u G)
    (good : ∀ {e}, G e → H (.lam q e)) (x : Proof) :
    (lamOther hq body good).Represents x ↔ ∃ e, body.Represents e ∧ Proof.lam q e = x := by
  constructor
  · rintro ⟨es,ok,rfl⟩
    exact ⟨_,⟨es,ok,rfl⟩,rfl⟩
  · rintro ⟨_,⟨es,ok,rfl⟩,rfl⟩
    exact ⟨es,ok,rfl⟩

-- Fixing the constants leaves precisely one payload per represented
-- term, even for a block with no slots.
theorem exact_iff {r : Route s a (full s) G} {i b e v}
    (built : emit r i = some b) (represented : r.Represents e)
    (pinned : PlanTree.Pinned v i b.slots) :
    Accept b.gates v ∧ b.term v = e ↔
      b.inputs e = some (PermutationTape.payload v i b.slots) := by
  simp only [emit,Option.pbind_eq_some_iff,Option.some.injEq] at built
  obtain ⟨block,hit,rfl⟩ := built
  obtain ⟨es,within,rfl⟩ := represented
  constructor
  · rintro ⟨ok,eq⟩
    rw [← eq]
    exact ((pack r hit).sound pinned ok).2
  · intro encoded
    have choices : block.inputs es = some (PermutationTape.payload v i block.slots) := by
      simpa [pack,(r.filled within).2.1] using encoded
    obtain ⟨ok,eq⟩ := (ChoiceTape.exact_iff hit pinned).mpr choices
    exact ⟨ok,congrArg r.fill eq⟩

theorem cost {r : Route s a (full s) G} {i b} (built : emit r i = some b) :
    b.slots.length = 3 * ChoiceTape.variableCount r.bases ∧
    b.gates.length = ChoiceTape.variableCount r.bases ∧
    i + b.slots.length ≤ 4096 ∧
    ∀ g ∈ b.gates, ∀ j ∈ g.reads, i ≤ j ∧ j < i+b.slots.length := by
  simp only [emit,Option.pbind_eq_some_iff,Option.some.injEq] at built
  obtain ⟨block,hit,rfl⟩ := built
  exact ⟨(ChoiceTape.cost hit).1,(ChoiceTape.cost hit).2,(ChoiceTape.limits hit).1,
    ChoiceTape.local_addresses hit⟩

#print axioms leaf_iff
#print axioms distinct
#print axioms lam_iff
#print axioms lamOther_iff
#print axioms exact_iff
#print axioms cost
#print axioms Route.filled
#print axioms Route.unique
#print axioms union_iff
#print axioms unionBy_iff
#print axioms unionBy_keys
#print axioms pair_iff
#print axioms app_iff
#print axioms complete
#print axioms emit

private def roundtrip {i : Nat} (b : Block s a i G) (terms : List Proof) : Bool := Id.run do
  let some words := terms.mapM b.inputs | return false
  return decide words.Nodup && (terms.zip words).all fun (e,input) => Id.run do
    let some cells := Record.fill b.slots input | return false
    let v := Record.values cells
    let read := fun j => v (j-i)
    return b.gates.all (Record.test read) && b.term read == e

-- Select the branch from the reconstructed pair, even though both
-- branches have the same head key. Check readback in both orders.
#guard Id.run do
  let a := Ty.base (.atom 2)
  let s := PlanTree.outer [a,a,.arr .one a a,.arr .one a a] 4
  let R := fun t => Route s t (full s) (fun _ => True)
  let x : Route s a (full s) (· = .localVar 0) :=
    leaf (.localVar 0) ⟨rfl,by decide,.skip⟩ rfl
  let y : Route s a (full s) (· = .localVar 1) :=
    leaf (.localVar 1) ⟨rfl,by decide,.skip⟩ rfl
  let f : R (.arr .one a a) := leaf (.localVar 2) ⟨rfl,by decide,.skip⟩ trivial
  let g : R (.arr .one a a) := leaf (.localVar 3) ⟨rfl,by decide,.skip⟩ trivial
  let some forced := emit x 4096 | return false
  let xx : R a := weaken x (fun _ => trivial)
  let yy : R a := weaken y (fun _ => trivial)
  let some args := union xx yy | return false
  let some heads := union f g | return false
  let calls : R a := app heads args (by decide) rfl (by simp) (fun _ _ => trivial)
  let i := 4096 - ChoiceTape.required calls.bases
  let some b := emit calls i | return false
  let test : Proof → Bool := fun | .pair (.localVar 0) _ => true | _ => false
  let l := pair (I := fun e => test e = true) x args (by rintro _ _ rfl _; rfl)
  let r := pair (I := fun e => test e = false) y xx (by rintro _ _ rfl _; rfl)
  let some choices := unionBy (G := fun _ => True) test l r
      (fun h => ⟨h,trivial⟩) (fun h => ⟨h,trivial⟩) | return false
  let some p := emit choices 0 | return false
  let applications := [2,3].flatMap fun n =>
    [0,1].map fun k => Proof.app .one a (.localVar n) (.localVar k)
  let pairs := [(0,0),(0,1),(1,0)].map fun (n,k) => Proof.pair (.localVar n) (.localVar k)
  return forced.slots.isEmpty && forced.inputs (.localVar 0) == some [] &&
    (union xx xx).isNone && i + b.slots.length == 4096 &&
    (emit calls (i+1)).isNone && roundtrip b applications && roundtrip p pairs &&
    p.inputs (.pair (.localVar 1) (.localVar 1)) == none

end No.TypedPlan
