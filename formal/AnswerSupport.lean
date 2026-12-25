import SignedQuery
import OrderedSecants
import FactorDifference
import ComparisonSides
import QuadraticSweep
import RowConflict
import BoundaryChoice

/- Enumerate the decoded scalar statement directly, without consulting
   a search path, a proposed answer or an arithmetic plan. -/
namespace No.AnswerSupport
open SignedText AffineView

private def read (a : Array Int) : Assignment := fun i => a[i]?.getD 0

-- Flatten both sides of a comparison into signed terms and a constant.
-- Keep products intact. Every variable names its original coordinate.
private structure Sum where
  terms : List (Expr × Bool)
  offset : Int

private def signed (negative : Bool) (n : Int) := if negative then -n else n

private def Sum.eval (s : Sum) (a : Array Int) :=
  (s.terms.map fun (e,b) => signed b (e.eval a)).sum + s.offset

private def combine (l r : Sum) : Sum := ⟨l.terms ++ r.terms,l.offset + r.offset⟩

private theorem eval_combine (l r : Sum) (w : Array Int) :
    (combine l r).eval w = l.eval w + r.eval w := by
  have append (x y : List Int) : (x ++ y).sum = x.sum + y.sum := by
    induction x <;> simp [*,Int.add_assoc]
  simp [combine,Sum.eval,append]
  omega

private def flatten (q : Query) (known : Nat → Option Int) : Expr → Bool → Option Sum
  | .arg i, b => do
    let a ← q.args[i]?
    if let some z := a.value.orElse (fun _ => known a.origin) then return ⟨[],signed b z⟩
    return ⟨[(.arg a.origin,b)],0⟩
  | .lit n, b => some ⟨[],signed b n⟩
  | .bin .mul x y, b => some ⟨[(.bin .mul x y,b)],0⟩
  | .bin op l r, b => do
    return combine (← flatten q known l b) (← flatten q known r (match op with | .sub => !b | _ => b))

private theorem flatten_bound {q : Query} {a : Array Int} {e b s known}
    (size : q.args.size = a.size) (bound : Bindings q.args a)
    (pinned : ∀ i z, known i = some z → z = read a i)
    (hit : flatten q known e b = some s) : s.eval a = signed b (e.eval a) := by
  induction e generalizing b s with
  | arg i =>
    obtain ⟨arg,h,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp h
    have hj : i < a.size := size ▸ hi
    have mem : (q.args[i],a[i]) ∈ q.args.zip a :=
      Array.mem_of_getElem (i := i) (h := by simp; omega) Array.getElem_zip
    obtain ⟨_,origin,pin⟩ := bound _ mem
    simp only at origin pin
    rcases pin with free|fixed
    · cases value : known (q.args[i].origin) with
      | none =>
        simp [free,value] at rest
        subst s
        simp [Sum.eval,origin,Expr.eval,hj]
      | some z =>
        simp [free,value] at rest
        subst s
        simp [Sum.eval,pinned _ _ value,read,origin,Expr.eval,hj]
    · simp [fixed] at rest
      subst s
      simp [Sum.eval,Expr.eval,hj]
  | lit n =>
    simp [flatten] at hit
    subst s
    simp [Sum.eval,Expr.eval]
  | bin op l r ih jh =>
    cases op <;> simp [flatten,Option.bind_eq_some_iff] at hit
    case mul => subst s; simp [Sum.eval]
    all_goals
      obtain ⟨x,h,y,k,rfl⟩ := hit
      rw [eval_combine,ih h,jh k]
      cases b <;> simp [signed,Expr.eval,Op.eval] <;> omega

private theorem flatten_ok {q a e b s known} (ok : Statement q a)
    (pinned : ∀ i z, known i = some z → z = read a i)
    (hit : flatten q known e b = some s) : s.eval a = signed b (e.eval a) :=
  flatten_bound ok.1 ok.2.1 pinned hit

private def expand (q : Query) := flatten q (fun _ => none)

private theorem expand_ok {q a e b s} (ok : Statement q a)
    (hit : expand q e b = some s) : s.eval a = signed b (e.eval a) :=
  flatten_ok (known:=fun _ => none) ok (by simp) hit

-- Compare the difference to zero. A single occurrence gives a bound,
-- two give a translation or reflection when the comparison is equality.
inductive Fact where
  | link (e : AffineView.Equation)
  | limit (i : Nat) (d : Domain)

def Fact.holds (w : Assignment) : Fact → Prop
  | .link e => e.holds w
  | .limit i d => d.allows (w i)

-- The ordinary enclosure consumes any recognized subset. Exact affine
-- extraction instead requires a justification for each atom and keeps
-- unary disequalities as holes in the corresponding signed interval.
private def fact (holes : Bool) (q : Query) (t : Atom) : Option Fact := do
  let s := combine (← expand q t.left false) (← expand q t.right true)
  match s.terms with
  | [(.arg i,b)] =>
    let d : Domain ← match t.less, t.negated with
      | true, false => some (⟨none,some (-1),[]⟩ : Domain)
      | true, true => some (⟨some 0,none,[]⟩ : Domain)
      | false, true => some (⟨some 0,some 0,[]⟩ : Domain)
      | false, false => if holes then some (⟨none,none,[0]⟩ : Domain) else none
    return .limit i (d.pull ⟨b,s.offset⟩)
  | [(.arg x,b),(.arg y,c)] =>
    guard (!t.less && t.negated)
    return .link ⟨x,y,⟨b == c,if b then s.offset else -s.offset⟩⟩
  | _ => none

private theorem difference {q : Query} {a : Array Int} {x y l r} (size : q.args.size = a.size)
    (bound : Bindings q.args a) (left : expand q x false = some l)
    (right : expand q y true = some r) :
    (combine l r).eval a = x.eval a + -y.eval a := by
  rw [eval_combine,flatten_bound (known:=fun _ => none) size bound (by simp) left,
    flatten_bound (known:=fun _ => none) size bound (by simp) right]
  simp [signed]

private theorem fact_iff {q : Query} {a : Array Int} {holes t e}
    (size : q.args.size = a.size) (bound : Bindings q.args a)
    (hit : fact holes q t = some e) : e.holds (read a) ↔ t.holds a := by
  obtain ⟨x,y,_,lt,neg⟩ := t
  simp [fact,Atom.left,Atom.right,Option.bind_eq_some_iff] at hit
  obtain ⟨l,h,r,g,rest⟩ := hit
  have diff := difference size bound h g
  dsimp [Atom.holds,Atom.left,Atom.right]
  split at rest <;> try contradiction
  · rename_i i b terms
    simp [Sum.eval,terms,Expr.eval] at diff
    cases lt <;> cases neg <;> simp at rest
    case' false.false => obtain ⟨_,rest⟩ := rest
    all_goals
      subst e
      rw [Fact.holds,Domain.transport]
      cases b <;> simp [Domain.allows,View.eval,signed,read] at diff ⊢ <;> omega
  · rename_i x b y c terms
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := rest
    cases b <;> cases c <;>
      simp [Fact.holds,Sum.eval,terms,signed,Equation.holds,View.eval,Expr.eval,read] at diff ⊢ <;> omega

private def facts (q : Query) := q.atoms.toList.filterMap (fact false q)

private theorem facts_ok {q a} (ok : Statement q a) (e) (mem : e ∈ facts q) :
    e.holds (read a) := by
  obtain ⟨t,ht,hit⟩ := List.mem_filterMap.mp mem
  exact (fact_iff ok.1 ok.2.1 hit).mpr (ok.2.2 _ (Array.mem_toList_iff.mp ht))

-- If substitution of literal arguments closed the comparison, check
-- it directly. A false or unsupported comparison cannot be discarded.
private def closed (q : Query) (t : Atom) : Bool := Id.run do
  let some l := expand q t.left false | return false
  let some r := expand q t.right true | return false
  let s := combine l r
  return s.terms.isEmpty &&
    (if t.less then decide (s.offset < 0) else s.offset != 0) != t.negated

private theorem closed_ok {q : Query} {a : Array Int} {t}
    (size : q.args.size = a.size) (bound : Bindings q.args a)
    (hit : closed q t) : t.holds a := by
  unfold closed at hit
  dsimp only [Id.run] at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  next =>
    rename_i h _ _ g
    have diff := difference size bound h g
    obtain ⟨empty,test⟩ := Bool.and_eq_true_iff.mp hit
    have terms := List.isEmpty_iff.mp empty
    simp [Sum.eval,terms] at diff
    cases x : t.less <;> cases y : t.negated <;> simp [Atom.holds,x,y] at test ⊢ <;> omega

def affineFacts (q : Query) :=
  (q.atoms.toList.filter fun t => !closed q t).mapM (fact true q)

theorem affineFacts_iff {q : Query} {a : Array Int} {fs}
    (size : q.args.size = a.size) (bound : Bindings q.args a)
    (all : affineFacts q = some fs) :
    (∀ e ∈ fs, e.holds (fun i => a[i]?.getD 0)) ↔ ∀ t ∈ q.atoms, t.holds a := by
  simp only [← Array.mem_toList_iff]
  unfold affineFacts at all
  generalize q.atoms.toList = ts at all ⊢
  induction ts generalizing fs with
  | nil => cases all; simp
  | cons t ts ih =>
    cases test : closed q t with
    | true =>
      simp [test] at all
      rw [List.forall_mem_cons,and_iff_right (closed_ok size bound test)]
      exact ih all
    | false =>
      simp [test,List.mapM_cons,Option.bind_eq_some_iff] at all
      obtain ⟨e,hit,rest,tail,rfl⟩ := all
      rw [List.forall_mem_cons,List.forall_mem_cons]
      exact and_congr (fact_iff size bound hit) (ih tail)

#print axioms affineFacts_iff

-- Tabulate only the original coordinates. Without this step each view
-- lookup revisits the root history of every preceding union.
private def table (n : Nat) (f : Forest) : Forest :=
  let rs := Array.ofFn fun i : Fin n => f.root i
  let vs := Array.ofFn fun i : Fin n => f.view i
  ⟨fun i => rs[i]?.getD i,fun i => vs[i]?.getD ⟨false,0⟩,f.cycles⟩

-- Use the first original index as representative. The planner can
-- ignore a later cycle because every source atom is checked on readback.
private def join (n : Nat) (f : Forest) : Fact → Forest
  | .link e =>
    if f.root e.x = f.root e.y then f
    else table n (f.add e (decide (f.root e.x < f.root e.y)))
  | .limit .. => f

private theorem join_ok {f : Forest} {w : Assignment} {fact n}
    (lift : f.lift w = w) (good : Fact.holds w fact) : (join n f fact).lift w = w := by
  cases fact with
  | limit _ _ => exact lift
  | link e =>
    rw [join]
    split
    · exact lift
    let reverse := decide (f.root e.x < f.root e.y)
    let d := (f.edgeAt e).orient reverse
    have h : d.holds w :=
      (Equation.orient_iff ..).mpr ((Forest.edge_iff ..).mpr (by rw [lift]; exact good))
    have ex : d.extend w = w := by
      funext i
      rw [Equation.extend]
      split
      · subst i; exact h.symm
      · rfl
    have add : (f.add e reverse).lift w = w := by
      rw [Forest.add,Forest.join]
      split
      · exact lift
      · rw [Forest.attach_lift,ex,lift]
    funext i
    by_cases hi : i < n
    · simpa [Forest.lift,table,Array.getElem?_ofFn,hi,reverse] using congrFun add i
    · simp [Forest.lift,table,Array.getElem?_ofFn,hi,View.eval]

private theorem represents {q a} (ok : Statement q a) :
    ((facts q).foldl (join q.args.size) start).lift (read a) = read a := by
  have extend (es : List Fact) (f : Forest) (init : f.lift (read a) = read a)
      (good : ∀ e ∈ es, e.holds (read a)) :
      (es.foldl (join q.args.size) f).lift (read a) = read a := by
    induction es generalizing f with
    | nil => exact init
    | cons e es ih =>
      obtain ⟨h,hs⟩ := List.forall_mem_cons.mp good
      exact ih _ (join_ok init h) hs
  exact extend _ _ (by funext; simp [start,Forest.lift,View.eval]) (facts_ok ok)

-- Select the strongest available endpoints, including those supplied
-- by different original coordinates in the same class.
private def bounds (ds : List Domain) : Domain :=
  ⟨(ds.filterMap (·.low)).max?,(ds.filterMap (·.high)).min?,[]⟩

private theorem bounds_ok {ds : List Domain} {x : Int}
    (all : ∀ d ∈ ds, d.allows x) : (bounds ds).allows x := by
  refine ⟨?_,?_,by simp [bounds]⟩
  · intro l lo
    haveI : Std.MaxEqOr Int := by constructor; intros; omega
    obtain ⟨d,hd,hit⟩ := List.mem_filterMap.mp
      (List.max?_mem (xs := ds.filterMap Domain.low) (a := l) lo)
    exact (all d hd).1 l hit
  · intro h hi
    haveI : Std.MinEqOr Int := by constructor; intros; omega
    obtain ⟨d,hd,hit⟩ := List.mem_filterMap.mp
      (List.min?_mem (xs := ds.filterMap Domain.high) (a := h) hi)
    exact (all d hd).2.1 h hit

private def domain (es : List Fact) (arg : Arg) : Domain :=
  match arg.value with
  | some n => ⟨some n,some n,[]⟩
  | none =>
    let natural : Domain := ⟨if arg.natural then some 0 else none,none,[]⟩
    bounds (natural :: es.filterMap fun
      | .limit i d => if i = arg.origin then some d else none
      | _ => none)

private theorem allows {q a arg x} (ok : Statement q a)
    (mem : (arg,x) ∈ q.args.zip a) : (domain (facts q) arg).allows x := by
  obtain ⟨nat,origin,pin⟩ := ok.2.1 _ mem
  dsimp only at pin nat origin
  rcases pin with free | fixed
  · rw [domain,free]
    apply bounds_ok
    rw [List.forall_mem_cons]
    constructor
    · cases h : arg.natural <;> simp [Domain.allows,h, nat]
    · intro d hd
      obtain ⟨e,he,hit⟩ := List.mem_filterMap.mp hd
      cases e <;> simp at hit
      obtain ⟨rfl,rfl⟩ := hit
      simpa [Fact.holds,read,origin] using facts_ok ok _ he
  · simp [domain,fixed,Domain.allows]

-- Expand each factor in its own original coordinate, then follow the
-- affine forest. Different syntax or variables can have the same root.
private def factor (q : Query) (f : Forest) (e : Expr) : Option (Nat × View) := do
  let s ← expand q e false
  let [(.arg i,b)] := s.terms | failure
  return (f.root i,(View.mk b s.offset).comp (f.view i))

private theorem factor_ok {q a f e i v} (stmt : Statement q a)
    (lift : Forest.lift f (read a) = read a)
    (ok : factor q f e = some (i,v)) : v.eval (read a i) = e.eval a := by
  obtain ⟨s,hit,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> try contradiction
  rename_i j b terms
  cases h
  have eq := expand_ok stmt hit
  have value := congrFun lift j
  rw [View.comp_eval]
  change (f.view j).eval (read a (f.root j)) = _ at value
  rw [value]
  cases b <;> simp [Sum.eval,signed,View.eval,terms,read,Expr.eval] at eq ⊢ <;> omega

-- There can be a product on either side, possibly shifted by a
-- constant or a term from the same representative as one factor.
private structure Comparison where
  x : Expr
  y : Expr
  outer : View
  other : Option (Nat × Bool)

private def comparison (s : Sum) : Option Comparison :=
  match s.terms with
  | [(.bin .mul x y,b)] => some ⟨x,y,⟨b,s.offset⟩,none⟩
  | [(.bin .mul x y,b),(.arg k,c)]
  | [(.arg k,c),(.bin .mul x y,b)] => some ⟨x,y,⟨b,s.offset⟩,some (k,!c)⟩
  | _ => none

private def Comparison.delta (p : Comparison) (a : Array Int) :=
  let z := p.outer.eval (p.x.eval a * p.y.eval a)
  match p.other with
  | none => z
  | some (i,b) => z - (View.mk b 0).eval (read a i)

private theorem comparison_ok {s p} (hit : comparison s = some p) (a : Array Int) :
    p.delta a = s.eval a := by
  unfold comparison at hit
  split at hit <;> try contradiction
  all_goals
    cases hit
    simp [Comparison.delta,Sum.eval,View.eval,signed,Expr.eval,Op.eval,read, *]
    grind

-- A computed query can name a displayed difference as one of its
-- arguments. Use a singleton only when both inferred endpoints agree.
private def fixed (s : ScalarBounds.Table) := ScalarBounds.singleton ∘ ScalarBounds.atSlot s

private def observation (q : Query) (f : Forest) (bound : ScalarBounds.Table)
    (lhs rhs : Expr) (less negated : Bool) : Option ProductBounds.Reading := do
  let s := combine (← flatten q (fixed bound) lhs false) (← flatten q (fixed bound) rhs true)
  let p ← comparison s
  let (i,l) ← factor q f p.x
  let (j,r) ← factor q f p.y
  match p.other with
  | none =>
    let out := (Window.cutoff less negated true 0).pull p.outer
    return ⟨ProductBounds.observe i j l r out,none⟩
  | some (k,b) =>
    let v := (View.mk b 0).comp (f.view k)
    if f.root k = i then return ⟨ProductBounds.aligned i j l r p.outer v less negated,none⟩
    if f.root k = j then return ⟨ProductBounds.aligned j i r l p.outer v less negated,none⟩
    let d := (ScalarBounds.atSlot bound k).pull (View.mk b 0).inverse
    let out := (ScalarBounds.leftBound less negated d).pull p.outer
    return ProductBounds.relative i j (f.root k) l r p.outer v less negated out

private theorem observation_ok {q a f p s lhs rhs less negated} (stmt : Statement q a)
    (good : ScalarBounds.Good s a) (lift : Forest.lift f (read a) = read a)
    (truth : (if less then Expr.eval a lhs < Expr.eval a rhs else lhs.eval a ≠ rhs.eval a)
      ↔ negated = false)
    (ok : observation q f s lhs rhs less negated = some p) :
    ProductBounds.Reading.valid (read a) p := by
  simp only [observation,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨x,hx,y,hy,c,hit,⟨i,l⟩,hl,⟨j,r⟩,hr,done⟩ := ok
  have cmp : Window.relates less negated true (c.delta a) := by
    have pinned : ∀ i z, fixed s i = some z → z = read a i := by
      intro i z found
      exact ScalarBounds.singleton_ok (good i)
        (by simpa [fixed] using found)
    rw [comparison_ok hit,eval_combine,flatten_ok stmt pinned hx,flatten_ok stmt pinned hy]
    cases lt : less <;> cases neg : negated <;>
      simp [signed,Window.relates,lt,neg] at truth ⊢ <;> omega
  have xl := factor_ok stmt lift hl
  have yr := factor_ok stmt lift hr
  split at done
  · next same =>
    cases done
    apply ProductBounds.plain_ok
    rw [ProductBounds.observe_iff,Domain.transport,xl,yr]
    apply Window.cutoff_ok
    simpa [Comparison.delta,same] using cmp
  · next k b same =>
    let v := (View.mk b 0).comp (f.view k)
    have ev : v.eval (read a (f.root k)) = (View.mk b 0).eval (read a k) := by
      have h := congrFun lift k
      change (f.view k).eval (read a (f.root k)) = _ at h
      simp only [v,View.comp_eval,h]
    simp only [Comparison.delta,same,← xl,← yr,← ev] at cmp
    simp at done
    split at done
    · next first =>
      cases done
      rw [first] at cmp
      exact ProductBounds.plain_ok (ProductBounds.aligned_ok cmp)
    · split at done
      · next second =>
        cases done
        rw [second,Int.mul_comm] at cmp
        exact ProductBounds.plain_ok (ProductBounds.aligned_ok cmp)
      · cases done
        apply ProductBounds.relative_ok cmp
        rw [ProductBounds.observe_iff,Domain.transport]
        apply ScalarBounds.leftBound_ok (y := (View.mk b 0).eval (read a k))
        · rw [Domain.transport,View.cancel]
          exact good k
        · rw [ev] at cmp
          cases lt : less <;> cases neg : negated <;>
            simp [Window.relates,lt,neg] at cmp ⊢ <;> omega

-- A separate comparison may bound the opposite expression without
-- making it a view of a factor. Keep those interval observations too.
private def direct (q : Query) (f : Forest) (d : Domain) : Expr → Option ProductBounds.Reading
  | .bin .mul x y => do
    let (i,l) ← factor q f x
    let (j,r) ← factor q f y
    return ⟨ProductBounds.observe i j l r d,none⟩
  | _ => none

private theorem direct_ok {q a f d e p} (stmt : Statement q a)
    (lift : Forest.lift f (read a) = read a) (valid : Domain.allows d (Expr.eval a e))
    (ok : direct q f d e = some p) : ProductBounds.Reading.valid (read a) p := by
  unfold direct at ok
  split at ok <;> try contradiction
  simp [Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,l,_,_,r,rfl⟩ := ok
  apply ProductBounds.plain_ok
  rw [ProductBounds.observe_iff,factor_ok stmt lift l,factor_ok stmt lift r]
  exact valid

-- A difference such as x*y-t may only acquire an endpoint inside
-- a larger expression. Use the same signed-target grouping as for a
-- source comparison. Over integers h is an upper bound iff e < h+1.
private def translated (q f s e) (d : Domain) :=
  (d.low.toList.map (fun l => (l,true)) ++ d.high.toList.map (fun h => (h+1,false))).filterMap
    fun (n,b) => observation q f s e (.lit n) true b

private theorem translated_ok {q a f s e d p} (stmt : Statement q a)
    (lift : Forest.lift f (read a) = read a) (good : ScalarBounds.Good s a)
    (valid : Domain.allows d (Expr.eval a e)) (hit : p ∈ translated q f s e d) :
    ProductBounds.Reading.valid (read a) p := by
  obtain ⟨⟨n,b⟩,mem,got⟩ := List.mem_filterMap.mp hit
  apply observation_ok stmt good lift _ got
  rcases List.mem_append.mp mem with lo|hi
  · obtain ⟨l,h,eq⟩ := List.mem_map.mp lo
    cases eq
    have := valid.1 _ (Option.mem_toList.mp h)
    simp [Expr.eval]
    omega
  · obtain ⟨u,h,eq⟩ := List.mem_map.mp hi
    cases eq
    have := valid.2.1 _ (Option.mem_toList.mp h)
    simp [Expr.eval]
    omega

private def hasProduct : Expr → Bool
  | .bin .mul .. => true
  | .bin _ x y => hasProduct x || hasProduct y
  | _ => false

-- An enclosing sum or product can supply endpoints only after the
-- queue has narrowed its other operand. Stop at the first product of
-- affine factors. Its factors cannot themselves hide another product.
private def intermediate (q : Query) (f : Forest) (s : ScalarBounds.Table) :
    Expr → Domain → List ProductBounds.Reading
  | .bin op x y, d =>
    match direct q f d (.bin op x y) with
    | some p => [p]
    | none =>
      if hasProduct x || hasProduct y then
        let pair := ScalarBounds.operands (.free q) s op x y d
        let first := intermediate q f s x pair.1
        if op = .add ∧ x = y then first
        else
          let extra := if op = .mul then [] else translated q f s (.bin op x y) d
          extra ++ first ++ intermediate q f s y pair.2
      else []
  | _,_ => []

private theorem intermediate_ok {q a f s e d p} (stmt : Statement q a)
    (lift : Forest.lift f (read a) = read a) (good : ScalarBounds.Good s a)
    (valid : Domain.allows d (Expr.eval a e)) (hit : p ∈ intermediate q f s e d) :
    ProductBounds.Reading.valid (read a) p := by
  induction e generalizing d with
  | lit | arg => contradiction
  | bin op x y left right =>
    rw [intermediate] at hit
    split at hit
    · obtain rfl := List.mem_singleton.mp hit
      exact direct_ok stmt lift valid (by assumption)
    split at hit <;> try contradiction
    obtain ⟨l,r⟩ := ScalarBounds.operands_ok (.free q) stmt good valid
    dsimp only at hit
    split at hit
    · exact left l hit
    · rcases List.mem_append.mp hit with prev|last
      · rcases List.mem_append.mp prev with first|mid
        · split at first
          · contradiction
          · exact translated_ok stmt lift good valid first
        · exact left l mid
      · exact right r last

private structure Restrictions where
  hull : Domain := ⟨none,none,[]⟩
  gaps : Gaps := []

private abbrev Cuts := Std.HashMap Nat Restrictions

private def lookup (cuts : Cuts) (i : Nat) : Restrictions := cuts[i]?.getD {}

private def insert (cuts : Cuts) (hint : Nat × Window) : Cuts :=
  let (i,w) := hint
  let old := lookup cuts i
  let gaps := if w.gap.width = 0 then old.gaps else old.gaps.insert w.gap
  cuts.insert i ⟨bounds [old.hull,w.hull],gaps⟩

private def Permits (cuts : Cuts) (a : Array Int) :=
  ∀ i, (lookup cuts i).hull.allows (read a i) ∧ (lookup cuts i).gaps.allows (read a i)

private theorem noCuts (a : Array Int) : Permits ∅ a := by
  intro i
  simp [lookup,Domain.allows,Gaps.allows,Gaps.encode,Gaps.decode]

private theorem insert_ok {a cuts i w} (old : Permits cuts a)
    (valid : Window.allows w (read a i)) : Permits (insert cuts (i,w)) a := by
  intro j
  simp only [lookup,insert,Std.HashMap.getElem?_insert]
  split
  · next eq =>
    obtain rfl := beq_iff_eq.mp eq
    refine ⟨bounds_ok ?_,?_⟩
    · rw [List.forall_mem_cons,List.forall_mem_cons]
      exact ⟨(old i).1,valid.1,by simp⟩
    · dsimp only
      split
      · exact (old i).2
      · exact Gaps.insert_ok (old i).2 valid.2
  · exact old j

def readings (q : Query) (f : Forest) (s : ScalarBounds.Table) (t : Atom) :=
  let (l,r) := ScalarBounds.targets (.free q) s t
  let normalize := ProductBounds.FactorDifference.normalize (factor q f)
  let outer := match observation q f s (normalize t.left) (normalize t.right) t.less t.negated with
    | some p => [p]
    | none => (ScalarBounds.sides (.free q) s t).flatMap fun (e,d) => translated q f s e d
  outer ++ intermediate q f s t.left l ++ intermediate q f s t.right r

theorem readings_ok {q a f s t} (stmt : Statement q a)
    (lift : Forest.lift f (QuadraticBounds.assignment a) = QuadraticBounds.assignment a)
    (good : ScalarBounds.Good s a) (member : t ∈ q.atoms) :
    ∀ p ∈ readings q f s t, ProductBounds.Reading.valid (QuadraticBounds.assignment a) p := by
  intro p hit
  have valid := ScalarBounds.targets_ok (.free q) stmt good member
  simp only [readings,List.mem_append] at hit
  rcases hit with (yes | yes) | yes
  · split at yes
    · next got =>
      have same := ProductBounds.FactorDifference.eval (locate:=factor q f)
        (w:=read a) (a:=a) (fun h => factor_ok stmt lift h)
      obtain rfl := List.mem_singleton.mp yes
      apply observation_ok stmt good lift _ got
      rw [same,same]
      exact stmt.2.2 _ member
    · obtain ⟨⟨e,d⟩,bound,h⟩ := List.mem_flatMap.mp yes
      exact translated_ok stmt lift good (ScalarBounds.sides_ok (.free q) stmt good member _ bound) h
  · exact intermediate_ok stmt lift good valid.1 yes
  · exact intermediate_ok stmt lift good valid.2 yes

private def products (q : Query) (f : Forest) (bound : ScalarBounds.Table) :=
  q.atoms.toList.flatMap (readings q f bound)

private theorem products_ok {q a f s} (stmt : Statement q a)
    (lift : Forest.lift f (read a) = read a) (good : ScalarBounds.Good s a) :
    ∀ p ∈ products q f s, ProductBounds.Reading.valid (read a) p := by
  intro p h
  obtain ⟨t,ht,hint⟩ := List.mem_flatMap.mp h
  exact readings_ok stmt lift good (Array.mem_toList_iff.mp ht) p hint

#print axioms readings_ok

private def interval (hint : Nat × Domain) : Nat × Window :=
  (hint.1,⟨hint.2.low,hint.2.high,.none⟩)

private def prior (s : ScalarBounds.Table) (cuts : Cuts) (i : Nat) :=
  ScalarBounds.meet (ScalarBounds.atSlot s i) (lookup cuts i).hull

-- The secants and sums constrain the original representatives. Use
-- those bounds for both factors of each distinct product. Even two
-- finite domains can be too wide before this inverse step.
private def restrictions (q : Query) (f : Forest) (rows : List QuadraticBounds.Observation)
    (bound : ScalarBounds.Table) :=
  let observed := products q f bound
  let slopes := ProductBounds.relativeBounds observed
  let sums := QuadraticBounds.hints (ScalarBounds.atSlot bound) rows
  let initial := (slopes.map interval ++ sums).foldl insert ∅
  let (ps,late) := ProductBounds.Ordered.summarize (prior bound initial) observed
  let cuts := (late.map interval).foldl insert initial
  (ProductBounds.derive (prior bound cuts) ps).foldl insert cuts

private theorem restrictions_ok {q a f rows} (stmt : Statement q a)
    (lift : Forest.lift f (read a) = read a)
    (live : ∀ row ∈ rows, QuadraticBounds.Observation.valid (read a) row) :
    Permits (restrictions q f rows (ScalarBounds.infer (.free q) (domain (facts q)))) a := by
  have run (xs : List (Nat × Window)) (cuts : Cuts) (init : Permits cuts a)
      (good : ∀ p ∈ xs, p.2.allows (read a p.1)) : Permits (xs.foldl insert cuts) a := by
    induction xs generalizing cuts with
    | nil => exact init
    | cons p xs ih =>
      obtain ⟨h,more⟩ := List.forall_mem_cons.mp good
      exact ih _ (insert_ok init h) more
  have known := ScalarBounds.infer_slot (.free q) stmt (allows stmt)
  have observed := products_ok stmt lift known
  have slopes := ProductBounds.relativeBounds_ok observed
  let s := ScalarBounds.infer (.free q) (domain (facts q))
  have mapped {ds : List (Nat × Domain)} (source : ∀ p ∈ ds, p.2.allows (read a p.1)) :
      ∀ w ∈ ds.map interval, w.2.allows (read a w.1) := by
    intro w mem
    obtain ⟨⟨j,d⟩,hit,rfl⟩ := List.mem_map.mp mem
    have h := source (j,d) hit
    exact ⟨⟨h.1,h.2.1,by simp [interval,Window.hull]⟩,Gap.none_allows _⟩
  have seed {cuts} (init : Permits cuts a) (j : Nat) : (prior s cuts j).allows (read a j) :=
    ScalarBounds.meet_ok (known j) (init j).1
  let initial := ((ProductBounds.relativeBounds (products q f s)).map interval ++
    QuadraticBounds.hints (ScalarBounds.atSlot s) rows).foldl insert ∅
  have early : Permits initial a := by
    apply run _ _ (noCuts a)
    rw [List.forall_mem_append]
    exact ⟨mapped slopes,fun _ h => QuadraticBounds.hints_ok (w:=read a) known live h⟩
  obtain ⟨valid,post⟩ := ProductBounds.Ordered.summarize_ok observed (seed early)
  have late := run _ _ early (mapped post)
  apply run _ _ late
  rintro ⟨i,w⟩ mem
  exact ProductBounds.derive_ok (seed late) valid mem

-- Return the new root interval to the original coordinate before
-- propagating to other fields in the relation.
private def refineDomain (s : ScalarBounds.Table) (f : Forest) (cuts : Cuts) (arg : Arg) :=
  let original := ScalarBounds.atSlot s arg.origin
  let restricted := lookup cuts (f.root arg.origin)
  bounds [original,restricted.hull.pull (f.view arg.origin).inverse]

private structure Column where
  root : Nat
  view : View
  gaps : Gaps
  bounds : Domain

private def Column.value (c : Column) (r : Int) := c.view.eval (c.gaps.decode r)
private def Column.index (c : Column) (x : Int) := c.gaps.encode (c.view.inverse.eval x)

@[simp] private theorem Column.roundtrip (c : Column) (r : Int) :
    c.index (c.value r) = r := by simp [index,value]

private def column (bound : ScalarBounds.Table) (f : Forest) (cuts : Cuts) (arg : Arg) : Column :=
  let i := f.root arg.origin
  let v := f.view arg.origin
  let gaps := (lookup cuts i).gaps
  ⟨i,v,gaps,gaps.project ((ScalarBounds.atSlot bound arg.origin).pull v)⟩

private def arrange (q : Query) (bound : ScalarBounds.Table) (f : Forest) (cuts : Cuts) :=
  q.args.toList.map (column bound f cuts)

private def restore (cs : List Column) (r : Assignment) :=
  cs.map fun c => c.value (r c.root)

private theorem observed {q a f} (ok : Statement q a)
    (lift : Forest.lift f (read a) = read a) {arg x} (h : (arg,x) ∈ q.args.zip a) :
    (f.view arg.origin).eval (read a (f.root arg.origin)) = x := by
  change f.lift (read a) arg.origin = _
  rw [lift,read]
  exact congrArg (·.getD 0) (ok.2.1 _ h).2.1

private def Complete (cs : List Column) (a : Array Int) :=
  ∃ r : Assignment, restore cs r = a.toList ∧ ∀ c ∈ cs, c.bounds.allows (r c.root)

private theorem arrange_ok {q a f cuts s} (ok : Statement q a)
    (lift : Forest.lift f (read a) = read a) (valid : Permits cuts a)
    (inside : ∀ {arg x}, (arg,x) ∈ q.args.zip a → (ScalarBounds.atSlot s arg.origin).allows x) :
    Complete (arrange q s f cuts) a := by
  let r := fun i => (lookup cuts i).gaps.encode (read a i)
  let pairs := (q.args.zip a).toList
  have left : pairs.map Prod.fst = q.args.toList := by
    simp [pairs,List.map_fst_zip,ok.1]
  have right : pairs.map Prod.snd = a.toList := by
    simp [pairs,List.map_snd_zip,ok.1]
  refine ⟨r,?_,?_⟩
  · rw [restore,arrange,← left,← right,List.map_map,List.map_map]
    apply List.map_congr_left
    intro y hy
    dsimp only [Function.comp,Column.value,column,r]
    rw [Gaps.decode_encode (valid _).2]
    exact observed ok lift (Array.mem_toList_iff.mp hy)
  · rw [arrange,← left,List.map_map,List.forall_mem_map]
    intro y hy
    have h : (y.1,y.2) ∈ q.args.zip a := Array.mem_toList_iff.mp hy
    apply Gaps.project_ok _ (valid _).2
    apply (Domain.transport ..).mpr
    rw [observed ok lift h]
    exact inside h

private def roots (cs : List Column) :=
  (Std.HashSet.ofList (cs.map Column.root)).toList.mergeSort

private theorem roots_unique (cs : List Column) : (roots cs).Nodup := by
  apply (List.mergeSort_perm ..).symm.nodup
  exact Std.HashSet.distinct_toList.imp (by simp)

private theorem has_root {cs i} : i ∈ roots cs ↔ ∃ c ∈ cs, c.root = i := by
  simp [roots,Std.HashSet.mem_ofList]

private def box (cs : List Column) (i : Nat) : Option (Nat × Int × Int) := do
  let d := bounds ((cs.filter (·.root == i)).map Column.bounds)
  return (i,← d.low,← d.high)

private theorem box_ok {cs : List Column} {r : Assignment} {b i}
    (allows : ∀ c ∈ cs, c.bounds.allows (r c.root))
    (ok : box cs i = some b) : b.1 = i ∧ b.2.1 ≤ r i ∧ r i ≤ b.2.2 := by
  have h : (bounds ((cs.filter (·.root == i)).map Column.bounds)).allows (r i) := by
    apply bounds_ok
    rw [List.forall_mem_map]
    intro c hc
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hc
    rw [← beq_iff_eq.mp eq]
    exact allows c mem
  simp [box,Option.bind_eq_some_iff] at ok
  obtain ⟨l,lo,u,hi,rfl⟩ := ok
  exact ⟨rfl,h.1 _ lo,h.2.1 _ hi⟩

private abbrev Row := Std.HashMap Nat Int

private def values (r : Row) : Assignment := fun i => r.getD i 0

private def write (i : Nat) (x : Int) (r : Row) := r.insert i x

private theorem written (i x r j) :
    values (write i x r) j = if j = i then x else values r j := by
  simp [values,write,Std.HashMap.getD_insert,eq_comm (a := i) (b := j)]

private def product : List (Nat × Int × Int) → List Row
  | [] => [∅]
  | (i,l,h) :: bs =>
    let tails := product bs
    (List.range (h+1-l).toNat).flatMap fun (j : Nat) => tails.map (write i (l+j))

-- Two different ranks differ on some representative. Every such
-- representative is visible through an invertible original coordinate.
private theorem distinct {cs : List Column} {is : List Nat} {bs}
    (ok : is.mapM (box cs) = some bs) (nd : is.Nodup) :
    (product bs).Pairwise (fun r s => ∃ i ∈ is, values r i ≠ values s i) := by
  induction is generalizing bs with
  | nil => simp at ok; simp [ok,product]
  | cons i is ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨j,l,h,hit,bs,done,rfl⟩ := ok
    have eq : j = i := by
      simp [box,Option.bind_eq_some_iff] at hit
      grind
    subst j
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [product,List.pairwise_flatMap]
    constructor
    · intro j _
      rw [List.pairwise_map]
      apply (ih done tail).imp
      rintro r s ⟨k,hk,hne⟩
      have ne : k ≠ i := fun e => fresh (e ▸ hk)
      exact ⟨k,by simp [hk],by simpa [written,ne] using hne⟩
    · apply List.nodup_range.imp
      intro j k ne x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ⟨i,by simp,by simp [written]; omega⟩

private theorem complete {cs : List Column} {is : List Nat} {bs} {r : Assignment}
    (ok : is.mapM (box cs) = some bs) (allows : ∀ c ∈ cs, c.bounds.allows (r c.root)) :
    ∃ s ∈ product bs, ∀ i ∈ is, values s i = r i := by
  induction is generalizing bs with
  | nil => simp at ok; simp [ok,product]
  | cons i is ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨j,l,h,hit,bs,done,rfl⟩ := ok
    obtain ⟨eq,lo,hi⟩ := box_ok allows hit
    change j = i at eq
    subst j
    dsimp only at lo hi
    obtain ⟨s,mem,same⟩ := ih done
    refine ⟨write i (r i) s,?_,?_⟩
    · rw [product,List.mem_flatMap]
      exact ⟨(r i-l).toNat,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨s,mem,by rw [show l + ((r i-l).toNat : Int) = r i by omega]⟩⟩
    · intro k hk
      rw [written]
      split
      · subst k; rfl
      · exact same k ((List.mem_cons.mp hk).resolve_left (by assumption))

-- Budget the complete original tuples. Even an empty interval costs a
-- unit so that a contradiction cannot mask an excessive suffix.
private def charge (n : Nat) (b : Nat × Int × Int) :=
  min (cellLimit + 1) (n * max 1 (b.2.2+1-b.2.1).toNat)

private def fits (q : Query) (boxes : List (Nat × Int × Int)) : Bool :=
  decide (boxes.foldl charge q.args.size ≤ cellLimit)

private def dependent (q : Query) (f : Forest)
    (correct : ∀ {a}, Statement q a → f.lift (read a) = read a) : ScalarBounds.Axes q :=
  ⟨factor q f,fun stmt => factor_ok stmt (correct stmt)⟩

-- Keep the public rank order of every existing finite box. When the
-- box is incomplete or excessive, use the affine product restrictions.
private def analyze (q : Query) :
    List Column × List QuadraticBounds.Observation × ScalarBounds.Table :=
  let es := facts q
  let s := ScalarBounds.infer (.free q) (domain es)
  let f := es.foldl (join q.args.size) start
  let plain := arrange q s f ∅
  if ((roots plain).mapM (box plain)).any (fits q) then (plain,[],s)
  else
    let axes := dependent q f represents
    let rows := QuadraticBounds.rows axes (ScalarBounds.atSlot s)
    let cuts := restrictions q f rows s
    let stronger := ScalarBounds.infer axes (refineDomain s f cuts) ScalarBounds.settled
    (arrange q stronger f cuts,rows,s)

private def layout (q : Query) := (analyze q).1

private theorem compatible {q a} (ok : Statement q a) :
    QuadraticBounds.RowConflict.conflict (analyze q).2.1 = false := by
  apply QuadraticBounds.RowConflict.conflict_ok (w:=read a)
  simp only [analyze]
  split
  · simp
  · exact QuadraticBounds.rows_ok _ ok (ScalarBounds.infer_slot (.free q) ok (allows ok))

private theorem layout_length (q : Query) : (layout q).length = q.args.size := by
  simp only [layout,analyze]
  split <;> simp [arrange]

private theorem layout_ok {q a} (ok : Statement q a) : Complete (layout q) a := by
  have lift := represents ok
  have inside := @ScalarBounds.infer_ok _ _ _ ScalarBounds.bounded (.free q) ok (allows ok)
  simp only [layout,analyze]
  split
  · exact arrange_ok ok lift (noCuts a) inside
  have permitted := restrictions_ok ok lift (QuadraticBounds.rows_ok
    (dependent q _ represents) ok (ScalarBounds.infer_slot (.free q) ok (allows ok)))
  refine arrange_ok ok lift permitted (ScalarBounds.infer_ok _ ok ?_)
  intro arg x mem
  apply bounds_ok
  rw [List.forall_mem_cons,List.forall_mem_cons]
  refine ⟨inside mem,?_,by simp⟩
  apply (Domain.transport ..).mpr
  rw [← observed ok lift mem,View.cancel]
  exact (permitted _).1

def candidates (q : Query) : Option (List (List Int)) := do
  let cs := layout q
  let boxes ← (roots cs).mapM (box cs)
  guard (fits q boxes)
  return (product boxes).map (restore cs ∘ values)

private theorem restore_distinct {cs pub bs} (found : (roots pub).mapM (box cs) = some bs) :
    ((product bs).map (restore pub ∘ values)).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply (distinct found (roots_unique _)).imp
  rintro r s ⟨i,mem,ne⟩ eq
  obtain ⟨c,hc,rfl⟩ := has_root.mp mem
  have agree := List.map_inj_left.mp eq c hc
  exact ne (by simpa using congrArg c.index agree)

private theorem restore_mem {cs pub bs} {r : Assignment}
    (found : (roots pub).mapM (box cs) = some bs)
    (allows : ∀ c ∈ cs, c.bounds.allows (r c.root)) :
    restore pub r ∈ (product bs).map (restore pub ∘ values) := by
  obtain ⟨s,mem,same⟩ := complete found allows
  apply List.mem_map.mpr
  refine ⟨s,mem,?_⟩
  exact List.map_congr_left (fun c hc => by rw [same _ (has_root.mpr ⟨c,hc,rfl⟩)])

theorem coverage {q xs} (ok : candidates q = some xs) :
    xs.Nodup ∧ ∀ row : List Int, Statement q row.toArray → row ∈ xs := by
  simp [candidates,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨boxes,found,_,rfl⟩ := ok
  constructor
  · exact restore_distinct found
  · intro row valid
    obtain ⟨r,lift,allows⟩ := layout_ok valid
    rw [List.toList_toArray] at lift
    rw [← lift]
    exact restore_mem found allows

def enumerate (q : Query) : Option (List (List Int)) := do
  return (← candidates q).filter fun xs => decide (Statement q xs.toArray)

theorem exact {q keys} (ok : enumerate q = some keys) :
    keys.Nodup ∧ ∀ xs, xs ∈ keys ↔ Statement q xs.toArray := by
  simp [enumerate,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,found,rfl⟩ := ok
  refine ⟨(coverage found).1.filter _,fun row => ?_⟩
  simpa only [List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp] using (coverage found).2 row

-- Forgetting private coordinates turns them into existential witnesses.
theorem projected {q keys} (ok : enumerate q = some keys) (observe : List Int → α) (y : α) :
    y ∈ keys.map observe ↔ ∃ xs, Statement q xs.toArray ∧ observe xs = y := by
  simp only [List.mem_map,(exact ok).2]

-- Visibility concerns original arguments. One visible member determines
-- its entire class, even when the representative itself is hidden.
def select (mask : List Bool) (xs : List α) : List α :=
  (xs.zip mask).filterMap fun (x,b) => if b then some x else none

-- Public fields can be followed by any number of private coordinates.
def prefixMask (n m : Nat) := List.replicate n true ++ List.replicate m false

theorem select_prefix (n m : Nat) (xs : List α) :
    select (prefixMask n m) xs = xs.take n := by
  unfold prefixMask
  induction n generalizing xs with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,List.take_zero]
    induction m generalizing xs with
    | zero => simp [select]
    | succ i ih =>
      cases xs with
      | nil => simp [select]
      | cons x xs => simpa [select,List.replicate_succ] using ih xs
  | succ i ih =>
    cases xs with
    | nil => simp [select]
    | cons x xs => simpa [select,List.replicate_succ] using ih xs

private theorem selected (cs : List Column) (mask : List Bool) (r : Assignment) :
    restore (select mask cs) r = select mask (restore cs r) := by
  induction cs generalizing mask with
  | nil => simp [restore,select]
  | cons c cs ih =>
    cases mask with
    | nil => simp [restore,select]
    | cons b mask =>
      have h := ih mask
      cases b <;> simp [restore,select] at h ⊢ <;> exact h

-- A public group has one representative and a signed view at each
-- selected source position. Its interval is in compressed coordinates.
structure Group where
  low : Int
  high : Int
  gaps : Gaps
  anchor : View
  members : List View

private def fixedView (cs : List Column) (c : Column) : Option View := do
  let (_,lo,hi) ← box cs c.root
  guard (lo = hi)
  return ⟨false,c.value lo⟩

private theorem fixedViews {cs : List Column} {r : Assignment}
    (allows : ∀ c ∈ cs, c.bounds.allows (r c.root)) {xs vs}
    (ok : List.mapM (fixedView cs) xs = some vs) :
    restore xs r = vs.map (fun v => v.eval 0) := by
  induction xs generalizing vs with
  | nil => simp at ok; simp [ok,restore]
  | cons c xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,view,tail,next,rest⟩ := ok
    cases rest
    simp [fixedView,guard,Option.bind_eq_some_iff] at view
    obtain ⟨_,lo,_,hit,rfl,rfl⟩ := view
    have val := box_ok allows hit
    have eq : r c.root = lo := Int.le_antisymm val.2.2 val.2.1
    simp [restore,eq,View.eval] at ih ⊢
    exact ih next

def enclose (q : Query) (mask : List Bool) : Option Group := do
  guard (mask.length = q.args.size)
  let cs := layout q
  let first::rest := select mask cs | failure
  if rest.all (fun c => c.root == first.root) then
    let (_,lo,hi) ← box cs first.root
    return ⟨lo,hi,first.gaps,first.view,rest.map Column.view⟩
  else
    let a::ms ← (first::rest).mapM (fixedView cs) | failure
    return ⟨0,0,[],a,ms⟩

private theorem same_gaps {q : Query} {x y : Column} (a : x ∈ layout q)
    (b : y ∈ layout q) (eq : x.root = y.root) : x.gaps = y.gaps := by
  have uniform {s f cuts} (x y : Column) (u : x ∈ arrange q s f cuts)
      (v : y ∈ arrange q s f cuts) (e : x.root = y.root) : x.gaps = y.gaps := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    simp only [column] at e ⊢
    rw [e]
  simp only [layout,analyze] at a b
  split at a <;> split at b <;> first | contradiction | exact uniform _ _ a b eq

private theorem retained (mask : List Bool) (xs : List α) : select mask xs ⊆ xs := by
  induction xs generalizing mask with
  | nil => simp [select]
  | cons x xs ih =>
    cases mask with
    | nil => simp [select]
    | cons b mask =>
      have h := ih mask
      cases b <;> simp [select] at h ⊢
      all_goals grind

theorem enclose_ok {q mask g} (ok : enclose q mask = some g) {a} (valid : Statement q a) :
    ∃ r, g.low ≤ r ∧ r ≤ g.high ∧ select mask a.toList =
      g.anchor.eval (g.gaps.decode r) :: g.members.map (fun v => v.eval (g.gaps.decode r)) := by
  obtain ⟨r,lift,allows⟩ := layout_ok valid
  unfold enclose at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i first rest shown
  rw [← lift,← selected,shown]
  split at ok
  · next links =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨_,lo,hi,hit,rfl⟩ := ok
    have val := box_ok allows hit
    have keep := retained mask (layout q)
    rw [shown] at keep
    refine ⟨r first.root,val.2.1,val.2.2,?_⟩
    simp only [restore,List.map_cons,List.map_map,List.cons.injEq]
    refine ⟨rfl,List.map_congr_left fun c hc => ?_⟩
    simp [List.all_eq_true] at links
    have gaps := same_gaps (keep (List.mem_cons_of_mem first hc)) (keep List.mem_cons_self)
      (links _ hc)
    simp [Column.value,gaps,links _ hc]
  · obtain ⟨_,found,eq⟩ := Option.bind_eq_some_iff.mp ok
    split at eq <;> try contradiction
    cases eq
    exact ⟨0,Int.le_refl _,Int.le_refl _,fixedViews allows found⟩

#print axioms enclose_ok

-- Invert the public coordinates once per key. The final check also
-- rejects a supplied key whose multiple observations disagree.
private def recover (cs : List Column) (key : List Int) : Row :=
  (cs.zip key).foldr (fun (c,x) r => r.insert c.root (c.index x)) ∅

private theorem recover_ok (cs : List Column) (r : Assignment) (i : Nat) :
    (recover cs (restore cs r))[i]? = if i ∈ roots cs then some (r i) else none := by
  induction cs with
  | nil => simp [recover,has_root]
  | cons c cs ih =>
    change ((recover cs (restore cs r)).insert c.root
      (c.index (c.value (r c.root))))[i]? = _
    rw [Std.HashMap.getElem?_insert,ih]
    by_cases h : c.root = i <;> simp [h,has_root]

-- Keep fixed coordinates on a tail-recursive path. Each nesting of
-- findSome? has at least two choices, so the cell budget bounds depth.
private def assign (r : Row) (v : Nat × Int) := write v.1 v.2 r

private def search : List (Nat × Int × Int) → List (Nat × Int) → (Row → Option α) → Option α
  | [], chosen, test => test (chosen.foldl assign ∅)
  | (i,l,h) :: bs, chosen, test =>
    if l = h then search bs ((i,l)::chosen) test
    else (List.range (h+1-l).toNat).findSome? fun (j : Nat) =>
      search bs ((i,l+j)::chosen) test

private theorem found {bs chosen test} {x : α} (ok : search bs chosen test = some x) :
    ∃ r, test r = some x := by
  induction bs generalizing chosen with
  | nil => exact ⟨_,ok⟩
  | cons b bs ih =>
    rw [search] at ok
    split at ok
    · exact ih ok
    · obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some ok
      exact ih hit

private theorem missed {bs chosen} {test : Row → Option α} (ok : search bs chosen test = none) :
    ∀ r ∈ product bs, test (chosen.foldl assign r) = none := by
  induction bs generalizing chosen with
  | nil => simpa [search,product] using ok
  | cons b bs ih =>
    obtain ⟨i,l,h⟩ := b
    rw [search] at ok
    intro r hr
    rw [product,List.mem_flatMap] at hr
    obtain ⟨j,hj,hit⟩ := hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hit
    split at ok
    · have zero : j = 0 := by rw [List.mem_range] at hj; omega
      rw [show l + (j : Int) = l by omega]
      exact ih ok s hs
    · exact ih (List.findSome?_eq_none_iff.mp ok j hj) s hs

-- The first public coordinate is the low digit. Dividing by its
-- interval width passes the remaining mixed-radix rank to the tail.
private def count : List (Nat × Int × Int) → Nat
  | [] => 1
  | (_,l,h) :: bs => (h+1-l).toNat * count bs

-- A zero-width axis cannot hide an oversized remaining product.
private theorem prefix_bound (shown rest : List (Nat × Int × Int)) (n : Nat) {cap : Nat} (limit : cap ≤ cellLimit)
    (ok : (shown ++ rest).foldl charge n ≤ cap) : n * count shown ≤ cap := by
  have before (bs : List (Nat × Int × Int)) (m : Nat) (pass : bs.foldl charge m ≤ cap) :
      m ≤ cap := by
    induction bs generalizing m with
    | nil => exact pass
    | cons b bs ih =>
      have h := ih _ pass
      have le := Nat.mul_le_mul_left m (Nat.le_max_left 1 (b.2.2+1-b.2.1).toNat)
      unfold charge at h
      omega
  induction shown generalizing n with
  | nil => simpa [count] using before rest n ok
  | cons b bs ih =>
    have h : charge n b ≤ cap := before (bs ++ rest) _ ok
    have le : n * (b.2.2+1-b.2.1).toNat ≤ charge n b := by
      have upper := Nat.mul_le_mul_left n (Nat.le_max_right 1 (b.2.2+1-b.2.1).toNat)
      unfold charge at h ⊢
      omega
    rw [count,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ le) (ih _ ok)

private def digits : List (Nat × Int × Int) → Nat → Row
  | [], _ => ∅
  | (i,l,h) :: bs, rank =>
    let radix := (h+1-l).toNat
    write i (l + (rank % radix : Nat)) (digits bs (rank / radix))

private theorem count_eq (bs) : (product bs).length = count bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨i,l,h⟩ := b
    simp [product,count,List.length_flatMap,List.map_const',List.sum_replicate_nat,ih]

private theorem rank_exists {bs r} (hit : r ∈ product bs) :
    ∃ rank < count bs, digits bs rank = r := by
  induction bs generalizing r with
  | nil =>
    simp [product] at hit
    exact ⟨0,by simp [count],hit.symm⟩
  | cons b bs ih =>
    obtain ⟨i,l,h⟩ := b
    rw [product,List.mem_flatMap] at hit
    obtain ⟨j,hj,hit⟩ := hit
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨k,hk,rfl⟩ := ih mem
    rw [List.mem_range] at hj
    let radix := (h+1-l).toNat
    refine ⟨j + radix*k,?_,?_⟩
    · have le := Nat.mul_le_mul_left radix hk
      rw [Nat.mul_succ] at le
      change j + radix*k < radix * count bs
      omega
    · simp [digits,radix,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,
        Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj),Nat.div_eq_of_lt hj]

-- A cover of a distinct list with the same size has neither omissions
-- nor extra ranks. The independent enumerator may use a different order.
theorem perm_of_cover [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (len : xs.length = ys.length) (cover : xs ⊆ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simp [List.length_eq_zero_iff.mp len.symm]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h : x ∈ ys := cover (by simp)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨h,ih tail (by simp [List.length_erase_of_mem h,← len]) ?_⟩
    intro y hy
    have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
    exact (List.mem_erase_of_ne ne).mpr (cover (by simp [hy]))

private theorem ranks {cs pub bs} (found : (roots pub).mapM (box cs) = some bs) :
    let read := restore pub ∘ values
    ((product bs).map read).Perm ((List.range (count bs)).map (read ∘ digits bs)) := by
  apply perm_of_cover (restore_distinct found) (by simp [count_eq])
  intro key hit
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨i,bound,rfl⟩ := rank_exists mem
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr bound,rfl⟩

structure Projection where
  size : Nat
  private decode : Nat → List Int
  witness : List Int → Option (List Int)

def Projection.key? (p : Projection) (rank : Nat) :=
  if rank < p.size then some (p.decode rank) else none

-- Only the exhaustive reference and the counting theorem need this list.
def Projection.keys (p : Projection) := (List.range p.size).map p.decode

theorem Projection.key_eq (p : Projection) (rank : Nat) :
    p.key? rank = p.keys[rank]? := by
  rw [key?,keys,List.getElem?_map]
  split
  · rename_i hit
    rw [List.getElem?_range hit]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

def Projection.accepts (p : Projection) (key : List Int) := (p.witness key).isSome

private def hidden (cs : List Column) (ids : List Nat) :=
  (roots cs).filter fun i => !ids.contains i

private def test (q : Query) (mask : List Bool) (allow : Array Int → Bool) (cs : List Column)
    (key : List Int) (fixed r : Row) : Option (List Int) := do
  let row := restore cs fun i => fixed[i]?.getD (values r i)
  guard (select mask row = key)
  guard (allow row.toArray)
  guard (Statement q row.toArray)
  return row

-- The admission test applies to each restored row inside the private
-- search. Rejecting a completion leaves all other completions eligible.
def visible (q : Query) (mask : List Bool) (allow : Array Int → Bool := fun _ => true) :
    Option Projection := do
  guard (mask.length = q.args.size)
  let cs := layout q
  let pub := select mask cs
  let ids := roots pub
  let shown ← ids.mapM (box cs)
  let rest ← (hidden cs ids).mapM (box cs)
  guard (fits q (shown ++ rest))
  return ⟨count shown,(restore pub ∘ values) ∘ digits shown,
    fun key => search rest [] (test q mask allow cs key (recover pub key))⟩

-- An extra condition cannot change the search budget or public ranks.
theorem same_ranks {q mask allow p} (ok : visible q mask allow = some p)
    (other : Array Int → Bool) :
    ∃ r, visible q mask other = some r ∧ r.size = p.size ∧ r.key? = p.key? := by
  simp [visible,Option.bind_eq_some_iff,guard] at ok ⊢
  obtain ⟨len,shown,h,rest,t,fit,rfl⟩ := ok
  exact ⟨_,⟨len,shown,h,rest,t,fit,rfl⟩,rfl,rfl⟩

theorem witness_ok {q mask allow p key row} (ok : visible q mask allow = some p)
    (hit : p.witness key = some row) :
    Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key := by
  simp [visible,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
  obtain ⟨r,pass⟩ := found hit
  simp [test,guard,Option.bind_eq_some_iff] at pass
  grind

-- Read one private rank at a time. The observation fixes every
-- representative with a visible member, even when the root is hidden.
structure PrivateRows where
  size : Nat
  inspect : List Int → Nat → Option (List Int)

def privateRows (q : Query) (mask : List Bool) (allow : Array Int → Bool) :
    Option PrivateRows := do
  guard (mask.length = q.args.size)
  let cs := layout q
  let pub := select mask cs
  let rest ← (hidden cs (roots pub)).mapM (box cs)
  guard (fits q rest)
  return ⟨count rest, fun key rank =>
    test q mask allow cs key (recover pub key) (digits rest rank)⟩

private theorem private_complete {q mask allow rest} {row : List Int}
    (boxes : (hidden (layout q) (roots (select mask (layout q)))).mapM (box (layout q)) = some rest)
    (valid : Statement q row.toArray) (extra : allow row.toArray = true) :
    ∃ s ∈ product rest, test q mask allow (layout q) (select mask row)
      (recover (select mask (layout q)) (select mask row)) s = some row := by
  obtain ⟨r,lift,allowed⟩ := layout_ok valid
  rw [List.toList_toArray] at lift
  obtain ⟨s,mem,same⟩ := complete boxes allowed
  let pub := select mask (layout q)
  have sameRow : restore (layout q) (fun i =>
      (recover pub (select mask row))[i]?.getD (values s i)) = row := by
    rw [← lift,← selected]
    apply List.map_congr_left
    intro c hc
    dsimp only
    rw [recover_ok]
    split
    · rfl
    · rename_i out
      rw [same _ (List.mem_filter.mpr ⟨has_root.mpr ⟨c,hc,rfl⟩,by simpa using out⟩)]
      rfl
  dsimp [pub] at sameRow
  exact ⟨s,mem,by simp [test,guard,sameRow,valid,extra]⟩

theorem private_exact {q mask allow rows} (ok : privateRows q mask allow = some rows)
    (key row : List Int) :
    (∃ i < rows.size, rows.inspect key i = some row) ↔
      Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key := by
  simp [privateRows,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,rest,boxes,_,rfl⟩ := ok
  constructor
  · rintro ⟨i,_,hit⟩
    simp [test,guard,Option.bind_eq_some_iff] at hit
    grind
  · rintro ⟨valid,extra,rfl⟩
    obtain ⟨s,mem,hit⟩ := private_complete boxes valid extra
    obtain ⟨i,lt,rfl⟩ := rank_exists mem
    exact ⟨i,lt,hit⟩

#print axioms private_exact

theorem visible_exact {q mask allow p} (ok : visible q mask allow = some p) :
    p.keys.Nodup ∧
      ∀ key, key ∈ p.keys.filter p.accepts ↔
        ∃ row, Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key := by
  have admitted := ok
  simp [visible,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,shown,pubBoxes,rest,hiddenBoxes,_,rfl⟩ := ok
  have perm := ranks pubBoxes
  refine ⟨perm.nodup (restore_distinct pubBoxes),fun key => ?_⟩
  rw [List.mem_filter,Projection.accepts,Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,row,hit⟩
    exact ⟨row,witness_ok admitted hit⟩
  · rintro ⟨row,valid,extra,rfl⟩
    obtain ⟨r,lift,allowed⟩ := layout_ok valid
    rw [List.toList_toArray] at lift
    constructor
    · rw [← lift,← selected]
      exact perm.mem_iff.mp (restore_mem pubBoxes allowed)
    · obtain ⟨s,mem,passes⟩ := private_complete hiddenBoxes valid extra
      rw [← Option.isSome_iff_exists,Option.isSome_iff_ne_none]
      intro absent
      have no := missed absent s mem
      rw [List.foldl_nil] at no
      exact absurd (no.symm.trans passes) (by simp)

-- The shuffle needs distinct keys and exact membership. Each
-- accepted key carries one complete permitted witness.
structure Valid (q : Query) (mask : List Bool) (allow : Array Int → Bool) (p : Projection) : Prop where
  distinct : p.keys.Nodup
  exact : ∀ key, key ∈ p.keys.filter p.accepts ↔
    ∃ row, Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key
  witness : ∀ {key row}, p.witness key = some row →
    Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key

theorem visible_ok {q mask allow p} (ok : visible q mask allow = some p) :
    Valid q mask allow p :=
  ⟨(visible_exact ok).1,(visible_exact ok).2,witness_ok ok⟩

-- Enlarging the set of admissible completions preserves all prior
-- accepted keys. The new search may choose a different witness.
theorem relax {q mask f g p r} (small : visible q mask f = some p)
    (large : visible q mask g = some r)
    (includeRows : ∀ a, Statement q a → f a = true → g a = true) :
    p.size = r.size ∧ p.key? = r.key? ∧ ∀ key, p.accepts key = true → r.accepts key = true := by
  obtain ⟨other,plan,sz,keys⟩ := same_ranks small g
  obtain rfl := Option.some.inj (plan.symm.trans large)
  refine ⟨sz.symm,keys.symm,?_⟩
  intro key accepted
  obtain ⟨row,hit⟩ := Option.isSome_iff_exists.mp accepted
  obtain ⟨stmt,allowed,selected⟩ := witness_ok small hit
  exact (List.mem_filter.mp (((visible_exact large).2 key).mpr
    ⟨row,stmt,includeRows _ stmt allowed,selected⟩)).2

#print axioms relax

theorem rank_bound {q mask allow p} (ok : visible q mask allow = some p) :
    q.args.size * p.size ≤ cellLimit := by
  simp [visible,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,shown,_,rest,_,bound,rfl⟩ := ok
  exact prefix_bound shown rest _ (Nat.le_refl _) (of_decide_eq_true bound)

theorem rank_unique {q mask allow p i j key} (ok : visible q mask allow = some p)
    (a : p.key? i = some key) (b : p.key? j = some key) : i = j := by
  have nd := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp (visible_exact ok).1)
  rw [Projection.key_eq,List.getElem?_eq_some_iff] at a b
  obtain ⟨hi,x⟩ := a
  obtain ⟨hj,y⟩ := b
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (fun gt => nd j i hj hi gt (y.trans x.symm)))
    (Nat.le_of_not_gt (fun gt => nd i j hi hj gt (x.trans y.symm)))

theorem rank_exact {q mask allow p key} (ok : visible q mask allow = some p) :
    (∃ i, p.key? i = some key ∧ p.accepts key = true) ↔
      ∃ row, Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key := by
  rw [← (visible_exact ok).2 key,List.mem_filter,List.mem_iff_getElem?]
  simp only [Projection.key_eq,exists_and_right]

-- All eight projections of the same six witnesses. One reflected key
-- has no completion, the others have one, two and three respectively.
#guard Id.run do
  let some q := parse (
      "p : nat -> nat -> nat -> type = x h y => " ++
      "lt x 4 & lt h x & lt h 3 & not (ne (add x y) 3). %query p _ _ _.")
    | return false
  let expected : List (List Int) := [[1,0,2],[2,0,1],[2,1,1],[3,0,0],[3,1,0],[3,2,0]]
  for i in [:8] do
    let mask := (List.range 3).map i.testBit
    let some p := visible q mask | return false
    let ranks := (List.range p.size).filterMap p.key?
    if (p.key? p.size).isSome then return false
    unless (ranks.filter p.accepts).Perm ((expected.map (select mask)).eraseDups) do return false
  let some twins := visible q [true,false,true] | return false
  return !twins.accepts [1,1] && (visible q [true]).isNone

-- A projection with no visible coordinates has one empty candidate.
-- A zero-width visible class has none. Hidden failure still rejects.
#guard Id.run do
  let some q := parse "p : nat -> nat -> type = x y => lt x 0 & lt y 1. %query p _ _."
    | return false
  let some closed := visible q [false,false] | return false
  let some empty := visible q [true,false] | return false
  let some singleton := visible q [false,true] | return false
  return closed.key? 0 == some [] && !closed.accepts [] && empty.size == 0 &&
    (empty.key? 0).isNone && singleton.key? 0 == some [0] && !singleton.accepts [0]

-- The ordinary grid and its possible split coordinates share a layout.
-- A fallback reads the same representatives and compressed positions,
-- keeping the selected argument's own original slot and signed view.
inductive Grid where
  | ready (cost : Nat) (seeds : List (List Int))
  | wide (options : List Boundary)

-- Distinguish singletons that appeared after the coefficient pass
-- from slots that were already fixed when it began.
private def boundary (cs : List Column) (mask : List Bool)
    (initial : ScalarBounds.Table) (entry : Column × Nat) :
    Option Boundary := do
  let (c,i) := entry
  let (_,low,high) ← box cs c.root
  guard (low ≤ high)
  guard (mask[i]? = some true ∨ low = high)
  let known := mask[i]? != some true ||
    low == high && (ScalarBounds.singleton (ScalarBounds.atSlot initial c.root)).isSome
  return ⟨i,(high+1-low).toNat,(fun j => c.value (low+j)),known⟩

private def rectangle (cs : List Column) (mask : List Bool) (width budget : Nat) :
    Option (Nat × List (List Int)) := do
  let boxes ← (roots (select mask cs)).mapM (box cs)
  let cost := boxes.foldl charge width
  guard (cost ≤ budget ∧ cost ≤ cellLimit)
  return (cost,(product boxes).map (restore cs ∘ values))

def grid (q : Query) (mask : List Bool) (budget : Nat) : Grid :=
  let (cs,rows,initial) := analyze q
  -- A proof of contradiction needs no candidate cells. The split
  -- caller has already paid for analyzing this branch.
  if QuadraticBounds.RowConflict.conflict rows then .ready 0 []
  else match rectangle cs mask q.args.size budget with
    | some (cost,seeds) => .ready cost seeds
    | none => .wide (cs.zipIdx.filterMap (boundary cs mask initial))

def Boundary.choices (b : Boundary) := (List.range b.width).map b.value

theorem grid_wide {q mask budget bs b} (hit : grid q mask budget = .wide bs) (mem : b ∈ bs) :
    (mask[b.slot]? = some true ∨ b.width = 1 ∧ b.settled = true) ∧ b.choices.Nodup ∧
    ∀ a, Statement q a → a[b.slot]?.getD 0 ∈ b.choices := by
  simp only [grid] at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  obtain ⟨⟨c,i⟩,pinned,got⟩ := List.mem_filterMap.mp mem
  have pos : (layout q)[i]? = some c := List.mem_zipIdx_iff_getElem?.mp pinned
  simp [boundary,guard,Option.bind_eq_some_iff] at got
  obtain ⟨_,l,h,found,_,keep,rfl⟩ := got
  refine ⟨?_,?_,?_⟩
  · dsimp only
    by_cases visible : mask[i]? = some true
    · exact .inl visible
    have eq := keep visible
    exact .inr ⟨by omega, by simp [visible]⟩
  · simp only [Boundary.choices,List.Nodup,List.pairwise_map]
    apply List.nodup_range.imp
    intro j k different same
    have eq := congrArg c.index same
    simp only [Column.roundtrip] at eq
    omega
  · intro a stmt
    obtain ⟨r,eq,valid⟩ := layout_ok stmt
    have atSlot := congrArg (fun xs => xs[i]?) eq
    simp [restore,pos] at atSlot
    have bounds := box_ok valid found
    obtain ⟨_,low,high⟩ := bounds
    dsimp only at low high
    simp only [Boundary.choices,List.mem_map]
    refine ⟨(r c.root-l).toNat,List.mem_range.mpr (by omega),?_⟩
    rw [show l + ((r c.root-l).toNat : Int) = r c.root by omega,← atSlot]
    rfl

theorem grid_ready {q mask budget cost rows}
    (hit : grid q mask budget = .ready cost rows) :
    (rows.map (select mask)).Nodup ∧ cost ≤ budget ∧ q.args.size * rows.length ≤ cost ∧
    ∀ row : List Int, Statement q row.toArray →
      ∃ seed ∈ rows, seed.length = row.length ∧ select mask seed = select mask row := by
  simp only [grid] at hit
  split at hit
  · next bad =>
    cases hit
    refine ⟨by simp,by simp,by simp,?_⟩
    intro row stmt
    rw [compatible stmt] at bad
    contradiction
  split at hit <;> try contradiction
  next n seeds got =>
    cases hit
    change rectangle (layout q) mask q.args.size budget = _ at got
    simp [rectangle,Option.bind_eq_some_iff,guard] at got
    obtain ⟨boxes,found,⟨fits,safe⟩,rfl,rfl⟩ := got
    have restore_mask : restore (select mask (layout q)) ∘ values =
        select mask ∘ (restore (layout q) ∘ values) := by
      funext r
      exact selected _ _ _
    refine ⟨by rw [List.map_map,← restore_mask]; exact restore_distinct found,fits,?_,?_⟩
    · rw [List.length_map,count_eq]
      exact prefix_bound boxes [] _ safe (by simp)
    intro row stmt
    obtain ⟨r,eq,allows⟩ := layout_ok stmt
    have cover := restore_mem found allows
    rw [restore_mask,← List.map_map,selected,eq,List.toList_toArray] at cover
    obtain ⟨seed,mem,hit⟩ := List.mem_map.mp cover
    refine ⟨seed,mem,?_,hit⟩
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    simp [restore,layout_length,stmt.1]

def Projection.index (ks : Array (List Int)) (witness : List Int → Option (List Int)) :
    Projection :=
  ⟨ks.size,fun i => ks[i]?.getD [],witness⟩

@[simp] theorem Projection.keys_index (ks : Array (List Int)) (find) :
    (Projection.index ks find).keys = ks.toList := by
  apply List.ext_getElem
  · simp [Projection.keys,Projection.index]
  · intro i h _
    simp only [Projection.keys,Projection.index,List.length_map,List.length_range] at h
    simp [Projection.keys,Projection.index,h]

#print axioms grid_ready
#print axioms grid_wide
#print axioms Projection.keys_index
#print axioms perm_of_cover
#print axioms Projection.key_eq
#print axioms same_ranks
#print axioms rank_bound
#print axioms rank_unique
#print axioms rank_exact
#print axioms witness_ok
#print axioms visible_exact
#print axioms visible_ok
#print axioms select_prefix
#print axioms coverage
#print axioms exact
#print axioms projected
end No.AnswerSupport
