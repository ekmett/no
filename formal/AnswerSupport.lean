import SignedText
import AffineView

/- Enumerate the decoded scalar statement directly, without consulting
   a search path, a proposed answer or an arithmetic plan. -/
namespace No.AnswerSupport
open SignedText AffineView

private def read (a : Array Int) : Assignment := fun i => a[i]?.getD 0

-- Flatten additions and subtractions to signed occurrences and a constant.
-- Query names use their original slot, even when the occurrence is later.
private structure Sum where
  terms : List (Nat × Bool)
  offset : Int

private def signed (negative : Bool) (n : Int) := if negative then -n else n

private def Sum.eval (s : Sum) (w : Assignment) :=
  (s.terms.map fun (i,b) => signed b (w i)).sum + s.offset

private def combine (l r : Sum) : Sum := ⟨l.terms ++ r.terms,l.offset + r.offset⟩

private theorem eval_combine (l r : Sum) (w : Assignment) :
    (combine l r).eval w = l.eval w + r.eval w := by
  have append (x y : List Int) : (x ++ y).sum = x.sum + y.sum := by
    induction x <;> simp [*,Int.add_assoc]
  simp [combine,Sum.eval,append]
  omega

private def expand (q : Query) : Expr → Bool → Option Sum
  | .arg i, b => do
    let a ← q.args[i]?
    if let some z := a.value then return ⟨[],signed b z⟩
    return ⟨[(a.origin,b)],0⟩
  | .lit n, b => some ⟨[],signed b n⟩
  | .bin .mul _ _, _ => none
  | .bin op l r, b => do
    return combine (← expand q l b) (← expand q r (match op with | .sub => !b | _ => b))

private theorem expand_ok {q a e b s} (ok : Statement q a)
    (hit : expand q e b = some s) : s.eval (read a) = signed b (e.eval a) := by
  induction e generalizing b s with
  | arg i =>
    obtain ⟨arg,h,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp h
    have hj : i < a.size := ok.1 ▸ hi
    have mem : (q.args[i],a[i]) ∈ q.args.zip a :=
      Array.mem_of_getElem (i := i) (h := by simp; omega) Array.getElem_zip
    obtain ⟨_,origin,pin⟩ := ok.2.1 _ mem
    simp only at origin pin
    rcases pin with free|fixed
    · simp [free] at rest
      subst s
      simp [Sum.eval,read,origin,Expr.eval,hj]
    · simp [fixed] at rest
      subst s
      simp [Sum.eval,Expr.eval,hj]
  | lit n =>
    simp [expand] at hit
    subst s
    simp [Sum.eval,Expr.eval]
  | bin op l r ih jh =>
    cases op <;> simp [expand,Option.bind_eq_some_iff] at hit
    all_goals
      obtain ⟨x,h,y,k,rfl⟩ := hit
      rw [eval_combine,ih h,jh k]
      cases b <;> simp [signed,Expr.eval,Op.eval] <;> omega

-- Compare the difference to zero. A single occurrence gives a bound,
-- two give a translation or reflection when the comparison is equality.
private inductive Fact where
  | link (e : Equation)
  | limit (i : Nat) (d : Domain)

private def Fact.holds (w : Assignment) : Fact → Prop
  | .link e => e.holds w
  | .limit i d => d.allows (w i)

private def fact (q : Query) (t : Atom) : Option Fact := do
  let s := combine (← expand q t.left false) (← expand q t.right true)
  match s.terms with
  | [(i,b)] =>
    let d : Domain ← match t.less, t.negated with
      | true, false => some (⟨none,some (-1),[]⟩ : Domain)
      | true, true => some (⟨some 0,none,[]⟩ : Domain)
      | false, true => some (⟨some 0,some 0,[]⟩ : Domain)
      | _, _ => none
    return .limit i (d.pull ⟨b,s.offset⟩)
  | [(x,b),(y,c)] =>
    guard (!t.less && t.negated)
    return .link ⟨x,y,⟨b == c,if b then s.offset else -s.offset⟩⟩
  | _ => none

private def facts (q : Query) := q.atoms.toList.filterMap (fact q)

private theorem facts_ok {q a} (ok : Statement q a) (e) (mem : e ∈ facts q) :
    e.holds (read a) := by
  obtain ⟨⟨x,y,lt,neg⟩,mt,hit⟩ := List.mem_filterMap.mp mem
  have cmp := ok.2.2 _ (Array.mem_toList_iff.mp mt)
  dsimp [Atom.holds] at cmp
  simp [fact,Option.bind_eq_some_iff] at hit
  obtain ⟨l,h,r,g,rest⟩ := hit
  have diff : (combine l r).eval (read a) = x.eval a + -y.eval a := by
    rw [eval_combine,expand_ok ok h,expand_ok ok g]
    simp [signed]
  split at rest <;> try contradiction
  · rename_i i b terms
    simp [Sum.eval,terms] at diff
    cases lt <;> cases neg <;> simp at rest cmp <;> subst e <;>
      rw [Fact.holds,Domain.transport] <;>
      cases b <;> simp [Domain.allows,View.eval,signed] at diff ⊢ <;> omega
  · rename_i x b y c terms
    simp [guard,Option.bind_eq_some_iff] at rest
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := rest
    simp at cmp
    cases b <;> cases c <;>
      simp [Fact.holds,Sum.eval,terms,signed,Equation.holds,View.eval] at diff ⊢ <;> omega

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

private structure Column where
  root : Nat
  view : View
  bounds : Domain

private def column (es : List Fact) (f : Forest) (arg : Arg) : Column :=
  let v := f.view arg.origin
  ⟨f.root arg.origin,v,(domain es arg).pull v⟩

private def layout (q : Query) :=
  let es := facts q
  q.args.toList.map (column es (es.foldl (join q.args.size) start))

private def restore (cs : List Column) (r : Assignment) :=
  cs.map fun c => c.view.eval (r c.root)

private theorem layout_ok {q a} (ok : Statement q a) :
    ∃ r : Assignment, restore (layout q) r = a.toList ∧
      ∀ c ∈ layout q, c.bounds.allows (r c.root) := by
  have lift := represents ok
  let r := read a
  let f := (facts q).foldl (join q.args.size) start
  have value (arg : Arg) (x : Int) (h : (arg,x) ∈ q.args.zip a) :
      (f.view arg.origin).eval (r (f.root arg.origin)) = x := by
    change ((facts q).foldl (join q.args.size) start).lift r arg.origin = _
    rw [lift,read]
    exact congrArg (·.getD 0) (ok.2.1 _ h).2.1
  let pairs := (q.args.zip a).toList
  have left : pairs.map Prod.fst = q.args.toList := by
    simp [pairs,List.map_fst_zip,ok.1]
  have right : pairs.map Prod.snd = a.toList := by
    simp [pairs,List.map_snd_zip,ok.1]
  refine ⟨r,?_,?_⟩
  · rw [restore,layout,← left,← right,List.map_map,List.map_map]
    apply List.map_congr_left
    exact fun y hy => value y.1 y.2 (Array.mem_toList_iff.mp hy)
  · rw [layout,← left,List.map_map,List.forall_mem_map]
    intro y hy
    have h : (y.1,y.2) ∈ q.args.zip a := Array.mem_toList_iff.mp hy
    apply (Domain.transport ..).mpr
    dsimp [Function.comp,column]
    rw [value y.1 y.2 h]
    exact allows ok h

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

private def write (i : Nat) (x : Int) (r : Assignment) : Assignment :=
  fun j => if j = i then x else r j

private def product : List (Nat × Int × Int) → List Assignment
  | [] => [fun _ => 0]
  | (i,l,h) :: bs =>
    let tails := product bs
    (List.range (h+1-l).toNat).flatMap fun (j : Nat) => tails.map (write i (l+j))

-- Two different ranks differ on some representative. Every such
-- representative is visible through an invertible original coordinate.
private theorem distinct {cs : List Column} {is : List Nat} {bs}
    (ok : is.mapM (box cs) = some bs) (nd : is.Nodup) :
    (product bs).Pairwise (fun r s => ∃ i ∈ is, r i ≠ s i) := by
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
      exact ⟨k,by simp [hk],by simpa [write,ne] using hne⟩
    · apply List.nodup_range.imp
      intro j k ne x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ⟨i,by simp,by simp [write]; omega⟩

private theorem complete {cs : List Column} {is : List Nat} {bs} {r : Assignment}
    (ok : is.mapM (box cs) = some bs) (allows : ∀ c ∈ cs, c.bounds.allows (r c.root)) :
    ∃ s ∈ product bs, ∀ i ∈ is, s i = r i := by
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
      rw [write]
      split
      · subst k; rfl
      · exact same k ((List.mem_cons.mp hk).resolve_left (by assumption))

-- Budget the complete original tuples. Even an empty interval costs a
-- unit so that a contradiction cannot mask an excessive suffix.
def candidates (q : Query) : Option (List (List Int)) := do
  let cs := layout q
  let boxes ← (roots cs).mapM (box cs)
  let budget := 65536
  let cells := boxes.foldl (fun n (_,l,h) => min (budget+1) (n * max 1 (h+1-l).toNat)) q.args.size
  guard (cells ≤ budget)
  return (product boxes).map (restore cs)

theorem coverage {q xs} (ok : candidates q = some xs) :
    xs.Nodup ∧ ∀ row : List Int, Statement q row.toArray → row ∈ xs := by
  simp [candidates,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨boxes,found,_,rfl⟩ := ok
  constructor
  · rw [List.Nodup,List.pairwise_map]
    apply (distinct found (roots_unique _)).imp
    rintro r s ⟨i,mem,ne⟩ eq
    obtain ⟨c,hc,rfl⟩ := has_root.mp mem
    have agree := List.map_inj_left.mp eq c hc
    exact ne (by simpa using congrArg c.view.inverse.eval agree)
  · intro row valid
    obtain ⟨r,lift,allows⟩ := layout_ok valid
    obtain ⟨s,mem,same⟩ := complete found allows
    apply List.mem_map.mpr
    refine ⟨s,mem,?_⟩
    rw [List.toList_toArray] at lift
    rw [← lift,restore,restore]
    exact List.map_congr_left (fun c hc => by rw [same _ (has_root.mpr ⟨c,hc,rfl⟩)])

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

private def argument (x : Int) := if x < 0 then s!"({x})" else toString x

def render (q : Query) (xs : List Int) :=
  String.intercalate " " (q.name :: xs.map argument)

def lines (source : String) : Option (List String) := do
  let q ← parse source (allowAll := true)
  let keys ← enumerate q
  return keys.map (render q)

theorem output {source rows} (ok : lines source = some rows) :
    ∃ q, parse source (allowAll := true) = some q ∧
      ∀ line, line ∈ rows ↔ ∃ xs, Statement q xs.toArray ∧ render q xs = line := by
  simp [lines,Option.bind_eq_some_iff] at ok
  obtain ⟨q,parsed,keys,found,rfl⟩ := ok
  exact ⟨q,parsed,projected found (render q)⟩

#print axioms coverage
#print axioms exact
#print axioms projected
#print axioms output
end No.AnswerSupport
