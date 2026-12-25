import WordFind
import WordProjection

/- Resolve an original equation in the current root coordinates.
   A conflicting closing edge rejects the update. An even reflected
   cycle stores its pin at the current root, before any later links. -/
namespace No.WordPool.Links
open AffineView AffineView.Projection SharedCalc.Pooled Centered Views Project

structure Link where
  x : Nat
  y : Nat
  reflected : Bool
  offset : Word

def encode (e : Equation) (offset : Word) : Link :=
  ⟨e.x,e.y,e.view.reflected,offset⟩

structure Tree where
  nodes : Nodes
  pins : List Pin

abbrev Report := Except Unit (Option Nat)

structure Describes (s : Store) (ids : List Nat) (tree : Tree) (a : Projection.State) : Prop where
  tracks : Tracks s tree.nodes a.forest ids
  saved : ∃ ps, a.pins = some ps ∧ Saved s tree.pins ps.reverse

variable {h : Hash} {s t : Store} {m : Nodes} {f : Forest} {e : Equation} {w : Word}
    {ids : List Nat} {tree : Tree} {a : Projection.State}

theorem Describes.kept (ok : Describes s ids tree a) (old : Preserves s.values t.values) :
    Describes t ids tree a := by
  obtain ⟨ps,used,pins⟩ := ok.saved
  exact ⟨ok.tracks.kept old,ps,used,pins.kept old⟩

def resolve (h : Hash) (s : Store) (m : Nodes) (fuel : Nat) (l : Link) := do
  let (x,u,p,t) ← find h s m fuel l.x
  let (y,v,q,r) ← find h t m fuel l.y
  let (inv,a) ← inverse h r u p
  let (flip,offset,b) ← compose h a u l.reflected inv l.offset
  let (sign,delta,c) ← compose h b flip v offset q
  return (Link.mk x y sign delta,c)

theorem resolve_ok (ok : Tracks s m f ids) (live : History h s)
    (room : s.values.size + 2*ids.length.log2 + 3 ≤ radix)
    (x : e.x ∈ ids) (y : e.y ∈ ids) (literal : Live s w e.view.offset) :
    ∃ word t, resolve h s m ids.length.log2 (encode e w) = some (encode (f.edgeAt e) word,t) ∧
      Live t word (f.edgeAt e).view.offset ∧ Growth h s t (2*ids.length.log2 + 3) := by
  obtain ⟨p,t,n,first,left,grow,_,budget⟩ := ok.read live (by omega) x
  have size := grow.limit
  obtain ⟨q,r,k,second,right,next,_,bound⟩ := (ok.kept grow.same).read grow.live (by omega) y
  have pair := grow.compose next
  have limit := pair.limit
  obtain ⟨inv,a,back,inverseWord,one⟩ :=
    inverse_ok next.live (by omega) (left.kept next.same)
  have start := pair.compose one
  have cap := start.limit
  obtain ⟨mid,b,through,held,two⟩ :=
    compose_ok one.live (by omega) inverseWord (literal.kept start.same)
  have stage := start.compose two
  have count := stage.limit
  obtain ⟨delta,c,last,value,three⟩ :=
    compose_ok two.live (by omega) held (right.kept (one.compose two).same)
  have total := stage.compose three
  refine ⟨delta,c,?_,value,total.live,total.same,total.monotone,
    Nat.le_trans total.limit (by omega),total.rewind⟩
  have dir : (f.view e.x).inverse.reflected = (f.view e.x).reflected := rfl
  rw [dir] at through
  simp only [resolve,encode,first,second,back,through,last,bind,Option.bind,pure]
  rfl

def cycle (h : Hash) (s : Store) (ps : List Pin) (link : Link) :
    Option (Option (List Pin) × Store) := do
  if !link.reflected then
    return (if link.offset = single 0 then some ps else none,s)
  let (fixed,rest,t) ← Arithmetic.divide Binary.wide h s link.offset (single 2)
  return (if rest = single 0 then some (ps ++ [(link.x,fixed)]) else none,t)

private theorem snoc {ps xs} (ok : Saved s ps xs) (i x w) (seen : Live s w x) :
    Saved s (ps ++ [(i,w)]) (xs ++ [(i,x)]) := by
  induction ps generalizing xs with
  | nil =>
    cases xs <;> try contradiction
    exact ⟨rfl,seen,trivial⟩
  | cons p ps ih =>
    cases xs <;> try contradiction
    exact ⟨ok.1,ok.2.1,ih ok.2.2⟩

def PinResult (s : Store) : Option (List Pin) → Pins → Prop
  | none,none => True
  | some ps,some xs => Saved s ps xs.reverse
  | _,_ => False

theorem cycle_ok (live : History h s) (room : s.values.size + 3 ≤ radix)
    (offset : Live s w e.view.offset) {ps xs} (prior : Saved s ps xs.reverse) :
    ∃ out t, cycle h s ps (encode e w) = some (out,t) ∧ Growth h s t 3 ∧
      PinResult t out (remember (some xs) e.x e.view) := by
  cases flag : e.view.reflected with
  | false =>
    have zero : w = single 0 ↔ e.view.offset = 0 := SharedCalc.Pooled.same live offset (literal s 0)
    by_cases same : e.view.offset = 0
    · exact ⟨some ps,s,by simp [cycle,encode,flag,zero.mpr same],Growth.refl live _,
        by simpa [remember,flag,same,PinResult] using prior⟩
    · exact ⟨none,s,by simp [cycle,encode,flag,mt zero.mp same],Growth.refl live _,
        by simp [remember,flag,same,PinResult]⟩
  | true =>
    obtain ⟨q,r,t,step,half,rem,more⟩ := divided live room offset (literal s 2) (by decide)
    have even : r = single 0 ↔ e.view.offset % 2 = 0 :=
      SharedCalc.Pooled.same more.live rem (literal t 0)
    by_cases exact : e.view.offset % 2 = 0
    · exact ⟨some (ps ++ [(e.x,q)]),t,by simp [cycle,encode,flag,step,even.mpr exact],more,
        by simpa [remember,flag,exact,PinResult] using
          snoc (prior.kept more.same) e.x (e.view.offset/2) q half⟩
    · exact ⟨none,t,by simp [cycle,encode,flag,step,mt even.mp exact],more,
        by simp [remember,flag,exact,PinResult]⟩

def prepare (tree : Tree) (x y : Nat) : Tree :=
  {tree with nodes := ensure (ensure tree.nodes x) y}

private theorem prepared (ok : Describes s ids tree a) (x y : Nat) :
    Describes s ids (prepare tree x y) a :=
  ⟨(ok.tracks.ensure x).ensure y,ok.saved⟩

def reverse (m : Nodes) (x y : Nat) : Bool := decide ((get m y).size < (get m x).size)

def orient (h : Hash) (s : Store) (l : Link) (swap : Bool) : Option (Link × Store) := do
  if swap then
    let (w,t) ← inverse h s l.reflected l.offset
    return (⟨l.y,l.x,l.reflected,w⟩,t)
  return (l,s)

private theorem orient_ok (live : History h s) (room : s.values.size < radix)
    (offset : Live s w e.view.offset) (swap : Bool) :
    ∃ v t, orient h s (encode e w) swap = some (encode (e.orient swap) v,t) ∧
      Live t v (e.orient swap).view.offset ∧ Growth h s t 1 := by
  cases swap
  · exact ⟨w,s,rfl,offset,Growth.refl live _⟩
  · obtain ⟨v,t,inv,held,grow⟩ := inverse_ok live room offset
    exact ⟨v,t,by simp [orient,encode,Equation.orient,inv,View.inverse],held,grow⟩

def merge (h : Hash) (s : Store) (tree : Tree) (l : Link) :
    Option (Report × Tree × Store) := do
  let base := prepare tree l.x l.y
  if l.x = l.y then
    let (pins,t) ← cycle h s tree.pins l
    match pins with
    | none => return (.error (),base,t)
    | some ps => return (.ok none,{base with pins := ps},t)
  let (edge,t) ← orient h s l (reverse base.nodes l.x l.y)
  let nodes := attach base.nodes edge.x edge.y edge.reflected edge.offset
  return (.ok (some edge.x),{base with nodes},t)

def direction (f : Forest) (ids : List Nat) (e : Equation) :=
  decide (f.size ids e.y < f.size ids e.x)

def Result (s : Store) (ids : List Nat) (a : Projection.State) (e : Equation) (tree : Tree) :
    Report → Prop
  | .error _ => a.pins = none
  | .ok child => child = (if e.x = e.y then none else some e.x) ∧ Describes s ids tree a

private theorem close_ok (ok : Describes s ids tree a) (live : History h s)
    (room : s.values.size + 3 ≤ radix) (offset : Live s w e.view.offset) (same : e.x = e.y) :
    ∃ report fresh t, merge h s tree (encode e w) = some (report,fresh,t) ∧ Growth h s t 3 ∧
      Result t ids (a.link e) e fresh report := by
  obtain ⟨ps,eq,prior⟩ := ok.saved
  have base := prepared ok e.x e.y
  obtain ⟨out,t,called,grow,seen⟩ := cycle_ok live room offset prior
  have record : a.link e =
      ⟨{a.forest with cycles := fun r => a.forest.cycles r ∧ e.view.fixed (r e.x)},
        remember (some ps) e.x e.view⟩ := by simp [Projection.State.link,Forest.join,same,eq]
  cases out with
  | none =>
    refine ⟨.error (),prepare tree e.x e.y,t,?_,grow,?_⟩
    · simp only [merge,show (encode e w).x = (encode e w).y from same,if_true,called,
        bind,Option.bind,pure]
      simp [encode,same]
    · rw [record,Result]
      cases tested : remember (some ps) e.x e.view <;> rw [tested] at seen <;> first | contradiction | rfl
  | some saved =>
    let fresh := {prepare tree e.x e.y with pins := saved}
    refine ⟨.ok none,fresh,t,?_,grow,?_⟩
    · simp only [merge,show (encode e w).x = (encode e w).y from same,if_true,called,
        bind,Option.bind,pure]
      simp [encode,same,fresh]
    · rw [record,Result,if_pos same]
      refine ⟨rfl,?_,?_⟩
      · have carry := base.tracks.kept grow.same
        exact ⟨carry.path,carry.count⟩
      · dsimp only
        cases tested : remember (some ps) e.x e.view <;> rw [tested] at seen
        · contradiction
        · exact ⟨_,rfl,seen⟩

private def Supported (ids : List Nat) (f : Forest) (e : Equation) :=
  e.x ∈ ids ∧ e.y ∈ ids ∧ f.root e.x = e.x ∧ f.root e.y = e.y

private theorem directed (ok : Describes s ids tree a) (covers : Supported ids a.forest e)
    (diff : e.x ≠ e.y) :
    let flip := direction a.forest ids e
    let edge := e.orient flip
    reverse tree.nodes e.x e.y = flip ∧ Supported ids a.forest edge ∧ edge.x ≠ edge.y ∧
    (get tree.nodes edge.x).size ≤ (get tree.nodes edge.y).size := by
  obtain ⟨x,y,left,right⟩ := covers
  have sx := ok.tracks.count _ x left
  have sy := ok.tracks.count _ y right
  unfold direction reverse
  by_cases swap : a.forest.size ids e.y < a.forest.size ids e.x
  · simp [sx,sy,swap,Equation.orient,Supported,x,y,left,right,Ne.symm diff]
    omega
  · simp [sx,sy,swap,Equation.orient,Supported,x,y,left,right,diff]
    omega

private theorem opened (ok : Describes s ids tree a) (live : History h s)
    (room : s.values.size + 3 ≤ radix) (offset : Live s w e.view.offset)
    (covers : Supported ids a.forest e) (diff : e.x ≠ e.y) :
    let edge := e.orient (direction a.forest ids e)
    ∃ report fresh t, merge h s tree (encode e w) = some (report,fresh,t) ∧ Growth h s t 3 ∧
      Result t ids (a.link edge) edge fresh report ∧
      (get tree.nodes e.y).size + (get tree.nodes e.x).size ≤ ids.length := by
  let edge := e.orient (direction a.forest ids e)
  let base := prepare tree e.x e.y
  have init := prepared ok e.x e.y
  obtain ⟨chosen,⟨x,y,left,right⟩,distinct,small⟩ := directed init covers diff
  obtain ⟨v,t,turned,held,grow⟩ := orient_ok live (by omega) offset (direction a.forest ids e)
  let fresh := {base with nodes := attach base.nodes edge.x edge.y edge.view.reflected v}
  refine ⟨.ok (some edge.x),fresh,t,?_,
    ⟨grow.live,grow.same,grow.monotone,Nat.le_trans grow.limit (by omega),grow.rewind⟩,?_,
    ok.tracks.sum_bound covers.1 covers.2.1 covers.2.2.1 covers.2.2.2 diff⟩
  · simp only [merge,show (encode e w).x = e.x from rfl,
      show (encode e w).y = e.y from rfl,diff,chosen,turned,bind,Option.bind,pure]
    rfl
  · have stored := init.kept grow.same
    simp only [Result,Projection.State.link,Forest.join,if_neg distinct]
    exact ⟨rfl,stored.tracks.attach x y left right distinct small held,stored.saved⟩

-- Natural counters model component sizes. The explicit addition
-- bound is sufficient on any host where the list of original IDs fits.
theorem merge_ok (ok : Describes s ids tree a) (live : History h s)
    (room : s.values.size + 3 ≤ radix) (offset : Live s w e.view.offset)
    (x : e.x ∈ ids) (y : e.y ∈ ids)
    (left : a.forest.root e.x = e.x) (right : a.forest.root e.y = e.y) :
    let edge := e.orient (direction a.forest ids e)
    ∃ report fresh t, merge h s tree (encode e w) = some (report,fresh,t) ∧ Growth h s t 3 ∧
      Result t ids (a.link edge) edge fresh report ∧
      (e.x ≠ e.y → (get tree.nodes e.y).size + (get tree.nodes e.x).size ≤ ids.length) := by
  by_cases same : e.x = e.y
  · have orient : e.orient (direction a.forest ids e) = e := by
      simp [direction,same,Equation.orient]
    obtain ⟨report,fresh,t,called,grow,final⟩ := close_ok ok live room offset same
    exact ⟨report,fresh,t,called,grow,by simpa [orient] using final,fun ne => absurd same ne⟩
  · obtain ⟨report,fresh,t,called,grow,final,bound⟩ :=
      opened ok live room offset ⟨x,y,left,right⟩ same
    exact ⟨report,fresh,t,called,grow,final,fun _ => bound⟩

def induced (ids : List Nat) (state : Projection.State) (e : Equation) : Step :=
  (e,direction state.forest ids (state.forest.edgeAt e))

def relate (h : Hash) (s : Store) (tree : Tree) (fuel : Nat) (l : Link) := do
  let (edge,t) ← resolve h s tree.nodes fuel l
  merge h t tree edge

def allowance (ids : List Nat) := 2*ids.length.log2 + 6

theorem relate_ok (ok : Describes s ids tree a) (stable : Stable a.forest ids)
    (live : History h s) (room : s.values.size + allowance ids ≤ radix)
    (x : e.x ∈ ids) (y : e.y ∈ ids) (offset : Live s w e.view.offset) :
    let p := induced ids a e
    let edge := (a.forest.edgeAt e).orient p.2
    ∃ report fresh t, relate h s tree ids.length.log2 (encode e w) = some (report,fresh,t) ∧
      Growth h s t (allowance ids) ∧ Result t ids (Projection.advance a p) edge fresh report := by
  unfold allowance at room
  obtain ⟨v,t,first,held,grow⟩ := resolve_ok ok.tracks live (by omega) x y offset
  have count := grow.limit
  obtain ⟨i,root,_⟩ := stable _ x
  obtain ⟨j,other,_⟩ := stable _ y
  obtain ⟨report,fresh,u,last,more,result,_⟩ :=
    merge_ok (ok.kept grow.same) grow.live (by omega) held i j root other
  exact ⟨report,fresh,u,by simp [relate,first,last],grow.compose more,result⟩

#print axioms resolve_ok
#print axioms cycle_ok
#print axioms merge_ok
#print axioms relate_ok
end No.WordPool.Links
