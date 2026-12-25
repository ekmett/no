import QuadraticExtension
import QuadraticProfiles
import AffineInverse

/- The coefficient cap applies to a stored representation, independently
   of the values allowed by the source predicates. One integer origin
   must work for the whole producer list. The stored output offset may
   be the zero of any view of that producer's affine class. -/
namespace No.QuadraticOrigin
open AffineView
open SpanRows (Poly)
open SpanCheck (eval)
open QuadraticBounds (term interval interval_iff)
open QuadraticProfiles (derivative)

def fits (m z : Int) := -m ≤ z ∧ z ≤ m

def small (m : Int) (p : Poly) := fits m p.y ∧ fits m p.x ∧ fits m p.bias

-- Coefficients of Q(t + u) in the local coordinate u. Neither t nor
-- any of the member zeros has to be a solution to the query.
def shift (t : Int) (p : Poly) : Poly := ⟨derivative p t,p.y,eval p t⟩

theorem shifted (p : Poly) (x t : Int) : eval (shift t p) (x-t) = eval p x := by
  simp only [shift,derivative,eval,term]
  grind

theorem slope (p : Poly) (x t : Int) : derivative (shift t p) (x-t) = derivative p x := by
  simp only [shift,derivative]
  grind

private def signed (flip : Bool) (x : Int) := if flip then -x else x

-- Input orientation reverses just the linear coefficient. Output
-- orientation acts on both variable coefficients.
def input (v : View) (p : Poly) : Poly :=
  {shift v.offset p with x := signed v.reflected (derivative p v.offset)}

def output (v : View) (p : Poly) : Poly :=
  ⟨signed v.reflected p.x,signed v.reflected p.y,v.eval p.bias⟩

theorem input_eval (v : View) (p : Poly) (x : Int) :
    eval (input v p) x = eval p (v.eval x) := by
  cases h : v.reflected <;> simp [input,shift,signed,View.eval,h,eval,term,derivative] <;> grind

theorem output_eval (v : View) (p : Poly) (x : Int) :
    eval (output v p) x = v.eval (eval p x) := by
  cases h : v.reflected <;> simp [output,signed,View.eval,h,eval,term] <;> grind

-- Inverse guard images commute with changing the root, including
-- exclusions which cannot be represented by just two endpoints.
def accepts (d : Domain) (p : Poly) (x : Int) :=
  let r := QuadraticBounds.preimage p.y p.x p.bias d
  r.1.allows x ∧ r.2.allows x

theorem accepts_iff (d p x) : accepts d p x ↔ Domain.allows d (eval p x) := by
  have h := QuadraticBounds.preimage_iff p.y p.x p.bias x d
  unfold accepts
  generalize QuadraticBounds.preimage p.y p.x p.bias d = r at *
  cases r
  simpa only [eval,Int.add_comm] using h

theorem input_accepts (d p x v) : accepts d (input v p) x ↔ accepts d p (v.eval x) := by
  rw [accepts_iff,accepts_iff,input_eval]

-- Storage and re-expansion for a consumer are exact even if that
-- consumer needs a transient coefficient larger than the stored cap.
structure Form where
  coefficients : Poly
  origin : Int
  offset : Int

def Form.read (f : Form) (x : Int) := eval f.coefficients (x-f.origin) + f.offset

def Form.centered (f : Form) : Poly :=
  { f.coefficients with bias := f.coefficients.bias + f.offset }

def Form.raw (f : Form) := shift (-f.origin) f.centered

def store (t z : Int) (p : Poly) : Form :=
  let c := shift t p
  ⟨{c with bias := c.bias-z},t,z⟩

theorem centered_store (p t z) : (store t z p).centered = shift t p := by
  simp [Form.centered,store]

theorem raw_store (p t z) : (store t z p).raw = p := by
  rw [Form.raw,centered_store]
  cases p
  simp only [store,shift,derivative,eval,term,FusedSweep.Line.mk.injEq]
  grind

theorem read_store (p t z x) : (store t z p).read x = eval p x := by
  rw [← shifted p x t]
  simp only [Form.read,store,eval]
  omega

theorem centered_eval (f : Form) (x) : eval f.centered x = f.read (x+f.origin) := by
  simp only [Form.read,Form.centered,eval,Int.add_sub_cancel]
  omega

theorem raw_eval (f : Form) (x) : eval f.raw x = f.read x := by
  have h := shifted f.centered (x-f.origin) (-f.origin)
  rw [show x-f.origin- -f.origin = x by omega,centered_eval,Int.sub_add_cancel] at h
  exact h

theorem guard_iff (d : Domain) (f : Form) (x) :
    accepts d f.centered (x - f.origin) ↔ accepts d f.raw x := by
  rw [accepts_iff,accepts_iff,centered_eval,Int.sub_add_cancel,raw_eval]

theorem turn (f : Form) (x : Int) :
    QuadraticProfiles.right f.coefficients (x-f.origin) = QuadraticProfiles.right f.raw x := by
  have d : derivative f.raw x = derivative f.coefficients (x - f.origin) := by
    have eq := slope f.centered (x-f.origin) (-f.origin)
    rw [show x-f.origin- -f.origin = x by omega] at eq
    exact eq
  simp only [QuadraticProfiles.right,d]
  rfl

-- Include the representative itself. Track the extreme zeros in its
-- coordinates, even when the corresponding members are reflected.
structure Producer where
  form : Poly
  aliases : List View := []

def zero (v : View) := v.inverse.eval 0
def members (vs : List View) := View.mk false 0 :: vs

def bounds (vs : List View) : Int × Int :=
  vs.foldr (fun v b => (min (zero v) b.1, max (zero v) b.2)) (0,0)

private theorem extremes (vs : List View) :
    let (l,h) := bounds vs
    l ∈ (members vs).map zero ∧ h ∈ (members vs).map zero ∧
    ∀ z ∈ (members vs).map zero, l ≤ z ∧ z ≤ h := by
  change (bounds vs).1 ∈ _ ∧ (bounds vs).2 ∈ _ ∧ ∀ z ∈ _, _ ≤ z ∧ z ≤ _
  induction vs with
  | nil => simp [bounds,members,zero,View.inverse,View.eval]
  | cons v vs ih =>
    have same (x) : x ∈ (members (v::vs)).map zero ↔ x = zero v ∨ x ∈ (members vs).map zero := by
      simp [members,or_left_comm]
    simp only [bounds,List.foldr_cons,same] at *
    obtain ⟨lo,hi,all⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rw [Int.min_def]; split
      · exact .inl rfl
      · exact .inr lo
    · rw [Int.max_def]; split
      · exact .inr hi
      · exact .inl rfl
    · rintro z (rfl|mem)
      · omega
      · have := all z mem
        omega

private theorem zero_allowed (m x : Int) (v : View) :
    fits m (v.eval x) ↔ fits m (x - zero v) := by
  cases h : v.reflected <;> simp [fits,View.eval,zero,View.inverse,h] <;> omega

-- The covered intervals around the extreme zeros overlap. This
-- equivalence needs only twice the cap, even for a sparse class.
theorem member_iff {m : Int} {vs : List View}
    (diameter : (bounds vs).2 - (bounds vs).1 ≤ 2*m) (x : Int) :
    (∃ v ∈ members vs, fits m (v.eval x)) ↔
      (bounds vs).1 - m ≤ x ∧ x ≤ (bounds vs).2 + m := by
  have ex := extremes vs
  generalize bounds vs = b at *
  obtain ⟨l,h⟩ := b
  obtain ⟨low,high,between⟩ := ex
  dsimp only at diameter ⊢
  constructor
  · rintro ⟨v,mem,hit⟩
    rw [zero_allowed,fits] at hit
    have := between _ (List.mem_map_of_mem mem)
    omega
  · intro hit
    by_cases left : x ≤ l+m
    · obtain ⟨v,mem,eq⟩ := List.mem_map.mp low
      exact ⟨v,mem,(zero_allowed ..).mpr (by unfold fits; omega)⟩
    · obtain ⟨v,mem,eq⟩ := List.mem_map.mp high
      exact ⟨v,mem,(zero_allowed ..).mpr (by unfold fits; omega)⟩

def Admits (m : Int) (p : Producer) (root : View) :=
  ∃ v ∈ members p.aliases, small m (output v (input root p.form))

private theorem signed_iff (m x : Int) (flip) : fits m (signed flip x) ↔ fits m x := by
  cases flip <;> simp [signed,fits] <;> omega

def diameter (p : Producer) := (bounds p.aliases).2 - (bounds p.aliases).1

theorem admits_iff {m p} (near : diameter p ≤ 2*m) (v : View) :
    Admits m p v ↔ fits m p.form.y ∧ fits m (derivative p.form v.offset) ∧
      (bounds p.aliases).1 - m ≤ eval p.form v.offset ∧
      eval p.form v.offset ≤ (bounds p.aliases).2 + m := by
  rw [← member_iff near]
  simp only [Admits,small,output,input,shift,signed_iff]
  grind

-- Prefer the unshifted output when it fits. Otherwise the sign of
-- Q(t) tells us which extremal member witnesses the interval test.
private instance (m z) : Decidable (fits m z) := by unfold fits; infer_instance

def offset (m : Int) (p : Producer) (t : Int) :=
  let x := eval p.form t
  if fits m x then 0 else if x < 0 then (bounds p.aliases).1 else (bounds p.aliases).2

def encode (m : Int) (p : Producer) (t : Int) := store t (offset m p t) p.form

theorem offset_ok {m p t} (near : diameter p ≤ m) (ok : Admits m p ⟨false,t⟩) :
    small m (encode m p t).coefficients ∧
      ∀ v ∈ members p.aliases, fits m (v.eval (offset m p t)) := by
  have ext := extremes p.aliases
  have range : ∀ z ∈ (members p.aliases).map zero,
      (bounds p.aliases).1 ≤ z ∧ z ≤ (bounds p.aliases).2 := ext.2.2
  have origin : 0 ∈ (members p.aliases).map zero := by
    simp [members,zero,View.inverse,View.eval]
  have around := range 0 origin
  unfold diameter at near
  obtain ⟨square,slope,lo,hi⟩ := (admits_iff (p:=p) (m:=m)
    (by unfold diameter; omega) ⟨false,t⟩).mp ok
  dsimp only at lo hi
  refine ⟨⟨square,slope,?_⟩,?_⟩
  · change fits m (eval p.form t - offset m p t)
    simp only [offset,fits]
    split
    · omega
    · split <;> omega
  · intro v mem
    rw [zero_allowed]
    have := range (zero v) (List.mem_map_of_mem mem)
    simp only [offset,fits]
    split
    · omega
    · split <;> omega

-- A listener observes a signed view of the output. No change to the
-- producer queue or to the location of the pivot is involved.
def Form.view (f : Form) (v : View) : Form :=
  ⟨output ⟨v.reflected,0⟩ f.coefficients, f.origin, v.eval f.offset⟩

theorem view_read (f : Form) (v : View) (x : Int) :
    (f.view v).read x = v.eval (f.read x) := by
  rw [Form.view,Form.read,output_eval,Form.read]
  cases h : v.reflected <;> simp [View.eval,h] <;> omega

theorem view_raw (f : Form) (v : View) :
    (f.view v).raw = output v f.raw := by
  cases h : v.reflected <;>
    simp [Form.view,Form.raw,Form.centered,shift,output,eval,term,derivative,View.eval,signed,h] <;> grind

-- Each inverse window clips both endpoints and can remove one open
-- middle interval. Keep the gaps in the original pivot coordinates.
private structure Band where
  low : Int
  high : Int
  gaps : List Gap

private def Band.allows (s : Band) (t : Int) :=
  s.low ≤ t ∧ t ≤ s.high ∧ ∀ g ∈ s.gaps, g.allows t

private def Band.clip (s : Band) (w : Window) : Band :=
  ⟨max s.low (w.low.getD s.low), min s.high (w.high.getD s.high), w.gap::s.gaps⟩

private theorem clip_ok (s : Band) (w : Window) (x : Int) :
    (s.clip w).allows x ↔ s.allows x ∧ w.allows x := by
  cases l : w.low <;> cases h : w.high <;>
    simp [Band.allows,Band.clip,Window.allows,Window.hull,Domain.allows,l,h] <;> grind

private def impose (m : Int) (s : Band) (p : Producer) : Band :=
  if fits m p.form.y then
    let (l,h) := bounds p.aliases
    let value := interval p.form.y p.form.x p.form.bias (some (l-m)) (some (h+m))
    let slope := interval 0 (2*p.form.y) p.form.x (some (-m)) (some m)
    (s.clip value).clip slope
  else ⟨1,0,[]⟩

private theorem impose_iff {m : Int} {p : Producer}
    (near : diameter p ≤ 2*m) (s : Band) (v : View) :
    (impose m s p).allows v.offset ↔ s.allows v.offset ∧ Admits m p v := by
  rw [admits_iff near]
  unfold impose
  split
  · next bound =>
    simp only [clip_ok,interval_iff,bound,true_and]
    simp [eval,term,derivative,fits,and_assoc]
    intro _
    omega
  · next bad => simp [bad,Band.allows]; omega

-- A sorted scan is enough to find the first admissible center, even
-- with nested or overlapping holes and arbitrarily wide coordinates.
private def seek (x : Int) : List Gap → Int
  | [] => x
  | g::gs => if x ≤ g.left then x else seek (max x g.right) gs

private theorem first_gap {gs : List Gap}
    (sorted : gs.Pairwise (fun l r => l.left ≤ r.left)) (x : Int) :
    x ≤ seek x gs ∧ (∀ g ∈ gs, g.allows (seek x gs)) ∧
      ∀ t, x ≤ t → (∀ g ∈ gs, g.allows t) → seek x gs ≤ t := by
  induction gs generalizing x with
  | nil => simp [seek]
  | cons g gs ih =>
    obtain ⟨early,tail⟩ := List.pairwise_cons.mp sorted
    rw [seek]
    split
    · next before =>
      exact ⟨by omega,List.forall_mem_cons.mpr ⟨.inl before,
        fun h mem => .inl (Int.le_trans before (early h mem))⟩,fun _ h _ => h⟩
    · next later =>
      obtain ⟨le,yes,least⟩ := ih tail (max x g.right)
      refine ⟨by omega,List.forall_mem_cons.mpr ⟨.inr (by omega),yes⟩,?_⟩
      intro t bound pass
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp pass
      unfold Gap.allows at first
      exact least t (by omega) rest

private def Band.first (s : Band) : Option Int :=
  let t := seek s.low (s.gaps.mergeSort (fun a b => decide (a.left ≤ b.left)))
  if t ≤ s.high then some t else none

private theorem first_ok (s : Band) :
    match s.first with
    | none => ∀ t, ¬s.allows t
    | some t => s.allows t ∧ ∀ x, s.allows x → t ≤ x := by
  let le := fun (a b : Gap) => decide (a.left ≤ b.left)
  have sorted := List.sorted_mergeSort (le:=le)
    (fun a b c => by simp [le]; omega) (fun a b => by simp [le]; omega) s.gaps
  simp only [le,decide_eq_true_eq] at sorted
  have done := first_gap sorted s.low
  simp only [List.mem_mergeSort] at done
  obtain ⟨lo,pass,least⟩ := done
  unfold Band.first
  dsimp only
  by_cases hi : seek s.low (s.gaps.mergeSort le) ≤ s.high
  · rw [if_pos hi]
    exact ⟨⟨lo,hi,pass⟩,fun x ok => least x ok.1 ok.2.2⟩
  · rw [if_neg hi]
    exact fun t h => hi (Int.le_trans (least t h.1 h.2.2) h.2.1)

def Coherent (m : Int) (ps : List Producer) := ∀ p ∈ ps, diameter p ≤ m

def Feasible (m : Int) (ps : List Producer) (root : View) :=
  fits m root.offset ∧ ∀ p ∈ ps, Admits m p root

-- Only the fallback search is modeled here. A fast path can retain
-- the unshifted coefficients if they already fit the cap.
def center (m : Int) (ps : List Producer) :=
  (ps.foldl (impose m) ⟨-m,m,[]⟩).first

private theorem fold_iff {m ps} (cap : 0 ≤ m) (ok : Coherent m ps) (s : Band) (v : View) :
    (ps.foldl (impose m) s).allows v.offset ↔
      s.allows v.offset ∧ ∀ p ∈ ps, Admits m p v := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨near,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.foldl_cons,ih rest,impose_iff (by omega),List.forall_mem_cons,and_assoc]

private theorem common {m ps} (cap : 0 ≤ m) (ok : Coherent m ps) (v : View) :
    (ps.foldl (impose m) ⟨-m,m,[]⟩).allows v.offset ↔ Feasible m ps v := by
  rw [fold_iff cap ok]
  simp [Band.allows,Feasible,fits]

theorem center_ok {m ps} (cap : 0 ≤ m) (ok : Coherent m ps) :
    match center m ps with
    | none => ∀ v, ¬Feasible m ps v
    | some t => Feasible m ps ⟨false,t⟩ ∧ ∀ v, Feasible m ps v → t ≤ v.offset := by
  have result := first_ok (ps.foldl (impose m) ⟨-m,m,[]⟩)
  unfold center
  split
  · next miss =>
    rw [miss] at result
    exact fun v fit => result v.offset ((common cap ok v).mpr fit)
  · next t hit =>
    rw [hit] at result
    exact ⟨(common cap ok ⟨false,t⟩).mp result.1,
      fun v fit => result.2 _ ((common cap ok v).mpr fit)⟩

-- An old fitting choice of input orientation and output members is
-- itself a witness. Intersecting all bands cannot eliminate that choice.
theorem feasible_iff {m ps} (cap : 0 ≤ m) (ok : Coherent m ps) :
    (center m ps).isSome = true ↔ ∃ v, Feasible m ps v := by
  have result := center_ok cap ok
  cases hit : center m ps with
  | none => rw [hit] at result; exact ⟨by simp,fun ⟨v,fit⟩ => (result v fit).elim⟩
  | some t => rw [hit] at result; exact ⟨fun _ => ⟨_,result.1⟩,fun _ => rfl⟩

-- The initial per-producer check does not discard any family that
-- admits a common origin. Intermediate storage may use another origin.
theorem local_success {m ps p} (cap : 0 ≤ m) (ok : Coherent m ps)
    (feasible : (center m ps).isSome) (member : p ∈ ps) : (center m [p]).isSome := by
  obtain ⟨v,fit,all⟩ := (feasible_iff cap ok).mp feasible
  apply (feasible_iff cap (ps:=[p]) (by simp [Coherent,ok p member])).mpr
  exact ⟨v,fit,by simp [all p member]⟩

-- A proposed center, for example a zero of a factor, is enough if
-- the final coefficients of every producer pass this same check.
def checked (m : Int) (ps : List Producer) (t : Int) :=
  decide (fits m t) && ps.all fun p =>
    let c := (encode m p t).coefficients
    decide (fits m c.y ∧ fits m c.x ∧ fits m c.bias)

theorem checked_iff {m ps} (ok : Coherent m ps) (t : Int) :
    checked m ps t = true ↔ Feasible m ps ⟨false,t⟩ := by
  simp only [checked,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Feasible]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun mem => ?_
  refine ⟨?_,fun hit => (offset_ok (ok p mem) hit).1⟩
  intro fit
  have ext := extremes p.aliases
  have member : offset m p t ∈ (members p.aliases).map zero := by
    simp only [offset]
    split
    · simp [members,zero,View.inverse,View.eval]
    · split
      · exact ext.1
      · exact ext.2.1
  obtain ⟨v,inside,same⟩ := List.mem_map.mp member
  refine ⟨v,inside,?_⟩
  simp only [small,output,input,shift,signed_iff,zero_allowed,same]
  exact fit

def choose (m : Int) (ps : List Producer) (trial : Option Int) :=
  if trial.any (checked m ps) then trial else center m ps

theorem choose_ok {m ps} (cap : 0 ≤ m) (ok : Coherent m ps) (trial) :
    match choose m ps trial with
    | none => ∀ v, ¬Feasible m ps v
    | some t => Feasible m ps ⟨false,t⟩ := by
  unfold choose
  by_cases yes : trial.any (checked m ps)
  · rw [if_pos yes]
    cases trial with
    | none => contradiction
    | some t => exact (checked_iff ok t).mp yes
  · rw [if_neg yes]
    have result := center_ok cap ok
    cases hit : center m ps <;> rw [hit] at result
    · exact result
    · exact result.1

theorem stored {m ps t} (ok : Coherent m ps)
    (hit : Feasible m ps ⟨false,t⟩) {p} (mem : p ∈ ps)
    {v} (view : v ∈ members p.aliases) :
    let f := (encode m p t).view v
    fits m f.origin ∧ fits m f.offset ∧ small m f.coefficients ∧
    f.raw = output v p.form ∧ ∀ x, f.read x = v.eval (eval p.form x) := by
  obtain ⟨coeff,off⟩ := offset_ok (ok p mem) (hit.2 _ mem)
  refine ⟨hit.1,off v view,?_,?_,?_⟩
  · have fixed : zero ⟨v.reflected,0⟩ = 0 := by
      cases v.reflected <;> rfl
    simpa only [Form.view,output,small,signed_iff,zero_allowed,fixed,Int.sub_zero] using coeff
  · rw [view_raw,encode,raw_store]
  · intro x
    rw [view_read,encode,read_store]

theorem member_offset {m p v} (ok : diameter p ≤ m) (member : v ∈ members p.aliases) :
    fits m v.offset := by
  have range : ∀ z ∈ (members p.aliases).map zero,
      (bounds p.aliases).1 ≤ z ∧ z ≤ (bounds p.aliases).2 := (extremes p.aliases).2.2
  have around := range 0 (by simp [members,zero,View.inverse,View.eval])
  have inside := range (zero v) (List.mem_map_of_mem member)
  unfold diameter at ok
  cases h : v.reflected <;> simp [fits,zero,View.inverse,View.eval,h] at inside ⊢ <;> omega

theorem old_fits {m ps} (cap : 0 ≤ m) (ok : Coherent m ps)
    (v : View) (origin : fits m v.offset)
    (old : ∀ p ∈ ps, small m (input v p.form)) :
    (center m ps).isSome := by
  refine (feasible_iff cap ok).mpr ⟨v,origin,fun p member =>
    ⟨⟨false,0⟩,List.mem_cons_self,?_⟩⟩
  simpa [output,signed,View.eval] using old p member

-- On the public pivot the implementation changes the start of
-- each run by t and retains every cumulative rank exactly.
def translate (t : Int) (rs : List RankedRuns.Span) : List RankedRuns.Span :=
  rs.map fun s => ⟨s.low+t,s.high+t⟩

theorem select_translate (t : Int) (rs : List RankedRuns.Span) (i : Nat) :
    RankedRuns.select (translate t rs) i = (RankedRuns.select rs i).map (· + t) := by
  induction rs generalizing i with
  | nil => rfl
  | cons s ss ih =>
    have width : (RankedRuns.Span.mk (s.low+t) (s.high+t)).width = s.width := by
      unfold RankedRuns.Span.width
      congr 1
      dsimp
      omega
    unfold translate at *
    rw [List.map_cons,RankedRuns.select,RankedRuns.select,width]
    split
    · simp; omega
    · exact ih _

theorem read_rank (f : Form) (rs : List RankedRuns.Span) (i : Nat) :
    (RankedRuns.select (translate f.origin rs) i).map f.read =
      (RankedRuns.select rs i).map (eval f.centered) := by
  rw [select_translate,Option.map_map]
  simp only [Function.comp_def,funext (centered_eval f)]

-- A change of input view transports every original run. The first
-- nonconstant visible field continues to decide the order, including
-- when the old representative ran in the opposite direction.
open RankedRuns (Span)
open AffineLine (Line Ranked direction keys index recover)

private def pull (v : View) (s : Span) : Span :=
  let a := v.inverse.eval s.low
  let b := v.inverse.eval s.high
  if v.reflected then ⟨b,a⟩ else ⟨a,b⟩

private theorem pull_iff (v : View) (s : Span) (x : Int) :
    (pull v s).has x ↔ s.has (v.eval x) := by
  cases ref : v.reflected <;> simp [pull,Span.has,View.eval,View.inverse,ref] <;> omega

def rebase (v : View) (p : Line) : Line :=
  ⟨RankedRuns.merge (p.runs.map (pull v)),p.fields.map (input v),p.reverse != v.reflected⟩

theorem image_iff (v : View) (p : Line) (row : Array Int) :
    (rebase v p).image row ↔ p.image row := by
  have same (x : Int) : SpanRows.values (p.fields.map (input v)) x = SpanRows.values p.fields (v.eval x) := by
    simp only [SpanRows.values,Array.map_map,Function.comp_def,input_eval]
  simp only [AffineLine.Line.image,rebase,RankedRuns.mem,same]
  simp only [RankedRuns.mem_values]
  constructor
  · rintro ⟨x,⟨_,found,inside⟩,eq⟩
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp found
    exact ⟨_,⟨_,mem,(pull_iff ..).mp inside⟩,eq⟩
  · rintro ⟨x,⟨s,mem,inside⟩,eq⟩
    refine ⟨v.inverse.eval x,⟨_,List.mem_map.mpr ⟨s,mem,rfl⟩,?_⟩,?_⟩
    · rwa [pull_iff,View.undo]
    · rwa [View.undo]

theorem direction_map (v : View) (fs : List Poly) :
    direction (fs.map (input v)) = (direction fs).map (· != v.reflected) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons,direction,input,shift,derivative]
    by_cases linear : f.y = 0
    · cases flip : v.reflected <;> by_cases zero : f.x = 0 <;>
        simp_all [signed]
      rw [Bool.eq_iff_iff]
      simp
      omega
    · simp [linear]

theorem ranked {a p} (ok : Ranked a p) (v : View) : Ranked a (rebase v p) := by
  refine ⟨RankedRuns.normal _,?_⟩
  have project : AnswerSupport.select a.mask (p.fields.toList.map (input v)) =
      (AnswerSupport.select a.mask p.fields.toList).map (input v) := by
    rw [AnswerSupport.select,AnswerSupport.select,List.zip_map_left,List.filterMap_map,
      List.map_filterMap]
    congr 1
    funext ⟨f,b⟩
    cases b <;> rfl
  simp only [rebase,Array.toList_map,project,direction_map,ok.oriented,Option.map_some]

theorem keys_eq {a p} (ok : Ranked a p) (v : View) : keys a (rebase v p) = keys a p := by
  apply Rectangle.same_sorted (ranked ok v).ordered ok.ordered
  intro k
  simp only [AffineLine.images,image_iff]

theorem key_at {a p} (ok : Ranked a p) (v : View) (i : Nat) :
    (AffineLine.root (rebase v p) i).map (AffineLine.key a (rebase v p)) =
    (AffineLine.root p i).map (AffineLine.key a p) := by
  rw [AffineLine.root_eq,AffineLine.root_eq,←List.getElem?_map,←List.getElem?_map]
  exact congrArg (fun xs => xs[i]?) (keys_eq ok v)

theorem index_eq {a p} (ok : Ranked a p) (v : View) (k : AnswerShuffle.Key) :
    index a (rebase v p) k = index a p k := by
  apply Option.ext
  intro i
  rw [AffineLine.index_iff (ranked ok v),AffineLine.index_iff ok,key_at ok]

theorem recover_eq {a p} (ok : Ranked a p) (v : View) (k : AnswerShuffle.Key) :
    recover a (rebase v p) k = recover a p k := by
  apply Option.ext
  intro row
  rw [(ranked ok v).recover_iff,ok.recover_iff,image_iff]

theorem projection_eq {a p} (ok : Ranked a p) (v : View) :
    AffineLine.projection a (rebase v p) = AffineLine.projection a p := by
  unfold AffineLine.projection
  congr 1
  · rw [←AffineLine.length a,←AffineLine.length a,keys_eq ok]
  · funext i
    rw [key_at ok]
  · exact funext (recover_eq ok v)

-- A single central hole leaves two feasible rays. A second row
-- forces the positive ray. A third makes their intersection empty.
#guard Id.run do
  let hole : Producer := ⟨⟨0,1,-6⟩,[]⟩
  let right : Producer := ⟨⟨1,0,-6⟩,[]⟩
  let left : Producer := ⟨⟨1,0,6⟩,[]⟩
  return center 5 [hole] == some (-2) && !checked 5 [hole] 0 &&
    choose 5 [hole,right] (some 0) == some 1 && choose 5 [hole,right] (some 2) == some 2 &&
    (center 5 [hole,right,left]).isNone

-- The reflected member fits exactly at the cap while the raw
-- representative is too large. The fitted origin need not be a root.
#guard Id.run do
  let p : Producer := ⟨⟨0,0,7⟩,[⟨true,3⟩]⟩
  let some t := center 4 [p] | return false
  let f := encode 4 p t
  return checked 4 [p] t && f.read 13 == 7 && (f.view ⟨true,3⟩).read 13 == -4

#print axioms shifted
#print axioms input_accepts
#print axioms guard_iff
#print axioms turn
#print axioms raw_store
#print axioms member_iff
#print axioms center_ok
#print axioms feasible_iff
#print axioms checked_iff
#print axioms choose_ok
#print axioms local_success
#print axioms stored
#print axioms member_offset
#print axioms old_fits
#print axioms read_rank
#print axioms index_eq
#print axioms projection_eq
end No.QuadraticOrigin
