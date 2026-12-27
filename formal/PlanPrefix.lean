import PlanOrbit
import PermutationDigits
import SourceGraph
import CaseConversion
import IndexEvents

/- A complete indexed family has two independent groups of coordinates:
   branch ordinals and the ordered lexical permutation. A proper prefix
   can compete with that entire family without any dormant operands. -/
namespace No.PlanTree
set_option autoImplicit false
open Index
open ChoiceTape (Within)

def introCount : Proof → Nat
  | .intro _ t | .lam _ t | .introTy t | .introMotive t => introCount t + 1
  | _ => 0

-- The depth counts only the mandatory outer introductions. A leaf
-- can choose any syntax allowed by the original route.
structure Packed (s : Scope) (a : Ty) where
  depth : Nat
  bases : List Nat
  fill : List Nat → Proof
  read : Proof → Option (List Nat)
  valid : ∀ {ds}, Within bases ds →
    Complete s a (fill ds) ∧ read (fill ds) = some ds ∧ depth ≤ introCount (fill ds)

namespace Packed
open Permutation.Digits (rank unrank ranked unranked)
variable {s inner : Scope} {a b : Ty} {e : Proof}

def Member (r : Packed s a) (e : Proof) := ∃ ds, Within r.bases ds ∧ r.fill ds = e

def leaf (r : Route s a) (ok : s.supply.Perm r.demand) : Packed s a :=
  ⟨0,r.bases ++ Permutation.Digits.bases r.demand,
    fun ds => r.fill (unrank s.supply r.demand (ds.drop r.bases.length)) (ds.take r.bases.length),
    fun e => do
      let (js,es) ← r.positions e
      return es ++ rank s.supply r.demand js,by
    intro ds fit
    obtain ⟨es,rest,rfl,picks,more⟩ := Within.append_iff.mp fit
    simp only [← picks.length_eq,List.take_left,List.drop_left]
    obtain ⟨order,back⟩ := unranked ok more
    obtain ⟨use,read⟩ := r.filled order.1 (order.2.symm.nodup List.nodup_range) picks
    unfold Permutation.powerSum at use
    rw [Permutation.weight order,order.2.length_eq,List.length_range,s.supply_length] at use
    exact ⟨use,by simp [read,back],Nat.zero_le _⟩⟩

theorem leaf_iff {r : Route s a} {ok} : (leaf r ok).Member e ↔ r.Represents e := by
  constructor
  · rintro ⟨ds,fit,rfl⟩
    obtain ⟨es,rest,rfl,picks,more⟩ := Within.append_iff.mp fit
    exact ⟨_,_,(unranked ok more).1,picks,by simp [leaf,← picks.length_eq]⟩
  · rintro ⟨js,es,order,picks,rfl⟩
    obtain ⟨within,back⟩ := ranked order
    exact ⟨_,picks.append within,by simp [leaf,← picks.length_eq,back]⟩

def bind (r : Packed inner b) (wrap : Proof → Proof) (unwrap : Proof → Option Proof)
    (back : ∀ x, unwrap (wrap x) = some x)
    (deeper : ∀ x, introCount (wrap x) = introCount x + 1)
    (close : ∀ {x}, Complete inner b x → Complete s a (wrap x)) : Packed s a :=
  ⟨r.depth+1,r.bases,fun ds => wrap (r.fill ds),fun e => (unwrap e).bind r.read,by
    intro ds fit
    obtain ⟨valid,read,depth⟩ := r.valid fit
    exact ⟨close valid,by simp [back,read],by rw [deeper]; omega⟩⟩

theorem bind_iff {r : Packed inner b} {wrap unwrap back deeper close} :
    (bind (s:=s) (a:=a) r wrap unwrap back deeper close).Member e ↔
      ∃ x, r.Member x ∧ wrap x = e := by
  constructor
  · rintro ⟨ds,hit,rfl⟩; exact ⟨_,⟨ds,hit,rfl⟩,rfl⟩
  · rintro ⟨_,⟨ds,hit,rfl⟩,rfl⟩; exact ⟨ds,hit,rfl⟩

def pair (l : Packed s a) (r : Packed s b) : Packed s (.both a b) :=
  ⟨0,l.bases ++ r.bases,
    fun ds => .pair (l.fill (ds.take l.bases.length)) (r.fill (ds.drop l.bases.length)),
    fun e => do
      let .pair x y := e | failure
      return (← l.read x) ++ (← r.read y),by
      intro ds fit
      obtain ⟨u,v,rfl,first,second⟩ := Within.append_iff.mp fit
      obtain ⟨x,hx,_⟩ := l.valid first
      obtain ⟨y,hy,_⟩ := r.valid second
      simp only [← first.length_eq,List.take_left,List.drop_left]
      exact ⟨closePair x y,by simp [hx,hy],Nat.zero_le _⟩⟩

theorem pair_iff {l : Packed s a} {r : Packed s b} :
    (pair l r).Member e ↔ ∃ x y, l.Member x ∧ r.Member y ∧ .pair x y = e := by
  constructor
  · rintro ⟨ds,fit,rfl⟩
    obtain ⟨u,v,rfl,h,k⟩ := Within.append_iff.mp fit
    exact ⟨_,_,⟨u,h,rfl⟩,⟨v,k,rfl⟩,by simp [pair,← h.length_eq]⟩
  · rintro ⟨_,_,⟨u,h,rfl⟩,⟨v,k,rfl⟩,rfl⟩
    exact ⟨_,h.append k,by simp [pair,← h.length_eq]⟩

#print axioms leaf_iff
#print axioms bind_iff
#print axioms pair_iff
end Packed

namespace Prefix
open EventText (Header sourceGraph closeLams objectKey)
open Eliminators (apps)

-- These are the actual application and lambda nodes of a forwarding
-- prefix. Never expand a caller while opening its graph.
def raw (id depth : Nat) := closeLams depth (apps (.atom (objectKey id)) (Eliminators.variables depth 0))

def annotation (h : Header) (Γ : List Ty) (goal : Ty) (id depth : Nat) : Option Proof := do
  let g ← sourceGraph h (raw id depth)
  let e ← IndexEvents.program ⟨g,Γ,goal⟩
  return e.term

private theorem complete {Γ a t} (n : Nat) (ok : verify Γ a t = true) :
    Complete (outer Γ n) a t := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  have run := ok.2
  have used := (Footprint.exhausts 0 _).mp run
  have supports : ∀ {f w}, Footprint.Uses f w → UseCount.Supported f := by
    intro f w valid
    induction valid <;> simp_all [UseCount.Supported]
  exact ⟨ok.1.1.2,ok.1.2,(UseCount.run_iff (supports used)).mpr run⟩

variable {goal : Ty} {n : Nat} {e : Proof}

structure Table (s : Scope) (goal : Ty) (n : Nat) where
  terms : List Proof
  unique : terms.Nodup
  ok : ∀ e ∈ terms, Complete s goal e ∧ introCount e < n

-- Enumerate only direct, ordinary declarations with the complete
-- required type. The depth bound on k lambdas and k applications
-- is 2*k+1, including the variable head.
def matching (Γ : List Ty) (a : Ty) :=
  Γ.zipIdx.filterMap fun v => if v.1 = a then some v.2 else none

def checked (h : Header) (Γ : List Ty) (a : Ty) (n i j : Nat) : Option Proof := do
  let t ← annotation h Γ a i j
  guard (introCount t < n && verify (Γ.map normal) (normal a) t)
  return t

def options (h : Header) (Γ : List Ty) (a : Ty) (n : Nat) :=
  (matching (Γ.map normal) (normal a)).flatMap fun i =>
    (List.range (min n 128)).filterMap (checked h Γ a n i)

theorem options_iff {h Γ a} :
    e ∈ options h Γ a n ↔
      ∃ i ∈ matching (Γ.map normal) (normal a), ∃ j < min n 128,
        annotation h Γ a i j = some e ∧ introCount e < n ∧
          verify (Γ.map normal) (normal a) e := by
  simp [options,List.mem_flatMap,List.mem_filterMap,checked,guard,Option.bind_eq_some_iff]

private theorem valid {h Γ a} (hit : e ∈ options h Γ a n) :
    Complete (outer (Γ.map normal) h.objects.length) (normal a) e ∧ introCount e < n := by
  obtain ⟨_,_,_,_,_,bound,typed⟩ := options_iff.mp hit
  exact ⟨complete _ typed,bound⟩

-- Reserve the expanded signature and operand stack at each prefix
-- position plus structural duplicate checks. Limit total work to the
-- product of the existing graph occurrence and depth bounds.
def collect (h : Header) (Γ : List Ty) (a : Ty) (n : Nat) :
    Option (Table (outer (Γ.map normal) h.objects.length) (normal a) n) := do
  guard (h.data.isEmpty && n > 0)
  let ids := matching (Γ.map normal) (normal a)
  let count := ids.length * min n 128
  guard (count > 0)
  let weight := Γ.foldl (fun total t => total + 1 + (dimensions t).1)
    (h.atoms.length + h.families.length + 1 + (dimensions a).1)
  guard (count * ((1 + min n 128) * weight + count * (1 + min n 128 + (dimensions a).1))
    ≤ 32768 * 256)
  let xs := ids.flatMap fun i => (List.range (min n 128)).filterMap (checked h Γ a n i)
  guard (!xs.isEmpty)
  if distinct : xs.Nodup then return ⟨xs,distinct,fun _ hit => valid hit⟩
  failure

theorem collected {h Γ a} {t : Table (outer (Γ.map normal) h.objects.length) (normal a) n}
    (hit : collect h Γ a n = some t) : t.terms = options h Γ a n := by
  simp [collect,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,hit⟩ := hit
  split at hit <;> cases hit
  rfl

#print axioms options_iff
#print axioms collected

def shorter (n : Nat) (e : Proof) := decide (introCount e < n)

abbrev Branch (s : Scope) (a : Ty) (n : Nat) := Tagged s (Result s a) (shorter n)

variable {Γ : List Ty} {k : Nat}

def original (b : Packed (outer Γ k) goal) : Branch (outer Γ k) goal b.depth :=
  ⟨⟨[],b.bases,fun _ ds => b.fill ds,fun e => do return ([],← b.read e),by
      intro js ds m _ fit
      cases m
      obtain ⟨valid,back,_⟩ := b.valid fit
      exact ⟨valid,by simp [back]⟩⟩,
    [false],by
      intro js ds _ _ fit
      simpa [shorter] using (b.valid fit).2.2⟩

def forwarded (xs : Table (outer Γ k) goal n) : Branch (outer Γ k) goal n :=
  ⟨⟨[],[xs.terms.length],
      fun _ ds => xs.terms[ds.headD 0]?.getD (.localVar 0),
      fun e => do return ([],[← xs.terms.idxOf? e]),by
        intro js ds m _ fit
        cases m
        cases fit with
        | @cons j _ _ tail lt more =>
          cases more
          have atJ := List.getElem?_eq_getElem lt
          simp only [List.headD_cons,atJ,Option.getD_some]
          exact ⟨(xs.ok _ (List.getElem_mem lt)).1,by simp [ChoiceTape.rank xs.unique atJ]⟩⟩,
    [true],by
      intro js ds _ _ fit
      cases fit with
      | @cons j _ _ tail lt more =>
        cases more
        simpa [shorter,List.getElem?_eq_getElem lt] using (xs.ok _ (List.getElem_mem lt)).2⟩

theorem original_iff (b : Packed (outer Γ k) goal) :
    (original b).Represents e ↔ b.Member e := by
  constructor
  · rintro ⟨js,ds,_,fit,rfl⟩; exact ⟨ds,fit,rfl⟩
  · rintro ⟨ds,fit,rfl⟩
    exact ⟨[],ds,⟨.nil,by simp [outer]⟩,fit,rfl⟩

theorem forwarded_iff (xs : Table (outer Γ k) goal n) :
    (forwarded xs).Represents e ↔ e ∈ xs.terms := by
  constructor
  · rintro ⟨js,ds,_,fit,rfl⟩
    cases fit with
    | @cons j _ _ tail lt more =>
      cases more
      simp [forwarded,List.getElem?_eq_getElem lt]
  · intro h
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp h
    exact ⟨[],[j],⟨.nil,by simp [outer]⟩,.cons (List.getElem?_eq_some_iff.mp hit).choose .nil,
      by simp [forwarded,hit]⟩

theorem union_iff {b : Packed (outer Γ k) goal} {xs : Table (outer Γ k) goal b.depth}
    {u : Branch (outer Γ k) goal b.depth} (ok : (original b).union (forwarded xs) = some u) :
    u.Represents e ↔ b.Member e ∨ e ∈ xs.terms := by
  rw [Tagged.choice_iff ok,original_iff,forwarded_iff]

#print axioms union_iff
end Prefix
end No.PlanTree
