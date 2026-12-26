import LFRelativeEta
import LFRelativeUsage
import LFRelativeBounds

/- Verify one symbolic LF application against the open goal. A singleton
   port supplies its exact argument to every later domain. Several choices
   may share a suffix when independent, or when a checked erased family
   and its expansion agree at each saturated use. -/
namespace No.LFRelative.Call
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Telescope Ref refs instantiate telescope apps)
open EventText (closeLams)
open Usage (Flow)
open Kernel (Grade)
open Meter (normalize subst reserve)

-- Follow the same successive normalizations as Signature.check under
-- lambdas. The source telescope fixes the grades and number of binders.
private def enter : Telescope → Telescope → Raw → Nat → Option (Telescope × Raw × Nat)
  | [],ls,goal,fuel => some (ls,goal,fuel)
  | (q,_)::bs,ls,goal,fuel => do
    let ⟨(.pi q' a b,n),_⟩ ← normalize goal fuel | failure
    guard (q = q')
    enter bs ((q,a)::ls) b n

def openGoal (s : Source) (fuel : Nat) : Option (Telescope × Raw × Nat) :=
  enter (telescope s.goal).1 [] s.goal fuel

private def operands (rows : Array Entry) (ls : Telescope) (q : Grade) (a : Raw) :
    List Operand → Nat → Option Nat
  | [],fuel => some fuel
  | x::xs,fuel => do
    let (u,left) ← checkOpen rows ls a x.term fuel
    guard (reads q u = some x.reads)
    operands rows ls q a xs left

def Compatible (q : Grade) (body : Raw) (x : Operand) (xs : List Operand) :=
  ∀ y ∈ x::xs, Ref.bound 0 ∈ refs 0 body →
    x.term = y.term ∨ q = .zero ∧ ∃ n, 0 < n ∧ Eta.lexical x.term ∧
      y.term = Eta.expand n x.term ∧ Eta.covered 0 n body

-- An independent row needs no comparison. A dependent pair may share
-- its suffix only if the second term expands the first reference and
-- every use is saturated. Both arms have already passed checkOpen.
def coherent (q : Grade) (body : Raw) (x : Operand) (xs : List Operand) (fuel : Nat) :
    Option {k : Nat // k ≤ fuel ∧ Compatible q body x xs} := do
  if plain : xs = [] ∨ Ref.bound 0 ∉ refs 0 body then
    return ⟨fuel,Nat.le_refl _,by
      intro y mem used
      rw [plain.resolve_right (fun bad => bad used)] at mem
      cases List.mem_singleton.mp mem
      exact .inl rfl⟩
  else
    match xs with
    | [y] =>
      let room ← reserve body fuel
      let paid ← reserve y.term room.val
      let n := Eta.lambdas y.term
      -- A lexical expansion has one head, n variables, n applications
      -- and n lambdas. Reserve construction and exact comparison.
      let cost := 2*(3*n+1)
      if cost ≤ paid.val then
        if fits : q = .zero ∧ 0 < n ∧ Eta.lexical x.term ∧
            y.term = Eta.expand n x.term ∧ Eta.covered 0 n body then
          return ⟨paid.val-cost,by have := room.property; have := paid.property; omega,by
            intro z mem _
            rcases List.mem_cons.mp mem with rfl | last
            · exact .inl rfl
            · cases List.mem_singleton.mp last
              exact .inr ⟨fits.1,n,fits.2⟩⟩
        else failure
      else failure
    | _ => failure

private def spine (rows : Array Entry) (ls : Telescope) (goal : Raw) :
    List (List Operand) → Raw → List Raw → Nat → Option Nat
  | [],ty,args,fuel => do
    let ⟨(out,n),_⟩ ← subst args ty fuel
    let ⟨(left,m),_⟩ ← normalize out n
    let ⟨(right,k),_⟩ ← normalize goal m
    guard (left = right)
    return k
  | (x::xs)::ps,.pi q dom body,args,fuel => do
    let ⟨(a,n),_⟩ ← subst args dom fuel
    let left ← operands rows ls q a (x::xs) n
    let k ← reserve body left
    let next ← coherent q body x xs k.val
    spine rows ls goal ps body (x.term::args) next.val
  | _,_,_,_ => failure

-- Branches of the same source share one immutable declaration table.
def certifyWith (s : Source) (rows : Array Entry) (_ : rows = s.decls.toArray)
    (b : Branch) (fuel : Nat) : Option Nat := do
  let (ls,goal,left) ← openGoal s fuel
  let ty ← (arrayPrefix rows rows.size).globals b.head
  spine rows ls goal b.ports ty [] left

def certify (s : Source) (b : Branch) (fuel : Nat) : Option Nat :=
  certifyWith s s.decls.toArray rfl b fuel

private theorem certify_eq (s : Source) (b : Branch) (fuel : Nat) :
    certify s b fuel = (do
      let (ls,goal,left) ← openGoal s fuel
      let ty ← s.signature.globals b.head
      spine s.decls.toArray ls goal b.ports ty [] left) := by
  simp only [certify,certifyWith,List.size_toArray,Source.array_eq,Source.signature]

#print axioms certify_eq
#print axioms openGoal
#print axioms certify

private def context (s : Source) (ls : Telescope) : Signature :=
  {s.signature with locals := ls}

variable {s : Source} {ls : Telescope} {goal ty : Raw} {fuel left : Nat}

private theorem enter_ok {bs before : Telescope} {initial : Raw}
    (ok : enter bs before initial fuel = some (ls,goal,left)) :
    left ≤ fuel ∧ ∀ {t u}, (context s ls).check goal t = some u →
      (context s before).check initial (closeLams bs.length t) = some (wrap bs u) := by
  induction bs generalizing before initial fuel with
  | nil => cases ok; exact ⟨Nat.le_refl _,fun {_ _} done => done⟩
  | cons b bs ih =>
    obtain ⟨q,d⟩ := b
    rw [enter] at ok
    obtain ⟨⟨⟨prod,n⟩,le,atGoal⟩,norm,more⟩ := Option.bind_eq_some_iff.mp ok
    cases prod <;> try contradiction
    rename_i q' a cod
    simp only [Option.some.injEq] at atGoal
    simp [guard,Option.bind_eq_some_iff] at more
    obtain ⟨rfl,next⟩ := more
    obtain ⟨small,checked⟩ := ih next
    refine ⟨Nat.le_trans small le,?_⟩
    intro t u done
    have inner := checked done
    rw [List.length_cons,closeLams,Signature.check]
    have hit : Eliminators.aliases (context s before).env (context s before).fuel initial =
        .pi q a cod := atGoal
    rw [hit]
    simp only [context] at inner ⊢
    rw [inner]
    rfl

theorem openGoal_le (hit : openGoal s fuel = some (ls,goal,left)) : left ≤ fuel :=
  (enter_ok (s:=s) hit).1

private theorem port_ok {q : Grade} {xs : List Operand} {x : Operand}
    (ok : operands s.decls.toArray ls q ty xs fuel = some left) (mem : x ∈ xs) :
    ∃ u, (context s ls).check ty x.term = some u ∧ reads q u = some x.reads := by
  induction xs generalizing fuel with
  | nil => contradiction
  | cons y ys ih =>
    rw [operands] at ok
    obtain ⟨⟨u,k⟩,hit,rest⟩ := Option.bind_eq_some_iff.mp ok
    simp [guard,Option.bind_eq_some_iff] at rest
    rcases List.mem_cons.mp mem with rfl | later
    · have found := checkOpen_eq hit
      rw [List.size_toArray,s.array_eq] at found
      exact ⟨u,found,rest.1⟩
    · exact ih rest.2 later

theorem Compatible.push {q : Grade} {a b : Raw} {base actual : List Raw}
    {x y : Operand} {xs : List Operand} (ok : Compatible q b x xs)
    (prior : Eta.Related (.pi q a b) base actual) (mem : y ∈ x::xs) :
    Eta.Related b (x.term::base) (y.term::actual) := by
  apply prior.push
  intro used
  rcases ok y mem used with direct|⟨_,n,_,expanded⟩
  · exact .inl direct
  · exact .inr ⟨n,expanded⟩

#print axioms Compatible.push

private abbrev Charge := Grade × Flow × List Nat

private def add (u : Flow) (v : Charge) := Flow.seq u (Quantitative.arg v.1 v.2.1)

private theorem operands_le {rows : Array Entry} {q : Grade} {xs : List Operand}
    (hit : operands rows ls q ty xs fuel = some left) : left ≤ fuel := by
  induction xs generalizing fuel with
  | nil => cases hit; exact Nat.le_refl _
  | cons x xs ih =>
    rw [operands] at hit
    obtain ⟨⟨u,k⟩,read,rest⟩ := Option.bind_eq_some_iff.mp hit
    simp [guard,Option.bind_eq_some_iff] at rest
    exact Nat.le_trans (ih rest.2) (Nat.le_of_lt (checkOpen_less read))

private theorem spine_le {rows : Array Entry} {ps : List (List Operand)} {args : List Raw}
    (hit : spine rows ls goal ps ty args fuel = some left) : left ≤ fuel := by
  induction ps generalizing fuel ty args with
  | nil =>
    rw [spine] at hit
    obtain ⟨⟨⟨_,m⟩,a,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨⟨_,n⟩,b,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨⟨⟨_,k⟩,c,_⟩,_,final⟩ := Option.bind_eq_some_iff.mp next
    simp [guard,Option.bind_eq_some_iff] at final
    exact Nat.le_trans (Nat.le_of_eq final.2.symm) (Nat.le_trans c (Nat.le_trans b a))
  | cons row ps ih =>
    cases row <;> cases ty <;> try contradiction
    rw [spine] at hit
    obtain ⟨⟨⟨_,m⟩,a,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨n,checked,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨k,_,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨j,_,tail⟩ := Option.bind_eq_some_iff.mp next
    exact Nat.le_trans (ih tail) (Nat.le_trans j.property.1 (Nat.le_trans (Nat.le_of_lt k.property)
      (Nat.le_trans (operands_le checked) a)))

theorem certify_le {b : Branch} (hit : certify s b fuel = some left) : left ≤ fuel := by
  obtain ⟨⟨_,_,_⟩,opened,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp more
  exact Nat.le_trans (spine_le body) (openGoal_le opened)

#print axioms openGoal_le
#print axioms certify_le

private theorem spine_ok {ps : List (List Operand)} {js : List Nat} {xs : List Operand}
    {base actual : List Raw} (u : Flow)
    (ok : spine s.decls.toArray ls goal ps ty base fuel = some left)
    (chosen : Select.selected ps js = some xs) (eq : Eta.Related ty base actual) :
    let σ := context s ls
    ∃ vs : List Charge, (∀ v ∈ vs, reads v.1 v.2.1 = some v.2.2) ∧
      vs.map (fun v => v.2.2) = xs.map Operand.reads ∧
      (σ.consume ⟨ty,actual,u⟩ (xs.map Operand.term)).bind (σ.fit goal) =
        some (vs.foldl add u) := by
  intro σ
  induction ps generalizing ty js xs u base actual fuel with
  | nil =>
    cases js <;> cases chosen
    rw [spine] at ok
    obtain ⟨⟨⟨a,m⟩,_,inferred⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨⟨b,n⟩,_,fromTy⟩,_,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨⟨⟨c,l⟩,_,fromGoal⟩,_,endCheck⟩ := Option.bind_eq_some_iff.mp next
    simp [guard,Option.bind_eq_some_iff] at endCheck
    have equal : σ.agrees (instantiate actual 0 ty) goal := by
      change Eliminators.aliases primitive 1 (instantiate actual 0 ty) =
        Eliminators.aliases primitive 1 goal
      rw [← eq.aliases,Option.some.inj inferred,Option.some.inj fromTy,
        Option.some.inj fromGoal]
      exact endCheck.1
    exact ⟨[],by simp,rfl,by simp [Signature.consume_nil,Signature.fit,Eliminators.Spine.ty,equal]⟩
  | cons row ps ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [Select.selected,Option.bind_eq_some_iff] at chosen
      obtain ⟨y,idx,ys,tail,rfl⟩ := chosen
      cases row with
      | nil => simp at idx
      | cons x more =>
        cases ty <;> try contradiction
        rename_i q a b
        rw [spine] at ok
        obtain ⟨⟨⟨arg,m⟩,_,insert⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨n,checked,next⟩ := Option.bind_eq_some_iff.mp next
        obtain ⟨k,_,next⟩ := Option.bind_eq_some_iff.mp next
        obtain ⟨j,_,more⟩ := Option.bind_eq_some_iff.mp next
        have mem := List.mem_of_getElem? idx
        obtain ⟨flow,tested,paid⟩ := port_ok checked mem
        have same : σ.agrees arg (instantiate actual 0 a) := by
          rw [← show instantiate base 0 a = arg from Option.some.inj insert]
          exact eq.domain.aliases
        obtain ⟨vs,valid,record,accepted⟩ :=
          ih (.seq u (Quantitative.arg q flow)) more tail (j.property.2.push eq mem)
        refine ⟨(q,flow,y.reads)::vs,List.forall_mem_cons.mpr ⟨paid,valid⟩,
          by simp [record],?_⟩
        rw [List.map_cons,Signature.consume_cons,Signature.convert tested same,Option.bind_some]
        exact accepted

variable {b : Branch} {js : List Nat} {xs : List Operand}

-- Exact coverage is necessary and sufficient for the linear check on
-- this particular choice. The lexical term and the grades used here
-- are those of the actual call, including any erased motive argument.
theorem accounting (hit : certify s b fuel = some left)
    (picked : Select.selected b.ports js = some xs) :
    ∃ u, s.signature.check s.goal (closeLams s.arity (apps (.atom b.head) (xs.map Operand.term))) =
      some u ∧ (Usage.run u [] = some [] ↔
        (xs.map Operand.reads).flatten.Perm (List.range s.linear)) := by
  rw [certify_eq] at hit
  obtain ⟨⟨ls,goal,n⟩,opened,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ty,decl,body⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨vs,checked,same,accepted⟩ := spine_ok .skip body picked
    (actual:=[]) (fun _ _ => .inl rfl)
  have done : (context s ls).check goal (apps (.atom b.head) (xs.map Operand.term)) =
      some (vs.foldl add .skip) := by
    rw [Signature.check_apps (s := context s ls) decl]
    exact accepted
  refine ⟨_,(enter_ok (s:=s) opened).2 done,?_⟩
  rw [← same,← List.flatMap_def]
  exact run_iff (telescope s.goal).1 vs checked

theorem sound (hit : certify s b fuel = some left)
    (picked : Select.selected b.ports js = some xs)
    (order : (xs.map Operand.reads).flatten.Perm (List.range s.linear)) :
    ∃ u, s.signature.check s.goal (closeLams s.arity (apps (.atom b.head) (xs.map Operand.term))) =
      some u ∧ Usage.run u [] = some [] := by
  obtain ⟨u,typed,usage⟩ := accounting hit picked
  exact ⟨u,typed,usage.mpr order⟩

#print axioms accounting
#print axioms sound
end No.LFRelative.Call
