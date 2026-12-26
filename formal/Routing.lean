import CompareText
import ChoiceTape

/- A typed derivation with routed reads. Each branch has a natural
   activation bit. An active branch reconstructs quantitative evidence.
   An inactive branch contributes exactly the empty footprint. -/
namespace No.Routing
open Core Record

abbrev Scope := List (Ty × Bool)
def grade (lin : Bool) : Kernel.Grade := if lin then .one else .many
def types (Γ : Scope) := Γ.map Prod.fst
def grades (Γ : Scope) := Γ.map fun b => grade b.2

-- Within each grade use dense indices. The linear index doubles as a
-- resource position. Restore the original index in the combined context.
def members (lin : Bool) : Scope → Ctx
  | [] => []
  | (a,q)::Γ => if q = lin then a :: members lin Γ else members lin Γ

def restore (lin : Bool) : Scope → Nat → Nat
  | [], j => j
  | (_,q)::Γ, j =>
    if q = lin then
      match j with
      | 0 => 0
      | k+1 => restore lin Γ k + 1
    else restore lin Γ j + 1

theorem restore_hit {Γ : Scope} {lin a j} (hit : (members lin Γ)[j]? = some a) :
    (types Γ)[restore lin Γ j]? = some a ∧
      (grades Γ)[restore lin Γ j]? = some (grade lin) ∧
      (lin = true → ((grades Γ).take (restore lin Γ j)).countP Quantitative.linear = j) := by
  induction Γ generalizing j with
  | nil => simp [members] at hit
  | cons b Γ ih =>
    obtain ⟨t,q⟩ := b
    by_cases same : q = lin
    · subst q
      cases j with
      | zero => simpa [members,restore,types,grades] using hit
      | succ j =>
        have h := ih (j:=j) (by simpa [members] using hit)
        unfold grades at h
        simp only [restore,if_true,types,grades,List.map_cons,List.getElem?_cons_succ,
          List.take_succ_cons,List.countP_cons]
        exact ⟨h.1,h.2.1,fun yes => by rw [h.2.2 yes]; simp [grade,yes,Quantitative.linear]⟩
    · have h := ih (j:=j) (by simpa [members,same] using hit)
      unfold grades at h
      simp only [restore,if_neg same,types,grades,List.map_cons,List.getElem?_cons_succ,
        List.take_succ_cons,List.countP_cons]
      exact ⟨h.1,h.2.1,fun yes => by rw [h.2.2 yes]; cases q <;> simp_all [grade,Quantitative.linear]⟩

def available (Γ : Scope) (lin : Bool) (a : Ty) :=
  Permutation.positions (members lin Γ) a

theorem read_hit {Γ a lin j} (bit : j ∈ available Γ lin a) :
    Core.check (types Γ) a (.var (restore lin Γ j)) = true ∧
      UseCount.Cert (Quantitative.flow (grades Γ) a (.var (restore lin Γ j)))
        (if lin then ⟨2^j,1⟩ else ⟨0,0⟩) := by
  rw [available,Permutation.mem_positions] at bit
  obtain ⟨ty,q,slot⟩ := restore_hit bit
  refine ⟨decide_eq_true ty,?_⟩
  cases lin with
  | false => simp [Quantitative.flow,Quantitative.lookup,q,grade]; exact .skip
  | true => simp [Quantitative.flow,Quantitative.lookup,q,grade,slot rfl]; exact .read _

inductive Rule : Scope → Ty → Type where
  | read (lin : Bool) : Rule Γ a
  | lam (q : Bool) : Rule ((a,q)::Γ) b → Rule Γ (.arr a b (grade q))
  | app (q : Bool) : Rule Γ (.arr a b (grade q)) → Rule Γ a → Rule Γ b
  | pair : Rule Γ a → Rule Γ b → Rule Γ (.both a b)
  | fst : Rule Γ (.both a b) → Rule Γ a
  | snd : Rule Γ (.both a b) → Rule Γ b
  | inl : Rule Γ a → Rule Γ (either a b)
  | inr : Rule Γ b → Rule Γ (either a b)
  | cases : Rule Γ (either a b) → Rule Γ (.arr a c) → Rule Γ (.arr b c) → Rule Γ c
  | choice : Rule Γ a → Rule Γ a → Rule Γ a

private def need (Γ : Scope) (a : Ty) (lin : Bool) :=
  if lin then ReadMask.bits (Permutation.mask (available Γ true a)) else 0

-- Take the largest requested width over the whole tree. A disabled
-- alternative still supplies its canonical factor pair.
def Rule.bits : {Γ : Scope} → {a : Ty} → Rule Γ a → Nat
  | Γ,a,.read lin => need Γ a lin
  | _,_,.lam _ t | _,_,.fst t | _,_,.snd t | _,_,.inl t | _,_,.inr t => t.bits
  | _,_,.app _ l r | _,_,.pair l r | _,_,.choice l r => max l.bits r.bits
  | _,_,.cases s l r => max s.bits (max l.bits r.bits)

private def Powered (v : Values) (n : Nat) := 0 < n → ∃ d : Nat, v 2 = 2^d

private theorem fork {v l r} (ok : Powered v (max l r)) : Powered v l ∧ Powered v r :=
  ⟨fun h => ok (Nat.lt_of_lt_of_le h (Nat.le_max_left ..)),
   fun h => ok (Nat.lt_of_lt_of_le h (Nat.le_max_right ..))⟩

-- Each block decodes an assignment and projects an annotated term in
-- the opposite direction. None denotes a disabled branch of a choice.
structure Output where
  cells : List Nat
  w : Nat
  c : Nat

private def Output.sequence (l r : Output) : Output :=
  let w := l.w + r.w
  let c := l.c + r.c
  ⟨w::c::(l.cells ++ r.cells),w,c⟩

private def Output.paired (l r : Output) : Output :=
  ⟨l.cells ++ r.cells,l.w,l.c⟩

structure Block where
  slots : Slots
  gates : List Gate
  w : Nat
  c : Nat
  term : Values → Evidence
  inputs : Option Evidence → Option Output

private def access (Γ : Scope) (a : Ty) (lin : Bool)
    (cells : Option Nat → Option (List Nat)) (e : Option Evidence) : Option Output := do
  let rank ← e.mapM fun t => do
    let .var j := t | failure
    guard (Γ[j]? = some (a,lin))
    return ((Γ.take j).filter fun b => b.2 == lin).length
  let used := lin && rank.isSome
  return ⟨← cells rank,if used then 2^rank.getD 0 else 0,if used then 1 else 0⟩

-- Only linear reads need power-of-two weights. For an unrestricted
-- read the dense ordinal ranges over the same eligible positions and
-- the resource footprint is identically zero.
def read (d : Nat) (Γ : Scope) (a : Ty) (lin : Bool) (on i : Nat) : Block :=
  let positions := available Γ lin a
  if lin then
    let q := ReadMask.lookup (Permutation.mask positions) on i
    ⟨q.slots,q.rows,q.weight,on,fun v => .var (restore true Γ (v q.weight).log2),
      access Γ a true (some ∘ q.inputs d)⟩
  else
    let q := ChoiceTape.lookup positions on i
    ⟨q.slots,q.gates,0,0,fun v => .var (restore false Γ (q.pick v)),access Γ a false q.inputs⟩

private def wrap (b : Block) (make : Evidence → Evidence) (undo : Evidence → Option Evidence) : Block :=
  { b with term := make ∘ b.term, inputs := fun e => do b.inputs (← e.mapM undo) }

private def two (l r : Block) (join : Output → Output → Output)
    (undo : Evidence → Option (Evidence × Evidence)) (e : Option Evidence) : Option Output := do
  let parts ← e.mapM undo
  return join (← l.inputs (parts.map Prod.fst)) (← r.inputs (parts.map Prod.snd))

-- Application sequences two computations. Pair introduction checks
-- both arms against the same footprint. Case elimination uses both
-- operations, first the subject and then the two agreeing handlers.
private def sequence (i : Nat) (l r : Block) (e : Values → Evidence)
    (undo : Evidence → Option (Evidence × Evidence)) : Block :=
  ⟨List.replicate 2 none ++ (l.slots ++ r.slots),
    l.gates ++ r.gates ++ [.add l.w r.w i,.add l.c r.c (i+1)],i,i+1,e,two l r Output.sequence undo⟩

private def paired (l r : Block) : Block :=
  ⟨l.slots ++ r.slots,l.gates ++ r.gates ++ [.eq l.w r.w,.eq l.c r.c],
    l.w,l.c,fun v => .pair (l.term v) (r.term v),
    two l r Output.paired fun | .pair x y => some (x,y) | _ => none⟩

private def unlam : Evidence → Option Evidence
  | .lam t => some t
  | _ => none

private def select (l r : Block) (e : Option Evidence) : Option Output := do
  let first := l.inputs e
  let left ← first <|> l.inputs none
  let right ← r.inputs (if first.isSome then none else e)
  let chosen := if e.isNone then [0,0] else if first.isSome then [1,0] else [0,1]
  let result := left.sequence right
  return { result with cells := chosen ++ result.cells }

-- A choice commits to its first match. Check hidden type annotations
-- here so an incompatible arm cannot preempt a later exact match.
def build (exponent : Nat) {Γ a} (r : Rule Γ a) (on i : Nat) : Block :=
  match r with
  | .read lin => read exponent Γ a lin on i
  | .lam true t =>
    let b := build exponent t on (i+3)
    ⟨List.replicate 3 none ++ b.slots,
      b.gates ++ [.add i i (i+2),.add (i+2) on b.w,.add (i+1) on b.c],
      i,i+1,fun v => .lam (b.term v),fun e => do
        let x ← b.inputs (← e.mapM unlam)
        let w := x.w/2
        let c := x.c-1
        return ⟨w::c::(w+w)::x.cells,w,c⟩⟩
  | .lam false t => wrap (build exponent t on i) .lam unlam
  | .app true (a := d) f x =>
    let l := build exponent f on (i+2)
    let r := build exponent x on (i+2+l.slots.length)
    sequence i l r (fun v => .app .one d (l.term v) (r.term v))
      fun | .app .one a f x => if a = d then some (f,x) else none | _ => none
  | .app false (a := d) f x =>
    let l := build exponent f on i
    let r := build exponent x on (i+l.slots.length)
    ⟨l.slots ++ r.slots,l.gates ++ r.gates ++ [.eq r.w 0,.eq r.c 0],
      l.w,l.c,fun v => .app .many d (l.term v) (r.term v),
      two l r Output.paired fun | .app .many a f x => if a = d then some (f,x) else none | _ => none⟩
  | .pair x y =>
    let l := build exponent x on i
    let r := build exponent y on (i+l.slots.length)
    paired l r
  | .fst (b := d) p =>
    wrap (build exponent p on i) (.fst d) fun | .fst t x => if t = d then some x else none | _ => none
  | .snd (a := d) p =>
    wrap (build exponent p on i) (.snd d) fun | .snd t x => if t = d then some x else none | _ => none
  | .inl x => wrap (build exponent x on i) .inl fun | .inl t => some t | _ => none
  | .inr y => wrap (build exponent y on i) .inr fun | .inr t => some t | _ => none
  | .cases (a:=x) (b:=y) subject left right =>
    let s := build exponent subject on (i+2)
    let l := build exponent left on (i+2+s.slots.length)
    let r := build exponent right on (i+2+s.slots.length+l.slots.length)
    sequence i s (paired l r) (fun v => .cases x y (s.term v) (l.term v) (r.term v))
      fun
      | .cases a b t l r => if a = x ∧ b = y then some (t,.pair l r) else none
      | _ => none
  | .choice x y =>
    let l := build exponent x i (i+4)
    let r := build exponent y (i+1) (i+4+l.slots.length)
    ⟨List.replicate 4 none ++ (l.slots ++ r.slots),
      l.gates ++ r.gates ++ [.add i (i+1) on,.add l.w r.w (i+2),.add l.c r.c (i+3)],
      i+2,i+3,(fun v => if v i = 1 then l.term v else r.term v),select l r⟩

-- Inverting an elimination must match all its annotations as well
-- as its syntax. These checks precede any attempt to fill its children.
section
variable {d on i : Nat} {Γ : Scope} {a b c : Ty} {q : Bool} {out : Output}
  {t u w : Evidence} {x y : Ty}

theorem app_domain {g} {f : Rule Γ (.arr a b (grade q))} {r : Rule Γ a}
    (hit : (build d (.app q f r) on i).inputs (some (.app g x t u)) = some out) :
    g = grade q ∧ x = a := by
  cases q <;> cases g <;>
    simp [build,sequence,two,Option.mapM,grade,Option.bind_eq_some_iff] at hit ⊢
  all_goals exact hit.choose_spec.1.1

theorem projection_sibling {r : Rule Γ (.both a b)} :
    ((build d (.fst r) on i).inputs (some (.fst x t)) = some out → x = b) ∧
    ((build d (.snd r) on i).inputs (some (.snd x t)) = some out → x = a) := by
  constructor <;> intro hit <;> simp [build,wrap,Option.mapM,Option.bind_eq_some_iff] at hit <;>
    exact hit.choose_spec.1.1

theorem cases_types {r : Rule Γ (either a b)} {l : Rule Γ (.arr a c)} {h : Rule Γ (.arr b c)}
    (hit : (build d (.cases r l h) on i).inputs (some (.cases x y t u w)) = some out) :
    x = a ∧ y = b := by
  simp [build,sequence,two,Option.mapM,Option.bind_eq_some_iff] at hit
  exact hit.choose_spec.1.1

#print axioms app_domain
#print axioms projection_sibling
#print axioms cases_types
end

def Fixed (v : Values) (i : Nat) (xs : Slots) : Prop :=
  ∀ j k, xs[j]? = some (some k) → v (i+j) = k

theorem split {v i xs ys} (ok : Fixed v i (xs ++ ys)) :
    Fixed v i xs ∧ Fixed v (i+xs.length) ys := by
  constructor
  · intro j k h
    exact ok j k ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose).trans h)
  · intro j k h
    rw [Nat.add_assoc]
    apply ok
    rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

def Good (Γ : Scope) (a : Ty) (term : Evidence) (w c active : Nat) :=
  (active = 0 → w = 0 ∧ c = 0) ∧
  (active = 1 → Core.check (types Γ) a term = true ∧
    UseCount.Cert (Quantitative.flow (grades Γ) a term) ⟨w,c⟩)

theorem read_ok {d Γ a lin on i} {v : Values} (zero : v 0 = 0) (unit : v 1 = 1)
    (power : Powered v (need Γ a lin)) (fixed : Fixed v i (read d Γ a lin on i).slots)
    (pass : Accept (read d Γ a lin on i).gates v) :
    Good Γ a ((read d Γ a lin on i).term v) (v (read d Γ a lin on i).w)
      (v (read d Γ a lin on i).c) (v on) := by
  cases lin with
  | false =>
    let q := ChoiceTape.lookup (available Γ false a) on i
    have exactRead := ChoiceTape.lookup_exact (row:=available Γ false a) (on:=on) (i:=i)
      (Permutation.positions_nodup _ _) zero unit fixed pass
    refine ⟨fun _ => ⟨zero,zero⟩,fun active => ?_⟩
    have hit : q.pick v ∈ available Γ false a := (exactRead.2 active).1
    simpa [read,q,zero] using read_hit hit
  | true =>
    let q := ReadMask.lookup (Permutation.mask (available Γ true a)) on i
    obtain ⟨off,active⟩ := q.sound unit power fixed pass
    refine ⟨fun h => ⟨off h,h⟩,fun h => ?_⟩
    obtain ⟨j,hz,bit⟩ := active h
    have hit := (Permutation.lookup ..).mp bit
    unfold q at hz
    simpa [read,hz,Nat.log2_two_pow,h] using read_hit hit

theorem compiled {exponent Γ a on i} (r : Rule Γ a) {v : Values}
    (zero : v 0 = 0) (unit : v 1 = 1) (power : Powered v r.bits)
    (fixed : Fixed v i (build exponent r on i).slots)
    (pass : Accept (build exponent r on i).gates v) :
    Good Γ a ((build exponent r on i).term v) (v (build exponent r on i).w) (v (build exponent r on i).c) (v on) := by
  induction r generalizing on i with
  | read => exact read_ok zero unit power fixed pass
  | lam q t ih =>
    cases q <;> simp only [build,wrap,Function.comp_def,independent] at fixed pass ⊢
    · exact ih power fixed pass
    · obtain ⟨body,eqs⟩ := pass
      have child := ih (i:=i+3) power (split fixed).2 body
      simp [Accept,Gate.holds] at eqs
      constructor
      · intro off
        have h := child.1 off
        omega
      · intro active
        obtain ⟨valid,used⟩ := child.2 active
        refine ⟨valid,?_⟩
        apply UseCount.Cert.bind
        dsimp only
        rw [active] at eqs
        rw [eqs.1,eqs.2.1,eqs.2.2]
        exact used
  | app q f x hf hx =>
    obtain ⟨left,right⟩ := fork (l:=f.bits) (r:=x.bits) power
    cases q <;> simp only [build,sequence,independent] at fixed pass ⊢
    · obtain ⟨⟨l,r⟩,eqs⟩ := pass
      have fn := hf left (split fixed).1 l
      have arg := hx right (split fixed).2 r
      simp [Accept,Gate.holds,zero] at eqs
      refine ⟨fn.1,fun active => ?_⟩
      obtain ⟨a,u⟩ := fn.2 active
      obtain ⟨b,w⟩ := arg.2 active
      rw [eqs.1,eqs.2] at w
      exact ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,.seq u (.many w)⟩
    · obtain ⟨⟨l,r⟩,eqs⟩ := pass
      obtain ⟨lf,rf⟩ := split (split fixed).2
      simp only [List.length_replicate] at lf rf
      have fn := hf left lf l
      have arg := hx right rf r
      simp [Accept,Gate.holds] at eqs
      constructor
      · intro off
        have h := fn.1 off
        have k := arg.1 off
        omega
      · intro active
        obtain ⟨a,u⟩ := fn.2 active
        obtain ⟨b,w⟩ := arg.2 active
        rw [← eqs.1,← eqs.2]
        exact ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,.seq u w⟩
  | pair x y hx hy =>
    obtain ⟨left,right⟩ := fork (l:=x.bits) (r:=y.bits) power
    simp only [build,paired,independent] at fixed pass ⊢
    obtain ⟨⟨l,r⟩,eqs⟩ := pass
    have first := hx left (split fixed).1 l
    have second := hy right (split fixed).2 r
    simp [Accept,Gate.holds] at eqs
    refine ⟨first.1,fun active => ?_⟩
    obtain ⟨a,u⟩ := first.2 active
    obtain ⟨b,w⟩ := second.2 active
    rw [← eqs.1,← eqs.2] at w
    exact ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,.alt u w⟩
  | fst p ih | snd p ih | inl p ih | inr p ih =>
    simp only [build,wrap,Function.comp_def] at fixed pass ⊢
    exact ih power fixed pass
  | cases s x y hs hx hy =>
    obtain ⟨sp,hp⟩ := fork (l:=s.bits) (r:=max x.bits y.bits) power
    obtain ⟨xp,yp⟩ := fork hp
    simp only [build,sequence,paired,independent] at fixed pass ⊢
    obtain ⟨⟨scrut,⟨⟨l,r⟩,same⟩⟩,sum⟩ := pass
    obtain ⟨subjectSlots,handlers⟩ := split (split fixed).2
    simp only [List.length_replicate] at subjectSlots handlers
    have subject := hs sp subjectSlots scrut
    have left := hx xp (split handlers).1 l
    have right := hy yp (split handlers).2 r
    simp [Accept,Gate.holds] at same sum
    rw [← sum.1,← sum.2]
    constructor
    · intro off
      have u := subject.1 off
      have w := left.1 off
      omega
    · intro active
      obtain ⟨a,u⟩ := subject.2 active
      obtain ⟨b,v⟩ := left.2 active
      obtain ⟨c,w⟩ := right.2 active
      rw [← same.1,← same.2] at w
      exact ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,c⟩,.seq u (.alt v w)⟩
  | choice x y hx hy =>
    obtain ⟨left,right⟩ := fork (l:=x.bits) (r:=y.bits) power
    simp only [build,independent] at fixed pass ⊢
    obtain ⟨⟨l,r⟩,eqs⟩ := pass
    obtain ⟨lf,rf⟩ := split (split fixed).2
    simp only [List.length_replicate] at lf rf
    have first := hx left lf l
    have second := hy right rf r
    simp [Accept,Gate.holds] at eqs
    rw [← eqs.2.1,← eqs.2.2]
    constructor
    · intro off
      have a := first.1 (by omega)
      have b := second.1 (by omega)
      omega
    · intro active
      by_cases left : v i = 1
      · obtain ⟨u,w⟩ := second.1 (by omega)
        simpa [left,u,w] using first.2 left
      · obtain ⟨u,w⟩ := first.1 (by omega)
        simpa [left,u,w] using second.2 (by omega)

def outer (globals : Ctx) : Scope := globals.map (·,false)

def prefixSlots : Nat → Slots
  | 0 => [some 0,some 1]
  | d+1 => [some 0,some 1,some (2^d)]

def assemble {Γ a} (r : Rule Γ a) (bits : Nat) : Block :=
  build (bits-1) r 1 (prefixSlots bits).length

def Block.plan (b : Block) (source : String) (bits : Nat) : Plan :=
  -- Over naturals, zero total is equivalent to both components being
  -- zero. The sum is a defined output even on a wholly forced path.
  let total := (prefixSlots bits).length + b.slots.length
  ⟨256,prefixSlots bits ++ (b.slots ++ none :: Compare.publicWords source),
    b.gates ++ [.add b.w b.c total,.eq total 0]⟩

private theorem constants {n v} (h : Fixed v 0 (prefixSlots n)) :
    v 0 = 0 ∧ v 1 = 1 ∧ Powered v n := by
  cases n with
  | zero => exact ⟨h 0 _ rfl,h 1 _ rfl,fun bad => by contradiction⟩
  | succ d => exact ⟨h 0 _ rfl,h 1 _ rfl,fun _ => ⟨d,h 2 _ rfl⟩⟩

def Block.project (b : Block) (e : Evidence) : Option (List Nat) := do
  let out ← b.inputs (some e)
  return out.cells ++ [out.w + out.c]

theorem transfer {globals a source inputs xs} (r : Rule (outer globals) a)
    (ready : prepare ((assemble r r.bits).plan source r.bits) inputs = some xs)
    (ok : Record.check ((assemble r r.bits).plan source r.bits) inputs = true) :
    Quantitative.verify globals (List.replicate globals.length .many) a
      ((assemble r r.bits).term (values xs)) [] = some [] := by
  have bind := (prepare_iff.mp ready).1
  obtain ⟨ys,also,_,pass⟩ := check_iff.mp ok
  obtain rfl := also.unique bind
  have all : Fixed (values ys) 0
      (prefixSlots r.bits ++ ((assemble r r.bits).slots ++ none :: Compare.publicWords source)) :=
    fun j k h => by rw [Nat.zero_add]; exact Scalar.constant bind h
  obtain ⟨leading,fixed⟩ := split all
  rw [Nat.zero_add] at fixed
  obtain ⟨zero,unit,power⟩ := constants leading
  simp only [Block.plan,independent,assemble] at pass
  obtain ⟨checked,eqs⟩ := pass
  obtain ⟨typed,used⟩ := (compiled r zero unit power (split fixed).1 checked).2 unit
  simp [Accept,Gate.holds,zero] at eqs
  have closed := Nat.add_eq_zero_iff.mp (eqs.1.trans eqs.2)
  rw [closed.1,closed.2] at used
  have ctx : types (outer globals) = globals := by simp [types,outer,Function.comp_def]
  have qs : grades (outer globals) = List.replicate globals.length .many := by
    simp [grades,outer,Function.comp_def,grade]
    exact List.map_const
  rw [ctx] at typed
  rw [qs] at used
  obtain ⟨rest,run,len⟩ := Footprint.runs (UseCount.sound used) (r:=[]) (fun _ => Nat.zero_le _)
  rw [List.length_eq_zero_iff.mp len] at run
  simp [assemble,Quantitative.verify,typed,List.countP_replicate,Quantitative.linear]
  exact run

#print axioms restore_hit
#print axioms read_ok
#print axioms compiled
#print axioms transfer
end No.Routing
