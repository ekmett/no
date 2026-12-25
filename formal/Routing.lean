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

structure Block where
  slots : Slots
  gates : List Gate
  w : Nat
  c : Nat
  term : Values → Evidence

-- Only linear reads need power-of-two weights. For an unrestricted
-- read the dense ordinal ranges over the same eligible positions and
-- the resource footprint is identically zero.
structure Access where
  block : Block
  inputs : Option Nat → Option (List Nat)

def selection (Γ : Scope) (a : Ty) (lin : Bool) (on i : Nat) : Access :=
  let positions := available Γ lin a
  if lin then
    let q := ReadMask.lookup (Permutation.mask positions) on i
    ⟨⟨q.slots,q.rows,q.weight,on,fun v => .var (restore true Γ (v q.weight).log2)⟩,
      fun j => some (q.inputs j)⟩
  else
    let q := ChoiceTape.lookup positions on i
    ⟨⟨q.slots,q.gates,0,0,fun v => .var (restore false Γ (q.pick v))⟩,q.inputs⟩

def read (Γ : Scope) (a : Ty) (lin : Bool) (on i : Nat) :=
  (selection Γ a lin on i).block

-- Application sequences two computations. Pair introduction checks
-- both arms against the same footprint. Case elimination uses both
-- operations, first the subject and then the two agreeing handlers.
private def sequence (i : Nat) (l r : Block) (e : Values → Evidence) : Block :=
  ⟨List.replicate 2 none ++ (l.slots ++ r.slots),
    l.gates ++ r.gates ++ [.add l.w r.w i,.add l.c r.c (i+1)],i,i+1,e⟩

private def paired (l r : Block) : Block :=
  ⟨l.slots ++ r.slots,l.gates ++ r.gates ++ [.eq l.w r.w,.eq l.c r.c],
    l.w,l.c,fun v => .pair (l.term v) (r.term v)⟩

def build {Γ a} (r : Rule Γ a) (on i : Nat) : Block :=
  match r with
  | .read lin => read Γ a lin on i
  | .lam true t =>
    let b := build t on (i+3)
    ⟨List.replicate 3 none ++ b.slots,
      b.gates ++ [.add i i (i+2),.add (i+2) on b.w,.add (i+1) on b.c],
      i,i+1,fun v => .lam (b.term v)⟩
  | .lam false t =>
    let b := build t on i
    { b with term := fun v => .lam (b.term v) }
  | .app true (a := d) f x =>
    let l := build f on (i+2)
    let r := build x on (i+2+l.slots.length)
    sequence i l r fun v => .app .one d (l.term v) (r.term v)
  | .app false (a := d) f x =>
    let l := build f on i
    let r := build x on (i+l.slots.length)
    ⟨l.slots ++ r.slots,l.gates ++ r.gates ++ [.eq r.w 0,.eq r.c 0],
      l.w,l.c,fun v => .app .many d (l.term v) (r.term v)⟩
  | .pair x y =>
    let l := build x on i
    let r := build y on (i+l.slots.length)
    paired l r
  | .fst (b := d) p =>
    let b := build p on i
    { b with term := fun v => .fst d (b.term v) }
  | .snd (a := d) p =>
    let b := build p on i
    { b with term := fun v => .snd d (b.term v) }
  | .inl x =>
    let b := build x on i
    { b with term := fun v => .inl (b.term v) }
  | .inr y =>
    let b := build y on i
    { b with term := fun v => .inr (b.term v) }
  | .cases (a:=x) (b:=y) subject left right =>
    let s := build subject on (i+2)
    let l := build left on (i+2+s.slots.length)
    let r := build right on (i+2+s.slots.length+l.slots.length)
    sequence i s (paired l r) fun v => .cases x y (s.term v) (l.term v) (r.term v)
  | .choice x y =>
    let l := build x i (i+4)
    let r := build y (i+1) (i+4+l.slots.length)
    ⟨List.replicate 4 none ++ (l.slots ++ r.slots),
      l.gates ++ r.gates ++ [.add i (i+1) on,.add l.w r.w (i+2),.add l.c r.c (i+3)],
      i+2,i+3,fun v => if v i = 1 then l.term v else r.term v⟩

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

theorem read_ok {Γ a lin on i} {v : Values} (zero : v 0 = 0) (unit : v 1 = 1)
    (power : v 2 = 2^255) (fixed : Fixed v i (read Γ a lin on i).slots)
    (pass : Accept (read Γ a lin on i).gates v) :
    Good Γ a ((read Γ a lin on i).term v) (v (read Γ a lin on i).w)
      (v (read Γ a lin on i).c) (v on) := by
  cases lin with
  | false =>
    let q := ChoiceTape.lookup (available Γ false a) on i
    have exactRead := ChoiceTape.lookup_exact (row:=available Γ false a) (on:=on) (i:=i)
      (Permutation.positions_nodup _ _) zero unit fixed pass
    refine ⟨fun _ => ⟨zero,zero⟩,fun active => ?_⟩
    have hit : q.pick v ∈ available Γ false a := (exactRead.2 active).1
    simpa [read,selection,q,zero] using read_hit hit
  | true =>
    let q := ReadMask.lookup (Permutation.mask (available Γ true a)) on i
    obtain ⟨off,active⟩ := q.sound unit power fixed pass
    refine ⟨fun h => ⟨off h,h⟩,fun h => ?_⟩
    obtain ⟨j,hz,bit⟩ := active h
    have hit := (Permutation.lookup ..).mp bit
    unfold q at hz
    simpa [read,selection,hz,Nat.log2_two_pow,h] using read_hit hit

theorem compiled {Γ a on i} (r : Rule Γ a) {v : Values}
    (zero : v 0 = 0) (unit : v 1 = 1) (power : v 2 = 2^255)
    (fixed : Fixed v i (build r on i).slots)
    (pass : Accept (build r on i).gates v) :
    Good Γ a ((build r on i).term v) (v (build r on i).w) (v (build r on i).c) (v on) := by
  induction r generalizing on i with
  | read => exact read_ok zero unit power fixed pass
  | lam q t ih =>
    cases q <;> simp only [build,independent] at fixed pass ⊢
    · exact ih fixed pass
    · obtain ⟨body,eqs⟩ := pass
      have child := ih (i:=i+3) (split fixed).2 body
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
    cases q <;> simp only [build,sequence,independent] at fixed pass ⊢
    · obtain ⟨⟨l,r⟩,eqs⟩ := pass
      have fn := hf (split fixed).1 l
      have arg := hx (split fixed).2 r
      simp [Accept,Gate.holds,zero] at eqs
      refine ⟨fn.1,fun active => ?_⟩
      obtain ⟨a,u⟩ := fn.2 active
      obtain ⟨b,w⟩ := arg.2 active
      rw [eqs.1,eqs.2] at w
      exact ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,.seq u (.many w)⟩
    · obtain ⟨⟨l,r⟩,eqs⟩ := pass
      obtain ⟨lf,rf⟩ := split (split fixed).2
      simp only [List.length_replicate] at lf rf
      have fn := hf lf l
      have arg := hx rf r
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
    simp only [build,paired,independent] at fixed pass ⊢
    obtain ⟨⟨l,r⟩,eqs⟩ := pass
    have first := hx (split fixed).1 l
    have second := hy (split fixed).2 r
    simp [Accept,Gate.holds] at eqs
    refine ⟨first.1,fun active => ?_⟩
    obtain ⟨a,u⟩ := first.2 active
    obtain ⟨b,w⟩ := second.2 active
    rw [← eqs.1,← eqs.2] at w
    exact ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,.alt u w⟩
  | fst p ih | snd p ih | inl p ih | inr p ih =>
    simp only [build] at fixed pass ⊢
    exact ih fixed pass
  | cases s x y hs hx hy =>
    simp only [build,sequence,paired,independent] at fixed pass ⊢
    obtain ⟨⟨scrut,⟨⟨l,r⟩,same⟩⟩,sum⟩ := pass
    obtain ⟨subjectSlots,handlers⟩ := split (split fixed).2
    simp only [List.length_replicate] at subjectSlots handlers
    have subject := hs subjectSlots scrut
    have left := hx (split handlers).1 l
    have right := hy (split handlers).2 r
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
    simp only [build,independent] at fixed pass ⊢
    obtain ⟨⟨l,r⟩,eqs⟩ := pass
    obtain ⟨lf,rf⟩ := split (split fixed).2
    simp only [List.length_replicate] at lf rf
    have first := hx lf l
    have second := hy rf r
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

def plan (source : String) {Γ a} (r : Rule Γ a) : Plan :=
  let b := build r 1 3
  -- Over naturals, zero total is equivalent to both components being
  -- zero. The sum is a defined output even on a wholly forced path.
  let total := 3+b.slots.length
  ⟨256,some 0 :: some 1 :: some (2^255) :: (b.slots ++ none :: Compare.publicWords source),
    b.gates ++ [.add b.w b.c total,.eq total 0]⟩

def term {Γ a} (r : Rule Γ a) (v : Values) := (build r 1 3).term v

theorem transfer {globals a source inputs xs} (r : Rule (outer globals) a)
    (ready : prepare (plan source r) inputs = some xs)
    (ok : Record.check (plan source r) inputs = true) :
    Quantitative.verify globals (List.replicate globals.length .many) a
      (term r (values xs)) [] = some [] := by
  have bind := (prepare_iff.mp ready).1
  obtain ⟨ys,also,_,pass⟩ := check_iff.mp ok
  obtain rfl := also.unique bind
  have zero : values ys 0 = 0 := Scalar.constant bind rfl
  have unit : values ys 1 = 1 := Scalar.constant bind rfl
  have power : values ys 2 = 2^255 := Scalar.constant bind rfl
  have fixed : Fixed (values ys) 3 ((build r 1 3).slots ++ none :: Compare.publicWords source) := by
    intro j k h
    rw [Nat.add_comm]
    exact Scalar.constant bind h
  simp only [plan,independent] at pass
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
  simp [term,Quantitative.verify,typed,List.countP_replicate,Quantitative.linear]
  exact run

#print axioms restore_hit
#print axioms read_ok
#print axioms compiled
#print axioms transfer
end No.Routing
