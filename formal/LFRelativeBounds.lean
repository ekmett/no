import LFRelativeSubst

/- A prefix supplies constant-time global type and body lookups. Replay
   applications with the kernel's unconsumed product and mixed binder
   stack. Check argument and result substitutions before making copies. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Spine Telescope)
open Usage (Flow)
open Meter (Paid reserve normalizeAt)

namespace Meter

private def context (σ : Signature) (locals : Telescope) : Signature :=
  {σ with locals, fuel := 1}

-- Distinguish a completed negative judgement from a resource failure.
-- Both positive and negative answers retain exactly the remaining fuel.
private abbrev Trial {α : Type} (fuel : Nat) (expected : Option α) :=
  Option {z : Option α × Nat // z.2 ≤ fuel ∧ expected = z.1}

@[inline] private def product : Raw → Option (Kernel.Grade × Raw × Raw)
  | .pi q a b => some (q,a,b)
  | _ => none

private theorem push (head : Spine) (x : Raw) (test : Raw → Option Flow) :
    Signature.push head x test = do
      let (q,a,b) ← product head.rest
      let u ← test (Eliminators.instantiate head.args 0 a)
      return (⟨b,x::head.args,.seq head.flow (Quantitative.arg q u)⟩ : Spine) := by
  unfold Signature.push
  cases head.rest <;> rfl

private theorem lambda (s : Signature) (goal body : Raw) (expand : Bool) :
    s.check goal (.lam body) expand = do
      let (q,a,b) ← product (Eliminators.aliases s.env s.fuel goal)
      let u ← Signature.check {s with locals := (q,a)::s.locals} b body expand
      return Quantitative.scope q u := by
  rw [Signature.check]
  cases Eliminators.aliases s.env s.fuel goal <;> rfl

private def fits (σ : Signature) (locals : Telescope) (goal : Raw)
    (t : Spine) (fuel : Nat) : Trial fuel ((context σ locals).fit goal t) := do
  let ⟨(ty,n),a,typed⟩ ← subst t.args t.rest fuel
  let ⟨(left,m),b,fromTy⟩ ← normalizeAt σ.env ty n
  let ⟨(right,l),c,fromGoal⟩ ← normalizeAt σ.env goal m
  let answer := if left = right then some t.flow else none
  return ⟨(answer,l),Nat.le_trans c (Nat.le_trans b a),by
    simp only [Signature.fit,Signature.agrees,Spine.ty,context,Option.some.inj typed,
      Option.some.inj fromTy,Option.some.inj fromGoal]
    rfl⟩

private def body : Raw → Option Raw
  | .lam b => some b
  | _ => none

-- A prepaid spine walk only rebuilds the application prefix. Before
-- contracting the head redex, charge the entire substituted body.
-- An atom merely retrieves a body by reference. The next reveal round
-- reserves the result before exposing another head, even at zero rounds.
private def step (g : Signature) (ls : Telescope) :
    (t : Raw) → (fuel : Nat) → Trial fuel ((context g ls).headStep t)
  | .app f x,fuel => do
    match h : body f with
    | some b =>
      let ⟨(t,n),a,eq⟩ ← subst [x] b fuel
      return ⟨(some t,n),a,by
        cases f <;> simp [body] at h
        subst b
        exact eq⟩
    | none =>
      let ⟨(t,n),a,eq⟩ ← step g ls f fuel
      return ⟨(t.map (fun y => .app y x),n),a,by
        dsimp only at eq
        rw [← eq]
        cases f <;> first | rfl | contradiction⟩
  | t,fuel => some ⟨((context g ls).headStep t,fuel),Nat.le_refl _,rfl⟩

-- Carry the original answer and allowance through a tail call. Each
-- round checks the entire rebuilt spine before attempting another step.
private def reveal (g : Signature) (ls : Telescope) (start : Raw) (initial : Nat) :
    (rounds : Nat) → (t : Raw) → (fuel : Nat) → fuel ≤ initial →
    (context g ls).revealed start = (context g ls).reveal rounds t →
    Paid initial (some ((context g ls).revealed start))
  | 0,t,fuel,le,eq => do
    let ⟨n,paid⟩ ← reserve t fuel
    return ⟨(t,n),Nat.le_trans (Nat.le_of_lt paid) le,by rw [eq,Signature.reveal]⟩
  | rounds+1,t,fuel,le,eq => do
    let ⟨n,paid⟩ ← reserve t fuel
    let ⟨(out,m),a,hit⟩ ← step g ls t n
    have bound := Nat.le_trans a (Nat.le_trans (Nat.le_of_lt paid) le)
    match out with
    | none => return ⟨(t,m),bound,by rw [eq,Signature.reveal,hit]⟩
    | some u => reveal g ls start initial rounds u m bound (by rw [eq,Signature.reveal,hit])

-- Keep syntactic products delayed. Only a blocked application can spend
-- fuel on substituting the full result, then on exposing its aliases.
private def view (g : Signature) (ls : Telescope) (expand : Bool) (p : Spine)
    (fuel : Nat) : Paid fuel (some ((context g ls).view expand p)) := do
  if e : expand then
    match h : product p.rest with
    | some _ => return ⟨(p,fuel),Nat.le_refl _,by
        simp only [Signature.view,e,if_true]
        cases hit : p.rest <;> simp [hit,product] at h ⊢⟩
    | none =>
      let ⟨(ty,n),a,typed⟩ ← subst p.args p.rest fuel
      match k : product ty with
      | some _ => return ⟨(⟨ty,[],p.flow⟩,n),a,by
          simp only [Signature.view,e,if_true,Spine.ty,Option.some.inj typed]
          split
          · simp_all [product]
          · cases ty <;> simp [product] at k ⊢⟩
      | none =>
        let ⟨(result,m),b,done⟩ ← reveal g ls ty n Signature.revealLimit ty n (Nat.le_refl _) rfl
        return ⟨(⟨result,[],p.flow⟩,m),Nat.le_trans b a,by
          simp only [Signature.view,e,if_true,Spine.ty,Option.some.inj typed]
          split
          · simp_all [product]
          · split
            · simp_all [product]
            · simp only [Option.some.inj done]⟩
  else return ⟨(p,fuel),Nat.le_refl _,by simp [Signature.view,e]⟩

-- A syntactic product keeps its original pending arguments and cost.
private theorem view_pi (g : Signature) (ls : Telescope) (expand : Bool) (p : Spine)
    (fuel : Nat) {q a b} (hit : p.rest = .pi q a b) :
    (view g ls expand p fuel).map Subtype.val = some (p,fuel) := by
  obtain ⟨rest,args,flow⟩ := p
  change rest = _ at hit
  subst rest
  cases expand <;> rfl

#print axioms view_pi

private def neutral : Raw → Bool
  | .lam _ => false
  | _ => true

-- Product arguments use the same sort formation rule as declarations.
-- Preserve a completed negative answer separately from a failed scan.
private theorem classify_pi (s : Signature) (q : Kernel.Grade) (a b : Raw) :
    s.formed (.pi q a b) = (do
      let d ← s.formed a
      if d = .object ∨ q = .zero then
        Signature.formed {s with locals := (q,a)::s.locals} b
      else none) := by
  apply Option.ext
  intro c
  rw [Signature.formed_pi]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff]
  grind

private def atomic : Raw → Bool
  | .pi .. | .universe => false
  | _ => true

private theorem classify_atomic (s : Signature) (t : Raw) (plain : atomic t) :
    s.formed t = (s.check .universe t).map (fun _ => Kernel.Class.object) := by
  have ne : t ≠ .universe := by rintro rfl; contradiction
  have np : ∀ q a b, t ≠ .pi q a b := by rintro _ _ _ rfl; contradiction
  rw [Signature.formed,Signature.shape.eq_3 _ _ ne np]
  cases s.check .universe t <;> rfl

mutual
private def infer (expand : Bool) (g : Signature) (ls : Telescope) (t : Raw) (fuel : Nat) :
    Trial fuel ((context g ls).infer t expand) :=
  match t with
  | .var j => do
    -- Allow one pass each for the length, declaration lookup, grade
    -- map and lookup, take and linear-prefix count.
    let overhead := 6*ls.length
    if overhead ≤ fuel then
      match hit : ls[j]? with
      | none =>
        return ⟨(none,fuel-overhead),Nat.sub_le ..,by simp [Signature.infer,context,hit]⟩
      | some (_,a) =>
        let ⟨n,room⟩ ← reserve a (fuel-overhead)
        return ⟨(some ⟨Eliminators.lift (j+1) 0 a,[],Quantitative.lookup (ls.map Prod.fst) j⟩,n),
          Nat.le_trans (Nat.le_of_lt room) (Nat.sub_le ..),by simp [Signature.infer,context,hit]⟩
    failure
  | .app f x => do
    let ⟨(fn,n),a,hit⟩ ← infer expand g ls f fuel
    match fn with
    | none => return ⟨(none,n),a,by simp [Signature.infer,hit]⟩
    | some spine =>
      let ⟨(head,k),pre,seen⟩ ← view g ls expand spine n
      have paid := Nat.le_trans pre a
      match rest : product head.rest with
      | none => return ⟨(none,k),paid,by simp [Signature.infer,hit,Option.some.inj seen,push,rest]⟩
      | some (q,dom,body) =>
        let ⟨(input,m),b,insert⟩ ← subst head.args dom k
        let ⟨(arg,l),c,ok⟩ ← argument expand g ls head.rest input x m
        let result := arg.map fun u => Spine.mk body (x::head.args) (.seq head.flow (Quantitative.arg q u))
        return ⟨(result,l),Nat.le_trans c (Nat.le_trans b paid),by
          simp only [Signature.infer,hit,Option.bind_eq_bind,Option.bind_some,Option.some.inj seen,push,rest,
            Option.some.inj insert,ok]
          cases arg <;> rfl⟩
  -- The term preflight has paid for the atom lookup. Its closed type
  -- stays shared until fits or view charges for a substitution.
  | other => some ⟨((context g ls).infer other expand,fuel),Nat.le_refl _,rfl⟩
termination_by sizeOf t * 4
decreasing_by all_goals simp_wf <;> omega

private def checking (expand : Bool) (g : Signature) (ls : Telescope) (goal t : Raw) (fuel : Nat) :
    Trial fuel ((context g ls).check goal t expand) :=
  match t with
  | .lam body => do
    let ⟨(prod,n),a,typed⟩ ← normalizeAt g.env goal fuel
    match hit : product prod with
    | none => return ⟨(none,n),a,by simp [lambda,context,Option.some.inj typed,hit]⟩
    | some (q,dom,cod) =>
      let ⟨(u,m),b,ok⟩ ← checking expand g ((q,dom)::ls) cod body n
      return ⟨(u.map (Quantitative.scope q),m),Nat.le_trans b a,by
        simp only [lambda,context,Option.some.inj typed,hit,Option.bind_eq_bind,Option.bind_some]
        rw [show (⟨g.env,g.globals,(q,dom)::ls,1⟩ : Signature) = context g ((q,dom)::ls) from rfl,ok]
        cases u <;> rfl⟩
  | other => do
    if plain : neutral other then
      have ne : ∀ body, other = .lam body → False := by rintro _ rfl; contradiction
      let ⟨(fn,n),a,hit⟩ ← infer expand g ls other fuel
      match fn with
      | none => return ⟨(none,n),a,by simp [Signature.check.eq_2 _ _ _ _ ne,hit]⟩
      | some head =>
        let ⟨(u,m),b,ok⟩ ← fits g ls goal head n
        return ⟨(u,m),Nat.le_trans b a,by
          rw [Signature.check.eq_2 _ _ _ _ ne,hit,Option.bind_some]; exact ok⟩
    else failure
termination_by sizeOf t * 4 + 1
decreasing_by all_goals simp_wf <;> omega

-- Classify a product one domain at a time. The same signature is
-- extended only in its codomain, keeping the original binder grade.
private def classify (g : Signature) (ls : Telescope) (t : Raw) (fuel : Nat) :
    Trial fuel ((context g ls).formed t) :=
  match t with
  | .universe => some ⟨(some .kind,fuel),Nat.le_refl _,by
      rw [Signature.formed,Signature.shape]; rfl⟩
  | .pi q a b => do
    let ⟨(d,n),first,dom⟩ ← classify g ls a fuel
    match d with
    | none => return ⟨(none,n),first,by simp [classify_pi,dom]⟩
    | some c =>
      if allowed : c = .object ∨ q = .zero then
        let ⟨(e,m),rest,cod⟩ ← classify g ((q,a)::ls) b n
        return ⟨(e,m),Nat.le_trans rest first,by
          simp only [classify_pi,dom,Option.bind_eq_bind,Option.bind_some,if_pos allowed]
          exact cod⟩
      else return ⟨(none,n),first,by simp [classify_pi,dom,allowed]⟩
  | other => do
    if plain : atomic other then
      let ⟨(u,n),a,ok⟩ ← checking false g ls .universe other fuel
      return ⟨(u.map (fun _ => Kernel.Class.object),n),a,by rw [classify_atomic _ _ plain,ok]⟩
    else failure
termination_by sizeOf t * 4 + 2
decreasing_by all_goals simp_wf <;> omega

private def argument (expand : Bool) (g : Signature) (ls : Telescope)
    (rest a x : Raw) (fuel : Nat) :
    Trial fuel ((context g ls).argument expand rest a x) := do
  if h : Signature.asProduct expand rest a x then
    let ⟨(sort,n),le,eq⟩ ← classify g ls x fuel
    let result := if sort = some .object then some Flow.skip else none
    return ⟨(result,n),le,by
      rw [Signature.argument,if_pos h]
      unfold Signature.formed at eq
      rw [eq]⟩
  else
    let ⟨(u,n),le,eq⟩ ← checking expand g ls a x fuel
    return ⟨(u,n),le,by rw [Signature.argument,if_neg h,eq]⟩
termination_by sizeOf x * 4 + 3
decreasing_by all_goals simp_wf <;> omega
end

-- Compare the observable answer and fuel, forgetting only the dependent
-- proof carried by each trial. A mismatch is outside this implication.
private def Preserves {α : Type} {fuel : Nat} {a b : Option α}
    (strict : Trial fuel a) (expanded : Trial fuel b) :=
  ∀ {u n} (proof : n ≤ fuel ∧ a = some u), strict = some ⟨(some u,n),proof⟩ →
    expanded.map Subtype.val = some (some u,n)

variable {g : Signature}

private theorem accepted {t : Raw} (ne : ∀ body, t = .lam body → False)
    {ls : Telescope} {fuel : Nat}
    (ih : Preserves (infer false g ls t fuel) (infer true g ls t fuel)) (goal : Raw) :
    Preserves (checking false g ls goal t fuel) (checking true g ls goal t fuel) := by
  intro u n proof hit
  rw [checking.eq_2 _ _ _ _ _ _ ne] at hit ⊢
  split at hit
  · rename_i plain
    rw [dif_pos plain]
    obtain ⟨⟨⟨fn,m⟩,paid,old⟩,found,next⟩ := Option.bind_eq_some_iff.mp hit
    cases fn with
    | none => cases next
    | some head =>
      obtain ⟨⟨_,_,_⟩,expanded,same⟩ := Option.map_eq_some_iff.mp (ih ⟨paid,old⟩ found)
      cases same
      obtain ⟨⟨⟨_,_⟩,_,_⟩,fit,last⟩ := Option.bind_eq_some_iff.mp next
      cases last
      rw [expanded]
      simp only [Option.bind_eq_bind,fit,Option.bind_some]
      rfl
  · contradiction

-- A strict check never accepts a literal product as a term. Its operand
-- therefore always follows the ordinary checking branch in both modes.
private theorem operand {ls : Telescope} {fuel : Nat} {a x : Raw}
    (ih : Preserves (checking false g ls a x fuel) (checking true g ls a x fuel))
    (rest : Raw) :
    Preserves (argument false g ls rest a x fuel) (argument true g ls rest a x fuel) := by
  intro u n proof hit
  rw [argument] at hit ⊢
  rw [dif_neg (by simp [Signature.asProduct])] at hit
  obtain ⟨⟨⟨_,_⟩,paid,old⟩,checked,last⟩ := Option.bind_eq_some_iff.mp hit
  cases last
  have plain : ¬ Signature.asProduct true rest a x := by
    intro h
    unfold Signature.asProduct at h
    split at h
    · simp [Signature.check,Signature.infer] at old
    · contradiction
  obtain ⟨⟨_,_,_⟩,seen,same⟩ := Option.map_eq_some_iff.mp (ih ⟨paid,old⟩ checked)
  cases same
  rw [dif_neg plain,seen]
  rfl

-- The strict application succeeded, so the function already supplied
-- a product. Reuse its pending substitutions and exactly the same
-- argument check. No step of head exposure is charged on this path.
private theorem applied {ls : Telescope} {fuel : Nat} {f x : Raw}
    (fn : Preserves (infer false g ls f fuel) (infer true g ls f fuel))
    (arg : ∀ a m, Preserves (checking false g ls a x m) (checking true g ls a x m)) :
    Preserves (infer false g ls (.app f x) fuel) (infer true g ls (.app f x) fuel) := by
  intro r n proof hit
  rw [infer] at hit ⊢
  obtain ⟨⟨⟨_ | p,m⟩,a,orig⟩,found,next⟩ := Option.bind_eq_some_iff.mp hit
  · cases next
  obtain ⟨⟨_,_,_⟩,expanded,same⟩ := Option.map_eq_some_iff.mp (fn ⟨a,orig⟩ found)
  cases same
  obtain ⟨⟨⟨head,k⟩,pre,seen⟩,viewed,next⟩ := Option.bind_eq_some_iff.mp next
  simp [view] at viewed
  obtain ⟨rfl,rfl⟩ := viewed
  dsimp only at next
  split at next
  · cases next
  rename_i q dom body rest
  have exactPi : p.rest = .pi q dom body := by
    cases h : p.rest <;> simp [h,product] at rest ⊢
    exact rest
  obtain ⟨⟨⟨input,z⟩,b,insert⟩,sub,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨⟨_ | u,l⟩,c,ok⟩,checked,last⟩ := Option.bind_eq_some_iff.mp next
  · cases last
  obtain ⟨⟨_,_,_⟩,fresh,eq⟩ := Option.map_eq_some_iff.mp (operand (arg input z) _ ⟨c,ok⟩ checked)
  cases eq
  cases last
  obtain ⟨⟨_,_,_⟩,kept,eq⟩ := Option.map_eq_some_iff.mp (view_pi g ls true p m exactPi)
  cases eq
  simp only [expanded,Option.bind_eq_bind,Option.bind_some,kept]
  split
  · rename_i absent
    cases (absent.symm.trans rest)
  rename_i _ _ _ same
  cases Option.some.inj (same.symm.trans rest)
  simp only [sub,Option.bind_some,fresh]
  rfl

private theorem bare {t : Raw} {ls : Telescope} {fuel : Nat}
    (ne : ∀ f x, t ≠ .app f x) :
    Preserves (infer false g ls t fuel) (infer true g ls t fuel) := by
  intro u n proof hit
  cases t
  case app => exact False.elim (ne _ _ rfl)
  case var i =>
    rw [infer] at hit ⊢
    split at hit
    · rename_i room
      rw [if_pos room]
      split at hit
      · cases hit
      obtain ⟨⟨_,_⟩,scanned,done⟩ := Option.bind_eq_some_iff.mp hit
      cases done
      rw [scanned]
      rfl
    · contradiction
  all_goals
    simp [infer] at hit ⊢
    exact ⟨Signature.infer_expand hit.1,hit.2⟩

private theorem keep (g : Signature) (t : Raw) (ls : Telescope) (fuel : Nat) :
    Preserves (infer false g ls t fuel) (infer true g ls t fuel) ∧
      ∀ a, Preserves (checking false g ls a t fuel) (checking true g ls a t fuel) := by
  induction t generalizing ls fuel with
  | app f x ih child =>
    have fn : Preserves (infer false g ls (.app f x) fuel) (infer true g ls (.app f x) fuel) :=
      applied (ih ls fuel).1 (fun a m => (child ls m).2 a)
    exact ⟨fn,accepted (by intros; contradiction) fn⟩
  | lam body ih =>
    constructor
    · intro u n proof hit
      have no := proof.2
      simp [Signature.infer] at no
    intro goal u n proof hit
    rw [checking] at hit ⊢
    obtain ⟨⟨⟨ty,k⟩,a,typed⟩,done,next⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at next
    split at next
    · cases next
    rename_i q dom cod rest
    obtain ⟨⟨⟨_ | arg,m⟩,b,orig⟩,inner,last⟩ := Option.bind_eq_some_iff.mp next
    · cases last
    obtain ⟨⟨_,_,_⟩,new,eq⟩ := Option.map_eq_some_iff.mp
      ((ih _ k).2 cod ⟨b,orig⟩ inner)
    cases eq
    cases last
    simp only [done,Option.bind_eq_bind,Option.bind_some]
    split
    · rename_i absent
      cases (absent.symm.trans rest)
    rename_i _ _ _ same
    cases Option.some.inj (same.symm.trans rest)
    simp only [new,Option.bind_some]
    rfl
  | _ =>
    exact ⟨bare (by intro _ _ e; cases e),
      accepted (by intros; contradiction) (bare (by intro _ _ e; cases e))⟩


private def formation (g : Signature) (ls : Telescope) (t : Raw) (fuel : Nat) :
    Paid fuel ((context g ls).formed t) := do
  let ⟨(some c,n),le,ok⟩ ← classify g ls t fuel | failure
  return ⟨(c,n),le,ok⟩

end Meter

private def forming (σ : Signature) (ty : Raw) (fuel : Nat) :
    Option (Kernel.Class × Nat) := do
  let left ← reserve ty fuel
  return (← Meter.formation σ [] ty left.val).val

-- An open operand is checked in the caller's mixed telescope, with
-- the same preflight as a complete submitted term.
private def trying (σ : Signature) (locals : Telescope) (goal term : Raw) (fuel : Nat)
    (expand : Bool := false) :
    Option (Option Flow × Nat) := do
  let initial ← reserve term fuel
  let left ← reserve goal initial.val
  return (← Meter.checking expand σ locals goal term left.val).val

def formed (rows : Array Entry) (stop : Nat) (ty : Raw) (fuel : Nat) :=
  forming (arrayPrefix rows stop) ty fuel

def tryCheckOpen (rows : Array Entry) (locals : Telescope) (goal term : Raw) (fuel : Nat)
    (expand : Bool := false) :=
  trying (arrayPrefix rows rows.size) locals goal term fuel expand

def checkOpen (rows : Array Entry) (locals : Telescope) (goal term : Raw) (fuel : Nat)
    (expand : Bool := false) :
    Option (Flow × Nat) := do
  let (some u,left) ← tryCheckOpen rows locals goal term fuel expand | failure
  return (u,left)

def check (rows : Array Entry) (goal term : Raw) (fuel : Nat)
    (expand : Bool := false) :=
  checkOpen rows [] goal term fuel expand

variable {rows : Array Entry} {stop fuel left : Nat} {ty goal term : Raw}
    {c : Kernel.Class} {u : Flow} {expand : Bool}

private theorem forming_ok {σ : Signature} (ok : forming σ ty fuel = some (c,left)) :
    (Meter.context σ []).formed ty = some c ∧ left < fuel := by
  obtain ⟨⟨n,paid⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,le,eq⟩,_,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  exact ⟨eq,Nat.lt_of_le_of_lt le paid⟩

-- Even a mismatch is a completed kernel answer. Never continue
-- catalog construction after resource exhaustion.
private theorem trying_ok {σ : Signature} {locals : Telescope} {out : Option Flow}
    (ok : trying σ locals goal term fuel expand = some (out,left)) :
    (Meter.context σ locals).check goal term expand = out ∧
      left < fuel := by
  obtain ⟨⟨n,paid⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨m,spent⟩,_,rest⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,le,eq⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  exact ⟨eq,Nat.lt_of_le_of_lt le (Nat.lt_trans spent paid)⟩

theorem tryCheckOpen_ok {locals : Telescope} {out : Option Flow}
    (ok : tryCheckOpen rows locals goal term fuel expand = some (out,left)) :
    ({arrayPrefix rows rows.size with locals} : Signature).check goal term expand = out ∧
      left < fuel := trying_ok ok

theorem checkOpen_iff {locals : Telescope} :
    checkOpen rows locals goal term fuel expand = some (u,left) ↔
      tryCheckOpen rows locals goal term fuel expand = some (some u,left) := by
  unfold checkOpen
  cases tryCheckOpen rows locals goal term fuel expand with
  | none => simp
  | some p => obtain ⟨x,n⟩ := p; cases x <;> simp

#print axioms tryCheckOpen_ok
#print axioms checkOpen_iff

-- On a successful strict check every applied function already had a
-- syntactic product. Exposing a blocked head therefore changes neither
-- the resource flow nor the remaining allowance.
theorem tryCheckOpen_expand {locals : Telescope}
    (ok : tryCheckOpen rows locals goal term fuel = some (some u,left)) :
    tryCheckOpen rows locals goal term fuel true = some (some u,left) := by
  obtain ⟨initial,read,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨n,paid,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,proof⟩,run,eq⟩ := Option.bind_eq_some_iff.mp next
  cases eq
  unfold tryCheckOpen trying
  simp only [read,paid,Option.bind_eq_bind,Option.bind_some]
  obtain ⟨_,seen,eq⟩ := Option.map_eq_some_iff.mp ((Meter.keep _ _ _ _).2 goal proof run)
  rw [seen,Option.bind_some]
  exact congrArg some eq

theorem checkOpen_expand {locals : Telescope}
    (ok : checkOpen rows locals goal term fuel = some (u,left)) :
    checkOpen rows locals goal term fuel true = some (u,left) :=
  checkOpen_iff.mpr (tryCheckOpen_expand (checkOpen_iff.mp ok))

theorem check_expand (ok : check rows goal term fuel = some (u,left)) :
    check rows goal term fuel true = some (u,left) :=
  checkOpen_expand (locals:=[]) ok

#print axioms tryCheckOpen_expand
#print axioms checkOpen_expand
#print axioms check_expand



theorem checkOpen_eq {locals : Telescope}
    (ok : checkOpen rows locals goal term fuel expand = some (u,left)) :
    ({arrayPrefix rows rows.size with locals} : Signature).check goal term expand = some u :=
  (tryCheckOpen_ok (checkOpen_iff.mp ok)).1

theorem checkOpen_less {locals : Telescope}
    (ok : checkOpen rows locals goal term fuel expand = some (u,left)) :
    left < fuel := (tryCheckOpen_ok (checkOpen_iff.mp ok)).2

#print axioms checkOpen_eq
#print axioms checkOpen_less

theorem formed_eq (ok : formed rows stop ty fuel = some (c,left)) :
    (arrayPrefix rows stop).formed ty = some c := (forming_ok ok).1

theorem check_eq (ok : check rows goal term fuel expand = some (u,left)) :
    (arrayPrefix rows rows.size).check goal term expand = some u :=
  (tryCheckOpen_ok ((checkOpen_iff (locals:=[])).mp ok)).1

theorem formed_less (ok : formed rows stop ty fuel = some (c,left)) :
    left < fuel := (forming_ok ok).2

theorem check_less (ok : check rows goal term fuel expand = some (u,left)) :
    left < fuel := (tryCheckOpen_ok ((checkOpen_iff (locals:=[])).mp ok)).2


open EventText.CoreReduct (dimensions)

-- Successful checks have already scanned the complete input trees and
-- set aside the same number of units for their checking traversal.
private theorem forming_cost {σ : Signature} (ok : forming σ ty fuel = some (c,left)) :
    left + 2*(dimensions ty).1 ≤ fuel := by
  obtain ⟨⟨n,_⟩,hit,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,le,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  rw [((Meter.reserve_cost ..).2 hit).1]
  exact Nat.add_le_add_right le _

private theorem trying_cost {σ : Signature}
    (ok : trying σ [] goal term fuel expand = some (some u,left)) :
    left + 2*(dimensions goal).1 + 2*(dimensions term).1 ≤ fuel := by
  obtain ⟨⟨n,_⟩,first,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨m,_⟩,second,rest⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨⟨_,le,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have h : fuel = n + 2*(dimensions term).1 := ((Meter.reserve_cost ..).2 first).1
  have k : n = m + 2*(dimensions goal).1 := ((Meter.reserve_cost ..).2 second).1
  rw [h,k]
  exact Nat.add_le_add_right (Nat.add_le_add_right le _) _

theorem formed_cost (ok : formed rows stop ty fuel = some (c,left)) :
    left + 2*(dimensions ty).1 ≤ fuel := forming_cost ok

theorem check_cost (ok : check rows goal term fuel expand = some (u,left)) :
    left + 2*(dimensions goal).1 + 2*(dimensions term).1 ≤ fuel :=
  trying_cost ((checkOpen_iff (locals:=[])).mp ok)

-- A complete prefix may also supply transparent bodies for previously
-- introduced globals. The caller constructs these tables in declaration
-- order. The checking path itself stays closed, with one alias layer.
def formedAt (σ : Signature) (ty : Raw) (fuel : Nat) : Option (Kernel.Class × Nat) := do
  guard (σ.fuel = 1 ∧ σ.locals = [])
  forming σ ty fuel

-- Only a completed mismatch can continue. A failed preflight or an
-- exhausted substitution returns none and loses the continuation.
def attemptAt (σ : Signature) (a t : Raw) (fuel : Nat) := do
  guard (σ.fuel = 1 ∧ σ.locals = [])
  trying σ [] a t fuel true

def checkAt (σ : Signature) (goal term : Raw) (fuel : Nat) : Option (Flow × Nat) := do
  let (some u,left) ← attemptAt σ goal term fuel | failure
  return (u,left)

variable {σ : Signature}

private theorem closed (ok : σ.fuel = 1 ∧ σ.locals = []) : Meter.context σ [] = σ := by
  simp only [Meter.context,← ok.1,← ok.2]

theorem attemptAt_exact :
    attemptAt σ goal term fuel = some (some u,left) ↔ checkAt σ goal term fuel = some (u,left) := by
  unfold checkAt
  cases attemptAt σ goal term fuel with
  | none => simp
  | some p => obtain ⟨x,n⟩ := p; cases x <;> simp

private theorem checkedAt (ok : checkAt σ goal term fuel = some (u,left)) :
    (σ.fuel = 1 ∧ σ.locals = []) ∧ trying σ [] goal term fuel true = some (some u,left) := by
  simpa [attemptAt,guard,Option.bind_eq_some_iff] using attemptAt_exact.mpr ok

theorem formedAt_ok (ok : formedAt σ ty fuel = some (c,left)) :
    σ.formed ty = some c ∧ left < fuel := by
  simp [formedAt,guard,Option.bind_eq_some_iff] at ok
  simpa only [closed ok.1] using forming_ok ok.2

theorem checkAt_ok (ok : checkAt σ goal term fuel = some (u,left)) :
    σ.check goal term true = some u ∧ left < fuel := by
  obtain ⟨fixed,run⟩ := checkedAt ok
  simpa only [closed fixed] using trying_ok run

theorem formedAt_cost (ok : formedAt σ ty fuel = some (c,left)) :
    σ.fuel = 1 ∧ σ.locals = [] ∧ left + 2*(dimensions ty).1 ≤ fuel := by
  simp [formedAt,guard,Option.bind_eq_some_iff] at ok
  exact ⟨ok.1.1,ok.1.2,forming_cost ok.2⟩

theorem checkAt_cost (ok : checkAt σ goal term fuel = some (u,left)) :
    σ.fuel = 1 ∧ σ.locals = [] ∧
      left + 2*(dimensions goal).1 + 2*(dimensions term).1 ≤ fuel := by
  obtain ⟨⟨depth,empty⟩,run⟩ := checkedAt ok
  exact ⟨depth,empty,trying_cost run⟩

-- The original primitive context still uses exactly the same charges.
theorem formedAt_array (rows : Array Entry) (stop : Nat) (ty : Raw) (fuel : Nat) :
    formedAt (arrayPrefix rows stop) ty fuel = formed rows stop ty fuel := rfl

theorem checkAt_array (rows : Array Entry) (goal term : Raw) (fuel : Nat) :
    checkAt (arrayPrefix rows rows.size) goal term fuel = check rows goal term fuel true := rfl

theorem attemptAt_ok {out : Option Flow} (hit : attemptAt σ goal term fuel = some (out,left)) :
    σ.fuel = 1 ∧ σ.locals = [] ∧ σ.check goal term true = out ∧ left < fuel := by
  simp [attemptAt,guard,Option.bind_eq_some_iff] at hit
  exact ⟨hit.1.1,hit.1.2,by simpa only [closed hit.1] using trying_ok hit.2⟩

namespace Meter

private theorem current (σ : Signature) (once : σ.fuel = 1) : context σ σ.locals = σ := by
  simp only [context,← once]

-- Check a base head or a literal product in the same local telescope.
def base (σ : Signature) (once : σ.fuel = 1) (t : Raw) (fuel : Nat) :
    Paid fuel (σ.infer t true) := do
  let ⟨n,paid⟩ ← reserve t fuel
  let ⟨(some p,left),le,ok⟩ ← infer true σ σ.locals t n | failure
  return ⟨(p,left),Nat.le_trans le (Nat.le_of_lt paid),by rw [current σ once] at ok; exact ok⟩

-- A failed preflight or substitution ends the trial. A completed
-- classification, even a mismatch, preserves only its unspent fuel.
def tryDomain (σ : Signature) (once : σ.fuel = 1) (t : Raw) (fuel : Nat) :
    Option {z : Option Kernel.Class × Nat // z.2 ≤ fuel ∧ σ.formed t = z.1} := do
  let ⟨n,paid⟩ ← reserve t fuel
  let ⟨(c,left),le,ok⟩ ← classify σ σ.locals t n
  return ⟨(c,left),Nat.le_trans le (Nat.le_of_lt paid),by rw [current σ once] at ok; exact ok⟩

theorem tryDomain_exact {once : σ.fuel = 1} (empty : σ.locals = [])
    (hit : formedAt σ ty fuel = some (c,left)) :
    (tryDomain σ once ty fuel).map Subtype.val = some (some c,left) := by
  obtain ⟨env,globals,ls,amount⟩ := σ
  change ls = [] at empty
  subst ls
  change amount = 1 at once
  subst amount
  simp [formedAt,guard] at hit
  obtain ⟨n,scan,paid⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,seen,eq⟩ := Option.bind_eq_some_iff.mp paid
  obtain ⟨⟨⟨cl,m⟩,le,correct⟩,checked,last⟩ := Option.bind_eq_some_iff.mp seen
  cases cl with
  | none => contradiction
  | some =>
    cases last
    cases eq
    unfold tryDomain
    rw [scan,Option.bind_eq_bind,Option.bind_some]
    simp only [checked]
    rfl

#print axioms tryDomain_exact

def domain (σ : Signature) (once : σ.fuel = 1) (t : Raw) (fuel : Nat) :
    Paid fuel (σ.formed t) := do
  let ⟨(some c,left),le,ok⟩ ← tryDomain σ once t fuel | failure
  return ⟨(c,left),le,ok⟩

-- Each head contraction consumes the current term scan and rechecks
-- the rebuilt term. A substitution is measured before it is copied.
def head (σ : Signature) (once : σ.fuel = 1) (t : Raw) (fuel : Nat) :
    Option {z : Raw × Nat // z.2 ≤ fuel ∧ Eliminators.Forward σ.env t z.1} := do
  let ⟨(a,left),le,ok⟩ ← reveal σ σ.locals t fuel Signature.revealLimit t fuel (Nat.le_refl _) rfl
  return ⟨(a,left),le,by
    rw [current σ once] at ok
    rw [← Option.some.inj ok]
    exact Signature.reveal_forward ..⟩
end Meter

#print axioms attemptAt_ok
#print axioms attemptAt_exact
#print axioms Meter.head
#print axioms formedAt_ok
#print axioms checkAt_ok
#print axioms formedAt_cost
#print axioms checkAt_cost
#print axioms formedAt_array
#print axioms checkAt_array
#print axioms formed_cost
#print axioms check_cost
#print axioms formed_eq
#print axioms check_eq
#print axioms formed_less
#print axioms check_less
end No.LFRelative
