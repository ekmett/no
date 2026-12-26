import LFGroundOpenRules
import LFRelativeSource
import LFRelativeUsage

/- Recover the actual mixed check under the source lambdas. Opening a
   binder normalizes its domain, including the fixed product for void.
   Linear slot numbers in this telescope are exactly de Bruijn indices. -/
namespace No.LFRelative.Ground.Open
set_option autoImplicit false
open Explicit (Raw)
open Kernel (Grade)
open Usage (Flow)
open Eliminators (Signature Telescope aliases lift instantiate apps telescope)
open EventText (closeLams)

private def norm (k : Nat) : Raw := aliases primitive 1 (.atom k)

private def locals (ks : List Domain) : Telescope :=
  ks.map fun d => (.one,aliases primitive 1 (bind d.args d.out))

private def ctx (s : Source) (ks : List Domain) : Signature :=
  {s.signature with locals := locals ks}

private theorem norm_eq (k : Nat) : norm k = if k = 1 then voidBody else .atom k := by
  by_cases h : k = 1 <;> simp [norm,aliases,Eliminators.expose,primitive,Eliminators.spine,h,apps]

private theorem norm_lift (k i d : Nat) : lift i d (norm k) = norm k := by
  rw [norm_eq]
  split <;> simp [lift,voidBody]

private theorem norm_alias (k : Nat) : aliases primitive 1 (norm k) = norm k := by
  by_cases h : k = 1
  · subst k; rfl
  · conv => lhs; arg 3; rw [norm_eq,if_neg h]
    rfl

private theorem stable_bind (bs : List (Grade × Nat)) (k : Nat) :
    aliases primitive 1 (aliases primitive 1 (bind bs k)) = aliases primitive 1 (bind bs k) := by
  induction bs with
  | nil => exact norm_alias k
  | cons b bs ih =>
    change Raw.pi b.1 (aliases primitive 1 (norm b.2)) _ = Raw.pi b.1 (norm b.2) _
    rw [norm_alias b.2]
    exact congrArg (Raw.pi b.1 (norm b.2)) ih

private theorem lift_bind (bs : List (Grade × Nat)) (out i d : Nat) :
    lift i d (aliases primitive 1 (bind bs out)) = aliases primitive 1 (bind bs out) := by
  induction bs generalizing d with
  | nil => exact norm_lift out i d
  | cons b bs ih =>
    change Raw.pi b.1 (lift i d (norm b.2)) _ = Raw.pi b.1 (norm b.2) _
    rw [norm_lift]
    exact congrArg (Raw.pi b.1 (norm b.2)) (ih (d+1))

private theorem stable (ds : List Domain) (k : Nat) :
    let t := linear ds k
    aliases primitive 1 (aliases primitive 1 t) = aliases primitive 1 t := by
  induction ds with
  | nil => exact norm_alias k
  | cons d ds ih =>
    change Raw.pi .one (aliases primitive 1 (aliases primitive 1 (bind d.args d.out))) _ =
      Raw.pi .one (aliases primitive 1 (bind d.args d.out)) _
    rw [stable_bind]
    exact congrArg (Raw.pi .one (aliases primitive 1 (bind d.args d.out))) ih

private theorem slot {ks : List Domain} {i : Nat} {d : Domain} (atKey : ks[i]? = some d) :
    Quantitative.lookup ((locals ks).map Prod.fst) i = .read i := by
  have lt := (List.getElem?_eq_some_iff.mp atKey).choose
  simp [locals,Quantitative.lookup,List.getElem?_map,atKey]
  rw [← List.map_take,List.countP_map]
  exact (List.countP_eq_length.mpr (fun _ _ => rfl)).trans
    (List.length_take.trans (Nat.min_eq_left (Nat.le_of_lt lt)))

variable {s : Source} {p : Spec} {t : Raw} {u : Flow}

-- The checker looks up the original declaration on a global head.
-- A local receives its normalized type when the lambda opens.
private def view (opened : Bool) (a : Raw) :=
  if opened then aliases primitive 1 a else a

private theorem view_pi (opened : Bool) (q : Grade) (a b : Raw) :
    view opened (.pi q a b) = .pi q (view opened a) (view opened b) := by
  cases opened <;> rfl

private theorem view_fixed (opened : Bool) (k : Nat) (xs : List Raw) :
    instantiate xs 0 (view opened (.atom k)) = view opened (.atom k) := by
  cases opened with
  | false => rfl
  | true =>
    change instantiate xs 0 (norm k) = norm k
    rw [norm_eq]
    split <;> rfl

private theorem view_same (σ : Source) (ds : List Domain) (opened : Bool) (k : Nat) :
    (ctx σ ds).agrees (.atom k) (view opened (.atom k)) := by
  cases opened
  · rfl
  · exact (norm_alias k).symm

private theorem infer {bs : List (Grade × Nat)} {out : Nat}
    (ok : extract s = some p) (h : Head p t u bs out) :
    ∃ opened, (ctx s p.locals).infer t = some ⟨view opened (bind bs out),[],u⟩ := by
  cases h with
  | @global r mem =>
    have decl : (ctx s p.locals).globals r.head = some (bind r.args r.out) := declared ok mem
    exact ⟨false,by rw [Signature.infer,decl]; rfl⟩
  | @var i d atKey =>
    have hit : (locals p.locals)[i]? = some (.one,aliases primitive 1 (bind d.args d.out)) := by
      simp [locals,List.getElem?_map,atKey]
    refine ⟨true,?_⟩
    rw [Signature.infer]
    simp only [show (ctx s p.locals).locals = locals p.locals from rfl,hit,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def,lift_bind,slot atKey]
    rfl

-- Both forms retain every operand under the same declared grade.
private def Consumed (σ : Signature) (bs : List (Grade × Nat))
    (ts : List Raw) (u v : Flow) : Prop :=
  ∀ opened previous out, σ.consume ⟨view opened (bind bs out),previous,u⟩ ts =
    some ⟨view opened (.atom out),ts.reverse ++ previous,v⟩

private theorem body {k : Nat} (ok : extract s = some p) (call : Calls p k t u) :
    (ctx s p.locals).check (.atom k) t = some u := by
  induction call using Calls.rec
    (motive_2 := fun bs ts u v _ => Consumed (ctx s p.locals) bs ts u v) with
  | @apply term start bs k ts v head _ ih =>
    obtain ⟨opened,hit⟩ := infer ok head
    have fn : (ctx s p.locals).infer (apps term ts) =
        some ⟨view opened (.atom k),ts.reverse ++ [],v⟩ := by
      rw [Signature.infer_apps,hit,Option.bind_some,ih]
    have neutral : ∀ x, apps term ts = .lam x → False := by
      intro x bad
      simp [bad,Signature.infer] at fn
    rw [Signature.check.eq_2 _ _ _ _ neutral,fn,Option.bind_some,Signature.fit]
    simp only [Eliminators.Spine.ty,view_fixed]
    exact if_pos (Eq.symm (view_same s p.locals opened k))
  | nil => intro opened previous out; rfl
  | @cons q k x v bs ts u w _ _ hit tail =>
    intro opened previous out
    have checked := Signature.convert hit (view_same s p.locals opened k)
    simp only [bind,List.foldr_cons,view_pi,Signature.consume_cons,view_fixed,checked,
      Option.bind_some,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact tail _ _ _

private theorem opening {g : Nat} (ks before : List Domain)
    (hit : (ctx s (ks.reverse ++ before)).check (.atom g) t = some u) :
    let a := linear ks g
    (ctx s before).check a (closeLams ks.length t) = some (wrap (telescope a).1 u) := by
  induction ks generalizing before with
  | nil => exact hit
  | cons k ks ih =>
    have more := ih (k::before) (by simpa using hit)
    have eq : (ctx s (k::before)).agrees (linear ks g)
        (aliases primitive 1 (linear ks g)) := (stable ks g).symm
    have inner := Signature.convert more eq
    change (ctx s before).check (.pi .one (bind k.args k.out) (linear ks g))
      (.lam (closeLams ks.length t)) = _
    rw [Signature.check,aliases]
    change ((ctx s (k::before)).check (aliases primitive 1 (linear ks g))
        (closeLams ks.length t)).bind _ = _
    rw [inner]
    rfl

private theorem slots (ks : List Domain) (g : Nat) :
    (telescope (linear ks g)).1.countP (fun b => b.1 == .one) = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change (((Grade.one,bind k.args k.out)::(telescope (linear ks g)).1).countP
      (fun b => b.1 == .one)) = ks.length + 1
    simp [ih]

theorem check_call (ok : extract s = some p) (call : Calls p p.goal t u) :
    s.signature.check s.goal (closeLams p.locals.length t) = some (wrap (telescope s.goal).1 u) := by
  rw [goal ok]
  have inner := body ok call
  have closed := opening (s:=s) (g:=p.goal) (t:=t) (u:=u) p.locals.reverse []
    (by simpa using inner)
  rw [List.length_reverse] at closed
  exact closed

theorem usage_iff (ok : extract s = some p) (u : Flow) :
    Usage.run (wrap (telescope s.goal).1 u) [] = some [] ↔
      ∃ xs, footprint u = some xs ∧ xs.Perm (List.range p.locals.length) := by
  rw [goal ok]
  simpa [slots] using caller_iff (telescope (linear p.locals.reverse p.goal)).1 u []

theorem typed {xs : List Nat} (ok : extract s = some p) (call : Calls p p.goal t u)
    (flows : footprint u = some xs) :
    s.signature.check s.goal (closeLams p.locals.length t) = some (wrap (telescope s.goal).1 u) ∧
    (Usage.run (wrap (telescope s.goal).1 u) [] = some [] ↔ xs.Perm (List.range p.locals.length)) := by
  refine ⟨check_call ok call, (usage_iff ok u).trans ?_⟩
  simp [flows]

#print axioms check_call
#print axioms usage_iff

-- The erased copy of the inner variable leaves its linear read available.
#guard Id.run do
  let src := "a : type\nb : type\nm : {0 x : b} -> b -o a -o void\n%synth go : a -o {1 x : b} -> void\n"
  let some s := parse src | return false
  let some p := extract s | return false
  let t := Raw.lam (.lam (apps (.atom 5) [.var 0,.var 0,.var 1]))
  let some v := s.signature.check s.goal t | return false
  return p.locals == [⟨[],4⟩,⟨[],3⟩] && p.goal == 1 && p.cut == 6 && Usage.run v [] == some []

-- The nested implicit tag belongs to the function domain. Opening the
-- outer lambdas converts each occurrence of void in that domain.
#guard Id.run do
  let src := "%synth go : ({0 x : void} -> void -o void) -o void -o void\n"
  let some s := parse src | return false
  let some p := extract s | return false
  let t := Raw.lam (.lam (apps (.var 1) [.var 0,.var 0]))
  let some v := s.signature.check s.goal t | return false
  return p.locals == [⟨[],1⟩,⟨[(.zero,1),(.one,1)],1⟩] && Usage.run v [] == some [] &&
    (extract {s with binders := ["arrow","arrow"]}).isNone

#guard (parse "a : type\n%synth go : ((a -o a) -o a) -o a\n").any (fun s => (extract s).isNone)
#guard (parse "a : type\n%synth go : ((0 x : type) -> x) -o a\n").any (fun s => (extract s).isNone)
#guard (parse "%synth go : void -> void\n").any (fun s => (extract s).isNone)
#guard (parse "%synth go : void\n").any (fun s => (extract s).isNone)

#print axioms typed
end No.LFRelative.Ground.Open
