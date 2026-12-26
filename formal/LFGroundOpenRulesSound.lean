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

private def locals (ks : List Nat) : Telescope :=
  ks.map fun k => (.one,norm k)

private def ctx (s : Source) (ks : List Nat) : Signature :=
  {s.signature with locals := locals ks}

private theorem norm_eq (k : Nat) : norm k = if k = 1 then voidBody else .atom k := by
  by_cases h : k = 1 <;> simp [norm,aliases,Eliminators.expose,primitive,Eliminators.spine,h,apps]

private theorem norm_lift (k i : Nat) : lift i 0 (norm k) = norm k := by
  rw [norm_eq]
  split <;> rfl

private theorem norm_alias (k : Nat) : aliases primitive 1 (norm k) = norm k := by
  by_cases h : k = 1
  · subst k; rfl
  · conv => lhs; arg 3; rw [norm_eq,if_neg h]
    rfl

private theorem stable (ks : List Nat) (k : Nat) :
    let t := bind (linear ks) k
    aliases primitive 1 (aliases primitive 1 t) = aliases primitive 1 t := by
  induction ks with
  | nil => exact norm_alias k
  | cons x xs ih =>
    change Raw.pi .one (aliases primitive 1 (norm x)) _ = Raw.pi .one (norm x) _
    rw [norm_alias x]
    exact congrArg (Raw.pi .one (norm x)) ih

private theorem slot {ks : List Nat} {i k : Nat} (atKey : ks[i]? = some k) :
    Quantitative.lookup ((locals ks).map Prod.fst) i = .read i := by
  have lt := (List.getElem?_eq_some_iff.mp atKey).choose
  simp [locals,Quantitative.lookup,List.getElem?_map,atKey]
  rw [← List.map_take,List.countP_map]
  exact (List.countP_eq_length.mpr (fun _ _ => rfl)).trans
    (List.length_take.trans (Nat.min_eq_left (Nat.le_of_lt lt)))

private theorem variable_check {ks : List Nat} {i k : Nat} (s : Source) (atKey : ks[i]? = some k) :
    (ctx s ks).check (.atom k) (.var i) = some (.read i) := by
  have mem : (locals ks)[i]? = some (.one,norm k) := by simp [locals,List.getElem?_map,atKey]
  rw [Signature.check.eq_2 _ _ _ (by simp),Signature.infer]
  simp only [show (ctx s ks).locals = locals ks from rfl,mem,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,norm_lift,slot atKey]
  have e : instantiate [] 0 (norm k) = norm k := (Eliminators.serial_parallel [] _).symm
  simp [Signature.fit,Signature.agrees,Eliminators.Spine.ty,e]
  exact norm_alias k

variable {s : Source} {p : Spec} {t : Raw} {u : Flow}

-- The raw checker retains all previous operands during application.
-- A nominal domain is unaffected by their substitution.
private def Consumed (σ : Signature) (bs : List (Grade × Nat))
    (ts : List Raw) (u v : Flow) : Prop :=
  ∀ previous out, σ.consume ⟨bind bs out,previous,u⟩ ts =
    some ⟨.atom out,ts.reverse ++ previous,v⟩

private theorem body {k : Nat} (ok : extract s = some p) (call : Calls p k t u) :
    (ctx s p.locals).check (.atom k) t = some u := by
  induction call using Calls.rec
    (motive_2 := fun bs ts u v _ => Consumed (ctx s p.locals) bs ts u v) with
  | var hit => exact variable_check s hit
  | @global r ts v mem _ ih =>
    have decl : (ctx s p.locals).globals r.head = some (bind r.args r.out) :=
      declared ok mem
    rw [Signature.check_apps decl,ih [] r.out,Option.bind_some]
    simp [Signature.fit,Signature.agrees,Eliminators.Spine.ty,instantiate]
  | nil => intro previous out; rfl
  | cons _ _ hit tail =>
    intro previous out
    simp only [bind,List.foldr_cons,Signature.consume_cons,instantiate,hit,
      Option.bind_some,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact tail _ _

private theorem opening {g : Nat} (ks before : List Nat)
    (hit : (ctx s (ks.reverse ++ before)).check (.atom g) t = some u) :
    let a := bind (linear ks) g
    (ctx s before).check a (closeLams ks.length t) = some (wrap (telescope a).1 u) := by
  induction ks generalizing before with
  | nil => exact hit
  | cons k ks ih =>
    have more := ih (k::before) (by simpa using hit)
    have eq : (ctx s (k::before)).agrees (bind (linear ks) g)
        (aliases primitive 1 (bind (linear ks) g)) := (stable ks g).symm
    have inner := Signature.convert more eq
    change (ctx s before).check (.pi .one (.atom k) (bind (linear ks) g))
      (.lam (closeLams ks.length t)) = _
    rw [Signature.check,aliases]
    change ((ctx s (k::before)).check (aliases primitive 1 (bind (linear ks) g))
        (closeLams ks.length t)).bind _ = _
    rw [inner]
    rfl

private theorem slots (ks : List Nat) (g : Nat) :
    (telescope (bind (linear ks) g)).1.countP (fun b => b.1 == .one) = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change (((Grade.one,Raw.atom k)::(telescope (bind (linear ks) g)).1).countP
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
  simpa [slots] using caller_iff (telescope (bind (linear p.locals.reverse) p.goal)).1 u []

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
  return p.locals == [4,3] && p.goal == 1 && p.cut == 6 && Usage.run v [] == some []

#guard (parse "%synth go : void -> void\n").any (fun s => (extract s).isNone)
#guard (parse "%synth go : void\n").any (fun s => (extract s).isNone)

#print axioms typed
end No.LFRelative.Ground.Open
