import RawSpine

/- The mixed LF products installed by %use foundation. Graph positions
   give the identities of the primitives and of the checked eq definition.
   As in the data step, binder spellings and visibility are immaterial. -/
namespace No.Quotient
open Explicit (Raw)
open Eliminators Usage
open Kernel (Grade)

structure Ids where
  eq : Nat
  quot : Nat
  intro : Nat
  elim : Nat

structure Products where
  equality : Raw
  transport : Raw
  formation : Raw
  intro : Raw
  elim : Raw
  deriving DecidableEq

def family (d : Ids) (a r : Raw) := apps (.atom d.quot) [a,r]
def pack (d : Ids) (a r x : Raw) := apps (.atom d.intro) [a,r,x]
def equal (d : Ids) (a x y : Raw) := apps (.atom d.eq) [a,x,y]

-- The second binder takes a relation on the first. The relation need
-- not be an equivalence. Its witnesses generate equations.
private def relation := Raw.pi .many (.var 0) (.pi .many (.var 1) .universe)
private def over (b : Raw) := Raw.pi .zero .universe (.pi .zero relation b)

-- Soundness is a separate postulate. A dependency graph containing
-- a representative computation need not mention it.
def soundType (d : Ids) :=
  over (.pi .zero (.var 1) (.pi .zero (.var 2)
    (.pi .one (apps (.var 2) [.var 1,.var 0])
      (equal d (family d (.var 4) (.var 3)) (pack d (.var 4) (.var 3) (.var 2))
        (pack d (.var 4) (.var 3) (.var 1))))))

def expected (d : Ids) : Products where
  equality := .pi .zero .universe (.pi .zero (.var 0) (.pi .zero (.var 1) .universe))
  transport := .lam (.lam (.lam (.pi .zero (.pi .many (.var 2) .universe)
    (.pi .one (.app (.var 0) (.var 2)) (.app (.var 1) (.var 2))))))
  formation := over .universe
  intro := over (.pi .one (.var 1) (family d (.var 2) (.var 1)))
  elim := over (.pi .zero .universe (.pi .one (.pi .one (.var 2) (.var 1))
    (.pi .zero (.pi .zero (.var 3) (.pi .zero (.var 4)
      (.pi .one (apps (.var 4) [.var 1,.var 0])
        (equal d (.var 4) (.app (.var 3) (.var 2)) (.app (.var 3) (.var 1))))))
      (.pi .one (family d (.var 4) (.var 3)) (.var 3)))))

-- Both evaluators force the subject only after finding the installed
-- lift at arity six. They rely on typing for agreement of the two
-- erased (type, relation) pairs, which need not be syntactically equal.
structure Call where
  a : Raw
  r : Raw
  b : Raw
  f : Raw
  respects : Raw
  a' : Raw
  r' : Raw
  x : Raw

def Call.redex (c : Call) (d : Ids) :=
  liftClass d.elim d.intro c.a c.r c.b c.f c.respects c.a' c.r' c.x

def matchCall (d : Ids) (p : Prefix) (n : Nat) (lhs : Raw) : Option Call := do
  let some [a,r,b,f,h,t] := direct d.elim (expose p n lhs) | failure
  let some [a',r',x] := direct d.intro (expose p n t) | failure
  return ⟨a,r,b,f,h,a',r',x⟩

private theorem head {i t xs} (ok : direct i t = some xs) : t = apps (.atom i) xs := by
  simp [direct] at ok
  rw [← ok.1,← ok.2,spine_eq]

theorem matched {d p n lhs c} (ok : matchCall d p n lhs = some c) :
    Forward p lhs (c.redex d) := by
  unfold matchCall at ok
  split at ok <;> try contradiction
  rename_i a r b f h t he
  have old := head he
  split at ok <;> try contradiction
  rename_i a' r' x hit
  cases ok
  have fn := exposed p n lhs
  have arg := exposed p n t
  rw [old] at fn
  rw [head hit] at arg
  exact .trans fn (.app .refl arg)

-- Read directly from a validated telescope. The argument supplied
-- last is the first de Bruijn entry in the substitution.
def domain (ty : Raw) (prior : List Raw) : Option (Grade × Raw) := do
  let (q,a) ← (telescope ty).1[prior.length]?
  return (q,instantiate prior.reverse 0 a)

def result (ty : Raw) (xs : List Raw) := instantiate xs.reverse 0 (telescope ty).2

def applied (ty : Raw) (args : List Flow) : Flow :=
  ((telescope ty).1.zip args).foldl
    (fun prev b => .seq prev (Quantitative.arg b.1.1 b.2)) .skip

def installedCall (d : Ids) (s : Products) (p : Prefix) (n : Nat) (lhs : Raw) : Option Call := do
  guard (s = expected d ∧ p.quotient = some (d.elim,d.intro))
  matchCall d p n lhs

def step (d : Ids) (s : Products) (p : Prefix) (n : Nat) (lhs : Raw) : Option Raw := do
  let c ← installedCall d s p n lhs
  return .app c.f c.x

-- Matching the products does not confer the privilege of reducing.
-- User postulates can have the same types as the installed constants.
theorem uninstalled {p : Prefix} {d : Ids} (absent : p.quotient ≠ some (d.elim,d.intro))
    (s n t) : step d s p n t = none := by
  simp [step,installedCall,guard,absent,Option.bind_assoc]

-- The graph supplies opaque declaration IDs. Every saturated instance
-- of the representative equation then takes a step, even in an open scope.
theorem principal {d : Ids} {p : Prefix} (elim : p.body d.elim = none)
    (intro : p.body d.intro = none) (installed : p.quotient = some (d.elim,d.intro))
    (n : Nat) (c : Call) :
    step d (expected d) p n (c.redex d) = some (.app c.f c.x) := by
  cases n <;>
    simp [step,installedCall,guard,installed,matchCall,Call.redex,liftClass,direct,expose,
      spine_apps,spine,elim,intro]

private theorem usage (d : Ids) (a r b f h a' r' x) :
    run (applied (expected d).elim [a,r,b,f,h,applied (expected d).intro [a',r',x]]) =
      run (.seq f x) := by
  funext env
  simp [applied,expected,over,telescope,Quantitative.arg,run]

-- Give every operand its own flow. In particular, the same graph node
-- can occur as both an erased argument and a live argument.
theorem checked {d s p n lhs rhs} (ok : step d s p n lhs = some rhs) :
    s = expected d ∧ Forward p lhs rhs ∧
    ∃ c : Call, Forward p lhs (c.redex d) ∧ rhs = .app c.f c.x ∧
      domain s.intro [c.a',c.r'] = some (.one,c.a') ∧
      result s.intro [c.a',c.r',c.x] = family d c.a' c.r' ∧
      domain s.elim [c.a,c.r,c.b] = some (.one,.pi .one c.a (lift 1 0 c.b)) ∧
      domain s.elim [c.a,c.r,c.b,c.f,c.respects] = some (.one,family d c.a c.r) ∧
      result s.elim [c.a,c.r,c.b,c.f,c.respects,pack d c.a' c.r' c.x] =
        instantiate [c.x] 0 (lift 1 0 c.b) ∧
      ∀ a r b f h a' r' x,
        run (applied s.elim [a,r,b,f,h,applied s.intro [a',r',x]]) = run (.seq f x) := by
  simp [step,installedCall,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨c,⟨⟨rfl,installed⟩,hit⟩,rfl⟩ := ok
  have aliases := matched hit
  refine ⟨rfl,.trans aliases (.quotient installed),c,aliases,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [domain,expected,over,telescope,instantiate,Eliminators.read]
  · simp [result,expected,over,telescope,instantiate,Eliminators.read,family,apps]
  · simp [domain,expected,over,telescope,instantiate,Eliminators.read]
  · simp [domain,expected,over,telescope,instantiate,Eliminators.read,family,apps]
  · simp [result,expected,over,telescope,instantiate,Eliminators.read,instantiate_lift]
  · exact usage d

def respectsType (d : Ids) (a r b f : Raw) : Raw :=
  .pi .zero a (.pi .zero (lift 1 0 a)
    (.pi .one (apps (lift 2 0 r) [.var 1,.var 0])
      (equal d (lift 3 0 b) (.app (lift 3 0 f) (.var 2)) (.app (lift 3 0 f) (.var 1)))))

-- The checked equality declaration has the Leibniz interpretation.
-- Its result transports one premise for a generating edge. The proof
-- supplied to lift must transport between the images of those endpoints.
theorem signatures {s d proof} (ok : s = expected d) (annotation : proof = soundType d)
    (a r b f x y h : Raw) :
    domain proof [a,r,x,y] = some (.one,apps r [x,y]) ∧
    result proof [a,r,x,y,h] = equal d (family d a r) (pack d a r x) (pack d a r y) ∧
    domain s.elim [a,r,b,f] = some (.zero,respectsType d a r b f) ∧
    ∀ read : Raw → Flow, run (applied proof ([a,r,x,y,h].map read)) = run (read h) := by
  subst s proof
  simp [domain,result,expected,soundType,over,telescope,instantiate,Eliminators.read,equal,family,pack,apps,
    respectsType]
  intro read
  funext env
  simp [applied,telescope,Quantitative.arg,run]

def relationOn (a : Raw) := Raw.pi .many a (.pi .many (lift 1 0 a) .universe)
def Call.mapType (c : Call) := Raw.pi .one c.a (lift 1 0 c.b)

-- Recover all eight operand checks, even the erased respect witness.
-- In particular the class parameters need only agree by conversion.
def Operands (σ : Signature) (d : Ids) (c : Call) (goal : Raw) (u f x : Flow) : Prop :=
  ∃ a r b h a' r',
    σ.check .universe c.a = some a ∧ σ.check (relationOn c.a) c.r = some r ∧
    σ.check .universe c.b = some b ∧ σ.check c.mapType c.f = some f ∧
    σ.check (respectsType d c.a c.r c.b c.f) c.respects = some h ∧
    σ.check .universe c.a' = some a' ∧ σ.check (relationOn c.a') c.r' = some r' ∧
    σ.check c.a' c.x = some x ∧ σ.agrees c.a' c.a ∧ σ.agrees c.r' c.r ∧
    σ.agrees c.b goal ∧
    u = applied (expected d).elim [a,r,b,f,h,applied (expected d).intro [a',r',x]]

theorem operands {σ : Signature} {d : Ids} {c : Call} {goal u}
    (elim : σ.globals d.elim = some (expected d).elim)
    (intro : σ.globals d.intro = some (expected d).intro)
    (rigid : σ.env.body d.quot = none)
    (ok : σ.check goal (c.redex d) = some u) :
    ∃ f x, Operands σ d c goal u f x := by
  simp [Call.redex,liftClass,Signature.check_apps elim,Signature.check_apps intro,
    expected,over,relation,Signature.consume_cons,Signature.consume_nil,Option.bind_assoc,
    Option.bind_eq_some_iff,Spine.ty,Signature.fit] at ok
  simp [instantiate,Eliminators.read,apps,family,equal] at ok
  obtain ⟨a,ha,r,hr,b,hb,f,hf,h,hh,a',ha',r',hr',x,hx,_,⟨same,rfl⟩,result,rfl⟩ := ok
  -- A transparent function could discard either parameter. Only the
  -- opaque quotient family lets us recover both from the type match.
  have fixed : expose σ.env σ.fuel (.atom d.quot) = .atom d.quot := by
    cases σ.fuel <;> simp [expose,spine,rigid]
  simp [Signature.agrees,aliases,fixed,contract] at same
  exact ⟨f,x,a,r,b,h,a',r',ha,hr,hb,hf,hh,ha',hr',hx,same.1,same.2,result,rfl⟩

theorem Operands.apply {σ d c goal u f x} (ok : Operands σ d c goal u f x) :
    σ.checkAt goal c.mapType (.app c.f c.x) = some (.seq f x) ∧
      run (.seq f x) = run u := by
  obtain ⟨a,r,b,h,a',r',_,_,_,hf,_,_,_,hx,same,_,result,rfl⟩ := ok
  exact ⟨Signature.arrow hf (Signature.convert hx same) result,
    (usage d a r b f h a' r' x).symm⟩

-- The live map discharges its own binder and passes its remaining
-- budget to the representative. The erased proof need not do so.
theorem Operands.inline_once {σ d c goal u f x t r rest}
    (ok : Operands σ d c goal u f x) (lam : c.f = .lam t) (live : run u r = some rest) :
    σ.infer (.app c.f c.x) = none ∧
    ∃ a b v mid, aliases σ.env σ.fuel c.mapType = .pi .one a b ∧
      Signature.check {σ with locals := (.one,a)::σ.locals} b t = some v ∧
      run (.bind v) r = some mid ∧ run x mid = some rest ∧
      ∀ counts, Path v counts → counts 0 = 1 := by
  rw [← ok.apply.2,run] at live
  obtain ⟨mid,first,last⟩ := Option.bind_eq_some_iff.mp live
  obtain ⟨_,_,_,_,_,_,_,_,_,fn,_⟩ := ok
  rw [lam] at fn
  obtain ⟨q,a,b,v,product,body,rfl⟩ := Signature.lambda fn
  rw [Call.mapType,aliases] at product
  cases product
  exact ⟨by rw [lam,Signature.lambda_app],_,_,v,mid,rfl,body,first,last,
    fun _ path => binder_once first path⟩

-- Typecheck the exposed redex once. The signature and local telescope
-- come from the surrounding judgment. No operand flows are provided.
def certify (d : Ids) (s : Products) : Signature.Action := fun σ goal lhs => do
  guard (σ.globals d.elim = some s.elim ∧ σ.globals d.intro = some s.intro ∧
    σ.env.body d.quot = none ∧
    σ.globals d.quot = some s.formation ∧ σ.globals d.eq = some s.equality ∧
    σ.env.body d.eq = some s.transport)
  let c ← installedCall d s σ.env σ.fuel lhs
  return (.app c.f c.x,← σ.check goal (c.redex d))

theorem preserve {d s σ goal lhs rhs u} (ok : certify d s σ goal lhs = some (rhs,u)) :
    step d s σ.env σ.fuel lhs = some rhs ∧ Forward σ.env lhs rhs ∧
    ∃ c : Call, matchCall d σ.env σ.fuel lhs = some c ∧ rhs = .app c.f c.x ∧
      σ.check goal (c.redex d) = some u ∧ ∃ f x, Operands σ d c goal u f x ∧
        σ.checkAt goal c.mapType rhs = some (.seq f x) ∧ run (.seq f x) = run u := by
  simp [certify,installedCall,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨el,con,rigid,_⟩,c,⟨⟨rfl,installed⟩,found⟩,typed,rfl⟩ := ok
  obtain ⟨f,x,args⟩ := operands el con rigid typed
  exact ⟨by simp [step,installedCall,guard,installed,found],
    .trans (matched found) (.quotient installed),c,found,rfl,typed,f,x,args,args.apply⟩

theorem under_preserves {d s σ goal lhs rhs u}
    (ok : Signature.under (certify d s) σ goal lhs = some (rhs,u)) :
    Forward σ.env lhs rhs ∧ ∃ product v,
      Signature.under (Signature.ascribed product) σ goal rhs = some (rhs,v) ∧ run v = run u := by
  induction σ, goal, lhs using Signature.under.induct generalizing rhs u with
  | case1 σ body q a b ih =>
    simp [Signature.under,Option.bind_eq_some_iff] at ok
    obtain ⟨t,f,typed,rfl,rfl⟩ := ok
    obtain ⟨forward,product,v,output,eq⟩ := ih typed
    refine ⟨.lam forward,product,Quantitative.scope q v,by simp [Signature.under,output],?_⟩
    cases q <;> funext r <;> simp [Quantitative.scope,run,eq]
  | case2 goal σ body h =>
    rw [Signature.under.eq_2 _ _ _ _ h] at ok
    contradiction
  | case3 goal σ t h =>
    rw [Signature.under.eq_3 _ _ _ t h] at ok
    obtain ⟨_,forward,c,_,rfl,_,f,x,_,typed,eq⟩ := preserve ok
    exact ⟨forward,c.mapType,.seq f x,by simp [Signature.under,Signature.ascribed,typed],eq⟩

-- Keep the immediate application even if its function is a lambda.
-- A later beta step can erase the evidence of which map was used.
def checkedLift (d : Ids) (s : Products) (σ : Signature) (goal lhs : Raw) : Option Raw := do
  let (actual,u) ← Signature.under (certify d s) σ goal lhs
  guard (run u [] = some [])
  return actual

theorem checkedLift_sound {d s σ goal lhs rhs} (ok : checkedLift d s σ goal lhs = some rhs) :
    Forward σ.env lhs rhs ∧ ∃ product v,
      Signature.under (Signature.ascribed product) σ goal rhs = some (rhs,v) ∧
      run v [] = some [] := by
  simp [checkedLift,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,checked,used,rfl⟩ := ok
  obtain ⟨forward,product,v,right,eq⟩ := under_preserves checked
  exact ⟨forward,product,v,right,by rw [eq]; exact used⟩

-- A set-level interpretation of this fragment. Generators can carry
-- data and need no reflexivity, symmetry or transitivity. The proof of
-- factorization below uses only their inhabitedness.
section
variable {A B : Type}

abbrev Transport (x y : A) := ∀ P : A → Type, P x → P y

def transport {x y : A} (e : x = y) : Transport x y := fun _ u => e ▸ u

theorem toEq {x y : A} (t : Transport x y) : x = y :=
  (t (fun z => PLift (x = z)) ⟨rfl⟩).down

variable (R : A → A → Type)

def Classes := Quot fun x y => Nonempty (R x y)

def classOf (x : A) : Classes R := Quot.mk _ x

def sound (x y : A) (edge : R x y) : Transport (classOf R x) (classOf R y) :=
  transport (Quot.sound ⟨edge⟩)

abbrev Respects (f : A → B) := ∀ x y, R x y → Transport (f x) (f y)

def descend (f : A → B) (h : Respects R f) : Classes R → B :=
  Quot.lift f (fun x y edge => edge.elim fun r => toEq (h x y r))

theorem representative (f : A → B) (h : Respects R f) (x : A) :
    descend R f h (classOf R x) = f x := rfl

-- The erased obligation is necessary as well as sufficient. A map
-- on classes satisfying the representative equation is uniquely fixed,
-- so its behavior cannot depend on the proof supplied to lift.
theorem factors (f : A → B) :
    Nonempty (Respects R f) ↔
      ∃ g : Classes R → B, (∀ x, g (classOf R x) = f x) ∧
        ∀ g' : Classes R → B, (∀ x, g' (classOf R x) = f x) → g' = g := by
  constructor
  · rintro ⟨h⟩
    refine ⟨descend R f h,representative R f h,fun g' e => ?_⟩
    funext q
    exact Quot.ind (β := fun t => g' t = descend R f h t) e q
  · rintro ⟨g,law,_⟩
    refine ⟨fun x y edge => transport ?_⟩
    rw [← law, ← law, toEq (sound R x y edge)]
end

#print axioms signatures
#print axioms representative
#print axioms factors
#print axioms operands
#print axioms Operands.apply
#print axioms Operands.inline_once
#print axioms preserve
#print axioms under_preserves
#print axioms checkedLift_sound
#print axioms matched
#print axioms uninstalled
#print axioms principal
#print axioms checked
end No.Quotient
