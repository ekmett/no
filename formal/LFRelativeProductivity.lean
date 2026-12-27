import LFRelativeClosure

/- Ordinary synthesis can forget indices and the resource budget
   when testing necessary support. Every user family is keyed by its
   declaration slot, as in the relative LF absence checker. -/
namespace No.LFRelative.Productivity
set_option autoImplicit false
open Explicit (Raw)
open Horn (Clause)

-- The built-in natural and integer families are always available.
-- Sort declarations need no term producer. An unclassified conclusion
-- prevents a negative answer for the whole test.
private def result : Raw → Option (Option Nat)
  | .pi _ _ b => result b
  | .nat | .atom 0 | .universe => some none
  | t => (Absence.family t).map some

-- Retain dependencies only for a telescope consisting entirely of
-- explicit, non-erased arrows with rigid domains. Once the producer
-- is treated as a fact, no later premise can make it harder to use.
private def direct : Raw → List String → Option Bool
  | .pi q a b,tags => do
    if q = .zero ∨ tags.head? ≠ some "arrow" then return false
    match a with
    | .nat | .atom 0 => direct b tags.tail
    | .atom _ | .app .. =>
      guard (Absence.family a).isSome
      direct b tags.tail
    | _ => return false
  | _,_ => some true

-- Extra seeds can include comparison families. Their arguments
-- never need a proof in this approximation.
private def offer (seeds : List Nat) (ty : Raw) (tags : List String) :
    Option (List Clause) := do
  let keep ← direct ty tags
  let some i ← result ty | return []
  -- Parsed tags include binders nested in indices. Require every
  -- recorded tag to be an arrow so none can hide a later implicit.
  let needs := ((Horn.extract ty).map Clause.needs).getD []
  let rigid := keep && tags.all (· == "arrow")
  return [⟨if rigid then needs.filter (· ∉ seeds) else [],some i⟩]

private def collect (seeds : List Nat) : List (Raw × List String) → Option (List Clause)
  | [] => some []
  | (ty,tags)::rest => return (← offer seeds ty tags) ++ (← collect seeds rest)

-- Include all local hypotheses after the outer introductions,
-- independently of which slots are still live. Spelling information
-- can safely be omitted for a local function, making its result a fact.
def producers (s : Source) (localTags : Nat → List String) :=
  s.decls.map (fun d => (d.ty,d.binders)) ++
    (Eliminators.telescope s.goal).1.zipIdx.map (fun (p,i) => (p.2,localTags i))

def project (s : Source) (seeds : List Nat) (localTags : Nat → List String) :
    Option (List Clause × Nat) := do
  let some goal ← result s.goal | failure
  let cs ← collect seeds (producers s localTags)
  return (seeds.map (fun i => ⟨[],some i⟩) ++ cs,goal)

variable {ty : Raw} {tags : List String} {c : Clause} {cs : List Clause}
  {seeds : List Nat} {s : Source} {localTags : Nat → List String} {goal : Nat}

private theorem extracted (someHead : (result ty).isSome) (hit : Horn.extract ty = some c) :
    result ty = some c.out ∧ c.out.isSome := by
  induction ty generalizing c with
  | pi q a b _ ih =>
    rw [Horn.extract] at hit
    split at hit
    · contradiction
    obtain ⟨d,found,pass⟩ := Option.bind_eq_some_iff.mp hit
    have h := ih someHead found
    split at pass <;> cases pass <;> exact h
  | atom j =>
    rcases j with _|(_|(_|j)) <;> simp [result,Horn.extract,Absence.family] at someHead hit ⊢
    subst c; exact ⟨rfl,rfl⟩
  | app f x =>
    simp [result,Horn.extract,Absence.family] at someHead hit
    subst c
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp someHead
    simp [result,Absence.family,hi]
  | _ => simp [result,Horn.extract,Absence.family] at someHead hit

-- A producer retains the same conclusion and can lose prerequisites,
-- never gain them. This is the direction needed for negative evidence.
private def Weaker (c : Clause) (cs : List Clause) :=
  ∃ d ∈ cs, d.out = c.out ∧ d.needs ⊆ c.needs

private theorem one (made : offer seeds ty tags = some cs) :
    (∀ d ∈ cs, d.out.isSome) ∧
      ∀ c, Horn.extract ty = some c → Weaker c cs := by
  unfold offer at made
  obtain ⟨keep,_,next⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨out,head,h⟩ := Option.bind_eq_some_iff.mp next
  have valid : (result ty).isSome := by simp [head]
  cases out with
  | none =>
    cases h
    refine ⟨by simp,?_⟩
    intro c hit
    obtain ⟨eq,someOut⟩ := extracted valid hit
    rw [head] at eq
    rw [← Option.some.inj eq] at someOut
    contradiction
  | some i =>
    cases h
    refine ⟨by simp,?_⟩
    intro c hit
    have eq := Option.some.inj (head.symm.trans (extracted valid hit).1)
    refine ⟨_,List.mem_cons_self,eq,?_⟩
    simp only [hit,Option.map_some,Option.getD_some]
    split
    · exact fun _ member => (List.mem_filter.mp member).1
    simp

private theorem gathered {entries : List (Raw × List String)}
    (made : collect seeds entries = some cs) :
    (∀ d ∈ cs, d.out.isSome) ∧
      ∀ a ∈ entries.map Prod.fst, ∀ c, Horn.extract a = some c → Weaker c cs := by
  induction entries generalizing cs with
  | nil => cases made; simp
  | cons p rest ih =>
    obtain ⟨ty,tags⟩ := p
    simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at made
    obtain ⟨first,h,more,k,rfl⟩ := made
    obtain ⟨heads,decl⟩ := one h
    obtain ⟨later,tail⟩ := ih k
    refine ⟨List.forall_mem_append.mpr ⟨heads,later⟩,?_⟩
    intro a mem c hit
    rcases List.mem_cons.mp mem with rfl|member
    · obtain ⟨d,h,eq,sub⟩ := decl c hit
      exact ⟨d,List.mem_append_left _ h,eq,sub⟩
    obtain ⟨d,h,eq,sub⟩ := tail a member c hit
    exact ⟨d,List.mem_append_right _ h,eq,sub⟩

private theorem all_producers :
    (producers s localTags).map Prod.fst = Horn.obligations s := by
  simp [producers,Horn.obligations,List.map_map,Function.comp_def]
  exact (List.map_map (g:=Prod.snd) (f:=Prod.fst)).symm.trans (by simp)


variable {mark : Nat → Bool}

private theorem target (head : result ty = some (some goal)) (missing : mark goal) :
    Horn.terminal mark ty := by
  induction ty with
  | pi _ _ b _ ih => exact ih head
  | atom j =>
    rcases j with _|(_|(_|j)) <;> simp [result,Absence.family] at head
    subst j
    exact missing
  | app f x =>
    simp [result] at head
    change (Absence.family (.app f x)).any mark
    simp only [head,Option.any_some,missing]
  | _ => simp [result,Absence.family] at head

private theorem projected (made : project s seeds localTags = some (cs,goal)) :
    result s.goal = some (some goal) ∧ (∀ d ∈ cs, d.out.isSome) ∧
      ∀ c ∈ Horn.rules s, Weaker c cs := by
  unfold project at made
  obtain ⟨k,head,done⟩ := Option.bind_eq_some_iff.mp made
  cases k with
  | none => contradiction
  | some i =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at done
    obtain ⟨tail,hit,rfl,rfl⟩ := done
    obtain ⟨proper,good⟩ := gathered hit
    rw [all_producers] at good
    refine ⟨head,List.forall_mem_append.mpr ⟨by simp,proper⟩,?_⟩
    intro c mem
    obtain ⟨a,h,extract⟩ := List.mem_filterMap.mp mem
    obtain ⟨d,member,eq,sub⟩ := good a h c extract
    exact ⟨d,List.mem_append_right _ member,eq,sub⟩

-- Any closed table of live families suffices. A true mark denotes
-- absence. Recheck every original obligation, including every local.
theorem certificate (made : project s seeds localTags = some (cs,goal))
    (closed : ∀ c ∈ cs, Horn.Respects mark c) (missing : mark goal) :
    Horn.validate s mark := by
  obtain ⟨head,_,rules⟩ := projected made
  refine Horn.validate_iff.mpr ⟨?_,target head missing⟩
  intro c h
  obtain ⟨d,mem,eq,sub⟩ := rules c h
  rcases closed _ mem with ⟨j,need,off⟩ | ⟨j,out,on⟩
  · exact .inl ⟨j,sub need,off⟩
  · exact .inr ⟨j,eq.symm.trans out,on⟩

private theorem fixed (made : project s seeds localTags = some (cs,goal)) :
    ∀ c ∈ cs, Horn.Respects (Horn.strongest cs) c := by
  apply Horn.consistent.mpr
  intro bad
  exact Bool.noConfusion (bad.least (p:=fun x => x.isSome) (fun c h _ => (projected made).2.1 c h))

-- A successful finite spine check needs a productive family even
-- before any additional linear-use check is imposed.
theorem productive {t : Raw} {u : Usage.Flow} {expand : Bool}
    (made : project s seeds localTags = some (cs,goal))
    (typed : s.signature.check s.goal t expand = some u) :
    some goal ∈ Horn.closure cs := by
  by_cases present : some goal ∈ Horn.closure cs
  · exact present
  have missing : Horn.strongest cs goal := decide_eq_true present
  obtain ⟨safe,bad⟩ := Bool.and_eq_true_iff.mp (certificate made (fixed made) missing)
  exact False.elim (Absence.reject_check (List.all_eq_true.mp safe) bad typed)


-- A declined projection yields no certificate. Membership is only a
-- necessary condition, so a positive family never supplies a caller.
def missing (s : Source) (seeds : List Nat := [])
    (localTags : Nat → List String := fun _ => []) : Option Bool := do
  let (cs,k) ← project s seeds localTags
  return Horn.strongest cs k

theorem refuted {src : String} (parsed : parse src = some s)
    (negative : missing s seeds localTags = some true) (dag : String) :
    verify src dag = false := by
  obtain ⟨⟨cs,k⟩,made,hit⟩ := Option.bind_eq_some_iff.mp negative
  have absent : Horn.strongest cs k := Option.some.inj hit
  obtain ⟨safe,bad⟩ := Bool.and_eq_true_iff.mp (certificate made (fixed made) absent)
  exact Absence.reject parsed (List.all_eq_true.mp safe) bad dag

private def inspect (text : String) (seeds : List Nat := []) : Option Bool := do
  let s ← parse text
  guard (sourceMeter s).isOk
  missing s seeds

-- Productive and unseeded recursion, including duplicate premises,
-- alternative producers and outer locals.
#guard Id.run do
  let decls := "a : type\nb : type\ngo : a -o a -o b\nback : b -> a\n"
  let goal := "%synth result : b\n"
  let some seeded := parse (decls ++ "seed : a\n" ++ goal) | return false
  let term := Raw.app (.app (.atom 5) (.atom 7)) (.atom 7)
  return (seeded.signature.check seeded.goal term).isSome &&
    inspect (decls ++ goal) == some true &&
    inspect (decls ++ "apply : (a -o a) -o b\n" ++ goal) == some false &&
    inspect (decls ++ "seed : a\n" ++ goal) == some false &&
    inspect (decls ++ "%synth result : a -o b\n") == some false &&
    inspect (decls ++ goal) [0] == some false

-- Index equations are ignored. A fact for a different fiber is enough
-- to prevent a negative answer for the entire family.
#guard Id.run do
  let decls := "z : nat\no : nat\nk : nat\np : nat -> type\na : p z -o p o\nb : p o -o p z\n"
  let goal := "%synth result : p o\n"
  return inspect (decls ++ goal) == some true &&
    inspect (decls ++ "seed : p k\n" ++ goal) == some false

-- Only ordinary rigid arrows can keep a blocked prerequisite.
#guard Id.run do
  let test := fun ty => inspect ("a : type\nb : type\nf : " ++ ty ++ "\n%synth go : b\n")
  return test "a -o b" == some true &&
    test "{0 x : a} -> b" == some false &&
    test "{1 x : a} -> b" == some false &&
    test "0 x : a. b" == some false &&
    test "(a -o a) -o b" == some false &&
    test "nat -o b" == some false &&
    test "int -o b" == some false

-- The local function lacks an input. Missing visibility information
-- conservatively restores a producer. An unknown output declines.
#guard Id.run do
  let some s := parse "a : type\nb : type\n%synth go : (a -o b) -o b\n" | return false
  let some t := parse "a : type\nany : {0 x : type} -> x\n%synth result : a\n" | return false
  return (sourceMeter s).isOk && (sourceMeter t).isOk &&
    missing s [] (fun _ => ["arrow"]) == some true &&
    missing s == some false && (missing t).isNone

#print axioms certificate
#print axioms productive
#print axioms refuted
end No.LFRelative.Productivity
