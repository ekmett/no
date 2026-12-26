import PublicNatural

/- A named local is instantiated at the displayed arguments, including
   any aliases and computed expressions. It must already have a wire
   backed by the original plan. No new arithmetic is added. -/
namespace No.PublicNames
open SourceText (Problem)
open PublicValues (Claims Pins Distinct Matches)
open Record (values)

abbrev Definitions := List (String × Index.Ix)
abbrev Named := List (String × Int)

private def body (d : Problem) (e : Index.Ix) := Index.replace (Source.arguments d.query) e

def answer (d : Problem) (defs : Definitions) (ws : List Nat) : Named :=
  defs.map fun p => (p.1,Int.ofNat (Index.eval (values ws) (body d p.2)))

private def pin (d : Problem) (slots : Array (Option Nat)) (table : Std.HashMap String Int)
    (p : String × Index.Ix) : Option (Nat × Nat) := do
  guard (p.2.fits d.query.args.length)
  let z ← table[p.1]?
  let i ← PublicNatural.port d.plan (body d p.2)
  guard (slots[i]? = some none ∧ 0 ≤ z)
  return (i,z.toNat)

def translate (d : Problem) (defs : Definitions) (shown : Claims) (named : Named) :
    Option Pins := do
  guard ((defs.map Prod.fst).Nodup ∧ (named.map Prod.fst).Perm (defs.map Prod.fst))
  let visible ← PublicNatural.translate d shown
  let locals ← defs.mapM (pin d d.plan.slots.toArray (Std.HashMap.ofList named))
  let pins := visible ++ locals
  guard (Distinct pins)
  return pins

variable {d : Problem} {defs : Definitions} {shown : Claims} {named : Named}
  {pins : Pins} {xs ws : List Nat}

-- The declaration is interpreted in the same parameter environment
-- as the source predicate, even when an argument occurs twice.
theorem evaluated :
    answer d defs ws = defs.map fun p =>
      (p.1,Int.ofNat (Index.eval (values (Source.answer d.query ws)) p.2)) := by
  simp only [answer,body,Index.eval_replace,Source.quoted]

def lookup (d : Problem) (defs : Definitions) (ws : List Nat) : Option Named :=
  defs.mapM fun p => do
    guard (p.2.fits d.query.args.length)
    let i ← PublicNatural.port d.plan (body d p.2)
    return (p.1,Int.ofNat (values ws i))

theorem lookup_ok (ready : Record.prepare d.plan xs = some ws)
    (yes : Record.check d.plan xs = true) (got : lookup d defs ws = some named) :
    named = answer d defs ws := by
  unfold lookup at got
  induction defs generalizing named with
  | nil => cases got; rfl
  | cons p ps ih =>
    rw [List.mapM_cons] at got
    obtain ⟨v,head,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨vs,tail,got⟩ := Option.bind_eq_some_iff.mp got
    cases got
    obtain ⟨_,_,head⟩ := Option.bind_eq_some_iff.mp head
    obtain ⟨i,port,head⟩ := Option.bind_eq_some_iff.mp head
    cases head
    rw [ih tail,PublicNatural.correct ready yes port]
    rfl

def Satisfied (d : Problem) (defs : Definitions) (shown : Claims) (named : Named) : Prop :=
  ∃ xs ws, Record.prepare d.plan xs = some ws ∧
    Scalar.intermediates (values ws) d.formula ∧
    (∀ v R, Source.statement d.query (values ws) v R) ∧
    PublicNatural.Agrees shown d ws ∧ named.Perm (answer d defs ws)

private theorem entries (keys : (defs.map Prod.fst).Nodup)
    (same : (named.map Prod.fst).Perm (defs.map Prod.fst)) :
    named.Perm (answer d defs ws) ↔
      ∀ p ∈ defs, (Std.HashMap.ofList named)[p.1]? =
        some (Int.ofNat (Index.eval (values ws) (body d p.2))) := by
  have lookup (p : String × Int) (mem : p ∈ named) :
      (Std.HashMap.ofList named)[p.1]? = some p.2 := by
    apply Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true p.1) _ mem
    simpa only [List.Nodup,List.pairwise_map,beq_eq_false_iff_ne] using same.symm.nodup keys
  constructor
  · intro agree p mem
    exact lookup _ (agree.mem_iff.mpr (List.mem_map_of_mem mem))
  · intro ok
    let get := fun (k : String) => (k,(Std.HashMap.ofList named)[k]?.getD (0 : Int))
    have left : (named.map Prod.fst).map get = named := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id (l:=named)]
      apply List.map_congr_left
      intro p mem
      simp [get,lookup p mem]
    have right : (defs.map Prod.fst).map get = answer d defs ws := by
      rw [List.map_map,answer]
      apply List.map_congr_left
      intro p mem
      simp [get,ok p mem]
    rw [← left,← right]
    exact same.map get

private theorem locals_match (ready : Record.prepare d.plan xs = some ws)
    (pass : Record.check d.plan xs = true)
    (got : defs.mapM (pin d d.plan.slots.toArray (Std.HashMap.ofList named)) = some pins) :
    Matches pins ws ↔ ∀ p ∈ defs, (Std.HashMap.ofList named)[p.1]? =
      some (Int.ofNat (Index.eval (values ws) (body d p.2))) := by
  induction defs generalizing pins with
  | nil => cases got; simp [Matches]
  | cons p ps ih =>
    rw [List.mapM_cons] at got
    obtain ⟨v,head,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨vs,tail,got⟩ := Option.bind_eq_some_iff.mp got
    cases got
    simp only [Matches,List.forall_mem_cons]
    refine and_congr ?_ (ih tail)
    simp [pin,guard,Option.bind_eq_some_iff] at head
    obtain ⟨_,z,read,i,port,⟨_,pos⟩,rfl⟩ := head
    rw [read,← PublicNatural.correct ready pass port]
    simp only [Option.some.injEq]
    rw [← Int.ofNat_inj,Int.toNat_of_nonneg pos]
    exact eq_comm

theorem matched (hit : translate d defs shown named = some pins)
    (ready : Record.prepare d.plan xs = some ws) (pass : Record.check d.plan xs = true) :
    Matches pins ws ↔ PublicNatural.Agrees shown d ws ∧ named.Perm (answer d defs ws) := by
  simp [translate,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨⟨keys,same⟩,visible,hv,locals,hl,_,rfl⟩ := hit
  rw [entries keys same,← PublicNatural.matched hv ready pass,← locals_match ready pass hl]
  simp only [Matches,List.forall_mem_append]

theorem project_some (hit : translate d defs shown named = some pins)
    (valid : PublicValues.Valid d.plan pins) :
    (PublicValues.project d.plan pins xs).isSome = true ↔
      Record.check d.plan xs = true ∧ ∃ ws, Record.prepare d.plan xs = some ws ∧
        PublicNatural.Agrees shown d ws ∧ named.Perm (answer d defs ws) := by
  rw [PublicValues.project_some valid]
  apply and_congr_right
  intro pass
  exact exists_congr fun _ => and_congr_right fun ready => matched hit ready pass

theorem satisfied_iff {src text} (a : GoldRelation.Agrees src text d)
    (hit : translate d defs shown named = some pins) (valid : PublicValues.Valid d.plan pins) :
    Satisfied d defs shown named ↔ ∃ ys, Record.check (PublicValues.specialize d.plan pins) ys = true := by
  constructor
  · rintro ⟨xs,ws,ready,coherent,truth,same⟩
    have pass := (Source.exact a.certified ready (fun _ => False) (fun _ _ => False)).mpr
      ⟨coherent,truth _ _⟩
    have projected := (project_some hit valid).mpr ⟨pass,ws,ready,same⟩
    obtain ⟨ys,proj⟩ := Option.isSome_iff_exists.mp projected
    exact ⟨ys,((PublicValues.project_iff valid).mp proj).2⟩
  · rintro ⟨ys,ok⟩
    obtain ⟨xs,_,pass,ws,ready,same⟩ := (PublicValues.check_iff valid).mp ok
    have truth := fun v R => (Source.exact a.certified ready v R).mp pass
    exact ⟨xs,ws,ready,(truth (fun _ => False) (fun _ _ => False)).1,
      fun v R => (truth v R).2,(matched hit ready pass).mp same⟩

-- The order of claims is irrelevant. Their spelling and the original
-- result slots both matter, and the hidden operands still share one row.
#guard Id.run do
  let src := "p : nat -> nat -> type
p x y = lt total 9 & ne product 9
  where
    public total = add x y
    public product = mul x y
%query p X Y"
  let plan := "NO-NAT-1 256\nv\nv\nv\nadd 0 1 2\nk 9\nlt 2 3\nv\nmul 0 1 4\nne 4 3"
  let some (d,[],defs) := SourceText.namedProblemWith src plan [] | return false
  let claims := [("product",12),("total",7)]
  let some pins := translate d defs [] claims | return false
  let some ws := Record.prepare d.plan [3,4,7,12] | return false
  let q := PublicValues.specialize d.plan pins
  return pins == [(2,7),(4,12)] && lookup d defs ws == some claims.reverse &&
    PublicNatural.lookup d ws == some #[3,4] &&
    Record.check q [3,4] && Record.check q [4,3] && !(Record.check q [2,5]) &&
    (translate d defs [] [("total",7)]).isNone &&
    (translate d defs [] [("total",7),("total",7)]).isNone &&
    (translate d defs [] [("other",7),("product",12)]).isNone &&
    (translate d defs [] [("total",-7),("product",12)]).isNone &&
    (translate d [("copy",.var 0)] [(0,3)] [("copy",3)]).isNone &&
    (translate d [("unused",.mul (.var 0) (.var 0))] [] [("unused",9)]).isNone

#print axioms evaluated
#print axioms lookup_ok
#print axioms matched
#print axioms project_some
#print axioms satisfied_iff
end No.PublicNames
