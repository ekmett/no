import PublicList

/- Named results use the original display coordinates. The plan may
   grow a checked suffix for calculations that were previously unused.
   A fixed literal must agree without occupying a new witness slot. -/
namespace No.PublicNames
open SourceText (Problem)
open PublicValues (Claims Pins Distinct Matches)
open PublicExtend (plan Op)
open Record (values)

abbrev Definitions := PublicList.Definitions
abbrev Named := List (String × Int)

private def body (d : Problem) (e : Index.Ix) := Index.replace (Source.arguments d.query) e

def answer (d : Problem) (defs : Definitions) (ws : List Nat) : Named :=
  defs.map fun p => (p.1,Int.ofNat (Index.eval (values ws) (body d p.2)))

private def pin (p : Record.Plan) (slots : Array (Option Nat)) (table : Std.HashMap String Int)
    (e : String × Index.Ix) : Option (Nat × Nat) := do
  let z ← table[e.1]?
  guard (0 ≤ z)
  let i ← PublicNatural.port p e.2
  let slot ← slots[i]?
  guard (slot = none ∨ slot = some z.toNat)
  return (i,z.toNat)

def bindWith (d : Problem) (defs : Definitions) (ops : List Op) (shown : Claims) (named : Named) :
    Option Pins := do
  guard ((defs.map Prod.fst).Nodup ∧ (named.map Prod.fst).Perm (defs.map Prod.fst))
  let visible ← PublicNatural.translate d shown
  let terms ← PublicList.terms d defs
  let p := plan d.plan ops
  let slots := p.slots.toArray
  let locals ← terms.mapM (pin p slots (Std.HashMap.ofList named))
  guard (Distinct (visible ++ locals))
  return visible ++ locals.filter (fun x => slots[x.1]? == some none)

def translate (d : Problem) (defs : Definitions) (shown : Claims) (named : Named) :
    Option (List Op × Pins) := do
  let ops ← PublicList.lower d defs
  return (ops,← bindWith d defs ops shown named)

def lookup (d : Problem) (defs : Definitions) (ops : List Op) (zs : List Nat) : Option Named := do
  let terms ← PublicList.terms d defs
  let p := plan d.plan ops
  let read := values zs
  terms.mapM fun e => do
    let i ← PublicNatural.port p e.2
    return (e.1,Int.ofNat (read i))

def Satisfied (d : Problem) (defs : Definitions) (shown : Claims) (named : Named) : Prop :=
  ∃ xs ws, Record.prepare d.plan xs = some ws ∧
    Scalar.intermediates (values ws) d.formula ∧
    (∀ v R, Source.statement d.query (values ws) v R) ∧
    PublicList.Bounded d defs ws ∧
    PublicNatural.Agrees shown d ws ∧ named.Perm (answer d defs ws)

variable {d : Problem} {defs : Definitions} {shown : Claims} {named : Named}
  {ops : List Op} {pins : Pins} {xs ys ws zs : List Nat}

theorem translate_iff : translate d defs shown named = some (ops,pins) ↔
    PublicList.lower d defs = some ops ∧ bindWith d defs ops shown named = some pins := by
  simp [translate,Option.bind_eq_some_iff]

theorem covered (hit : translate d defs shown named = some (ops,pins)) :
    (named.map Prod.fst).Perm (defs.map Prod.fst) := by
  obtain ⟨_,ok⟩ := translate_iff.mp hit
  obtain ⟨_,checks,_⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at checks
  exact checks.2

theorem wellFormed (hit : translate d defs shown named = some (ops,pins)) :
    PublicExtend.Valid d.plan ops := PublicList.valid (translate_iff.mp hit).1

theorem bounds (hit : translate d defs shown named = some (ops,pins)) :
    (plan d.plan ops).slots.length ≤ 4096 ∧ (plan d.plan ops).gates.length ≤ 16384 :=
  PublicList.bounds (translate_iff.mp hit).1

theorem evaluated :
    answer d defs ws = defs.map fun p =>
      (p.1,Int.ofNat (Index.eval (values (Source.answer d.query ws)) p.2)) := by
  simp only [answer,body,Index.eval_replace,Source.quoted]

private theorem looked {p : Record.Plan} {es : Definitions}
    (ready : Record.prepare p ys = some zs) (pass : Record.check p ys = true)
    (got : es.mapM (fun e => do
      let i ← PublicNatural.port p e.2
      pure (e.1,Int.ofNat (values zs i))) = some named) :
    named = PublicList.results es zs := by
  induction es generalizing named with
  | nil => cases got; rfl
  | cons e es ih =>
    rw [List.mapM_cons] at got
    obtain ⟨v,head,rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨vs,tail,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨i,port,head⟩ := Option.bind_eq_some_iff.mp head
    cases head
    rw [ih tail,PublicNatural.correct ready pass port]
    rfl

theorem lookup_ok (lowered : PublicList.lower d defs = some ops)
    (ready : Record.prepare d.plan xs = some ws)
    (projected : PublicExtend.project d.plan ops xs = some ys)
    (next : Record.prepare (plan d.plan ops) ys = some zs)
    (got : lookup d defs ops zs = some named) : named = answer d defs ws := by
  obtain ⟨old,pass,ok⟩ := PublicList.prefix_eq lowered ready projected next
  obtain ⟨es,read,hit⟩ := Option.bind_eq_some_iff.mp got
  rw [looked next ok hit,PublicList.results_eq read ready pass old,evaluated]
  rfl

-- Every lowered definition can be read back on the extended plan,
-- even if the original predicate never mentioned it.
theorem lookup_complete (lowered : PublicList.lower d defs = some ops)
    (ready : Record.prepare d.plan xs = some ws)
    (projected : PublicExtend.project d.plan ops xs = some ys)
    (next : Record.prepare (plan d.plan ops) ys = some zs) :
    lookup d defs ops zs = some (answer d defs ws) := by
  obtain ⟨es,read,all⟩ := PublicList.ports lowered
  have existsValues : ∃ result, lookup d defs ops zs = some result := by
    unfold lookup
    rw [read]
    simp only [Option.bind_eq_bind,Option.bind_some]
    clear read
    induction es with
    | nil => exact ⟨[],rfl⟩
    | cons e es ih =>
      obtain ⟨i,hit⟩ := all e List.mem_cons_self
      obtain ⟨vs,tail⟩ := ih (List.forall_mem_cons.mp all).2
      rw [List.mapM_cons,hit,tail]
      exact ⟨_,rfl⟩
  obtain ⟨result,hit⟩ := existsValues
  rw [hit,lookup_ok lowered ready projected next hit]

private theorem entries (keys : (defs.map Prod.fst).Nodup)
    (same : (named.map Prod.fst).Perm (defs.map Prod.fst)) :
    named.Perm (PublicList.results defs ws) ↔
      ∀ p ∈ defs, (Std.HashMap.ofList named)[p.1]? =
        some (Int.ofNat (Index.eval (values ws) p.2)) := by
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
    have right : (defs.map Prod.fst).map get = PublicList.results defs ws := by
      rw [List.map_map,PublicList.results]
      apply List.map_congr_left
      intro p mem
      simp [get,ok p mem]
    rw [← left,← right]
    exact same.map get

-- A matching constant is already enforced by the slot binding. The
-- remaining results become literal slots in the projected record.
private theorem locals_match {p : Record.Plan}
    (ready : Record.prepare p ys = some zs)
    (pass : Record.check p ys = true)
    (got : defs.mapM (pin p p.slots.toArray (Std.HashMap.ofList named)) = some pins) :
    Matches (pins.filter (fun x => p.slots.toArray[x.1]? == some none)) zs ↔
      ∀ e ∈ defs, (Std.HashMap.ofList named)[e.1]? =
        some (Int.ofNat (Index.eval (values zs) e.2)) := by
  induction defs generalizing pins with
  | nil => cases got; simp [Matches]
  | cons e es ih =>
    rw [List.mapM_cons] at got
    obtain ⟨v,head,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨vs,tail,got⟩ := Option.bind_eq_some_iff.mp got
    cases got
    rw [List.forall_mem_cons,List.filter_cons,← ih tail]
    simp [pin,guard,Option.bind_eq_some_iff] at head
    obtain ⟨z,read,pos,i,port,slot,cell,valid,rfl⟩ := head
    rw [read,← PublicNatural.correct ready pass port]
    simp only [Option.some.injEq]
    have allowed : slot = none ∨ slot = some z.toNat := by grind
    rcases allowed with rfl | rfl
    · simp only [List.getElem?_toArray,cell,beq_self_eq_true,if_true,Matches,List.forall_mem_cons]
      rw [← Int.ofNat_inj,Int.toNat_of_nonneg pos]
      exact and_congr eq_comm Iff.rfl
    · have fixed := (Record.prepare_iff.mp ready).1.literal cell
      simp [cell,fixed,Int.toNat_of_nonneg pos]

theorem matched (hit : translate d defs shown named = some (ops,pins))
    (projected : PublicExtend.project d.plan ops xs = some ys)
    (ready : Record.prepare d.plan xs = some ws)
    (next : Record.prepare (plan d.plan ops) ys = some zs) :
    Matches pins zs ↔ PublicNatural.Agrees shown d ws ∧ named.Perm (answer d defs ws) := by
  obtain ⟨lowered,ok⟩ := translate_iff.mp hit
  obtain ⟨old,pass,yes⟩ := PublicList.prefix_eq lowered ready projected next
  obtain ⟨_,guarded,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at guarded
  obtain ⟨visible,view,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨es,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ps,locals,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  rw [← PublicList.names read] at guarded
  have same : PublicList.results es zs = answer d defs ws := by
    rw [PublicList.results_eq read ready pass old,evaluated]
    rfl
  rw [← same,entries guarded.1 guarded.2,← locals_match next yes locals,
    ← PublicNatural.matched_prefix view ready pass old]
  simp only [Matches,List.forall_mem_append]

def project (d : Problem) (ops : List Op) (pins : Pins) (xs : List Nat) := do
  let ys ← PublicExtend.project d.plan ops xs
  PublicValues.project (plan d.plan ops) pins ys

theorem project_some (hit : translate d defs shown named = some (ops,pins))
    (valid : PublicValues.Valid (plan d.plan ops) pins) :
    (project d ops pins xs).isSome ↔
      Record.check d.plan xs = true ∧ ∃ ws, Record.prepare d.plan xs = some ws ∧
        PublicList.Bounded d defs ws ∧
        PublicNatural.Agrees shown d ws ∧ named.Perm (answer d defs ws) := by
  have ext := (translate_iff.mp hit).1
  unfold project
  cases make : PublicExtend.project d.plan ops xs with
  | none =>
    have no := mt (PublicList.project_some (xs:=xs) ext).mpr (by simp [make])
    exact iff_of_false (by simp) (fun ⟨h,w,r,b,_⟩ => no ⟨h,w,r,b⟩)
  | some ys =>
    obtain ⟨yes,ws,ready,fit⟩ :=
      (PublicList.project_some ext).mp (Option.isSome_iff_exists.mpr ⟨_,make⟩)
    have pass := ((PublicExtend.project_iff (wellFormed hit)).mp make).1
    simp only [Option.bind_eq_bind,Option.bind_some,PublicValues.project_some valid,
      pass,yes,true_and]
    constructor
    · rintro ⟨zs,next,agrees⟩
      exact ⟨ws,ready,fit,(matched hit make ready next).mp agrees⟩
    · rintro ⟨vs,old,_,agree⟩
      obtain ⟨zs,b,r,_⟩ := Record.check_iff.mp pass
      have next := Record.prepare_iff.mpr ⟨b,r⟩
      exact ⟨zs,next,(matched hit make old next).mpr agree⟩

theorem satisfied_iff {src text} (a : GoldRelation.Agrees src text d)
    (hit : translate d defs shown named = some (ops,pins))
    (valid : PublicValues.Valid (plan d.plan ops) pins) :
    Satisfied d defs shown named ↔
      ∃ ys, Record.check (PublicValues.specialize (plan d.plan ops) pins) ys = true := by
  constructor
  · rintro ⟨xs,ws,ready,coherent,truth,same⟩
    have pass := (Source.exact a.certified ready (fun _ => False) (fun _ _ => False)).mpr
      ⟨coherent,truth _ _⟩
    have projected := (project_some hit valid).mpr ⟨pass,ws,ready,same⟩
    obtain ⟨zs,made⟩ := Option.isSome_iff_exists.mp projected
    obtain ⟨_,_,bound⟩ := Option.bind_eq_some_iff.mp made
    exact ⟨zs,((PublicValues.project_iff valid).mp bound).2⟩
  · rintro ⟨zs,ok⟩
    obtain ⟨ys,restored,pass,_⟩ := (PublicValues.check_iff valid).mp ok
    let xs := ys.take (d.plan.slots.count none)
    have ext : PublicExtend.project d.plan ops xs = some ys :=
      (PublicExtend.project_iff (wellFormed hit)).mpr ⟨pass,rfl⟩
    have sent : project d ops pins xs = some zs :=
      Option.bind_eq_some_iff.mpr ⟨ys,ext,(PublicValues.roundtrip valid).mpr restored⟩
    obtain ⟨checked,ws,ready,same⟩ :=
      (project_some hit valid).mp (Option.isSome_iff_exists.mpr ⟨_,sent⟩)
    have truth := fun v R => (Source.exact a.certified ready v R).mp checked
    exact ⟨xs,ws,ready,(truth (fun _ => False) (fun _ _ => False)).1,fun v R => (truth v R).2,same⟩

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
  let some ([],pins) := translate d defs [] claims | return false
  let some ws := Record.prepare d.plan [3,4,7,12] | return false
  let q := PublicValues.specialize d.plan pins
  return pins == [(2,7),(4,12)] && lookup d defs [] ws == some claims.reverse &&
    PublicNatural.lookup d ws == some #[3,4] &&
    Record.check q [3,4] && Record.check q [4,3] && !(Record.check q [2,5]) &&
    (translate d defs [] [("total",7)]).isNone &&
    (translate d defs [] [("total",7),("total",7)]).isNone &&
    (translate d defs [] [("other",7),("product",12)]).isNone &&
    (translate d defs [] [("total",-7),("product",12)]).isNone &&
    (translate d [("copy",.var 0)] [(0,3)] [("copy",3)]).isNone &&
    (translate d [("unused",.mul (.var 0) (.var 0))] [] [("unused",9)]).isSome

-- Both expressions are absent from the predicate. The second one
-- reuses the first sum, and the public literal needs no input field.
#guard Id.run do
  let src := "p : nat -> nat -> type
p x y = lt x y
  where
    public total = add x y
    public square = mul total total
    public fixed = 7
%query p X Y"
  let text := "NO-NAT-1 16\nv\nv\nlt 0 1"
  let some (d,[],defs) := SourceText.namedProblemWith src text [] | return false
  let answers := [("total",7),("square",49),("fixed",7)]
  let some (ops,pins) := translate d defs [] answers | return false
  let p := plan d.plan ops
  let some ws := Record.prepare p [3,4,7,49] | return false
  let q := PublicValues.specialize p pins
  return ops == [.add 0 1,.mul 2 2,.lit 7] && pins == [(2,7),(3,49)] &&
    lookup d defs ops ws == some answers &&
    project d ops pins [3,4] == some [3,4] && project d ops pins [3,5] == none &&
    Record.check q [2,5] && !(Record.check q [3,5]) &&
    (translate d defs [] [("total",7),("square",49),("fixed",8)]).isNone &&
    (translate d [("a",.lit 7),("b",.lit 7)] [] [("a",7),("b",7)]).isNone &&
    (translate d [("bad",.var 2)] [] [("bad",7)]).isNone

-- A final multiplication by zero cannot hide an overflowing square.
#guard Id.run do
  let src := "p : nat -> nat -> type
p x y = lt x y
  where
    public zero = mul (mul x x) 0
%query p X Y"
  let some (d,[],defs) :=
    SourceText.namedProblemWith src "NO-NAT-1 16\nv\nv\nlt 0 1" [] | return false
  let some (ops,pins) := translate d defs [] [("zero",0)] | return false
  return (project d ops pins [255,256]).isSome && Record.check d.plan [256,257] &&
    (project d ops pins [256,257]).isNone

#print axioms wellFormed
#print axioms covered
#print axioms bounds
#print axioms evaluated
#print axioms lookup_ok
#print axioms lookup_complete
#print axioms matched
#print axioms project_some
#print axioms satisfied_iff
end No.PublicNames
