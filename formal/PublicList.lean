import PublicLower

/- Check and lower all local definitions against the same original
   display ports. Only the search for a reusable subexpression sees
   slots introduced by earlier definitions. -/
namespace No.PublicList
open SourceText (Problem)
open Record (Plan values)
open PublicExtend (Op plan Solved)
open Index (Ix)

abbrev Definitions := List (String × Ix)

def instantiate (ids : Array Nat) (e : Ix) : Ix :=
  Index.replace (fun i => .var (ids[i]?.getD 0)) e

def terms (d : Problem) (defs : Definitions) : Option Definitions := do
  let ids ← PublicNatural.ports d
  let ports := ids.toArray
  guard (defs.all fun p => p.2.fits d.query.args.length)
  let exprs := defs.map fun p => (p.1,instantiate ports p.2)
  guard (exprs.all fun p => p.2.fits d.plan.slots.length)
  return exprs

private def append (p : Plan) : Definitions → Option (List Op)
  | [] => some []
  | (_,e)::es => do
    let (ops,_) ← PublicLower.lower p e
    let q := plan p ops
    guard (q.slots.length ≤ 4096 ∧ q.gates.length ≤ 16384)
    let rest ← append q es
    return ops ++ rest

def lower (d : Problem) (defs : Definitions) : Option (List Op) := do
  guard (d.plan.slots.length ≤ 4096 ∧ d.plan.gates.length ≤ 16384)
  append d.plan (← terms d defs)

def Bounded (d : Problem) (defs : Definitions) (ws : List Nat) :=
  ∀ p ∈ defs, PublicLower.Bounded (2^d.plan.width) (values (Source.answer d.query ws)) p.2

variable {p : Plan} {ops : List Op} {d : Problem} {defs es : Definitions}
    {xs ys ws zs : List Nat}

private theorem appended (hit : append p es = some ops)
    (room : p.slots.length ≤ 4096 ∧ p.gates.length ≤ 16384) :
    PublicExtend.Valid p ops ∧
    ((plan p ops).slots.length ≤ 4096 ∧ (plan p ops).gates.length ≤ 16384) ∧
    ∀ e ∈ es, ∃ i, PublicNatural.port (plan p ops) e.2 = some i := by
  induction es generalizing p ops with
  | nil =>
    cases hit
    simp [room]
  | cons e es ih =>
    obtain ⟨⟨head,i⟩,step,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,fit,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rest,tail,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨ok,port,_⟩ := PublicLower.correct step
    obtain ⟨valid,size,all⟩ := ih tail (by simpa [guard] using fit)
    rw [PublicExtend.valid_append,PublicExtend.plan_append,List.forall_mem_cons]
    exact ⟨⟨ok,valid⟩,size,⟨i,PublicLower.stable port rest⟩,all⟩

private theorem lowered (hit : lower d defs = some ops) :
    ∃ es, terms d defs = some es ∧ append d.plan es = some ops ∧
      d.plan.slots.length ≤ 4096 ∧ d.plan.gates.length ≤ 16384 := by
  obtain ⟨_,room,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨es,read,run⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨es,read,run,by simpa [guard] using room⟩

theorem valid (hit : lower d defs = some ops) : PublicExtend.Valid d.plan ops := by
  obtain ⟨_,_,run,room⟩ := lowered hit
  exact (appended run room).1

theorem bounds (hit : lower d defs = some ops) :
    (plan d.plan ops).slots.length ≤ 4096 ∧ (plan d.plan ops).gates.length ≤ 16384 := by
  obtain ⟨_,_,run,room⟩ := lowered hit
  exact (appended run room).2.1

private theorem classified (read : terms d defs = some es) :
    (∀ e ∈ defs, e.2.fits d.query.args.length) ∧
    (∀ e ∈ es, e.2.fits d.plan.slots.length) ∧
    ∃ ids, PublicNatural.ports d = some ids ∧
      es = defs.map (fun e => (e.1,instantiate ids.toArray e.2)) := by
  simp [terms,Option.bind_eq_some_iff,guard] at read
  obtain ⟨ids,got,scope,fit,rfl⟩ := read
  refine ⟨fun e h => scope _ _ h,?_,_,got,rfl⟩
  intro e h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact fit _ _ hp

theorem names (read : terms d defs = some es) : es.map Prod.fst = defs.map Prod.fst := by
  obtain ⟨_,_,ids,_,rfl⟩ := classified read
  rw [List.map_map]
  rfl

private theorem fits_more {e : Ix} {n m : Nat} (h : e.fits n) (le : n ≤ m) : e.fits m := by
  induction e <;> simp_all [Ix.fits]
  omega

-- Each display reference becomes a single wire read. The arithmetic
-- in a displayed argument was already checked by the original plan.
private theorem display {e : Ix} {ids : List Nat} {bound : Nat}
    (same : Source.answer d.query ws = ids.map (values ws))
    (scope : e.fits d.query.args.length) :
    Index.eval (values ws) (instantiate ids.toArray e) =
      Index.eval (values (Source.answer d.query ws)) e ∧
    (PublicLower.Bounded bound (values ws) (instantiate ids.toArray e) ↔
      PublicLower.Bounded bound (values (Source.answer d.query ws)) e) := by
  induction e with
  | var i =>
    have len := congrArg List.length same
    simp [Source.answer] at len
    have lt : i < ids.length := by simp [Ix.fits] at scope; omega
    simp [instantiate,Index.replace,PublicLower.Bounded,Index.eval,same,values,lt]
  | lit => exact ⟨rfl,Iff.rfl⟩
  | add x y l r | mul x y l r =>
    simp only [Ix.fits,Bool.and_eq_true] at scope
    specialize l scope.1
    specialize r scope.2
    simp only [instantiate,Index.replace,PublicLower.Bounded,Index.eval] at *
    rw [l.1,r.1,l.2,r.2]
    exact ⟨rfl,Iff.rfl⟩

private theorem bound_iff (read : terms d defs = some es)
    (ready : Record.prepare d.plan xs = some ws) (pass : Record.check d.plan xs = true) :
    Bounded d defs ws ↔ ∀ e ∈ es, PublicLower.Bounded (2^d.plan.width) (values ws) e.2 := by
  obtain ⟨scope,_,ids,got,rfl⟩ := classified read
  have same := PublicNatural.answer got ready pass
  constructor
  · intro all e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact (display same (scope p hp)).2.mpr (all p hp)
  · intro all e he
    exact (display same (scope e he)).2.mp (all _ (List.mem_map_of_mem he))

private theorem complete (step : append p es = some ops) (solved : Solved p ws)
    (inside : ∀ e ∈ es, e.2.fits p.slots.length)
    (fits : ∀ e ∈ es, PublicLower.Bounded (2^p.width) (values ws) e.2) :
    ∃ zs, Solved (plan p ops) zs ∧ zs.take p.slots.length = ws := by
  induction es generalizing p ops ws with
  | nil =>
    cases step
    exact ⟨ws,by simpa using solved,by rw [← solved.length,List.take_length]⟩
  | cons e es ih =>
    obtain ⟨⟨head,i⟩,lowered,rest⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tail,run,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    have le := PublicExtend.le_slots p head
    obtain ⟨mid,live,same⟩ := PublicLower.complete lowered solved (fits _ List.mem_cons_self)
    have scope := (List.forall_mem_cons.mp inside).2
    have cost := (List.forall_mem_cons.mp fits).2
    obtain ⟨zs,ok,prefixEq⟩ := ih run live
      (fun e h => fits_more (scope e h) le)
      (fun e h => (PublicLower.transfer (scope e h) same).2.mpr (cost e h))
    rw [PublicExtend.plan_append]
    exact ⟨zs,ok,by rw [← same,← prefixEq,List.take_take,Nat.min_eq_left le]⟩

private theorem unique {slots : Record.Slots}
    (a : Record.Binds slots xs ws) (b : Record.Binds slots ys ws) : xs = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | constant _ ih => cases b; exact ih (by assumption)
  | variableSlot _ ih => cases b; exact congrArg (_ :: ·) (ih (by assumption))

theorem prefix_eq (hit : lower d defs = some ops) (ready : Record.prepare d.plan xs = some ws)
    (made : PublicExtend.project d.plan ops xs = some ys)
    (next : Record.prepare (plan d.plan ops) ys = some zs) :
    zs.take d.plan.slots.length = ws ∧ Record.check d.plan xs = true ∧
      Record.check (plan d.plan ops) ys = true := by
  obtain ⟨yes,rfl⟩ := (PublicExtend.project_iff (valid hit)).mp made
  obtain ⟨before,pass⟩ := PublicExtend.prepared (valid hit) next yes
  exact ⟨Option.some.inj (before.symm.trans ready),pass,yes⟩

theorem project_some (hit : lower d defs = some ops) :
    (PublicExtend.project d.plan ops xs).isSome ↔
      Record.check d.plan xs = true ∧ ∃ ws, Record.prepare d.plan xs = some ws ∧ Bounded d defs ws := by
  rw [PublicExtend.project_some (valid hit)]
  obtain ⟨es,read,step,room⟩ := lowered hit
  have scope := (classified read).2.1
  constructor
  · rintro ⟨ys,ok,rfl⟩
    obtain ⟨zs,b,r,_⟩ := Record.check_iff.mp ok
    have ready := Record.prepare_iff.mpr ⟨b,r⟩
    obtain ⟨orig,pass⟩ := PublicExtend.prepared (valid hit) ready ok
    refine ⟨pass,_,orig,(bound_iff read orig pass).mpr ?_⟩
    intro e mem
    obtain ⟨i,port⟩ := (appended step room).2.2 e mem
    have bounded := PublicLower.bounded port (ws:=zs) ⟨_,ready,ok⟩
    exact (PublicLower.transfer (scope e mem) rfl).2.mp bounded
  · rintro ⟨yes,ws,ready,fits⟩
    obtain ⟨zs,⟨ys,prepared,pass⟩,stored⟩ := complete step ⟨_,ready,yes⟩ scope
      ((bound_iff read ready yes).mp fits)
    have old := (PublicExtend.prepared (valid hit) prepared pass).1
    rw [stored] at old
    exact ⟨ys,pass,unique (Record.prepare_iff.mp old).1 (Record.prepare_iff.mp ready).1⟩

def results (es : Definitions) (ws : List Nat) :=
  es.map fun p => (p.1,Int.ofNat (Index.eval (values ws) p.2))

theorem results_eq (read : terms d defs = some es)
    (ready : Record.prepare d.plan xs = some ws) (pass : Record.check d.plan xs = true)
    (old : zs.take d.plan.slots.length = ws) :
    results es zs = results defs (Source.answer d.query ws) := by
  obtain ⟨scope,inside,ids,got,rfl⟩ := classified read
  rw [results,List.map_map,results]
  apply List.map_congr_left
  intro e h
  have eq := (PublicLower.transfer (limit:=2^d.plan.width) (inside _ (List.mem_map_of_mem h)) old).1
  exact congrArg (fun n => (e.1,Int.ofNat n))
    (eq.trans (display (bound:=2^d.plan.width) (PublicNatural.answer got ready pass) (scope e h)).1)

theorem ports (hit : lower d defs = some ops) :
    ∃ es, terms d defs = some es ∧
      ∀ e ∈ es, ∃ i, PublicNatural.port (plan d.plan ops) e.2 = some i := by
  obtain ⟨_,read,step,room⟩ := lowered hit
  exact ⟨_,read,(appended step room).2.2⟩

#print axioms valid
#print axioms bounds
#print axioms prefix_eq
#print axioms project_some
#print axioms results_eq
#print axioms ports
end No.PublicList
