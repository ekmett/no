import ContextCursor

/- The actual domain addresses propose a sequence of segments. Guessing
   a grouping or an object type confers no authority: revisit the entire
   binding with those instantiated patterns before accepting its scope. -/
namespace No.Stlc.Hoas.Contextual
open No.Core No.Coverage
open No.Coverage.Schedule (Plan)
open No.Coverage.Schedule.Source (Rows)
open No.Kernel (Grade)

-- Read object type shapes only, bounding both depth and expansion of a
-- shared graph. The cursor checks the base and arrow constructor roles.
private def shape (g : Rows) : Nat → Nat → Nat → Option (Tp × Nat)
  | 0,_,_ | _,0,_ => none
  | depth+1,left+1,i => do
    let some (f,b) := children g "app" i | return (.base,left)
    let (_,a) ← children g "app" f
    let (x,n) ← shape g depth left a
    let (y,k) ← shape g depth n b
    return (.arr x y,k)

private def hint (g : Rows) (d : Nat) : Option Tp := do
  let (_,ty) ← children g "app" d
  return (← shape g 256 32768 ty).1

-- Propose the outer context in de Bruijn order. Each entry carries
-- the actual domain address, prior to projection onto typing pairs.
private abbrev Slots := List (Grade × Nat)

private def gather (g : Rows) : Nat → Nat → Slots → Option Slots
  | 0,_,_ => none
  | fuel+1,ty,seen => do
    let row ← g[ty]?
    let ["pi",grade,_,_] := row.splitOn " " | failure
    let q ← match grade with
      | "0" => some Grade.zero
      | "1" => some Grade.one
      | "w" => some Grade.many
      | _ => none
    let (dom,rest) ← children g s!"pi {grade}" ty
    if (children g "arrow w" dom).isSome then return seen
    gather g fuel rest ((q,dom)::seen)

-- For a local evaluation the source is immediately above its typing
-- (self) or above both typing pairs (step). The subsequent exact field
-- comparison also checks the target and the preservation proof.
private def segments (g : Rows) : Slots → Option Path
  | [] => some []
  | [_] => none
  | (q,d)::(_,e)::rest => do
    let some (f,_) := children g "app" e
      | return .bind q (← hint g d) :: (← segments g rest)
    let (_,x) ← children g "app" f
    let (h,u) :: _ :: prior := rest | failure
    let a ← hint g u
    if g[x]? = some "var 3" then
      let _ :: _ :: earlier := prior | failure
      return .step a :: (← segments g earlier)
    return .value h a :: (← segments g prior)

structure Observed where
  plan : Plan
  roles : List String
  grade : Grade
  path : Path

structure Located where
  seen : Observed
  rows : Rows
  ty : Nat
  term : Nat

def locate (text name dag : String) : Option Located := do
  let p ← Coverage.Schedule.checkText text
  let (roles,q) ← Normalized.recognize p
  let footer::rest := (← EventText.tableBody "NO-LF-1" dag 1048576).reverse | failure
  let ["bind",_,t,m] := footer.splitOn " " | failure
  let ty ← EventText.number t
  let tm ← EventText.number m
  guard (footer = s!"bind {name} {ty} {tm}")
  let g := rest.reverse
  let bs ← segments g (← gather g 256 ty [])
  guard (accepted p roles bs)
  let (claim,body) ← focus p g 0 ty tm (telescope p roles bs)
  return ⟨⟨p,roles,q,bs⟩,g,claim,body⟩

def check (text name dag : String) := (locate text name dag).map Located.seen

structure Bound (text name dag : String) (x : Observed) : Prop where
  plan : Coverage.Schedule.checkText text = some x.plan
  recognized : Normalized.recognize x.plan = some (x.roles,x.grade)
  declarations : accepted x.plan x.roles x.path
  cursor : ∃ g, ∃ ty tm : Nat, EventText.tableBody "NO-LF-1" dag 1048576 =
    some (g ++ [s!"bind {name} {ty} {tm}"]) ∧
    Cursor x.plan g 0 ty tm (telescope x.plan x.roles x.path)

theorem located {text name dag z} (hit : locate text name dag = some z) :
    Bound text name dag z.seen ∧ ∃ ty tm : Nat,
      EventText.tableBody "NO-LF-1" dag 1048576 =
        some (z.rows ++ [s!"bind {name} {ty} {tm}"]) ∧
      focus z.seen.plan z.rows 0 ty tm (telescope z.seen.plan z.seen.roles z.seen.path) =
        some (z.ty,z.term) := by
  unfold locate at hit
  obtain ⟨p,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨roles,q⟩,model,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨lines,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  next footer rest rows =>
    split at hit <;> try contradiction
    simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨ty,_,tm,_,row,_,_,bs,_,scopedOk,a,b,seen,rfl⟩ := hit
    have body : EventText.tableBody "NO-LF-1" dag 1048576 =
        some (rest.reverse ++ [s!"bind {name} {ty} {tm}"]) := by
      rw [read,← List.reverse_reverse lines,rows,row]; simp
    exact ⟨⟨ok,model,scopedOk,rest.reverse,ty,tm,body,
      visited (Option.isSome_iff_exists.mpr ⟨_,seen⟩)⟩,ty,tm,body,seen⟩

theorem checked {text name dag x} (hit : check text name dag = some x) :
    Bound text name dag x := by
  obtain ⟨_,atRow,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (located atRow).1

variable {text name dag : String} {x : Observed}

private theorem earlier (p : Plan) (roles) (inner outer : Path) :
    ∃ tail, telescope p roles (inner ++ outer) = telescope p roles outer ++ tail := by
  induction inner with
  | nil => exact ⟨[],by simp⟩
  | cons s inner ih =>
    obtain ⟨after,eq⟩ := ih
    rw [List.cons_append,telescope,eq,List.append_assoc]
    exact ⟨_,rfl⟩

-- Tie the very same specialization to all field positions inside
-- a block. Inner binders do not shift the levels of older parameters.
theorem Bound.segment (h : Bound text name dag x) {inner outer : Path} {s : Segment}
    (pos : x.path = inner ++ s :: outer) :
    let n := (telescope x.plan x.roles outer).length
    ∃ g, ∃ ty tm : Nat, ∃ (b : Coverage.Schedule.Schema) (σ : Sub),
      EventText.tableBody "NO-LF-1" dag 1048576 = some (g ++ [s!"bind {name} {ty} {tm}"]) ∧
      b ∈ x.plan.world ∧
      (∀ i, i < b.parameters → ∃ a, σ i = quoteTp x.roles a) ∧
      (∀ i, σ (b.parameters+i) = .var (n+i)) ∧
      OpenBlocks.instantiate b σ = fields x.plan x.roles n s ∧
      ∀ (i : Nat) q d, (OpenBlocks.instantiate b σ)[i]? = some (q,d) →
        Coverage.Schedule.Source.At g x.plan.names (n+i) ⟨.named,q,.pattern d⟩ := by
  intro n
  obtain ⟨g,ty,tm,read,cursor⟩ := h.cursor
  obtain ⟨b,σ,mem,params,refs,eq⟩ := installed h.declarations (b:=s) (by simp [pos]) n
  obtain ⟨tail,endEq⟩ := earlier x.plan x.roles inner (s :: outer)
  rw [pos,endEq,telescope] at cursor
  refine ⟨g,ty,tm,b,σ,read,mem,params,refs,eq,?_⟩
  intro i q d hit
  rw [eq] at hit
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  have slot := cursor.slot (i:=n+i) (q:=q) (x:=d) (by
    rw [List.getElem?_append_left, List.getElem?_append_right (by unfold n; omega)]
    · simpa [n] using hit
    · rw [List.length_append]; unfold n at *; omega)
  simpa using slot

-- The graph discharges the context premise. The canonical derivations,
-- permission for each evaluated local leaf and successful usage of the
-- input remain explicit hypotheses of preservation.
theorem preserved {m v a} {bits : Usage.Env} {rest : Levels.Levels}
    (hit : check text name dag = some x)
    (bound : bits.length ≤ (Levels.keys (physical x.plan x.roles x.path)).length)
    (e : EvalAt (OpenBlocks.dest (targets x.path)) m v) (d : Of (types x.path) m a)
    (licensed : e.Licensed (OpenBlocks.granted (targets x.path)))
    (input : Levels.exec (layout (grades x.path)) (project x.grade (proof d))
      (initial (grades x.path) bits) = some rest) :
    ∃ ty ∈ x.plan.axes, ∃ table, ∃ out : Of (types x.path) v a,
      OpenBlocks.AdmittedAt x.plan x.roles (grades x.path) table (types x.path) (targets x.path) ∧
      Normalized.Supplied x.plan x.roles (grades x.path) (types x.path) table (targets x.path) ∧
      Pres e d out ∧
      Normalized.Derives x.plan ty x.roles table x.grade (grades x.path) (types x.path)
        (targets x.path) (ScopedPremise.row x.roles table e d) (quoteOf x.roles table out) ∧
      Levels.exec (layout (grades x.path)) (project x.grade (proof out))
        (initial (grades x.path) bits) = some rest := by
  have read := checked hit
  have world := (Bool.and_eq_true_iff.mp read.declarations).2
  rw [(projects _ _ _).bits] at bound
  obtain ⟨ty,mem,_,table,out,installed,_,post,_,_,_,executed,_,used,_,supplied⟩ :=
    Normalized.certified read.plan read.recognized world bound e d licensed input
  exact ⟨ty,mem,table,out,installed,supplied,post,executed,used⟩

#print axioms Bound.segment
#print axioms preserved
#print axioms checked
end No.Stlc.Hoas.Contextual
