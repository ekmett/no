import AdaptiveMask
import OpeningRows

/- One record and one set of reserve cells serve all queries to a table.
   Each released scalar combines the byte request and its reserve term.
   Correct execution of this sum is the interface to authenticate. -/
namespace No.MaskedWire
open PaddingMask WireOpening

variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {p : Rows}
  (s : Schedule F)

def selectors (p : Rows) : List (F × F) :=
  (Residual.active p.residuals).map fun row =>
    let r := Wiring.gather (fun _ => (0 : F)) row
    (r.add,r.mul)

-- The only correspondence required of the public schedule is the
-- ordered list of selector pairs, computed without the record.
private theorem prescribe (valid : s.Valid) (plan : s.active.map s.selectors = selectors p)
    (w : Nat → F) :
    ∃ data : Schedule.Data F, ∀ coins : s.Coins,
      s.active.map (s.table data coins) =
        (Residual.active p.residuals).map (Wiring.gather w) := by
  have unique := (List.nodup_append.mp (List.nodup_append.mp valid.domain.distinct).1).1
  have count := congrArg List.length plan
  simp only [selectors,List.length_map] at count
  obtain ⟨t,order⟩ := ForwardSweep.prescribe
    (rows := (Residual.active p.residuals).map (Wiring.gather w))
    unique (by rw [List.length_map,count])
  have sel : s.active.map s.selectors = s.active.map (fun x => ((t x).add,(t x).mul)) := by
    have rows := congrArg (List.map (fun r => (r.add,r.mul))) order
    rw [List.map_map,List.map_map] at rows
    rw [plan]
    refine Eq.trans ?_ rows.symm
    apply List.map_congr_left
    intro row h
    obtain ⟨g,_,lay⟩ := List.mem_filterMap.mp h
    cases g <;> simp [Wiring.layout] at lay
    all_goals subst row; rfl
  let data : Schedule.Data F := fun j x => match j with
    | .x => (t x).x
    | .y => (t x).y
    | .z => (t x).z
  refine ⟨data,fun coins => ?_⟩
  rw [← order]
  apply List.map_congr_left
  intro x hx
  rw [s.real_row valid data coins hx,List.map_inj_left.mp sel x hx]

def respond (r : Rows.Witness p) (cast : Nat → F) (coins : s.Coins) (u : F) : Reply F :=
  let reply := Rows.direct cast p s.n s.active u r.block
  let value := fun j k =>
    reply.get j +
      Opening.interpolate s.n (s.noise coins k) s.roots u
  ⟨value .x .x,value .y .y,value .z .z⟩

private theorem plain (valid : s.Valid) (r : Rows.Witness p) {q} (e : Air.Encoding F q)
    (data : Schedule.Data F)
    (order : s.active.map (s.table data (fun _ => 0)) =
      (Residual.active p.residuals).map (Wiring.gather (e.cast ∘ Record.values r.words)))
    {u : F} (away : u^s.n ≠ 1) (j : Extraction.Slot) :
    Rows.claims e.cast p s.n s.active u (Rows.direct e.cast p s.n s.active u r.block) j =
      Extraction.column (s.extend data (fun _ => 0)) j u := by
  have count := congrArg List.length order
  simp only [List.length_map] at count
  have len := valid.domain.length
  rw [Schedule.roots,List.append_assoc] at len
  have pad : s.n - s.active.length = (s.reserve ++ s.alignment).length := by
    rw [List.length_append] at len; omega
  let table := s.table data (fun _ => 0)
  have rows : (s.active ++ (s.reserve ++ s.alignment)).map table =
      RetainedOpening.table p.plan p.allow (e.cast ∘ Record.values r.words) s.n := by
    unfold Rows.residuals at count order
    rw [List.map_append,RetainedOpening.table,← count,pad]
    unfold table
    rw [order]
    apply congrArg (List.append _)
    apply List.map_eq_replicate_iff.mpr
    intro x hx
    rcases List.mem_append.mp hx with hit | hit
    · exact s.reserved_row valid data _ hit
    · exact s.alignment_row valid data _ hit
  have eq := Rows.replies r e count len table rows u
  rw [eq,Extraction.expected,← List.append_assoc,← Schedule.roots,Opening.eval _ _ valid.domain.roots away]
  cases j <;> rfl

-- The table is constructed from the plan and the record before taking
-- any coins or requests. Reserve and alignment rows have zero selectors.
theorem bridge (valid : s.Valid) (plan : s.active.map s.selectors = selectors p)
    (r : Rows.Witness p) {q} (e : Air.Encoding F q) :
    ∃ data : Schedule.Data F, ∀ coins : s.Coins,
      s.active.map (s.table data coins) =
        (Residual.active p.residuals).map (Wiring.gather (e.cast ∘ Record.values r.words)) ∧
      (∀ x, ∀ h : x ∈ s.reserve, s.table data coins x =
        Air.idle (coins (.x,⟨x,h⟩)) (coins (.y,⟨x,h⟩)) (coins (.z,⟨x,h⟩))) ∧
      (∀ x ∈ s.alignment, s.table data coins x = Air.idle 0 0 0) ∧
      ∀ u, u^s.n ≠ 1 → ∀ j,
        Rows.claims e.cast p s.n s.active u (respond s r e.cast coins u) j =
          Extraction.column (s.extend data coins) j u := by
  obtain ⟨data,order⟩ := prescribe s valid plan (e.cast ∘ Record.values r.words)
  refine ⟨data,fun coins => ⟨order coins,fun _ h => s.reserved_row valid data coins h,
    fun _ h => s.alignment_row valid data coins h,?_⟩⟩
  intro u away j
  have eq := plain s valid r e data (order _) away j
  have zero (k : Column) : s.noise (fun _ => 0) k = fun _ => 0 := by
    funext x
    simp [Schedule.noise]
  cases j with
  | add | mul => exact eq
  | x | y | z =>
    simp only [Rows.claims,RetainedOpening.claims,respond,Reply.get,Extraction.column,Schedule.extend,
      Extraction.gather,Schedule.table,zero] at eq ⊢
    have clean (k : Column) : (fun t => s.activeData data k t + 0) = s.activeData data k := by
      funext; grind
    rw [clean] at eq
    rw [Schedule.additive]
    grind

-- Public reconstruction in each direction. The second operation
-- subtracts the known affine offsets, leaving the masks in place.
def row (cast : Nat → F) (p : Rows) (u : F) (a : Reply F) : Air.Row F :=
  let c := Rows.claims cast p s.n s.active u a
  ⟨c .x,c .y,c .z,c .add,c .mul⟩

def recover (cast : Nat → F) (p : Rows) (u : F) (v : Air.Row F) : Reply F :=
  let bias := fun j => (Rows.query cast p s.n s.active u j).bias
  ⟨v.x - bias .x,v.y - bias .y,v.z - bias .z⟩

def joint (cast : Nat → F) (p : Rows) (view : Schedule F × List (Air.Row F)) :=
  (view,List.zipWith (recover s cast p) view.1.points view.2)

-- The actual observation uses the tape replies themselves. Each new
-- request may depend on every previous point and reconstructed row.
def observe (r : Rows.Witness p) (cast : Nat → F) (ask : Schedule.Observer F) (steps : Nat)
    (coins : s.Coins) :=
  let answer := respond s r cast coins
  let read := fun u => row s cast p u (answer u)
  let xs := s.branch ask read steps
  (({s with points := xs},xs.map read),xs.map answer)

omit [DecidableEq F] in
private theorem recover_all (cast : Nat → F) (p : Rows) (a : F → Reply F)
    (xs : List F) :
    List.zipWith (recover s cast p) xs (xs.map fun u => row s cast p u (a u)) = xs.map a := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    rw [List.map_cons,List.zipWith_cons_cons,List.map_cons,ih]
    have cancel (b x : F) : b + x - b = x := by grind
    simp [recover,row,Rows.claims,RetainedOpening.claims,Rows.query,Reply.get,cancel]

-- Joint counts for independent uniform coins, with the same reserve
-- throughout the run. The simulator uses only public inputs and coins.
theorem uniform (valid : s.Valid) (plan : s.active.map s.selectors = selectors p)
    (r : Rows.Witness p) {q} (e : Air.Encoding F q)
    (ask : Schedule.Observer F) (steps : Nat)
    (allCoins : List s.Coins) (once : allCoins.Nodup) (full : ∀ c, c ∈ allCoins) :
    (allCoins.map (observe s r e.cast ask steps)).Perm
      (allCoins.map (fun c => joint s e.cast p (s.adaptiveSim ask steps c))) := by
  obtain ⟨data,ordered⟩ := bridge s valid plan r e
  have same (c : s.Coins) :
      observe s r e.cast ask steps c = joint s e.cast p (s.adaptive ask steps data c) := by
    let answer := respond s r e.cast c
    let read := fun u => row s e.cast p u (answer u)
    let t := s.extend data c
    let xs := s.branch ask read steps
    have legal := s.branch_valid ask valid read steps
    have rows : xs.map read = xs.map t := by
      apply List.map_congr_left
      intro u hu
      apply Extraction.ext
      intro j
      have eq := (ordered c).2.2.2 u (legal.outside u hu) j
      cases j <;> exact eq
    have path : xs = s.branch ask t steps := s.replay ask read t steps rows
    change (({s with points := xs},xs.map read),xs.map answer) =
      joint s e.cast p ({s with points := s.branch ask t steps},(s.branch ask t steps).map t)
    rw [← path,← rows,joint]
    dsimp only
    rw [recover_all]
  rw [funext same]
  exact s.adaptive_uniform ask steps data valid allCoins once full (joint s e.cast p)

#print axioms bridge
#print axioms uniform
end No.MaskedWire
