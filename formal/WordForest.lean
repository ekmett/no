import WordRelate

/- Fold over original signed links, keeping each position ID. The
   orientation of each link comes from the sizes before that link.
   Observation ports are independent of the choice of representative. -/
namespace No.WordPool.Links
open AffineView AffineView.Projection SharedCalc.Pooled Centered Views Project

variable {h : Hash} {s t : Store} {ids : List Nat} {tree fresh : Tree} {a : Projection.State}
    {f : Forest} {m : Nodes} {i k n : Nat} {v : View} {w : Word} {e : Equation}

private theorem Path.missing (p : Path s m i k v n) (miss : m i = none) : k = i := by
  cases p
  · rfl
  · next take _ _ => exact absurd (by simp [get,miss,singleton]) take

private theorem prepared_keys (tree : Tree) (x y i) :
    ((prepare tree x y).nodes i).isSome ↔ (tree.nodes i).isSome ∨ i=x ∨ i=y := by
  by_cases a : i=x <;> by_cases b : i=y <;> simp [prepare,ensure,a,b]

private theorem attached_keys (m : Nodes) (x y b w i) :
    (attach m x y b w i).isSome ↔ (m i).isSome ∨ i=x ∨ i=y := by
  by_cases a : i=x <;> by_cases c : i=y <;> simp [attach,a,c] <;> split <;> rfl

theorem merge_keys {l : Link} {report} (called : merge h s tree l = some (report,fresh,t)) (i) :
    (fresh.nodes i).isSome ↔ (tree.nodes i).isSome ∨ i=l.x ∨ i=l.y := by
  rw [merge] at called
  split at called
  · cases tested : cycle h s tree.pins l with
    | none => simp [tested] at called
    | some pair =>
      obtain ⟨ps,u⟩ := pair
      cases ps <;> simp [tested] at called <;> obtain ⟨_,rfl,_⟩ := called <;> exact prepared_keys ..
  cases turn : reverse (prepare tree l.x l.y).nodes l.x l.y with
  | false =>
    simp [turn,orient] at called
    obtain ⟨_,rfl,_⟩ := called
    simp only [attached_keys,prepared_keys]
    grind
  | true =>
    cases rev : inverse h s l.reflected l.offset with
    | none => simp [turn,orient,rev] at called
    | some pair =>
      obtain ⟨w,v⟩ := pair
      simp [turn,orient,rev] at called
      obtain ⟨_,rfl,_⟩ := called
      simp only [attached_keys,prepared_keys]
      grind

theorem relate_keys (ok : Tracks s tree.nodes f ids) (live : History h s)
    (room : s.values.size + allowance ids ≤ radix) (x : e.x ∈ ids) (y : e.y ∈ ids)
    (offset : Live s w e.view.offset) {report}
    (call : relate h s tree ids.length.log2 (encode e w) = some (report,fresh,t)) (j : Nat) :
    (fresh.nodes j).isSome ↔ (tree.nodes j).isSome ∨ j = f.root e.x ∨ j = f.root e.y := by
  unfold allowance at room
  obtain ⟨v,t,resolve,_,_⟩ := resolve_ok ok live (by omega) x y offset
  simp only [relate,resolve,bind,Option.bind] at call
  exact merge_keys call j

def chosen (ids : List Nat) : Projection.State → List Equation → List Step
  | _,[] => []
  | st,e::es =>
    let link := induced ids st e
    link :: chosen ids (Projection.advance st link) es

theorem original (ids st es) : (chosen ids st es).map Prod.fst = es := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih => simp [chosen,ih,induced]

def Known (ids : List Nat) (es : List Equation) :=
  ∀ e ∈ es, e.x ∈ ids ∧ e.y ∈ ids

theorem Known.covers {es} (known : Known ids es) (st) : Covers ids (chosen ids st es) :=
  fun _ hit => known _ (by rw [← original ids st es];exact List.mem_map_of_mem hit)

def Loaded (s : Store) : List Link → List Equation → Prop
  | [],[] => True
  | l::ls,e::es => l = encode e l.offset ∧ Live s l.offset e.view.offset ∧ Loaded s ls es
  | _,_ => False

theorem Loaded.kept {ls es} (ok : Loaded s ls es) (old : Preserves s.values t.values) :
    Loaded t ls es := by
  induction ls generalizing es with
  | nil => cases es <;> exact ok
  | cons l ls ih =>
    cases es <;> try contradiction
    exact ⟨ok.1,ok.2.1.kept old,ih ok.2.2⟩

private theorem impossible (bad : a.pins = none) (rest : List Step) :
    (rest.foldl Projection.advance a).pins = none := by
  induction rest generalizing a with
  | nil => exact bad
  | cons p rest ih =>
    apply ih
    simp only [Projection.advance,Projection.State.link,bad,remember]
    split <;> try rfl
    split <;> split <;> rfl

def run (h : Hash) (fuel : Nat) :
    Store → Tree → List Link → Option (Option Tree × Store)
  | s,tree,[] => some (some tree,s)
  | s,tree,l::ls => do
    let (result,next,t) ← relate h s tree fuel l
    match result with
    | .error _ => return (none,t)
    | .ok _ => run h fuel t next ls

def Indexed (tree : Tree) (ids : List Nat) :=
  ∀ i, (tree.nodes i).isSome ↔ i ∈ ids

def Finished (s : Store) (ids : List Nat) (state : Projection.State) : Option Tree → Prop
  | none => state.pins = none
  | some tree => Describes s ids tree state ∧ Indexed tree ids

-- At every prefix an original position is either installed already
-- or still appears in the unsolved input. No representative becomes
-- a substitute for the original position in this accounting.
def Scheduled (tree : Tree) (ids : List Nat) (es : List Equation) :=
  ∀ i, i ∈ ids ↔ (tree.nodes i).isSome ∨ ∃ p ∈ es, i = p.x ∨ i = p.y

private theorem Scheduled.next {es} (plan : Scheduled tree ids (e::es))
    (ok : Tracks s tree.nodes f ids) (stable : Stable f ids)
    (x : e.x ∈ ids) (y : e.y ∈ ids)
    (keys : ∀ i, (fresh.nodes i).isSome ↔
      (tree.nodes i).isSome ∨ i = f.root e.x ∨ i = f.root e.y) :
    Scheduled fresh ids es := by
  have self (i : Nat) (hit : i ∈ ids) : (tree.nodes i).isSome ∨ f.root i = i := by
    obtain ⟨n,path,_⟩ := ok.path i hit
    cases empty : tree.nodes i
    · exact Or.inr (path.missing empty)
    · exact Or.inl rfl
  have first := self _ x
  have second := self _ y
  intro i
  rw [keys]
  constructor
  · intro hit
    rcases (plan i).mp hit with prior|⟨p,h,eq⟩
    · exact .inl (.inl prior)
    rcases List.mem_cons.mp h with rfl|hs
    · grind
    exact Or.inr ⟨p,hs,eq⟩
  · rintro ((installed|rfl|rfl)|⟨p,h,eq⟩)
    · exact (plan i).mpr (.inl installed)
    · exact (stable _ x).1
    · exact (stable _ y).1
    · exact (plan i).mpr (.inr ⟨p,List.mem_cons_of_mem _ h,eq⟩)

private theorem process (live : History h s) {before : List Step} {ls} {es : List Equation}
    (room : s.values.size + es.length * allowance ids ≤ radix)
    (cover : Covers ids before) (ok : Describes s ids tree (Projection.build before))
    (plan : Scheduled tree ids es) (known : Known ids es) (loaded : Loaded s ls es) :
    let a := Projection.build before
    ∃ result t, run h ids.length.log2 s tree ls = some (result,t) ∧
      Growth h s t (es.length * allowance ids) ∧
      Finished t ids ((chosen ids a es).foldl Projection.advance a) result := by
  induction es generalizing before s tree ls with
  | nil =>
    cases ls <;> try contradiction
    exact ⟨some tree,s,rfl,Growth.refl live _,ok,fun i => by simpa using (plan i).symm⟩
  | cons e es ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨enc,offset,rest⟩ := loaded
      obtain ⟨x,y⟩ := known e List.mem_cons_self
      have stable := (ready cover).stable
      let a := Projection.build before
      let p := induced ids a e
      have amount : (e::es).length * allowance ids = allowance ids + es.length * allowance ids := by
        rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      rw [amount] at room ⊢
      obtain ⟨report,fresh,t,called,grow,result⟩ := relate_ok ok stable live (by omega) x y offset
      have keys := relate_keys ok.tracks live (by omega) x y offset called
      have start : relate h s tree ids.length.log2 l = some (report,fresh,t) := by
        rw [enc];exact called
      have count := grow.limit
      cases report with
      | error _ =>
        refine ⟨none,t,by simp [run,start],⟨grow.live,grow.same,grow.monotone,by omega,
          grow.rewind⟩,?_⟩
        exact impossible result (chosen ids (Projection.advance a p) es)
      | ok child =>
        have extend : Covers ids (before ++ [p]) := by
          intro q mem
          rcases List.mem_append.mp mem with prior|last
          · exact cover _ prior
          · obtain rfl := List.mem_singleton.mp last
            exact ⟨x,y⟩
        have add : Projection.build (before ++ [p]) = Projection.advance a p := by
          simp [a,Projection.build]
        obtain ⟨out,u,next,more,finished⟩ := ih grow.live (by omega) extend
          (by rw [add];exact result.2) (plan.next ok.tracks stable x y keys)
          (fun q hit => known q (List.mem_cons_of_mem _ hit)) (rest.kept grow.same)
        rw [add] at finished
        exact ⟨out,u,by simp [run,start,next],grow.compose more,finished⟩

def empty : Tree := ⟨fun _ => none,[]⟩

theorem execute (live : History h s) {ls} {es : List Equation} (distinct : ids.Nodup)
    (room : s.values.size + es.length * allowance ids ≤ radix)
    (ports : ∀ i, i ∈ ids ↔ ∃ p ∈ es, i = p.x ∨ i = p.y) (loaded : Loaded s ls es) :
    let chosen := chosen ids Projection.initial es
    Covers ids chosen ∧ chosen.map Prod.fst = es ∧
      ∃ result t, run h ids.length.log2 s empty ls = some (result,t) ∧
        Growth h s t (es.length * allowance ids) ∧ Finished t ids (Projection.build chosen) result := by
  have known : Known ids es := fun e hit =>
    ⟨(ports _).mpr ⟨e,hit,.inl rfl⟩,(ports _).mpr ⟨e,hit,.inr rfl⟩⟩
  have plan : Scheduled empty ids es := fun i => by simp [empty,ports i]
  have model : Describes s ids empty Projection.initial := ⟨Tracks.initial distinct,[],rfl,trivial⟩
  exact ⟨known.covers _,original ..,process live room (before:=[]) (by simp [Covers])
    model plan known loaded⟩

theorem rejected {steps : List Step} (cover : Covers ids steps)
    (bad : (Projection.build steps).pins = none) (w : Assignment) :
    ¬ ∀ e ∈ steps, e.1.holds w := by
  intro ok
  obtain ⟨_,_,call,_⟩ := (Projection.reconstruct cover (fun _ => .unrestricted) w).mp
    ⟨ok,fun i _ => Domain.full (w i)⟩
  simp [Projection.project,bad] at call

-- Every lookup outside the edge positions is still the identity.
private theorem untouched {steps} (cover : Covers ids steps) (miss : i ∉ ids) :
    let f := (Projection.build steps).forest
    f.root i = i ∧ f.view i = View.identity := by
  suffices aux : ∀ ps : List Step, Covers ids ps.reverse →
      let f := (Projection.build ps.reverse).forest
      f.root i = i ∧ f.view i = View.identity by
    simpa using aux steps.reverse (by simpa)
  intro ps
  induction ps with
  | nil => exact fun _ => ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [List.reverse_cons]
    intro valid
    have prior : Covers ids ps.reverse := fun _ hit => valid _ (List.mem_append_left _ hit)
    obtain ⟨left,right⟩ := valid p (by simp)
    let f := (Projection.build ps.reverse).forest
    have stable := (ready prior).stable
    have a := (stable _ left).1
    have b := (stable _ right).1
    let edge := (f.edgeAt p.1).orient p.2
    have inside : edge.x ∈ ids := by
      unfold edge Equation.orient
      split <;> first | exact a | exact b
    obtain ⟨root,view⟩ := ih prior
    have diff : i ≠ edge.x := fun eq => miss (eq.symm ▸ inside)
    change ((Projection.build (ps.reverse ++ [p])).forest.root i = i ∧ _)
    have expand : Projection.build (ps.reverse ++ [p]) = (Projection.build ps.reverse).link edge := by
      simp [Projection.build,Projection.advance,edge,f]
    rw [expand]
    simp only [Projection.State.link,Forest.join]
    split
    · exact ⟨root,view⟩
    · simp [Forest.attach,root,view,diff]

def query (h : Hash) (nodes : Nodes) (fuel : Nat) :
    Store → List Nat → Option (Coordinates × Store)
  | s,[] => some (⟨id,fun _ => false,fun _ => single 0⟩,s)
  | s,i::tail => do
    let (r,b,w,t) ← find h s nodes fuel i
    let (rest,v) ← query h nodes fuel t tail
    return (⟨fun j => if j = i then r else rest.root j,
      fun j => if j = i then b else rest.reflected j,
      fun j => if j = i then w else rest.offset j⟩,v)

private def partialView (f : Forest) (wire : Nat → Word) (positions : List Nat) : Coordinates :=
  ⟨fun i => if i ∈ positions then f.root i else i,
   fun i => if i ∈ positions then (f.view i).reflected else false,wire⟩

private theorem query_ok (ok : Tracks s m f ids) (live : History h s) {positions : List Nat}
    (room : s.values.size + positions.length * ids.length.log2 ≤ radix)
    (within : ∀ i ∈ positions, i ∈ ids) :
    ∃ wire t, query h m ids.length.log2 s positions = some (partialView f wire positions,t) ∧
      Located t wire f positions ∧ Growth h s t (positions.length * ids.length.log2) := by
  induction positions generalizing s with
  | nil => exact ⟨fun _ => single 0,s,rfl,by simp [Located],Growth.refl live _⟩
  | cons i ps ih =>
    rw [List.length_cons,Nat.succ_mul] at room ⊢
    obtain ⟨w,t,n,first,held,grow,_,bound⟩ :=
      ok.read live (by omega) (within i List.mem_cons_self)
    have size := grow.limit
    obtain ⟨wire,u,rest,seen,more⟩ := ih (ok.kept grow.same) grow.live (by omega)
      (fun j hit => within j (List.mem_cons_of_mem _ hit))
    let next := fun j => if j = i then w else wire j
    have total := grow.compose more
    refine ⟨next,u,?_,?_,total.live,total.same,total.monotone,
      Nat.le_trans total.limit (by omega),total.rewind⟩
    · simp only [query,first,rest,bind,Option.bind,pure,partialView,next]
      congr 3 <;> funext j <;> by_cases eq : j = i <;> simp [eq]
    · intro j hit
      by_cases eq : j = i
      · subst j;simpa [next] using held.kept more.same
      · exact (show next j = wire j by simp [next,eq]).symm ▸
          seen j ((List.mem_cons.mp hit).resolve_left eq)

theorem located {steps} (cover : Covers ids steps) (ok : Tracks s m (Projection.build steps).forest ids)
    (live : History h s) (room : s.values.size + ids.length * ids.length.log2 ≤ radix) :
    let f := (Projection.build steps).forest
    ∃ wire t, query h m ids.length.log2 s ids = some (locations f wire,t) ∧
      Located t wire f ids ∧ Growth h s t (ids.length * ids.length.log2) := by
  obtain ⟨wire,t,call,seen,more⟩ := query_ok ok live room (fun _ hit => hit)
  refine ⟨wire,t,?_,seen,more⟩
  rw [call]
  unfold partialView locations
  congr 3 <;> funext i <;> by_cases hit : i ∈ ids
  · simp [hit]
  · simp [hit,(untouched cover hit).1]
  · simp [hit]
  · simp [hit,(untouched cover hit).2,View.identity]

private theorem saved_length {ws xs} (ok : Saved s ws xs) : ws.length = xs.length := by
  induction ws generalizing xs with
  | nil => cases xs <;> first | contradiction | rfl
  | cons p ws ih =>
    cases xs <;> try contradiction
    simp [ih ok.2.2]

-- Query each position once to give the live projection its inputs.
-- This bounds a complete snapshot. A consumer may instead request the
-- same coordinates on demand and need fewer visits.
theorem projected {steps} (cover : Covers ids steps)
    (ok : Describes s ids tree (Projection.build steps)) (live : History h s)
    {d rx} (inputs : Sources s rx d ids)
    (room : s.values.size + ids.length * ids.length.log2 + slots d ids +
      2 * tree.pins.length ≤ radix) :
    let st := Projection.build steps
    ∃ wire u out t, query h tree.nodes ids.length.log2 s ids = some (locations st.forest wire,u) ∧
      Located u wire st.forest ids ∧
      rootDomains h u (locations st.forest wire) ids rx tree.pins = some (out,t) ∧
      Matches t out (Projection.project false st ids d) ∧
      Growth h s t (ids.length * ids.length.log2 + (slots d ids + 2 * tree.pins.length)) := by
  obtain ⟨wire,u,read,seen,more⟩ := located cover ok.tracks live (by omega)
  obtain ⟨ps,valid,held⟩ := ok.saved
  have length : tree.pins.length = ps.length := by simpa using saved_length held
  have size := more.limit
  obtain ⟨out,t,call,terms,last⟩ := root_domains more.live (ready cover) valid seen
    (fun i hit => (inputs i hit).kept more.same) (held.kept more.same) (by omega)
  exact ⟨wire,u,out,t,read,seen,call,terms,by rw [length];exact more.compose last⟩

#print axioms merge_keys
#print axioms relate_keys
#print axioms original
#print axioms Known.covers
#print axioms execute
#print axioms rejected
#print axioms located
#print axioms projected
end No.WordPool.Links
