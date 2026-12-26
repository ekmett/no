import SeriesOverlay
import SeriesData

/- Condition on one common suite and the nonce at every position.
   Replace one row at a time with the other tables still installed. -/
namespace No.Series
set_option autoImplicit false
open Encoding (Bytes)
open NativeWorld (Tape pool hashes)
open BatchRows (After View)
open NativeCalls (Program)
open BatchManifest (Profile Short)
open BatchHybrid (product)
open SingleRelease (nonces)
open ProtectedOracle (Instance)
open ProtectedSelection.Protocol (cost)
noncomputable section
variable {A B : Type} {support : NativeRaw.Support} {horizon n : Nat} {x : Tape}
  {pre : Program B} {post : After B A} {old : List Bytes}

def view (pre : Program B) (post : After B A) (x : Tape) (vs : List Slot) : View B A :=
  observe pre post (install (hashes x) (vs.map layer)) (vs.map file)

def actual (pre : Program B) (post : After B A) (ps : List Position) (x : Tape) :=
  (product (ps.map (raw · x))).map (view pre post x)

def model (pre : Program B) (post : After B A) (ps : List (Station × Bytes)) (x : Tape) :=
  (product (ps.map (ideal · x))).map (view pre post x)

def station (p : Position) := (p.1.toStation,p.2)

def Ready (support : NativeRaw.Support) (horizon : Nat) (ps : List Position) :=
  ∀ p ∈ ps, Row.Ready support horizon p.1 ∧ p.2 ∈ nonces

private theorem shape {rows : Position → List Slot} {ps : List Position} {vs : List Slot}
    (mem : vs ∈ product (ps.map rows))
    (info : ∀ p, ∀ v ∈ rows p,
      v.2.nonce = p.2 ∧ ∀ b, file v = some b → b.length ≤ 8*2^20) :
    (vs.map layer).map (·.2.1) = ps.map Prod.snd ∧ Short (vs.map file) := by
  replace mem := BatchHybrid.mem.mp mem
  induction mem with
  | nil => exact ⟨rfl,by intro _ h; cases h⟩
  | cons hit tail ih =>
    have a := info _ _ hit
    refine ⟨?_,?_⟩
    · rw [List.map_cons,List.map_cons,List.map_cons,ih.1]
      exact congrArg (· :: _) a.1
    intro v hv b hb
    rcases List.mem_cons.mp hv with rfl|later
    · exact a.2 b hb
    · exact ih.2 v later b hb

private theorem real_info (x : Tape) (p : Position) (v : Slot) (hit : v ∈ raw p x) :
    v.2.nonce = p.2 ∧ ∀ b, file v = some b → b.length ≤ 8*2^20 := by
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hit
  exact ⟨BatchRows.real_nonce h,fun _ => BatchRows.real_short h⟩

private theorem ideal_info (x : Tape) (p : Position) (v : Slot) (hit : v ∈ ideal (station p) x) :
    v.2.nonce = p.2 ∧ ∀ b, file v = some b → b.length ≤ 8*2^20 := by
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hit
  exact ⟨BatchRows.ideal_nonce (c:=p.1.src) (s:=p.1.space) (x:=x) (b:=p.2) h,
    fun _ => BatchRows.ideal_short (c:=p.1.src) (s:=p.1.space) (x:=x) (b:=p.2) h⟩

theorem point {ps : List Position} (ready : Ready support horizon ps)
    (hx : x ∈ pool support horizon) (f : Profile n pre post) (len : ps.length = n) :
    0 < (actual pre post ps x).length ∧ 0 < (model pre post (ps.map station) x).length ∧
    (BatchNonce.Good (pre.run (hashes x)).1 old (ps.map Prod.snd) →
      LateMask.Close 1 (n * cost f.N) (actual pre post ps x)
        (model pre post (ps.map station) x)) := by
  let sim := fun p : Position => ideal (station p) x
  have suite (p) (mem : p ∈ ps) : x ∈ p.1.space.suites := by
    rw [SingleRelease.Space.suites,(ready p mem).1.1,(ready p mem).1.2.1]
    exact hx
  have live (p) (mem : p ∈ ps) : 0 < (raw p x).length ∧ 0 < (sim p).length := by
    rw [raw,show sim p = ideal (station p) x from rfl,ideal,List.length_map,List.length_map]
    exact BatchRows.positive (i:=(p.2,p.1.assigned)) (ready p mem).1.2.2.1
      (suite p mem) (ready p mem).2
  unfold actual model
  simp only [List.map_map,Function.comp_def]
  refine ⟨?_,?_,?_⟩
  · rw [List.length_map]
    exact BatchHybrid.positive_map (fun p hp => (live p hp).1)
  · rw [List.length_map]
    exact BatchHybrid.positive_map (is:=ps) (xs:=sim) (fun p hp => (live p hp).2)
  intro good
  rw [← congrArg (· * cost f.N) len]
  apply BatchHybrid.hybrid ps (raw · x) sim _ live
  intro before p after eq l hl r hr
  have hit : p ∈ ps := by rw [eq]; simp
  have nonce := (ready p hit).2
  obtain ⟨ls,sl⟩ := shape hl (ideal_info x)
  obtain ⟨rs,sr⟩ := shape hr (real_info x)
  have size : (l.map file ++ r.map file).length + 1 = n := by
    have a := congrArg List.length ls
    have b := congrArg List.length rs
    rw [eq] at len
    simp only [List.length_map,List.length_append,List.length_cons] at a b len ⊢
    omega
  have short : Short (l.map file ++ r.map file) := by
    intro v hv
    exact (List.mem_append.mp hv).elim (sl v) (sr v)
  let first := pre.run (hashes x)
  let obs := fun v => post first (l.map file ++ v :: r.map file)
  let others := l.map layer ++ r.map layer
  let base := p.1.src.start (x,p.2)
  let full := {base with hash := install (hashes x) others}
  have bound := f.bounded (NativeWorld.xof x) full p.1.P
    (xof _ _ (NativeWorld.xof x)) (l:=l.map file) (r':=r.map file) size short
  let extend := fun v : RawPrivacy.Result A => (first,l.map file ++ v.1 :: r.map file,v.2)
  have swap (v : BatchRows.Slot) (same : v.nonce = p.2) :
      view pre post x (l ++ (p.1.P,v)::r) =
        extend (observeAt p.1.src x p.2 others obs v) := by
    let a := layer (p.1.P,v)
    have safe : BatchNonce.Good (pre.run (hashes x)).1 old
        ((l.map layer ++ a::r.map layer).map (·.2.1)) := by
      rw [List.map_append,List.map_cons,ls,rs,show a.2.1 = p.2 from same]
      rwa [eq,List.map_append,List.map_cons] at good
    have before := replay (hashes x) (l.map layer ++ a::r.map layer) pre (old:=old)
      (fun _ h => safe.2 _ (List.mem_map_of_mem h))
    have installed : install (hashes x) (l.map layer ++ a::r.map layer) =
        (Instance.install full p.1.P v.table).hash := by
      have width : base.nonce = p.2 := by
        simp [base,SingleRelease.Source.start,NativeMerkle.pin,LateMask.draw_length nonce]
      rw [focus _ _ _ _ (separate safe.1)]
      simp only [Instance.install,full,width,show a.2.1 = p.2 from same]
      rfl
    simp only [view,observe,List.map_append,List.map_cons]
    rw [before,installed]
    rfl
  have close := ((one (i:=(p.2,p.1.assigned)) (ready p hit).1.2.2.1
    (suite p hit) nonce others obs bound).2.2).map extend
  simp only [List.map_map,Function.comp_def] at close
  unfold raw sim ideal
  rw [List.map_map,List.map_map]
  have realEq := List.map_congr_left (l:=BatchRows.real p.1.src p.1.space x (p.2,p.1.assigned))
    (fun t ht => swap t (BatchRows.real_nonce ht))
  have idealEq := List.map_congr_left (l:=BatchRows.ideal p.1.src p.1.space x p.2)
    (fun t ht => swap t (BatchRows.ideal_nonce (c:=p.1.src) (s:=p.1.space) (x:=x) (b:=p.2) ht))
  rw [← realEq,← idealEq] at close
  exact close

#print axioms point
end
end No.Series
