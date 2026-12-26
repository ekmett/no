import SeriesAdaptiveReplay

/- Replace the final remaining real action. Its policy sees precisely
   the prefix observed with that position's layer left out. A repeated
   nonce is marked outside the observation for this proof only. -/
namespace No.Series.Adaptive
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open BatchAdaptive (Strategy Output Prelude post compile map_mix)
open BatchPolicy (response)
open NativeCalls (Program)
open NativeWorld (Tape pool hashes)
open ProtectedNonce (Safe)
open ProtectedSelection.Protocol (cost)
open SingleRelease (nonces)
open BatchManifest (Profile Short)
open BatchHybrid (product)
open DependentMixture (mix positive)
open LateMask (Close)
open Classical
noncomputable section

variable {A B : Type} {support : NativeRaw.Support} {horizon n : Nat}
    {x : Tape} {w : Writer B} {b : Bytes} {pre : Program B} {k : Strategy B A}
    {l r : List (Ticket B)} {old : List Bytes}

def names (ts : List (Ticket B)) := ts.map fun t => t.layer.2.1

def masked (pre : Program B) (k : Strategy B A) (x : Tape) (ts : List (Ticket B)) :
    Option (Output B A) :=
  if (names ts).Nodup then some (interact k pre x ts) else none

def background (x : Tape) (l r : List (Ticket B)) :=
  install (hashes x) (l.map Ticket.layer ++ r.map Ticket.layer)

def earlier (pre : Program B) (k : Strategy B A) (x : Tape) (l r : List (Ticket B)) :=
  let h := background x l r
  produce k h (pre.run h) [] l

def calls (pre : Program B) (k : Strategy B A) (x : Tape) (l r : List (Ticket B)) :=
  let h := background x l r
  let first := pre.run h
  first.1 ++ ((compile (k first) (earlier pre k x l r)).run h).1

theorem focus (w : Writer B) (right : ∀ t ∈ r, Sim t)
    (safe : Safe b (calls pre k x l r) old)
    (v : BatchPolicy.Writer w.P) (id : v.nonce = b) :
    let os := l.map Ticket.layer ++ r.map Ticket.layer
    let h := background x l r
    let first := pre.run h
    let fs := earlier pre k x l r
    let obs := fun f => post k first (fs ++ f::r.map Ticket.simulated)
    let choice := w.assigned (history k h first fs)
    masked pre k x (l ++ select w v :: r) =
      if (names l ++ b :: names r).Nodup then
        some (response first (observeAt w.src x b os obs (v.pick choice))) else none := by
  intro os h first fs obs choice
  have key : (select w v).layer.2.1 = b := id
  have ns : names (l ++ select w v :: r) = names l ++ b :: names r := by
    simp only [names,List.map_append,List.map_cons,key]
  rw [masked,ns]
  split
  · rename_i apart
    have nd : ((l.map Ticket.layer ++ (select w v).layer::r.map Ticket.layer).map (·.2.1)).Nodup := by
      simpa only [names,List.map_append,List.map_cons,List.map_map,Function.comp_def,key] using apart
    let h' := ProtectedOverlay.install h b (ProtectedPrefix.height w.P)
      (ProtectedPrefix.gold w.P) v.table
    have installed : install (hashes x) ((l ++ select w v :: r).map Ticket.layer) = h' := by
      rw [List.map_append,List.map_cons,Series.focus _ _ _ _ (Series.separate nd),key]
      rfl
    have agrees : NativeCalls.Agrees h' (calls pre k x l r) := by
      have base : NativeCalls.Agrees h (calls pre k x l r) :=
        List.forall_mem_append.mpr ⟨pre.agrees,(compile (k first) fs).agrees⟩
      exact fun e mem => (safe.preserve mem h _ _ _ _).trans (base e mem)
    have keep : NativeCalls.Agrees h' first.1 ∧
        NativeCalls.Agrees h' ((compile (k first) fs).run h).1 :=
      List.forall_mem_append.mp agrees
    have preEq : pre.run h' = first := pre.replay keep.1
    have step : produce k h' first [] l = fs :=
      replay k h first (l:=l) (past:=[]) keep.2
    have choose : history k h' first fs = history k h first fs := by
      rw [history,history,Program.value,Program.value,(compile _ fs).replay keep.2]
    have nonce : (w.src.start (x,b)).nonce = b := by
      simp [SingleRelease.Source.start,NativeMerkle.pin,safe.1]
    rw [online]
    rw [installed,preEq,append]
    dsimp only
    rw [step,List.nil_append,produce,simulated _ _ _ _ right,choose]
    simp only [response,observeAt,BatchRows.observeOn,ProtectedOracle.Instance.install,nonce]
    rfl
  · rfl

variable (f : Profile n pre (post k))

theorem visible (left : ∀ t ∈ l, Small t) (right : ∀ t ∈ r, Sim t)
    (len : l.length + 1 + r.length = n) :
    let fs := earlier pre k x l r
    (fs ++ r.map Ticket.simulated).length + 1 = n ∧ Short (fs ++ r.map Ticket.simulated) := by
  intro fs
  have size : fs.length = l.length := length ..
  constructor
  · rw [List.length_append,List.length_map,size]
    omega
  refine List.forall_mem_append.mpr ⟨short _ _ _ _ left,?_⟩
  intro v hv
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hv
  exact (right u mem).2 _ List.mem_cons_self

theorem counts (x : Tape) (f : Profile n pre (post k))
    (left : ∀ t ∈ l, Small t) (right : ∀ t ∈ r, Sim t)
    (len : l.length + 1 + r.length = n) :
    (calls pre k x l r).length ≤ f.Q + f.N := by
  let h := background x l r
  have law : NativeJoint.Xof h := Series.xof _ _ (NativeWorld.xof _)
  let fs := earlier pre k x l r
  let ys := r.map Ticket.simulated
  obtain ⟨number,small⟩ := visible (x:=x) (pre:=pre) (k:=k) left right len
  have size : (fs ++ none::ys).length = n := by
    rw [List.length_append,List.length_cons]
    rw [List.length_append,Nat.add_assoc] at number
    exact number
  have width : Short (fs ++ none::ys) := by
    obtain ⟨a,b⟩ := List.forall_mem_append.mp small
    exact List.forall_mem_append.mpr ⟨a,List.forall_mem_cons.mpr ⟨by simp,b⟩⟩
  have le := BatchAdaptive.prefix h (k (pre.run h)) (List.prefix_append fs (none::ys))
  rw [calls,List.length_append]
  exact Nat.add_le_add (f.before.2 _ law).1
    (Nat.le_trans le.length_le ((f.after h law _ size width).2 _ law).1)

theorem Writer.suite (ready : Writer.Ready support horizon w) (hx : x ∈ pool support horizon) :
    x ∈ w.space.suites := by
  rw [SingleRelease.Space.suites,ready.1,ready.2.1]
  exact hx

theorem live (first : Prelude B) (ready : Writer.Ready support horizon w)
    (hx : x ∈ pool support horizon) (hb : b ∈ nonces) :
    0 < (real x (w,b)).length ∧ 0 < (ideal x (w,b)).length := by
  let witness := w.assigned (first,[])
  have law := BatchRows.positive (i:=(b,witness)) ready.2.2.1 (Writer.suite ready hx) hb
  rw [← BatchPolicy.actual_pick,← BatchPolicy.model_pick _ _ _ _ witness,
    List.length_map,List.length_map] at law
  simpa only [real,ideal,List.length_map] using law

theorem single (ready : Writer.Ready support horizon w) (hx : x ∈ pool support horizon)
    (left : ∀ t ∈ l, Small t) (right : ∀ t ∈ r, Sim t)
    (len : l.length + 1 + r.length = n) (hb : b ∈ nonces)
    (safe : Safe b (calls pre k x l r) old) :
    let out := fun v => masked pre k x (l ++ v::r)
    Close 1 (cost f.N) ((real x (w,b)).map out) ((ideal x (w,b)).map out) := by
  intro out
  let os := l.map Ticket.layer ++ r.map Ticket.layer
  let h := background x l r
  let p := { w.src.start (x,b) with hash := h }
  let first := pre.run h
  let fs := earlier pre k x l r
  let obs := fun z => post k first (fs ++ z::r.map Ticket.simulated)
  let choice := w.assigned (history k h first fs)
  have law : NativeJoint.Xof h := Series.xof _ _ (NativeWorld.xof _)
  obtain ⟨size,small⟩ := visible (x:=x) (pre:=pre) (k:=k) left right len
  have fits := f.bounded law p w.P law (l:=fs) (r':=r.map Ticket.simulated) size small
  let showOne := fun z : RawPrivacy.Result (BatchAdaptive.Transcript A) =>
    if (names l ++ b :: names r).Nodup then some (response first z) else none
  have close := ((Series.one (i:=(b,choice)) ready.2.2.1
    (Writer.suite ready hx) hb os obs fits).2.2).map showOne
  rw [← BatchPolicy.actual_pick,← BatchPolicy.model_pick _ _ _ _ choice] at close
  simp only [List.map_map] at close
  simp only [real,ideal,List.map_map,Function.comp_def,out]
  rw [List.map_congr_left (l:=BatchPolicy.actual w.src w.space x b)
        (fun t ht => focus w right safe t (BatchPolicy.actual_nonce ht)),
      List.map_congr_left (l:=BatchPolicy.model w.src w.space x b)
        (fun t ht => focus w right safe t (BatchPolicy.model_nonce ht))]
  exact close

def rate (Q N prior : Nat) := cost N + 2^256 * (Q + N + prior)

def draws (rows : Position B → List (Ticket B)) (w : Writer B) :=
  mix nonces fun b => rows (w,b)

theorem change (old : List Bytes) (ready : Writer.Ready support horizon w)
    (hx : x ∈ pool support horizon) (left : ∀ t ∈ l, Small t) (right : ∀ t ∈ r, Sim t)
    (len : l.length + 1 + r.length = n) :
    let out := fun v => masked pre k x (l ++ v::r)
    Close 1 (rate f.Q f.N old.length) ((draws (real x) w).map out)
      ((draws (ideal x) w).map out) := by
  intro out
  have budget := Nat.le_trans (ProtectedNonce.coarse (fun _ mem => LateMask.draw_length mem)
    ProtectedNonce.uniform (calls pre k x l r) old)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (counts x f left right len) old.length))
  unfold draws
  rw [map_mix,map_mix]
  apply DependentMixture.except _ _ _ _ budget
  · intro b hb
    rw [List.length_map,List.length_map]
    exact live (pre.run (hashes x)) ready hx hb
  · intro b hb safe
    exact single f ready hx left right len hb (old:=old) (Classical.byContradiction safe)

private theorem info {ws : List (Writer B)} {xs : List (Ticket B)}
    {rows : Position B → List (Ticket B)} {P : Ticket B → Prop}
    (hit : xs ∈ product (ws.map (draws rows)))
    (ok : ∀ w b, b ∈ nonces → ∀ t ∈ rows (w,b), P t) :
    xs.length = ws.length ∧ ∀ t ∈ xs, P t := by
  have picked := BatchHybrid.mem.mp hit
  clear hit
  induction picked with
  | nil => simp
  | @cons w _ _ _ here _ ih =>
    obtain ⟨b,hb,member⟩ := BatchPolicy.origin here
    exact ⟨congrArg Nat.succ ih.1,List.forall_mem_cons.mpr ⟨ok w b hb _ member,ih.2⟩⟩

theorem nonces_live : 0 < nonces.length := by
  rw [nonces,ProverBytes.size]
  exact Nat.pow_pos (by decide)

theorem conditional (old : List Bytes) {rs : List (Writer B)}
    (ready : ∀ w ∈ rs, Writer.Ready support horizon w) (len : rs.length = n)
    (hx : x ∈ pool support horizon) :
    Close 1 (n * rate f.Q f.N old.length)
      ((product (rs.map (draws (real x)))).map (masked pre k x))
      ((product (rs.map (draws (ideal x)))).map (masked pre k x)) := by
  apply LateMask.Close.symm
  rw [← congrArg (· * rate f.Q f.N old.length) len]
  apply BatchHybrid.hybrid
  · intro w hw
    have both {b : Bytes} (hb : b ∈ nonces) := live (pre.run (hashes x)) (ready w hw) hx hb
    exact ⟨positive nonces_live (fun _ hb => (both hb).2),
      positive nonces_live (fun _ hb => (both hb).1)⟩
  intro before w after eq l hl r hr
  obtain ⟨nl,left⟩ := info (P:=Small) hl (fun _ _ hb _ mem => (real_info hb mem).2)
  obtain ⟨nr,right⟩ := info (P:=Sim) hr (fun _ _ _ _ mem => (ideal_info mem).2)
  apply LateMask.Close.symm
  refine change f old (ready w (by rw [eq]; simp)) hx left right ?_
  rw [eq,List.length_append,List.length_cons] at len
  omega

#print axioms focus
#print axioms counts
#print axioms single
#print axioms conditional
end
end No.Series.Adaptive
