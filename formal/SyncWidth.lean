import SyncPath
import MarginalBound
import ModuleClassLimits

/- Synchronized lanes are disjoint. The marginal block reads their edge
   indicators but writes only to new cells. The form gate can also
   define the first lane's sink. -/
namespace No.SyncPath
set_option autoImplicit false
open PathTape (Lane FormBlock)
open FlowBound (Simple Closed Span Origin Driven)
open UnitFlow (Edge)

variable {n H i D B : Nat} {pairs : Points} {rows : List Edge}
  {labels : List Nat} {f : FormBlock} {ls : List Lane} {l : Lane} {b : Marginal.Block}
  {h r : Nat → Nat} {free : Nat → Prop}

private def Pins (ss : Record.Slots) :=
  ∀ (j k : Nat), ss[j]? = some (some k) → k ≤ 1

private def Seeds (ss : Record.Slots) (i : Nat) (h : Nat → Nat) (free : Nat → Prop) :=
  (∀ (j k : Nat), ss[j]? = some (some k) → h (i+j) ≤ 1) ∧
  (∀ j, ss[j]? = some none → free (i+j))

private theorem Pins.append {xs ys : Record.Slots} (left : Pins xs) (right : Pins ys) :
    Pins (xs ++ ys) := by
  intro j k hx
  by_cases lo : j < xs.length
  · rw [List.getElem?_append_left lo] at hx
    exact left j k hx
  rw [List.getElem?_append_right (Nat.le_of_not_gt lo)] at hx
  exact right _ k hx

private theorem Seeds.split {xs ys : Record.Slots} (a : Seeds (xs ++ ys) i h free) :
    Seeds xs i h free ∧ Seeds ys (i+xs.length) h free := by
  have left {j : Nat} {u} (hx : xs[j]? = some u) : (xs ++ ys)[j]? = some u := by
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).choose]
  have right {j : Nat} {u} (hx : ys[j]? = some u) : (xs ++ ys)[xs.length+j]? = some u := by
    rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact ⟨⟨fun j k hx => a.1 j k (left hx),fun j hx => a.2 j (left hx)⟩,
    ⟨fun j k hx => by rw [Nat.add_assoc]; exact a.1 _ k (right hx),
     fun j hx => by rw [Nat.add_assoc]; exact a.2 _ (right hx)⟩⟩

private structure Lanes (i : Nat) (ls : List Lane) (B D : Nat) : Prop where
  simple : Simple (gates ls)
  pins : Pins (slots ls)
  depth : ∀ l ∈ ls, ∀ k x, (l.bank k x).length ≤ 2^D
  writes : ∀ x y z, Gate.add x y z ∈ gates ls → i ≤ z ∧ z < i+(slots ls).length
  honest : ∀ {h free}, Closed (gates ls) h free → Seeds (slots ls) i h free →
    Span h i (i+(slots ls).length) B
  driven : ∀ {h r x y z}, (z < i ∨ ∃ l rest, ls = l::rest ∧ l.sink = z) →
    Span h i (i+(slots ls).length) B →
    Origin (gates ls ++ [.add x y z]) h r i (i+(slots ls).length) →
    Driven (gates ls) r (B+7+D)

private theorem restrict {gs ts : List Gate} {lo hi L U : Nat}
    (origin : Origin gs h r lo hi) (lower : lo ≤ L) (upper : U ≤ hi)
    (keep : ∀ x y z, L ≤ z → z < U → Gate.add x y z ∈ gs → Gate.add x y z ∈ ts) :
    Origin ts h r L U := by
  intro j l u
  rcases origin j (by omega) (by omega) with raw | ⟨x,y,mem,rest⟩
  · exact .inl raw
  · exact .inr ⟨x,y,keep x y j l u mem,rest⟩

private theorem lanes (built : buildLanes n H rows pairs i = some ls)
    (depth : 1 ≤ D) (outgoing : ∀ k, (rows.map Edge.src).count k + 1 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k ≤ 2^D)
    (labels : ∀ k, (rows.map Edge.label).count k ≤ 2^D) :
    Lanes i ls (1+(H+1)*D) D := by
  induction pairs generalizing i ls with
  | nil =>
    simp [buildLanes] at built
    subst ls
    constructor <;> simp [Simple,Pins,gates,slots,Span,Driven] <;> omega
  | cons p ps ih =>
    simp only [buildLanes,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at built
    obtain ⟨l,ok,ls,next,rfl⟩ := built
    have tail := ih next
    have shape : slots (l::ls) = l.slots ++ slots ls := rfl
    have split : gates (l::ls) = l.gates ++ gates ls := rfl
    have writes x y z (mem : Gate.add x y z ∈ l.gates) :=
      PathTape.addressesLane ok _ mem z (by simp [Gate.reads])
    constructor
    · rw [split,Simple,List.forall_mem_append]
      exact ⟨PathTape.simpleLane ok,tail.simple⟩
    · exact Pins.append (PathTape.pinsLane ok) tail.pins
    · intro a mem k x
      rcases List.mem_cons.mp mem with rfl | later
      · exact Nat.le_trans (PathTape.bank_length ok k x) (labels x)
      · exact tail.depth a later k x
    · intro x y z mem
      rw [shape,List.length_append]
      rw [split,List.mem_append] at mem
      rcases mem with here | later
      · have := writes x y z here; omega
      · have := tail.writes x y z later; omega
    · intro h free closed seed
      rw [split] at closed
      obtain ⟨first,rest⟩ := Seeds.split (xs := l.slots) (ys := slots ls) seed
      have left := PathTape.spanLane ok depth outgoing incoming
        (closed.mono (List.subset_append_left ..)) first.1 first.2
      have right := tail.honest (closed.mono (List.subset_append_right ..)) rest
      rw [shape,List.length_append]
      intro j lo hi
      by_cases early : j < i+l.slots.length
      · exact left j lo early
      · exact right j (by omega) (by omega)
    · intro h r x y z marker small origin
      simp only [split,shape,List.length_append] at small origin ⊢
      have marked : z < i ∨ z = l.sink := by simpa [eq_comm] using marker
      have low : z < i+l.slots.length := by have := PathTape.boundsLane ok; omega
      have rest : Origin (gates ls ++ [.add x y z]) h r (i+l.slots.length)
          (i+l.slots.length+(slots ls).length) := by
        refine restrict origin (by omega) (by omega) ?_
        intro u v j lo hi mem
        simp only [List.mem_append] at mem ⊢
        rcases mem with (here|later)|gate
        · have := writes u v j here; omega
        · exact .inl later
        · exact .inr gate
      have first : Origin (l.gates ++ [.add x y z]) h r i (i+l.slots.length) := by
        refine restrict origin (by omega) (by omega) ?_
        intro u v j lo hi mem
        simp only [List.mem_append] at mem ⊢
        rcases mem with (here|later)|gate
        · exact .inl here
        · have := tail.writes u v j later; omega
        · exact .inr gate
      intro u v j mem
      rcases List.mem_append.mp mem with here | later
      · have prior : Span h i (i+l.slots.length) (1+(H+1)*D) :=
          fun k lo hi => small k lo (by omega)
        rcases marked with early|rfl
        · have isolated : Origin l.gates h r i (i+l.slots.length) := by
            refine restrict first (by omega) (by omega) ?_
            intro w q k lo hi gate
            rcases List.mem_append.mp gate with g | g
            · exact g
            · simp at g; omega
          exact PathTape.drivenLane ok depth outgoing incoming prior isolated u v j here
        · exact PathTape.drivenLaneWith ok depth outgoing incoming prior first u v j here
      · exact tail.driven (.inl low) (fun k lo hi => small k (by omega) (by omega)) rest u v j later

private theorem Lanes.fan (lanes : Lanes 0 ls B D) (labels : List Nat) (H : Nat) :
    ∀ bs ∈ banks H labels ls, ∀ a ∈ bs, a.length ≤ 2^D := by
  intro bs mem a used
  obtain ⟨k,_,member⟩ := List.mem_flatMap.mp mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
  obtain ⟨l,hit,rfl⟩ := List.mem_map.mp used
  exact lanes.depth l hit k x

private theorem first_sink (built : buildLanes n H rows pairs 0 = some (l::ls)) :
    l.sink < (slots (l::ls)).length := by
  cases pairs with
  | nil => simp [buildLanes] at built
  | cons p ps =>
    simp [buildLanes,Option.bind_eq_some_iff] at built
    obtain ⟨ok,_⟩ := built
    have := (PathTape.boundsLane ok).2
    change l.sink < (l.slots ++ slots ls).length
    rw [List.length_append]
    omega

/-- Each lane starts at the same one-bit width. The marginal equations
    read the lanes in parallel and cost at most one more sum depth. -/
structure Geometry (f : FormBlock) (B D : Nat) : Prop where
  simple : Simple f.gates
  pins : ∀ (j k : Nat), f.slots[j]? = some (some k) → k ≤ 1
  bounds : ∀ {h free}, Closed f.gates h free →
    (∀ j k, f.slots[j]? = some (some k) → h j ≤ 1) →
    (∀ j, f.slots[j]? = some none → free j) →
    Span h 0 f.slots.length B ∧
      ∀ r, Origin f.gates h r 0 f.slots.length → Driven f.gates r (B+7+D)

private theorem lane_span (width : Lanes 0 (l::ls) B D) (sink : l.sink < (slots (l::ls)).length)
    (built : Marginal.build (banks H labels (l::ls)) (slots (l::ls)).length = some b)
    (closed : Closed (finish l ls b).gates h free)
    (seeds : Seeds (finish l ls b).slots 0 h free) :
    Span h 0 (slots (l::ls)).length B ∧
      Span h 0 (finish l ls b).slots.length (B+D) ∧
      h (bundle l ls b).slots.length ≤ B ∧ h ((bundle l ls b).slots.length+1) ≤ B := by
  dsimp only [finish,PathTape.form,bundle] at closed seeds ⊢
  obtain ⟨base,extra⟩ := Seeds.split seeds
  obtain ⟨initial,bank⟩ := Seeds.split base
  have front := closed.mono (List.subset_append_left ..)
  have prior := width.honest (front.mono (List.subset_append_left ..)) initial
  rw [Nat.zero_add] at prior
  have room : ∀ j, (slots (l::ls)).length ≤ j →
      j < (slots (l::ls)).length+b.slots.length → free j := by
    intro j lo hi
    obtain ⟨k,rfl⟩ : ∃ k, j = (slots (l::ls)).length + k := ⟨j-(slots (l::ls)).length,by omega⟩
    rw [Nat.zero_add] at bank
    apply bank.2
    rw [Marginal.slots built,List.getElem?_replicate,if_pos (by omega)]
  have marg := Marginal.honest built prior (front.mono (List.subset_append_right ..))
    room (width.fan labels H)
  have gate := List.mem_append_right (gates (l::ls) ++ b.gates)
    (List.mem_singleton_self (Gate.add (slots (l::ls) ++ b.slots).length
      ((slots (l::ls) ++ b.slots).length + 1) l.sink))
  rw [Nat.zero_add] at extra
  have low := Nat.le_trans (closed.addL _ _ _ gate (by simpa using extra.2 0 rfl))
    (prior _ (Nat.zero_le _) sink)
  have high := Nat.le_trans (closed.addR _ _ _ gate (extra.2 1 rfl))
    (prior _ (Nat.zero_le _) sink)
  refine ⟨prior,?_,low,high⟩
  intro j _ hi
  simp only [List.length_append,List.length_cons,List.length_nil] at low high hi
  by_cases early : j < (slots (l::ls)).length
  · have := prior j (by omega) early; omega
  by_cases bank : j < (slots (l::ls)).length+b.slots.length
  · exact marg _ (by omega) bank
  obtain rfl|rfl : j = (slots (l::ls)).length+b.slots.length ∨
      j = (slots (l::ls)).length+b.slots.length+1 := by omega
  all_goals omega

private theorem lane_drive (width : Lanes 0 (l::ls) B D) (sink : l.sink < (slots (l::ls)).length)
    (built : Marginal.build (banks H labels (l::ls)) (slots (l::ls)).length = some b)
    (depth : 1 ≤ D) (prior : Span h 0 (slots (l::ls)).length B)
    (small : Span h 0 (finish l ls b).slots.length (B+D))
    (low : h (bundle l ls b).slots.length ≤ B)
    (high : h ((bundle l ls b).slots.length+1) ≤ B)
    (source : Origin (finish l ls b).gates h r 0 (finish l ls b).slots.length) :
    Driven (finish l ls b).gates r (B+D+7+D) := by
  let i := (slots (l::ls)).length
  let j := i+b.slots.length
  let tag := Gate.add j (j+1) l.sink
  simp only [finish,PathTape.form,bundle,List.length_append,List.length_cons,List.length_nil]
    at source low high
  have mark (k) (lo : j ≤ k) (hi : k < j+2) : r k ≤ B+7 := by
    rcases source k (by omega) hi with leaf | ⟨x,y,mem,_⟩
    · obtain rfl|rfl : k = j ∨ k = j+1 := by omega
      all_goals unfold j i at *; omega
    simp only [List.mem_append,List.mem_singleton,Gate.add.injEq] at mem
    rcases mem with (left|right)|shape
    · have := width.writes x y k left; omega
    · have := Marginal.destination built x y k right; omega
    · omega
  have orig : Origin (gates (l::ls) ++ [tag]) h r 0 i := by
    refine restrict source (by omega) (by omega) ?_
    intro x y z lo hi hit
    simp only [List.mem_append] at hit ⊢
    rcases hit with (left|right)|shape
    · exact .inl left
    · have := Marginal.destination built x y z right; omega
    · exact .inr shape
  have marginal : Origin b.gates h r i j := by
    refine restrict source (by omega) (by omega) ?_
    intro x y z lo hi hit
    simp only [List.mem_append,List.mem_singleton,Gate.add.injEq] at hit
    rcases hit with (left|right)|shape
    · have := width.writes x y z left; omega
    · exact right
    · omega
  have first : Driven (gates (l::ls) ++ [tag]) r (B+7+D) := by
    intro x y z hit
    rcases List.mem_append.mp hit with left|shape
    · exact width.driven (.inr ⟨_,_,rfl,rfl⟩) (by simpa using prior) (by simpa [tag] using orig)
        x y z left
    · have mem := List.mem_singleton.mp shape
      unfold tag at mem
      cases mem
      intro _ _
      have := mark j (by omega) (by omega)
      have := mark (j+1) (by omega) (by omega)
      omega
  have seed := FlowBound.replay_span prior orig first
  have len : (finish l ls b).slots.length = j+2 := by
    simp only [finish,PathTape.form,bundle,List.length_append,List.length_cons,List.length_nil,j,i]
  have second := Marginal.driven built seed
    (fun k lo hi => by have := small k (by omega) (by omega); omega) marginal (width.fan labels H)
  intro x y z hit left right
  simp only [finish,PathTape.form,bundle,List.length_append] at hit
  simp only [List.mem_append] at hit
  rcases hit with (a|a)|a
  · have := first x y z (List.mem_append_left _ a) left right; omega
  · have := second x y z a left right; omega
  · have := first x y z (List.mem_append_right _ a) left right; omega

theorem Multi.geometry (multi : Multi n H pairs rows labels f)
    (depth : 1 ≤ D) (outgoing : ∀ k, (rows.map Edge.src).count k + 1 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k ≤ 2^D)
    (groups : ∀ k, (rows.map Edge.label).count k ≤ 2^D) :
    Geometry f (1+(H+1)*D+D) D := by
  obtain ⟨_,_,_,l,ls,b,placed,built,rfl,_⟩ := multi
  have width := lanes placed depth outgoing incoming groups
  have sink := first_sink placed
  constructor
  · simp only [finish,PathTape.form,bundle,Simple,List.forall_mem_append]
    exact ⟨⟨width.simple,Marginal.shape built⟩,by simp [FlowBound.simple]⟩
  · have fresh (k : Nat) : Pins (List.replicate k none) := by
      intro j n hit
      rw [List.getElem?_replicate] at hit
      split at hit <;> simp at hit
    have pins : Pins b.slots := by rw [Marginal.slots built]; exact fresh _
    exact (width.pins.append pins).append (fresh 2)
  · intro h free closed fixed room
    have seeds : Seeds (finish l ls b).slots 0 h free := by
      simpa only [Seeds,Nat.zero_add] using And.intro fixed room
    obtain ⟨prior,small,low,high⟩ := lane_span width sink built closed seeds
    exact ⟨small,fun _ => lane_drive width sink built depth prior small low high⟩

theorem single_geometry {s t : Nat} (built : PathTape.buildForm n s t rows 0 = some f)
    (depth : 1 ≤ D) (outgoing : ∀ k, (rows.map Edge.src).count k + 2 ≤ 2^D)
    (incoming : ∀ k, (rows.map Edge.dst).count k + 2 ≤ 2^D) :
    Geometry f (1+(n+1)*D) D := by
  refine ⟨PathTape.simpleForm built,PathTape.pinsForm built,?_⟩
  intro h free closed fixed room
  have span := PathTape.spanForm built depth outgoing incoming closed fixed room
  exact ⟨span,fun _ => PathTape.drivenForm built depth outgoing incoming span⟩

-- The same public certificate covers the original one-pair plan and
-- the synchronized plan. Repeated pairs share a lane.
theorem geometry {a : EventText.ModuleClassAssembly.Assembly}
    {c : ModuleClassDeclarations.Certificate a.probe}
    (inv : ModuleClassTransitions.Inventory a c)
    (built : buildForm inv.d.ctors.length inv.horizon inv.samples.pairs inv.edges
      inv.labels 0 = some f) :
    ∃ B D, Geometry f B D ∧ B+7+D+1 ≤ 253 := by
  rcases SyncPath.built built with ⟨_,_,_,single⟩ | multi
  · obtain ⟨_,depth,outgoing,incoming,small⟩ := inv.depth single
    exact ⟨_,_,single_geometry single depth outgoing incoming,small⟩
  · obtain ⟨_,depth,outgoing,incoming,states,small⟩ :=
      inv.multi_depth multi.1 multi.2.1 (ObservationHorizon.distinct_le _ _)
    exact ⟨_,_,multi.geometry depth outgoing incoming
      (fun k => Nat.le_trans (inv.label_count k) states),small⟩

#print axioms geometry
#print axioms Multi.geometry
#print axioms single_geometry
end No.SyncPath
