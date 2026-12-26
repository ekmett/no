import UnitFlow
import BalancedWidth

/- The honest profile propagates bounds backwards along each outgoing
   equation, then forwards along the incoming equations. For arbitrary
   retained inputs only the forward affine estimate is available. -/
namespace No.UnitFlow
set_option autoImplicit false
open FlowBound (Closed Driven Origin Span Simple)
open BalancedSum (equation)

variable {n input i t base aux k a j B d : Nat} {keys ids : List Nat}
  {edges : List Edge} {b : Record.Plan} {rs : List Row} {h r : Nat → Nat} {free : Nat → Prop}

-- A row starts just after the partial sums of all preceding rows.
-- This witness retains the exact sublist even for repeated equations.
private def Placed (rs : List Row) (aux k : Nat) (ids : List Nat) (a : Nat) :=
  ∃ pre post, rs = pre ++ (k,ids)::post ∧ a = aux + cost pre

private theorem placed (aux : Nat) (mem : (k,ids) ∈ rs) :
    ∃ a, Placed rs aux k ids a := by
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp mem
  exact ⟨_,pre,post,eq,rfl⟩

private theorem Placed.mem (p : Placed rs aux k ids a) : (k,ids) ∈ rs := by
  obtain ⟨_,_,rfl,_⟩ := p
  simp

private theorem Placed.range (p : Placed rs aux k ids a) :
    aux ≤ a ∧ a+(ids.length-2) ≤ aux + cost rs := by
  obtain ⟨pre,post,rfl,rfl⟩ := p
  simp only [cost,List.map_append,List.sum_append_nat,List.map_cons,List.sum_cons]
  omega

private theorem Placed.push {m : Nat} {xs : List Nat}
    (p : Placed rs (aux+(xs.length-2)) k ids a) :
    Placed ((m,xs)::rs) aux k ids a := by
  obtain ⟨pre,post,rfl,rfl⟩ := p
  exact ⟨(m,xs)::pre,post,rfl,by simp [cost,Nat.add_assoc]⟩

private theorem gate_row {g : Gate} (hit : g ∈ emit t base aux rs) :
    ∃ k ids a, Placed rs aux k ids a ∧ g ∈ equation (t+k) a (ids.map (base+·)) := by
  induction rs generalizing aux with
  | nil => contradiction
  | cons row rs ih =>
    obtain ⟨k,ids⟩ := row
    rw [emit,List.mem_append] at hit
    rcases hit with here | later
    · exact ⟨k,ids,aux,⟨[],rs,rfl,rfl⟩,here⟩
    obtain ⟨_,_,_,p,mem⟩ := ih later
    exact ⟨_,_,_,p.push,mem⟩

private theorem scratch_row (lo : aux ≤ j) (hi : j < aux + cost rs) :
    ∃ k ids a, Placed rs aux k ids a ∧ a ≤ j ∧ j < a + (ids.length-2) := by
  induction rs generalizing aux with
  | nil => simp [cost] at hi; omega
  | cons row rs ih =>
    obtain ⟨k,ids⟩ := row
    have step : cost ((k,ids)::rs) = ids.length - 2 + cost rs := rfl
    rw [step] at hi
    by_cases early : j < aux + (ids.length-2)
    · exact ⟨k,ids,aux,⟨[],rs,rfl,rfl⟩,lo,early⟩
    obtain ⟨_,_,_,p,right,endPt⟩ := ih (Nat.le_of_not_gt early) (by omega)
    exact ⟨_,_,_,p.push,right,endPt⟩

theorem emit_shape (t base aux rs) : Simple (emit t base aux rs) := by
  intro g hit
  obtain ⟨_,_,_,_,mem⟩ := gate_row hit
  exact BalancedSum.shape _ _ _ g mem

theorem shape (pass : build n edges input i = some b) : Simple b.gates := by
  obtain ⟨_,_,gates⟩ := banks pass
  rw [gates,Simple,List.forall_mem_append]
  exact ⟨emit_shape _ _ _ _,emit_shape _ _ _ _⟩

theorem emit_reads {g : Gate} {x : Nat}
    (hit : g ∈ emit t base aux rs) (use : x ∈ g.reads) :
    ∃ row ∈ rs, x = t+row.1 ∨ x ∈ row.2.map (base+·) ∨ aux ≤ x := by
  obtain ⟨k,ids,a,row,mem⟩ := gate_row hit
  refine ⟨_,row.mem,?_⟩
  have start := row.range.1
  by_cases empty : ids.map (base+·) = []
  · simp [empty,equation] at mem
    subst g
    exact .inl (by simpa [Gate.reads] using use)
  have used := (BalancedSum.reads_perm _ _ _ empty).subset (List.mem_flatMap.mpr ⟨g,mem,use⟩)
  simp only [List.mem_append,List.mem_singleton,List.mem_range',Nat.one_mul] at used
  rcases used with ((arg | ⟨_,_,_⟩) | ⟨_,_,_⟩) | rfl
  · exact .inr (.inl arg)
  · exact .inr (.inr (by omega))
  · exact .inr (.inr (by omega))
  · exact .inl rfl

private theorem gate_read {g : Gate} {x : Nat}
    (first : base ≤ aux) (hit : g ∈ emit t base aux (rows n keys)) (use : x ∈ g.reads) :
    (t ≤ x ∧ x < t+n) ∨ base ≤ x := by
  obtain ⟨⟨k,ids⟩,row,read⟩ := emit_reads hit use
  have col := (at_index row).1
  simp only [List.mem_map] at read
  rcases read with rfl | ⟨_,_,rfl⟩ | leaf <;> omega

-- The intervening part of a preceding layer includes its edge indicators
-- and scratch. No gate here can read or define a cell in that gap.
theorem regions (pass : build n edges input i = some b) :
    ∀ g ∈ b.gates, ∀ x ∈ g.reads,
      (input ≤ x ∧ x < input+n) ∨ (i ≤ x ∧ x < i+b.slots.length) := by
  obtain ⟨_,_,gates⟩ := banks pass
  intro g hit x use
  have hi := (local_addresses pass g hit x use).2
  rw [gates,List.mem_append] at hit
  rcases hit with left | right
  · have := gate_read (by omega) left use
    omega
  · have := gate_read (by omega) right use
    omega

private theorem emit_append (t base aux : Nat) (pre post : List Row) :
    emit t base aux (pre ++ post) =
      emit t base aux pre ++ emit t base (aux+cost pre) post := by
  induction pre generalizing aux with
  | nil => rfl
  | cons row rs ih =>
    obtain ⟨k,ids⟩ := row
    simp [emit,ih,cost,Nat.add_assoc]

private theorem Placed.sub (p : Placed rs aux k ids a) :
    equation (t+k) a (ids.map (base+·)) ⊆ emit t base aux rs := by
  obtain ⟨pre,post,rfl,rfl⟩ := p
  rw [emit_append,emit]
  exact fun _ mem => List.mem_append_right _ (List.mem_append_left _ mem)

-- Expose one complete row and its own scratch interval, including
-- when the emitter shares its destination with further equations.
theorem emit_row (mem : (k,ids) ∈ rs) (t base aux : Nat) :
    ∃ a, aux ≤ a ∧ a + (ids.length-2) ≤ aux + cost rs ∧
      equation (t+k) a (ids.map (base+·)) ⊆ emit t base aux rs := by
  obtain ⟨a,p⟩ := placed aux mem
  exact ⟨a,p.range.1,p.range.2,p.sub⟩

#print axioms emit_row

private theorem Placed.leaf (p : Placed (rows n keys) aux k ids a)
    (x : Nat) (mem : x ∈ ids.map (base+·)) : base ≤ x ∧ x < base+keys.length := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
  rw [(at_index p.mem).2] at hl
  have := (List.getElem?_eq_some_iff.mp (member.mp hl)).choose
  omega

private theorem Placed.depth (p : Placed rs aux k ids a)
    (degree : ∀ row ∈ rs, row.2.length ≤ 2^d) (base : Nat) :
    BalancedSum.depth (ids.map (base+·)) ≤ d := by
  rw [BalancedSum.depth_le_iff,List.length_map]
  exact degree _ p.mem

private theorem bank_depth (n : Nat) (degree : ∀ k, keys.count k ≤ 2^d) :
    ∀ row ∈ rows n keys, row.2.length ≤ 2^d := by
  rintro ⟨k,ids⟩ hit
  obtain ⟨_,rfl⟩ := at_index hit
  simpa [indices_length] using degree k

-- Each indicator appears under the outgoing sum at its source.
private theorem outgoing (closed : Closed (emit t base aux (rows n keys)) h free)
    (prior : Span h t (t+n) B) (valid : ∀ k ∈ keys, k < n)
    (start : base+keys.length = aux)
    (room : ∀ j, base ≤ j → j < aux+cost (rows n keys) → free j) :
    Span h base (aux+cost (rows n keys)) B := by
  have row {k ids a} (p : Placed (rows n keys) aux k ids a) :
      (∀ x ∈ ids.map (base+·), h x ≤ B) ∧ Span h a (a+(ids.length-2)) B := by
    have col := (at_index p.mem).1
    have space := p.range
    have result := BalancedSum.down (closed.mono p.sub)
      (prior (t+k) (by omega) (by omega))
      (fun j l u => room j (by omega) (by rw [List.length_map] at u; omega))
      (fun x mem => by have := p.leaf x mem; exact room x (by omega) (by omega))
    rwa [List.length_map] at result
  intro j l u
  by_cases old : j < aux
  · obtain ⟨x,rfl⟩ : ∃ x, j = base+x := ⟨j-base,by omega⟩
    have lt : x < keys.length := by omega
    obtain ⟨_,p⟩ := placed aux (row_at keys (valid _ (List.getElem_mem lt)))
    exact (row p).1 _ (List.mem_map_of_mem (member.mpr (List.getElem?_eq_getElem lt)))
  obtain ⟨_,_,_,p,lo,hi⟩ := scratch_row (Nat.le_of_not_gt old) u
  exact (row p).2 j lo hi

-- Different rows may share a target, but not scratch. The estimates
-- need only a bound for each row's own inputs and depth.
theorem emit_honest (closed : Closed (emit t base aux rs) h free)
    (leaves : ∀ row ∈ rs, ∀ x ∈ row.2.map (base+·), h x ≤ B)
    (degree : ∀ row ∈ rs, row.2.length ≤ 2^d)
    (targets : ∀ row ∈ rs, free (t+row.1))
    (room : ∀ j, aux ≤ j → j < aux+cost rs → free j) :
    (∀ row ∈ rs, h (t+row.1) ≤ B+d) ∧ Span h aux (aux+cost rs) (B+d) := by
  have row {k ids a} (p : Placed rs aux k ids a) :
      h (t+k) ≤ B+d ∧ Span h a (a+(ids.length-2)) (B+d) := by
    have wide := p.depth degree base
    have space := p.range
    obtain ⟨top,sums⟩ := BalancedSum.up (closed.mono p.sub) (leaves _ p.mem)
      (fun j l u => room j (by omega) (by rw [List.length_map] at u; omega))
      (targets _ p.mem)
    rw [List.length_map] at sums
    exact ⟨by omega,fun j l u => Nat.le_trans (sums j l u) (by omega)⟩
  constructor
  · rintro ⟨k,ids⟩ hit
    obtain ⟨_,p⟩ := placed aux hit
    exact (row p).1
  · intro j l u
    obtain ⟨_,_,_,p,lo,hi⟩ := scratch_row l u
    exact (row p).2 j lo hi

-- Only the incoming sum's depth adds to the next state width.
private theorem incoming (closed : Closed (emit t base aux (rows n keys)) h free)
    (leaves : Span h base (base+keys.length) B)
    (degree : ∀ k, keys.count k ≤ 2^d)
    (targets : ∀ k < n, free (t+k))
    (room : ∀ j, aux ≤ j → j < aux+cost (rows n keys) → free j) :
    Span h t (t+n) (B+d) ∧ Span h aux (aux+cost (rows n keys)) (B+d) := by
  have args : ∀ row ∈ rows n keys, ∀ x ∈ row.2.map (base+·), h x ≤ B := by
    rintro ⟨_,_⟩ mem x hx
    obtain ⟨_,p⟩ := placed aux mem
    exact leaves x (p.leaf x hx).1 (p.leaf x hx).2
  obtain ⟨out,rest⟩ := emit_honest closed args (bank_depth n degree)
    (by rintro ⟨_,_⟩ hit; exact targets _ (at_index hit).1) room
  refine ⟨?_,rest⟩
  intro j l u
  obtain ⟨k,rfl⟩ : ∃ k, j = t+k := ⟨j-t,by omega⟩
  exact out _ (row_at keys (show k < n by omega))

theorem honest (pass : build n edges input i = some b) (closed : Closed b.gates h free)
    (prior : Span h input (input+n) B)
    (privateSlots : ∀ j, i ≤ j → j < i+b.slots.length → free j)
    (degree : ∀ k, (edges.map Edge.dst).count k ≤ 2^d) :
    Span h i (i+b.slots.length) (B+d) := by
  obtain ⟨valid,total,eq⟩ := banks pass
  rw [eq] at closed
  have indicators := outgoing (closed.mono (List.subset_append_left ..)) prior
    (by simpa using fun e he => (valid e he).1) (by simp)
    (fun j lo hi => privateSlots j (by omega) (by omega))
  obtain ⟨output,bottom⟩ := incoming (closed.mono (List.subset_append_right ..))
    (B:=B) (fun j lo hi => indicators j lo (by rw [List.length_map] at hi; omega)) degree
    (fun k hk => privateSlots _ (by omega) (by omega))
    (fun j lo hi => privateSlots j (by omega) (by omega))
  intro j lo hi
  by_cases early : j < i+n
  · exact output j lo early
  by_cases late : i+n+edges.length+cost (rows n (edges.map Edge.src)) ≤ j
  · exact bottom j late (by omega)
  exact Nat.le_trans (indicators j (by omega) (by omega)) (Nat.le_add_right ..)

-- An addition writes either a state cell below the indicator interval
-- or a cell inside this bank's scratch interval. Indicators are leaves.
theorem target {x y z limit : Nat} (low : ∀ row ∈ rs, t+row.1 < limit)
    (hit : Gate.add x y z ∈ emit t base aux rs) :
    t ≤ z ∧ z < limit ∨ aux ≤ z ∧ z < aux + cost rs := by
  obtain ⟨_,_,_,p,mem⟩ := gate_row hit
  have pos := p.range
  have lt := low _ p.mem
  have site := BalancedSum.destination mem
  rw [List.length_map] at site
  dsimp only at lt
  omega

private theorem prior_targets (le : t+n ≤ base) : ∀ row ∈ rows n keys, t+row.1 < base := by
  rintro ⟨k,is⟩ mem
  have := (at_index mem).1
  dsimp; omega

-- A replay definition for an internal node cannot come from another row.
private theorem Placed.own {x y z limit : Nat} (p : Placed rs aux k ids a)
    (low : ∀ row ∈ rs, t+row.1 < limit) (start : limit ≤ aux)
    (lo : a ≤ z) (hi : z < a+(ids.length-2))
    (hit : Gate.add x y z ∈ emit t base aux rs) :
    Gate.add x y z ∈ equation (t+k) a (ids.map (base+·)) := by
  obtain ⟨pre,post,rfl,rfl⟩ := p
  rw [List.forall_mem_append,List.forall_mem_cons] at low
  rw [emit_append,emit,List.mem_append,List.mem_append] at hit
  rcases hit with early | here | late
  · have := target low.1 early; omega
  · exact here
  · have := target low.2.2 late; omega

-- Restrict the origin law to the scratch interval of each row in turn.
private theorem emit_bound {R : Nat} (degree : ∀ row ∈ rs, row.2.length ≤ 2^d)
    (low : ∀ row ∈ rs, t+row.1 < aux)
    (small : (∀ j, aux ≤ j → j < aux+cost rs → h j+7 ≤ R) ∨
      ∃ free, Closed (emit t base aux rs) h free ∧
        (∀ j, aux ≤ j → j < aux+cost rs → free j) ∧
        ∀ row ∈ rs, ∀ x ∈ row.2.map (base+·), h x + 7 ≤ R)
    (seed : ∀ row ∈ rs, ∀ x ∈ row.2.map (base+·), r x ≤ R)
    (origin : Origin (emit t base aux rs) h r aux (aux+cost rs)) :
    Driven (emit t base aux rs) r (R+d) := by
  intro x y z hit left right
  obtain ⟨k,ids,a,p,part⟩ := gate_row hit
  have wide := p.depth degree base
  have pos := p.range
  have targetLt : t+k < a := Nat.lt_of_lt_of_le (low _ p.mem) pos.1
  have own : Origin (equation (t+k) a (ids.map (base+·))) h r a (a+(ids.length-2)) := by
    intro j lo hi
    rcases origin j (by omega) (by omega) with raw | ⟨u,v,found,more⟩
    · exact .inl raw
    · exact .inr ⟨u,v,p.own low (Nat.le_refl _) lo hi found,more⟩
  rw [← List.length_map (f:=fun x => base+x) (as:=ids)] at own
  rcases small with bound | ⟨free,closed,room,known⟩
  · have checked := BalancedSum.driven (h:=h) (xs:=ids.map (base+·)) (seed _ p.mem)
      (fun j lo hi => by rw [List.length_map] at hi; exact bound j (by omega) (by omega))
      own targetLt
    exact Nat.le_trans (checked.1 _ _ _ part left right) (by omega)
  · have checked := (BalancedSum.layout (t+k) a (ids.map (base+·))).joint (B:=R)
      (closed.mono p.sub)
      (fun j lo hi => by rw [List.length_map] at hi; exact room j (by omega) (by omega))
      own targetLt (fun j mem => ⟨known _ p.mem j mem,seed _ p.mem j mem⟩)
    exact Nat.le_trans (checked.1 _ _ _ part left right) (by omega)

theorem emit_driven {R : Nat} (degree : ∀ row ∈ rs, row.2.length ≤ 2^d)
    (low : ∀ row ∈ rs, t+row.1 < aux)
    (small : ∀ j, aux ≤ j → j < aux+cost rs → h j+7 ≤ R)
    (seed : ∀ row ∈ rs, ∀ x ∈ row.2.map (base+·), r x ≤ R)
    (origin : Origin (emit t base aux rs) h r aux (aux+cost rs)) :
    Driven (emit t base aux rs) r (R+d) :=
  emit_bound degree low (.inl small) seed origin

private theorem drive_bank {H : Nat} (degree : ∀ k, keys.count k ≤ 2^d)
    (prior : t+n ≤ base) (before : base+keys.length ≤ aux)
    (small : Span h aux (aux+cost (rows n keys)) H ∨
      ∃ free, Closed (emit t base aux (rows n keys)) h free ∧
        (∀ j, aux ≤ j → j < aux+cost (rows n keys) → free j) ∧
        Span h base (base+keys.length) H)
    (seed : Span r base (base+keys.length) (H+7))
    (origin : Origin (emit t base aux (rows n keys)) h r aux (aux+cost (rows n keys))) :
    Driven (emit t base aux (rows n keys)) r (H+7+d) := by
  refine emit_bound (bank_depth n degree) (prior_targets (by omega)) ?_ ?_ origin
  · rcases small with bound | ⟨free,closed,room,known⟩
    · exact .inl (fun j lo hi => Nat.add_le_add_right (bound j lo hi) 7)
    refine .inr ⟨free,closed,room,?_⟩
    rintro ⟨_,_⟩ mem x hx
    obtain ⟨_,p⟩ := placed aux mem
    exact Nat.add_le_add_right (known x (p.leaf x hx).1 (p.leaf x hx).2) _
  · rintro ⟨_,_⟩ mem x hx
    obtain ⟨_,p⟩ := placed aux mem
    exact seed x (p.leaf x hx).1 (p.leaf x hx).2

-- The layer's state cells can also be destinations in the next layer.
-- Restrict origins to indicators and scratch, where no such alias exists.
private theorem drive_layer {H : Nat} (pass : build n edges input i = some b)
    (small : Span h (i+n) (i+n+edges.length+cost (rows n (edges.map Edge.src))) H)
    (last : Span h i (i+b.slots.length) H ∨
      ∃ free, Closed b.gates h free ∧ ∀ j, i ≤ j → j < i+b.slots.length → free j)
    (origin : Origin b.gates h r (i+n) (i+b.slots.length))
    (outgoing : ∀ k, (edges.map Edge.src).count k ≤ 2^d)
    (incoming : ∀ k, (edges.map Edge.dst).count k ≤ 2^d) :
    Driven b.gates r (H+7+d) := by
  obtain ⟨_,total,eq⟩ := banks pass
  have before := prior_bound pass
  rw [eq] at last origin ⊢
  have source := prior_targets (keys:=edges.map Edge.src) (Nat.le_trans before (Nat.le_add_right i n))
  have dest := prior_targets (keys:=edges.map Edge.dst) (Nat.le_refl (i+n))
  have seed : Span r (i+n) (i+n+edges.length) (H+7) := by
    intro j lo hi
    rcases origin j lo (by omega) with raw | ⟨x,y,hit,_⟩
    · have := small j (by omega) (by omega)
      omega
    rcases List.mem_append.mp hit with src | dst
    · have := target source src; omega
    · have := target dest dst; omega
  intro x y z hit lne rne
  rcases List.mem_append.mp hit with src | dst
  · refine drive_bank (h:=h) outgoing (by omega) (by simp) ?_ ?_ ?_ x y z src lne rne
    · exact .inl (fun j lo hi => small j (by omega) (by omega))
    · simpa using seed
    · intro j lo hi
      rcases origin j (by omega) (by omega) with raw | ⟨u,v,mem,rest⟩
      · exact .inl raw
      rcases List.mem_append.mp mem with localGate | other
      · exact .inr ⟨u,v,localGate,rest⟩
      · have := target dest other; omega
  · refine drive_bank (h:=h) incoming (by omega) (by simp) ?_ ?_ ?_ x y z dst lne rne
    · rcases last with full | ⟨free,closed,room⟩
      · exact .inl (fun j lo hi => full j (by omega) (by omega))
      exact .inr ⟨free,closed.mono (List.subset_append_right ..),
        fun j lo hi => room j (by omega) (by omega),
        fun j lo hi => small j lo (by rw [List.length_map] at hi; omega)⟩
    · simpa using seed
    · intro j lo hi
      rcases origin j (by omega) (by omega) with raw | ⟨u,v,mem,rest⟩
      · exact .inl raw
      rcases List.mem_append.mp mem with other | localGate
      · have := target source other; omega
      · exact .inr ⟨u,v,localGate,rest⟩

theorem driven {H : Nat} (pass : build n edges input i = some b)
    (small : Span h i (i+b.slots.length) H)
    (origin : Origin b.gates h r (i+n) (i+b.slots.length))
    (outgoing : ∀ k, (edges.map Edge.src).count k ≤ 2^d)
    (incoming : ∀ k, (edges.map Edge.dst).count k ≤ 2^d) :
    Driven b.gates r (H+7+d) := by
  have total := (banks pass).2.1
  exact drive_layer pass (fun j lo hi => small j (by omega) (by omega)) (.inl small)
    origin outgoing incoming

-- Charge only one sum depth beyond the prior state's honest width.
theorem joint (pass : build n edges input i = some b) (closed : Closed b.gates h free)
    (prior : Span h input (input+n) B)
    (room : ∀ j, i ≤ j → j < i+b.slots.length → free j)
    (origin : Origin b.gates h r (i+n) (i+b.slots.length))
    (src : ∀ k, (edges.map Edge.src).count k ≤ 2^d)
    (dst : ∀ k, (edges.map Edge.dst).count k ≤ 2^d) :
    Driven b.gates r (B+7+d) := by
  obtain ⟨valid,total,eq⟩ := banks pass
  refine drive_layer pass ?_ (.inr ⟨free,closed,room⟩) origin src dst
  rw [eq] at closed
  exact outgoing (closed.mono (List.subset_append_left ..)) prior
    (by simpa using fun e he => (valid e he).1) (by simp)
    (fun j lo hi => room j (by omega) (by omega))

#print axioms joint
#print axioms shape
#print axioms regions
#print axioms honest
#print axioms driven
end No.UnitFlow
