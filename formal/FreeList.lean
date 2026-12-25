import SlotPeak

/- Allocate closed lifetimes. At an event every new wire takes a slot
   in the given order. Only then can the final uses release their slots,
   including wires born and retired in this same event. -/
namespace No.FreeList
open SlotPeak
open SlotSweep (Colors)
variable {E : Type}

private structure Pool where
  table : Array (Option Nat)
  free : List Nat
  peak : Nat

private def Pool.get (s : Pool) (i : Nat) := s.table[i]?.join
private def Pool.addr (s : Pool) (i : Nat) := (s.get i).getD 0
private def Pool.colors (s : Pool) : Colors :=
  ⟨s.peak,s.table.map (·.getD s.peak)⟩

private def draw (s : Pool) :=
  match s.free with
  | [] => (s.peak,[],s.peak+1)
  | k::ks => (k,ks,s.peak)

private def occupy (s : Pool) (wire : Nat) : Pool :=
  let (k,tail,peak) := draw s
  ⟨s.table.setIfInBounds wire (some k),tail,peak⟩

private def enter (s : Pool) (wires : List Nat) := wires.foldl occupy s

private def retire (s : Pool) (ids : List Nat) :=
  {s with free := (ids.filterMap s.get).reverse ++ s.free}

private def tag (uses : E → List Nat) (es : List E) :=
  es.foldr (fun e (later,rows) =>
    let last := (uses e).eraseDups.filter (fun i => !later.contains i)
    (later.insertMany (uses e),(e,last) :: rows))
    ((∅ : Std.HashSet Nat), [])

private def execute (starts uses : E → List Nat) (es : List E) (s : Pool) :=
  (tag uses es).2.foldl (fun s (e,ids) => retire (enter s (starts e)) ids) s

def allocate (starts uses : E → List Nat) (n : Nat) (es : List E) : Colors :=
  (execute starts uses es ⟨Array.replicate n none,[],0⟩).colors

-- The backwards pass computes last uses without retaining a set per
-- event. Duplicate reads return a slot exactly once, at the first such
-- operand in the row, as in the last-use sentinel update in Rust.
private theorem marked {uses : E → List Nat} (es : List E) (i : Nat) :
    (tag uses es).1.contains i = ((es.flatMap uses).contains i) := by
  induction es with
  | nil => simp [tag]
  | cons e es ih =>
    have prev := Bool.eq_iff_iff.mp ih
    simp only [Std.HashSet.contains_iff_mem,List.contains_iff] at prev
    apply Bool.eq_iff_iff.mpr
    change ((tag uses es).1.insertMany (uses e)).contains i = true ↔ _
    simp [prev,or_comm]

def closing (uses : E → List Nat) (e : E) (es : List E) :=
  (uses e).eraseDups.filter (fun i => !(es.flatMap uses).contains i)

private theorem execute_cons {starts uses : E → List Nat} (e es s) :
    execute starts uses (e::es) s = execute starts uses es (retire (enter s (starts e)) (closing uses e es)) := by
  have eq : tag uses (e::es) =
      ((tag uses es).1.insertMany (uses e),(e,closing uses e es)::(tag uses es).2) := by
    simp only [closing,← marked (uses:=uses) es]
    rfl
  rw [execute,eq,List.foldl_cons]
  rfl

theorem once (xs : List Nat) :
    xs.eraseDups.Nodup ∧ ∀ i, i ∈ xs.eraseDups ↔ i ∈ xs := by
  match xs with
  | [] => simp
  | a::xs =>
    rw [List.eraseDups_cons]
    obtain ⟨uniq,mem⟩ := once (xs.filter (fun b => !(b == a)))
    simp [List.nodup_cons,uniq,mem]
    grind
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

def live (uses : E → List Nat) (prior : List Nat) (es : List E) :=
  prior.filter (fun i => (es.flatMap uses).contains i)

private theorem closed {uses : E → List Nat} (e es) : (closing uses e es).Nodup ∧
    ∀ i, i ∈ closing uses e es ↔ i ∈ (uses e) ∧ i ∉ es.flatMap uses := by
  obtain ⟨uniq,mem⟩ := once (uses e)
  exact ⟨uniq.filter _,by simp [closing,mem]⟩

-- Partition the live wires before and after an event. Only those
-- assigned an address can contribute to the free list. This excludes
-- the permanent inputs of the integer replay.
private theorem split_live {uses : E → List Nat} {prior : List Nat} (unique : prior.Nodup) (e es) :
    (live uses prior (e::es)).Perm
      (live uses prior es ++ (closing uses e es).filter prior.contains) := by
  obtain ⟨fresh,mem⟩ := closed (uses:=uses) e es
  apply List.perm_iff_count.mpr
  intro i
  have a : (live uses prior (e::es)).Nodup := unique.filter _
  have b : (live uses prior es).Nodup := unique.filter _
  have c : ((closing uses e es).filter prior.contains).Nodup := fresh.filter _
  rw [List.count_append,a.count,b.count,c.count]
  simp only [live,List.mem_filter,List.contains_iff,List.flatMap_cons,List.mem_append,mem]
  split <;> split <;> split <;> first | rfl | grind

-- The table records every old placement, even after retirement. The
-- partition is on live placements only, plus reusable addresses.
private structure Known (n : Nat) (prior : List Nat) (s : Pool) : Prop where
  size : s.table.size = n
  count : s.peak ≤ prior.length
  placed : ∀ i, (s.get i).isSome = true ↔ i ∈ prior
  inside : ∀ i ∈ prior, s.addr i < s.peak

private def Partition (uses : E → List Nat) (prior : List Nat) (es : List E) (s : Pool) :=
  ((live uses prior es).map s.addr ++ s.free).Perm (List.range s.peak)

private theorem owned {n prior s} (known : Known n prior s) (ids : List Nat) :
    ids.filterMap s.get = (ids.filter prior.contains).map s.addr := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have h := known.placed i
    cases g : s.get i <;> simp [g] at h <;> simp [g,h,Pool.addr,ih]

private theorem release {uses : E → List Nat} {n prior s e es} (known : Known n prior s)
    (unique : prior.Nodup) (all : Partition uses prior (e::es) s) :
    Partition uses prior es (retire s (closing uses e es)) := by
  have sep := (split_live (uses:=uses) unique e es).map s.addr
  rw [List.map_append] at sep
  have reuse := sep.trans (List.Perm.append_left _ (List.reverse_perm _).symm)
  unfold Partition retire
  simp only [owned known,← List.append_assoc]
  exact (reuse.append_right s.free).symm.trans all

-- Growth is possible only if all old slots are occupied. The new
-- wire and all those old wires overlap at this very event.
private theorem drawn {s : Pool} {occupied : List Nat}
    (all : (occupied ++ s.free).Perm (List.range s.peak)) :
    let (k,tail,peak) := draw s
    s.peak ≤ peak ∧ peak ≤ s.peak+1 ∧ k < peak ∧
    (occupied ++ [k] ++ tail).Perm (List.range peak) ∧
    peak ≤ max s.peak (occupied.length+1) := by
  cases eq : s.free with
  | nil =>
    rw [eq,List.append_nil] at all
    have size : occupied.length = s.peak := by simpa using all.length_eq
    simpa [draw,eq,List.range_succ,size] using all.append_right [s.peak]
  | cons k ks =>
    rw [eq] at all
    have low : k < s.peak := List.mem_range.mp (all.subset (by simp))
    simpa [draw,eq,low,Nat.le_max_left] using all

private def Keeps (prior : List Nat) (s t : Pool) :=
  s.peak ≤ t.peak ∧ ∀ i ∈ prior, s.addr i = t.addr i

private theorem reserve_one {uses : E → List Nat} {n prior s z es} (known : Known n prior s)
    (unique : (prior ++ [z]).Nodup) (room : z < n) (touch : z ∈ es.flatMap uses)
    (all : Partition uses prior es s) :
    let next := occupy s z
    let ids := prior ++ [z]
    Known n ids next ∧ Keeps prior s next ∧ Partition uses ids es next ∧
    next.peak ≤ max s.peak (live uses ids es).length := by
  have bound := drawn (s:=s) (occupied:=(live uses prior es).map s.addr) all
  obtain ⟨k,ks,peak,pop⟩ : ∃ k ks peak, draw s = (k,ks,peak) := by exact ⟨_,_,_,rfl⟩
  rw [pop] at bound
  obtain ⟨le,cap,low,occupied,height⟩ := bound
  have place : z < s.table.size := by rw [known.size]; exact room
  have fresh : z ∉ prior := fun h =>
    (List.nodup_append.mp unique).2.2 _ h _ (by simp) rfl
  let next : Pool := ⟨s.table.setIfInBounds z (some k),ks,peak⟩
  have hit : next.get z = some k := by simp [Pool.get,next,place]
  have miss (i) (ne : z ≠ i) : next.get i = s.get i := by
    simp [Pool.get,next,ne]
  have equal (i) (hi : i ∈ prior) : s.addr i = next.addr i := by
    rw [Pool.addr,Pool.addr,miss i (fun eq => fresh (eq ▸ hi))]
  have atGate : live uses (prior ++ [z]) es = live uses prior es ++ [z] := by
    simp [live,List.filter_append,touch,-List.mem_flatMap]
  simp only [occupy,pop]
  refine ⟨⟨by simp [known.size],by have := known.count; simp; omega,?_,?_⟩,⟨le,equal⟩,?_,?_⟩
  · intro i
    by_cases same : z = i
    · subst i
      simp [Pool.get,place]
    · change (next.get i).isSome = true ↔ _
      rw [miss i same,known.placed]
      simp [Ne.symm same]
  · intro i hi
    change next.addr i < peak
    rcases List.mem_append.mp hi with inOld|new
    · rw [← equal i inOld]
      exact Nat.lt_of_lt_of_le (known.inside i inOld) le
    · obtain rfl := List.mem_singleton.mp new
      simpa [Pool.addr,hit] using low
  · have same : (live uses prior es).map next.addr = (live uses prior es).map s.addr :=
      List.map_congr_left fun i hi => (equal _ (List.mem_filter.mp hi).1).symm
    have target : next.addr z = k := by simp [Pool.addr,hit]
    change ((live uses (prior ++ [z]) es).map next.addr ++ ks).Perm _
    rw [atGate,List.map_append,same,List.map_singleton,target]
    exact occupied
  · rw [atGate]
    simpa using height

private theorem reserve {uses : E → List Nat} {n prior s ids es} (known : Known n prior s)
    (unique : (prior ++ ids).Nodup) (room : ∀ i ∈ ids, i < n)
    (touch : ∀ i ∈ ids, i ∈ es.flatMap uses) (all : Partition uses prior es s) :
    let next := enter s ids
    let issued := prior ++ ids
    Known n issued next ∧ Keeps prior s next ∧ Partition uses issued es next ∧
    next.peak ≤ max s.peak (live uses issued es).length := by
  induction ids generalizing prior s with
  | nil =>
    simp only [List.append_nil,enter,List.foldl_nil]
    exact ⟨known,⟨Nat.le_refl _,fun _ _ => rfl⟩,all,Nat.le_max_left _ _⟩
  | cons z ids ih =>
    have eq : prior ++ z::ids = (prior ++ [z]) ++ ids := by simp
    rw [eq] at unique
    obtain ⟨new,rest⟩ := List.forall_mem_cons.mp room
    obtain ⟨contact,later⟩ := List.forall_mem_cons.mp touch
    obtain ⟨good,kept,full,growth⟩ := reserve_one known
      (List.nodup_append.mp unique).1 new contact all
    obtain ⟨endState,stable,part,cost⟩ := ih good unique rest later full
    rw [eq]
    refine ⟨endState,⟨Nat.le_trans kept.1 stable.1,?_⟩,part,?_⟩
    · intro i hi
      exact (kept.2 i hi).trans (stable.2 i (List.mem_append_left _ hi))
    · have more : (live uses (prior ++ [z]) es).length ≤ (live uses ((prior ++ [z]) ++ ids) es).length :=
        by simp only [live,List.filter_append,List.length_append]; omega
      change (enter (occupy s z) ids).peak ≤ _
      omega

private theorem distinct {xs : List Nat} {f : Nat → Nat} (ok : (xs.map f).Nodup) :
    ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map] at ok
    intro i hi j hj eq
    rcases List.mem_cons.mp hi with rfl|tail
    · rcases List.mem_cons.mp hj with rfl|other
      · rfl
      · exact (ok.1 ⟨_,other,eq.symm⟩).elim
    · rcases List.mem_cons.mp hj with rfl|other
      · exact (ok.1 ⟨_,tail,eq⟩).elim
      · exact ih ok.2 _ tail _ other eq

private theorem simultaneous {uses : E → List Nat} {prior es s t} (all : Partition uses prior es s)
    (kept : Keeps prior s t) :
    Fits t.addr t.peak (fun i => i ∈ live uses prior es) := by
  have unique := (List.nodup_append.mp (all.symm.nodup List.nodup_range)).1
  intro i hi
  have before : s.addr i < s.peak := List.mem_range.mp
    (all.subset (List.mem_append_left _ (List.mem_map_of_mem hi)))
  rw [← kept.2 i (List.mem_filter.mp hi).1]
  refine ⟨Nat.lt_of_lt_of_le before kept.1,?_⟩
  intro j hj
  rw [← kept.2 j (List.mem_filter.mp hj).1]
  exact distinct unique i hi j hj

-- Both halves contain the event itself. A new output conflicts with
-- even the final read of every generated operand at the same gate.
def Spans (starts uses : E → List Nat) (prior : List Nat) (es : List E) (slot : Nat → Nat) (peak : Nat) :=
  ∀ k, Fits slot peak (liveAt starts uses es k prior)

theorem spans_cons {starts uses : E → List Nat} {prior e es slot peak} :
    Spans starts uses prior (e :: es) slot peak ↔
      Fits slot peak (fun i => i ∈ live uses (prior ++ starts e) (e::es)) ∧
        Spans starts uses (prior ++ starts e) es slot peak := by
  have first : liveAt starts uses (e::es) 0 prior =
      (fun i => i ∈ live uses (prior ++ starts e) (e::es)) := by
    funext i
    simp only [liveAt,List.take_succ_cons,List.take_zero,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.drop_zero,live,List.mem_filter,List.contains_iff,List.mem_append]
    exact congrArg (· ∧ _) (propext or_comm)
  have more (k) : liveAt starts uses (e::es) (k+1) prior =
      liveAt starts uses es k (prior ++ starts e) := by
    funext i
    simp only [liveAt,List.take_succ_cons,List.flatMap_cons,List.drop_succ_cons,List.mem_append]
    apply propext
    grind
  exact ⟨fun h => ⟨first ▸ h 0,fun k => more k ▸ h (k+1)⟩,fun h => by
    intro k
    cases k with
    | zero => rw [first]; exact h.1
    | succ k => rw [more]; exact h.2 _⟩

-- Lifetime starts and final reads are inclusive on both sides.
-- This independent count is used only in the proof of the peak bound.
def demand (starts uses : E → List Nat) : List Nat → List E → Nat
  | _,[] => 0
  | prior,e::es =>
    let issued := prior ++ starts e
    max (live uses issued (e::es)).length (demand starts uses issued es)

theorem lower {starts uses : E → List Nat} {prior es slot peak} (fit : Spans starts uses prior es slot peak)
    (unique : (prior ++ es.flatMap starts).Nodup) : demand starts uses prior es ≤ peak := by
  induction es generalizing prior with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rw [List.flatMap_cons,← List.append_assoc] at unique
    obtain ⟨here,tail⟩ := spans_cons.mp fit
    have fresh := (List.nodup_append.mp unique).1
    have enough := here.count (show (live uses (prior ++ starts e) (e::es)).Nodup from fresh.filter _)
      (fun _ h => h)
    rw [demand]
    exact Nat.max_le.mpr ⟨enough,ih tail unique⟩

private theorem sweep {starts uses : E → List Nat} {n prior es s} (known : Known n prior s)
    (unique : (prior ++ es.flatMap starts).Nodup)
    (room : ∀ i ∈ es.flatMap starts, i < n)
    (contact : ∀ e ∈ es, ∀ i ∈ starts e, i ∈ uses e)
    (all : Partition uses prior es s) :
    let final := execute starts uses es s
    Known n (prior ++ es.flatMap starts) final ∧
    Keeps prior s final ∧ Spans starts uses prior es final.addr final.peak ∧
    final.peak ≤ max s.peak (demand starts uses prior es) := by
  induction es generalizing prior s with
  | nil =>
    simp only [List.flatMap_nil,List.append_nil]
    exact ⟨known,⟨Nat.le_refl _,fun _ _ => rfl⟩,by simp [Spans,Fits,liveAt],
      Nat.le_max_left _ _⟩
  | cons e es ih =>
    rw [List.flatMap_cons,← List.append_assoc] at unique
    rw [List.flatMap_cons,List.forall_mem_append] at room
    have fresh := (List.nodup_append.mp unique).1
    obtain ⟨now,later⟩ := List.forall_mem_cons.mp contact
    obtain ⟨good,stable,occupied,growth⟩ := reserve known fresh room.1
      (fun i hi => List.mem_append_left _ (now i hi)) all
    let t := retire (enter s (starts e)) (closing uses e es)
    have shape : Known n (prior ++ starts e) t :=
      ⟨good.size,good.count,good.placed,good.inside⟩
    obtain ⟨endState,kept,later,cost⟩ := ih shape unique room.2 later (release good fresh occupied)
    rw [execute_cons,List.flatMap_cons,← List.append_assoc]
    refine ⟨endState,⟨Nat.le_trans stable.1 kept.1,?_⟩,
      spans_cons.mpr ⟨simultaneous occupied kept,later⟩,?_⟩
    · intro i hi
      exact (stable.2 i hi).trans (kept.2 i (List.mem_append_left _ hi))
    · rw [demand]
      change (execute starts uses es t).peak ≤ _
      change t.peak ≤ _ at growth
      omega

theorem allocated (starts uses : E → List Nat) (n : Nat) (es : List E)
    (unique : (es.flatMap starts).Nodup)
    (room : ∀ i ∈ es.flatMap starts, i < n)
    (contact : ∀ e ∈ es, ∀ i ∈ starts e, i ∈ uses e) :
    let c := allocate starts uses n es
    c.slots.size = n ∧ c.peak ≤ n ∧
    (∀ i, if i ∈ es.flatMap starts then c.slot i < c.peak else c.slot i = c.peak) ∧
    Spans starts uses [] es c.slot c.peak ∧ c.peak = demand starts uses [] es := by
  let init : Pool := ⟨Array.replicate n none,[],0⟩
  let final := execute starts uses es init
  have initOk : Known n [] init := by
    refine ⟨by simp [init],Nat.zero_le _,?_,by simp⟩
    intro i
    simp [Pool.get,init,Array.getElem?_replicate]
    split <;> rfl
  have blank : Partition uses [] es init := by simp [Partition,live,init]
  obtain ⟨good,_,fit,cost⟩ := sweep initOk unique room contact blank
  change Known n (es.flatMap starts) final at good
  have size : (es.flatMap starts).length ≤ n := by
    have idFit : Fits id n (fun i => i ∈ es.flatMap starts) :=
      fun i h => ⟨room i h,fun _ _ eq => eq⟩
    exact idFit.count unique (fun _ h => h)
  have actual (i) : final.colors.slot i = (final.get i).getD final.peak := by
    simp only [Pool.colors,Colors.slot,Pool.get,Array.getElem?_map]
    cases final.table[i]? <;> rfl
  have placed (i) (hi : i ∈ es.flatMap starts) : final.colors.slot i = final.addr i := by
    obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp ((good.placed i).mpr hi)
    rw [actual,Pool.addr,h]
    rfl
  have exactPeak : final.peak = demand starts uses [] es := by
    have below := lower fit unique
    have above : final.peak ≤ demand starts uses [] es := by simpa [init,final] using cost
    exact Nat.le_antisymm above below
  change final.colors.slots.size = n ∧ final.peak ≤ n ∧ _
  refine ⟨by simp [Pool.colors,good.size],Nat.le_trans good.count size,?_,?_,exactPeak⟩
  · intro i
    split
    · rename_i hi
      exact (placed _ hi).symm ▸ good.inside i hi
    · rename_i hi
      have no : final.get i = none :=
        Option.not_isSome_iff_eq_none.mp (fun h => hi ((good.placed i).mp h))
      change final.colors.slot i = final.peak
      rw [actual,no]
      rfl
  · intro k i hi
    have inside : ∀ j, liveAt starts uses es k [] j → j ∈ es.flatMap starts := by
      intro j h
      rw [liveAt,List.append_nil] at h
      obtain ⟨e,hit,read⟩ := List.mem_flatMap.mp h.1
      exact List.mem_flatMap.mpr ⟨e,List.mem_of_mem_take hit,read⟩
    change final.colors.slot i < final.peak ∧ _
    rw [placed _ (inside _ hi)]
    refine ⟨(fit k i hi).1,?_⟩
    intro j hj
    change final.colors.slot i = final.colors.slot j → i = j
    rw [placed _ (inside _ hi),placed _ (inside _ hj)]
    exact (fit k i hi).2 j hj

-- A projection of Rust's last-use array at wire i. The gate index
-- advances once even when the operands repeat or the row is a comparison.
private def mark (uses : E → List Nat) (i : Nat) (s : Nat × Option Nat) (g : E) :=
  (s.1+1, if (uses g).contains i then some s.1 else s.2)

def lastRead (uses : E → List Nat) (gs : List E) (i : Nat) := (gs.foldl (mark uses i) (0,none)).2

private theorem scan_last (uses : E → List Nat) (gs : List E) (i k : Nat) (old : Option Nat) :
    let result := gs.foldl (mark uses i) (k,old)
    result.1 = k+gs.length ∧
    if i ∈ gs.flatMap uses then ∃ j, result.2 = some j ∧ k ≤ j ∧ j < result.1
    else result.2 = old := by
  induction gs generalizing k old with
  | nil => simp
  | cons g gs ih =>
    specialize ih (k+1) (if (uses g).contains i then some k else old)
    simp only [List.foldl_cons,mark,List.length_cons,List.flatMap_cons,List.mem_append]
    refine ⟨by rw [ih.1]; omega,?_⟩
    by_cases later : i ∈ gs.flatMap uses
    · obtain ⟨j,e,lo,hi⟩ := (if_pos later ▸ ih.2)
      rw [if_pos (Or.inr later)]
      exact ⟨j,e,by omega,hi⟩
    · have same := ih.2
      rw [if_neg later] at same
      by_cases here : i ∈ (uses g)
      · rw [if_pos (Or.inl here)]
        refine ⟨k,?_,Nat.le_refl _,?_⟩
        · simpa [here] using same
        · rw [ih.1]; omega
      · rw [if_neg (not_or.mpr ⟨here,later⟩)]
        simpa [here] using same

theorem last_here (uses : E → List Nat) {g : E} {i} (here : i ∈ (uses g)) (pre post : List E) :
    lastRead uses (pre ++ g::post) i = some pre.length ↔ i ∉ post.flatMap uses := by
  have k : (pre.foldl (mark uses i) (0,none)).1 = pre.length := by
    simpa using (scan_last uses pre i 0 none).1
  simp only [lastRead,List.foldl_append,List.foldl_cons,mark,k,if_pos (List.contains_iff.mpr here)]
  have tail := (scan_last uses post i (pre.length+1) (some pre.length)).2
  split at tail
  · obtain ⟨j,eq,lo,_⟩ := tail
    rw [eq]
    simp_all only [Option.some.injEq,not_true_eq_false,iff_false]
    omega
  · simp_all

theorem last_earlier (uses : E → List Nat) (pre post : List E) (i) :
    (∀ j, lastRead uses (pre++post) i = some j → j < pre.length) ↔
      i ∉ post.flatMap uses := by
  have start := scan_last uses pre i 0 none
  rw [lastRead,List.foldl_append]
  obtain ⟨k,acc,eq⟩ : ∃ k acc, pre.foldl (mark uses i) (0,none) = (k,acc) := ⟨_,_,rfl⟩
  rw [eq] at start ⊢
  simp only [Nat.zero_add,Nat.zero_le,true_and] at start
  obtain ⟨rfl,saved⟩ := start
  have tail := (scan_last uses post i pre.length acc).2
  split at tail
  · obtain ⟨j,eq,lo,_⟩ := tail
    rw [eq]
    simp_all
  · rw [tail]
    split at saved <;> grind

#print axioms last_here
#print axioms last_earlier
#print axioms allocated
#print axioms lower

-- A relabeling changes table keys only. The available slots, their
-- order, and the peak reached so far agree after every event.
structure Renaming (n : Nat) (f : Nat → Nat) : Prop where
  inside : ∀ i, f i < n ↔ i < n
  eq : ∀ i j, f i = f j ↔ i = j

theorem Renaming.mem {n f} (valid : Renaming n f) {i xs} :
    f i ∈ List.map f xs ↔ i ∈ xs := by simp [valid.eq]

private structure Matches (n : Nat) (f : Nat → Nat) (s t : Pool) : Prop where
  left : s.table.size = n
  right : t.table.size = n
  free : s.free = t.free
  peak : s.peak = t.peak
  address : ∀ i, s.get i = t.get (f i)

private theorem mapped_write {n f s t} (valid : Renaming n f) (ok : Matches n f s t) (z) :
    Matches n f (occupy s z) (occupy t (f z)) := by
  have same : draw s = draw t := by simp [draw,ok.free,ok.peak]
  rw [occupy,occupy,same]
  refine ⟨by simp [ok.left],by simp [ok.right],rfl,rfl,?_⟩
  intro i
  simp only [Pool.get,Array.getElem?_setIfInBounds,ok.left,ok.right,valid.eq,valid.inside]
  split
  · rfl
  · exact ok.address i

private theorem mapped_enter {n f s t} (valid : Renaming n f) (ok : Matches n f s t) (ids) :
    Matches n f (enter s ids) (enter t (ids.map f)) := by
  induction ids generalizing s t with
  | nil => exact ok
  | cons i ids ih => exact ih (mapped_write valid ok i)

private theorem mapped_retire {n f s t} (ok : Matches n f s t) (ids) :
    Matches n f (retire s ids) (retire t (ids.map f)) := by
  refine ⟨ok.left,ok.right,?_,ok.peak,ok.address⟩
  have eq : s.get = t.get ∘ f := funext ok.address
  simp [retire,List.filterMap_map,eq,ok.free]

private theorem mapped_once {n f} (valid : Renaming n f) (xs : List Nat) :
    (xs.map f).eraseDups = xs.eraseDups.map f := by
  match xs with
  | [] => rfl
  | i::xs =>
    have same : (fun j => !(f j == f i)) = (fun j => !(j == i)) := by
      funext j
      apply Bool.eq_iff_iff.mpr
      simp [← Bool.not_eq_true,valid.eq]
    rw [List.map_cons,List.eraseDups_cons,List.filter_map,List.eraseDups_cons,List.map_cons,
      Function.comp_def,same,mapped_once valid]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem mapped_closing {uses : E → List Nat} {n f} (valid : Renaming n f)
    {rename : E → E} (access : ∀ e, uses (rename e) = (uses e).map f) (e es) :
    closing uses (rename e) (es.map rename) = (closing uses e es).map f := by
  have later : (es.map rename).flatMap uses = (es.flatMap uses).map f := by
    induction es with
    | nil => rfl
    | cons a es ih => simp [access,ih]
  rw [closing,closing,access,mapped_once valid,List.filter_map,later]
  congr 1
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff,valid.mem]

private theorem mapped_steps {starts uses : E → List Nat} {n f} (valid : Renaming n f)
    {rename : E → E} (birth : ∀ e, starts (rename e) = (starts e).map f)
    (access : ∀ e, uses (rename e) = (uses e).map f)
    (es : List E) {s t} (ok : Matches n f s t) :
    Matches n f (execute starts uses es s) (execute starts uses (es.map rename) t) := by
  induction es generalizing s t with
  | nil => exact ok
  | cons e es ih =>
    rw [List.map_cons,execute_cons,execute_cons,birth,mapped_closing valid access]
    exact ih (mapped_retire (mapped_enter valid ok _) _)

theorem transport {starts uses : E → List Nat} {n f} (valid : Renaming n f)
    {rename : E → E} (birth : ∀ e, starts (rename e) = (starts e).map f)
    (access : ∀ e, uses (rename e) = (uses e).map f) (es : List E) :
    let left := allocate starts uses n es
    let right := allocate starts uses n (es.map rename)
    right.peak = left.peak ∧ ∀ i, right.slot (f i) = left.slot i := by
  let init : Pool := ⟨Array.replicate n none,[],0⟩
  have initial : Matches n f init init := by
    refine ⟨by simp [init],by simp [init],rfl,rfl,?_⟩
    intro i
    simp [Pool.get,init,Array.getElem?_replicate,valid.inside]
  have eq := mapped_steps valid birth access es initial
  have get (s : Pool) (i : Nat) : s.colors.slot i = (s.get i).getD s.peak := by
    simp only [Pool.colors,Colors.slot,Pool.get,Array.getElem?_map]
    cases s.table[i]? <;> rfl
  refine ⟨eq.peak.symm,?_⟩
  intro i
  simp only [allocate,get]
  rw [eq.address,eq.peak]

#print axioms transport
end No.FreeList
