import RangePreference

/- The ordinary decoder stores the supplied prefix and appends only
   the missing part of each emitted bit and its deferred complements.
   Compare this buffer with all exact replays extending the prefix. -/
namespace No.RangeBound.Preference
set_option autoImplicit false
open Window (Bits)
open BitTape (number canonical number_append number_cons number_padding)

variable {w v : Window} {base n i : Nat} {bits used input pref : Bits}
  {past : List Request} {s t : Cursor}

-- A zero deficit corresponds to skipping the resize.
def flush (bits : Bits) (start deferred : Nat) (bit : Bool) :=
  let next := if bits.length = start then bits ++ [bit] else bits
  next ++ List.replicate (start+1+deferred-next.length) (!bit)

private theorem flush_eq (start deferred : Nat) (bit : Bool) (bound : start ≤ bits.length) :
    flush bits start deferred bit =
      bits ++ (bit :: List.replicate deferred (!bit)).drop (bits.length-start) := by
  unfold flush
  split
  next eq => simp [eq]
  next ne =>
    have h : bits.length-start = bits.length-start-1+1 := by omega
    conv => rhs; rw [h]
    rw [List.drop_succ_cons,List.drop_replicate]
    simp only [show start+1+deferred-bits.length = deferred-(bits.length-start-1) by omega]

private theorem same_number {x y : Bits} (len : x.length = y.length) (eq : number x = number y) :
    x = y := by
  have a := (canonical x).2
  rw [len,eq,(canonical y).2] at a
  exact a.symm

private theorem packet (ok : w.Valid used) (step : w.shift = some base)
    (half : base ≠ 2^30) :
    used.take (w.emitted+1+w.deferred) =
      used.take w.emitted ++ (decide (base = 2^31) :: List.replicate w.deferred
        (!decide (base = 2^31))) := by
  obtain ⟨valid,left,_⟩ := Window.moved ok step
  have cut : base ≤ w.low ∧ (base = 0 ∨ base = 2^31) := by
    unfold Window.shift at step
    grind
  have enough := valid.committed
  simp only [Window.move,if_neg half] at enough
  apply same_number
  · simp; omega
  have formula : (w.move base).origin used = (w.origin used+base)*2 := by
    simp only [Window.move] at left
    simp only [Window.origin,Window.move] at *
    omega
  simp only [Window.origin,Window.move,if_neg half,offset,Nat.pow_zero,Nat.zero_add] at formula
  rw [number_append,number_cons,List.length_cons,List.length_replicate,
    Nat.pow_succ,← Nat.mul_assoc]
  rw [Nat.pow_add,← Nat.mul_assoc] at formula
  have pad := number_padding w.deferred
  rcases cut.2 with rfl|rfl <;> simp <;> omega


private theorem take_eq {short : Bits} (pre : short <+: input) {n : Nat} (h : n ≤ short.length) :
    input.take n = short.take n := by
  obtain ⟨_,rfl⟩ := pre
  exact List.take_append_of_le_length h

private theorem flush_matches (ok : w.Valid used) (step : w.shift = some base)
    (half : base ≠ 2^30) (consumed : used <+: input)
    (stored : bits <+: input) (enough : w.emitted ≤ bits.length) :
    flush bits w.emitted w.deferred (decide (base = 2^31)) <+: input := by
  have done := (Window.moved ok step).1.committed
  simp only [Window.move,if_neg half,Nat.add_zero] at done
  have word := packet ok step half
  rw [← take_eq consumed done] at word
  have eq := congrArg (List.drop bits.length) word
  have h : (used.take w.emitted).length = w.emitted := by simp; omega
  rw [List.drop_append,h,List.drop_eq_nil_of_le (show (used.take w.emitted).length ≤ bits.length by omega),
    List.nil_append] at eq
  rw [flush_eq _ _ _ enough,← eq,List.drop_take]
  obtain ⟨tail,rfl⟩ := stored
  rw [List.drop_left]
  exact ⟨_,by rw [List.append_assoc,List.take_append_drop]⟩

def write (w : Window) (base : Nat) (bits : Bits) :=
  if base = 2^30 then bits
  else flush bits w.emitted w.deferred (decide (base = 2^31))

def emit (w : Window) (bits : Bits) : Nat → Bits
  | 0 => bits
  | k+1 => match w.shift with
    | none => bits
    | some r => emit (w.move r) (write w r bits) k

private theorem write_size (ready : w.emitted ≤ bits.length) :
    bits <+: write w base bits ∧
      (write w base bits).length = max bits.length (w.move base).emitted := by
  by_cases h : base = 2^30
  · simp [write,h,Window.move,ready]
  rw [write,if_neg h,flush_eq _ _ _ ready]
  refine ⟨List.prefix_append ..,?_⟩
  simp [Window.move,h]
  omega

theorem emit_size (k : Nat) (ready : w.emitted ≤ bits.length) :
    bits <+: emit w bits k ∧
      (emit w bits k).length = max bits.length (w.settle k).emitted ∧
      w.emitted ≤ (w.settle k).emitted := by
  induction k generalizing w bits with
  | zero => simp [emit,Window.settle,ready]
  | succ k ih =>
    rw [emit,Window.settle]
    cases w.shift with
    | none => simp [ready]
    | some r =>
      obtain ⟨pre,size⟩ := write_size (base := r) ready
      obtain ⟨next,len,inc⟩ := ih (w := w.move r) (bits := write w r bits) (by omega)
      have le : w.emitted ≤ (w.move r).emitted := by simp [Window.move]; split <;> omega
      dsimp only
      exact ⟨pre.trans next,by omega,by omega⟩

theorem emit_matches (ok : v.Valid used) (shape : Same w v) (k : Nat)
    (consumed : used <+: input) (stored : bits <+: input) (ready : w.emitted ≤ bits.length) :
    emit w bits k <+: input ∧ Same (w.settle k) (v.settle k) := by
  induction k generalizing w v bits with
  | zero => exact ⟨stored,shape⟩
  | succ k ih =>
    have shifts : w.shift = v.shift := by simp only [Window.shift,shape.1,shape.2.1]
    rw [emit,Window.settle,Window.settle,shifts]
    cases shift : v.shift with
    | none => exact ⟨stored,shape⟩
    | some r =>
      apply ih (Window.moved ok shift).1
      · simp [Window.move,Same,shape.1,shape.2.1,shape.2.2.1,shape.2.2.2]
      · unfold write
        split
        · exact stored
        next half =>
          rw [shape.2.2.1,shape.2.2.2]
          exact flush_matches ok shift half consumed stored (shape.2.2.1 ▸ ready)
      · rw [(write_size ready).2]
        exact Nat.le_max_right _ _


def buffer (w : Window) (bits : Bits) (n i : Nat) :=
  emit (clip w n i) bits 32

-- All address replays through the same branch agree on the stored
-- bits, even when a replay still has unread input.
structure Stored (pref : Bits) (past : List Request) (w : Window) (bits : Bits) : Prop where
  original : pref <+: bits
  enough : w.emitted ≤ bits.length
  reads : ∀ input t, pref <+: input → replay input past = some t →
    Same w t.window ∧ bits <+: input

theorem Stored.initial (hit : replay pref past = some s) (n : Nat) :
    Stored pref past (unfinished s n).known pref := by
  have eq := scan_same n (cell s.window n) s.window s.rest
  have ok := replayed hit
  constructor
  · exact List.prefix_rfl
  · unfold unfinished
    rw [← eq.2.2.1,ok.same,List.length_append]
    have := ok.range.committed
    omega
  rintro _ t ⟨more,rfl⟩ here
  cases Option.some.inj ((replay_more hit more).symm.trans here)
  exact ⟨⟨eq.1.symm,eq.2.1.symm,eq.2.2.1.symm,eq.2.2.2.symm⟩,List.prefix_append ..⟩

private theorem target {n i : Nat} (valid : s.Valid input) (many : 1 < n)
    (hit : s.take (request n i) = some t) (shape : Same w s.window) :
    ∃ v used, v.Valid used ∧ used <+: input ∧ Same (clip w n i) v ∧
      t.window = v.renormalize := by
  have legal := (valid.child hit).legal
  have part : Partition n s.window.low s.window.high (cell s.window n) :=
    Request.partition legal valid.room
  obtain ⟨seen,rest,fit⟩ := Window.scanned valid.range part s.rest
  let r := Window.scan n (cell s.window n) s.window s.rest
  rw [Cursor.take,if_pos legal,if_neg (by change n ≠ 1; omega)] at hit
  change (if r.choice = some i then some ⟨r.state (cell s.window n),
    s.used ++ s.rest.take (s.rest.length-r.unused.length),r.unused⟩ else none) = some t at hit
  have chosen : r.choice = some i := by
    split at hit
    next yes => exact yes
    · contradiction
  obtain ⟨_,good,_⟩ := fit.selected part valid.range.bounds.2.2.2 chosen
  refine ⟨_,_,good,⟨r.unused,by rw [valid.same,rest]; simp [r]⟩,?_,?_⟩
  · have cells : cell w n = cell s.window n := by unfold cell; rw [shape.1,shape.2.1]
    exact ⟨congrFun cells _,congrFun cells _,shape.2.2.1.trans fit.first.symm,
      shape.2.2.2.trans fit.delayed.symm⟩
  rw [if_pos chosen] at hit
  cases hit
  exact show r.state (cell s.window n) = _ from by rw [Window.Read.state,chosen]

theorem Stored.child (record : Stored pref past w bits) (many : 1 < n) (i : Nat) :
    Stored pref (past ++ [request n i]) (descend w n i) (buffer w bits n i) := by
  have size := emit_size (w := clip w n i) 32 record.enough
  refine ⟨record.original.trans size.1,?_,?_⟩
  · rw [buffer,size.2.1]
    exact Nat.le_max_right _ _
  intro input t pre hit
  rw [replay,List.foldlM_append] at hit
  obtain ⟨s,prior,next⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨shape,stored⟩ := record.reads _ _ pre prior
  obtain ⟨u,step,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  obtain ⟨v,used,good,taken,same,normal⟩ := target (replayed prior) many step shape
  obtain ⟨out,moved⟩ := emit_matches good same 32 taken stored record.enough
  exact ⟨by rw [normal]; exact moved,out⟩


theorem Stored.prefix (record : Stored pref past w bits) (pre : pref <+: input)
    (hit : replay input past = some s) :
    s.used.take s.window.emitted = bits.take w.emitted := by
  obtain ⟨eq,sub⟩ := record.reads _ _ pre hit
  have valid := replayed hit
  have first : s.used <+: input := ⟨_,valid.same.symm⟩
  rw [← take_eq first (by have := valid.range.committed; omega),← eq.2.2.1,take_eq sub record.enough]

theorem Stored.display (record : Stored pref past w bits) (pre : pref <+: input)
    (hit : replay input past = some s) {α : Type} (answer : Option α) :
    receive (input,past,answer) = some ((⟨w,bits,[]⟩ : Cursor).receipt answer) := by
  obtain ⟨shape,_⟩ := record.reads _ _ pre hit
  simp [receive,hit,Cursor.receipt,record.prefix pre hit,shape.1,shape.2.1,shape.2.2.2]

theorem Stored.coordinates (record : Stored pref past w bits) (pre : pref <+: input)
    (hit : replay input past = some s) :
    s.window.origin s.used = w.origin bits ∧ s.window.depth = w.depth := by
  obtain ⟨shape,_⟩ := record.reads _ _ pre hit
  simp [Window.origin,record.prefix pre hit,Window.depth,shape.2.2.1,shape.2.2.2]

-- Exact child coordinates for the actual buffer, even when neither
-- clipped interval is a binary cylinder.
theorem Stored.interval (record : Stored pref past w bits) (many : 1 < n)
    (live : Covered pref (past ++ [request n i]) (descend w n i)) :
    (⟨w,bits,[]⟩ : Cursor).Child (request n i) ⟨descend w n i,buffer w bits n i,[]⟩ := by
  obtain ⟨input,v,sub,_,hit,_⟩ := live.terminal (none : Option Unit)
  obtain ⟨after,depth⟩ := (record.child many i).coordinates sub hit
  obtain ⟨shape,_⟩ := (record.child many i).reads _ _ sub hit
  change Same (descend w n i) v at shape
  rw [replay,List.foldlM_append] at hit
  obtain ⟨s,prior,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,taken,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have step := (replayed prior).child taken
  obtain ⟨before,old⟩ := record.coordinates sub prior
  obtain ⟨parent,_⟩ := record.reads _ _ sub prior
  have cuts : (request n i).boundary s.window = (request n i).boundary w := by
    simp [Request.boundary,←parent.1,←parent.2.1]
  refine ⟨step.legal,step.inside,fun eq => by change n = 1 at eq; omega,?_,?_,?_⟩
  · rw [← old,← depth]; exact step.finer
  · simpa only [before,old,after,depth,cuts,← shape.1] using step.low
  · simpa only [before,old,after,depth,cuts,← shape.2.1] using step.high

def written (w : Window) (bits : Bits) : List Hint → Bits
  | [] => bits
  | h::hs =>
    let i := prefer w h.arity h.index
    written (descend w h.arity i) (buffer w bits h.arity i) hs

theorem Stored.path (record : Stored pref past w bits) (hints : List Hint) :
    Stored pref (past ++ (follow w hints).1) (follow w hints).2 (written w bits hints) := by
  induction hints generalizing w bits past with
  | nil => simpa [follow,written]
  | cons h hs ih =>
    simpa only [follow,written,List.append_assoc,List.singleton_append] using
      ih (record.child h.many (prefer w h.arity h.index))


theorem Stored.kept (record : Stored pref past w bits) (c : Covered pref past w) :
    Covered bits past w := by
  refine ⟨c.bounds,c.room,?_⟩
  intro x here
  obtain ⟨v,eq,point,addr,sub,replayed⟩ := c.cover x here
  exact ⟨v,eq,point,addr,(record.reads _ _ sub replayed).2,replayed⟩

-- The supplied key may overlap a packet and the buffer may still be
-- too short to force the path. It nevertheless determines both bounds
-- of the checked receipt, and every retained slot can still replay.
theorem recorded (start : replay pref past = some s) (h : Hint) (hs : List Hint)
    (wait : (unfinished s h.arity).choice = none) :
    let w := (unfinished s h.arity).known
    let run := follow w (h::hs)
    let saved := written w pref (h::hs)
    Stored pref (past ++ run.1) run.2 saved ∧ Covered saved (past ++ run.1) run.2 := by
  have record := (Stored.initial start h.arity).path (h::hs)
  exact ⟨record,record.kept (completion start h hs wait)⟩

-- The leading one is already present. The first choice defers its
-- complement and the next appends only the missing zero.
#guard Id.run do
  let w := (unfinished (.start [true]) 3).known
  let h : Hint := ⟨3,0,by decide,by decide,by decide⟩
  let g : Hint := ⟨5,4,by decide,by decide,by decide⟩
  return (follow w [h]).2.deferred == 1 && written w [true] [h] == [true] &&
    written w [true] [h,g] == [true,false]

#print axioms emit_size
#print axioms emit_matches
#print axioms Stored.display
#print axioms Stored.interval
#print axioms Stored.kept
#print axioms recorded
end No.RangeBound.Preference
