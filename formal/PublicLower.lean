import PublicNatural
import PublicExtend

/- Lower one expression in physical coordinates against the original
   ordered plan or its current extension. Reuse follows the exact same
   argument order and first matching definition as the source reader. -/
namespace No.PublicLower
open Record (Plan values)
open Index (Ix eval)
open PublicNatural (port)
open SourceText (output)
open PublicExtend

def Bounded (limit : Nat) (ρ : Index.Env) : Ix → Prop
  | .var i => ρ i < limit
  | .lit n => n < limit
  | .add x y => Bounded limit ρ x ∧ Bounded limit ρ y ∧ eval ρ (.add x y) < limit
  | .mul x y => Bounded limit ρ x ∧ Bounded limit ρ y ∧ eval ρ (.mul x y) < limit

variable {p : Plan} {e a b : Ix} {i j k n : Nat} {m : Bool}

theorem ported (hit : port p e = some i) : i < p.slots.length := by
  obtain ⟨t,_,ok⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard,Option.bind_eq_some_iff,Scalar.address_iff] at ok
  obtain ⟨scope,rfl⟩ := ok
  cases t <;> simp [Scalar.allocated,Scalar.wire] at scope ⊢
  · exact scope
  · exact (List.getElem?_eq_some_iff.mp scope).choose
  · exact scope.1
  · exact scope.1

private def node (m : Bool) := if m then Ix.mul else Ix.add

private theorem binary :
    port p (node m a b) = some k ↔ ∃ i j, port p a = some i ∧ port p b = some j ∧
      output p m i j = some k ∧ k < p.slots.length := by
  cases m <;> cases ha : SourceText.annotate p a <;> cases hb : SourceText.annotate p b <;>
    simp [node,port,SourceText.annotate,ha,hb,Option.bind_eq_some_iff,guard]

  all_goals
    constructor
    · rintro ⟨_,⟨_,got,rfl⟩,ready,rfl⟩
      simp only [Scalar.address,Bool.and_eq_true,decide_eq_true_eq] at ready
      exact ⟨_,⟨ready.1.2,rfl⟩,_,⟨ready.2,rfl⟩,got,ready.1.1⟩
    · rintro ⟨_,⟨left,rfl⟩,_,⟨right,rfl⟩,got,inside⟩
      exact ⟨_,⟨_,got,rfl⟩,by simp only [Scalar.address,left,right,inside,decide_true, Bool.and_self],rfl⟩

private theorem indexed {slots : Record.Slots} (mem : some n ∈ slots) :
    slots[slots.idxOf (some n)]? = some (some n) := by
  induction slots with
  | nil => contradiction
  | cons x xs ih =>
    by_cases same : x = some n
    · subst x; simp
    · rw [List.idxOf_cons,beq_eq_false_iff_ne.mpr same]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm same))

private theorem literal :
    port p (.lit n) = some i ↔ some n ∈ p.slots ∧ p.slots.idxOf (some n) = i := by
  simp [port,SourceText.annotate,guard,Option.bind_eq_some_iff,List.idxOf_lt_length_iff]
  constructor
  · rintro ⟨_,⟨mem,rfl⟩,_,rfl⟩
    exact ⟨mem,rfl⟩
  · rintro ⟨mem,rfl⟩
    exact ⟨_,⟨mem,rfl⟩,by rw [Scalar.address,decide_eq_true_iff]; exact indexed mem,rfl⟩

abbrev Result := List Op × Nat

private def operation (m : Bool) := if m then Op.mul else Op.add

private def existing (p : Plan) : Op → Option Nat
  | .lit n => port p (.lit n)
  | .add i j => output p false i j
  | .mul i j => output p true i j

private def room (p : Plan) (op : Op) :=
  decide (p.slots.length < 4096 ∧ p.gates.length + (op.gates p.slots.length).length ≤ 16384)

-- Intern by the same ordered operands as source annotations. A literal
-- or binary node is appended only if the existing plan has no match.
private def intern (p : Plan) (op : Op) : Option Result := do
  if let some i := existing p op then
    guard (i < p.slots.length)
    return ([],i)
  guard (room p op ∧ op.inputs p)
  return ([op],p.slots.length)

private def extend (p : Plan) : List Op → Plan
  | [] => p
  | op::ops => plan p (op::ops)

@[simp] private theorem extend_eq (p : Plan) (ops : List Op) : extend p ops = plan p ops := by
  cases ops <;> simp [extend]

private def combine (p : Plan) (m : Bool) (left : Option Result)
    (right : Plan → Option Result) : Option Result := do
  let (xs,i) ← left
  let q := extend p xs
  let (ys,j) ← right q
  let (zs,k) ← intern (extend q ys) (operation m i j)
  return (xs ++ ys ++ zs,k)

private def visit (p : Plan) : Ix → Option Result
  | .var i => some ([],i)
  | .lit n => intern p (.lit n)
  | .add a b => combine p false (visit p a) (fun q => visit q b)
  | .mul a b => combine p true (visit p a) (fun q => visit q b)

-- The variables of the original expression may never reference slots
-- introduced later, including those allocated for an earlier operand.
def lower (p : Plan) (e : Ix) : Option Result := do
  guard (Scoped p ∧ e.fits p.slots.length)
  visit p e

variable {ops : List Op} {ws : List Nat}

theorem «scoped» (hit : lower p e = some (ops,i)) : e.fits p.slots.length = true := by
  simp [lower,guard,Option.bind_eq_some_iff] at hit
  exact hit.1.2

private theorem variable_port :
    port p (.var i) = some j ↔ i < p.slots.length ∧ i = j := by
  simp [port,SourceText.annotate,guard,Scalar.address,Scalar.wire,Option.bind_eq_some_iff]

private theorem unchanged (hit : output p m i j = some k) (ops : List Op) :
    output (plan p ops) m i j = some k := by
  unfold output at *
  rw [plan,List.findSome?_append,hit]
  rfl

theorem stable (hit : port p e = some i) (ops : List Op) :
    port (plan p ops) e = some i := by
  induction e generalizing i with
  | var v =>
    rw [variable_port] at hit ⊢
    exact ⟨Nat.lt_of_lt_of_le hit.1 (le_slots p ops),hit.2⟩
  | lit n =>
    rw [literal] at hit ⊢
    simp [plan,List.idxOf_append,hit.1,hit.2]
  | add a b ha hb | mul a b ha hb =>
    all_goals
      have step {m : Bool} (got : port p (node m a b) = some i) :
          port (plan p ops) (node m a b) = some i := by
        obtain ⟨j,k,left,right,out,fit⟩ := binary.mp got
        exact binary.mpr ⟨j,k,ha left,hb right,unchanged out ops,
          Nat.lt_of_lt_of_le fit (le_slots p ops)⟩
      first | exact step (m:=false) hit | exact step (m:=true) hit

private theorem created {op : Op} (miss : existing p op = none) :
    existing (one p op) op = some p.slots.length := by
  cases op with
  | lit n =>
    apply literal.mpr
    have absent : some n ∉ p.slots := by
      intro mem
      have found : existing p (.lit n) = some (p.slots.idxOf (some n)) := literal.mpr ⟨mem,rfl⟩
      rw [miss] at found
      contradiction
    simp [one_slots,Op.slot,List.idxOf_append,absent]
  | add i j | mul i j =>
    simp only [existing,output] at miss ⊢
    rw [one_gates,List.findSome?_append,miss]
    simp [Op.gates]

private theorem intern_iff {op : Op} :
    intern p op = some (ops,i) ↔
      (existing p op = some i ∧ i < p.slots.length ∧ ops = []) ∨
      (existing p op = none ∧ room p op ∧ op.inputs p ∧ ops = [op] ∧ i = p.slots.length) := by
  unfold intern
  cases found : existing p op <;> simp [guard,Option.bind_eq_some_iff] <;> grind

private theorem located {op : Op} (s : Scoped p) (hit : intern p op = some (ops,i)) :
    Valid p ops ∧ existing (plan p ops) op = some i ∧ i < (plan p ops).slots.length := by
  rcases intern_iff.mp hit with ⟨prior,lt,rfl⟩ | ⟨miss,_,ok,rfl,rfl⟩
  · simp [prior,lt]
  · exact ⟨⟨⟨s,ok⟩,trivial⟩,created miss,by simp [slots_length]⟩

private theorem fits_mono {n m : Nat} (h : e.fits n = true) (l : n ≤ m) : e.fits m = true := by
  induction e with
  | var i => simp [Ix.fits] at h ⊢; omega
  | lit => rfl
  | add a b ha hb | mul a b ha hb =>
    simp only [Ix.fits,Bool.and_eq_true] at h ⊢
    exact ⟨ha h.1,hb h.2⟩

private theorem paired (hit : visit p (node m a b) = some (ops,k)) :
    ∃ xs i ys j zs, visit p a = some (xs,i) ∧ visit (plan p xs) b = some (ys,j) ∧
      intern (plan (plan p xs) ys) (operation m i j) = some (zs,k) ∧ ops = xs ++ ys ++ zs := by
  cases m <;> simp [visit,node,combine,Option.bind_eq_some_iff] at hit <;>
    obtain ⟨xs,i,hx,ys,j,hy,zs,hz,eq⟩ := hit <;>
    exact ⟨xs,i,ys,j,zs,hx,hy,hz,by rw [List.append_assoc,eq]⟩

private theorem visit_ok (hit : visit p e = some (ops,i)) (s : Scoped p)
    (fit : e.fits p.slots.length = true) : Valid p ops ∧ port (plan p ops) e = some i := by
  induction e generalizing p ops i with
  | var j =>
    cases hit
    simp [variable_port,Ix.fits] at fit ⊢
    exact fit
  | lit n =>
    obtain ⟨v,out,_⟩ := located (op:=.lit n) s hit
    exact ⟨v,out⟩
  | add a b ha hb | mul a b ha hb =>
    all_goals
      simp only [Ix.fits,Bool.and_eq_true] at fit
      have step {m : Bool} (got : visit p (node m a b) = some (ops,i)) :
          Valid p ops ∧ port (plan p ops) (node m a b) = some i := by
        obtain ⟨xs,x,ys,y,zs,hx,hy,hz,rfl⟩ := paired got
        obtain ⟨vx,l⟩ := ha hx s fit.1
        obtain ⟨vy,r⟩ := hb hy (scope vx s) (fits_mono fit.2 (le_slots ..))
        obtain ⟨vz,out,lt⟩ := located (scope vy (scope vx s)) hz
        rw [valid_append,valid_append,plan_append,plan_append,plan_append]
        refine ⟨⟨⟨vx,vy⟩,vz⟩,binary.mpr ⟨x,y,stable (stable l ys) zs,stable r zs,?_,lt⟩⟩
        cases m <;> exact out
      first | exact step (m:=false) hit | exact step (m:=true) hit

private theorem lower_ok (hit : lower p e = some (ops,i)) :
    Scoped p ∧ e.fits p.slots.length = true ∧ visit p e = some (ops,i) := by
  simpa [lower,guard,Option.bind_eq_some_iff,and_assoc] using hit

theorem correct (hit : lower p e = some (ops,i)) :
    Valid p ops ∧ port (plan p ops) e = some i ∧ i < (plan p ops).slots.length := by
  obtain ⟨s,fit,got⟩ := lower_ok hit
  obtain ⟨ok,out⟩ := visit_ok got s fit
  exact ⟨ok,out,ported out⟩

-- Extending a record preserves the values and range obligations of
-- expressions whose variables belong to its original prefix.
theorem transfer {ys : List Nat} {limit : Nat} (fit : e.fits n = true)
    (prefixEq : ys.take n = ws) :
    eval (values ys) e = eval (values ws) e ∧
      (Bounded limit (values ys) e ↔ Bounded limit (values ws) e) := by
  induction e with
  | var i =>
    have small : i < n := by simpa [Ix.fits] using fit
    simp [← prefixEq,eval,Bounded,values,List.getElem?_take_of_lt small]
  | lit => exact ⟨rfl,Iff.rfl⟩
  | add a b ha hb | mul a b ha hb =>
    simp only [Ix.fits,Bool.and_eq_true] at fit
    obtain ⟨aEq,aOk⟩ := ha fit.1
    obtain ⟨bEq,bOk⟩ := hb fit.2
    simp only [Bounded,eval,aEq,bEq,aOk,bOk,and_self,iff_self,eq_self]

private theorem added {op : Op} (hit : intern p op = some (ops,i)) (s : Scoped p)
    (yes : Solved p ws) (small : op.eval (values ws) < 2^p.width) :
    ∃ zs, Solved (plan p ops) zs ∧ zs.take p.slots.length = ws := by
  rcases intern_iff.mp hit with ⟨_,_,rfl⟩ | ⟨_,_,ok,rfl,rfl⟩
  · exact ⟨ws,by simpa using yes,by rw [← yes.length,List.take_length]⟩
  · exact ⟨ws ++ [op.eval (values ws)],
      (one_iff ⟨s,ok⟩).mpr ⟨ws,yes,small,rfl⟩,by rw [← yes.length,List.take_left]⟩

private theorem chain {r t : List Nat} {m : Nat}
    (a : r.take n = ws) (b : t.take m = r) (le : n ≤ m) : t.take n = ws := by
  rw [← a,← b,List.take_take,Nat.min_eq_left le]

private theorem visit_complete (hit : visit p e = some (ops,i)) (s : Scoped p)
    (fit : e.fits p.slots.length = true)
    (yes : Solved p ws) (small : Bounded (2^p.width) (values ws) e) :
    ∃ zs, Solved (plan p ops) zs ∧ zs.take p.slots.length = ws := by
  induction e generalizing p ops i ws with
  | var =>
    cases hit
    exact ⟨ws,by simpa using yes,by rw [← yes.length,List.take_length]⟩
  | lit n => exact added (op:=.lit n) hit s yes small
  | add a b ha hb | mul a b ha hb =>
    all_goals
      simp only [Ix.fits,Bool.and_eq_true] at fit
      have step {m : Bool} (got : visit p (node m a b) = some (ops,i))
          (bound : Bounded (2^p.width) (values ws) (node m a b)) :
          ∃ zs, Solved (plan p ops) zs ∧ zs.take p.slots.length = ws := by
        have parts : Bounded (2^p.width) (values ws) a ∧ Bounded (2^p.width) (values ws) b ∧
            eval (values ws) (node m a b) < 2^p.width := by cases m <;> exact bound
        obtain ⟨xs,x,ys,y,zs,hx,hy,hz,rfl⟩ := paired got
        obtain ⟨vx,l⟩ := visit_ok hx s fit.1
        obtain ⟨vy,r⟩ := visit_ok hy (scope vx s) (fits_mono fit.2 (le_slots ..))
        obtain ⟨v,left,lv⟩ := ha hx s fit.1 yes parts.1
        obtain ⟨w,right,rw⟩ := hb hy (scope vx s) (fits_mono fit.2 (le_slots ..)) left
          ((transfer fit.2 lv).2.mpr parts.2.1)
        have pref := chain lv rw (le_slots ..)
        have result : (operation m x y).eval (values w) < 2^(plan (plan p xs) ys).width := by
          obtain ⟨_,ready,pass⟩ := right
          have la := (PublicNatural.correct ready pass (stable l ys)).trans
            (transfer (limit:=2^p.width) fit.1 pref).1
          have rb := (PublicNatural.correct ready pass r).trans (transfer (limit:=2^p.width) fit.2 pref).1
          have eq : (operation m x y).eval (values w) = eval (values ws) (node m a b) := by
            cases m <;> simp [operation,node,Op.eval,eval,la,rb]
          rw [eq,width,width]
          exact parts.2.2
        obtain ⟨z,ok,prefixEq⟩ := added hz (scope vy (scope vx s)) right result
        rw [plan_append,plan_append]
        exact ⟨z,ok,chain pref prefixEq (Nat.le_trans (le_slots p xs) (le_slots ..))⟩
      first | exact step (m:=false) hit small | exact step (m:=true) hit small

theorem complete (hit : lower p e = some (ops,i))
    (solved : Solved p ws) (bounds : Bounded (2^p.width) (values ws) e) :
    ∃ zs, Solved (plan p ops) zs ∧ zs.take p.slots.length = ws := by
  obtain ⟨s,fit,got⟩ := lower_ok hit
  exact visit_complete got s fit solved bounds

private theorem fits_port (hit : port p e = some i) (solved : Solved p ws) :
    eval (values ws) e < 2^p.width := by
  obtain ⟨xs,ready,pass⟩ := solved
  obtain ⟨binding,small,_⟩ := Record.prepare_iff.mp ready
  have inside : i < ws.length := by rw [binding.width]; exact ported hit
  rw [← PublicNatural.correct ready pass hit]
  simpa [values,inside] using small _ (List.getElem_mem inside)

theorem bounded (hit : port p e = some i) (solved : Solved p ws) :
    Bounded (2^p.width) (values ws) e := by
  induction e generalizing i with
  | var | lit => exact fits_port hit solved
  | add a b ha hb =>
    obtain ⟨_,_,l,r,_⟩ := (binary (m:=false) (a:=a) (b:=b)).mp hit
    exact ⟨ha l,hb r,fits_port hit solved⟩
  | mul a b ha hb =>
    obtain ⟨_,_,l,r,_⟩ := (binary (m:=true) (a:=a) (b:=b)).mp hit
    exact ⟨ha l,hb r,fits_port hit solved⟩

private theorem reused (hit : port p e = some i) :
    e.fits p.slots.length = true ∧ visit p e = some ([],i) := by
  induction e generalizing i with
  | var j =>
    obtain ⟨yes,rfl⟩ := variable_port.mp hit
    exact ⟨by simpa [Ix.fits] using yes,rfl⟩
  | lit n => exact ⟨rfl,(intern_iff (op:=.lit n)).mpr (.inl ⟨hit,ported hit,rfl⟩)⟩
  | add a b ha hb | mul a b ha hb =>
    all_goals
      have step {m : Bool} (got : port p (node m a b) = some i) :
          (node m a b).fits p.slots.length = true ∧ visit p (node m a b) = some ([],i) := by
        obtain ⟨j,k,l,r,out,inside⟩ := binary.mp got
        obtain ⟨left,hx⟩ := ha l
        obtain ⟨right,hy⟩ := hb r
        have done : intern p (operation m j k) = some ([],i) :=
          intern_iff.mpr (.inl ⟨by cases m <;> exact out,inside,rfl⟩)
        cases m <;> simp [node,Ix.fits,left,right,visit,combine,hx,hy,done]
      first | exact step (m:=false) hit | exact step (m:=true) hit

-- Re-running a previously lowered expression adds no slots or gates.
theorem reuse (scope : Scoped p) (hit : port p e = some i) :
    lower p e = some ([],i) := by
  obtain ⟨fit,ok⟩ := reused hit
  simp [lower,guard,scope,fit,ok]

-- This criterion includes internal nodes. A final multiplication by
-- zero cannot conceal an out-of-range intermediate.
theorem realizes (hit : lower p e = some (ops,i)) (yes : Solved p ws) :
    Bounded (2^p.width) (values ws) e ↔
      ∃ zs, Solved (plan p ops) zs ∧ zs.take p.slots.length = ws ∧
        values zs i = eval (values ws) e := by
  have out := (correct hit).2.1
  constructor
  · intro ok
    obtain ⟨zs,⟨ys,prep,pass⟩,pref⟩ := complete hit yes ok
    exact ⟨zs,⟨ys,prep,pass⟩,pref,(PublicNatural.correct prep pass out).trans
      (transfer (limit:=2^p.width) (PublicLower.scoped hit) pref).1⟩
  · rintro ⟨zs,extended,pref,_⟩
    exact (transfer (PublicLower.scoped hit) pref).2.mp (bounded (p:=plan p ops) out extended)

#guard Id.run do
  let p : Plan := ⟨8,[none,some 1,none],[.add 0 1 2]⟩
  let x := Ix.var 0
  let square := Ix.mul x x
  let some (ops,i) := lower p (.add square square) | return false
  let q := plan p ops
  return decide (ops = [.mul 0 0,.add 3 3] ∧ i = 4 ∧
    lower q square = some ([],3) ∧ lower q (.add x (.lit 1)) = some ([],2) ∧
    lower q (.add (.lit 2) (.lit 2)) = some ([.lit 2,.add 5 5],6)) &&
    PublicExtend.project p ops [3,4] == some [3,4,9,18] &&
    !(Record.check q [3,4,10,20]) && (lower p (.lit 256)).isNone &&
    (lower p (.add square (.var 3))).isNone

#guard Id.run do
  let p : Plan := ⟨8,[none],[]⟩
  let some (ops,_) := lower p (.mul (.mul (.var 0) (.var 0)) (.lit 0)) | return false
  return PublicExtend.project p ops [15] == some [15,225,0] && (PublicExtend.project p ops [16]).isNone

#print axioms stable
#print axioms reuse
#print axioms correct
#print axioms complete
#print axioms bounded
#print axioms realizes
end No.PublicLower
