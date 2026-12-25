import BitTape

/- One proposal of Frontier::pick, starting at its first occupied
   level. Each parent seat after the current leaves names two seats at
   the next level. Only the final pair may have an unused half. -/
namespace No.FrontierPick
open BitTape

abbrev Rows := List Nat
abbrev Location := Nat × Nat

def seats : Rows → Nat
  | [] => 0
  | n::ns => n + (seats ns + 1) / 2

def legal (ns : Rows) (d i : Nat) := i < ns[d]?.getD 0

def child (n slot : Nat) (b : Bool) := 2*(slot-n)+b.toNat

private def deeper (loc : Location) := (loc.1+1,loc.2)

-- An outer none means an incomplete tape. An inner none leaves a
-- usable suffix and means to restart at the first occupied level.
def descend : Rows → Nat → Tape → Option (Option Location × Tape)
  | [],_,_ => none
  | n::ns,k,s => if k < n then some (some (0,k),s) else do
    let (b,u) ← bit s
    let j := child n k b
    if seats ns ≤ j then return (none,u) else
      let (v,t) ← descend ns j u
      return (v.map deeper,t)

def attempt (ns : Rows) (s : Tape) := do
  let (k,t) ← below (seats ns) s
  descend ns k t

-- The inverse visits only the selected ancestors. No padding bits
-- or retries are part of a leaf address.
def route : Rows → Nat → Nat → Nat × List Bool
  | _,0,i => (i,[])
  | [],_+1,i => (i,[])
  | n::ns,d+1,i =>
    let (j,bs) := route ns d i
    (n+j/2,(j%2 == 1)::bs)

variable {ns : Rows} {s t : Tape} {d i k n j : Nat} {b : Bool}

theorem seat_bound (ns : Rows) : seats ns ≤ ns.sum := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih => rw [seats,List.sum_cons]; omega

-- This includes the first invalid child, which causes a retry.
theorem child_bound (inside : k < seats (n::ns)) (next : n ≤ k) (b : Bool) :
    child n k b ≤ seats ns := by
  rw [seats] at inside
  cases b <;> simp [child] <;> omega

private theorem inverse (next : n ≤ k) :
    child n k b = j ↔ k = n+j/2 ∧ b = (j%2 == 1) := by
  cases b <;> simp [child] <;> omega

theorem route_ok (ok : legal ns d i) :
    d < ns.length ∧ (route ns d i).1 < seats ns ∧ (route ns d i).2.length = d := by
  induction ns generalizing d with
  | nil => simp [legal] at ok
  | cons n ns ih =>
    cases d with
    | zero =>
      have bound : i < n := ok
      simp [route,seats]; omega
    | succ d =>
      obtain ⟨depth,slot,size⟩ := ih (d:=d) ok
      simp [route,seats,size,depth]
      omega

private theorem read_head {tail} (valid : s.Valid) (data : stream s = b::tail) :
    ∃ u, bit s = some (b,u) ∧ u.Valid ∧ stream u = tail := by
  cases read : bit s with
  | none => rw [(unavailable valid).mp read] at data;contradiction
  | some pair =>
    obtain ⟨c,u⟩ := pair
    obtain ⟨clean,found⟩ := step valid read
    rw [found] at data
    obtain ⟨rfl,rfl⟩ := List.cons.inj data
    exact ⟨_,rfl,clean,rfl⟩

theorem descend_iff {tail} (valid : s.Valid) (inside : k < seats ns) :
    (∃ t, descend ns k s = some (some (d,i),t) ∧ stream t = tail) ↔
      legal ns d i ∧ k = (route ns d i).1 ∧ stream s = (route ns d i).2 ++ tail := by
  induction ns generalizing d k s with
  | nil => simp [seats] at inside
  | cons n ns ih =>
    by_cases first : k < n
    · cases d with
      | zero =>
        simp [descend,route,first,legal]
        grind
      | succ d =>
        simp [descend,first,route]
        omega
    have next : n ≤ k := by omega
    rw [descend]
    simp only [first,↓reduceIte]
    constructor
    · rintro ⟨t,hit,out⟩
      obtain ⟨⟨b,u⟩,read,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨good,words⟩ := step valid read
      dsimp only at rest
      split at rest
      · simp at rest
      next lt =>
        obtain ⟨⟨v,z⟩,down,loc⟩ := Option.bind_eq_some_iff.mp rest
        cases v with
        | none => simp at loc
        | some pair =>
          obtain ⟨depth,slot⟩ := pair
          simp only [Option.map_some,deeper,Option.pure_def,Option.some.injEq,
            Prod.mk.injEq] at loc
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := loc
          obtain ⟨use,eq,suffix⟩ := (ih good (Nat.lt_of_not_ge lt)).mp ⟨_,down,out⟩
          obtain ⟨seat,turn⟩ := (inverse next).mp eq
          exact ⟨use,seat,by rw [words,suffix,turn]; rfl⟩
    · rintro ⟨hit,seat,words⟩
      cases d with
      | zero =>
        have validLeaf : i < n := hit
        change k = i at seat
        omega
      | succ d =>
        have below : legal ns d i := hit
        obtain ⟨_,small,_⟩ := route_ok below
        let j := (route ns d i).1
        let b := j%2 == 1
        have eq : child n k b = j := (inverse next).mpr ⟨seat,rfl⟩
        obtain ⟨u,read,clean,suffix⟩ := read_head (b:=b) (tail:=(route ns d i).2 ++ tail) valid words
        obtain ⟨t,done,out⟩ := (ih clean small).mpr ⟨below,rfl,suffix⟩
        exact ⟨t,by simp [read,eq,j,Nat.not_le_of_lt small,done,deeper],out⟩

theorem attempt_iff {tail} (valid : s.Valid) :
    (∃ t, attempt ns s = some (some (d,i),t) ∧ stream t = tail) ↔
      legal ns d i ∧ ∃ rejects, Rejected (seats ns) rejects ∧
        stream s = packet (seats ns) rejects (route ns d i).1 ++
          (route ns d i).2 ++ tail := by
  constructor
  · rintro ⟨t,ok,out⟩
    obtain ⟨⟨slot,u⟩,head,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨good,inside,noise,bad,words⟩ := consumed valid head
    obtain ⟨hit,rfl,suffix⟩ := (descend_iff good inside).mp ⟨t,rest,out⟩
    exact ⟨hit,noise,bad,by rw [words,suffix,List.append_assoc]⟩
  · rintro ⟨hit,noise,bad,words⟩
    have inside := (route_ok hit).2.1
    rw [List.append_assoc] at words
    obtain ⟨u,head,suffix⟩ := (below_iff valid).mpr ⟨inside,noise,bad,words⟩
    obtain ⟨t,down,out⟩ := (descend_iff (consumed valid head).1 inside).mpr ⟨hit,rfl,suffix⟩
    exact ⟨t,by simp [attempt,head,down],out⟩

-- A miss consumes at least the bit that selected the unpaired half.
-- Its exact consumed prefix produces the same miss on every suffix.
def Miss (f : Tape → Option (Option Location × Tape)) (xs : List Bool) :=
  xs ≠ [] ∧ ∀ u : Tape, u.Valid → ∀ tail, stream u = xs ++ tail →
    ∃ v, f u = some (none,v) ∧ v.Valid ∧ stream v = tail

private theorem declined (valid : s.Valid) (done : descend ns k s = some (none,t)) :
    t.Valid ∧ ∃ bs, Miss (descend ns k) bs ∧ stream s = bs ++ stream t := by
  induction ns generalizing s k with
  | nil => contradiction
  | cons n ns ih =>
    rw [descend] at done
    split at done
    · simp at done
    next late =>
      obtain ⟨⟨b,u⟩,read,rest⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨good,words⟩ := step valid read
      dsimp only at rest
      split at rest
      next outside =>
        cases rest
        refine ⟨good,[b],⟨by simp,?_⟩,words⟩
        intro a init tail data
        obtain ⟨z,ok,endOK,suffix⟩ := read_head (b:=b) (tail:=tail) init data
        exact ⟨z,by simp [descend,late,ok,outside],endOK,suffix⟩
      next inside =>
        obtain ⟨⟨v,z⟩,down,loc⟩ := Option.bind_eq_some_iff.mp rest
        cases v with
        | some => simp at loc
        | none =>
          cases loc
          obtain ⟨endOK,bs,miss,bits⟩ := ih good down
          refine ⟨endOK,b::bs,⟨by simp,?_⟩,by rw [words,bits];rfl⟩
          intro a init tail data
          obtain ⟨y,ok,ready,left⟩ := read_head (b:=b) (tail:=bs++tail) init data
          obtain ⟨w,fail,clean,suffix⟩ := miss.2 y ready tail left
          exact ⟨w,by simp [descend,late,ok,inside,fail],clean,suffix⟩

theorem missed (valid : s.Valid) (done : attempt ns s = some (none,t)) :
    t.Valid ∧ ∃ bs, Miss (attempt ns) bs ∧ stream s = bs ++ stream t := by
  obtain ⟨⟨slot,u⟩,head,down⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨good,legalSlot,noise,bad,words⟩ := consumed valid head
  obtain ⟨endOK,bits,miss,suffix⟩ := declined good down
  refine ⟨endOK,packet (seats ns) noise slot ++ bits,
    ⟨by simp [miss.1],?_⟩,by rw [words,suffix,List.append_assoc]⟩
  intro a init tail data
  rw [List.append_assoc] at data
  obtain ⟨v,first,rest⟩ := (below_iff init).mpr ⟨legalSlot,noise,bad,data⟩
  obtain ⟨w,fail,clean,left⟩ := miss.2 v (consumed init first).1 tail rest
  exact ⟨w,by simp [attempt,first,fail],clean,left⟩

-- The outer loop retries the entire proposal. It does not restart in
-- the rejected row, or discard the unused suffix of a proposal.
private def loop (ns : Rows) (s : Tape) : Nat → Option (Location × Tape)
  | 0 => none
  | fuel+1 => do
    let (candidate,u) ← attempt ns s
    match candidate with
    | none => loop ns u fuel
    | some x => return (x,u)

def pick (ns : Rows) (s : Tape) := loop ns s (available s+1)

-- One live key, possibly followed by empty rows, consumes no bit.
theorem only (zero : seats ns = 0) (s : Tape) : pick (1::ns) s = some ((0,0),s) := by
  have one : seats (1::ns) = 1 := by rw [seats,zero]
  rw [pick,loop,attempt,one,BitTape.singleton]
  rfl

inductive Noise (ns : Rows) : List Bool → Prop where
  | nil : Noise ns []
  | cons {part rest} : Miss (attempt ns) part → Noise ns rest → Noise ns (part ++ rest)

private theorem heard {fuel} (valid : s.Valid)
    (hit : loop ns s fuel = some ((d,i),t)) :
    legal ns d i ∧ ∃ before, Noise ns before ∧ ∃ rejects, Rejected (seats ns) rejects ∧
      stream s = before ++ (packet (seats ns) rejects (route ns d i).1 ++
        (route ns d i).2 ++ stream t) := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨⟨v,u⟩,step,out⟩ := Option.bind_eq_some_iff.mp hit
    cases v with
    | some x =>
      cases out
      obtain ⟨validSlot,data⟩ := (attempt_iff valid).mp ⟨_,step,rfl⟩
      exact ⟨validSlot,[],.nil,data⟩
    | none =>
      obtain ⟨good,bits,miss,words⟩ := missed valid step
      obtain ⟨ok,rest,more,k,noise,tail⟩ := ih good out
      exact ⟨ok,bits++rest,.cons miss more,k,noise,by simp only [words,tail,List.append_assoc]⟩

private theorem deliver {before rejects fuel tail} (valid : s.Valid)
    (room : (stream s).length < fuel) (ok : legal ns d i)
    (misses : Noise ns before) (bad : Rejected (seats ns) rejects)
    (words : stream s = before ++ (packet (seats ns) rejects (route ns d i).1 ++
      (route ns d i).2 ++ tail)) :
    ∃ t, loop ns s fuel = some ((d,i),t) ∧ stream t = tail := by
  induction misses generalizing s fuel with
  | nil =>
    obtain ⟨t,done,last⟩ := (attempt_iff valid).mpr ⟨ok,rejects,bad,words⟩
    cases fuel with
    | zero => omega
    | succ => exact ⟨t,by simp [loop,done],last⟩
  | @cons part rest miss _ ih =>
    rw [List.append_assoc] at words
    obtain ⟨u,attempted,good,data⟩ := miss.2 _ valid _ words
    cases fuel with
    | zero => omega
    | succ fuel =>
      have pos := List.length_pos_iff.mpr miss.1
      rw [words,List.length_append,←data] at room
      obtain ⟨t,done,last⟩ := ih good (fuel:=fuel) (by omega) data
      exact ⟨t,by simp [loop,attempted,done],last⟩

theorem pick_iff {tail} (valid : s.Valid) :
    (∃ t, pick ns s = some ((d,i),t) ∧ stream t = tail) ↔
    legal ns d i ∧ ∃ before, Noise ns before ∧ ∃ rejects, Rejected (seats ns) rejects ∧
      stream s = before ++ (packet (seats ns) rejects (route ns d i).1 ++
        (route ns d i).2 ++ tail) := by
  constructor
  · rintro ⟨t,hit,rfl⟩
    exact heard valid hit
  · rintro ⟨ok,before,misses,rejects,bad,data⟩
    apply deliver valid _ ok misses bad data
    rw [available_eq]
    omega

#print axioms only
#print axioms seat_bound
#print axioms child_bound
#print axioms route_ok
#print axioms descend_iff
#print axioms attempt_iff
#print axioms missed
#print axioms pick_iff
end No.FrontierPick
