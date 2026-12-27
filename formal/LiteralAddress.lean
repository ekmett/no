import RangeAddress
import RetrySchedule

/- A finite path to each literal using one uniform binary request per
   symbol. The last zero ends the magnitude. The sign distinguishes
   two LF spellings at zero even when the integers coincide. -/
namespace No.LiteralAddress
set_option autoImplicit false
open RangeBound
open Window (Bits)

-- After the continuation bit, parity distinguishes 2n+1 from 2n+2.
def encode : Nat → Bits
  | 0 => [false]
  | n+1 => true :: decide (n % 2 = 1) :: encode (n/2)
termination_by n => n
decreasing_by omega

def decode : Bits → Nat → Option (Nat × Bits × Nat)
  | false::rest,fuel+1 => some (0,rest,fuel)
  | true::b::xs,fuel+2 => do
    let (n,rest,left) ← decode xs fuel
    return (2*n+1+b.toNat,rest,left)
  | _,_ => none

variable {n m fuel left : Nat} {bs rest : Bits}

theorem depth (n : Nat) : (encode n).length = 2*(n+1).log2 + 1 := by
  induction n using encode.induct with
  | case1 => rw [encode]; decide
  | case2 n ih =>
    rw [encode,List.length_cons,List.length_cons,ih,Nat.log2_def (n+1+1),
      if_pos (by omega),show (n+1+1)/2 = n/2+1 by omega]
    omega

-- Accumulate the low bits of rank+1 as they arrive. The stopping
-- marker sets its high bit. Each continuation increments place once.
def payload (acc place : Nat) : Bits → Option (Nat × Nat)
  | false::_ => some (acc+2^place,place)
  | true::b::xs => payload (acc+b.toNat*2^place) (place+1) xs
  | _ => none

theorem payload_encode (acc place n : Nat) (rest : Bits) :
    payload acc place (encode n ++ rest) =
      some (acc+(n+1)*2^place,place+(n+1).log2) := by
  induction n using encode.induct generalizing acc place with
  | case1 => simp [encode,payload,show (1:Nat).log2 = 0 from rfl]
  | case2 n ih =>
    rw [encode,List.cons_append,List.cons_append,payload,ih,Nat.log2_def (n+1+1),
      if_pos (by omega),show (n+1+1)/2 = n/2+1 by omega]
    have split : (decide (n%2 = 1)).toNat + (n/2+1)*2 = n+1+1 := by
      by_cases odd : n%2 = 1 <;> simp [odd] <;> omega
    rw [Nat.pow_succ,Nat.mul_comm (2^place) 2,←Nat.mul_assoc (n/2+1),
      Nat.add_assoc acc,←Nat.add_mul,split]
    congr 2
    omega

theorem decode_encode (n : Nat) (rest : Bits) (left : Nat) :
    decode (encode n ++ rest) (left + (encode n).length) = some (n,rest,left) := by
  induction n using encode.induct with
  | case1 => simp [encode,decode]
  | case2 n ih =>
    simp only [encode,List.cons_append,List.length_cons,←Nat.add_assoc,decode,ih,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
    by_cases odd : n % 2 = 1 <;> simp [odd] <;> omega

theorem decode_iff :
    decode bs fuel = some (n,rest,left) ↔ bs = encode n ++ rest ∧ fuel = left + (encode n).length := by
  constructor
  case mpr => rintro ⟨rfl,rfl⟩; exact decode_encode ..
  induction bs,fuel using decode.induct generalizing n with
  | case1 rest fuel =>
    intro hit
    cases hit
    simp [encode]
  | case2 b xs fuel ih =>
    intro hit
    obtain ⟨⟨t,ys,k⟩,seen,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    obtain ⟨rfl,rfl⟩ := ih seen
    have eq : encode (2*t+1+b.toNat) = true::b::encode t := by
      rw [show 2*t+1+b.toNat = (2*t+b.toNat)+1 by omega,encode,
        show (2*t+b.toNat)/2 = t by have := b.toNat_le; omega]
      cases b <;> simp <;> omega
    rw [eq]; simp [Nat.add_assoc]
  | case3 _ _ a b => rw [decode.eq_3 _ _ a b]; simp

theorem prefix_free (sub : encode n <+: encode m) : n = m := by
  obtain ⟨tail,eq⟩ := sub
  have y := decode_encode m [] 0
  rw [List.append_nil,←eq,List.length_append] at y
  have z := decode_encode n tail tail.length
  rw [Nat.zero_add,Nat.add_comm] at y
  exact (Prod.mk.inj (Option.some.inj (z.symm.trans y))).1

theorem injective (eq : encode n = encode m) : n = m :=
  prefix_free (eq ▸ List.prefix_rfl)

-- Syntax distinguishes a widened natural from a negative integer
-- literal. Both signs may precede a zero magnitude.
structure Signed where
  negative : Bool
  magnitude : Nat
  deriving DecidableEq

def Signed.code (x : Signed) := x.negative :: encode x.magnitude

def signed : Bits → Nat → Option (Signed × Bits × Nat)
  | bit::xs,fuel+1 => do
    let (n,tail,left) ← decode xs fuel
    return (⟨bit,n⟩,tail,left)
  | _,_ => none

theorem signed_iff {x : Signed} :
    signed bs fuel = some (x,rest,left) ↔ bs = x.code ++ rest ∧ fuel = left + x.code.length := by
  obtain ⟨tag,n⟩ := x
  cases bs <;> cases fuel <;>
    simp [signed,Signed.code,Option.bind_eq_some_iff,decode_iff] <;> grind

theorem Signed.prefix_free {x y : Signed} (sub : x.code <+: y.code) : x = y := by
  obtain ⟨tag,n⟩ := x
  obtain ⟨tag',m⟩ := y
  obtain ⟨rfl,eq⟩ := List.cons_prefix_cons.mp sub
  rw [show n = m from LiteralAddress.prefix_free eq]

theorem Signed.depth (x : Signed) : x.code.length = 2*(x.magnitude+1).log2+2 := by
  rw [code,List.length_cons,LiteralAddress.depth]

theorem depth_le {w : Nat} (fit : n < 2^w) : (encode n).length ≤ 2*w+1 := by
  have small : (n+1).log2 < w+1 :=
    (Nat.log2_lt (Nat.succ_ne_zero n)).mpr (by rw [Nat.pow_succ]; omega)
  rw [depth]
  omega

theorem short (n : Nat) (rest : Bits) (low : fuel < (encode n).length) :
    decode (encode n ++ rest) fuel = none := by
  cases hit : decode (encode n ++ rest) fuel with
  | none => rfl
  | some p =>
    obtain ⟨m,ys,k⟩ := p
    obtain ⟨eq,rfl⟩ := decode_iff.mp hit
    have sub : encode m <+: encode n ++ rest := ⟨_,eq.symm⟩
    rcases List.prefix_or_prefix_of_prefix sub (List.prefix_append _ _) with a | b
    · rw [prefix_free a] at low; omega
    · rw [prefix_free b] at low; omega

def binary (b : Bool) : Request := ⟨2,[],b.toNat⟩
def requests (bs : Bits) := bs.map binary

private def grid (k : Nat) := {Window.root with emitted := k}
def frame (used rest : Bits) : Cursor :=
  ⟨grid used.length,used,rest⟩

private abbrev cut := uniform 2 0 (2^32)

private theorem scanned (k : Nat) (rest : Bits) (b : Bool) :
    Window.scan 2 cut (grid k) (b::rest) =
      ⟨(grid k).halve b,some b.toNat,rest⟩ := by
  have part : Partition 2 0 (2^32) cut := even (by decide) (by decide)
  have l : locate 2 cut 0 = 0 := (part.exclusive (by decide) (by decide) _).mpr (by decide)
  have r : locate 2 cut (2^31) = 1 := (part.exclusive (by decide) (by decide) _).mpr (by decide)
  have initial : (grid k).offer 2 cut = none := by
    change (if 2^32 ≤ cut (locate 2 cut 0 + 1) then some (locate 2 cut 0) else none) = none
    rw [l]; decide
  have next : ((grid k).halve b).offer 2 cut = some b.toNat := by
    cases b <;> simp [Window.offer,Window.halve,grid,Window.root,l,
      show locate 2 cut 2147483648 = 1 from r] <;> decide
  rw [Window.scan.eq_def,initial]
  change Window.scan 2 cut ((grid k).halve b) rest = _
  rw [Window.scan.eq_def,next]

private theorem normalized (w : Window) (a : Nat) (one : w.shift = some a)
    (done : (w.move a).shift = none) : w.renormalize = w.move a := by
  rw [Window.renormalize,Window.settle,one]
  change (w.move a).settle 31 = _
  rw [Window.settle,done]

private def halfWindow (k : Nat) (b : Bool) :=
  if b then Window.mk (2^31) (2^32) (2^31) (2^32) k 0
  else Window.mk 0 (2^31) 0 (2^31) k 0

private theorem target_half (k : Nat) (b : Bool) (rest : Bits) :
    (Window.Read.mk ((grid k).halve b) (some b.toNat) rest).target cut b.toNat = halfWindow k b := by
  cases b <;> simp [Window.Read.target,Window.halve,cut,uniform,grid,Window.root,halfWindow]

private theorem movedWindow (k a b : Nat) (ne : a ≠ 2^30) (width : (b-a)*2 = 2^32) :
    (Window.mk a b a b k 0).move a = grid (k+1) := by
  simp only [Window.move,if_neg ne,Nat.sub_self,width,grid,Window.root,Nat.zero_mul,Nat.add_zero]

private theorem moved (k : Nat) (b : Bool) :
    (halfWindow k b).move (if b then 2^31 else 0) = grid (k+1) := by
  cases b <;> simp only [halfWindow,↓reduceIte,Bool.false_eq_true] <;> apply movedWindow <;> decide

private theorem restored (k : Nat) (b : Bool) (rest : Bits) :
    (Window.Read.mk ((grid k).halve b) (some b.toNat) rest).state cut = grid (k+1) := by
  change ((Window.Read.mk _ _ _).target cut b.toNat).renormalize = _
  rw [target_half]
  have one : (halfWindow k b).shift = some (if b then 2^31 else 0) := by
    cases b <;> simp [Window.shift,halfWindow]
  exact (normalized _ _ one (by rw [moved]; rfl)).trans (moved k b)

theorem take_bit (used rest : Bits) (b : Bool) :
    (frame used (b::rest)).take (binary b) = some (frame (used ++ [b]) rest) := by
  have legal : (binary b).valid = true := by cases b <;> decide
  have two : (binary b).count ≠ 1 := by cases b <;> decide
  rw [Cursor.take,if_pos legal,if_neg two]
  have read := scanned used.length rest b
  change Window.scan (binary b).count ((binary b).boundary (grid used.length))
    (grid used.length) (b::rest) = _ at read
  simp only [frame,read]
  have eq := restored used.length b rest
  change (Window.Read.mk ((grid used.length).halve b) (some b.toNat) rest).state
    ((binary b).boundary (grid used.length)) = _ at eq
  rw [eq]
  simp [binary]

theorem append_replay (prior rest code : Bits) :
    (requests code).foldlM Cursor.take (frame prior (code ++ rest)) =
      some (frame (prior ++ code) rest) := by
  induction code generalizing prior with
  | nil => simp [requests]
  | cons b bs ih =>
    change (binary b :: requests bs).foldlM Cursor.take (frame prior (b::(bs ++ rest))) = _
    simp only [List.foldlM_cons,take_bit,Option.bind_eq_bind,Option.bind_some,ih]
    simp

theorem replay_binary (code rest : Bits) :
    replay (code ++ rest) (requests code) = some (frame code rest) := by
  simpa using append_replay [] rest code

-- This accounts for the decision ticks alone. The enclosing decoder
-- also meters number conversion, menu construction and LF checking.
open FrontierCut.Retry

def PaidPath (bs code rest : Bits) (fuel left : Nat) :=
  let meter : Meter := ⟨(requests code).length,left,0⟩
  replay bs (requests code) = some (frame code rest) ∧
  meter.decisions = code.length ∧ Paid fuel code.length meter ∧
  charge fuel meter = meter.decisions

private theorem paid {code : Bits} (input : bs = code ++ rest)
    (debit : fuel = left + code.length) (pos : 0 < code.length) :
    PaidPath bs code rest fuel left := by
  subst bs fuel
  refine ⟨replay_binary _ _,by simp [requests],⟨?_,?_⟩,?_⟩ <;>
    simp [requests,charge] <;> omega

theorem decoded_replay (hit : decode bs fuel = some (n,rest,left)) :
    PaidPath bs (encode n) rest fuel left := by
  obtain ⟨a,b⟩ := decode_iff.mp hit
  exact paid a b (by rw [depth]; omega)

theorem signed_replay {x : Signed} (hit : signed bs fuel = some (x,rest,left)) :
    PaidPath bs x.code rest fuel left := by
  obtain ⟨a,b⟩ := signed_iff.mp hit
  exact paid a b (by rw [Signed.depth]; omega)

-- Reconstruct the whole address when a menu precedes a literal.
-- Its physical address bits can differ from the binary choices.
theorem between {past future : List Request} (before : Address.Legal past)
    (after : Address.Legal future) (code : Bits) :
    ∃ (input : Bits) (v : Window),
      input.length ≤ 32*(past.length+code.length+future.length+1) ∧
      ∀ tail : Bits, replay (input ++ tail) (past ++ requests code ++ future) =
        some ⟨v,input,tail⟩ := by
  have ok : Address.Legal (past ++ requests code ++ future) := by
    intro r mem
    simp only [List.mem_append,requests,List.mem_map] at mem
    rcases mem with ((h|⟨b,_,rfl⟩)|h)
    · exact before _ h
    · cases b <;> exact ⟨by decide,by decide⟩
    · exact after _ h
  simpa [requests,Nat.add_assoc] using Address.address ok

private theorem replay_prefix {past rest : List Request} {input : Bits} {v : Cursor}
    (hit : replay input (past ++ rest) = some v) : ∃ u, replay input past = some u := by
  rw [replay,List.foldlM_append] at hit
  obtain ⟨u,eq,_⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨u,eq⟩

-- Prefix-free scripts remain separate even if an earlier weighted
-- request consumes some of the bits that determine a later choice.
theorem comparable {past xs ys : List Request} {a b code other : Bits} {u v : Cursor}
    (one : replay a (past ++ requests code ++ xs) = some u)
    (two : replay b (past ++ requests other ++ ys) = some v)
    (sub : a <+: b) : code <+: other ∨ other <+: code := by
  induction code generalizing past other with
  | nil => exact Or.inl List.nil_prefix
  | cons c cs ih =>
    cases other with
    | nil => exact Or.inr List.nil_prefix
    | cons d ds =>
      have p (z : Bool) (zs : Bits) (tail : List Request) :
          past ++ requests (z::zs) ++ tail =
            past ++ [binary z] ++ (requests zs ++ tail) := by simp [requests]
      rw [p] at one two
      obtain ⟨_,l⟩ := replay_prefix one
      obtain ⟨_,r⟩ := replay_prefix two
      have eq : c = d := by
        have same : c.toNat = d.toNat := by
          apply Decidable.byContradiction
          intro diff
          exact Preference.siblings (n:=2) l r diff sub
        cases c <;> cases d <;> first | rfl | contradiction
      subst d
      rw [List.cons_prefix_cons,List.cons_prefix_cons]
      simp only [true_and]
      exact ih (past:=past ++ [binary c]) (by simpa using one) (by simpa using two)

theorem separated {past xs ys : List Request} {a b : Bits} {u v : Cursor}
    (one : replay a (past ++ requests (encode n) ++ xs) = some u)
    (two : replay b (past ++ requests (encode m) ++ ys) = some v)
    (diff : n ≠ m) : ¬ a <+: b := by
  intro sub
  exact diff ((comparable one two sub).elim prefix_free (fun h => (prefix_free h).symm))

#guard encode 0 == [false] && encode 1 == [true,false,false] && encode 2 == [true,true,false]
#guard signed [false,false] 2 == some (⟨false,0⟩,[],0) &&
  signed [true,false] 2 == some (⟨true,0⟩,[],0)
#guard Id.run do
  let x := 2^256 + 15
  let code := encode x
  let bits := code ++ encode 1
  return code.length == 513 && (decode bits 512).isNone &&
    decode bits 516 == some (x,encode 1,3) &&
    payload 0 0 bits == some (x+1,256) &&
    ((replay bits (requests code)).map Cursor.rest == some (encode 1))

#print axioms depth
#print axioms depth_le
#print axioms payload_encode
#print axioms decode_iff
#print axioms short
#print axioms injective
#print axioms signed_iff
#print axioms Signed.prefix_free
#print axioms Signed.depth
#print axioms decoded_replay
#print axioms signed_replay
#print axioms between
#print axioms comparable
#print axioms separated
end No.LiteralAddress
