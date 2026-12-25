import NativeProjection
import Retry

/- Addresses of the native verifier's oracle calls. These contain the
   actual serialized components only. For example the table commitment
   occurs here, but the unobserved rows and active count do not. -/
namespace No.NativeAddress
open Encoding NativeFri PrimeField

structure Scope where
  pin : Bytes
  modulus : Bytes
  shift : Bytes
  size : Nat
  table : Bytes

def Scope.Valid (s : Scope) :=
  s.pin.length = 32 ∧ s.modulus.length = 32 ∧ s.shift.length = 32 ∧
  s.size < 256^8 ∧ s.table.length = 32

def Scope.depth (s : Scope) := s.size.log2-1

abbrev Pairs := List (Bytes × Bytes)
def Blocks (xs : Pairs) := ∀ z ∈ xs, z.1.length = 32 ∧ z.2.length = 32
def flatten (xs : Pairs) := xs.flatMap fun z => z.1 ++ z.2

inductive Last where
  | root (digest : Bytes)
  | terminal (scalar : Bytes)

def Last.bytes : Last → Bytes
  | .root x | .terminal x => x

def Last.At (k n : Nat) : Last → Prop
  | .root _ => k < n
  | .terminal _ => k = n

inductive Address where
  | candidate (pin : PriorFixation.Pin) (i : PriorFixation.Counter)
  | outside (s : Scope) (i : Nat)
  | weight (s : Scope) (claim : Bytes) (i : Nat)
  | fri (s : Scope) (claim : Bytes) (prior : Pairs) (last : Last)

def Address.stage : Address → Retry.Stage
  | .candidate .. => .candidate
  | .outside .. => .outside
  | .weight .. => .weights
  | .fri _ _ _ (.root _) => .fold
  | .fri _ _ _ (.terminal _) => .paths

def Address.Valid : Address → Prop
  | .candidate .. => True
  | .outside s i => s.Valid ∧ i < 128
  | .weight s claim i => s.Valid ∧ claim.length = 160 ∧ i < 15
  | .fri s claim prior z => s.Valid ∧ claim.length = 160 ∧ Blocks prior ∧
      z.bytes.length = 32 ∧ z.At prior.length s.depth

private def tag (str : String) := str.toUTF8.data.toList

def Scope.base (s : Scope) (claim : Bytes) :=
  tag "No/fri/radix2/half/v4" ++ s.pin ++ s.modulus ++ s.shift ++ little 8 s.size ++
    little 8 512 ++ s.table ++ claim

def Address.bytes : Address → Bytes
  | .candidate pin i => PriorFixation.projection pin i
  | .outside s i => tag "No/trace/open/v1" ++ s.pin ++ s.modulus ++ s.shift ++
      little 8 s.size ++ s.table ++ little 4 i
  | .weight s claim i => tag "No/quotient/mix/v2" ++ s.pin ++ s.modulus ++ s.table ++
      little 8 s.size ++ s.shift ++ claim ++ [i.toUInt8]
  | .fri s claim prior z => s.base claim ++ flatten prior ++ z.bytes

variable {a b : Address} {s t : Scope} {i j : Nat} {xs ys : Pairs}

private theorem sized {n x y : Nat} (hx : x < 256^n) (hy : y < 256^n)
    (eq : little n x = little n y) : x = y := by
  simpa only [roundtrip hx,roundtrip hy] using congrArg decode eq

private theorem splitBytes {x y u v : Bytes} {n}
    (hx : x.length = n) (hy : y.length = n)
    (h : x ++ u = y ++ v) : x = y ∧ u = v :=
  List.append_inj h (hx.trans hy.symm)

theorem blocks_length (h : Blocks xs) : (flatten xs).length = xs.length*64 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨a,b⟩,rest⟩ := List.forall_mem_cons.mp h
    rw [flatten,List.flatMap_cons,List.length_append,List.length_append,a,b,
      List.length_cons,Nat.succ_mul]
    exact (congrArg (64 + ·) (ih rest)).trans (Nat.add_comm ..)

private theorem blocks_eq (l : Blocks xs) (r : Blocks ys)
    (eq : flatten xs = flatten ys) : xs = ys := by
  have len := congrArg List.length eq
  rw [blocks_length l,blocks_length r] at len
  have same : xs.length = ys.length := by omega
  clear len
  induction xs generalizing ys with
  | nil => simpa using same.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨⟨a,b⟩,left⟩ := List.forall_mem_cons.mp l
      obtain ⟨⟨c,d⟩,right⟩ := List.forall_mem_cons.mp r
      simp only [flatten,List.flatMap_cons,List.append_assoc] at eq
      obtain ⟨fst,eq⟩ := splitBytes a c eq
      obtain ⟨snd,eq⟩ := splitBytes b d eq
      rw [Prod.ext fst snd,ih left right eq (Nat.succ.inj same)]

private theorem fri_eq {c d : Bytes} {x y : Last}
    (l : (Address.fri s c xs x).Valid) (r : (Address.fri t d ys y).Valid)
    (eq : (Address.fri s c xs x).bytes = (Address.fri t d ys y).bytes) :
    Address.fri s c xs x = Address.fri t d ys y := by
  obtain ⟨⟨pin,q,z,n,table⟩,claim,left,tail,level⟩ := l
  obtain ⟨⟨pin',q',z',n',table'⟩,claim',right,tail',level'⟩ := r
  simp only [Address.bytes,Scope.base,List.append_assoc] at eq
  obtain ⟨h1,eq⟩ := splitBytes pin pin' (List.append_inj_right eq rfl)
  obtain ⟨h2,eq⟩ := splitBytes q q' eq
  obtain ⟨h3,eq⟩ := splitBytes z z' eq
  obtain ⟨size,eq⟩ := splitBytes (little_length ..) (little_length ..) eq
  have h4 := sized n n' size
  obtain ⟨h5,eq⟩ := splitBytes table table' (List.append_inj_right eq rfl)
  obtain ⟨rfl,suffixEq⟩ := splitBytes claim claim' eq
  have scope : s = t := by cases s; cases t; congr
  subst t
  obtain ⟨flat,last⟩ := List.append_inj' suffixEq (tail.trans tail'.symm)
  obtain rfl := blocks_eq left right flat
  have e : x = y := by
    cases x <;> cases y <;> simp only [Last.At,Last.bytes] at level level' last <;> first | omega | rw [last]
  rw [e]

private theorem outside_eq (l : (Address.outside s i).Valid) (r : (Address.outside t j).Valid)
    (eq : (Address.outside s i).bytes = (Address.outside t j).bytes) :
    Address.outside s i = Address.outside t j := by
  obtain ⟨⟨pin,q,z,n,table⟩,lo⟩ := l
  obtain ⟨⟨pin',q',z',n',table'⟩,hi⟩ := r
  simp only [Address.bytes,List.append_assoc] at eq
  obtain ⟨h1,eq⟩ := splitBytes pin pin' (List.append_inj_right eq rfl)
  obtain ⟨h2,eq⟩ := splitBytes q q' eq
  obtain ⟨h3,eq⟩ := splitBytes z z' eq
  obtain ⟨size,eq⟩ := splitBytes (little_length ..) (little_length ..) eq
  have h4 := sized n n' size
  obtain ⟨h5,eq⟩ := splitBytes table table' eq
  have scope : s = t := by cases s; cases t; congr
  rw [scope,sized (by omega) (by omega) eq]

private theorem weight_eq {c d : Bytes} (l : (Address.weight s c i).Valid)
    (r : (Address.weight t d j).Valid)
    (eq : (Address.weight s c i).bytes = (Address.weight t d j).bytes) :
    Address.weight s c i = Address.weight t d j := by
  obtain ⟨⟨pin,q,z,n,table⟩,claim,lo⟩ := l
  obtain ⟨⟨pin',q',z',n',table'⟩,claim',hi⟩ := r
  simp only [Address.bytes,List.append_assoc] at eq
  obtain ⟨h1,eq⟩ := splitBytes pin pin' (List.append_inj_right eq rfl)
  obtain ⟨h2,eq⟩ := splitBytes q q' eq
  obtain ⟨h5,eq⟩ := splitBytes table table' eq
  obtain ⟨size,eq⟩ := splitBytes (little_length ..) (little_length ..) eq
  have h4 := sized n n' size
  obtain ⟨h3,eq⟩ := splitBytes z z' eq
  obtain ⟨rfl,suffixEq⟩ := splitBytes claim claim' eq
  have scope : s = t := by cases s; cases t; congr
  change little 1 i = little 1 j at suffixEq
  rw [scope,sized (by omega) (by omega) suffixEq]

private def marker : Address → UInt8
  | .candidate .. => 112
  | .outside .. => 116
  | .weight .. => 113
  | .fri .. => 102

private theorem marker_eq (a : Address) : a.bytes[3]? = some (marker a) := by
  cases a <;> rfl

/-- Fixed widths bind every serialized component. The final path
    request uses the same tag and final block width as a fold, but
    only the path request follows the full number of pairs. -/
theorem injective (l : a.Valid) (r : b.Valid) (eq : a.bytes = b.bytes) : a = b := by
  have same := congrArg (fun bs : Bytes => bs[3]?) eq
  simp only [marker_eq,Option.some.injEq] at same
  cases a <;> cases b <;> simp [marker] at same
  · obtain ⟨rfl,rfl⟩ := PriorFixation.distinct eq
    rfl
  · exact outside_eq l r eq
  · exact weight_eq l r eq
  · exact fri_eq l r eq

theorem disjoint (l : a.Valid) (r : b.Valid) (stages : a.stage ≠ b.stage) :
    a.bytes ≠ b.bytes := fun eq => stages (congrArg Address.stage (injective l r eq))

-- Retry.Entry addresses are natural numbers. A leading high byte of
-- one distinguishes trailing zero bytes, without hashing any inputs.
def number (bs : Bytes) := decode (bs ++ [1])

private theorem successor (b : UInt8) (bs : Bytes) :
    number (b::bs) = b.toNat + 256*number bs := rfl

private theorem positive (bs : Bytes) : 0 < number bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => rw [successor]; omega

private theorem number_eq {u v : Bytes} (eq : number u = number v) : u = v := by
  have one : number [] = 1 := rfl
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs => rw [one,successor] at eq; have := positive bs; omega
  | cons b bs ih =>
    cases v with
    | nil => rw [one,successor] at eq; have := positive bs; omega
    | cons c cs =>
      rw [successor,successor] at eq
      have hb : b.toNat < 256 := b.toNat_lt
      have hc : c.toNat < 256 := c.toNat_lt
      rw [show b = c by exact UInt8.toNat_inj.mp (by omega),ih (v:=cs) (by omega)]

theorem unique (l : a.Valid) (r : b.Valid) (eq : number a.bytes = number b.bytes) : a = b :=
  injective l r (number_eq eq)

-- Retry charges one outside search and one vector of fifteen weights.
-- Counter zero names the group, even if another index is read first.
def Address.group : Address → Address
  | .outside s _ => .outside s 0
  | .weight s claim _ => .weight s claim 0
  | other => other

def Address.key (a : Address) := number a.group.bytes

theorem Address.group_valid (v : a.Valid) : a.group.Valid := by
  cases a with
  | candidate => exact v
  | outside => exact ⟨v.1,by decide⟩
  | weight => exact ⟨v.1,v.2.1,by decide⟩
  | fri => exact v

theorem key_eq (l : a.Valid) (r : b.Valid) : a.key = b.key ↔ a.group = b.group :=
  ⟨unique (Address.group_valid l) (Address.group_valid r),fun eq => by simp [Address.key,eq]⟩

-- Serialization agrees definitionally with the concrete verifier
-- messages. The linkage below extracts the calls made by its loops.
variable {p : Modulus} {hash : Suite} {fuel : Nat}
    {pin : Bytes} {head : Public} {shift : Residue p} {claim : Air.Row (Residue p)}

def cell (x : Residue p) := little 32 (val p x)
def row (c : Air.Row (Residue p)) := BatchBytes.rowBytes cell c
def scope (pin : Bytes) (header : Public) (shift : Residue p) : Scope :=
  ⟨pin,little 32 p.q,cell shift,header.size,header.table⟩

theorem base : (scope pin head shift).base (row claim) =
    NativeFri.start p pin head shift claim := rfl

theorem row_length (c : Air.Row (Residue p)) : (row c).length = 160 := by
  simp [row,BatchBytes.rowBytes,cell,little_length]

private theorem ok_bind {A B : Type} {x : Except Error A} {f : A → Except Error B} {y : B}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

-- Use the first successful counter. All earlier attempts returned
-- field elements but failed the outside-point predicate.
def Eligible (head : Public) (shift u : Residue p) :=
  u ≠ 0 ∧ u^(head.size/4) ≠ 1 ∧ u^head.size ≠ shift^head.size

private theorem early {β : Type} {init result : β} {is : List Nat}
    {body : Nat → β → Except Error (ForInStep β)}
    (run : forIn is init body = .ok result)
    {done : β → Prop} (no : ¬done init) (yes : done result)
    {pass fail : Nat → Prop}
    (step : ∀ i x y, body i x = .ok y → match y with
      | .done z => done z → pass i
      | .yield z => ¬done z ∧ fail i) :
    ∃ left i right, is = left ++ i :: right ∧ (∀ j ∈ left, fail j) ∧ pass i := by
  induction is generalizing init with
  | nil => cases run; contradiction
  | cons i is ih =>
    rw [List.forIn_cons] at run
    obtain ⟨v,hit,rest⟩ := ok_bind run
    have next := step i init v hit
    cases v with
    | done y =>
      cases rest
      exact ⟨[],i,is,rfl,by simp,next yes⟩
    | yield y =>
      obtain ⟨l,k,r,eq,prior,now⟩ := ih rest next.1
      exact ⟨i::l,k,r,by rw [eq];rfl,List.forall_mem_cons.mpr ⟨next.2,prior⟩,now⟩

def Outside (hash : Suite) (fuel : Nat) (s : Scope) (header : Public) (shift u : Residue p) :=
  ∃ i < 128, challenge hash fuel p (Address.outside s i).bytes = .ok u ∧
    Eligible header shift u ∧
    ∀ j < i, ∃ v, challenge hash fuel p (Address.outside s j).bytes = .ok v ∧
      ¬Eligible header shift v

theorem outside {u : Residue p} (ok : outsidePoint hash fuel p pin head shift = .ok u) :
    Outside hash fuel (scope pin head shift) head shift u := by
  unfold outsidePoint at ok
  dsimp only at ok
  obtain ⟨⟨answer,_⟩,run,last⟩ := ok_bind ok
  rw [Std.Range.forIn_eq_forIn_range'] at run
  cases answer with
  | none => contradiction
  | some v =>
    cases last
    let call := fun i => challenge hash fuel p (Address.outside (scope pin head shift) i).bytes
    have result := early run (done:=fun r => r.fst = some u)
      (pass:=fun i => call i = .ok u ∧ Eligible head shift u)
      (fail:=fun i => ∃ y, call i = .ok y ∧ ¬Eligible head shift y)
      (by simp) rfl (by
        intro i x y hit
        obtain ⟨z,issued,step⟩ := ok_bind hit
        split at step
        · rename_i valid
          cases step
          intro eq
          cases eq
          exact ⟨issued,valid⟩
        · rename_i bad
          cases step
          exact ⟨by simp,z,issued,bad⟩)
    obtain ⟨l,i,r,eq,prior,hit⟩ := result
    change List.range' 0 128 = l ++ i::r at eq
    rw [← List.range_eq_range'] at eq
    have pos := congrArg (fun xs => xs[l.length]?) eq
    simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero] at pos
    have len := congrArg List.length eq
    simp only [List.length_range,List.length_append,List.length_cons] at len
    have atI : l.length = i := by
      simpa [List.getElem?_range (by omega : l.length < 128)] using pos
    refine ⟨i,by omega,hit.1,hit.2,fun j lt => prior j ?_⟩
    have front := congrArg (List.take l.length) eq
    simp [List.take_range,Nat.min_eq_left (by omega : l.length ≤ 128)] at front
    rw [← front,List.mem_range]; omega

-- The vector charged by Retry consists of all fifteen indices in
-- order. The one-byte suffix is injective on exactly this range.
def Weights (hash : Suite) (fuel : Nat) (s : Scope) (c : Bytes) (ws : List (Residue p)) :=
  ws.length = 15 ∧ ∀ i < 15, ∃ x, ws[i]? = some x ∧
    challenge hash fuel p (Address.weight s c i).bytes = .ok x

private theorem mapCalls {A B : Type} {f : A → Except Error B} {xs : List A} {ys : List B}
    (ok : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,here,rest⟩ := ok_bind ok
    obtain ⟨zs,there,done⟩ := ok_bind rest
    cases done
    obtain ⟨len,each⟩ := ih there
    refine ⟨by simp [len],?_⟩
    rintro (_|i) z h
    · cases h; exact ⟨y,rfl,here⟩
    · exact each i z h

theorem weights {ws : List (Residue p)} (ok : mix hash fuel p pin head shift claim = .ok ws) :
    Weights hash fuel (scope pin head shift) (row claim) ws := by
  obtain ⟨len,each⟩ := mapCalls ok
  exact ⟨len.trans List.length_range,fun i hi => each i i (List.getElem?_range hi)⟩

theorem weight_distinct {c : Bytes} (valid : s.Valid) (width : c.length = 160) :
    ((List.range 15).map (fun i => (Address.weight s c i).bytes)).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.nodup_range (n:=15)).imp_of_mem
  intro i j hi hj ne eq
  exact ne (Address.weight.inj (injective (a:=.weight s c i) (b:=.weight s c j)
    ⟨valid,width,List.mem_range.mp hi⟩ ⟨valid,width,List.mem_range.mp hj⟩ eq)).2.2

-- Candidate selection scans the SHAKE addresses up to and including
-- the first successful counter. Counter values here are real u32s.
theorem candidates {root : PriorFixation.Pin} {selected : NativeProjection.Selection}
    (first : NativeProjection.First hash root.val selected) :
    ∀ i ≤ selected.counter, ∃ j : PriorFixation.Counter, j.val = i ∧
      let bs := hash.shake (Address.candidate root j).bytes 32
      bs.length = 32 ∧
      PrimeCheck.test (CandidateMask.key (decode (bs.take 16))) (decode (bs.drop 16)) =
        if i = selected.counter then some selected.w else none := by
  intro i le
  by_cases equal : i = selected.counter
  · subst i
    obtain ⟨len,key,witness⟩ := first.request
    refine ⟨first.counter,rfl,len,?_⟩
    dsimp only [Address.bytes]
    rw [← key,← witness,if_pos rfl]
    exact selected.passed
  · have bound := first.1
    unfold NativeProjection.limit at bound
    obtain ⟨k,a,reply,rejected⟩ := first.2.2 i (by omega)
    simp [NativeProjection.candidate,guard,Option.bind_eq_some_iff] at reply
    obtain ⟨len,rfl,rfl⟩ := reply
    exact ⟨⟨i,by omega⟩,rfl,len,by rw [if_neg equal]; exact rejected⟩

-- The current root belongs to the query. The current answer first
-- occurs in the history for the next layer.
inductive Calls (hash : Suite) (fuel : Nat) (p : Modulus) (s : Scope) (c : Bytes) :
    Pairs → List Bytes → List (Residue p) → Prop where
  | done {prior} : Calls hash fuel p s c prior [] []
  | step {prior d roots beta betas} :
      (Address.fri s c prior (.root d)).Valid →
      challenge hash fuel p (Address.fri s c prior (.root d)).bytes = .ok beta →
      Calls hash fuel p s c (prior ++ [(d,cell beta)]) roots betas →
      Calls hash fuel p s c prior (d::roots) (beta::betas)

private theorem replay {c : Bytes} {roots : List Bytes} {betas : List (Residue p)}
    {final : Bytes} (valid : s.Valid) (width : c.length = 160)
    (history : Blocks xs) (sizes : ∀ d ∈ roots, d.length = 32)
    (depth : xs.length + roots.length = s.depth)
    (ok : folds hash fuel p (s.base c ++ flatten xs) roots = .ok (betas,final)) :
    let pairs := xs ++ roots.zip (betas.map cell)
    Calls hash fuel p s c xs roots betas ∧
      Blocks pairs ∧ pairs.length = s.depth ∧ final = s.base c ++ flatten pairs := by
  induction roots generalizing xs betas with
  | nil =>
    rw [folds] at ok
    cases ok
    simp only [List.zip_nil_left,List.append_nil]
    exact ⟨.done,history,depth,trivial⟩
  | cons d roots ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp sizes
    rw [folds] at ok
    obtain ⟨beta,hit,more⟩ := ok_bind ok
    obtain ⟨⟨tail,msg⟩,later,done⟩ := ok_bind more
    cases done
    let next := xs ++ [(d,cell beta)]
    have earlier : Blocks next := by
      unfold Blocks next
      rw [List.forall_mem_append]
      exact ⟨history,by simp [cell,here,little_length]⟩
    have size : next.length + roots.length = s.depth := by
      simp only [List.length_cons] at depth
      simp [next]; omega
    have call : folds hash fuel p (s.base c ++ flatten next) roots = .ok (tail,final) := by
      rw [show s.base c ++ flatten next = s.base c ++ flatten xs ++ d ++ cell beta by
        simp [next,flatten,List.flatMap_append,List.append_assoc]]
      exact later
    obtain ⟨calls,blocks,len,result⟩ := ih earlier rest size call
    have inRange : xs.length < s.depth := by rw [List.length_cons] at depth; omega
    refine ⟨.step ⟨valid,width,history,here,inRange⟩ hit calls,?_⟩
    simpa only [next,List.append_assoc,List.singleton_append,List.map_cons,List.zip_cons_cons]
      using And.intro blocks (And.intro len result)

private theorem widths {count : Nat} {bytes tail : Bytes} {roots : List Bytes}
    (ok : BatchBytes.many BatchBytes.block count bytes = some (roots,tail)) :
    roots.length = count ∧ ∀ d ∈ roots, d.length = 32 := by
  induction count generalizing bytes roots with
  | zero => cases ok; simp
  | succ n ih =>
    rw [BatchBytes.many] at ok
    obtain ⟨⟨d,rest⟩,read,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨ds,b⟩,next,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨size,each⟩ := ih next
    exact ⟨by simp [size],List.forall_mem_cons.mpr ⟨(BatchBytes.block_iff.mp read).1,each⟩⟩

def paths (pin : Bytes) (t : Transcript p) :=
  Address.fri (scope pin t.header t.shift) (row t.claim)
    (t.roots.zip (t.betas.map cell)) (.terminal (cell t.terminal))

structure Framed (hash : Suite) (fuel : Nat) (pin : Bytes) (t : Transcript p) : Prop where
  valid : (scope pin t.header t.shift).Valid
  point : Outside hash fuel (scope pin t.header t.shift) t.header t.shift t.outside
  mix : Weights hash fuel (scope pin t.header t.shift) (row t.claim) t.weights
  folds : Calls hash fuel p (scope pin t.header t.shift) (row t.claim) [] t.roots t.betas
  final : (paths pin t).Valid
  sampled : let stream := hash.b3 (paths pin t).bytes (512*4)
            stream.length = 512*4 ∧
              BatchBytes.exactRead (BatchBytes.many words 512) stream = some t.draws

theorem framed {k a w : Nat} {passed : PrimeCheck.test k a = some w}
    {statement : String} {proof : Bytes} {t : Transcript (checked passed)}
    (ok : derive hash fuel passed pin statement proof = .ok t) :
    Framed hash fuel pin t := by
  obtain ⟨pinWidth,parsed,_,_,_,point,wt,_,_,_,roots,msg,stream,_,read,allRoots,_,
    fold,values,len,draws⟩ := sources ok
  let s := scope pin t.header t.shift
  obtain ⟨lo,hi,_⟩ := parse_size parsed
  obtain ⟨table,initial⟩ := parse_widths parsed
  have valid : s.Valid := ⟨pinWidth,little_length ..,little_length ..,
    show t.header.size < 256^8 by omega,table⟩
  obtain ⟨count,sizes⟩ := widths read
  have depth : ([] : Pairs).length + t.roots.length = s.depth := by
    have min : 3 ≤ t.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
    rw [allRoots,List.length_cons,List.length_nil,Nat.zero_add]
    change _ = t.header.size.log2-1
    omega
  have width : ∀ d ∈ t.roots, d.length = 32 := by
    rw [allRoots]
    exact List.forall_mem_cons.mpr ⟨initial,sizes⟩
  have empty : Blocks [] := by simp [Blocks]
  obtain ⟨requests,blocks,full,result⟩ := replay valid (row_length t.claim) empty width depth
    (show NativeFri.folds hash fuel (checked passed) (s.base (row t.claim) ++ flatten [])
        t.roots = .ok (t.betas,msg) by rw [show flatten [] = [] from rfl,List.append_nil]; exact fold)
  refine ⟨valid,outside point,weights wt,requests,
    ⟨valid,row_length _,blocks,little_length ..,full⟩,?_⟩
  rw [result] at values
  change hash.b3 (paths pin t).bytes (512*4) = stream at values
  dsimp only
  rw [values]
  exact ⟨len,draws⟩

#print axioms injective
#print axioms unique
#print axioms disjoint
#print axioms key_eq
#print axioms outside
#print axioms weight_distinct
#print axioms candidates
#print axioms framed
end No.NativeAddress
