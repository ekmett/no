import NativeJournal

/- Classify an observer's actual XOF input before revealing any bytes.
   A valid frame reserves its whole group, without testing a file, a
   future reply or the success of a sampler. Other inputs are ordinary
   reads on the corresponding engine. -/
namespace No.NativeOwnership
open Encoding NativeAddress NativeJoint NativeExposure
open PriorFixation (Pin Counter)

def engine : Address → Engine
  | .candidate .. => .shake
  | _ => .blake

-- The public size test is the one in NativeFri.parse. A candidate
-- counter may be any u32, including one beyond the selection loop.
def Size (n : Nat) := 8 ≤ n ∧ n ≤ 2^17 ∧ 2^n.log2 = n

def Admitted (a : Address) := a.Valid ∧
  match a with
  | .candidate .. => True
  | .outside sc _ | .weight sc .. | .fri sc .. => Size sc.size

private instance (a : Address) : Decidable (Admitted a) := by
  unfold Admitted
  cases a with
  | fri sc c ps z => cases z <;>
      simp only [Address.Valid,Scope.Valid,Blocks,Last.At,Size] <;> infer_instance
  | _ => simp only [Address.Valid,Scope.Valid,Size] <;> infer_instance

private def after (tag : String) (m : Bytes) := m.drop tag.toUTF8.data.toList.length

private def candidate (m : Bytes) : Address :=
  let (pin,ctr) := (after "No/projection/254/v1" m).splitAt 32
  .candidate (NativeMerkle.pin pin) ⟨decode (ctr.take 4) % 256^4,Nat.mod_lt _ (by decide)⟩

private def outside (m : Bytes) : Address :=
  let (pin,b) := (after "No/trace/open/v1" m).splitAt 32
  let (q,b) := b.splitAt 32
  let (shift,b) := b.splitAt 32
  let (size,b) := b.splitAt 8
  let (table,i) := b.splitAt 32
  .outside ⟨pin,q,shift,decode size,table⟩ (decode (i.take 4))

private def weight (m : Bytes) : Address :=
  let (pin,b) := (after "No/quotient/mix/v2" m).splitAt 32
  let (q,b) := b.splitAt 32
  let (table,b) := b.splitAt 32
  let (size,b) := b.splitAt 8
  let (shift,b) := b.splitAt 32
  let (claim,i) := b.splitAt 160
  .weight ⟨pin,q,shift,decode size,table⟩ claim (decode (i.take 1))

private def pairs : Nat → Bytes → Pairs × Bytes
  | 0, b => ([],b)
  | k+1, b =>
    let (d,b) := b.splitAt 32
    let (beta,b) := b.splitAt 32
    let (ps,tail) := pairs k b
    ((d,beta)::ps,tail)

private def fri (m : Bytes) : Address :=
  let (pin,b) := (after "No/fri/radix2/half/v4" m).splitAt 32
  let (q,b) := b.splitAt 32
  let (shift,b) := b.splitAt 32
  let (size,b) := b.splitAt 8
  let (table,b) := (b.drop 8).splitAt 32
  let (claim,b) := b.splitAt 160
  let sc : Scope := ⟨pin,q,shift,decode size,table⟩
  let (prior,last) := pairs (min 16 ((b.length-32)/64)) b
  .fri sc claim prior (if prior.length < sc.depth then .root last else .terminal last)

-- The marker only dispatches the decoder. Comparing the complete
-- canonical encoding checks the tag, the literal draw count, all
-- component widths and the absence of extra bytes.
private def unpack : Engine → Bytes → Address
  | .shake,m => candidate m
  | .blake,m =>
    if m[3]? = some 116 then outside m
    else if m[3]? = some 113 then weight m
    else fri m

def parse (alg : Engine) (m : Bytes) : Option Address :=
  let a := unpack alg m
  if Admitted a ∧ a.bytes = m then some a else none

def owner (alg : Engine) (m : Bytes) := (parse alg m).map Address.group

variable {a b : Address} {m : Bytes} {alg : Engine}

theorem parsed_size {text header} (ok : NativeFri.parse text = some header) :
    Size header.size := NativeFri.parse_size ok

theorem depth {n : Nat} (size : Size n) : n.log2 - 1 ≤ 16 := by
  obtain ⟨lo,hi,_⟩ := size
  have lt : n.log2 < 18 := by
    apply Nat.lt_of_not_ge
    intro bad
    have := (Nat.le_log2 (by omega : n ≠ 0)).mp bad
    omega
  omega

private theorem chunk {x : Bytes} {n : Nat} (len : x.length = n) (y : Bytes) :
    (x ++ y).splitAt n = (x,y) := by
  rw [← len,List.splitAt_eq,List.take_left,List.drop_left]

private theorem pairs_eq {ps : Pairs} (h : Blocks ps) (z : Bytes) :
    pairs ps.length (flatten ps ++ z) = (ps,z) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨⟨a,b⟩,rest⟩ := List.forall_mem_cons.mp h
    rw [show flatten (p::ps) = (p.1 ++ p.2) ++ flatten ps from rfl]
    simp only [List.length_cons,pairs,List.append_assoc,chunk a,chunk b,ih rest]

private theorem candidate_eq (pin : Pin) (i : Counter) :
    candidate (Address.candidate pin i).bytes = .candidate pin i := by
  simp only [candidate,Address.bytes,PriorFixation.projection,after,List.drop_left,
    chunk pin.property,List.take_of_length_le (Nat.le_of_eq (little_length 4 i.val)),
    roundtrip i.isLt,Nat.mod_eq_of_lt i.isLt,NativeMerkle.pin,
    dif_pos pin.property]

private theorem outside_eq {sc : Scope} {i}
    (h : (Address.outside sc i).Valid) :
    outside (Address.outside sc i).bytes = .outside sc i := by
  obtain ⟨⟨p,q,z,n,t⟩,lt⟩ := h
  have small : i < 256^4 := by omega
  have strip : after "No/trace/open/v1" (Address.outside sc i).bytes =
      sc.pin ++ sc.modulus ++ sc.shift ++ little 8 sc.size ++ sc.table ++ little 4 i := by
    simp only [after,Address.bytes,List.append_assoc]
    exact List.drop_left
  simp only [outside,strip,List.append_assoc,chunk p,chunk q,chunk z,
    chunk (little_length 8 sc.size),chunk t,roundtrip n,
    List.take_of_length_le (Nat.le_of_eq (little_length 4 i)),roundtrip small]

private theorem weight_eq {sc : Scope} {claim i}
    (h : (Address.weight sc claim i).Valid) :
    weight (Address.weight sc claim i).bytes = .weight sc claim i := by
  obtain ⟨⟨p,q,z,n,t⟩,c,lt⟩ := h
  have decoded : decode [i.toUInt8] = i := roundtrip (by omega : i < 256^1)
  have strip : after "No/quotient/mix/v2" (Address.weight sc claim i).bytes =
      sc.pin ++ sc.modulus ++ sc.table ++ little 8 sc.size ++ sc.shift ++ claim ++ [i.toUInt8] := by
    simp only [after,Address.bytes,List.append_assoc]
    exact List.drop_left
  simp only [weight,strip,List.append_assoc,chunk p,chunk q,chunk t,
    chunk (little_length 8 sc.size),chunk z,chunk c,List.take_succ_cons,List.take_zero,
    roundtrip n,decoded]

private theorem fri_eq {sc : Scope} {claim ps last}
    (h : Admitted (.fri sc claim ps last)) :
    fri (Address.fri sc claim ps last).bytes = .fri sc claim ps last := by
  obtain ⟨⟨⟨p,q,z,n,t⟩,c,bl,tail,level⟩,size⟩ := h
  have bound : sc.depth ≤ 16 := depth size
  have le : ps.length ≤ 16 := by cases last <;> simp only [Last.At] at level <;> omega
  have count : min 16 (((flatten ps ++ last.bytes).length-32)/64) = ps.length := by
    rw [List.length_append,blocks_length bl,tail]
    omega
  have endEq : (if ps.length < sc.depth then Last.root last.bytes
      else Last.terminal last.bytes) = last := by
    cases last with
    | root d => exact if_pos level
    | terminal d => exact if_neg (by simp only [Last.At] at level; omega)
  have skip (bs : Bytes) : (little 8 512 ++ bs).drop 8 = bs := by
    exact List.drop_left (l₁:=little 8 512)
  have strip : after "No/fri/radix2/half/v4" (Address.fri sc claim ps last).bytes =
      sc.pin ++ sc.modulus ++ sc.shift ++ little 8 sc.size ++ little 8 512 ++ sc.table ++ claim ++
      flatten ps ++ last.bytes := by
    simp only [after,Address.bytes,Scope.base,List.append_assoc]
    exact List.drop_left
  simp only [fri,strip,List.append_assoc,chunk p,chunk q,chunk z,
    chunk (little_length 8 sc.size),skip,chunk t,chunk c,roundtrip n,count,pairs_eq bl,endEq]

private theorem unpack_engine (alg : Engine) (m : Bytes) : engine (unpack alg m) = alg := by
  cases alg with
  | shake => rfl
  | blake => rw [unpack]; split <;> first | rfl | split <;> rfl

private theorem unpack_eq (ok : Admitted a) : unpack (engine a) a.bytes = a := by
  cases a with
  | candidate pin i => exact candidate_eq pin i
  | outside sc i => exact outside_eq ok.1
  | weight sc c i => exact weight_eq ok.1
  | fri sc c ps z => exact fri_eq ok

theorem parse_iff : parse alg m = some a ↔ Admitted a ∧ alg = engine a ∧ m = a.bytes := by
  constructor
  · simp only [parse]
    split
    · rename_i valid
      rintro eq
      obtain rfl := Option.some.inj eq
      exact ⟨valid.1,(unpack_engine ..).symm,valid.2.symm⟩
    · intro; contradiction
  · rintro ⟨ok,rfl,rfl⟩
    simp [parse,unpack_eq ok,ok]

theorem owner_iff : owner alg m = some a ↔
    ∃ b, Admitted b ∧ alg = engine b ∧ m = b.bytes ∧ b.group = a := by
  simp only [owner,Option.map_eq_some_iff,parse_iff,and_assoc]

theorem shake_iff {pin : Pin} {i : Counter} :
    owner .shake m = some (.candidate pin i) ↔ m = PriorFixation.projection pin i := by
  rw [owner_iff]
  constructor
  · rintro ⟨b,_,_,rfl,eq⟩
    cases b <;> simp [Address.group] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rfl
  · intro eq
    exact ⟨.candidate pin i,⟨trivial,trivial⟩,rfl,eq,rfl⟩

theorem Admitted.group (ok : Admitted a) : Admitted a.group := by
  refine ⟨Address.group_valid ok.1,?_⟩
  cases a <;> exact ok.2

theorem canonical (hit : owner alg m = some a) :
    Admitted a ∧ engine a = alg ∧ a.group = a := by
  obtain ⟨b,ok,rfl,_,rfl⟩ := owner_iff.mp hit
  refine ⟨ok.group,?_⟩
  cases b <;> exact ⟨rfl,rfl⟩

theorem in_blocks (ok : Admitted a) (alg : engine a = .blake) : a.bytes ∈ blocks a := by
  cases a with
  | candidate => contradiction
  | outside sc i => exact List.mem_map.mpr ⟨i,List.mem_range.mpr ok.1.2,rfl⟩
  | weight sc c i => exact List.mem_map.mpr ⟨i,List.mem_range.mpr ok.1.2.2,rfl⟩
  | fri => exact List.mem_cons_self

theorem group_blocks (a : Address) : blocks a.group = blocks a := by cases a <;> rfl

theorem blake_iff (ok : Admitted a) :
    owner .blake m = some a.group ↔ m ∈ blocks a := by
  rw [owner_iff]
  constructor
  · rintro ⟨b,v,alg,rfl,eq⟩
    rw [← group_blocks a,← eq,group_blocks b]
    exact in_blocks v alg.symm
  · intro hit
    cases a with
    | candidate => contradiction
    | outside sc i =>
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
      exact ⟨.outside sc j,⟨⟨ok.1.1,List.mem_range.mp hj⟩,ok.2⟩,rfl,rfl,rfl⟩
    | weight sc c i =>
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
      exact ⟨.weight sc c j,⟨⟨ok.1.1,ok.1.2.1,List.mem_range.mp hj⟩,ok.2⟩,rfl,rfl,rfl⟩
    | fri sc c ps z =>
      exact ⟨.fri sc c ps z,ok,rfl,List.mem_singleton.mp hit,rfl⟩

theorem disjoint (left : Admitted a) (right : Admitted b) (different : a.key ≠ b.key)
    (hit : m ∈ blocks a) : m ∉ blocks b := by
  intro both
  apply different
  exact (key_eq left.1 right.1).mpr (Option.some.inj
    (((blake_iff left).mpr hit).symm.trans ((blake_iff right).mpr both)))

theorem nodup (ok : a.Valid) : (blocks a).Nodup := by
  cases a with
  | candidate | fri => simp [blocks]
  | outside sc i =>
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro j k hj hk ne eq
    exact ne (Address.outside.inj (NativeAddress.injective
      (a:=.outside sc j) (b:=.outside sc k)
      ⟨ok.1,List.mem_range.mp hj⟩ ⟨ok.1,List.mem_range.mp hk⟩ eq)).2
  | weight sc c i =>
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro j k hj hk ne eq
    exact ne (Address.weight.inj (NativeAddress.injective
      (a:=.weight sc c j) (b:=.weight sc c k)
      ⟨ok.1,ok.2.1,List.mem_range.mp hj⟩ ⟨ok.1,ok.2.1,List.mem_range.mp hk⟩ eq)).2.2

-- At a completed step a recognized input has been reserved exactly
-- when its group has been issued. Intermediate prefix reservations are
-- handled separately below. Consistent alone does not imply this.
def Complete (h : Journal) :=
  ∀ a, Admitted a → (Readable h (engine a) a.bytes ↔ Present (groups h) a)

variable {h h' : Journal} {pin : Pin} {i : Counter}

private theorem candidate_read (h : Journal) (pin : Pin) (i : Counter) :
    Readable h .shake (PriorFixation.projection pin i) ↔
      ∃ x, (PriorFixation.Query.candidate pin i,x) ∈ raw h := by
  constructor
  · exact fun read => read _ _ rfl
  · intro seen p j eq
    obtain ⟨rfl,rfl⟩ := PriorFixation.distinct eq
    exact seen

theorem Complete.readable (c : Complete h) (own : owner alg m = some a) :
    Readable h alg m ↔ Present (groups h) a := by
  obtain ⟨b,ok,rfl,rfl,rfl⟩ := owner_iff.mp own
  have same : b.group.key = b.key := by cases b <;> rfl
  simpa only [Present,same] using c b ok

theorem ordinary_shake (unowned : owner .shake m = none) : Readable h .shake m := by
  intro pin i eq
  have hit := (shake_iff (pin:=pin) (i:=i)).mpr eq
  rw [unowned] at hit
  contradiction

theorem empty : Complete [] := by
  intro a _
  cases a <;> simp [engine,Address.bytes,candidate_read,Present,groups]
  all_goals simp [Readable,raw]

theorem Complete.observe (c : Complete h) (alg : Engine) (msg : Bytes) (n : Nat) (bs : Bytes) :
    Complete (.observe alg msg n bs::h) := by
  intro a ok
  cases a <;> exact c _ ok

theorem Complete.declare (c : Complete h) (r : Pin) : Complete (.declare r::h) := by
  intro a ok
  cases a <;> exact c _ ok

private theorem present_cons {es : List Event} {e : Event}
    (left : a.Valid) (right : e.addr.Valid) :
    Present (e::es) a ↔ a.group = e.addr.group ∨ Present es a := by
  simp only [Present,List.mem_cons,or_and_right,exists_or,exists_eq_left,key_eq left right]

theorem Complete.candidate (c : Complete h) (d : Pin) :
    Complete (.candidate pin i d::h) := by
  intro a ok
  rw [groups,present_cons ok.1 (show (event h (.candidate pin i)).addr.Valid from trivial),
    ← c a ok]
  have same : (event h (.candidate pin i)).addr = .candidate pin i := rfl
  rw [same]
  cases a <;> simp only [engine,Address.bytes,Address.group]
  · simp only [candidate_read,raw,List.mem_cons,exists_or,Prod.mk.injEq,exists_eq_right,
      PriorFixation.Query.candidate.injEq,Address.candidate.injEq]
  all_goals simp [Readable,raw]

theorem Complete.digest (c : Complete h) (unowned : owner .blake m = none) (d : Pin) :
    Complete (.digest m d::h) := by
  intro a ok
  rw [show groups (.digest m d::h) = groups h from rfl,← c a ok]
  by_cases alg : engine a = .blake
  · have ne : a.bytes ≠ m := by
      intro eq
      have own := owner_iff.mpr ⟨a,ok,alg.symm,eq.symm,rfl⟩
      rw [unowned] at own
      contradiction
    simp [alg,Readable,raw,ne]
  · cases a <;> first | contradiction | simp [engine,Address.bytes,candidate_read,raw]

-- Deterministic journal shape of NativeJoint.Prefixes. The answers
-- are unconstrained here. Consistency and probability laws are separate.
inductive Reserved : Journal → List Bytes → Journal → Prop where
  | done {h} : Reserved h [] h
  | next {m h h' bs d} (rest : Reserved (.digest m d::h) bs h') : Reserved h (m::bs) h'

variable {bs : List Bytes}

theorem Reserved.groups_eq (r : Reserved h bs h') : groups h' = groups h := by
  induction r with
  | done => rfl
  | next _ ih => exact ih

theorem Reserved.readable (r : Reserved h bs h') (alg : Engine) (x : Bytes) :
    Readable h' alg x ↔ (alg = .blake ∧ x ∈ bs) ∨ Readable h alg x := by
  induction r with
  | done => simp
  | @next m h _ bs d _ ih =>
    rw [ih]
    cases alg with
    | blake =>
      simp only [Readable,raw,List.mem_cons,Prod.mk.injEq,PriorFixation.Query.digest.injEq,
        exists_or,exists_eq_right]
      grind
    | shake => simp [Readable,raw]

private theorem same_group (left : Admitted a) (right : Admitted b) (alg : engine a = .blake) :
    (engine b = .blake ∧ b.bytes ∈ blocks a) ↔ b.group = a.group := by
  constructor
  · rintro ⟨blake,hit⟩
    have eq := owner_iff.mpr ⟨b,right,blake.symm,rfl,rfl⟩
    exact Option.some.inj (eq.symm.trans ((blake_iff left).mpr hit))
  · intro eq
    have same (c : Address) : engine c.group = engine c := by cases c <;> rfl
    have blake : engine b = .blake := by rw [← same b,eq,same,alg]
    rw [← group_blocks a,← eq,group_blocks b]
    exact ⟨blake,in_blocks right blake⟩

theorem Complete.group (c : Complete h) (ok : Admitted a) (alg : engine a = .blake)
    (issued : Reserved (.group a::h) (blocks a) h') : Complete h' := by
  intro b right
  rw [issued.groups_eq,issued.readable,groups,
    present_cons right.1 (show (event h a).addr.Valid from ok.1),same_group ok right alg,
    ← c b right]
  cases b <;> rfl

theorem Complete.fresh (c : Complete h) (ok : Admitted a) (new : ¬Present (groups h) a)
    (hit : m ∈ blocks a) (d : Pin) : (PriorFixation.Query.digest m,d) ∉ raw h := by
  have own := (blake_iff ok).mpr hit
  have same : a.group.key = a.key := by cases a <;> rfl
  intro mem
  have old := (c.readable own).mp ⟨d,mem⟩
  exact new (by simpa only [Present,same] using old)

-- Even after processing the earlier blocks of a fresh group, its
-- next message is still fresh. This applies on every answer branch.
theorem Complete.fresh_at (c : Complete h) (ok : Admitted a) (new : ¬Present (groups h) a)
    {tail : List Bytes} (order : blocks a = bs ++ m::tail)
    (issued : Reserved (.group a::h) bs h') (d : Pin) :
    (PriorFixation.Query.digest m,d) ∉ raw h' := by
  have nd := nodup ok.1
  rw [order] at nd
  intro hit
  rcases (issued.readable .blake m).mp ⟨d,hit⟩ with ⟨_,earlier⟩|old
  · exact (List.nodup_append.mp nd).2.2 _ earlier _ List.mem_cons_self rfl
  · obtain ⟨v,hv⟩ := old
    exact c.fresh ok new (by rw [order]; simp) v hv

private theorem raw_extend {q} (seen : q ∈ raw h) (later : Journal) :
    q ∈ raw (later ++ h) := by
  induction later with
  | nil => exact seen
  | cons a later ih =>
    cases a <;> first | exact ih | exact List.mem_cons_of_mem _ ih

private theorem readable_extend (read : Readable h alg m) (later : Journal) :
    Readable (later ++ h) alg m := by
  cases alg with
  | blake =>
    obtain ⟨d,seen⟩ := read
    exact ⟨d,raw_extend seen later⟩
  | shake =>
    intro pin i eq
    obtain ⟨d,seen⟩ := read pin i eq
    exact ⟨d,raw_extend seen later⟩

-- NativeJoint.Run permits an observer read only after Readable.
-- Consequently no prior observation, even a shorter one, can have
-- exposed the stream of a group that is still absent.
theorem Complete.unseen (c : Complete h) (own : owner alg m = some a)
    (new : ¬Present (groups h) a)
    (order : ∀ later n bs past, h = later ++ .observe alg m n bs::past → Readable past alg m)
    (n : Nat) (bs : Bytes) : Action.observe alg m n bs ∉ h := by
  intro seen
  obtain ⟨later,past,eq⟩ := List.mem_iff_append.mp seen
  apply new
  apply (c.readable own).mp
  have read := order later n bs past eq
  have ext := readable_extend read (later ++ [.observe alg m n bs])
  rw [List.append_assoc,List.singleton_append] at ext
  exact eq.symm ▸ ext

-- Include prerequisite groups even if some were issued earlier. SHAKE
-- candidate scans and root declarations have separate budgets.
def forced : Address → List Address
  | .candidate .. => []
  | .weight sc c _ => [.outside sc 0,.weight sc c 0]
  | .fri sc c ps (.terminal last) =>
    [.outside sc 0,.weight sc c 0,.fri sc c ps (.terminal last)]
  | a => [a.group]

theorem block_cap (a : Address) : ((forced a).flatMap blocks).length ≤ 144 := by
  cases a with
  | fri sc c ps last => cases last <;> simp [forced,blocks,Address.group]
  | _ => simp [forced,blocks,Address.group]

theorem forced_last (alg : engine a = .blake) : (forced a).getLast? = some a.group := by
  cases a with
  | candidate => contradiction
  | fri _ _ _ last => cases last <;> rfl
  | _ => rfl

theorem forced_admitted (ok : Admitted a) (hit : b ∈ forced a) : Admitted b := by
  cases a with
  | candidate => contradiction
  | outside => exact List.mem_singleton.mp hit ▸ ok.group
  | weight sc c i =>
    rcases List.mem_cons.mp hit with rfl|one
    · exact ⟨⟨ok.1.1,by decide⟩,ok.2⟩
    · obtain rfl := List.mem_singleton.mp one
      exact ok.group
  | fri sc c ps last =>
    cases last with
    | root => exact List.mem_singleton.mp hit ▸ ok.group
    | terminal =>
      rcases List.mem_cons.mp hit with rfl|later
      · exact ⟨⟨ok.1.1,by decide⟩,ok.2⟩
      rcases List.mem_cons.mp later with rfl|one
      · exact ⟨⟨ok.1.1,ok.1.2.1,by decide⟩,ok.2⟩
      obtain rfl := List.mem_singleton.mp one
      exact ok

-- The order alone discharges the inter-group Prerequisite field of Issue.
theorem prerequisite {earlier later : List Address}
    (part : forced a = earlier ++ b::later)
    (seen : ∀ x ∈ earlier, Present (groups h) x) : Prerequisite h b := by
  cases a
  case' fri sc c ps z => cases z
  all_goals
    rcases earlier with _|⟨x,_|⟨y,_|⟨z,rest⟩⟩⟩ <;> simp [forced,Address.group] at part
    all_goals
      obtain ⟨rfl,part⟩ := part
      try obtain ⟨rfl,part⟩ := part
      try obtain ⟨rfl,part⟩ := part
      simp [Prerequisite] <;> exact seen _ (by simp)

section
private def zero : Pin := ⟨List.replicate 32 0,by simp⟩
private def scope : Scope := ⟨zero.val,zero.val,zero.val,8,zero.val⟩
private def claim := List.replicate 160 (0 : UInt8)
private def projection := PriorFixation.projection zero ⟨256^4-1,by decide⟩
private def testAddress := Address.outside scope 127
private def terminal := Address.fri scope claim [(zero.val,zero.val),(zero.val,zero.val)]
  (.terminal zero.val)

#guard (owner .shake projection).map Address.bytes == some projection
#guard (owner .blake projection).isNone
#guard (owner .blake testAddress.bytes).map Address.bytes == some (Address.outside scope 0).bytes
#guard (parse .blake (Address.outside scope 128).bytes).isNone
#guard (parse .blake (Address.weight scope claim 15).bytes).isNone
#guard (parse .blake (Address.outside {scope with size := 12} 1).bytes).isNone
#guard (parse .blake (Address.outside {scope with size := 2^18} 1).bytes).isNone
#guard (parse .blake (testAddress.bytes ++ [0])).isNone
#guard match owner .blake terminal.bytes with
  | some (.fri _ _ _ (.terminal _)) => true
  | _ => false
end

#print axioms parse_iff
#print axioms shake_iff
#print axioms blake_iff
#print axioms disjoint
#print axioms nodup
#print axioms Complete.readable
#print axioms Complete.group
#print axioms Complete.fresh_at
#print axioms Complete.unseen
#print axioms block_cap
#print axioms prerequisite
end No.NativeOwnership
