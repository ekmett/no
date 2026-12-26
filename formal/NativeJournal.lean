import NativeHistory

/- One chronological log, newest first. An observation may request any
   output length. First use of an input relevant to a grouped challenge
   reserves its entire group. All BLAKE3 groups share the digest log. -/
namespace No.NativeJoint
open Classical Encoding NativeFri NativeProjection NativeExposure NativeAddress
open PriorFixation (Pin Counter)
variable {hash : Suite}

inductive Engine where
  | blake
  | shake

def stream (hash : Suite) : Engine → Bytes → Nat → Bytes
  | .blake => hash.b3
  | .shake => hash.shake

-- Prefix consistency is an explicit interface property on each tape.
structure Xof (hash : Suite) : Prop where
  size : ∀ alg msg n, (stream hash alg msg n).length = n
  coherent : ∀ alg msg i j, i ≤ j →
    (stream hash alg msg j).take i = stream hash alg msg i

inductive Action where
  | digest (msg : Bytes) (value : Pin)
  | candidate (pin : Pin) (i : Counter) (value : Pin)
  | declare (root : Pin)
  | group (a : Address)
  | observe (alg : Engine) (msg : Bytes) (n : Nat) (value : Bytes)

abbrev Journal := List Action

def raw : Journal → PriorFixation.History
  | [] => []
  | .digest msg d :: h => (.digest msg,d) :: raw h
  | .candidate pin i d :: h => (.candidate pin i,d) :: raw h
  | _ :: h => raw h

def tree : Journal → MerklePrefix.History
  | [] => []
  | .digest msg d :: h => .digest msg d :: tree h
  | .declare d :: h => .declare d :: tree h
  | _ :: h => tree h

noncomputable def before (h : Journal) (pin : Pin) :=
  if seen : PriorFixation.Requested (raw h) pin then
    (PriorFixation.first seen).choose
  else raw h

noncomputable def event (h : Journal) (a : Address) : Event :=
  ⟨a,before h (NativeMerkle.pin (root a)),tree h⟩

noncomputable def groups : Journal → List Event
  | [] => []
  | .candidate pin i _ :: h => event h (.candidate pin i) :: groups h
  | .group a :: h => event h a :: groups h
  | _ :: h => groups h

def Action.answers (alg : Engine) (msg : Bytes) (n : Nat) (value : Bytes) : Action → Prop
  | .digest m d => alg = .blake ∧ msg = m ∧ n = 32 ∧ value = d.val
  | .candidate pin i d =>
    alg = .shake ∧ msg = PriorFixation.projection pin i ∧ n = 32 ∧ value = d.val
  | .observe a m k bs => alg = a ∧ msg = m ∧ n = k ∧ value = bs
  | _ => False

def Answer (h : Journal) (alg : Engine) (msg : Bytes) (n : Nat) (value : Bytes) :=
  ∃ e ∈ h, e.answers alg msg n value

def Action.agrees (hash : Suite) : Action → Prop
  | .digest msg d => hash.b3 msg 32 = d.val
  | .candidate pin i a => hash.shake (PriorFixation.projection pin i) 32 = a.val
  | .observe alg msg n bs => stream hash alg msg n = bs
  | _ => True

structure Consistent (hash : Suite) (h : Journal) : Prop where
  order : Schedule hash (raw h) (tree h) (groups h)
  covered : Counters (raw h) (groups h)
  replies : ∀ e ∈ h, e.agrees hash
  unique : ((raw h).map Prod.fst).Nodup

variable {h : Journal} {alg : Engine} {msg x y : Bytes} {i j : Nat}

theorem Consistent.answer (sync : Consistent hash h) (hit : Answer h alg msg i x) :
    stream hash alg msg i = x := by
  obtain ⟨e,mem,eq⟩ := hit
  have reply := sync.replies e mem
  cases e <;> simp only [Action.answers] at eq <;> first
    | contradiction
    | obtain ⟨rfl,rfl,rfl,rfl⟩ := eq; exact reply

theorem Consistent.repeat_read (sync : Consistent hash h) (law : Xof hash)
    (first : Answer h alg msg i x) (later : Answer h alg msg j y) (le : i ≤ j) :
    y.take i = x := by
  rw [← sync.answer first,← sync.answer later,law.coherent alg msg i j le]

theorem shared (h : Journal) (m : Bytes) (d : Pin) :
    (PriorFixation.Query.digest m,d) ∈ raw h ↔ MerklePrefix.Event.digest m d ∈ tree h := by
  induction h with
  | nil => simp [raw,tree]
  | cons a h ih => cases a <;> simp [raw,tree,ih]

-- Arbitrary ungrouped BLAKE3 inputs first issue a digest. A SHAKE
-- observer must expose a matching candidate before any partial read.
def Readable (h : Journal) : Engine → Bytes → Prop
  | .blake,m => ∃ a, (PriorFixation.Query.digest m,a) ∈ raw h
  | .shake,m => ∀ pin i, m = PriorFixation.projection pin i →
      ∃ a, (PriorFixation.Query.candidate pin i,a) ∈ raw h

def blocks : Address → List Bytes
  | .candidate .. => []
  | .outside sc _ => (List.range 128).map fun i => (Address.outside sc i).bytes
  | .weight sc c _ => (List.range 15).map fun i => (Address.weight sc c i).bytes
  | .fri sc c prior last => [(Address.fri sc c prior last).bytes]

theorem block_count (a : Address) : (blocks a).length =
    match a.stage with
    | .candidate => 0
    | .outside => 128
    | .weights => 15
    | .fold | .paths => 1 := by
  cases a with
  | fri sc c prev last => cases last <;> rfl
  | _ => simp [blocks,Address.stage]

-- Local issue rules. Test dependencies against the past of this
-- execution only. No final schedule or recovered opening is supplied.
def Prerequisite (h : Journal) : Address → Prop
  | .weight sc _ _ => Present (groups h) (.outside sc 0)
  | .fri sc c _ (.terminal _) => Present (groups h) (.weight sc c 0)
  | _ => True

structure Issue (hash : Suite) (h : Journal) (a : Address) : Prop where
  field : a.stage ≠ .candidate
  valid : a.Valid
  fresh : ¬Present (groups h) a
  declared : Ready (tree h) a
  started : ∀ pin : Pin, pin.val = root a → PriorFixation.Requested (raw h) pin
  scan : ∀ (pin : Pin) s, pin.val = root a → select hash pin.val = some s →
    ∀ i : Counter, i.val ≤ s.counter →
      ∃ answer, (PriorFixation.Query.candidate pin i,answer) ∈ raw h
  prior : Prerequisite h a

private theorem keep {h' h v : PriorFixation.History} {pin : Pin}
    (old : PriorFixation.First h pin v) (eq : ∃ later, h' = later ++ h) :
    PriorFixation.First h' pin v := by
  obtain ⟨later,rfl⟩ := eq
  obtain ⟨⟨xs,i,d,part⟩,none⟩ := old
  exact ⟨⟨later ++ xs,i,d,by rw [part,List.append_assoc]⟩,none⟩

private theorem extend {r t e r' t'} (order : Schedule hash r t e)
    (old : ∃ later, r' = later ++ r) (trees : ∃ later, t' = later ++ t) :
    Schedule hash r' t' e := by
  refine ⟨order.valid,fun x hx pin eq => keep (order.earlier _ hx pin eq) old,
    ?_,order.order,order.once⟩
  intro x hx
  obtain ⟨ready,l,part⟩ := order.roots x hx
  obtain ⟨more,rfl⟩ := trees
  exact ⟨ready,more ++ l,by rw [part,List.append_assoc]⟩

private theorem push {r t es} {e : Event} (order : Schedule hash r t es)
    (valid : e.addr.Valid) (fresh : ¬Present es e.addr)
    (early : ∀ pin : Pin, pin.val = root e.addr → PriorFixation.First r pin e.before)
    (declared : Ready e.tree e.addr) (atCut : t = e.tree)
    (need : Needs hash es e.addr.group) : Schedule hash r t (e::es) := by
  refine ⟨List.forall_mem_cons.mpr ⟨valid,order.valid⟩,List.forall_mem_cons.mpr
    ⟨early,order.earlier⟩,List.forall_mem_cons.mpr
    ⟨⟨declared,[],atCut⟩,order.roots⟩,?_,?_⟩
  · intro newer x older eq
    cases newer with
    | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj eq; exact need
    | cons a tail => exact order.order tail x older (List.cons.inj eq).2
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,order.once⟩
    intro mem
    obtain ⟨x,hx,same⟩ := List.mem_map.mp mem
    exact fresh ⟨x,hx,same.symm⟩

private theorem added {r : PriorFixation.History} {es : List Event} (prior : Counters r es)
    (e : Event) : Counters r (e::es) := by
  intro pin i a hit
  obtain ⟨item,mem,bytes⟩ := prior pin i a hit
  exact ⟨item,List.mem_cons_of_mem _ mem,bytes⟩

private theorem agree {e : Action} (sync : Consistent hash h) (ok : e.agrees hash) :
    ∀ x ∈ e::h, x.agrees hash :=
  List.forall_mem_cons.mpr ⟨ok,sync.replies⟩

theorem empty (hash : Suite) : Consistent hash [] := by
  refine ⟨?_,?_,by simp,by simp [raw]⟩
  · constructor <;> simp [groups]
  · intro pin i a hit
    contradiction

theorem Consistent.digest (sync : Consistent hash h) {d : Pin} (eq : hash.b3 msg 32 = d.val)
    (new : ∀ d, (PriorFixation.Query.digest msg,d) ∉ raw h) :
    Consistent hash (.digest msg d::h) := by
  refine ⟨?_,?_,agree sync eq,?_⟩
  · simp only [raw,tree,groups]
    exact extend sync.order ⟨[(_,_)],rfl⟩ ⟨[_],rfl⟩
  · intro pin i a mem
    exact sync.covered pin i a ((List.mem_cons.mp mem).resolve_left (by simp))

  · rw [raw,List.map_cons,List.nodup_cons]
    refine ⟨?_,sync.unique⟩
    intro seen
    obtain ⟨⟨q,val⟩,hit,rfl⟩ := List.mem_map.mp seen
    exact new val hit

theorem Consistent.declare (sync : Consistent hash h) (d : Pin) :
    Consistent hash (.declare d::h) := by
  refine ⟨?_,sync.covered,agree sync trivial,sync.unique⟩
  simp only [raw,tree,groups]
  exact extend sync.order ⟨[],rfl⟩ ⟨[_],rfl⟩

theorem Consistent.observe (sync : Consistent hash h) (eq : stream hash alg msg i = x) :
    Consistent hash (.observe alg msg i x::h) :=
  ⟨sync.order,sync.covered,agree sync eq,sync.unique⟩

theorem Consistent.candidate (sync : Consistent hash h)
    {pin : Pin} {i : Counter} {d : Pin} (fresh : ¬Present (groups h) (.candidate pin i))
    (eq : hash.shake (PriorFixation.projection pin i) 32 = d.val) :
    Consistent hash (.candidate pin i d::h) := by
  refine ⟨?_,?_,agree sync eq,?_⟩
  · simp only [groups,tree,raw]
    refine push (e:=event h (.candidate pin i)) (extend sync.order ⟨[(_,_)],rfl⟩ ⟨[],rfl⟩) trivial fresh ?_ trivial rfl trivial
    intro p same
    obtain rfl : p = pin := Subtype.ext same
    change PriorFixation.First _ p (before h (NativeMerkle.pin p.val))
    rw [show NativeMerkle.pin p.val = p by simp [NativeMerkle.pin,p.property],before]
    split
    · rename_i old
      exact keep (PriorFixation.first old).choose_spec ⟨[(_,_)],rfl⟩
    · rename_i earliest
      exact ⟨⟨[],i,d,rfl⟩,earliest⟩
  · intro p j a mem
    rcases List.mem_cons.mp mem with same|old
    · obtain ⟨ident,rfl⟩ := Prod.mk.inj same
      obtain ⟨rfl,rfl⟩ := PriorFixation.Query.candidate.inj ident
      exact ⟨event h (.candidate p j),List.mem_cons_self,rfl⟩
    · exact added sync.covered _ p j a old

  · rw [raw,List.map_cons,List.nodup_cons]
    refine ⟨?_,sync.unique⟩
    intro seen
    obtain ⟨⟨q,val⟩,hit,rfl⟩ := List.mem_map.mp seen
    exact fresh (present sync.order (a:=.candidate pin i) trivial (sync.covered _ _ _ hit))

theorem Consistent.group (sync : Consistent hash h)
    {a : Address} (ok : Issue hash h a) : Consistent hash (.group a::h) := by
  refine ⟨?_,added sync.covered _,agree sync trivial,sync.unique⟩
  simp only [groups,tree,raw]
  apply push sync.order ok.valid ok.fresh _ ok.declared rfl
  · have asks : ∀ (pin : Pin) s, pin.val = root a → select hash pin.val = some s →
        ∀ i : Counter, i.val ≤ s.counter → Present (groups h) (.candidate pin i) := by
      intro pin s rootEq selected i bound
      obtain ⟨answer,mem⟩ := ok.scan pin s rootEq selected i bound
      exact present sync.order (a:=.candidate pin i) trivial (sync.covered _ _ _ mem)
    cases a with
    | candidate => trivial
    | outside | weight => exact ⟨asks,ok.prior⟩
    | fri sc c prior last => cases last <;> exact ⟨asks,ok.prior⟩
  · intro pin same
    change pin.val = root a at same
    have start := ok.started pin same
    change PriorFixation.First _ pin (before h (NativeMerkle.pin (root a)))
    rw [← same,show NativeMerkle.pin pin.val = pin by simp [NativeMerkle.pin,pin.property],
      before,dif_pos start]
    exact (PriorFixation.first start).choose_spec

#print axioms Consistent.repeat_read
#print axioms shared
#print axioms block_count
#print axioms Consistent.candidate
#print axioms Consistent.group
end No.NativeJoint
