import GoldRawRole
import GoldFreeze
import GoldRoleCoherence

/- At a first contact, fix only the other streams. On the resulting
   cell each successful continuation using this stream must give the
   same descriptor, regardless of the file it eventually submits.
   The charge itself is on the entire cell. -/
namespace No.GoldPosition
open GoldTyped GoldLink GoldFreeze GoldCharge GoldCell
open NativeCalls (Program Entry)
open GoldRaw (Key key)
open NativeRaw (Support)
open NativeWorld (Tape hashes pool xof)
open Encoding (Bytes)
open GoldProtocol (Mode)

variable {A : Type} {P : Record.Plan} {source : String}
  {m : Mode} {fuel i : Nat} {prog : Program A} {ω x y : Tape}
  {id j : Request m P} {k k' : Key} {pre pre' : List Entry}
  {support used group : Support} {horizon : Nat}

structure Visit (prog : Program A) (parsed : TextRecord.decodePlan source = some P)
    (fuel i : Nat) (ω : Tape) (id : Request m P) (k : Key) (pre : List Entry) where
  file : Bytes
  view : View
  read : General (hashes ω) fuel m source file view
  logged : GoldPriorBytes.Logged (NativeJoint.proper xof ω) m P source view (full prog ω)
  wanted : id ∈ GoldZero.requests parsed read
  member : k ∈ inputs id
  first : First prog ω i k (inputs id) pre
  safe : MerklePrefix.Safe (full prog ω)

variable {parsed : TextRecord.decodePlan source = some P}

def Risk (prog : Program A) (parsed : TextRecord.decodePlan source = some P)
    (fuel : Nat) (m : Mode) (i : Nat) (ω : Tape) :=
  ∃ (id : Request m P) (k : Key) (pre : List Entry), Nonempty (Visit prog parsed fuel i ω id k pre) ∧
    Exceptional id (full prog ω) ω

private theorem unique {g g' : Support} (a : First prog ω i k g pre)
    (b : First prog ω i k' g' pre') : k = k' ∧ pre = pre' := by
  obtain ⟨e,after,eq,len,head,_⟩ := a
  obtain ⟨f,tail,eq',len',head',_⟩ := b
  have same : pre = pre' := by
    have l : ((prog.run (hashes ω)).1).take i = pre := by rw [eq,← len,List.take_left]
    have r : ((prog.run (hashes ω)).1).take i = pre' := by rw [eq',← len',List.take_left]
    exact l.symm.trans r
  subst pre'
  have he := (List.cons.inj (List.append_cancel_left (eq.symm.trans eq'))).1
  subst f
  exact ⟨head.symm.trans head',rfl⟩

theorem prior {b : Bytes} (site : Visit prog parsed fuel i ω id (.blake,b) pre) :
    ∀ d ∈ GoldReferences.watch b, GoldOrigin.Access (full prog ω)
      (GoldRawWindows.history ω pre) d := by
  obtain ⟨_,cut⟩ := GoldRawWindows.first site.first site.member
  exact fun _ mark => access site.safe (GoldRawWindows.guarded ..) cut mark

theorem common {b : Bytes} (one : Visit prog parsed fuel i x id (.blake,b) pre)
    (two : Visit prog parsed fuel i y j (.blake,b) pre)
    (fixed : Apart (inputs id) (hashes x) (hashes y)) :
    id = j ∧ GoldRawWindows.history x pre = GoldRawWindows.history y pre := by
  have old := one.first
  obtain ⟨_,_,_,_,_,outside⟩ := old
  have eq := GoldRawWindows.same fixed outside
  have r := prior two
  rw [← eq] at r
  exact ⟨GoldRoleCoherence.same _ _ parsed one.read two.read one.logged two.logged
    one.wanted two.wanted one.member two.member fixed (prior one) r,eq⟩

theorem fixed_event {b : Bytes} (one : Visit prog parsed fuel i x id (.blake,b) pre)
    (two : Visit prog parsed fuel i y j (.blake,b) pre)
    (fixed : Apart (inputs id) (hashes x) (hashes y))
    (bad : Exceptional j (full prog y) y) :
    Exceptional id (reserved b (GoldRawWindows.history x pre)) y := by
  obtain ⟨rfl,eq⟩ := common one two fixed
  rw [eq,← stable parsed two.read two.logged two.wanted two.member two.safe two.first]
  exact bad

private theorem listed {e : Entry} (covers : NativeLift.Covers support prog)
    (mem : e ∈ (prog.run (hashes ω)).1) : NativeLift.Listed support e.query := by
  induction prog with
  | done => contradiction
  | ask q next ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact covers.1
    · exact ih _ (covers.2 _ ((xof ω).size _ _ _)) later

theorem available (covers : NativeLift.Covers support prog)
    (site : Visit prog parsed fuel i ω id k pre) : inputs id ⊆ support := by
  obtain ⟨e,post,eq,_,hit,_⟩ := site.first
  have mem : e ∈ (prog.run (hashes ω)).1 := by rw [eq]; simp
  exact GoldRawRole.support (NativeJoint.proper xof ω) parsed site.read site.wanted
    (listed covers mem) (by rw [hit]; exact site.member)

open GoldRawRole (family)

theorem position (prog : Program A) (parsed : TextRecord.decodePlan source = some P)
    (m : Mode) (i : Nat) (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (covers : NativeLift.Covers support prog) :
    let p := params m P
    let tapes := pool support horizon
    p.den * Distance.count tapes (Risk prog parsed fuel m i) ≤ rate p * tapes.length := by
  intro p tapes
  apply GoldCell.count (prog:=prog) (i:=i) family
  · rintro w _ ⟨d,k,pre,⟨visit⟩,_⟩
    refine ⟨k,pre,?_⟩
    rw [GoldRawRole.same (NativeJoint.proper xof w) parsed visit.read visit.wanted visit.member]
    exact ⟨visit.first,visit.member⟩
  intro trigger past s used _ atPos apart blind unused
  by_cases has : ∃ w ∈ s, Risk prog parsed fuel m i w
  · obtain ⟨w,mem,d,k,pre,⟨one⟩,_⟩ := has
    obtain ⟨rfl,rfl⟩ := unique one.first (atPos w mem)
    have all := GoldRawRole.same (NativeJoint.proper xof w) parsed one.read one.wanted one.member
    obtain ⟨g,b⟩ := k
    have blake : g = .blake :=
      GoldRawRole.blake (NativeJoint.proper xof w) parsed one.read one.wanted one.member
    subst g
    rw [all] at apart unused
    have valid := GoldRawRole.valid (NativeJoint.proper xof w) parsed one.read one.wanted
    have bounds := (facts parsed one.read).2.2.2.2
    apply Nat.le_trans _ (single (reserved b (GoldRawWindows.history w pre)) fit room blind
      (available covers one) unused valid (after_selection parsed one.read one.wanted) bounds)
    apply Nat.mul_le_mul_left
    apply Distance.mono
    rintro u um ⟨d',k',pre',⟨two⟩,bad⟩
    obtain ⟨rfl,rfl⟩ := unique (atPos u um) two.first
    exact fixed_event one two (apart w mem u um) bad
  rw [Distance.count_zero (fun w mem risk => has ⟨w,mem,risk⟩),Nat.mul_zero]
  exact Nat.zero_le _

def SomeRisk (prog : Program A) (parsed : TextRecord.decodePlan source = some P)
    (fuel : Nat) (m : Mode) (Q : Nat) (ω : Tape) :=
  ∃ i < Q, Risk prog parsed fuel m i ω

theorem total (prog : Program A) (parsed : TextRecord.decodePlan source = some P)
    (m : Mode) (Q : Nat) (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (covers : NativeLift.Covers support prog) :
    let p := params m P
    let tapes := pool support horizon
    p.den * Distance.count tapes (SomeRisk prog parsed fuel m Q) ≤
      Q*rate p * tapes.length := by
  intro p tapes
  induction Q with
  | zero => rw [Distance.count_zero (by simp [SomeRisk]),Nat.mul_zero]; exact Nat.zero_le _
  | succ Q ih =>
    have pay := position prog parsed m Q fit room covers
    have combine := Distance.union tapes (P:=SomeRisk prog parsed fuel m Q)
      (Q:=Risk prog parsed fuel m Q)
    apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left p.den combine) _)
    · apply Nat.mul_le_mul_left
      apply Distance.mono
      rintro ω _ ⟨i,lt,hit⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier|rfl
      · exact .inl ⟨i,earlier,hit⟩
      · exact .inr hit
    rw [Nat.mul_add,Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add ih pay

private theorem earliest {es : List Entry} (hit : ∃ k ∈ group, GoldRaw.Asked es k) :
    ∃ pre e post, es = pre ++ e::post ∧ key e.query ∈ group ∧ ∀ a ∈ pre, key a.query ∉ group := by
  induction es with
  | nil => simp [GoldRaw.Asked] at hit
  | cons e es ih =>
    by_cases first : key e.query ∈ group
    · exact ⟨[],e,es,rfl,first,by simp⟩
    obtain ⟨k,member,x,seen,rfl⟩ := hit
    have tail : x ∈ es := (List.mem_cons.mp seen).resolve_left (by rintro rfl; contradiction)
    obtain ⟨pre,a,post,rfl,known,no⟩ := ih ⟨_,member,x,tail,rfl⟩
    exact ⟨e::pre,a,post,rfl,known,List.forall_mem_cons.mpr ⟨first,no⟩⟩

theorem clean {Q : Nat} {proof : Bytes} {v : View}
    (budget : NativeIdeal.Budget prog Q) (safe : MerklePrefix.Safe (full prog ω))
    (none : ¬ SomeRisk prog parsed fuel m Q ω)
    (read : General (hashes ω) fuel m source proof v)
    (seen : GoldRaw.Wrappers m P source ω v (prog.run (hashes ω)).1)
    (request : id ∈ GoldZero.requests parsed read)
    (hit : ∃ k ∈ inputs id, GoldRaw.Asked (prog.run (hashes ω)).1 k) :
    ¬ Exceptional id (full prog ω) ω := by
  obtain ⟨pre,e,post,split,member,no⟩ := earliest hit
  have len := budget (hashes ω) (xof ω)
  rw [split,List.length_append,List.length_cons] at len
  intro bad
  exact none ⟨pre.length,by omega,id,key e.query,pre,
    ⟨⟨proof,v,read,GoldRawWindows.logged seen,request,member,
      ⟨e,post,split,rfl,rfl,no⟩,safe⟩⟩,bad⟩

#print axioms common
#print axioms fixed_event
#print axioms position
#print axioms total
#print axioms clean
end No.GoldPosition
