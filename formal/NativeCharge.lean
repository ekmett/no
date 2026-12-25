import NativeAddress
import NativeRefusal

/- Each law starts at a fixed request in the global history. Refusals
   cannot witness a bad reply. Keep their mass in the initial list. -/
namespace No.NativeCharge
open Classical FreshDraw NativeAddress NativeFri PrimeField Encoding
variable {Ω : Type} {s : List Ω} {hash : Ω → Suite} {fuel : Nat} {msg : Bytes}
    {M : Modulus} {k a w : Nat} {passed : PrimeCheck.test k a = some w}
    {p : Record.Plan} {xs : List Nat} {n : Nat} {b : SingleRun.Prices}

def Hit {F : Type} (bad : F → Prop) (answer : Except Error F) :=
  ∃ x, answer = .ok x ∧ bad x

private theorem restrict {F : Type} {read : Ω → Except Error F}
    {bad : F → Prop} {yes no : List Ω} {d cost : Nat}
    (parts : s.Perm (yes ++ no)) (val : Ω → F)
    (ok : ∀ ω ∈ yes, read ω = .ok (val ω))
    (fail : ∀ ω ∈ no, ∀ x, read ω ≠ .ok x)
    (rate : Charge d yes (fun ω => bad (val ω)) cost) :
    Charge d s (fun ω => Hit bad (read ω)) cost := by
  obtain ⟨num,den,pos,price,small⟩ := rate
  refine ⟨num,den,pos,price,?_⟩
  have same (e : Ω → Prop) : Distance.count s e = Distance.count (yes ++ no) e := by
    rw [← Distance.filter_count,← Distance.filter_count]
    exact (parts.filter _).length_eq
  rw [same,Proximity.count_append,Distance.count_zero (xs:=no)
    (fun ω h ⟨x,good,_⟩ => fail ω h x good),Nat.add_zero,parts.length_eq,List.length_append]
  apply Nat.le_trans _ (Nat.le_trans small (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω h ⟨x,good,hit⟩
  rwa [Except.ok.inj ((ok ω h).symm.trans good)]

private theorem priced {cost : Nat} {bad : Residue (checked passed) → Prop}
    (words : NativeRefusal.Words hash (checked passed) msg 0 fuel s)
    (price : ∀ (yes : List Ω) (val : Ω → Residue (checked passed)),
      Fresh yes val Retry.L → Charge b.N yes (fun ω => bad (val ω)) cost) :
    Charge b.N s (fun ω => Hit bad (challenge (hash ω) fuel (checked passed) msg)) cost := by
  let M := checked passed
  let val := fun ω => (challenge (hash ω) fuel M msg).toOption.getD 0
  obtain ⟨large,cap,_⟩ := PrimeCheck.range (PrimeCheck.test_iff.mp passed).1
  obtain ⟨yes,no,tree,ok,fail,_⟩ := NativeRefusal.partition large (Nat.le_of_lt cap)
    words val (by
      intro ω _ x h
      change challenge (hash ω) fuel M msg = .ok x at h
      simp [val,h,Except.toOption])
  obtain ⟨perm,law⟩ := tree.bound (Nat.le_of_lt cap)
  apply restrict perm val ok _ (price yes val (fun x => Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt large)) (law x)))
  intro ω h x same
  exact absurd ((fail ω h).symm.trans same) (by simp)

variable {sc : Scope} {c d : Bytes} {pre : Pairs}

theorem fold (t : Retry.Trace p n (checked passed).q xs (Residue (checked passed)))
    (pairs : List (Residue (checked passed))) (v : Batch.Col (Residue (checked passed)))
    (degree : Nat) (geometry : pairs.length ≤ 2*n ∧ (∀ x ∈ pairs, x ≠ 0) ∧
      (Sampling.square pairs).Nodup ∧ degree+3*(pairs.length/6) < pairs.length)
    (words : NativeRefusal.Words hash (checked passed)
      (Address.fri sc c pre (.root d)).bytes 0 fuel s)
    (prime : b.N * SingleRun.divisorCap p ≤ b.prime * 2^124) (valid : b.valid n Retry.L) :
    let addr := Address.fri sc c pre (.root d)
    let query := Retry.Query.fold t pairs v degree
    Charge b.N s (fun ω => Hit query.bad
      (challenge (hash ω) fuel (checked passed) addr.bytes)) (Retry.price b n .fold) := by
  intro addr query
  apply priced words
  intro yes val law
  exact Retry.charge (request:=query) (read:=val) prime valid
    ⟨geometry.1,geometry.2.1,geometry.2.2.1,geometry.2.2.2,law⟩

-- The first exposure of *any* weight index names the whole group.
-- Reveal successful draws in index order inside this single request.
-- No further randomness is required on an exhausted branch.
def VectorWords (hash : Ω → Suite) (M : Modulus) (fuel : Nat) (sc : Scope) (c : Bytes) :
    List Nat → List Ω → Prop
  | [],_ => True
  | i::is,s =>
    let msg := (Address.weight sc c i).bytes
    let read := fun ω => challenge (hash ω) fuel M msg
    NativeRefusal.Words hash M msg 0 fuel s ∧
      SingleRun.Reveal read (fun h reply =>
        (∀ ω ∈ h, ω ∈ s ∧ read ω = reply) ∧
        match reply with
        | .error _ => True
        | .ok _ => VectorWords hash M fuel sc c is h) s

private def Replies (h : Suite) (fuel : Nat) (sc : Scope) (c : Bytes)
    (is : List Nat) (ws : List (Residue M)) :=
  ws.length = is.length ∧ ∀ (j i : Nat), is[j]? = some i → ∃ x, ws[j]? = some x ∧
    challenge h fuel M (Address.weight sc c i).bytes = .ok x

private theorem vector {keys : List Nat} {cols : List (Batch.Col (Residue (checked passed)))}
    {domain : List (Residue (checked passed))} {d r : Nat} {out : Ω → Bool}
    (u : Batch.Col (Residue (checked passed)))
    (sep : domain.Nodup) (room : d+3*r < domain.length) (scale : b.N ≤ b.field*Retry.L)
    (words : VectorWords hash (checked passed) fuel sc c keys s)
    (len : cols.length = keys.length)
    (event : ∀ ω ∈ s, out ω = true → ∃ ws : List (Residue (checked passed)),
      Replies (hash ω) fuel sc c keys ws ∧ ¬Batch.regular domain d r u (cols.zip ws)) :
    SingleRun.Covered b out s (keys.length*((r+1)*b.field)) := by
  induction keys generalizing s cols u with
  | nil =>
    apply Account.stop
    intro ω mem yes
    obtain ⟨ws,_,bad⟩ := event ω mem yes
    cases List.eq_nil_of_length_eq_zero len
    exact bad trivial
  | cons i is ih =>
    cases cols with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨raw,tree⟩ := words
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply SingleRun.branch tree (Hit (Batch.helpful domain d r u v vs))
      · apply priced raw
        intro yes val law
        refine ⟨r+1,Retry.L,Nat.two_pow_pos _,?_,FreshDraw.weight u v vs sep room law⟩
        rw [Nat.mul_comm b.N,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ scale
      intro h reply move good
      obtain ⟨same,next⟩ := move
      have tail : vs.length = is.length := Nat.succ.inj len
      have split (ω) (mem : ω ∈ h) (yes : out ω = true) :
          ∃ x ws, reply = .ok x ∧ Replies (hash ω) fuel sc c is ws ∧
            ¬Batch.regular domain d r u ((v,x)::vs.zip ws) := by
        obtain ⟨old,eq⟩ := same ω mem
        obtain ⟨ws,⟨size,values⟩,bad⟩ := event ω old yes
        obtain ⟨x,first,hit⟩ := values 0 i rfl
        cases ws with
        | nil => contradiction
        | cons z ws =>
          cases first
          exact ⟨x,ws,eq.symm.trans hit,⟨Nat.succ.inj size,fun j => values (j+1)⟩,bad⟩
      cases reply with
      | error e =>
        apply Account.stop
        intro ω mem yes
        obtain ⟨_,_,eq,_⟩ := split ω mem yes
        contradiction
      | ok x =>
        apply ih (Batch.mix u v x) next tail
        intro ω mem yes
        obtain ⟨y,ws,eq,res,bad⟩ := split ω mem yes
        cases eq
        refine ⟨ws,res,fun reg => bad ⟨?_,reg⟩⟩
        have width : vs.length ≤ ws.length := Nat.le_of_eq (tail.trans res.1.symm)
        rw [List.map_fst_zip width]
        exact fun hit => good ⟨_,rfl,hit⟩

theorem weights (t : Retry.Trace p n (checked passed).q xs (Residue (checked passed)))
    (u : Residue (checked passed)) (claim : Extraction.Slot → Residue (checked passed))
    (raw : VectorWords hash (checked passed) fuel sc c (List.range 15) s)
    (valid : b.valid n Retry.L) :
    let req := Retry.Query.weights t u
    let cols := Extraction.components n u t.t claim
    Charge b.N s (fun ω => ∃ ws : List (Residue (checked passed)),
      Weights (hash ω) fuel sc c ws ∧ req.bad (cols.zip ws)) (Retry.price b n .weights) := by
  intro req cols
  let event := fun ω => ∃ ws : List (Residue (checked passed)),
    Weights (hash ω) fuel sc c ws ∧ req.bad (cols.zip ws)
  have room := Extraction.room n t.domain.size
  rw [← t.domain.length] at room
  have tree : SingleRun.Covered b (fun ω => decide (event ω)) s (Retry.price b n .weights) := by
    apply vector (cols:=cols) (Extraction.quotient n t.t) t.domain.distinct room valid.2.2 raw rfl
    intro ω _ yes
    obtain ⟨ws,⟨len,all⟩,bad⟩ := of_decide_eq_true yes
    refine ⟨ws,⟨by rw [List.length_range,len],?_⟩,bad⟩
    intro j i eq
    have h : j < 15 := by simpa using (List.getElem?_eq_some_iff.mp eq).choose
    rw [List.getElem?_range h] at eq
    exact Option.some.inj eq ▸ all j h
  have cost := Account.mixed tree
  simp only [decide_eq_true_eq] at cost
  exact ⟨_,_,b.positive,Nat.le_of_eq (Nat.mul_comm ..),cost⟩

theorem mix_charge (t : Retry.Trace p n (checked passed).q xs (Residue (checked passed)))
    (u : Residue (checked passed)) (pin : Bytes) (header : Public)
    (shift : Residue (checked passed)) (claim : Air.Row (Residue (checked passed)))
    (raw : VectorWords hash (checked passed) fuel (scope pin header shift) (row claim)
      (List.range 15) s)
    (valid : b.valid n Retry.L) :
    let cols := Extraction.components n u t.t (fun j => Extraction.column (fun _ => claim) j u)
    Charge b.N s (fun ω => ∃ ws, mix (hash ω) fuel (checked passed) pin header shift claim = .ok ws ∧
      (Retry.Query.weights t u).bad (cols.zip ws)) (Retry.price b n .weights) := by
  intro cols
  obtain ⟨num,den,pos,price,rate⟩ := weights t u
    (fun j => Extraction.column (fun _ => claim) j u) raw valid
  refine ⟨num,den,pos,price,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) rate⟩
  rintro ω _ ⟨ws,ok,hit⟩
  exact ⟨ws,NativeAddress.weights ok,hit⟩

theorem outside (t : Retry.Trace p n (checked passed).q xs (Residue (checked passed)))
    (pin : Bytes) (header : Public) (shift : Residue (checked passed))
    (width : header.size = 4*n)
    (raw : NativeRefusal.Counters hash fuel (checked passed)
      (NativeRefusal.pointMessage (checked passed) pin header shift)
      n shift (List.range' 0 128) s)
    (prime : b.N * SingleRun.divisorCap p ≤ b.prime * 2^124) (valid : b.valid n Retry.L) :
    Charge b.N s (fun ω => Hit (Retry.Query.outside t).bad
      (outsidePoint (hash ω) fuel (checked passed) pin header shift)) (Retry.price b n .outside) := by
  have pos := t.domain.size
  obtain ⟨_,_,parts,law,ok,fail⟩ := NativeRefusal.outside_law passed width (by omega) shift raw
  have large := (PrimeCheck.range (PrimeCheck.test_iff.mp passed).1).1
  have le : Retry.points n ≤ (checked passed).q-1-5*n := by
    unfold Retry.points Retry.L
    exact Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.le_of_lt large) _) _
  exact restrict parts _ ok fail (Retry.charge (request:=.outside t) prime valid
    (fun u => Nat.le_trans (Nat.mul_le_mul_right _ le) (law u)))

theorem outside_key {pin : Bytes} {header : Public} {shift : Residue M}
    (valid : (scope pin header shift).Valid) {i : Nat} (lt : i < 128) :
    let sc := scope pin header shift
    (Address.outside sc i).Valid ∧ (Address.outside sc i).key = (Address.outside sc 0).key ∧
    (Address.outside sc i).bytes = NativeRefusal.pointMessage M pin header shift ++ little 4 i :=
  ⟨⟨valid,lt⟩,rfl,rfl⟩

theorem weight_key {claim : Air.Row (Residue M)}
    (valid : sc.Valid) {i : Nat} (lt : i < 15) :
    (Address.weight sc (row claim) i).Valid ∧
    (Address.weight sc (row claim) i).key = (Address.weight sc (row claim) 0).key :=
  ⟨⟨valid,row_length _,lt⟩,rfl⟩

#print axioms fold
#print axioms weights
#print axioms mix_charge
#print axioms outside
#print axioms outside_key
#print axioms weight_key
end No.NativeCharge
