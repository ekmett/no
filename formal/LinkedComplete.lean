import NativeRetry
import CausalFri

/- Honest linked verification at a selected field. Fix the prepared
   integer record, interpolate the chosen rows, commit that table, then
   obtain the outside point and weights before constructing the FRI
   strategy and its first scalar commitment. -/
namespace No.LinkedComplete
open NativeProjection PrimeField Encoding
open ResidualSweep (Mode)
open PreparedProjection (Input)
open WireOpening (Bounded)
open ForwardSweep (active)

variable {p : Record.Plan} {s : Selection} {m : Mode} {r : Bounded p}

abbrev Field (s : Selection) := Residue s.field

def used (m : Mode) (p : Record.Plan) := (active m p).length

def rounds (k : Nat) := depth k + 2

def generator (s : Selection) (k : Nat) := radix s.passed (rounds k)

private theorem dimensions (k : Nat) (cap : size k ≤ 2^15) :
    size k = 2*2^(depth k) ∧ rounds k ≤ 127 ∧
    2^(rounds k) = 2*size k ∧ (4*size k).log2-1 = rounds k := by
  have power : (size k).isPowerOfTwo := by
    unfold size
    rcases Nat.le_total 2 k.nextPowerOfTwo with h|h
    · rw [Nat.max_eq_right h]; exact Nat.isPowerOfTwo_nextPowerOfTwo _
    · rw [Nat.max_eq_left h]; exact ⟨1,rfl⟩
  have lo : 2 ≤ size k := Nat.le_max_left _ _
  have hi : (size k).log2 < 16 := by
    apply Nat.lt_of_not_ge
    intro bad
    have := (Nat.le_log2 (by omega : size k ≠ 0)).mp bad
    omega
  have eq : size k = 2*2^(depth k) := by
    obtain ⟨j,pow⟩ := power
    cases j with
    | zero => simp at pow; omega
    | succ j => rw [depth,pow,Nat.log2_two_pow,Nat.succ_sub_one,Nat.pow_succ']
  refine ⟨eq,by unfold rounds depth; omega,?_,?_⟩
  · unfold rounds
    rw [Nat.pow_succ,Nat.pow_succ]; omega
  · rw [show 4*size k = 2^(depth k+3) by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]; omega,
      Nat.log2_two_pow]
    rfl

private theorem radix_four (s : Selection) (k : Nat) (small : rounds k ≤ 127) :
    (generator s k)^4 = radix s.passed (depth k) := by
  rw [generator,radix,radix,Coset.power_power,
    show 2^(127-rounds k)*4 = 2^(127-depth k) by
      rw [show 4 = 2^2 from rfl,← Nat.pow_add,show 127-rounds k + 2 = 127-depth k by
        unfold rounds at *; omega]]

def resident (s : Selection) (m : Mode) (r : Bounded p) :=
  (PreparedProjection.pack m p (encoding s.field).cast r.bytes).read

-- All retained gates satisfy their field checks by reduction of the
-- integer equations. Residual mode keeps the same word addresses.
theorem valid_rows (s : Selection) (m : Mode) (ok : Record.check p r.inputs = true) :
    Air.Valid (resident s m r ++
      List.replicate (size (used m p)-used m p) (Air.idle 0 0 0)) := by
  let e := encoding s.field
  let v := Record.values r.words
  let f := fun i => v i % s.field.q
  have checked : Accept (ForwardSweep.chosen m p) v := by
    cases m with
    | expanded =>
      obtain ⟨_,b,_,all⟩ := Record.check_iff.mp ok
      rw [b.unique (Record.prepare_iff.mp r.ready).1] at all
      exact all
    | residual => exact ((Residual.check_iff .affine r.ready).mp ok).2
  have link : Bridge.Linked (ForwardSweep.chosen m p) v f s.field.q := fun _ _ _ _ => rfl
  have same : e.cast ∘ f = e.cast ∘ v := funext fun _ => (e.eq _ _).mpr (Nat.mod_mod _ _)
  rw [resident,PreparedProjection.readback,active,Wiring.layout_agrees]
  have valid := ((Air.trace_iff e link
    (List.replicate (size (used m p)-used m p) (Air.idle 0 0 0)) (by
      intro row hit
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hit
      exact ⟨rfl,rfl⟩)).mp (Bridge.complete checked link)).2
  rw [same] at valid
  exact valid

-- One common table serves every outside point. Pad inactive selector
-- rows with zero, including the wholly affine residual case.
structure Trace (s : Selection) (m : Mode) (r : Bounded p)
    (a : Field s → Air.Row (Field s)) : Prop where
  degree : Air.TraceDegree a (size (used m p))
  order : (roots s (used m p)).map a =
    resident s m r ++ List.replicate (size (used m p)-used m p) (Air.idle 0 0 0)
  valid : Air.Valid ((roots s (used m p)).map a)
  replies : ∀ u : Field s, u^(size (used m p)) ≠ 1 →
    ForwardSweep.evaluate (resident s m r) (size (used m p)) u
      ((roots s (used m p)).take (used m p)) = some (HonestFri.claims a u)

theorem trace (s : Selection) (ok : Record.check p r.inputs = true)
    (fits : used m p ≤ size (used m p)) (cap : size (used m p) ≤ 2^15) :
    ∃ a, Trace s m r a := by
  let k := used m p
  let n := size k
  let rs := roots s k
  let rows := resident s m r
  have cert : Extraction.Roots n rs := by
    obtain ⟨sizeEq,bound,_⟩ := dimensions k cap
    change Extraction.Roots (size k) (Coset.points (size k) (radix s.passed (depth k)) 1)
    rw [sizeEq]
    exact Coset.trace_roots (checked_odd s.passed)
      (checked_radix s.passed (by unfold rounds at bound; omega))
  have count : rows.length = k := by
    simp [rows,resident,PreparedProjection.readback,k,used]
  have len := cert.length
  have take : (rs.take k).length = rows.length := by rw [List.length_take,len,count,Nat.min_eq_left fits]
  have drop : (rs.drop k).length = n-k := by rw [List.length_drop,len]
  have splitRoots : Extraction.Roots n (rs.take k ++ rs.drop k) := by
    rwa [List.take_append_drop]
  obtain ⟨w,order⟩ := ForwardSweep.prescribe
    (rows := rows ++ List.replicate (rs.drop k).length (Air.idle 0 0 0))
    splitRoots.distinct (by simp only [List.length_append,List.length_replicate,take])
  let cols := fun j => Opening.interpolate n (Extraction.column w j) rs
  let a := Extraction.gather cols
  have coord (j) : Extraction.column a j = cols j := by cases j <;> rfl
  have interp : rs.map a = rs.map w := by
    apply List.map_congr_left
    intro x hx
    apply Extraction.ext
    intro j
    rw [coord]
    exact (Opening.hits _ cert.invertible cert.distinct cert.roots x (cert.roots _ hx)).1 hx
  have actual : rs.map a = rows ++ List.replicate (n-k) (Air.idle 0 0 0) := by
    rw [List.take_append_drop,drop] at order
    exact interp.trans order
  refine ⟨a,?_,actual,actual.symm ▸ valid_rows s m ok,?_⟩
  · exact ⟨Opening.degree n (Extraction.column w .x) rs,
      Opening.degree n (Extraction.column w .y) rs,
      Opening.degree n (Extraction.column w .z) rs,
      Opening.degree n (Extraction.column w .add) rs,
      Opening.degree n (Extraction.column w .mul) rs⟩
  · intro u away
    obtain ⟨eval,eq⟩ := ForwardSweep.evaluate_eq take splitRoots away w order
    rw [List.take_append_drop] at eval eq
    refine eval.trans (congrArg some (funext fun j => ?_))
    rw [HonestFri.claims,coord]
    exact eq j

def input (r : Bounded p) (compact : Bool) : Input :=
  if compact then .compact (Boundary.pack p r.words) else .full r.inputs

private theorem permitted (m : Mode) (compact : Bool) (ok : Record.check p r.inputs = true) :
    (input r compact).Valid m r := by
  cases compact with
  | false => exact ⟨rfl,(r.fixed ok).comparisons,fun _ => (r.fixed ok).omitted⟩
  | true => exact ⟨Boundary.roundtrip r.ready ok,ok⟩

variable {hash : NativeFri.Suite} {fuel : Nat} {source opening text : String}
    {compact : Bool} {bytes : Bytes} {a : Field s → Air.Row (Field s)}

def pin (hash : NativeFri.Suite) (r : Bounded p) := hash.b3 r.bytes 32

-- This guard concerns the original plan. The residual table can still
-- have no active rows, in which case both padded rows are idle.
theorem unsupported {nonce integer : Bytes}
    (parsed : TextRecord.decodePlan source = some p)
    (empty : (active .expanded p).isEmpty = true) :
    verify hash fuel source opening nonce integer m text bytes = false := by
  cases read : parseInput opening with
  | none => simp [verify,run,parsed,read]
  | some input =>
    by_cases len : (digest hash source).length = 32 ∧ nonce.length = 32 ∧ integer.length = 32
    · simp [verify,run,parsed,read,len,guard,PreparedProjection.preimage,empty]
    · simp [verify,run,parsed,read,guard,len]

private theorem verified
    (parsed : TextRecord.decodePlan source = some p)
    (spelling : parseInput opening = some (input r compact))
    (digestEq : r.planHash = digest hash source)
    (activePlan : (active .expanded p).isEmpty = false)
    (ok : Record.check p r.inputs = true)
    (pinnedSize : (pin hash r).length = 32)
    (selected : select hash (pin hash r) = some s)
    {t : NativeFri.Transcript s.field}
    (read : NativeFri.readChecked hash fuel s.passed (pin hash r) text bytes = some t)
    (layout : Layout m (used m p) t.header)
    (away : t.outside ^ size (used m p) ≠ 1)
    (honest : Trace s m r a) (claim : t.claim = a t.outside) :
    verify hash fuel source opening r.nonce (pin hash r) m text bytes = true := by
  have hd : (digest hash source).length = 32 := digestEq ▸ r.hashSize
  have prep : PreparedProjection.preimage m p (digest hash source) r.nonce
      (pinned hash (pin hash r)) (input r compact) = some r.bytes :=
    (PreparedProjection.preimage_iff parsed hd r.nonceSize).mpr
      ⟨activePlan,r,digestEq,rfl,permitted m compact ok,decide_eq_true rfl,rfl⟩
  have linked : link s m p r.bytes t = true := by
    simp only [link,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨layout,away⟩,?_⟩
    have eval := honest.replies t.outside away
    unfold resident used at eval
    rw [eval]
    apply List.all_eq_true.mpr
    intro j _
    apply decide_eq_true
    rw [NativeFri.Transcript.claimAt,claim,HonestFri.claims]
    cases j <;> rfl
  simp [verify,run,parsed,spelling,hd,r.nonceSize,pinnedSize,prep,selected,read,linked,guard]

private theorem mix_length {A : Type} {xs : List Nat} {ys : List A}
    (f : Nat → Except NativeFri.Error A) (ok : xs.mapM f = .ok ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases eq : f x with
    | error => rw [eq] at ok; contradiction
    | ok a =>
      rw [eq] at ok
      change (xs.mapM f >>= _) = .ok ys at ok
      cases rest : xs.mapM f with
      | error => rw [rest] at ok; contradiction
      | ok tail =>
        rw [rest] at ok
        cases ok
        rw [List.length_cons,List.length_cons,ih rest]

private theorem shifted {k : Nat} {z : Field s} (cap : size k ≤ 2^15)
    (ok : NativeFri.cosetShift s.field (4*size k) = some z) :
    z ≠ 0 ∧ z^(4*size k) ≠ 1 := by
  obtain ⟨i,hit,good⟩ := List.exists_of_findSome?_eq_some ok
  obtain ⟨j,lt,rfl⟩ := List.mem_range'.mp hit
  dsimp only at good
  split at good
  · contradiction
  obtain rfl := Option.some.inj good
  refine ⟨?_,by assumption⟩
  have lo : 2^253 < s.field.q := (PrimeCheck.range (PrimeCheck.test_iff.mp s.passed).1).1
  intro zero
  have eq := congrArg (val s.field) zero
  rw [val_cast,Nat.mod_eq_of_lt (by omega)] at eq
  change 2 + 1*j = 0 at eq
  omega

-- The leaf and node hashes only use the domain size, field and row
-- encoding. Residual wrapping additionally uses the count and pin.
-- Neither operation reads either of the two public digests.
def blank (m : Mode) (k : Nat) : NativeFri.Public := ⟨tag m k,4*size k,[],[]⟩

def hashes (hash : NativeFri.Suite) (s : Selection) (m : Mode) (r : Bounded p) :=
  CausalFri.hashes hash s.field (pin hash r) (blank m (used m p))

def tableHeader (hash : NativeFri.Suite) (m : Mode) (r : Bounded p)
    (z : Field s) (a : Field s → Air.Row (Field s)) : NativeFri.Public :=
  let k := used m p
  let h := hashes hash s m r
  let raw := HonestFri.root h.trace (HonestFri.atIndex (generator s k) z a) (rounds k+1)
  { blank m k with table := h.wrap raw }

def header (hash : NativeFri.Suite) (m : Mode) (r : Bounded p)
    (z : Field s) (a : Field s → Air.Row (Field s)) (v : Field s → Field s) : NativeFri.Public :=
  let k := used m p
  let h := hashes hash s m r
  let n := rounds k+1
  { tableHeader hash m r z a with
    initial := HonestFri.root (h.scalar n) (HonestFri.atIndex (generator s k) z v) n }

-- The header used for the outside and mixing queries has no initial
-- scalar root yet. Only the statement parser sees the finished header.
def Produces (hash : NativeFri.Suite) (fuel : Nat) (source opening : String)
    (m : Mode) (r : Bounded p) (s : Selection) (a : Field s → Air.Row (Field s)) :=
  let k := used m p
  let n := size k
  let g := generator s k
  let integer := pin hash r
  let h := hashes hash s m r
  ∀ z : Field s, NativeFri.cosetShift s.field (4*n) = some z →
    let before := tableHeader hash m r z a
    ∀ (u : Field s) (weights : List (Field s)),
      NativeFri.outsidePoint hash fuel s.field integer before z = .ok u →
      NativeFri.mix hash fuel s.field integer before z (a u) = .ok weights →
      ∃ v, (∀ x ∈ CausalFri.extension n g z,
          v x = Batch.sum (Extraction.quotient n a) (CausalFri.terms n u a weights) x) ∧
        ∃ plan : CausalFri.Strategy (Field s) (rounds k) v,
          ∀ (text : String) (t : Sampling.Transcript (Field s)) (final : Bytes),
            NativeFri.parse text = some (header hash m r z a v) →
            CausalFri.play hash fuel h g z (NativeFri.start s.field integer before z (a u))
              plan = .ok (t,final) →
            (hash.b3 (final ++ CausalFri.emit s.field (HonestFri.terminal t)) (512*4)).length = 512*4 →
            ∃ draws : List CheckedPaths.Word32, draws.length = 512 ∧
              BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
                (hash.b3 (final ++ CausalFri.emit s.field (HonestFri.terminal t)) (512*4)) =
                  some draws ∧
              let ids := CheckedPaths.picked (rounds k) draws
              let proof := HonestFri.write (CausalFri.emit s.field) h ids g z u a t
              verify hash fuel source opening r.nonce integer m text proof = true

theorem complete
    (parsed : TextRecord.decodePlan source = some p)
    (spelling : parseInput opening = some (input r compact))
    (digestEq : r.planHash = digest hash source)
    (activePlan : (active .expanded p).isEmpty = false)
    (ok : Record.check p r.inputs = true)
    (fits : used m p ≤ size (used m p)) (cap : size (used m p) ≤ 2^15)
    (width : ∀ msg, (hash.b3 msg 32).length = 32)
    (selected : select hash (pin hash r) = some s) :
    ∃ a, Trace s m r a ∧ Produces hash fuel source opening m r s a := by
  obtain ⟨a,honest⟩ := trace s ok fits cap
  refine ⟨a,honest,?_⟩
  let k := used m p
  let g := generator s k
  let n := size k
  obtain ⟨shape,small,rate,log⟩ := dimensions k cap
  have cert : g^(2*n) = -1 := by
    rw [show 2*n = 2^(rounds k) from rate.symm]
    exact checked_radix s.passed small
  have valid : Air.Valid ((Coset.points n (g^4) 1).map a) := by
    rw [show g^4 = radix s.passed (depth k) from radix_four s k small]
    exact honest.valid
  intro z shift before u weights outside mix
  obtain ⟨nz,disjoint⟩ := shifted cap shift
  obtain ⟨_,away,other⟩ := NativeRetry.eligible outside
  change u^(4*n/4) ≠ 1 at away
  rw [show 4*n/4 = n by omega] at away
  have separate : ∀ x ∈ CausalFri.extension n g z, x ≠ u := by
    intro x hx eq
    subst x
    rw [CausalFri.extension,← Coset.opposite z cert] at hx
    have power := Coset.constant_power z cert u hx
    rw [show 2*(2*n) = 4*n by omega] at power
    exact other power
  have count : weights.length = 15 := by
    unfold NativeFri.mix at mix
    exact mix_length _ mix
  obtain ⟨v,blend,plan,run⟩ := CausalFri.complete (tested := s.passed) shape cert nz disjoint
    honest.degree valid separate count rate
  refine ⟨v,blend,plan,?_⟩
  intro text t final decoded ran stream
  let head := header hash m r z a v
  have layout : Layout m k head := ⟨rfl,rfl,fits,by unfold rounds at small; omega,shape⟩
  have quarter : n = head.size/4 := by change n = 4*n/4; omega
  have len : (pin hash r).length = 32 := width _
  obtain ⟨draws,num,words,read⟩ := run hash fuel (pin hash r) text head t final len decoded
    quarter log.symm rfl shift ⟨rfl,rfl⟩ outside mix ran width stream
  refine ⟨draws,num,words,?_⟩
  exact verified parsed spelling digestEq activePlan ok len selected read layout away honest rfl

#print axioms valid_rows
#print axioms trace
#print axioms unsupported
#print axioms complete
end No.LinkedComplete
