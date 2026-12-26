import GoldSelection
import GoldPlainPins
import GoldPlainStop
import GoldPlainReceipt

/- Count failures of the plain receipt writer on a single shared
   finite table. The selector manifest is fixed from the public plan.
   The table may cover additional messages and longer streams. -/
namespace No.GoldPlainAvailability
open Encoding (Bytes)
open NativeWorld (Tape pool hashes)
open NativeRaw (Support part)
open NativeProjection (select limit)
open MerklePrefix (Pin)
open GoldPlain (Source Data Draw Success Stopped)
open GoldPlainPins (value pins Good)
open GoldSelection (Scan Exhausted Repeated chosen)
open Distance (count)
open Classical
noncomputable section

variable {P : Record.Plan} (src : Source P) (d : Data P) (ns : List Pin)
  {support : Support} {horizon : Nat} (sub : GoldPlainPins.manifest src ⊆ support)

-- Hold the entire list of BLAKE3 pins fixed. No selection result
-- and no future acceptance is used to define this partition.
include sub in
private theorem available (x : Tape) :
    ∀ p ∈ pins src d ns x, Scan support horizon p
      (part (pool support horizon) (pins src d ns) (pins src d ns x)) := by
  intro p mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  have len : (value src d b x).length = 32 := (NativeWorld.xof x).size .blake _ _
  refine ⟨len,fun i _ => sub (GoldPlainPins.shake src len i),?_⟩
  intro i _
  apply (NativeRaw.start ..).part_eq
  intro y z same
  apply GoldPlainPins.stable
  funext m n
  exact same .blake m n (.inl (by simp))

include sub in
theorem exhaustion (horizon : Nat) :
    let s := pool support horizon
    (2^256)^limit * count s (fun w => Exhausted (pins src d ns w) w) ≤
      ns.length * GoldSelection.misses^limit * s.length := by
  intro s
  apply GoldCell.aggregate (pins src d ns) []
  intro x _ _
  have bound := GoldSelection.empty_scan (available src d ns (horizon:=horizon) sub x)
  rw [show (pins src d ns x).length = ns.length from List.length_map _] at bound
  apply Nat.le_trans _ bound
  exact Nat.mul_le_mul_left _ (Distance.mono fun w hw hit => (NativeRaw.member.mp hw).2 ▸ hit)

private theorem pairs (n : Nat) : (List.range n).sum = n*(n-1)/2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.sum_append_nat,List.sum_cons,List.sum_nil,Nat.add_zero,
      ih,GoldPlainPins.pairs,Nat.add_comm]

include sub in
theorem repeats (horizon : Nat) :
    let s := pool support horizon
    2^124 * count s (fun w => Good src d ns w ∧ Repeated (pins src d ns w) w) ≤
      ns.length*(ns.length-1)/2 * limit * s.length := by
  intro s
  apply GoldCell.aggregate (pins src d ns) []
  intro x _ hit
  have bound := GoldSelection.duplicates (available src d ns (horizon:=horizon) sub x) hit.1
  rw [show (pins src d ns x).length = ns.length from List.length_map _,pairs] at bound
  apply Nat.le_trans _ bound
  exact Nat.mul_le_mul_left _ (Distance.mono fun w hw bad => (NativeRaw.member.mp hw).2 ▸ bad.2)

-- A local stop records the first failed member. In particular a later
-- draw that might fail on its own does not count as a reached refusal.
def LocalStop (fuel : Nat) (w : Tape) :=
  ∃ (past : List Draw) (a : Draw) (rest : List Pin),
    ns = past.map Draw.nonce ++ a.nonce :: rest ∧
    (∀ b ∈ past, Success (hashes w) fuel src d b) ∧
    select (hashes w) (GoldPlain.pin (hashes w) src d a) = some a.sel ∧
    Stopped (hashes w) fuel src d a

private theorem members (fuel : Nat) (w : Tape) (scanned : ¬Exhausted (pins src d ns w) w) :
    LocalStop src d ns fuel w ∨
      ∃ ds : List Draw, ds.map Draw.nonce = ns ∧
        (pins src d ns w).filterMap (chosen w) = ds.map Draw.q ∧
        ∀ a ∈ ds, Success (hashes w) fuel src d a := by
  induction ns with
  | nil => exact .inr ⟨[],rfl,rfl,by simp⟩
  | cons b bs ih =>
    cases hit : select (hashes w) (value src d b w) with
    | none => exact False.elim (scanned ⟨_,List.mem_cons_self,hit⟩)
    | some sel =>
      let a : Draw := ⟨b,sel⟩
      rcases GoldPlain.success_or_stop (hashes w) fuel src d a (NativeWorld.xof _) hit with yes | stop
      · have live : ¬Exhausted (pins src d bs w) w := by
          rintro ⟨p,mem,fail⟩
          exact scanned ⟨p,List.mem_cons_of_mem _ mem,fail⟩
        rcases ih live with ⟨past,f,rest,order,good,found,bad⟩ | ⟨ds,order,moduli,good⟩
        · left
          refine ⟨a::past,f,rest,?_,List.forall_mem_cons.mpr ⟨yes,good⟩,found,bad⟩
          rw [order]
          rfl
        · right
          refine ⟨a::ds,?_,?_,List.forall_mem_cons.mpr ⟨yes,good⟩⟩
          · rw [List.map_cons,order]
          · have same : chosen w (value src d b w) = some a.q := by
              rw [chosen,hit]; rfl
            change (value src d b w :: pins src d bs w).filterMap _ = _
            rw [List.filterMap_cons,same,moduli]
            rfl
      · exact .inl ⟨[],a,bs,rfl,by simp,hit,stop⟩

open GoldPlainReceipt (Input parse receipt)
variable {i : Input} {plan values : String} {tape : Bytes}
    (read : parse plan values tape = some i) (fuel : Nat)

def Issued (plan values : String) (tape : Bytes) (fuel : Nat) (w : Tape) :=
  ∃ bytes, receipt (hashes w) fuel plan values tape = some bytes ∧
    GoldCRTReader.verify (hashes w) fuel .plain plan bytes = true

-- The writer receives the checked assignment and ordered nonce list
-- directly. Parsing is needed only to relate it to a text receipt.
def Written (xs : List Nat) (fuel : Nat) (w : Tape) :=
  ∃ bytes, GoldPlainWriter.file (hashes w) fuel src xs ns = some bytes ∧
    GoldCRTReader.verify (hashes w) fuel .plain src.text bytes = true

include read in
theorem issued_iff (w : Tape) :
    Issued plan values tape fuel w ↔ Written i.src i.ns i.xs fuel w := by
  have text := (GoldPlainReceipt.parse_iff.mp read).1
  simp only [Issued,receipt,read,Option.bind_eq_bind,Option.bind_some,Written,text]

theorem explain_writer {xs : List Nat} (size : ns.length = GoldTrial.cap P + 1)
    (expanded : Compare.expand P xs = some d.x.record.inputs)
    (packed : d.bytes = GoldOpening.pack P d.x.record.words []) (w : Tape) :
    let ps := pins src d ns w
    Written src ns xs fuel w ∨ LocalStop src d ns fuel w ∨
      Exhausted ps w ∨ Repeated ps w := by
  intro ps
  by_cases fail : Exhausted ps w
  · exact .inr (.inr (.inl fail))
  rcases members src d ns fuel w fail with stop | ⟨ds,order,fields,good⟩
  · exact .inr (.inl stop)
  by_cases again : Repeated ps w
  · exact .inr (.inr (.inr again))
  have distinct : GoldPlain.Distinct P ds := by
    intro _
    rw [← fields]
    exact Classical.byContradiction again
  have amount : ds.length = GoldTrial.cap P + 1 := by rw [← size,← order,List.length_map]
  obtain ⟨bytes,done,_,_,_,_,accepted,_⟩ :=
    GoldPlainWriter.file_of (hashes w) fuel src xs (NativeWorld.xof w)
      expanded packed ds amount distinct good
  rw [order] at done
  exact .inl ⟨bytes,done,accepted⟩

include read in
theorem explain (d : Data i.plan)
    (expanded : Compare.expand i.plan i.xs = some d.x.record.inputs)
    (packed : d.bytes = GoldOpening.pack i.plan d.x.record.words []) (w : Tape) :
    let ps := pins i.src d i.ns w
    Issued plan values tape fuel w ∨ LocalStop i.src d i.ns fuel w ∨
      Exhausted ps w ∨ Repeated ps w := by
  dsimp only
  rw [issued_iff read fuel]
  exact explain_writer i.src d i.ns fuel (GoldPlainReceipt.parse_iff.mp read).2.2.1
    expanded packed w

private theorem divide {n k d : Nat} (pos : 0 < d) (le : d*n ≤ k) : n ≤ k / d :=
  (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact le)

private theorem refused {A B : Type} {xs : List A} {a : A} {f : A → Option B}
    (mem : a ∈ xs) (bad : f a = none) : xs.mapM f = none := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp mem with rfl | hit
    · rw [bad]; rfl
    · rw [ih hit]; cases f x <;> rfl

include read in
theorem stopped (d : Data i.plan)
    (expanded : Compare.expand i.plan i.xs = some d.x.record.inputs)
    (packed : d.bytes = GoldOpening.pack i.plan d.x.record.words []) {w : Tape}
    (stop : LocalStop i.src d i.ns fuel w) :
    receipt (hashes w) fuel plan values tape = none := by
  obtain ⟨past,a,rest,order,_,picked,fail⟩ := stop
  obtain ⟨prior,prepared,valid⟩ := GoldPlainPrior.prepare_eq (hashes w) i.src expanded packed
  have mem : a.nonce ∈ i.ns := by rw [order]; exact List.mem_append_right _ List.mem_cons_self
  have failed := refused mem ((GoldPlain.member_none_iff valid (NativeWorld.xof w) picked).mpr fail)
  have amount := (GoldPlainReceipt.parse_iff.mp read).2.2.1
  simp only [receipt,read,GoldPlainWriter.file,guard,if_pos amount,Option.bind_eq_bind,
    Option.bind_some,prepared,failed]
  rfl

private theorem costs {s : List Tape} {issued stop miss dup good : Tape → Prop}
    (cover : ∀ x, issued x ∨ stop x ∨ miss x ∨ dup x) :
    count s (fun w => ¬issued w) ≤ count s stop + count s miss + count s (fun x => ¬good x) +
      count s (fun x => good x ∧ dup x) := by
  have one := Distance.union (P:=stop) (Q:=miss) s
  have two := Distance.union (P:=fun x => stop x ∨ miss x) (Q:=fun x => ¬good x) s
  have three := Distance.union (P:=fun x => (stop x ∨ miss x) ∨ ¬good x)
    (Q:=fun x => good x ∧ dup x) s
  apply Nat.le_trans _ (Nat.le_trans three
    (Nat.add_le_add_right (Nat.le_trans two (Nat.add_le_add_right one _)) _))
  apply Distance.mono
  intro x _ bad
  have := cover x
  grind

-- Keep each independent source of loss visible. The first term is
-- exactly the count of reached post-selection stops on the same tapes.
-- The next three terms account for a 100000-slot miss, colliding pins
-- and repeated moduli at distinct pins. No term conditions on issuance.
include read in
theorem availability (valid : Record.check i.plan i.xs = true) (distinct : i.ns.Nodup) :
    ∃ d : Data i.plan, Compare.expand i.plan i.xs = some d.x.record.inputs ∧
      d.bytes = GoldOpening.pack i.plan d.x.record.words [] ∧
      ∀ {support : Support}, GoldPlainPins.manifest i.src ⊆ support → ∀ horizon,
      let s := pool support horizon
      let r := i.ns.length
      let pairs := r*(r-1)/2
      count s (fun w => ¬Issued plan values tape fuel w) ≤
        count s (LocalStop i.src d i.ns fuel) +
        r * GoldSelection.misses^limit * s.length / (2^256)^limit +
        pairs * s.length / 2^256 + pairs * limit * s.length / 2^124 := by
  obtain ⟨d,expanded,packed⟩ := GoldPlain.prepare i.src i.xs valid
  refine ⟨d,expanded,packed,?_⟩
  intro support sub horizon s r ps
  have miss := exhaustion i.src d i.ns sub horizon
  have same := GoldPlainPins.bound i.src d i.ns (support:=support) (horizon:=horizon) distinct
    (fun x _ b _ => sub (GoldPlainPins.included i.src d b x))
  have again := repeats i.src d i.ns sub horizon
  have cover (w) := explain read fuel d expanded packed w
  apply Nat.le_trans (costs (good:=Good i.src d i.ns) cover)
  exact Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_left (divide (Nat.pow_pos (by decide)) miss) _)
      (divide (by decide) same)) (divide (by decide) again)

#print axioms exhaustion
#print axioms repeats
#print axioms issued_iff
#print axioms explain_writer
#print axioms explain
#print axioms stopped
#print axioms availability
end
end No.GoldPlainAvailability
