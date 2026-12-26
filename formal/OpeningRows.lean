import RetainedOpening
import WireSumcheck
import WireStream

/- One public affine partition for the masked openings. Full records
   keep every word. Compact records keep a public subset, in the same
   coordinate system. Neither representation supplies residual validity. -/
namespace No
open Record Encoding RetainedRecord WireOpening Wiring

structure Rows where
  plan : Plan
  profile : Option (Profile plan)

namespace Rows

def full (p : Plan) : Rows := ⟨p,none⟩
def retained (p : Plan) (c : Profile p) : Rows := ⟨p,some c⟩

def allow (p : Rows) := match p.profile with
  | none => fun _ => true
  | some c => c.allow

def residuals (p : Rows) := AffinePartition.residuals p.plan p.allow

def blockSize (p : Rows) (i : Nat) := match p.profile with
  | none => if i < p.plan.slots.length then p.plan.width/8 else 0
  | some c => if i ∈ idsFor p.plan c.allow then c.bytes i else 0

structure Witness (p : Rows) where
  inputs : List Nat
  words : List Nat
  ready : prepare p.plan inputs = some words
  omitted : Accept ((AffinePartition.definitions p.plan p.allow).map AffineTape.Def.gate) (values words)
  fit : Fits p.plan p.allow p.blockSize (values words)

variable {P : Plan} {c : Profile P} {p : Rows}

private theorem in_range {i : Nat} {a : Nat → Bool} (h : i ∈ idsFor P a) : i < P.slots.length :=
  (List.getElem?_eq_some_iff.mp (RetainedOpening.index_iff.mp h).1).choose

namespace Witness

def ofFixed (r : Fixed P) : Witness (full P) where
  inputs := r.inputs
  words := r.words
  ready := r.ready
  omitted := by
    change Accept ((AffinePartition.definitions P (fun _ => true)).map _) _
    rw [(AffinePartition.allow_all P).1]
    exact r.omitted
  fit := by
    intro i h
    have live : i < P.slots.length := in_range h
    change values r.words i < 256^(if i < P.slots.length then P.width/8 else 0)
    rw [if_pos live,show P.width/8 = 2*r.limbs by have := r.width; omega]
    exact WireStream.byte_bound r.toBounded live

def ofRead {ins xs b} (read : reconstructWith P c b = some (ins,xs)) :
    Witness (retained P c) where
  inputs := ins
  words := xs
  ready := (priorWith read).2.1
  omitted := (residualWith read).1
  fit := by
    intro i h
    change values xs i < 256^(if i ∈ idsFor P c.allow then c.bytes i else 0)
    change i ∈ idsFor P c.allow at h
    rw [if_pos h]
    exact (priorWith read).2.2.2.1 _ h

def block (r : Witness p) (i : Nat) : Bytes := little (p.blockSize i) (values r.words i)

theorem block_retained (r : Witness (retained P c)) (i : Nat) :
    r.block i = if i ∈ idsFor P c.allow then little (c.bytes i) (values r.words i) else [] := by
  simp only [block,blockSize,retained]
  split <;> rfl

theorem block_full (r : Witness (full P)) (i : Nat) :
    r.block i = if i < P.slots.length then little (P.width/8) (values r.words i) else [] := by
  simp only [block,blockSize,full]
  split <;> rfl

theorem block_out (r : Witness p) {i} (h : p.plan.slots.length ≤ i) : r.block i = [] := by
  have gone : p.blockSize i = 0 := by
    unfold blockSize
    split
    · exact if_neg (by omega)
    · exact if_neg (fun live => Nat.not_lt_of_ge h (in_range live))
  rw [block,gone]; rfl

theorem block_length (r : Witness p) (valid : Valid p.plan) (i : Nat) :
    (r.block i).length ≤ 64 := by
  rw [block,little_length,blockSize]
  have := valid.2.1
  split
  · split <;> omega
  · rename_i c _
    have := c.fit valid i
    split <;> omega

theorem read (r : Witness (retained P c)) (valid : Valid P) :
    reconstructWith P c (encodeFor P c.allow c.bytes (values r.words)) = some (r.inputs,r.words) := by
  apply roundtripWith valid r.ready r.omitted
  intro i hi
  have small := r.fit i hi
  simpa only [blockSize,retained,if_pos hi] using small

end Witness

variable {F : Type} [Lean.Grind.Field F] {q : Nat}

def query (cast : Nat → F) (p : Rows) := RetainedOpening.query p.plan p.allow cast
def claims (cast : Nat → F) (p : Rows) := RetainedOpening.claims p.plan p.allow cast

def direct (cast : Nat → F) (p : Rows) (n : Nat) (rs : List F) (u : F)
    (bs : Nat → Bytes) : Reply F :=
  let eval := fun j => dot (cast ∘ decode ∘ bs) (query cast p n rs u j).coeff p.plan.slots.length
  ⟨eval .x,eval .y,eval .z⟩

def weights (cast : Nat → F) (p : Rows) (n : Nat) (rs : List F) (u : F) :
    WireSumcheck.Requests F := fun a b i =>
  let coefficient := fun j => (query cast p n rs u j).coeff i
  if i < p.plan.slots.length then coefficient .x + a*coefficient .y + b*coefficient .z else 0

theorem Witness.active (r : Witness p) (e : Air.Encoding F q)
    (honest : check p.plan r.inputs = true) :
    Air.Valid ((Residual.active p.residuals).map (gather (e.cast ∘ values r.words))) := by
  have pass : Accept p.residuals (values r.words) :=
    ((AffinePartition.check_iff p.allow r.ready).mp honest).2
  let w := values r.words
  let f := fun i => w i % q
  have link : Bridge.Linked p.residuals w f q := fun _ _ _ _ => rfl
  have ok := ((Air.trace_iff e link [] (by simp)).mp (Bridge.complete pass link)).2
  have same : e.cast ∘ f = e.cast ∘ w := funext fun i => (e.eq _ _).mpr (Nat.mod_mod _ _)
  rw [same,List.append_nil] at ok
  rw [Residual.active,Wiring.layout_agrees]
  exact ok

theorem Witness.block_injective {r t : Witness p} (valid : Valid p.plan)
    (same : ∀ i < p.plan.slots.length, r.block i = t.block i) : r = t := by
  have ident (h : r.inputs = t.inputs ∧ r.words = t.words) : r = t := by
    cases r; cases t; simp_all only
  apply ident
  obtain ⟨P,_|c⟩ := p
  · have br := (prepare_iff.mp r.ready).1
    have bt := (prepare_iff.mp t.ready).1
    have words : r.words = t.words := by
      apply List.ext_getElem (br.width.trans bt.width.symm)
      intro i hi hj
      have live : i < P.slots.length := by rwa [br.width] at hi
      have eq := same i live
      change Witness (full P) at r t
      rw [block_full,block_full,if_pos live,if_pos live] at eq
      have bound (s : Witness (full P)) : values s.words i < 256^(P.width/8) := by
        have fit := (prepare_iff.mp s.ready).2.1
        have inside : i < s.words.length := by rw [(prepare_iff.mp s.ready).1.width]; exact live
        have width : 8*(P.width/8) = P.width := by
          have align : P.width%16 = 0 := valid.2.2.1
          omega
        rw [show (256:Nat) = 2^8 from rfl,← Nat.pow_mul,width]
        simpa [values,inside] using fit _ (List.getElem_mem inside)
      have pair := congrArg decode eq
      rw [roundtrip (bound r),roundtrip (bound t)] at pair
      simpa [Record.values,hi,hj] using pair
    exact ⟨inputs_unique br (words.symm ▸ bt),words⟩
  · change Witness (retained P c) at r t
    have eq : encodeFor P c.allow c.bytes (values r.words) =
        encodeFor P c.allow c.bytes (values t.words) := by
      unfold encodeFor
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro i hi
      have hit := same i (in_range hi)
      rwa [block_retained,block_retained,if_pos hi,if_pos hi] at hit
    have read := r.read valid
    rw [eq,t.read valid] at read
    exact Prod.mk.inj (Option.some.inj read.symm)

private theorem dot_eq (r : Witness p) (cast : Nat → F) (n : Nat) (rs : List F)
    (u : F) (j : Extraction.Slot) :
    let w := (query cast p n rs u j).coeff
    dot (cast ∘ decode ∘ r.block) w p.plan.slots.length =
      dot (cast ∘ values r.words) w p.plan.slots.length := by
  intro w
  suffices ∀ k ≤ p.plan.slots.length,
    dot (cast ∘ decode ∘ r.block) w k = dot (cast ∘ values r.words) w k from this _ (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro le
    rw [dot,dot,ih (by omega)]
    by_cases h : i ∈ idsFor p.plan p.allow
    · simp only [Function.comp_apply,Witness.block,roundtrip (r.fit i h)]
    have zero : w i = 0 := by
      apply AffinePartition.support
      rw [RetainedOpening.index_iff,List.getElem?_eq_getElem le] at h
      rw [List.getElem?_eq_getElem le]
      cases eq : p.plan.slots[i] with
      | none => exact .inr (by simpa [eq] using h)
      | some _ => exact .inl rfl
    rw [zero]
    grind

theorem direct_retained {ins xs b} (read : reconstructWith P c b = some (ins,xs))
    (e : Air.Encoding F q) (n : Nat) (rs : List F) (u : F) :
    direct e.cast (retained P c) n rs u (Witness.ofRead read).block =
      RetainedOpening.direct P c.allow c.bytes e.cast n rs u b := by
  obtain ⟨_,_,same,fit,_⟩ := priorWith read
  simp only [direct,dot_eq,RetainedOpening.direct,RetainedOpening.request,← same,
    RetainedOpening.query,RetainedOpening.bytes_dot e fit]
  rfl

theorem query_full (cast : Nat → F) (P : Plan) (n : Nat) (rs : List F) (u : F)
    (j : Extraction.Slot) :
    query cast (full P) n rs u j = WireOpening.query cast P n rs u j := by
  obtain ⟨defs,gates⟩ := AffinePartition.allow_all P
  simp only [query,full,allow,RetainedOpening.query,AffinePartition.request,defs,gates]
  rfl

theorem direct_full (r : Fixed P) (e : Air.Encoding F q) (n : Nat) (rs : List F) (u : F) :
    direct e.cast (full P) n rs u (Witness.ofFixed r).block =
      WireOpening.direct e.cast P n rs u r.bytes := by
  simp only [direct,dot_eq]
  simp only [query_full,WireOpening.direct,request,WireOpening.bytes_dot r.toBounded e]
  rfl

theorem replies {n} (r : Witness p) (e : Air.Encoding F q)
    {rs pad : List F} (count : rs.length = (Residual.active p.residuals).length)
    (len : (rs ++ pad).length = n) (table : F → Air.Row F)
    (rows : (rs ++ pad).map table =
      RetainedOpening.table p.plan p.allow (e.cast ∘ values r.words) n) (u : F) :
    claims e.cast p n rs u (direct e.cast p n rs u r.block) =
      Extraction.expected n (rs ++ pad) table u := by
  have ran := (AffineTape.replay_iff (AffinePartition.ordered p.plan p.allow)
    (values r.words) (values r.words)).mp ⟨fun _ _ => rfl,r.omitted⟩
  apply RetainedOpening.replies e r.ready ran r.fit (fun _ _ => rfl) count len table rows
  intro j h
  simp only [RetainedOpening.request,RetainedOpening.query,RetainedOpening.bytes_dot e r.fit,
    direct,dot_eq]
  cases j <;> first | rfl | simp at h

theorem combined {d} (p : Rows) (cast : Nat → F) (bs : Nat → Bytes)
    (fit : p.plan.slots.length ≤ 2^d) (n : Nat) (rs : List F) (u a b : F) :
    dot (cast ∘ decode ∘ bs) (weights cast p n rs u a b) (2^d) =
      WireSumcheck.combine a b (direct cast p n rs u bs) := by
  let v := cast ∘ decode ∘ bs
  let w := fun j => (query cast p n rs u j).coeff
  have eq (k) : dot v (weights cast p n rs u a b) k =
      let l := min k p.plan.slots.length
      dot v (w .x) l + a * dot v (w .y) l + b * dot v (w .z) l := by
    induction k with
    | zero => simp only [Nat.zero_min,dot]; grind
    | succ k ih =>
      rw [dot,ih]
      by_cases live : k < p.plan.slots.length
      · simp only [Nat.min_eq_left (Nat.le_of_lt live),Nat.min_eq_left live,
          weights,if_pos live,dot,w]
        grind
      · have hi : p.plan.slots.length ≤ k := by omega
        simp only [Nat.min_eq_right hi,Nat.min_eq_right (Nat.le_succ_of_le hi),weights,if_neg live]
        grind
  rw [eq]
  simp only [Nat.min_eq_right fit]
  rfl

#print axioms Witness.block_injective
#print axioms Witness.active
#print axioms direct_retained
#print axioms direct_full
#print axioms replies
#print axioms combined
end Rows
end No
