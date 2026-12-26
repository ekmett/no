import FriSize
import DecimalText
/- Render the two native FRI statement forms, prove literal colon
   splitting and field decoding, and discharge the finite shift search. -/

namespace No.NativeHeader
open Encoding NativeFri NativeProjection LinkedComplete PrimeField

private abbrev width := String.utf8ByteSize.go
private def pos (xs : List Char) : String.Pos := ⟨width xs⟩

private theorem append (xs ys : List Char) : width (xs ++ ys) = width xs + width ys := by
  induction xs with
  | nil => simp [width,String.utf8ByteSize.go]
  | cons c cs ih =>
    unfold width at *
    rw [List.cons_append,String.utf8ByteSize.go,String.utf8ByteSize.go,ih]
    omega

private theorem head (c : Char) (cs : List Char) : width (c::cs) = c.utf8Size + width cs := by
  rw [width,String.utf8ByteSize.go]
  omega

private theorem step (xs : List Char) (c : Char) : pos (xs ++ [c]) = pos xs + c := by
  simp [pos,append,head,String.Pos.addChar_eq,show width [] = 0 from rfl]

private theorem skip {xs ys : List Char} {i j : String.Pos}
    (eq : j.byteIdx = i.byteIdx + width xs) (stop : String.Pos) :
    String.extract.go₁ (xs ++ ys) i j stop = String.extract.go₂ ys j stop ∧
    String.utf8GetAux (xs ++ ys) i j = String.utf8GetAux ys j j := by
  induction xs generalizing i with
  | nil =>
    have same : i = j := String.Pos.ext eq.symm
    subst i
    cases ys <;> simp [String.extract.go₁,String.extract.go₂]
  | cons c cs ih =>
    rw [head] at eq
    have := c.utf8Size_pos
    have ne : i ≠ j := by intro e; subst i; omega
    rw [List.cons_append,String.extract.go₁,String.utf8GetAux,if_neg ne,if_neg ne]
    apply ih
    rw [String.Pos.addChar_eq]
    simp only
    omega

private theorem collect {xs ys : List Char} {i j : String.Pos}
    (eq : j.byteIdx = i.byteIdx + width xs) :
    String.extract.go₂ (xs ++ ys) i j = xs := by
  induction xs generalizing i with
  | nil =>
    have same : i = j := String.Pos.ext eq.symm
    subst i
    cases ys <;> simp [String.extract.go₂]
  | cons c cs ih =>
    rw [head] at eq
    have := c.utf8Size_pos
    have ne : i ≠ j := by intro e; subst i; omega
    rw [List.cons_append,String.extract.go₂,if_neg ne]
    congr 1
    apply ih
    rw [String.Pos.addChar_eq]
    simp only
    omega

private theorem extract (pre xs rest : List Char) :
    (String.mk (pre ++ (xs ++ rest))).extract (pos pre) (pos (pre ++ xs)) = String.mk xs := by
  rw [String.extract]
  split
  · rename_i short
    simp only [pos,append] at short
    cases xs with
    | nil => rfl
    | cons x xs => rw [head] at short; have := x.utf8Size_pos; omega
  · rw [(skip (xs := pre) (by simp [pos]) _).1,collect (by simp [pos,append])]

private theorem reads (pre : List Char) (x : Char) (xs : List Char) :
    let s := String.mk (pre ++ x::xs)
    s.atEnd (pos pre) = false ∧ s.get (pos pre) = x ∧
      s.next (pos pre) = pos (pre ++ [x]) := by
  have eq : (String.mk (pre ++ x::xs)).get (pos pre) = x := by
    change String.utf8GetAux _ 0 _ = _
    rw [(skip (xs := pre) (by simp [pos]) 0).2,String.utf8GetAux,if_pos rfl]
  refine ⟨?_,eq,by simp only [String.next,eq,step]⟩
  simp only [String.atEnd,String.utf8ByteSize,pos,decide_eq_false_iff_not]
  change ¬width (pre ++ x::xs) ≤ width pre
  rw [append,head]
  have := x.utf8Size_pos
  omega

private theorem scan (s : String) (pre xs rest : List Char) (b : String.Pos) (acc : List String)
    (eq : s = String.mk (pre ++ (xs ++ rest))) (clean : ':' ∉ xs) :
    s.splitOnAux ":" b (pos pre) 0 acc =
      s.splitOnAux ":" b (pos (pre ++ xs)) 0 acc := by
  induction xs generalizing pre with
  | nil => simp
  | cons x xs ih =>
    have ne : ':' ≠ x := fun eq => clean (List.mem_cons.mpr (.inl eq))
    have ok : ':' ∉ xs := fun mem => clean (List.mem_cons_of_mem _ mem)
    obtain ⟨more,get,next⟩ := reads pre x (xs ++ rest)
    subst s
    rw [List.cons_append,String.splitOnAux,more,if_neg (by decide),get,
      show ":".get 0 = ':' from rfl,if_neg (by simpa using Ne.symm ne),
      show pos pre - 0 = pos pre from rfl,next]
    simpa using ih (pre ++ [x]) (by simp) ok

private def join : List String → List Char
  | [] => []
  | [x] => x.data
  | x::y::xs => x.data ++ ':' :: join (y::xs)

private theorem split_aux (x : String) (xs : List String) (pre : List Char) (acc : List String)
    (clean : ∀ y ∈ x::xs, ':' ∉ y.data) :
    (String.mk (pre ++ join (x::xs))).splitOnAux ":" (pos pre) (pos pre) 0 acc =
      acc.reverse ++ x::xs := by
  induction xs generalizing x pre acc with
  | nil =>
    rw [join]
    have skip := scan (String.mk (pre ++ x.data)) pre x.data [] (pos pre) acc (by simp)
      (clean x (by simp))
    rw [skip,String.splitOnAux,if_pos (show (String.mk (pre ++ x.data)).atEnd (pos (pre ++ x.data)) = true from decide_eq_true
      (Nat.le_refl _))]
    have last := extract pre x.data []
    simp only [List.append_nil] at last
    rw [last,List.reverse_cons]
  | cons y ys ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp clean
    rw [join,scan _ pre x.data (':'::join (y::ys)) (pos pre) acc rfl here]
    obtain ⟨more,get,next⟩ := reads (pre ++ x.data) ':' (join (y::ys))
    rw [← List.append_assoc,String.splitOnAux,more,if_neg (by decide),get,
      if_pos (by decide : (':' == ":".get 0) = true),next,if_pos (by decide : ":".atEnd (":".next 0) = true)]
    have back : pos (pre ++ x.data ++ [':']) - ":".next 0 = pos (pre ++ x.data) := by
      rw [step,String.Pos.addChar_eq,String.Pos.sub_eq]
      exact String.Pos.ext (Nat.add_sub_cancel _ 1)
    rw [back,List.append_assoc,extract]
    simpa [List.append_assoc] using ih y (pre ++ x.data ++ [':']) (x::acc) tail

private theorem split_join {xs : List String} (ne : xs ≠ [])
    (clean : ∀ x ∈ xs, ':' ∉ x.data) : (String.mk (join xs)).splitOn ":" = xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [String.splitOn,if_neg (by decide)]
    exact split_aux x xs [] [] clean

def render (h : Public) := String.mk (join (tokens h))

-- The plain Goldilocks reader uses String.intercalate on five tokens.
theorem intercalate (size : Nat) (table initial : Bytes) :
    let h : Public := ⟨none,size,table,initial⟩
    String.intercalate ":" (tokens h) = render h := by
  have five (a b c d e : String) :
      String.intercalate ":" [a,b,c,d,e] = String.mk (join [a,b,c,d,e]) := by
    change a ++ ":" ++ b ++ ":" ++ c ++ ":" ++ d ++ ":" ++ e = _
    apply String.ext
    simp [join]
  exact five _ _ _ _ _

theorem parse_render {h : Public}
    (size : 8 ≤ h.size ∧ h.size ≤ 2^17 ∧ 2^h.size.log2 = h.size)
    (count : ∀ n, h.active = some n → n ≤ h.size/4 ∧ max 2 n.nextPowerOfTwo = h.size/4)
    (table : h.table.length = 32) (initial : h.initial.length = 32) :
    parse (render h) = some h := by
  have ne : tokens h ≠ [] := by unfold tokens; split <;> simp
  have split := split_join ne (clean_tokens h (fun n => (DecimalText.punctuation n).1 ':' rfl))
  refine parse_tokens split (fun n small => ⟨?_,DecimalText.read_nat n⟩) size count table initial
  exact (DecimalText.length_iff n 6).mpr ⟨by decide,by omega⟩

-- The search visits d+1 distinct residues. If it failed, X^d-1
-- would also have to vanish at zero.
theorem shift_exists (s : Selection) {d : Nat} (pos : 0 < d) (cap : d ≤ 2^17) :
    ∃ z, cosetShift s.field d = some z := by
  cases eq : cosetShift s.field d with
  | some z => exact ⟨z,rfl⟩
  | none =>
    have lo : 2^253 < s.field.q :=
      (PrimeCheck.range (PrimeCheck.test_iff.mp s.passed).1).1
    let xs := List.range' 2 (d+1)
    let cast := (encoding s.field).cast
    have small (i) (hi : i ∈ xs) : i < s.field.q := by
      obtain ⟨j,lt,rfl⟩ := List.mem_range'.mp hi
      omega
    have distinct : (xs.map cast).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.nodup_range' 1)
      intro i j hi hj ne same
      have equal := ((encoding s.field).eq i j).mp same
      rw [Nat.mod_eq_of_lt (small _ hi),Nat.mod_eq_of_lt (small _ hj)] at equal
      exact ne equal
    have all : ∀ x ∈ xs.map cast, x^d-1 = 0 := by
      intro x hx
      obtain ⟨i,hit,rfl⟩ := List.mem_map.mp hx
      have failed := List.findSome?_eq_none_iff.mp eq i hit
      dsimp only at failed
      split at failed
      · rename_i power
        rw [show (cast i)^d = 1 from power]
        grind
      · contradiction
    have zero := ((Polynomial.power d).sub (Polynomial.const d (1 : Field s))).zeros
      _ distinct (by simp [xs]) all 0
    cases d with
    | zero => omega
    | succ d => rw [Lean.Grind.Semiring.pow_succ] at zero; grind

variable {hash : Suite} {s : Selection} {m : ResidualSweep.Mode} {p : Record.Plan}

private theorem digest_size (width : ∀ msg, (hash.b3 msg 32).length = 32) (msg : Bytes) :
    ((if (hash.b3 msg 32).length = 32 then Except.ok (ε := Error) (hash.b3 msg 32)
      else .error .badLength).toOption.getD []).length = 32 := by
  rw [if_pos (width msg)]
  exact width msg

theorem sized {A : Type} (width : ∀ msg, (hash.b3 msg 32).length = 32)
    (M : Modulus) (n k : Nat) (emit : A → Bytes) :
    HonestFri.Sized (digests hash M n k emit) := by
  constructor
  · intro i x
    simp only [digests]
    exact digest_size width _
  · intro l r a b
    simp only [digests,a,b,and_self,if_true]
    exact digest_size width _

theorem header_text (r : WireOpening.Bounded p) (z : Field s) (a : Field s → Air.Row (Field s))
    (v : Field s → Field s) (fits : used m p ≤ size (used m p)) (cap : size (used m p) ≤ 2^15)
    (width : ∀ msg, (hash.b3 msg 32).length = 32) :
    parse (render (header hash m r z a v)) = some (header hash m r z a v) := by
  let k := used m p
  have lo : 2 ≤ size k := Nat.le_max_left _ _
  have power : (size k).isPowerOfTwo := by
    unfold size
    rcases Nat.le_total 2 k.nextPowerOfTwo with h|h
    · rw [Nat.max_eq_right h]; exact Nat.isPowerOfTwo_nextPowerOfTwo _
    · rw [Nat.max_eq_left h]; exact ⟨1,rfl⟩
  apply parse_render
  · change 8 ≤ 4*size k ∧ 4*size k ≤ 2^17 ∧ 2^(4*size k).log2 = 4*size k
    change size k ≤ 2^15 at cap
    refine ⟨by omega,by omega,?_⟩
    obtain ⟨d,eq⟩ := power
    rw [eq,show 4*2^d = 2^(d+2) by rw [Nat.pow_succ,Nat.pow_succ]; omega,Nat.log2_two_pow]
  · change ∀ n, tag m k = some n → n ≤ 4*size k/4 ∧ size n = 4*size k/4
    intro n hit
    cases m with
    | expanded => contradiction
    | residual =>
      obtain rfl := Option.some.inj hit
      rw [show 4*size k/4 = size k by omega]
      exact ⟨fits,rfl⟩
  · let h := LinkedComplete.hashes hash s m r
    let raw := HonestFri.root h.trace (HonestFri.atIndex (generator s k) z a) (rounds k+1)
    have len : raw.length = 32 := FriSize.node_width (sized width _ _ _ _) _ 0 _
    change (h.wrap raw).length = 32
    unfold h LinkedComplete.hashes CausalFri.hashes commitments
    dsimp only
    split
    · exact len
    · rw [if_pos len]
      exact digest_size width _
  · exact FriSize.node_width (sized width _ _ _ _) _ 0 _

-- Specialize LinkedComplete.complete to the actual shift search and
-- canonical statement text. Sampling and its finite budgets remain
-- explicit. The table still precedes the outside and mixing queries.
theorem complete {r : WireOpening.Bounded p} {fuel : Nat} {source opening : String}
    {compact : Bool} (parsed : TextRecord.decodePlan source = some p)
    (spelling : parseInput opening = some (input r compact))
    (digestEq : r.planHash = NativeProjection.digest hash source)
    (activePlan : (ForwardSweep.active .expanded p).isEmpty = false)
    (ok : Record.check p r.inputs = true)
    (width : ∀ msg, (hash.b3 msg 32).length = 32)
    (selected : select hash (pin hash r) = some s) :
    let k := used m p
    let n := size k
    let g := generator s k
    let h := LinkedComplete.hashes hash s m r
    ∃ a z, Trace s m r a ∧ cosetShift s.field (4*n) = some z ∧
      let before := tableHeader hash m r z a
      ∀ (u : Field s) (weights : List (Field s)),
        outsidePoint hash fuel s.field (pin hash r) before z = .ok u →
        mix hash fuel s.field (pin hash r) before z (a u) = .ok weights →
        ∃ v, (∀ x ∈ CausalFri.extension n g z,
            v x = Batch.sum (Extraction.quotient n a) (CausalFri.terms n u a weights) x) ∧
          ∃ plan : CausalFri.Strategy (Field s) (rounds k) v,
            let text := render (header hash m r z a v)
            parse text = some (header hash m r z a v) ∧
            ∀ (t : Sampling.Transcript (Field s)) (final : Bytes),
              CausalFri.play hash fuel h g z (start s.field (pin hash r) before z (a u))
                plan = .ok (t,final) →
              (hash.b3 (final ++ CausalFri.emit s.field (HonestFri.terminal t)) (512*4)).length = 512*4 →
              ∃ draws : List CheckedPaths.Word32, draws.length = 512 ∧
                BatchBytes.exactRead (BatchBytes.many words 512)
                  (hash.b3 (final ++ CausalFri.emit s.field (HonestFri.terminal t)) (512*4)) =
                    some draws ∧
                let ids := CheckedPaths.picked (rounds k) draws
                let proof := HonestFri.write (CausalFri.emit s.field) h ids g z u a t
                proof.length ≤ 1311232 ∧ proof.length ≤ 2*1024*1024 ∧
                verify hash fuel source opening r.nonce (pin hash r) m text proof = true := by
  obtain ⟨fits,small,depth⟩ := FriSize.layout parsed m
  have cap : size (used m p) ≤ 2^15 := by omega
  obtain ⟨a,trace,works⟩ := LinkedComplete.complete (fuel := fuel)
    parsed spelling digestEq activePlan ok fits cap width selected
  have lo : 2 ≤ size (used m p) := Nat.le_max_left _ _
  obtain ⟨z,shift⟩ := shift_exists s (d := 4*size (used m p)) (by omega) (by omega)
  refine ⟨a,z,trace,shift,?_⟩
  intro before u weights out mixOk
  obtain ⟨v,blend,plan,yes⟩ := works z shift u weights out mixOk
  have text := header_text r z a v fits cap width
  refine ⟨v,blend,plan,text,?_⟩
  intro t final ran stream
  obtain ⟨draws,len,decoded,accepted⟩ := yes _ t final text ran stream
  have limit : (HonestFri.betas t).length ≤ 15 := by
    rw [(CausalFri.replay ran).1]
    exact depth
  let ids := CheckedPaths.picked (rounds (used m p)) draws
  let h := LinkedComplete.hashes hash s m r
  have scalars (j) : HonestFri.Sized (h.scalar j) := sized width _ _ _ _
  have table : HonestFri.Sized h.trace := sized width _ _ _ _
  have cells (x : Field s) : (CausalFri.emit s.field x).length = 32 := little_length _ _
  have count : ids.length = 512 := by simp [ids,CheckedPaths.picked,len]
  have total := Nat.le_trans (FriSize.write_size scalars table cells count
    (generator s (used m p)) z u a t) (FriSize.file_ceiling limit)
  exact ⟨draws,len,decoded,total,Nat.le_trans total (by decide),accepted⟩

#print axioms parse_render
#print axioms shift_exists
#print axioms header_text
#print axioms complete
end No.NativeHeader
