import FlowAdmission
import ChoiceTape

/- A forced choice emits nothing. At each live row the zero ordinal
   leaves the entire maximum in the second input, even when that maximum
   needs all 32 bytes. Neither public source words nor tags enter a row. -/
namespace No.ChoiceTape
set_option autoImplicit false
open Record FlowBound

variable {p : Plan} {xs words ns : List Nat} {b : Block} {i : Nat} {tail : Slots}

private def Row (p : Plan) (xs : List Nat) (n i : Nat) :=
  p.slots[i]? = some (some (n-1)) ∧ p.slots[i+1]? = some none ∧
  p.slots[i+2]? = some none ∧ xs[i+2]? = some (n-1)

private structure Shape (p : Plan) (xs ns : List Nat) (gs : List Gate) : Prop where
  forward : ∀ g ∈ gs, ∃ n ∈ ns, ∃ i, g = .add (i+1) (i+2) i ∧ Row p xs n i
  backward : ∀ n ∈ ns, 1 < n → ∃ i, Gate.add (i+1) (i+2) i ∈ gs ∧ Row p xs n i

private theorem row_cons {n : Nat} {ss : Slots} {gs : List Gate} {cells : List Nat}
    (layout : p.slots.drop i = some (n+1) :: none :: none :: (ss ++ tail))
    (rest : xs.drop i = cells)
    (bound : Binds (some (n+1) :: none :: none :: (ss ++ tail))
      (0 :: (n+1) :: first ss) cells)
    (ih : ∀ {ys}, p.slots.drop (i+3) = ss ++ tail → xs.drop (i+3) = ys →
      Binds (ss ++ tail) (first ss) ys → Shape p xs ns gs) :
    Shape p xs ((n+2)::ns) (.add (i+1) (i+2) i :: gs) := by
  cases bound with | constant b =>
  cases b with | variableSlot b =>
  cases b with | variableSlot b =>
  have more := ih (by rw [← List.drop_drop,layout]; rfl)
    (by rw [← List.drop_drop,rest]; rfl) b
  have here : Row p xs (n+2) i := by
    unfold Row
    rw [show p.slots[i]? = (p.slots.drop i)[0]? by simp,
      ← List.getElem?_drop,← List.getElem?_drop,← List.getElem?_drop,layout,rest]
    exact ⟨rfl,rfl,rfl,rfl⟩
  constructor
  · intro g mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,List.mem_cons_self,_,rfl,here⟩
    obtain ⟨m,found,row⟩ := more.forward g later
    exact ⟨_,List.mem_cons_of_mem _ found,row⟩
  intro m mem live
  rcases List.mem_cons.mp mem with rfl|later
  · exact ⟨_,List.mem_cons_self,here⟩
  obtain ⟨j,h,row⟩ := more.backward m later live
  exact ⟨j,List.mem_cons_of_mem _ h,row⟩

private theorem shape_of_first {cells : List Nat} (ok : build ns i = some b)
    (layout : p.slots.drop i = b.slots ++ tail) (rest : xs.drop i = cells)
    (bound : Binds (b.slots ++ tail) (first b.slots) cells) : Shape p xs ns b.gates := by
  induction ns generalizing b i cells with
  | nil =>
    simp [build,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,rfl⟩ := ok
    constructor <;> exact fun _ h => nomatch h
  | cons n ns ih =>
    simp [build,guard,Option.bind_eq_some_iff,required,variableCount] at ok
    obtain ⟨space,⟨pos,_,valid⟩,rfl⟩ := ok
    have next (j : Nat) (room : j + required ns ≤ 4096) :
        ∃ result, build ns j = some result := by
      simpa [build,guard,Option.bind_eq_some_iff,room] using valid
    match n with
    | 0 => contradiction
    | 1 =>
      obtain ⟨r,hit⟩ := next i (by simpa [required,variableCount,List.countP_cons] using space)
      have h := fun {cells} => ih (cells:=cells) hit
      simp [build,guard,Option.bind_eq_some_iff] at hit
      obtain ⟨_,_,rfl⟩ := hit
      have prior := h layout rest bound
      constructor
      · intro g mem
        obtain ⟨n,atN,row⟩ := prior.forward g mem
        exact ⟨_,List.mem_cons_of_mem _ atN,row⟩
      · intro n mem live
        exact prior.backward n ((List.mem_cons.mp mem).resolve_left (by omega)) live
    | n+2 =>
      obtain ⟨r,hit⟩ := next (i+3) (by
        simp at space
        unfold required variableCount
        omega)
      have h := fun {cells} => ih (cells:=cells) hit
      simp [build,guard,Option.bind_eq_some_iff] at hit
      obtain ⟨_,_,rfl⟩ := hit
      exact row_cons (i:=i) (n:=n) (tail:=tail) layout rest bound h

variable (s : Shape p xs ns p.gates)
include s

private theorem Shape.simple : FlowBound.Simple p.gates := by
  intro g mem
  obtain ⟨_,_,_,rfl,_⟩ := s.forward _ mem
  trivial

-- A pinned destination is never replaced by an affine definition.
private theorem Shape.none : Boundary.definitions .affine p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  have free := Boundary.private_slot .affine p _ (List.mem_map_of_mem (f:=AffineTape.Def.z) hd)
  obtain ⟨_,_,i,eq,pin,_⟩ := s.forward _ (Boundary.included .affine p _ (List.mem_map_of_mem hd))
  cases op : d.op <;> simp [AffineTape.Def.gate,op] at eq
  rw [eq.2.2,pin] at free
  cases free

private theorem Shape.rows {c : RetainedRecord.Profile p} :
    AffinePartition.residuals p c.allow = p.gates := by
  have empty : AffinePartition.definitions p c.allow = [] := by
    simp [AffinePartition.definitions,s.none]
  have h := AffinePartition.partition p c.allow
  rw [empty] at h
  suffices ∀ {gs ds rs}, Boundary.Split gs ds rs → ds = [] → rs = gs from this h rfl
  intro gs ds rs split
  induction split with
  | nil => intro; rfl
  | «omit» => intro eq; contradiction
  | emit g _ ih => intro eq; rw [ih eq]

private theorem Shape.get (c : RetainedRecord.Profile p) {j : Nat} {v : Option Nat}
    (hit : p.slots[j]? = some v) :
    FirstFailure.get (RetainedBound.exponents p c) j =
      min p.width ((v.map FirstFailure.bitlen).getD (8 * c.bytes j)) := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  simp [RetainedBound.exponents,AffineWidth.propagated,AffineWidth.scan,
    s.none,AffineWidth.width,AffineWidth.initial,FirstFailure.get,lt,(List.getElem?_eq_some_iff.mp hit).choose_spec]

private theorem Shape.scalar (width : p.width = 256) (ne : p.gates ≠ []) :
    FirstFailure.bits .expanded p = 257 := by
  let t := FirstFailure.initial p.width p.slots.toArray
  have price (g) (mem : g ∈ p.gates) :
      FirstFailure.cost t g = 257 ∧ FirstFailure.next p.slots.toArray t g = t := by
    obtain ⟨n,_,i,rfl,pin,l,r,_⟩ := s.forward _ mem
    simp [t,FirstFailure.cost,FirstFailure.next,FirstFailure.get,FirstFailure.initial,
      FirstFailure.narrow,pin,l,r,width,FirstFailure.add]
    omega
  have scan (gs : List FirstFailure.Step)
      (valid : ∀ z ∈ gs, z.1 ∈ p.gates ∧ z.2 = true) (acc : Nat) :
      FirstFailure.scan p.slots.toArray gs t acc = if gs = [] then acc else max acc 257 := by
    induction gs generalizing acc with
    | nil => rfl
    | cons a gs ih =>
      obtain ⟨g,b⟩ := a
      obtain ⟨⟨mem,rfl⟩,rest⟩ := List.forall_mem_cons.mp valid
      rw [FirstFailure.scan,(price _ mem).1,(price _ mem).2,ih rest]
      simp
  obtain ⟨same,_,kept⟩ := FirstFailure.projected .expanded p
  have valid : ∀ z ∈ FirstFailure.steps .expanded p, z.1 ∈ p.gates ∧ z.2 = true := by
    rintro ⟨g,b⟩ hit
    refine ⟨same ▸ List.mem_map_of_mem (f:=Prod.fst) hit,?_⟩
    cases b with
    | true => rfl
    | false => cases (kept _ hit).1
  have live : FirstFailure.steps .expanded p ≠ [] := by
    intro eq; rw [eq] at same; exact ne same.symm
  exact (scan _ valid 0).trans (if_neg live)

-- Both free inputs are priced by the size of the literal output.
-- Byte rounding makes 248 the exact cutoff below the native 253-bit test.
private theorem Shape.retained (width : p.width = 256) {c : RetainedRecord.Profile p}
    (bytes : c.bytes = HonestWidths.bytes p)
    (ready : prepare p words = some xs) (checked : check p words = true) :
    RetainedBound.bits p c ≤ 253 ↔ ∀ n ∈ ns, n ≤ 2^248 := by
  have costs : RetainedBound.bits p c ≤ 253 ↔
      ∀ g ∈ p.gates, FirstFailure.cost (RetainedBound.exponents p c) g ≤ 253 := by
    rw [RetainedBound.bits,s.rows]
    cases top : (p.gates.map (FirstFailure.cost (RetainedBound.exponents p c))).max? with
    | none =>
      have empty := List.map_eq_nil_iff.mp (List.max?_eq_none_iff.mp top)
      simp [empty]
    | some k =>
      obtain ⟨first,all⟩ := List.max?_eq_some_iff.mp top
      obtain ⟨g,mem,rfl⟩ := List.mem_map.mp first
      exact ⟨fun h _ hg => Nat.le_trans (all _ (List.mem_map_of_mem hg)) h,fun h => h g mem⟩
  rw [costs]
  constructor
  · intro h n mem
    by_cases live : 1 < n
    · obtain ⟨j,gate,_,_,slack,atMax⟩ := s.backward n mem live
      have bound := h _ gate
      simp only [FirstFailure.cost,s.get c slack,Option.map_none,Option.getD_none,width,
        bytes,FirstFailure.add] at bound
      have lim : 8 * HonestWidths.bytes p (j+2) ≤ 248 := by split at bound <;> omega
      have fits := FirstFailure.widen (HonestWidths.honest ready checked (j+2)) lim
      simp [values,atMax] at fits
      omega
    omega
  intro small g mem
  obtain ⟨n,hit,i,rfl,pin,l,r,_⟩ := s.forward _ mem
  have len : FirstFailure.bitlen (n-1) ≤ 248 := by
    unfold FirstFailure.bitlen
    split
    · decide
    next ne => exact (Nat.log2_lt ne).mpr (by have := small n hit; omega)
  have fixed := Nat.le_trans (honest_literal (p:=p) pin) len
  have left := Nat.le_trans ((honest_closed p).addL _ _ _ mem l) fixed
  have right := Nat.le_trans ((honest_closed p).addR _ _ _ mem r) fixed
  have x := honest_bytes p (i+1)
  have y := honest_bytes p (i+2)
  simp only [FirstFailure.cost,s.get c pin,s.get c l,s.get c r,Option.map_some,Option.map_none,
    Option.getD_some,Option.getD_none,bytes,FirstFailure.add]
  split <;> omega

omit s in
theorem admission (built : build ns 0 = some b)
    (layout : p.slots = b.slots ++ tail) (gates : p.gates = b.gates) (width : p.width = 256)
    (ready : prepare p (first b.slots) = some xs) (checked : check p (first b.slots) = true) :
    Simple p.gates ∧ GoldTrial.cap p ≤ 1 ∧ (GoldTrial.cap p = 0 ↔ ∀ n ∈ ns, n ≤ 2^248) := by
  have shape : Shape p xs ns p.gates := by
    rw [gates]
    apply shape_of_first built (by simpa using layout) (List.drop_zero (l:=xs))
    rw [← layout]
    exact (prepare_iff.mp ready).1
  refine ⟨shape.simple,?_⟩
  suffices ∀ q (c : RetainedRecord.Profile q), q = p → c.bytes = HonestWidths.bytes p →
      RetainedBound.cap q c ≤ 1 ∧ (RetainedBound.cap q c = 0 ↔ ∀ n ∈ ns, n ≤ 2^248) from
    this _ _ (compiled shape.simple) (byte_policy shape.simple)
  intro q c eq bytes
  subst q
  rw [← shape.retained width bytes ready checked]
  by_cases live : p.gates = []
  · have no : RetainedBound.bits p c = 0 := by rw [RetainedBound.bits,shape.rows,live]; rfl
    simp [RetainedBound.cap,no]
  rw [RetainedBound.cap,FirstFailure.cap,shape.scalar width live]
  omega

#print axioms admission
end No.ChoiceTape
