import LFRelativeChoices

/- Decoding reflects the exact selector words. Reading inactive ports
   cannot create a second representation of a branch choice. -/
namespace No.LFRelative.Select
set_option autoImplicit false
open Marginal (Banks Aligned Small)

variable {l : Layout} {v : Values} {b i n j : Nat} {r : Ports}

private def Bounded (h : Nat → Nat) (i n : Nat) :=
  ∀ x ∈ List.range' i n, h x ≤ 1

private theorem port_bound {h : Nat → Nat}
    (start : 0 < i)
    (row : ∀ k m, [[b],List.range' k m] ∈ portBanks b r i → 0 < k → Bounded h k m) :
    Bounded h i r.flatten.length := by
  induction r generalizing i with
  | nil => simp [Bounded]
  | cons p ps ih =>
    rw [List.flatten_cons,List.length_append,Bounded,← List.range'_append_1]
    rw [portBanks] at row
    exact List.forall_mem_append.mpr ⟨row _ _ List.mem_cons_self start,
      ih (by omega) (fun _ _ hit => row _ _ (List.mem_cons_of_mem _ hit))⟩

private theorem bank_bound {h : Nat → Nat}
    (head : Bounded h b l.length) (start : 0 < i)
    (row : ∀ a k m, [[a],List.range' k m] ∈ banks l b i → h a ≤ 1 → 0 < k → Bounded h k m) :
    Bounded h i l.flatten.flatten.length := by
  induction l generalizing b i with
  | nil => simp [Bounded]
  | cons r rs ih =>
    rw [List.flatten_cons,List.flatten_append,List.length_append,Bounded,← List.range'_append_1]
    rw [Bounded,List.length_cons,List.range'_succ,List.forall_mem_cons] at head
    rw [banks] at row
    exact List.forall_mem_append.mpr ⟨port_bound (b:=b) start
      (fun _ _ hit => row _ _ _ (List.mem_append_left _ hit) head.1),
      ih head.2 (by omega) (fun _ _ _ hit => row _ _ _ (List.mem_append_right _ hit))⟩

theorem choices_bound {h : Nat → Nat} (one : h 0 ≤ 1)
    (row : ∀ bs ∈ choices l, ∀ a, [a] ∈ bs → h a ≤ 1 →
      ∀ xs ∈ bs, (∀ x ∈ xs, x ≠ 0) → ∀ x ∈ xs, h x ≤ 1) :
    ∀ j < 1 + wireCount l, h j ≤ 1 := by
  have bank (a k m) (hit : [[a],List.range' k m] ∈ choices l)
      (bit : h a ≤ 1) (pos : 0 < k) : Bounded h k m := by
    apply row _ hit _ List.mem_cons_self bit _ (by simp)
    exact fun _ mem => Nat.ne_of_gt (Nat.lt_of_lt_of_le pos (List.mem_range'_1.mp mem).1)
  have root := bank 0 1 l.length List.mem_cons_self one (by decide)
  have tail : Bounded h (first l) l.flatten.flatten.length :=
    bank_bound root (by unfold first; omega)
      fun _ _ _ hit => bank _ _ _ (List.mem_cons_of_mem _ hit)
  have all : Bounded h 1 (wireCount l) := by
    rw [Bounded,wireCount,← List.range'_append_1]
    exact List.forall_mem_append.mpr ⟨root,tail⟩
  intro j hj
  by_cases eq : j = 0
  · exact eq.symm ▸ one
  exact all j (List.mem_range'_1.mpr ⟨by omega,hj⟩)

#print axioms choices_bound

private theorem selector_bits (one : v 0 = 1) (ok : Aligned (choices l) v) :
    ∀ j < 1+wireCount l, v j ≤ 1 := by
  apply choices_bound (Nat.le_of_eq one)
  intro bs hb a ha small xs hs _ x hx
  have same := ok bs hb xs hs [a] ha
  obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp hx
  rw [eq,List.map_append,List.sum_append_nat,List.map_cons,List.sum_cons] at same
  simp at same
  omega

private theorem ports_small (small : v b ≤ 1)
    (ok : Aligned (portBanks b r i) v) : Small (portBanks b r i) v := by
  intro bs hb a ha
  have head : [b] ∈ bs := by
    clear ok ha
    induction r generalizing i with
    | nil => contradiction
    | cons p ps ih =>
      rcases List.mem_cons.mp hb with rfl|later
      · exact List.mem_cons_self
      exact ih later
  rw [ok _ hb _ ha _ head]
  simpa using small

private theorem banks_small (bounds : Bounded v b l.length)
    (ok : Aligned (banks l b i) v) : Small (banks l b i) v := by
  induction l generalizing b i with
  | nil => simp [Small,banks]
  | cons p ps ih =>
    rw [Bounded,List.length_cons,List.range'_succ,List.forall_mem_cons] at bounds
    rw [banks,Aligned,List.forall_mem_append] at ok
    rw [banks,Small,List.forall_mem_append]
    exact ⟨ports_small bounds.1 ok.1,ih bounds.2 ok.2⟩

private theorem choices_small (one : v 0 = 1) (ok : Aligned (choices l) v) :
    Small (choices l) v := by
  have bounds : Bounded v 1 l.length := by
    intro x hx
    have := List.mem_range'_1.mp hx
    apply selector_bits one ok
    unfold wireCount
    omega
  intro bs hb a ha
  rcases List.mem_cons.mp hb with rfl|tail
  · rw [ok _ hb _ ha _ List.mem_cons_self]
    simp [one]
  exact banks_small bounds (fun _ h => ok _ (List.mem_cons_of_mem _ h)) _ tail _ ha

private theorem equation {bs : Banks} :
    Aligned ([[b],List.range' i n]::bs) v ↔
      (wireValues v i n).sum = v b ∧ Aligned bs v := by
  simp [Aligned,wireValues,eq_comm]

private theorem wires_add (v : Values) (i n m : Nat) :
    wireValues v i (n+m) = wireValues v i n ++ wireValues v (i+n) m := by
  rw [wireValues,← List.range'_append_1,List.map_append]
  rfl

@[simp] private theorem wires_len : (wireValues v i n).length = n := by
  simp [wireValues]

private theorem zero_iff {xs : List Nat} :
    xs.sum = 0 ↔ xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,Nat.add_eq_zero,ih,List.length_cons,List.replicate_succ]
    simp

private theorem hot_length (h : j < n) : (hot n j).length = n := by
  simp [hot]
  omega

private theorem hot_idx (n j : Nat) : (hot n j).idxOf 1 = j := by
  simp [hot,List.idxOf_append,List.mem_replicate]

private theorem hot_sum (n j : Nat) : (hot n j).sum = 1 := by
  simp [hot,List.sum_append_nat,List.sum_replicate_nat]

private theorem unit {xs : List Nat} (h : xs.sum = 1) :
    ∃ k < xs.length, xs = hot xs.length k := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.sum_cons] at h
    by_cases off : x = 0
    · obtain ⟨k,lt,eq⟩ := ih (by omega)
      exact ⟨k+1,by simp [lt],by
        simp only [hot,List.length_cons,List.replicate_succ,List.cons_append,
          Nat.succ_sub_succ_eq_sub]
        rw [List.cons.injEq]; exact ⟨off,eq⟩⟩
    · exact ⟨0,by simp,by
        simp only [hot,List.length_cons,List.replicate_zero,List.nil_append,
          Nat.succ_sub_succ_eq_sub]
        rw [List.cons.injEq]; exact ⟨by omega,zero_iff.mp (by omega)⟩⟩

private theorem hot_iff :
    (wireValues v i n).sum = 1 ∧ (wireValues v i n).idxOf 1 = j ↔
      j < n ∧ wireValues v i n = hot n j := by
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨k,lt,eq⟩ := unit h
    rw [wires_len] at lt eq
    rw [eq,hot_idx]
    exact ⟨lt,rfl⟩
  · rintro ⟨_,eq⟩
    rw [eq,hot_sum,hot_idx]
    trivial

private theorem join {a b c d : List Nat} (len : a.length = c.length) :
    a ++ b = c ++ d ↔ a = c ∧ b = d :=
  ⟨fun h => List.append_inj h len,by rintro ⟨rfl,rfl⟩; rfl⟩

private theorem port_off (off : v b = 0) :
    Aligned (portBanks b r i) v ↔
      wireValues v i r.flatten.length = List.replicate r.flatten.length 0 := by
  induction r generalizing i with
  | nil => simp [Aligned,portBanks,wireValues]
  | cons p ps ih =>
    rw [portBanks,equation,off,zero_iff,wires_len,ih,List.flatten_cons,List.length_append,
      wires_add,← List.replicate_append_replicate,join (by simp)]

private theorem rows_off (off : wireValues v b l.length = List.replicate l.length 0) :
    Aligned (banks l b i) v ↔ wireValues v i l.flatten.flatten.length =
      List.replicate l.flatten.flatten.length 0 := by
  induction l generalizing b i with
  | nil => simp [Aligned,banks,wireValues]
  | cons p ps ih =>
    rw [List.length_cons,wireValues,List.range'_succ,List.map_cons,List.replicate_succ,
      List.cons.injEq] at off
    rw [banks,Aligned,List.forall_mem_append]
    change Aligned _ _ ∧ Aligned _ _ ↔ _
    rw [port_off off.1,ih off.2,List.flatten_cons,List.flatten_append,List.length_append,
      wires_add,← List.replicate_append_replicate,join (by simp)]

variable {js : List Nat} {port : List (List Nat)}

private theorem bits_cons :
    bits (port::r) (j::js) = some (wireValues v i (port::r).flatten.length) ↔
      (j < port.length ∧ wireValues v i port.length = hot port.length j) ∧
        bits r js = some (wireValues v (i+port.length) r.flatten.length) := by
  simp only [bits,guard,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,List.flatten_cons,List.length_append,wires_add]
  by_cases h : j < port.length
  · simp [h,join (a:=hot port.length j) (c:=wireValues v i port.length)
      (by simp [hot_length h]),eq_comm (a:=hot port.length j)]
    exact and_comm
  · simp [h]

private theorem port_on (active : v b = 1) :
    Aligned (portBanks b r i) v ∧ readPorts v r i = js ↔
      bits r js = some (wireValues v i r.flatten.length) := by
  induction r generalizing i js with
  | nil => cases js <;> simp [Aligned,portBanks,readPorts,bits,wireValues]
  | cons p ps ih =>
    cases js with
    | nil => simp [readPorts,bits]
    | cons j js =>
      rw [bits_cons,portBanks,equation,active,readPorts,List.cons.injEq,
        ← hot_iff,← ih,and_and_and_comm]

private theorem wires_cons (v : Values) (b n : Nat) :
    wireValues v b (n+1) = v b :: wireValues v (b+1) n := by
  rw [wireValues,List.range'_succ,List.map_cons]
  rfl

private theorem row_zero :
    rowBits (r::l) 0 js = some (wireValues v i (r::l).flatten.flatten.length) ↔
      bits r js = some (wireValues v i r.flatten.length) ∧
        wireValues v (i+r.flatten.length) l.flatten.flatten.length =
          List.replicate l.flatten.flatten.length 0 := by
  rw [rowBits,List.flatten_cons,List.flatten_append,List.length_append,wires_add]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨a,h,eq⟩
    obtain ⟨rfl,right⟩ := List.append_inj' eq (by simp)
    exact ⟨h,right.symm⟩
  · rintro ⟨h,eq⟩
    exact ⟨_,h,by rw [eq]⟩

private theorem row_succ :
    rowBits (r::l) (j+1) js = some (wireValues v i (r::l).flatten.flatten.length) ↔
      wireValues v i r.flatten.length = List.replicate r.flatten.length 0 ∧
        rowBits l j js = some (wireValues v (i+r.flatten.length) l.flatten.flatten.length) := by
  rw [rowBits,List.flatten_cons,List.flatten_append,List.length_append,wires_add]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨a,h,eq⟩
    obtain ⟨left,rfl⟩ := List.append_inj eq (by simp)
    exact ⟨left.symm,h⟩
  · rintro ⟨eq,h⟩
    exact ⟨_,h,by rw [eq]⟩

private theorem rows_on (bound : j < l.length) (flags : wireValues v b l.length = hot l.length j) :
    Aligned (banks l b i) v ∧ readRows v l j i = js ↔
      rowBits l j js = some (wireValues v i l.flatten.flatten.length) := by
  induction l generalizing b i j with
  | nil => contradiction
  | cons p ps ih =>
    rw [banks,Aligned,List.forall_mem_append]
    change (Aligned _ _ ∧ Aligned _ _) ∧ _ ↔ _
    rw [List.length_cons,wires_cons] at flags
    cases j with
    | zero =>
      simp only [hot,List.replicate_zero,List.nil_append,Nat.add_sub_cancel,
        List.cons.injEq] at flags
      rw [readRows,row_zero,← port_on flags.1,← rows_off flags.2,and_right_comm]
    | succ j =>
      simp only [hot,List.replicate_succ,List.cons_append,Nat.succ_sub_succ_eq_sub,
        List.cons.injEq] at flags
      rw [readRows,row_succ,← port_off flags.1,
        ← ih (by simpa using bound) flags.2,and_assoc]

-- The consumed identifiers stay in port order. In particular two
-- reads of the same resource remain two occurrences.
private def uses (v : Values) (i : Nat) (p : List (List Nat)) :=
  (p.zipIdx i).flatMap fun e => if v e.2 = 1 then e.1 else []

private theorem uses_append (v : Values) (i : Nat) (p q : List (List Nat)) :
    uses v i (p++q) = uses v i p ++ uses v (i+p.length) q := by
  simp [uses,List.zipIdx_append]

private theorem unused (off : wireValues v i port.length = List.replicate port.length 0) :
    uses v i port = [] := by
  induction port generalizing i with
  | nil => rfl
  | cons z zs ih =>
    rw [List.length_cons,wires_cons,List.replicate_succ,List.cons.injEq] at off
    unfold uses
    rw [List.zipIdx_cons,List.flatMap_cons]
    simp [off.1]
    simpa [uses] using ih off.2

private theorem used (lt : j < port.length)
    (marked : wireValues v i port.length = hot port.length j) :
    port[j]? = some (uses v i port) := by
  induction port generalizing i j with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.length_cons,wires_cons] at marked
    have step : uses v i (z::zs) = (if v i = 1 then z else []) ++ uses v (i+1) zs := by
      simp [uses,List.zipIdx_cons]
    rw [step]
    cases j with
    | zero =>
      simp only [hot,List.replicate_zero,List.nil_append,Nat.add_sub_cancel,
        List.cons.injEq] at marked
      simp [marked.1,unused marked.2]
    | succ j =>
      simp only [hot,List.replicate_succ,List.cons_append,Nat.succ_sub_succ_eq_sub,
        List.cons.injEq] at marked
      simpa [marked.1] using ih (by simpa using lt) marked.2

private theorem port_reads (ok : bits r js = some (wireValues v i r.flatten.length)) :
    ∃ reads, selected r js = some reads ∧ reads.flatten = uses v i r.flatten := by
  induction r generalizing i js with
  | nil =>
    cases js with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => contradiction
  | cons p ps ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      obtain ⟨⟨lt,marked⟩,tail⟩ := bits_cons.mp ok
      obtain ⟨rs,chosen,eq⟩ := ih tail
      refine ⟨uses v i p::rs,?_,?_⟩
      · simp [selected,used lt marked,chosen]
      · rw [List.flatten_cons,List.flatten_cons,uses_append,eq]

private theorem row_reads
    (ok : rowBits l j js = some (wireValues v i l.flatten.flatten.length)) :
    ∃ ports reads, l[j]? = some ports ∧ selected ports js = some reads ∧
      reads.flatten = uses v i l.flatten.flatten := by
  induction l generalizing i j with
  | nil => contradiction
  | cons p ps ih =>
    cases j with
    | zero =>
      obtain ⟨body,off⟩ := row_zero.mp ok
      obtain ⟨reads,chosen,eq⟩ := port_reads body
      exact ⟨_,_,rfl,chosen,by rw [List.flatten_cons,List.flatten_append,
        uses_append,unused off,List.append_nil,eq]⟩
    | succ j =>
      obtain ⟨off,tail⟩ := row_succ.mp ok
      obtain ⟨ports,reads,found,chosen,eq⟩ := ih tail
      exact ⟨_,_,found,chosen,by rw [List.flatten_cons,List.flatten_append,
        uses_append,unused off,List.nil_append,eq]⟩

theorem reflected (l : Layout) (v : Values) (one : v 0 = 1) (ok : Aligned (choices l) v) :
    let p := decode l v
    ∃ ports reads, l[p.branch]? = some ports ∧ selected ports p.choices = some reads ∧
      reads.flatten = footprint l v ∧ encode l p = some ((List.range' 1 (wireCount l)).map v) ∧
      ∀ i, i < 1+wireCount l → v i ≤ 1 := by
  have bound := selector_bits one ok
  rw [choices,equation,one] at ok
  let k := (wireValues v 1 l.length).idxOf 1
  obtain ⟨lt,mark⟩ := (hot_iff (j:=k)).mp ⟨ok.1,rfl⟩
  have body := (rows_on lt mark (js:=readRows v l k (first l))).mp ⟨ok.2,rfl⟩
  obtain ⟨ports,reads,found,chosen,eq⟩ := row_reads body
  refine ⟨ports,reads,found,chosen,eq,?_,bound⟩
  change encode l ⟨k,_⟩ = some (wireValues v 1 (wireCount l))
  rw [encode,body,wireCount,wires_add,mark]
  rfl

#print axioms reflected

private theorem port_exists {reads : List (List Nat)} (hit : selected r js = some reads) :
    ∃ ws, bits r js = some ws ∧ ws.length = r.flatten.length := by
  induction r generalizing js reads with
  | nil =>
    cases js with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => contradiction
  | cons p ps ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp only [selected,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
      obtain ⟨_,found,rest,tail,_⟩ := hit
      have lt := (List.getElem?_eq_some_iff.mp found).choose
      obtain ⟨ws,ok,size⟩ := ih tail
      exact ⟨hot p.length j ++ ws,by simp [bits,lt,ok,guard],
        by simp [hot_length lt,size]⟩

private theorem row_exists {reads : List (List Nat)} (found : l[j]? = some r)
    (hit : selected r js = some reads) :
    ∃ ws, rowBits l j js = some ws ∧ ws.length = l.flatten.flatten.length := by
  induction l generalizing j with
  | nil => contradiction
  | cons p ps ih =>
    cases j with
    | zero =>
      cases found
      obtain ⟨ws,ok,size⟩ := port_exists hit
      exact ⟨ws ++ List.replicate ps.flatten.flatten.length 0,by simp [rowBits,ok],
        by rw [List.length_append,size,List.length_replicate,List.flatten_cons,
          List.flatten_append,List.length_append]⟩
    | succ j =>
      obtain ⟨ws,ok,size⟩ := ih found
      exact ⟨List.replicate p.flatten.length 0 ++ ws,by simp [rowBits,ok],
        by rw [List.length_append,size,List.length_replicate,List.flatten_cons,
          List.flatten_append,List.length_append]⟩

theorem realization (l : Layout) (p : Pick) {ports reads} (branch : l[p.branch]? = some ports)
    (chosen : selected ports p.choices = some reads) :
    ∃ ws, encode l p = some ws ∧ ws.length = wireCount l ∧
      ∀ v : Values, v 0 = 1 → (List.range' 1 (wireCount l)).map v = ws →
        Aligned (choices l) v ∧ Small (choices l) v ∧ decode l v = p ∧
        reads.flatten = footprint l v ∧ ∀ i, i < 1+wireCount l → v i ≤ 1 := by
  obtain ⟨ws,body,len⟩ := row_exists branch chosen
  have lt := (List.getElem?_eq_some_iff.mp branch).choose
  refine ⟨hot l.length p.branch ++ ws,by simp [encode,body],
    by rw [List.length_append,len,hot_length lt]; rfl,?_⟩
  intro v one eq
  change wireValues v 1 (wireCount l) = _ at eq
  rw [wireCount,wires_add] at eq
  obtain ⟨flags,rfl⟩ := List.append_inj eq (by rw [wires_len,hot_length lt])
  obtain ⟨rows,picks⟩ := (rows_on lt flags).mpr body
  have aligned : Aligned (choices l) v := by
    rw [choices,equation,flags,hot_sum,one]
    exact ⟨rfl,rows⟩
  refine ⟨aligned,choices_small one aligned,?_,?_,selector_bits one aligned⟩
  · rw [decode,flags,hot_idx,first,picks]
  · obtain ⟨_,_,atKey,used,read⟩ := row_reads body
    cases Option.some.inj (atKey.symm.trans branch)
    cases Option.some.inj (used.symm.trans chosen)
    exact read

#print axioms realization
end No.LFRelative.Select
