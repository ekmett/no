import NativeFri
import MerklePrefix

/- Link the actual native byte reader to the tables determined by the
   ideal Merkle log. The decoded cells need not form a complete tree. -/
namespace No.NativeMerkle
open Classical Encoding PrimeField NativeFri MerklePrefix Merkle.Batch CheckedPaths

variable {k a w : Nat} {hash : Suite}
abbrev Proper (hash : Suite) := ∀ m, (hash.b3 m 32).length = 32

def digest (valid : Proper hash) (m : Bytes) : Pin := ⟨hash.b3 m 32,valid m⟩

def codec (passed : PrimeCheck.test k a = some w) : Codec (Residue (checked passed)) where
  q := (checked passed).q
  repr := val (checked passed)
  cast := (encoding (checked passed)).cast
  fits := Nat.lt_trans (PrimeCheck.range (PrimeCheck.test_iff.mp passed).1).2.1 (by decide)
  range := val_lt _
  roundtrip := cast_val _
  zero := by rw [val_cast,Nat.zero_mod]

-- The public length cap is enforced by NativeFri.parse. Use a total
-- definition on all heights and prove below that accepted runs fit it.
private theorem fit (h : Nat) : 2^(min h 17) < 256^8 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.min_le_right h 17)) (by decide)

def scalar (passed : PrimeCheck.test k a = some w) (h : Nat) :=
  (codec passed).scalar (min h 17) (fit h)

def trace (passed : PrimeCheck.test k a = some w) (h : Nat) :=
  (codec passed).trace (min h 17) (fit h)

variable {passed : PrimeCheck.test k a = some w}

private theorem digest_eq (valid : Proper hash) (m : Bytes) :
    ((if (hash.b3 m 32).length = 32 then Except.ok (hash.b3 m 32)
      else Except.error Error.badLength).toOption.getD []) = (digest valid m).val := by
  rw [if_pos (valid m)]
  rfl

theorem framing {A : Type} (valid : Proper hash)
    (f : Format A) (p : Modulus) (eq : f.header = nativeHeader p.q f.height f.width)
    (sz : f.limbs = 16) (emit : A → Bytes)
    (cells : ∀ x, emit x = Encoding.cells 16 (f.repr x)) :
    digests hash p (2^f.height) f.width emit = f.hashes (digest valid) := by
  rw [digests,Format.hashes,Schema.hashes]
  congr 1
  · funext pair
    obtain ⟨i,x⟩ := pair
    dsimp only [Format.schema]
    rw [cells,Format.leaf,eq,sz,nativeHeader]
    simp only [List.append_assoc]
    exact digest_eq valid _
  · funext x y
    split
    · simp only [List.append_assoc]
      exact digest_eq valid _
    · rfl

theorem scalar_eq {integer header} (valid : Proper hash)
    {h : Nat} (small : h ≤ 17) :
    (commitments hash (checked passed) integer header).scalar h =
      (scalar passed h).hashes (digest valid) := by
  change digests hash (checked passed) (2^h) 1 _ = _
  have same : h = (scalar passed h).height := (Nat.min_eq_left small).symm
  rw [show 2^h = 2^(scalar passed h).height by rw [← same]]
  apply framing valid (scalar passed h) (checked passed) rfl rfl
  intro x
  simp only [scalar,Codec.scalar,codec,Encoding.cells,List.flatMap_cons,List.flatMap_nil,
    Encoding.two_bytes,List.append_nil]
  rfl

theorem trace_eq {integer header} (valid : Proper hash) {h : Nat}
    (small : h ≤ 17) (size : header.size = 2^h) :
    (commitments hash (checked passed) integer header).trace =
      (trace passed h).hashes (digest valid) := by
  change digests hash (checked passed) header.size 5 _ = _
  have same : h = (trace passed h).height := (Nat.min_eq_left small).symm
  rw [size,show 2^h = 2^(trace passed h).height by rw [← same]]
  apply framing valid (trace passed h) (checked passed) rfl rfl
  intro x
  simp only [trace,Codec.trace,codec,BatchBytes.rowBytes,Encoding.cells,List.flatMap_cons,
    List.flatMap_nil,Encoding.two_bytes]
  rfl

def pin (b : Bytes) : Pin :=
  if h : b.length = 32 then ⟨b,h⟩ else ⟨List.replicate 32 0,by simp⟩

def kind (integer : Bytes) (header : Public) : Kind :=
  match header.active with
  | none => .raw
  | some used => if h : used < 256^8 then .residual (pin integer) ⟨used,h⟩ else .raw

private theorem active_lt {header : Public} {statement used}
    (ok : parse statement = some header) (active : header.active = some used) : used < 256^8 := by
  obtain ⟨⟨none|n,size,table,initial⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  all_goals
    obtain ⟨s,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,usage,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj ok
    simp [guard] at valid usage active
  omega

theorem wrap_eq {integer : Bytes} {header : Public} {statement} (valid : Proper hash)
    (width : integer.length = 32) (parsed : parse statement = some header) :
    (commitments hash (checked passed) integer header).wrap =
      (kind integer header).wrap (digest valid) := by
  funext b
  simp only [commitments,kind]
  cases active : header.active with
  | none => rfl
  | some used =>
    have small := active_lt parsed active
    simp only [dif_pos small,Kind.wrap,pin,dif_pos width]
    by_cases fit : b.length = 32
    · simp only [if_pos fit,dif_pos fit,residual,List.append_assoc]
      exact digest_eq valid _
    · simp [fit]

-- The log is newest first. Stop at the earliest declaration, so all
-- later reads of a root use exactly the same history.
noncomputable def first (r : Pin) : History → History
  | [] => []
  | e::es => if Event.declare r ∈ es then first r es else e::es

private theorem first_cut {h : History} {r} (decl : Event.declare r ∈ h) :
    (∃ later, h = later ++ first r h) ∧ Event.declare r ∈ first r h := by
  induction h with
  | nil => contradiction
  | cons e es ih =>
    rw [first]
    split
    · rename_i earlier
      obtain ⟨⟨later,eq⟩,hit⟩ := ih earlier
      exact ⟨⟨e::later,congrArg (e :: ·) eq⟩,hit⟩
    · exact ⟨⟨[],rfl⟩,decl⟩

-- Lift an indexed table to an oracle on all field points. Away from
-- the coset, both the verifier and the path proof ignore this value.
noncomputable def points {F A : Type} [Lean.Grind.Field F] (hist : History)
    (f : Schema A) (layout : Kind) (b : Bytes) (g s : F) (x : F) : A :=
  if existsAt : ∃ i < 2^f.height, s*g^i = x then
    table f (first (pin b) hist) layout (pin b) existsAt.choose
  else f.zero

-- A prechallenge declaration suffices even if other openings and
-- their authentication paths are logged before this batch is verified.
theorem stable {F A : Type} [Lean.Grind.Field F] {pre : History}
    {b : Bytes} (decl : Event.declare (pin b) ∈ pre) (later : History)
    (f : Schema A) (layout : Kind) (g s : F) :
    points (later ++ pre) f layout b g s = points pre f layout b g s := by
  have same : first (pin b) (later ++ pre) = first (pin b) pre := by
    induction later with
    | nil => rfl
    | cons e es ih =>
      rw [List.cons_append,first,if_pos (List.mem_append_right _ decl),ih]
  funext x
  simp only [points,same]

private theorem at_point {F A : Type} [Lean.Grind.Field F] {hist : History}
    {f : Schema A} {layout b} {g s : F} {i : Nat}
    (sep : (Coset.points (2^f.height) g s).Nodup) (lt : i < 2^f.height) :
    points hist f layout b g s (s*g^i) =
      table f (first (pin b) hist) layout (pin b) i := by
  have ex : ∃ j < 2^f.height, s*g^j = s*g^i := ⟨i,lt,rfl⟩
  have diff (a b : Nat) (ha : a < 2^f.height) (hb : b < 2^f.height) (l : a < b) :
      s*g^a ≠ s*g^b := by
    have p := List.pairwise_iff_getElem.mp sep a b
      (by simpa [Coset.length] using ha) (by simpa [Coset.length] using hb) l
    simpa [Coset.points] using p
  obtain ⟨small,eq⟩ := ex.choose_spec
  have same : ex.choose = i := by
    rcases Nat.lt_trichotomy ex.choose i with l|e|r
    · exact False.elim (diff _ _ small lt l eq)
    · exact e
    · exact False.elim (diff _ _ lt small r eq.symm)
  rw [points,dif_pos ex,same]

def Calls {A : Type} (valid : Proper hash) (hist : History) (f : Schema A)
    (layout : Kind) (b : Bytes) (ids : List Nat) (p : BatchBytes.Batch A) :=
  b.length = 32 ∧ Event.declare (pin b) ∈ hist ∧
  Recorded f hist (digest valid) ids p.rows p.path ∧
  ∀ d, p.root (f.hashes (digest valid)) f.height ids = some d →
    layout.recorded hist (digest valid) d

theorem calls_match {F A : Type} [Lean.Grind.Field F] {hist : History}
    {f : Schema A} {layout b ids} {g s : F} {valid : Proper hash} {p : BatchBytes.Batch A}
    (safe : Safe hist) (sep : (Coset.points (2^f.height) g s).Nodup)
    (range : InRange f.height ids) (calls : Calls valid hist f layout b ids p)
    (ok : (p.root (f.hashes (digest valid)) f.height ids).map (layout.wrap (digest valid)) =
      some b) :
    Matches ids (p.index ids) (fun i => points hist f layout b g s (s*g^i)) := by
  obtain ⟨len,decl,logged,wrapped⟩ := calls
  obtain ⟨⟨_,eq⟩,mem⟩ := first_cut decl
  have seen := MerklePrefix.batch safe eq mem logged wrapped (by simpa [pin,len] using ok)
  intro i hit
  dsimp only
  rw [at_point sep (range _ hit)]
  exact seen i hit

abbrev R (pass : PrimeCheck.test k a = some w) := Residue (checked pass)

-- No cell or path bytes enter either function. Each scalar oracle is
-- determined by its own declared root, height and squared domain.
noncomputable def build (pass : PrimeCheck.test k a = some w) (hist : History)
    (g s terminal : R pass) : List (Bytes × R pass) → Sampling.Transcript (R pass)
  | [] => .constant terminal
  | (d,beta)::rest =>
    .step (points hist (scalar pass (rest.length+2)) .raw d g s) beta
      (build pass hist (g*g) (s*s) terminal rest)

noncomputable def transcript (pass : PrimeCheck.test k a = some w) (hist : History)
    (r : Transcript (checked pass)) :=
  build pass hist r.g r.shift r.terminal (r.roots.zip r.betas)

noncomputable def rows (pass : PrimeCheck.test k a = some w) (hist : History)
    (r : Transcript (checked pass)) (integer : Bytes) :=
  points hist (trace pass r.header.size.log2).schema (kind integer r.header) r.header.table r.g r.shift

def schedule {F : Type} : BatchBytes.Layers F → List (Bytes × F)
  | .last _ => []
  | .step d b _ tail => (d,b)::schedule tail

def terminal {F : Type} : BatchBytes.Layers F → F
  | .last c => c
  | .step _ _ _ tail => terminal tail

theorem sizes {F : Type} (ls : BatchBytes.Layers F) (ids : List Nat) :
    (schedule ls).length = ls.rounds ∧ depth (ls.openings ids) = ls.rounds := by
  induction ls <;> simp_all [schedule,BatchBytes.Layers.rounds,BatchBytes.Layers.openings,depth]

def LogLayers (pass : PrimeCheck.test k a = some w) (valid : Proper hash)
    (hist : History) (ids : List Nat) : BatchBytes.Layers (R pass) → Prop
  | .last _ => True
  | .step d _ batch tail =>
      Calls valid hist (scalar pass (tail.rounds+2)) .raw d (paired (tail.rounds+1) ids) batch ∧
      LogLayers pass valid hist ids tail

variable {hist : History} {valid : Proper hash}

theorem auth {integer header ids} {g s : R passed} {ls : BatchBytes.Layers (R passed)}
    (safe : Safe hist) (small : ls.rounds+1 ≤ 17)
    (cert : g^(2^ls.rounds : Nat) = -1) (nz : s ≠ 0)
    (calls : LogLayers passed valid hist ids ls)
    (ok : ls.authenticate (commitments hash (checked passed) integer header).scalar ids) :
    Auth ids g s (build passed hist g s (terminal ls) (schedule ls)) (ls.openings ids) := by
  induction ls generalizing g s with
  | last => exact .last
  | step d b p tail ih =>
    rw [BatchBytes.Layers.rounds] at small cert
    rw [LogLayers] at calls
    rw [BatchBytes.Layers.authenticate,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [BatchBytes.Layers.openings,terminal,schedule,build,(sizes tail ids).1]
    refine .step ?_ ?_
    · rw [(sizes tail ids).2]
      have height : (scalar passed (tail.rounds+2)).height = tail.rounds+2 :=
        Nat.min_eq_left small
      apply calls_match safe _ _ calls.1
      · rw [Format.schema_height,height]
        rw [scalar_eq (passed:=passed) valid small] at ok
        simpa [Kind.wrap] using congrArg (Option.map (Kind.raw.wrap (digest valid))) ok.1
      · rw [Format.schema_height,height,Nat.pow_succ']
        exact Coset.distinct cert (checked_odd passed) nz
      · rw [Format.schema_height,height]
        exact paired_range _ _
    · rw [Nat.pow_succ'] at cert
      exact ih (by omega) (Coset.squared_certificate cert) (by grind) calls.2 ok.2

theorem layers_read {F : Type} {cell : BatchBytes.Reader F} {ids c pairs b ls rest}
    (read : BatchBytes.readLayers cell ids c pairs b = some (ls,rest)) :
    schedule ls = pairs ∧ terminal ls = c := by
  induction pairs generalizing b ls with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
    exact ⟨rfl,rfl⟩
  | cons pair pairs ih =>
    obtain ⟨d,beta⟩ := pair
    obtain ⟨⟨batch,b⟩,_,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨tail,b⟩,parsed,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    obtain ⟨eq,last⟩ := ih parsed
    exact ⟨by rw [schedule,eq],last⟩

theorem many_length {F : Type} {read : BatchBytes.Reader F} {n b xs tail}
    (ok : BatchBytes.many read n b = some (xs,tail)) : xs.length = n := by
  induction n generalizing b xs with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rfl
  | succ n ih =>
    obtain ⟨⟨_,b⟩,_,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨ys,b⟩,parsed,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    rw [List.length_cons,ih parsed]

theorem fold_length {p : Modulus} {fuel msg roots betas rest}
    (ok : folds hash fuel p msg roots = .ok (betas,rest)) : betas.length = roots.length := by
  induction roots generalizing msg betas with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    rfl
  | cons d ds ih =>
    rw [folds] at ok
    cases eq : challenge hash fuel p (msg ++ d) with
    | error => rw [eq] at ok; contradiction
    | ok b =>
      rw [eq] at ok
      cases tail : folds hash fuel p (msg ++ d ++ little 32 (val p b)) ds with
      | error e =>
        have err : (do
          let (xs,y) ← folds hash fuel p (msg ++ d ++ little 32 (val p b)) ds
          return (b::xs,y)) = Except.error e := by rw [tail]; rfl
        exact False.elim (Except.noConfusion (err.symm.trans ok))
      | ok r =>
        obtain ⟨xs,y⟩ := r
        have done : (do
          let (xs,y) ← folds hash fuel p (msg ++ d ++ little 32 (val p b)) ds
          return (b::xs,y)) = Except.ok (b::xs,y) := by rw [tail]; rfl
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (done.symm.trans ok))
        rw [List.length_cons,List.length_cons,ih tail]

variable {fuel : Nat} {integer proof : Bytes} {statement : String}
  {r : Transcript (checked passed)}

theorem derived_lengths (ok : derive hash fuel passed integer statement proof = .ok r) :
    r.betas.length = r.roots.length ∧ r.roots.length = r.header.size.log2 - 1 := by
  obtain ⟨_,parse,_,_,_,_,_,_,_,_,_,_,_,_,blocks,roots,_,fold,_⟩ := sources ok
  refine ⟨fold_length fold,?_⟩
  have lo := (parse_size parse).1
  have min : 3 ≤ r.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  rw [roots,List.length_cons,many_length blocks]
  omega

theorem lengths (ok : readChecked hash fuel passed integer statement proof = some r) :
    r.betas.length = r.roots.length ∧ r.roots.length = r.header.size.log2 - 1 :=
  derived_lengths (checked_iff.mp ok).1

def Decodes (pass : PrimeCheck.test k a = some w) (r : Transcript (checked pass))
    (bytes : Bytes) (decoded : BatchBytes.Proof (R pass)) :=
  let p := checked pass
  BatchBytes.exactRead (BatchBytes.proof p.q (encoding p).cast r.header.initial r.betas r.ids)
    bytes = some decoded

-- The two passes over the bytes read the same proof prefix. In
-- particular the roots, weights' claim and terminal are not free choices.
theorem agree_cells {decoded tail b d e ds}
    (same : r.betas.length = r.roots.length) (len : r.roots.length = r.header.size.log2-1)
    (row : BatchBytes.readRow (checked passed).q (encoding (checked passed)).cast proof = some (r.claim,b))
    (blocks : BatchBytes.many BatchBytes.block (r.header.size.log2-1-1) b = some (ds,d))
    (roots : r.roots = r.header.initial :: ds)
    (term : BatchBytes.readCell (checked passed).q (encoding (checked passed)).cast d = some (r.terminal,e))
    (parsed : BatchBytes.proof (checked passed).q (encoding (checked passed)).cast
      r.header.initial r.betas r.ids proof = some (decoded,tail)) :
    decoded.claim = r.claim ∧ schedule decoded.layers = r.roots.zip r.betas ∧
      terminal decoded.layers = r.terminal ∧ decoded.layers.rounds = r.header.size.log2-1 := by
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨⟨claim,rest⟩,read,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (row.symm.trans read))
  obtain ⟨⟨ds,rest⟩,read,more⟩ := Option.bind_eq_some_iff.mp more
  rw [same,len] at read
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (blocks.symm.trans read))
  obtain ⟨⟨c,rest⟩,read,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (term.symm.trans read))
  obtain ⟨⟨ls,rest⟩,read,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj done)
  obtain ⟨steps,final⟩ := layers_read read
  rw [← roots] at steps
  refine ⟨rfl,steps,final,?_⟩
  change ls.rounds = _
  rw [← (sizes ls r.ids).1,steps,List.length_zip,same,Nat.min_self,len]

theorem agree_prefix {decoded tail}
    (ok : derive hash fuel passed integer statement proof = .ok r)
    (parsed : BatchBytes.proof (checked passed).q (encoding (checked passed)).cast
      r.header.initial r.betas r.ids proof = some (decoded,tail)) :
    decoded.claim = r.claim ∧ schedule decoded.layers = r.roots.zip r.betas ∧
      terminal decoded.layers = r.terminal ∧ decoded.layers.rounds = r.header.size.log2-1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,row,blocks,roots,term,_⟩ := sources ok
  obtain ⟨same,len⟩ := derived_lengths ok
  exact agree_cells same len row blocks roots term parsed

theorem agree {decoded}
    (ok : derive hash fuel passed integer statement proof = .ok r)
    (parsed : Decodes passed r proof decoded) :
    decoded.claim = r.claim ∧ schedule decoded.layers = r.roots.zip r.betas ∧
      terminal decoded.layers = r.terminal ∧ decoded.layers.rounds = r.header.size.log2-1 :=
  agree_prefix ok (BatchBytes.exact_iff.mp parsed)

-- Include every hash call of the decoded batches. Declarations in the
-- complete history must be made before the corresponding challenges.
def Logged (valid : Proper hash) (hist : History) (r : Transcript (checked passed))
    (integer proof : Bytes) :=
  ∀ decoded, Decodes passed r proof decoded →
    LogLayers passed valid hist r.ids decoded.layers ∧
    Calls valid hist (trace passed r.header.size.log2) (kind integer r.header) r.header.table
      (paired decoded.layers.rounds r.ids) decoded.table

/-- The actual checked proof gives one observation on the tables fixed
    at first declaration. Root timing relative to challenge reads and
    completeness of the oracle history are external obligations. -/
theorem observed (ok : readChecked hash fuel passed integer statement proof = some r)
    (valid : Proper hash) (safe : Safe hist)
    (logged : Logged (passed:=passed) valid hist r integer proof) :
    CheckedPaths.Observed r.ids r.g r.shift (transcript passed hist r)
      (rows passed hist r integer) (r.header.size/4) r.outside r.claimAt r.weights true := by
  obtain ⟨derived,verified⟩ := checked_iff.mp ok
  obtain ⟨width,parsed,_⟩ := sources derived
  obtain ⟨lo,hi,power⟩ := parse_size parsed
  obtain ⟨_,_,half,cert,nz,_⟩ := NativeFri.domain ok
  rw [← half] at cert
  have low : 3 ≤ r.header.size.log2 := (Nat.le_log2 (by omega)).mpr lo
  have high : r.header.size.log2 ≤ 17 := by
    apply Nat.le_of_not_gt
    intro too
    have := (Nat.le_log2 (by omega : r.header.size ≠ 0)).mp (show 18 ≤ r.header.size.log2 by omega)
    omega
  unfold Transcript.valid BatchBytes.verify at verified
  split at verified
  · contradiction
  rename_i decoded read
  obtain ⟨calls,tableCalls⟩ := logged decoded read
  obtain ⟨claim,steps,last,len⟩ := agree (decoded:=decoded) derived read
  have size : decoded.layers.rounds+1 = r.header.size.log2 := by omega
  simp only [Bool.and_eq_true,decide_eq_true_eq] at verified
  obtain ⟨⟨layers,raw⟩,checks⟩ := verified
  have c : r.g^(2^decoded.layers.rounds : Nat) = -1 := by rw [len]; exact cert
  refine ⟨decoded.layers.openings r.ids,decoded.table.index (paired decoded.layers.rounds r.ids),
    ?_,?_,?_⟩
  · rw [transcript,← steps,← last]
    exact auth safe (by omega) c nz calls layers
  · rw [(sizes decoded.layers r.ids).2]
    have height : (trace passed r.header.size.log2).height = decoded.layers.rounds+1 :=
      (Nat.min_eq_left high).trans size.symm
    apply calls_match safe _ _ tableCalls
    · unfold BatchBytes.Proof.raw at raw
      rw [trace_eq valid high power.symm,wrap_eq valid width parsed,size] at raw
      rw [Format.schema_height,height,size]
      exact raw
    · rw [Format.schema_height,height,Nat.pow_succ']
      exact Coset.distinct c (checked_odd passed) nz
    · rw [Format.schema_height,height]
      exact paired_range _ _
  · have eq : decoded.claimAt = r.claimAt := by
      funext j
      cases j <;> simp [BatchBytes.Proof.claimAt,Transcript.claimAt,Extraction.column,claim]
    rw [← eq]
    exact checks.symm

#print axioms stable
#print axioms auth
#print axioms derived_lengths
#print axioms agree
#print axioms lengths
#print axioms observed
end No.NativeMerkle
