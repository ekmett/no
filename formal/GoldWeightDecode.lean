import GoldEarlyAgenda
import GoldJournal

/- One joint XOF exposure for all 177 early coefficients. First split
   off exhaustion. In the success fiber the history advances by one
   accepted cubic element, not by a fixed physical byte offset. -/
namespace No.GoldWeightDecode
open Classical Encoding GoldAgenda GoldJournal LinkedRetry GoldEarlyAgenda
open GoldCubic (E)
open Batch (Col)
open GoldSampler (history reached challenges)
noncomputable section

def raw (msg : Bytes) (r : Reply) := r .blake msg (8*1024)

def key (msg : Bytes) (k : Nat) : Key := ⟨.blake,msg,k⟩

def FreshFrom {p : Parameters} (h : Cache p) (msg : Bytes) (n : Nat) :=
  ∀ d ∈ h, ∀ i ≥ n, d.key ≠ key msg i

variable {Ω : Type} {s : List Ω} {read : Ω → Reply}
  {p : Parameters} {h : Cache p} {keys : NativeRaw.Support}
  {msg : Bytes} {xs : List E} {rest z : List Stage}

private theorem part (s : List Ω) (bs : Ω → Bytes) (past : List E) (m : Nat) (a : E) :
    NativeRaw.part (history s bs past (m+1)) (GoldSampler.next past ∘ bs) a =
      history s bs (past ++ [a]) m := by
  rw [NativeRaw.part,history,history,List.filter_filter]
  apply List.filter_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  simp [GoldSampler.issued,and_comm]

private def remaining (msg : Bytes) (past : List E) (xs : List E)
    (u : Col E) (cols : List (Col E)) (h : Cache p) (r : Reply) :=
  let series := (challenges (past.length + cols.length) (raw msg r)).getD []
  let terms := cols.zip (series.drop past.length)
  (weights p .early (fun i => key msg (i+past.length)) xs u terms).reverse ++ h

private theorem after {past : List E} {v : Col E} {cols : List (Col E)} {ω : Ω}
    (hit : ω ∈ history s (raw msg ∘ read) past (cols.length+1))
    (u : Col E) (a : E) (eq : GoldSampler.next past (raw msg (read ω)) = a) :
    remaining msg past xs u (v::cols) h (read ω) =
      remaining msg (past ++ [a]) xs (Batch.mix u v a) cols
        (.issued (key msg past.length) (.weight .early xs u v cols) a :: h) (read ω) := by
  obtain ⟨ys,got,len,_,atPos⟩ := GoldSampler.returned (more:=cols.length)
    (bs:=raw msg ∘ read) (past:=past) hit
  simp only [Function.comp_apply,eq] at got atPos
  have room : past.length < ys.length := by omega
  rw [List.getElem?_eq_getElem room] at atPos
  have item := Option.some.inj atPos
  have span : (past ++ [a]).length + cols.length = past.length + (cols.length+1) := by
    simp; omega
  have colsEq : (cols.zip (ys.drop (past.length+1))).map Prod.fst = cols :=
    List.map_fst_zip (by rw [List.length_drop]; omega)
  have shift : (fun i => key msg (i+1+past.length)) =
      fun i => key msg (i+(past.length+1)) := by
    funext i; congr 1; omega
  unfold remaining
  simp only [List.length_cons,span,got,Option.getD_some]
  rw [List.drop_eq_getElem_cons room,item,List.zip_cons_cons,weights,colsEq,shift]
  simp only [List.length_append,List.length_singleton,List.reverse_cons,List.append_assoc,
    List.singleton_append,Nat.zero_add]

private theorem issue (owned : (.blake,msg) ∈ keys)
    (uniform : GoldSampler.Uniform s (raw msg ∘ read) 1024)
    (den : p.N = Goldilocks.p^3) (dom : Extraction.Domain (p.rows .early) xs)
    (output : Reply → Cache p) (left : Reply → List Stage) (rest : List Stage)
    (cols : List (Col E)) (past : List E) (u : Col E)
    (spent : z.Perm (List.replicate cols.length (.weight .early) ++ rest))
    (empty : cols = [] → z = rest) (new : FreshFrom h msg past.length)
    (finish : ∀ ω ∈ history s (raw msg ∘ read) past cols.length,
      output (read ω) = remaining msg past xs u cols h (read ω) ∧ left (read ω) = rest) :
    Decode read keys output left (history s (raw msg ∘ read) past cols.length)
      h z := by
  induction cols generalizing past u h z with
  | nil =>
    rw [empty rfl]
    apply Decode.done
    intro ω mem
    simpa only [remaining,List.zip_nil_left,weights,List.reverse_nil,List.nil_append] using
      finish ω mem
  | cons v cols ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append] at spent
    apply Decode.issue (key msg past.length) (.weight .early xs u v cols)
      (GoldSampler.next past ∘ raw msg) owned
      (fun d m => new d m _ (Nat.le_refl _)) spent
      (uniform.weight den past cols.length dom u v cols)
    intro a
    change Decode read keys output left (NativeRaw.part (history s (raw msg ∘ read) past
      (cols.length+1)) (GoldSampler.next past ∘ raw msg ∘ read) a) _ _
    rw [part s (raw msg ∘ read) past cols.length a]
    apply ih (past ++ [a]) (Batch.mix u v a) (List.Perm.refl _) (by rintro rfl; rfl)
    · intro d mem i ge
      simp only [List.length_append,List.length_singleton] at ge
      rcases List.mem_cons.mp mem with rfl | old
      · intro same
        have := congrArg Key.lane same
        change past.length = i at this
        omega
      · exact new _ old i (by omega)
    intro ω mem
    rw [← part] at mem
    obtain ⟨before,eq⟩ := NativeRaw.member.mp mem
    rw [← after before u a eq]
    exact finish ω before

def success (msg : Bytes) (r : Reply) := (challenges 177 (raw msg r)).isSome

def output (msg : Bytes) (xs : List E) (base : Col E) (cols : List (Col E))
    (h : Cache p) (r : Reply) :=
  let ws := (challenges 177 (raw msg r)).getD []
  (weights p .early (key msg) xs base (cols.zip ws)).reverse ++ h

def budget (rest : List Stage) := List.replicate 177 (.weight .early) ++ rest

def left (msg : Bytes) (z rest : List Stage) (r : Reply) :=
  if success msg r then rest else z

-- The failure branch makes no successful field query. On success
-- every previously accepted coefficient stays fixed when issuing
-- the next request, including the accumulated linear combination.
theorem decode (owned : (.blake,msg) ∈ keys)
    (uniform : GoldSampler.Uniform s (raw msg ∘ read) 1024)
    (den : p.N = Goldilocks.p^3) (dom : Extraction.Domain (p.rows .early) xs)
    (base : Col E) (cols : List (Col E)) (len : cols.length = 177)
    (new : FreshFrom h msg 0) (spent : z.Perm (budget rest)) :
    Decode read keys (output msg xs base cols h) (left msg z rest) s h z := by
  apply Decode.split (success msg)
  · have start : s.filter (fun ω => success msg (read ω)) =
        history s (raw msg ∘ read) [] cols.length := by
      simp [history,len,GoldSampler.starts,success]
    rw [start]
    apply issue owned uniform den dom _ _ rest cols [] base
      (by rw [len]; exact spent) (by intro e; simp [e] at len) new
    intro ω mem
    rw [← start] at mem
    have hit := (List.mem_filter.mp mem).2
    simp only [remaining,List.length_nil,Nat.add_zero,Nat.zero_add,len,List.drop_zero,
      output,left,hit,if_true]
    trivial
  · apply Decode.done
    intro ω mem
    have no : success msg (read ω) = false := by simpa using (List.mem_filter.mp mem).2
    have fail : challenges 177 (raw msg (read ω)) = none := by
      simpa [success] using no
    simp [output,left,no,fail,weights]

variable {hashes : Ω → NativeFri.Suite} {ω : Ω} {ctx : Bytes}
  {roots : GoldTables.Roots} {ws : List E}

theorem observed_raw (owned : (.blake,msg) ∈ keys) (ω : Ω) :
    raw msg (observe hashes keys ω) = (hashes ω).b3 msg (8*1024) := by
  simp only [raw,observe,if_pos owned,NativeJoint.stream]

-- The successful output is precisely the chronological prefix of
-- the early agenda, stored newest first as required by the journal.
theorem issued (owned : (.blake,weightInput ctx roots) ∈ keys)
    (got : GoldMix.weights (hashes ω).b3 ctx roots = some ws)
    (xs : List E) (base : Col E) (cols : List (Col E)) (h : Cache p) (z rest : List Stage) :
    let msg := weightInput ctx roots
    let reply := observe hashes keys ω
    output msg xs base cols h reply =
      (weights p .early (weightKey ctx roots) xs base (cols.zip ws)).reverse ++ h ∧
      left msg z rest reply = rest := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,success,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  change challenges 177 ((hashes ω).b3 (weightInput ctx roots) (8*1024)) = some ws at success
  dsimp only [output,left,GoldWeightDecode.success]
  rw [observed_raw owned,success]
  exact ⟨rfl,rfl⟩

open NativeWorld (Tape pool)
variable {support used : NativeRaw.Support} {horizon : Nat} {tapes : List Tape}

theorem native
    (prior : GoldBlind.Scoped NativeWorld.hashes (pool support horizon) tapes used)
    (allowed : (.blake,msg) ∈ support) (unseen : (.blake,msg) ∉ used)
    (room : 8*1024 ≤ horizon*32) (owned : (.blake,msg) ∈ keys)
    (den : p.N = Goldilocks.p^3) (dom : Extraction.Domain (p.rows .early) xs)
    (base : Col E) (cols : List (Col E)) (len : cols.length = 177)
    (new : FreshFrom h msg 0) (spent : z.Perm (budget rest)) :
    Decode (observe NativeWorld.hashes keys) keys (output msg xs base cols h) (left msg z rest)
      tapes h z := by
  apply decode owned _ den dom base cols len new spent
  rw [show raw msg ∘ observe NativeWorld.hashes keys =
        fun ω => (NativeWorld.hashes ω).b3 msg (8*1024) from funext (observed_raw owned)]
  exact GoldSampler.native allowed room (prior _ _ unseen)

-- Instantiate the real 177 entries and their late-statement-specific
-- coefficients. The mask, roots and public statement precede the XOF.
theorem early {w : Nat} (fit : EarlyGeometry.depth w ≤ 30)
    (height : p.early = 2^EarlyGeometry.depth w)
    (den : p.N = Goldilocks.p^3)
    (prior : GoldBlind.Scoped NativeWorld.hashes (pool support horizon) tapes used)
    (allowed : (.blake,weightInput ctx roots) ∈ support)
    (unseen : (.blake,weightInput ctx roots) ∉ used)
    (room : 8*1024 ≤ horizon*32) (owned : (.blake,weightInput ctx roots) ∈ keys)
    (pre : GoldTables.Prefixes) (st : GoldMix.Spec)
    (new : FreshFrom h (weightInput ctx roots) 0) (spent : z.Perm (budget rest)) :
    let msg := weightInput ctx roots
    let xs := Combined.domain (EarlyGeometry.pairs GoldMerkle.enc w)
    let mask := GoldTables.maskAt w fit pre roots
    let cols := GoldMix.terms w st (GoldMix.committed w fit pre roots)
    Decode (observe NativeWorld.hashes keys) keys (output msg xs mask cols h)
      (left msg z rest) tapes h z := by
  intro msg xs mask cols
  apply native prior allowed unseen room owned den _ mask cols (GoldMix.term_count ..) new spent
  change Extraction.Domain p.early xs
  rw [height]
  exact EarlyGeometry.domain GoldMerkle.enc w fit

#print axioms decode
#print axioms issued
#print axioms native
#print axioms early
end
end No.GoldWeightDecode
