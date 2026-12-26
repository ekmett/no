import GoldPaths
import GoldXof
import GoldBatchAgenda

/- Recover the early requests from the actual successful byte reads.
   One XOF supplies all 177 weights, one new XOF supplies each fold,
   and the terminal block retains the order of all 512 path indices. -/
namespace No.GoldEarlyAgenda
open Encoding
open GoldCubic (E)
open GoldTables (Packet Roots Prefixes)
open GoldMerkle (cubic enc point)
open GoldFri (Layer)
open EarlyGeometry (depth outer)
open LinkedRetry GoldAgenda
open Batch (Col)
noncomputable section

variable {hash : NativeFri.Suite} {p : Parameters} {log : History p}
  {pre : Prefixes} {r : Roots} {pkt : Packet} {ctx opening : Bytes}
  {reserve : Nat} {st : GoldMix.Spec}

def weightInput (ctx : Bytes) (r : Roots) :=
  GoldMix.seed ctx r ++ "weights".toUTF8.data.toList

def cursor (raw : Bytes) (i : Nat) := (GoldSampler.results (GoldSampler.words raw))[i]?

theorem sampled {ws : List E} (hit : GoldMix.weights hash.b3 ctx r = some ws) :
    let raw := hash.b3 (weightInput ctx r) (8*1024)
    raw.length = 8*1024 ∧ ws.length = 177 ∧
      ∀ i a, ws[i]? = some a → cursor raw i = some a := by
  obtain ⟨_,size,next⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨xs,read,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,len,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  intro raw
  have n : ws.length = 177 := by simpa [guard] using len
  refine ⟨by simpa [guard,raw,weightInput] using size,n,?_⟩
  intro i a atI
  have lt : i < 177 := by rw [← n]; exact (List.getElem?_eq_some_iff.mp atI).choose
  change GoldSampler.challenges 177 raw = some ws at read
  unfold GoldSampler.challenges at read
  dsimp only at read
  split at read
  · cases read
    simpa [List.getElem?_take,lt,cursor] using atI
  · contradiction

def foldInput (state : Bytes) (root : MerklePrefix.Pin) := state ++ root.val

def finish : Bytes → List Layer → Bytes
  | state,[] => state
  | state,(root,beta)::tail => finish (foldInput state root ++ cubic.emit beta) tail

def FoldsRead (hash : GoldFri.Hash) : Bytes → List Layer → Prop
  | _,[] => True
  | state,(root,beta)::tail =>
    let msg := foldInput state root
    let raw := hash msg (8*256)
    raw.length = 8*256 ∧ GoldSampler.challenge raw = some beta ∧
    FoldsRead hash (msg ++ cubic.emit beta) tail

private theorem serialized {b state final rest : Bytes} {layers : List Layer} {d : Nat}
    (hit : GoldFri.rounds hash.b3 d state b = some (layers,final,rest)) :
    layers.length = d ∧ b = layers.flatMap (fun x => x.1.val) ++ rest ∧
    FoldsRead hash.b3 state layers ∧ finish state layers = final := by
  induction d generalizing b state layers with
  | zero =>
    simp only [GoldFri.rounds,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    exact ⟨rfl,rfl,trivial,rfl⟩
  | succ d ih =>
    obtain ⟨⟨root,tail⟩,block,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,size,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨beta,betaEq,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨⟨ls,f,t⟩,sub,done⟩ := Option.bind_eq_some_iff.mp next
    cases done
    obtain ⟨len,equal,reads,last⟩ := ih sub
    obtain ⟨sz,same⟩ := BatchBytes.block_iff.mp block
    have pin : (NativeMerkle.pin root).val = root := by simp [NativeMerkle.pin,sz]
    refine ⟨by simp [len],by simp [same,equal,pin],?_⟩
    rw [FoldsRead,finish,foldInput,pin]
    exact ⟨⟨by simpa [guard] using size,betaEq,reads⟩,last⟩

def start (hash : NativeFri.Suite) (w : Nat) (ctx : Bytes) (r : Roots) :=
  GoldFri.start (GoldMix.context hash.b3 ctx r) (2^depth w) (depth w+1)

def pathInput (state : Bytes) (pkt : Packet) :=
  finish state pkt.fri.commitments ++ cubic.emit pkt.fri.terminal

-- No validity, prior binding or sampling hypothesis is needed to
-- recover the exact byte inputs of these calls.
theorem inputs (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt) :
    let w := GoldMix.width reserve st
    let state := start hash w ctx r
    let stream := hash.b3 (pathInput state pkt) (512*4)
    depth w ≤ 30 ∧ (∃ ws, GoldMix.weights hash.b3 ctx r = some ws) ∧
    pkt.fri.commitments.length = depth w+1 ∧
    FoldsRead hash.b3 state pkt.fri.commitments ∧
    ∃ rest words,
      opening = pkt.fri.commitments.flatMap (fun x => x.1.val) ++
        (cubic.emit pkt.fri.terminal ++ rest) ∧
      BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) stream = some words ∧
      pkt.fri.draws = CheckedPaths.picked (depth w+1) words := by
  obtain ⟨⟨c,f⟩,setup,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨candidate,table,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨small,_,rfl,ws,got,_⟩ := GoldMix.prepared setup
  obtain ⟨⟨fri,s⟩,prefixRead,rest⟩ := Option.bind_eq_some_iff.mp table
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨endState,b,more,words,layers,term,block,indices,_⟩ := GoldFri.queries prefixRead
  intro w state stream
  rw [Nat.log2_two_pow] at layers indices
  obtain ⟨len,bytes,folds,final⟩ := serialized (hash:=hash) layers
  rw [cubic.read_iff.mp term] at bytes
  rw [← final] at block
  exact ⟨(EarlyGeometry.fits _).mpr (by unfold w; omega),⟨ws,got⟩,len,folds,
    more,words,bytes,block,indices⟩

def weightKey (ctx : Bytes) (r : Roots) (i : Nat) : Key :=
  ⟨.blake,weightInput ctx r,i⟩

def foldKey : Bytes → List Layer → Nat → Key
  | msg,[],_ => ⟨.blake,msg,0⟩
  | state,(root,_)::_,0 => ⟨.blake,foldInput state root,0⟩
  | state,(root,beta)::tail,i+1 => foldKey (foldInput state root ++ cubic.emit beta) tail i

-- Use the actual weights, scalar oracle commitments, and terminal
-- block. On a successful read neither fallback can be reached.
def draws (p : Parameters) (hash : NativeFri.Suite) (pre : Prefixes) (r : Roots)
    (pkt : Packet) (ctx : Bytes) (reserve : Nat) (st : GoldMix.Spec) : List (Draw p) :=
  let w := GoldMix.width reserve st
  if fit : depth w ≤ 30 then
    let ws := (GoldMix.weights hash.b3 ctx r).getD []
    let state := start hash w ctx r
    let path := pathInput state pkt
    let g := outer enc w
    batch p .early (weightKey ctx r) (foldKey state pkt.fri.commitments) ⟨.blake,path,0⟩
      (EarlyGeometry.pairs enc w) g GoldFri.shift (GoldTables.maskAt w fit pre r)
      ((GoldMix.terms w st (GoldMix.committed w fit pre r)).zip ws)
      (GoldFri.transcript pre.folds pkt.fri.terminal pkt.fri.commitments g GoldFri.shift)
      (LinkedDraw.reply (depth w+1) g GoldFri.shift (hash.b3 path (512*4)))
  else []

theorem calls (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt)
    (recorded : Recorded log (draws p hash pre r pkt ctx reserve st)) :
    GoldPaths.EarlyCalls hash log pre r pkt ctx reserve st := by
  obtain ⟨fit,_,_,_,_,words,_,block,indices⟩ := inputs read
  intro good ws got
  unfold draws at recorded
  dsimp only at recorded
  rw [dif_pos fit,got,Option.getD_some] at recorded
  unfold LinkedDraw.reply at recorded
  rw [LinkedDraw.indices_eq block,← indices] at recorded
  exact GoldAgenda.calls recorded

-- Decode at the serialized address. The vector lane counts accepted
-- cubic triples. Rejected words still advance the XOF cursor.
inductive Decoded (hash : NativeFri.Suite) {p : Parameters} : Draw p → Prop where
  | weight {msg : Bytes} {i : Nat} {a : E} {xs : List E} {u v rest} :
      i < 177 → (hash.b3 msg (8*1024)).length = 8*1024 →
      cursor (hash.b3 msg (8*1024)) i = some a →
      Decoded hash (.issued ⟨.blake,msg,i⟩ (.weight .early xs u v rest) a)
  | fold {msg : Bytes} {a : E} {xs : List E} {v d} :
      (hash.b3 msg (8*256)).length = 8*256 →
      GoldSampler.challenge (hash.b3 msg (8*256)) = some a →
      Decoded hash (.issued ⟨.blake,msg,0⟩ (.fold .early xs v d) a)
  | paths {msg : Bytes} {d : Nat} {g z : E} {t v words} :
      BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
        (hash.b3 msg (512*4)) = some words →
      Decoded hash (.issued ⟨.blake,msg,0⟩
        (.paths .early (Coset.points (2^d) g z) t v)
        (LinkedDraw.reply d g z (hash.b3 msg (512*4))))

private theorem weight_reads {key : Nat → Key} {ws : List E} (xs : List E)
    (base : Col E) (cols : List (Col E))
    (each : ∀ i a, ws[i]? = some a → ∀ (u v : Col E) rest,
      Decoded (p:=p) hash (.issued (key i) (.weight .early xs u v rest) a)) :
    ∀ d ∈ weights p .early key xs base (cols.zip ws), Decoded hash d := by
  induction ws generalizing key base cols with
  | nil => simp [weights]
  | cons a ws ih =>
    cases cols with
    | nil => simp [weights]
    | cons v cols =>
      rw [List.zip_cons_cons,weights,List.forall_mem_cons]
      exact ⟨each 0 a rfl _ _ _,ih (key:=fun i => key (i+1)) _ _
        (fun i b hit => each (i+1) b hit)⟩

private theorem fold_reads {state : Bytes} {layers : List Layer}
    (read : FoldsRead hash.b3 state layers)
    (pre : Nat → MerklePrefix.History) (terminal g z : E) :
    ∀ d ∈ folds p .early (foldKey state layers) g z
      (GoldFri.transcript pre terminal layers g z), Decoded hash d := by
  induction layers generalizing state g z with
  | nil => simp [GoldFri.transcript,folds]
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    obtain ⟨size,ok,next⟩ := read
    rw [GoldFri.transcript]
    split
    · rw [folds,List.forall_mem_cons]
      exact ⟨.fold size ok,ih next _ _⟩
    · simp [folds]

theorem decoded (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt) :
    ∀ d ∈ draws p hash pre r pkt ctx reserve st, Decoded hash d := by
  obtain ⟨fit,⟨ws,got⟩,_,folds,_,_,_,block,_⟩ := inputs read
  obtain ⟨size,len,atPos⟩ := sampled (hash:=hash) got
  unfold draws
  dsimp only
  rw [dif_pos fit,got,Option.getD_some,batch,List.forall_mem_append,List.forall_mem_append]
  refine ⟨⟨weight_reads _ _ _ ?_,fold_reads folds _ _ _ _⟩,?_⟩
  · intro i a eq u v rest
    have lt : i < 177 := by rw [← len]; exact (List.getElem?_eq_some_iff.mp eq).choose
    exact .weight lt size (atPos i a eq)
  · intro d mem
    obtain rfl := List.mem_singleton.mp mem
    rw [EarlyGeometry.pairs,← Nat.pow_succ']
    exact .paths block

private theorem weight_keys (key : Nat → Key) (xs : List E)
    (base : Col E) (ws : List (Col E × E)) :
    (weights p .early key xs base ws).map Draw.key = (List.range ws.length).map key := by
  induction ws generalizing key base with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨v,a⟩ := w
    rw [weights,List.map_cons,ih,List.length_cons,List.range_succ_eq_map,
      List.map_cons,List.map_map]
    rfl

private theorem fold_keys (state : Bytes) (layers : List Layer)
    (fit : layers.length ≤ 31)
    (pre : Nat → MerklePrefix.History) (terminal g z : E) :
    (folds p .early (foldKey state layers) g z
      (GoldFri.transcript pre terminal layers g z)).map Draw.key =
    (List.range layers.length).map (foldKey state layers) := by
  induction layers generalizing state g z with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    rw [List.length_cons] at fit
    rw [GoldFri.transcript,dif_pos (by omega),folds,List.map_cons,List.length_cons,
      List.range_succ_eq_map,List.map_cons,List.map_map]
    exact congrArg (List.cons _) (ih (foldInput state root ++ cubic.emit beta)
      (by omega) _ _)

-- The stream cursor counts 177 successive outputs without skipping
-- or reusing a lane. Then come all fold roots and a single path block.
theorem keys (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt) :
    let w := GoldMix.width reserve st
    let state := start hash w ctx r
    (draws p hash pre r pkt ctx reserve st).map Draw.key =
      (List.range 177).map (weightKey ctx r) ++
      (List.range (depth w+1)).map (foldKey state pkt.fri.commitments) ++
      [⟨.blake,pathInput state pkt,0⟩] := by
  obtain ⟨fit,⟨ws,got⟩,len,_⟩ := inputs read
  have count := (sampled (hash:=hash) got).2.1
  intro w state
  have bound : pkt.fri.commitments.length ≤ 31 := by omega
  unfold draws
  dsimp only
  rw [dif_pos fit,got,Option.getD_some,batch,List.map_append,List.map_append,
    weight_keys,fold_keys _ _ bound,List.length_zip,GoldMix.term_count,count,len]
  rfl

#print axioms inputs
#print axioms decoded
#print axioms keys
#print axioms calls
end
end No.GoldEarlyAgenda
