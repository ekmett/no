import GoldWeightDecode
import GoldPathDecode
import GoldTableHistory

/- Early registry entries contain only finite public data. A fresh
   answer and the declaration-time oracles determine their effects.
   Later observations in the common log preserve each effect. -/
namespace No.GoldEarlyRegistry
open Encoding GoldAgenda GoldEarlyAgenda
open GoldJournal (Reply observe)
open GoldCubic (E)
open GoldTables (Roots Packet)
open GoldMerkle (enc cubic)
open MerklePrefix (Pin Event)
open GoldTableHistory (prefixes)
open EarlyGeometry (depth outer)
open LinkedRetry (Parameters)
noncomputable section
abbrev Tree := MerklePrefix.History

abbrev Triple := Nat × Nat × Nat
def pack (v : GoldRate.Axis → Nat) : Triple := (v .x,v .y,v .z)
def select (t : Triple) : GoldRate.Axis → Nat
  | .x => t.1
  | .y => t.2.1
  | .z => t.2.2

theorem select_pack (f : GoldRate.Axis → Nat) (i : GoldRate.Axis) :
    select (pack f) i = f i := by cases i <;> rfl

-- Values of the coefficient functions beyond the public width are
-- irrelevant to the AIR. Store no such values in the registry.
structure Statement where
  q : Nat
  y : Triple
  rows : List Triple

def publicData (s : GoldMix.Spec) : Statement :=
  ⟨s.q,pack s.reply,(List.range s.bytes).map (fun i => pack fun a => s.coeff a i)⟩

def Statement.spec (s : Statement) : GoldMix.Spec :=
  ⟨s.rows.length,s.q,fun a i => select (s.rows[i]?.getD (0,0,0)) a,select s.y⟩

theorem terms (s : GoldMix.Spec) (w : Nat) (v : EarlyRows.Column GoldRate.Axis → Batch.Col E) :
    GoldMix.terms w (publicData s).spec v = GoldMix.terms w s v := by
  have len : (publicData s).spec.bytes = s.bytes := by simp [publicData,Statement.spec]
  have eq (a : GoldRate.Axis) (j : Fin 8) :
      EarlyRows.weight enc (publicData s).spec a j = EarlyRows.weight enc s a j := by
    funext i
    rw [EarlyRows.weight,EarlyRows.weight,len]
    by_cases hi : i < s.bytes
    · simp [publicData,Statement.spec,hi,select_pack]
    · simp only [if_neg hi]
  have same : EarlyMasked.residual enc (publicData s).spec (depth w) (EarlyGeometry.h enc w) =
      EarlyMasked.residual enc s (depth w) (EarlyGeometry.h enc w) := by
    funext j x u v
    cases j <;> simp only [EarlyMasked.residual,eq,len]
    all_goals simp [publicData,Statement.spec,select_pack]
  rw [GoldMix.terms,GoldMix.terms,same]

structure Base where
  w : Nat
  fit : depth w ≤ 30
  data : Statement
  table : Roots

inductive Descriptor (p : Parameters) where
  | weight (msg : Bytes) (b : Base)
  | fold (msg : Bytes) (k : Nat) (root : Pin) (g z : E)
  | paths (msg : Bytes) (b : Base) (ws : List E) (layers : List GoldFri.Layer) (terminal : E)

variable {p : Parameters}

def inputs : Descriptor p → NativeRaw.Support
  | .weight msg _ | .fold msg .. | .paths msg .. => [(.blake,msg)]

def Base.roots (b : Base) : List Pin :=
  b.table.first :: b.table.last :: b.table.mask.toList

def roots : Descriptor p → List Pin
  | .weight _ b => b.roots
  | .fold _ _ root _ _ => [root]
  | .paths _ b _ layers _ => b.roots ++ layers.map Prod.fst

def Base.pairs (b : Base) := EarlyGeometry.pairs enc b.w

def Base.cols (b : Base) (tree : Tree) :=
  GoldMix.terms b.w b.data.spec (GoldMix.committed b.w b.fit (prefixes tree) b.table)

def Base.mask (b : Base) (tree : Tree) :=
  GoldTables.maskAt b.w b.fit (prefixes tree) b.table

def layer (k : Nat) (root : Pin) (g z : E) (tree : Tree) : E → E :=
  if fit : k+2 ≤ 32 then GoldMerkle.oracle cubic (k+2) fit tree root g z else fun _ => 0

def added (d : Descriptor p) (tree : Tree) (r : Reply) : List (Draw p) :=
  match d with
  | .weight msg b =>
    GoldWeightDecode.output msg (Combined.domain b.pairs) (b.mask tree) (b.cols tree) [] r
  | .fold msg k pin g z =>
    GoldPathDecode.update msg (Coset.points (2*2^k) g z) (layer k pin g z tree)
      (2^k-1) [] r
  | .paths msg b ws layers terminal =>
    let g := outer enc b.w
    let t := GoldFri.transcript (prefixes tree).folds terminal layers g GoldFri.shift
    let v := Batch.sum (b.mask tree) ((b.cols tree).zip ws)
    [.issued ⟨.blake,msg,0⟩ (.paths .early b.pairs t v)
      (GoldPathDecode.paths msg (depth b.w+1) g GoldFri.shift r)]

private theorem stableBase (b : Base) (tree later : Tree)
    (decl : ∀ pin ∈ b.roots, Event.declare pin ∈ tree) :
    b.cols (later ++ tree) = b.cols tree ∧ b.mask (later ++ tree) = b.mask tree := by
  have first := decl b.table.first List.mem_cons_self
  have last := decl b.table.last (List.mem_cons_of_mem _ List.mem_cons_self)
  constructor
  · simp only [Base.cols,GoldMix.committed,prefixes,GoldTables.stable first later,
      GoldTables.stable last later]
  · unfold Base.mask GoldTables.maskAt
    cases eq : b.table.mask with
    | none => rfl
    | some root =>
      have seen := decl root (by simp [Base.roots,eq])
      exact GoldTables.stable seen later _ _ _ _ _

private theorem issued (tree later : Tree) (ls : List GoldFri.Layer)
    (decl : ∀ pin ∈ ls.map Prod.fst, Event.declare pin ∈ tree) :
    GoldFri.Issued (prefixes tree).folds (later ++ tree) ls := by
  induction ls with
  | nil => trivial
  | cons head tail ih =>
    obtain ⟨pin,beta⟩ := head
    rw [List.map_cons,List.forall_mem_cons] at decl
    exact ⟨⟨later,rfl⟩,decl.1,ih decl.2⟩

theorem stable (d : Descriptor p) (tree : Tree) (r : Reply) (later : Tree)
    (decl : ∀ pin ∈ roots d, Event.declare pin ∈ tree) :
    added d (later ++ tree) r = added d tree r := by
  cases d with
  | weight msg b =>
    have eq := stableBase b tree later decl
    rw [added,added,eq.1,eq.2]
  | fold msg k pin g z =>
    have old : GoldTables.Declared tree (later ++ tree) pin :=
      ⟨⟨later,rfl⟩,decl _ List.mem_cons_self⟩
    simp only [added,layer,GoldTableHistory.stable old]
  | paths msg b ws ls y =>
    rw [roots,List.forall_mem_append] at decl
    have eq := stableBase b tree later decl.1
    have oracle := GoldTableHistory.folds (issued tree later ls decl.2) y (outer enc b.w) GoldFri.shift
    simp only [added,eq.1,eq.2,oracle]

-- Each fold request uses the state through its root, excluding that
-- root's response. Only the child state absorbs the current response.
def foldRequests (p : Parameters) :
    Bytes → E → E → List GoldFri.Layer → List (Descriptor p)
  | _,_,_,[] => []
  | state,g,z,(root,beta)::tail =>
    let msg := foldInput state root
    .fold msg tail.length root g z ::
      foldRequests p (msg ++ cubic.emit beta) (g*g) (z*z) tail

def requests (p : Parameters) (hash : NativeFri.Suite) (r : Roots) (pkt : Packet)
    (ctx : Bytes) (reserve : Nat) (st : GoldMix.Spec) : List (Descriptor p) :=
  let w := GoldMix.width reserve st
  if fit : depth w ≤ 30 then
    let b : Base := ⟨w,fit,publicData st,r⟩
    let state := GoldEarlyAgenda.start hash w ctx r
    let ws := (GoldMix.weights hash.b3 ctx r).getD []
    let ls := pkt.fri.commitments
    .weight (weightInput ctx r) b ::
      (foldRequests p state (outer enc w) GoldFri.shift ls ++
        [.paths (pathInput state pkt) b ws ls pkt.fri.terminal])
  else []

variable {hash : NativeFri.Suite} {tree : Tree}
  {r : Roots} {pkt : Packet} {ctx opening : Bytes} {reserve : Nat} {st : GoldMix.Spec}

private theorem bound (tree : Tree) (terminal g z : E) (ls : List GoldFri.Layer)
    (fit : ls.length ≤ 31) :
    Sampling.bound (GoldFri.transcript (prefixes tree).folds terminal ls g z) =
      2^ls.length - 1 := by
  induction ls generalizing g z with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    rw [List.length_cons] at fit
    rw [GoldFri.transcript,dif_pos (by omega),Sampling.bound,ih _ _ (by omega),
      List.length_cons,Nat.pow_succ]
    have := Nat.two_pow_pos tail.length
    omega

private theorem fold_covered {state : Bytes} {ls : List GoldFri.Layer}
    (read : FoldsRead hash.b3 state ls) (fit : ls.length ≤ 31)
    (g z terminal : E) (a : Draw p)
    (mem : a ∈ folds p .early (foldKey state ls) g z
      (GoldFri.transcript (prefixes tree).folds terminal ls g z)) :
    ∃ d ∈ foldRequests p state g z ls,
      a ∈ added d tree (observe (fun _ : Unit => hash) (inputs d) ()) := by
  induction ls generalizing state g z with
  | nil => simp [GoldFri.transcript,folds] at mem
  | cons head tail ih =>
    obtain ⟨root,beta⟩ := head
    obtain ⟨_,answer,next⟩ := read
    rw [List.length_cons] at fit
    have ok : tail.length+2 ≤ 32 := by omega
    rw [GoldFri.transcript,dif_pos ok,folds] at mem
    rw [foldRequests]
    rcases List.mem_cons.mp mem with rfl|mem
    · refine ⟨_,List.mem_cons_self,?_⟩
      rw [added,GoldPathDecode.update]
      simp only [inputs,GoldPathDecode.beta,observe,List.mem_singleton,if_true,NativeJoint.stream,
        answer,bound tree terminal _ _ tail (by omega),layer,dif_pos ok,foldKey,
        GoldPathDecode.key,show 2^tail.length-1+1 = 2^tail.length by
          have := Nat.two_pow_pos tail.length;omega]
      rfl
    · obtain ⟨d,inTail,hit⟩ := ih next (by omega) (g*g) (z*z) mem
      exact ⟨d,List.mem_cons_of_mem _ inTail,hit⟩

theorem covered (read : GoldMix.readChecked hash.b3 reserve st ctx r opening = some pkt)
    (a : Draw p) (mem : a ∈ draws p hash (prefixes tree) r pkt ctx reserve st) :
    ∃ d ∈ requests p hash r pkt ctx reserve st,
      a ∈ added d tree (observe (fun _ : Unit => hash) (inputs d) ()) := by
  obtain ⟨fit,⟨ws,got⟩,len,readFold,_⟩ := GoldEarlyAgenda.inputs read
  let w := GoldMix.width reserve st
  let b : Base := ⟨w,fit,publicData st,r⟩
  have eq : b.cols tree = GoldMix.terms w st (GoldMix.committed w fit (prefixes tree) r) :=
    terms st w _
  unfold draws at mem
  unfold requests
  dsimp only at mem ⊢
  rw [dif_pos fit,got,Option.getD_some,batch] at mem
  rw [dif_pos fit,got,Option.getD_some]
  rcases List.mem_append.mp mem with left | right
  · rcases List.mem_append.mp left with weightsHit | foldsHit
    · refine ⟨_,List.mem_cons_self,?_⟩
      have hit := (GoldWeightDecode.issued (p:=p) (hashes:=fun _ : Unit => hash) (ω:=())
        (keys:=[(.blake,weightInput ctx r)]) List.mem_cons_self got
        (Combined.domain b.pairs) (b.mask tree) (b.cols tree) [] [] []).1
      change a ∈ GoldWeightDecode.output (weightInput ctx r) (Combined.domain b.pairs)
        (b.mask tree) (b.cols tree) [] _
      rw [inputs,hit,List.append_nil,List.mem_reverse,eq]
      exact weightsHit
    · obtain ⟨d,hd,added⟩ := fold_covered (p:=p) (tree:=tree) (hash:=hash)
        readFold (by omega) _ _ _ a foldsHit
      exact ⟨d,List.mem_cons_of_mem _ (List.mem_append_left _ hd),added⟩
  · refine ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self),?_⟩
    obtain rfl := List.mem_singleton.mp right
    rw [added]
    simp only [inputs,GoldPathDecode.paths,observe,List.mem_singleton,if_true,NativeJoint.stream]
    unfold Base.cols
    dsimp only
    rw [terms]
    rfl

#print axioms stable
#print axioms covered
end
end No.GoldEarlyRegistry
