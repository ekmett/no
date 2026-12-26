import GoldLateDecode
import GoldPathDecode

/- Public data needed at each late first issue. A descriptor includes
   neither a column oracle nor the answer to the draw it describes. -/
namespace No.GoldLateAgenda
open PrimeField Encoding

theorem last_eq_drawMessage {M : Modulus} (pin : Bytes) (t : NativeFri.Transcript M) :
    last pin t = GoldRotatedLate.drawMessage pin t := by
  have loop (seed : Bytes) (xs : List (Bytes × Residue M)) :
      (chain M seed xs).2 =
      xs.foldl (fun acc pair => (acc ++ pair.1) ++ little 32 (val M pair.2)) seed := by
    induction xs generalizing seed with
    | nil => rfl
    | cons x xs ih => obtain ⟨u,b⟩ := x; exact ih _
  rw [last,seeds,loop]
  rfl
end No.GoldLateAgenda

namespace No.GoldLateRegistry
open Encoding LinkedRetry GoldJournal GoldAgenda
open NativeProjection (Selection)
open GoldLateAgenda (key)
open PrimeField (Residue)
open MerklePrefix (Event)
open GoldRequest (active spares scalarBytes)

abbrev F (s : Selection) := Residue s.field
abbrev Tree := MerklePrefix.History

structure Extra (s : Selection) where
  nonce : Bytes
  h : Nat
  scale : F s
  x : F s
  y : F s
  z : F s

def Extra.values {s : Selection} (r : Extra s) : PaddingMask.Column → F s
  | .x => r.x
  | .y => r.y
  | .z => r.z

structure Frame (s : Selection) where
  trace : Bytes
  mask : Bytes
  depth : Nat
  g : F s
  shift : F s
  outside : F s
  claim : Air.Row (F s)
  extra : Option (Extra s)

variable {s : Selection}

def Frame.pairs (f : Frame s) (p : Parameters) :=
  Coset.points (2*p.late) f.g f.shift

noncomputable def Frame.table (f : Frame s) (p : Parameters) (tree : Tree) :
    Batch.Col (F s) × List (Batch.Col (F s)) :=
  let claim := fun j => Extraction.column (fun _ => f.claim) j f.outside
  match f.extra with
  | none =>
    let row := NativeMerkle.points tree (NativeMerkle.trace s.passed f.depth).schema
      .raw f.trace f.g f.shift
    let m := NativeMerkle.points tree (NativeMerkle.scalar s.passed f.depth).schema
      .raw f.mask f.g f.shift
    (m,MaskedMix.columns p.late f.outside row claim)
  | some v =>
    let row := NativeMerkle.points tree (GoldRotatedLate.traceSchema v.nonce s f.depth)
      .raw f.trace f.g f.shift
    let aux := NativeMerkle.points tree (GoldRotatedLate.auxSchema v.nonce s f.depth)
      .raw f.mask f.g f.shift
    (fun x => (aux x).2.1,ScaledMix.columns p.late v.h f.outside v.scale
      (fun x => (row x).2) (fun j x => (aux x).2.2 j) claim v.values)

inductive Kind (A B : Type) where
  | weight (f : A) (prior : List B) (fuel : Nat)
  | fold (g shift : B) (root : Bytes) (k fuel : Nat)
  | paths (f : A) (ws : List B) (layers : List (Bytes × B)) (terminal : B)

structure Descriptor (p : Parameters) where
  sel : Selection
  msg : Bytes
  kind : Kind (Frame sel) (F sel)

variable {p : Parameters}

def inputs (d : Descriptor p) : NativeRaw.Support := [(.blake,d.msg)]

def Frame.roots (f : Frame s) := [NativeMerkle.pin f.trace,NativeMerkle.pin f.mask]

def roots (d : Descriptor p) : List MerklePrefix.Pin :=
  match d.kind with
  | .weight f .. => f.roots
  | .fold _ _ root .. => [NativeMerkle.pin root]
  | .paths f _ layers .. => f.roots ++ layers.map (fun x => NativeMerkle.pin x.1)

def consume {A : Type} [Lean.Grind.Field A] :
    Batch.Col A → List (Batch.Col A) → List A → Batch.Col A × List (Batch.Col A)
  | u,v::vs,a::as => consume (Batch.mix u v a) vs as
  | u,vs,_ => (u,vs)

-- After the current beta there are k more roots. Its domain and
-- the degree bound depend only on this remaining depth.
noncomputable def added (d : Descriptor p) (tree : Tree) (r : Reply) : List (Draw p) :=
  let s := d.sel
  let msg := d.msg
  match d.kind with
  | .weight f prior fuel =>
    let (m,vs) := f.table p tree
    match consume m vs prior with
    | (_,[]) => []
    | (u,v::rest) => GoldLateDecode.update fuel _ msg
        (.weight .late (Combined.domain (f.pairs p)) u v rest) [] r
  | .fold g z root k fuel =>
    let v := NativeMerkle.points tree (NativeMerkle.scalar s.passed (k+2)).schema .raw root g z
    GoldLateDecode.update fuel s msg (.fold .late (Coset.points (2*2^k) g z) v (2^k-1)) [] r
  | .paths f ws layers terminal =>
    let (m,vs) := f.table p tree
    let t := NativeMerkle.build s.passed tree f.g f.shift terminal layers
    [.issued (key msg) (.paths .late (f.pairs p) t (Batch.sum m (vs.zip ws)))
      (GoldPathDecode.paths msg (f.depth-1) f.g f.shift r)]

private theorem table_stable (f : Frame s) (p : Parameters) (tree later : Tree)
    (decl : ∀ root ∈ f.roots, Event.declare root ∈ tree) :
    f.table p (later ++ tree) = f.table p tree := by
  have t := decl _ List.mem_cons_self
  have m := decl _ (.tail _ List.mem_cons_self)
  unfold Frame.table
  split <;> simp only [NativeMerkle.stable t later,NativeMerkle.stable m later]

private theorem stable_layers (tree later : Tree) (g z last : F s)
    (layers : List (Bytes × F s))
    (decl : ∀ root ∈ layers.map (fun x => NativeMerkle.pin x.1), Event.declare root ∈ tree) :
    NativeMerkle.build s.passed (later ++ tree) g z last layers =
    NativeMerkle.build s.passed tree g z last layers := by
  induction layers generalizing g z with
  | nil => rfl
  | cons a layers ih =>
    obtain ⟨d,c⟩ := a
    rw [List.map_cons,List.forall_mem_cons] at decl
    rw [NativeMerkle.build,NativeMerkle.build,NativeMerkle.stable decl.1 later,ih _ _ decl.2]

theorem stable (d : Descriptor p) (tree : Tree) (r : Reply) (later : Tree)
    (decl : ∀ root ∈ roots d, Event.declare root ∈ tree) :
    added d (later ++ tree) r = added d tree r := by
  obtain ⟨sel,msg,k⟩ := d
  cases k with
  | weight f prior fuel =>
    simp only [roots] at decl
    simp only [added,table_stable f p tree later decl]
  | fold g z d k fuel =>
    have ready : Event.declare (NativeMerkle.pin d) ∈ tree := decl _ List.mem_cons_self
    simp only [added,NativeMerkle.stable ready later]
  | paths f ws layers terminal =>
    simp only [roots,List.forall_mem_append] at decl
    simp only [added,table_stable f p tree later decl.1,stable_layers tree later _ _ _ layers decl.2]

#print axioms stable

def weights (p : Parameters) (fuel : Nat) (f : Frame s) :
    List (F s) → List Bytes → List (F s) → List (Descriptor p)
  | prior, msg::msgs, c::cs =>
    ⟨s,msg,.weight f prior fuel⟩ :: weights p fuel f (prior ++ [c]) msgs cs
  | _,_,_ => []

def folds (p : Parameters) (fuel : Nat) (s : Selection) :
    F s → F s → List Bytes → List (Bytes × F s) → List (Descriptor p)
  | g, z, msg::msgs, (root,_)::tail =>
    ⟨s,msg,.fold g z root tail.length fuel⟩ :: folds p fuel s (g*g) (z*z) msgs tail
  | _,_,_,_ => []

def requests (p : Parameters) (fuel : Nat) (pin : Bytes) (res : GoldLate.Result)
    (f : Frame res.sel) (msgs : List Bytes) (ws : List (F res.sel)) :=
  let t := res.transcript
  let layers := t.roots.zip t.betas
  weights p fuel f [] msgs ws ++
    folds p fuel res.sel t.g t.shift (GoldLateAgenda.seeds pin t).1 layers ++
    [⟨res.sel,GoldLateAgenda.last pin t,.paths f ws layers t.terminal⟩]

def frame (packet : GoldLate.Packet) (res : GoldLate.Result)
    (extra : Option (Extra res.sel)) : Frame res.sel :=
  let t := res.transcript
  ⟨packet.trace,packet.mask,t.header.size.log2,t.g,t.shift,t.outside,t.claim,extra⟩

def plain (p : Parameters) (hash : NativeFri.Suite) (fuel : Nat)
    (pin : Bytes) (packet : GoldLate.Packet) (res : GoldLate.Result) :=
  let t := res.transcript
  match GoldLate.quotientWeight hash fuel t with
  | none => []
  | some c => requests p fuel pin res (frame packet res none)
      (GoldLateAgenda.common pin t) (c::t.weights)

def rotated (nonce : Bytes) (P : Record.Plan) (res : GoldRotatedLate.Result) :
    Extra res.late.sel :=
  ⟨nonce,spares P,res.scale,res.values .x,res.values .y,res.values .z⟩

def padded (p : Parameters) (hash : NativeFri.Suite) (fuel : Nat)
    (nonce : Bytes) (P : Record.Plan) (raw compiled pin : Bytes)
    (packet : GoldLate.Packet) (res : GoldRotatedLate.Result) :=
  let t := res.late.transcript
  match GoldRotatedLate.binding hash raw compiled pin (active P) (spares P) (scalarBytes P) packet with
  | none => []
  | some digest =>
    let msg := GoldRotatedLate.message digest t.outside res.scale t.claim res.values
    match GoldRotatedLate.extraWeights hash fuel res.late.sel.field msg,
        GoldLate.quotientWeight hash fuel t with
    | some w, some c => requests p fuel pin res.late
        (frame packet res.late (some (rotated nonce P res)))
        (GoldLateAgenda.common pin t ++ GoldLateAgenda.extra msg)
        (c :: (t.weights ++ GoldRotatedLate.coefficients w))
    | _, _ => []

noncomputable def resolve (hash : NativeFri.Suite) (tree : Tree) (d : Descriptor p) :=
  added d tree (observe (fun _ : Unit => hash) (inputs d) ())

#print axioms No.GoldLateAgenda.last_eq_drawMessage

variable {hash : NativeFri.Suite} {tree : Tree} {fuel : Nat}
  {packet : GoldLate.Packet} {pin nonce raw compiled : Bytes}

private theorem extend {A : Type} [Lean.Grind.Field A]
    {u v col : Batch.Col A} {xs ys : List (Batch.Col A)} {prior : List A} {a : A}
    (eq : consume u xs prior = (v,col::ys)) :
    consume u xs (prior ++ [a]) = (Batch.mix v col a,ys) := by
  induction prior generalizing u xs with
  | nil =>
    simp [consume] at eq
    rw [List.nil_append,eq.1,eq.2]; cases ys <;> rfl
  | cons c prior ih =>
    cases xs with
    | nil => simp [consume] at eq
    | cons x xs => exact ih (u:=Batch.mix u x c) (xs:=xs) eq

private def keys (msgs : List Bytes) (i : Nat) := key (msgs[i]?.getD [])

private theorem arity {A B C : Type} {f : A → Except C B} {xs : List A} {ys : List B}
    (read : xs.mapM f = .ok ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    cases hit : f x with
    | error => rw [hit] at read; contradiction
    | ok v =>
      rw [hit] at read
      cases tail : xs.mapM f with
      | error => rw [tail] at read; contradiction
      | ok us => rw [tail] at read; cases read; exact congrArg Nat.succ (ih tail)

private theorem issued_weight (f : Frame s) (msg : Bytes)
    (u v : Batch.Col (F s)) (vs : List (Batch.Col (F s))) (prior : List (F s)) (a : F s)
    (eq : consume (f.table p tree).1 (f.table p tree).2 prior = (u,v::vs))
    (hit : NativeFri.challenge hash fuel s.field msg = .ok a) :
    resolve (p:=p) hash tree ⟨s,msg,.weight f prior fuel⟩ =
      [.issued (key msg) (.weight .late (Combined.domain (f.pairs p)) u v vs) a] := by
  simp only [resolve,added,inputs,GoldLateDecode.update,eq]
  rw [GoldLateDecode.read List.mem_cons_self,hit]
  rfl

private theorem run_weights (f : Frame s)
    {msgs : List Bytes} {u : Batch.Col (F s)} {vs : List (Batch.Col (F s))}
    {prior ws : List (F s)}
    (eq : consume (f.table p tree).1 (f.table p tree).2 prior = (u,vs))
    (hit : msgs.mapM (NativeFri.challenge hash fuel s.field) = .ok ws)
    (len : msgs.length = vs.length) :
    (weights p fuel f prior msgs ws).flatMap (resolve hash tree) =
      GoldAgenda.weights p .late (keys msgs) (Combined.domain (f.pairs p)) u (vs.zip ws) := by
  induction msgs generalizing u vs prior ws with
  | nil => cases vs <;> simp_all [weights,GoldAgenda.weights]
  | cons msg msgs ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      rw [List.mapM_cons] at hit
      cases first : NativeFri.challenge hash fuel s.field msg with
      | error => rw [first] at hit; contradiction
      | ok a =>
        rw [first] at hit
        cases later : msgs.mapM (NativeFri.challenge hash fuel s.field) with
        | error => rw [later] at hit; contradiction
        | ok rest =>
          rw [later] at hit
          cases hit
          have size := Nat.succ.inj len
          rw [weights,List.flatMap_cons,issued_weight f msg u v vs prior a eq first,
            ih (extend eq) later size,List.zip_cons_cons,GoldAgenda.weights,List.singleton_append]
          rw [show (fun i => keys (msg::msgs) (i+1)) = keys msgs by rfl]
          rw [List.map_fst_zip (by rw [← arity later,size]; exact Nat.le_refl _)]
          rfl

private theorem degree (tree : Tree) (g z last : F s) (layers : List (Bytes × F s)) :
    Sampling.bound (NativeMerkle.build s.passed tree g z last layers) + 1 = 2^layers.length := by
  induction layers generalizing g z with
  | nil => rfl
  | cons pair layers ih =>
    obtain ⟨d,x⟩ := pair
    rw [NativeMerkle.build,Sampling.bound,List.length_cons,Nat.pow_succ',← ih (g*g) (z*z)]
    omega

private theorem run_folds (g z last : F s) (layers : List (Bytes × F s))
    {msgs : List Bytes}
    (hit : msgs.mapM (NativeFri.challenge hash fuel s.field) = .ok (layers.map Prod.snd)) :
    (folds p fuel s g z msgs layers).flatMap (resolve hash tree) =
      GoldAgenda.folds p .late (keys msgs) g z (NativeMerkle.build s.passed tree g z last layers) := by
  induction layers generalizing msgs g z with
  | nil => cases msgs <;> rfl
  | cons pair layers ih =>
    obtain ⟨d,c⟩ := pair
    cases msgs with
    | nil => cases hit
    | cons msg msgs =>
      rw [List.mapM_cons] at hit
      cases first : NativeFri.challenge hash fuel s.field msg with
      | error => rw [first] at hit; contradiction
      | ok a =>
        rw [first] at hit
        cases later : msgs.mapM (NativeFri.challenge hash fuel s.field) with
        | error => rw [later] at hit; contradiction
        | ok rest =>
          rw [later] at hit
          cases hit
          have deg := degree tree (g*g) (z*z) last layers
          have eq : Sampling.bound (NativeMerkle.build s.passed tree (g*g) (z*z) last layers) =
              2^layers.length-1 := by omega
          rw [folds,List.flatMap_cons,ih _ _ later,NativeMerkle.build,GoldAgenda.folds,deg,eq]
          simp only [resolve,added,inputs,GoldLateDecode.update]
          rw [GoldLateDecode.read List.mem_cons_self,first]
          rfl

private theorem count (start : Bytes) (ls : List (Bytes × F s)) :
    (GoldLateAgenda.chain s.field start ls).1.length = ls.length := by
  induction ls generalizing start with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨root,beta⟩ := a
    rw [GoldLateAgenda.chain,List.length_cons,List.length_cons,ih]

private theorem requests_eq {res : GoldLate.Result} {msgs : List Bytes}
    {ws : List (F res.sel)} (aux : Option (Extra res.sel))
    (read : GoldLateAgenda.Reads hash fuel pin res.transcript msgs ws)
    (len : msgs.length = ((frame packet res aux).table p tree).2.length) :
    let f := frame packet res aux
    (requests p fuel pin res f msgs ws).flatMap (resolve hash tree) =
      GoldLateAgenda.issue p tree pin res msgs (f.table p tree).1 ((f.table p tree).2.zip ws) := by
  intro f
  let t := res.transcript
  have done : (t.roots.zip t.betas).map Prod.snd = t.betas := by
    apply List.map_snd_zip
    have size := arity read.folds
    rw [GoldLateAgenda.seeds,count,List.length_zip] at size
    exact size ▸ Nat.min_le_left _ _
  have hit := read.folds
  rw [← done] at hit
  have c : consume (f.table p tree).1 (f.table p tree).2 [] =
      ((f.table p tree).1,(f.table p tree).2) := by simp [consume]
  rw [requests,List.flatMap_append,List.flatMap_append,run_weights f c read.weights len,
    run_folds _ _ t.terminal _ hit,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have actual : GoldPathDecode.paths (GoldLateAgenda.last pin t) (f.depth-1) f.g f.shift
      (observe (fun _ : Unit => hash) [(.blake,GoldLateAgenda.last pin t)] ()) =
      GoldPaths.starts res := by
    rw [GoldPathDecode.read_paths List.mem_cons_self]
    unfold LinkedDraw.reply LinkedDraw.indices NativeDraw.decodeWords
    rw [read.query]
    rfl
  simp only [resolve,added,inputs]
  rw [actual]
  rfl

theorem plain_eq {res : GoldLate.Result} {n h bytes : Nat}
    (ok : GoldLate.verify hash fuel raw compiled pin n h bytes packet = some res) :
    (plain p hash fuel pin packet res).flatMap (resolve hash tree) =
      GoldLateAgenda.plain p hash fuel tree pin packet res := by
  obtain ⟨c,first,read,_⟩ := GoldLateAgenda.plain_sources (p:=p) (hist:=tree) ok
  simp only [plain,GoldLateAgenda.plain,first]
  exact requests_eq (packet:=packet) (p:=p) (tree:=tree) none read rfl

theorem padded_eq {res : GoldRotatedLate.Result} {P : Record.Plan} {earlyRows : Nat}
    (ok : GoldRotatedLate.verify hash fuel raw compiled pin nonce (active P) (spares P)
      (scalarBytes P) earlyRows packet P = some res) :
    (padded p hash fuel nonce P raw compiled pin packet res).flatMap (resolve hash tree) =
      GoldLateAgenda.padded p hash fuel tree nonce P raw compiled pin packet res := by
  obtain ⟨digest,c,w,bind,_,draw,first,read,_⟩ :=
    GoldLateAgenda.padded_sources (p:=p) (hist:=tree) ok
  have eq := requests_eq (packet:=packet) (p:=p) (tree:=tree) (some (rotated nonce P res)) read rfl
  have same : (rotated nonce P res).values = res.values := by
    funext j; cases j <;> rfl
  simp only [padded,GoldLateAgenda.padded,bind,draw,first]
  rw [eq]
  simp only [frame,Frame.table,same]
  rfl

theorem plain_cover {res : GoldLate.Result} {n h bytes : Nat}
    (ok : GoldLate.verify hash fuel raw compiled pin n h bytes packet = some res) :
    ∀ a ∈ GoldLateAgenda.plain p hash fuel tree pin packet res,
      ∃ d ∈ plain p hash fuel pin packet res, a ∈ resolve hash tree d := by
  rw [← plain_eq ok]
  exact fun _ ha => List.mem_flatMap.mp ha

theorem padded_cover {res : GoldRotatedLate.Result} {P : Record.Plan} {earlyRows : Nat}
    (ok : GoldRotatedLate.verify hash fuel raw compiled pin nonce (active P) (spares P)
      (scalarBytes P) earlyRows packet P = some res) :
    ∀ a ∈ GoldLateAgenda.padded p hash fuel tree nonce P raw compiled pin packet res,
      ∃ d ∈ padded p hash fuel nonce P raw compiled pin packet res, a ∈ resolve hash tree d := by
  rw [← padded_eq ok]
  exact fun _ ha => List.mem_flatMap.mp ha

#print axioms plain_cover
#print axioms padded_cover
end No.GoldLateRegistry
