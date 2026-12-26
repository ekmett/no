import FriEnvelope

/- Keep the native layer arrays and their commitment roots until the
   query words arrive. Opening the requested paths reuses the arrays
   and visits only the missing subtrees. -/
namespace No.GoldPaddedFolds
open Encoding FriVector
open HonestFri (Hashes)

section
variable {F : Type} [Lean.Grind.Field F] (h : Hashes F) (draw : Bytes → Option F)
  (emit : F → Bytes)

private theorem played {k : Nat} {g s : F} {msg : Bytes} {a : Array F}
    {t : Layers F} {seed : Bytes}
    (hit : play h draw emit k g s msg a = some (t,seed)) :
    t.challenges.length = k ∧ replay g s a t.challenges = t ∧
      ((t.roots h).zip t.challenges).foldl (fun acc (d,b) => acc ++ d ++ emit b) msg = seed := by
  induction k generalizing g s msg a t with
  | zero =>
    rw [play] at hit
    cases hit
    exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [play] at hit
    obtain ⟨b,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨tail,last⟩,step,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨len,same,fold⟩ := ih step
    simp only [Layers.challenges,List.length_cons,len,replay,same,Layers.roots,
      List.zip_cons_cons,List.foldl_cons]
    exact ⟨trivial,trivial,fold⟩

private def save : Nat → F → F → Bytes → Array F → Option (Layers F × List Bytes × Bytes)
  | 0, _, _, msg, a => some (.last (lookup a 0),[],msg)
  | k+1, g, s, msg, a => do
    let root := HonestFri.root (h.scalar (k+2)) (lookup a) (k+2)
    let b ← draw (msg ++ root)
    let (t,rs,last) ← save k (g*g) (s*s) (msg ++ root ++ emit b) (next (k+1) g s b a)
    return (.step a b t,root :: rs,last)

private theorem save_eq (k : Nat) (g s : F) (msg : Bytes) (a : Array F) :
    save h draw emit k g s msg a =
      (play h draw emit k g s msg a).map fun (t,b) => (t,t.roots h,b) := by
  induction k generalizing g s msg a with
  | zero => rfl
  | succ k ih =>
    rw [save,play]
    simp only [Option.bind_eq_bind,Option.map_bind]
    apply congrArg (Option.bind _)
    funext b
    dsimp only [Function.comp_def]
    rw [ih]
    cases step : play h draw emit k _ _ _ _ with
    | none => rfl
    | some result =>
      obtain ⟨t,last⟩ := result
      have len := (played h draw emit step).1
      simp only [Option.map_some,Option.bind_some,pure,Layers.roots,len]

-- Each Merkle packet omits the root, which was already committed
-- before choosing these query IDs.
private def openings (ids : List Nat) : Layers F → Bytes
  | .last _ => []
  | .step a _ t =>
    let k := t.challenges.length+1
    let rows := Merkle.Batch.ordered (Merkle.Batch.paired k ids)
    let path := Merkle.Batch.route 0 (k+1) rows
    let payload := (rows.map (lookup a)).flatMap emit
    let siblings := (path.map fun p => Merkle.Batch.atNode (h.scalar (k+1)) (lookup a) p.1 p.2).flatten
    (payload ++ siblings) ++ openings ids t

private theorem openings_eq (ids : List Nat) (t : Layers F) :
    openings h emit ids t = HonestFri.batches emit (t.scalar h ids) := by
  induction t with
  | last => rfl
  | step a b t ih =>
    simp only [openings,ih,Layers.scalar,HonestFri.batches,HonestFri.payload,
      HonestFri.opened,HonestFri.packetFor]
end

open ProtectedPrefix
open ProtectedDraws (start)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open SaltedBatch.Schedule (Roots)

variable (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)
    (roots : Roots) (i : FriEnvelope.Input sel) (digest : Bytes)

private abbrev Tape (P : Record.Plan) (sel : Selection) :=
  GoldLateHonest.Tape sel.field (height P+1)

private def packet (t : Layers (Field sel)) (rs : List Bytes) (words : List CheckedPaths.Word32)
    (tape : Tape P sel) : Option (GoldEnvelope.Native sel) := do
  let pin := start p P roots
  let g := generator sel (GoldRequest.active P+2049)
  let s := (layout P).shift sel
  let h := GoldLateHonest.scheme p.hash sel.field pin digest (height P)
  let header := GoldLateHonest.header digest (height P)
  let weights ← (NativeFri.mix p.hash p.fuel sel.field pin header s i.claim.1).toOption
  let head := {header with initial := rs.head?.getD []}
  let tr : NativeFri.Transcript sel.field :=
    ⟨head,i.claim.1,g,s,u,weights,rs,tape.betas,t.final,words⟩
  let paths := openings h (CausalFri.emit sel.field) tape.ids t
  let bytes := GoldRotatedLate.nativePrefix tr i.claim.2 ++ paths
  return ⟨⟨word (roots[1]?.getD 0),word (roots[2]?.getD 0),tr.header.initial,bytes⟩,tr⟩

private abbrev scheme :=
  GoldLateHonest.scheme p.hash sel.field (start p P roots) digest (height P)

private abbrev message :=
  NativeFri.start sel.field (start p P roots) (GoldLateHonest.header digest (height P))
    ((layout P).shift sel) i.claim.1

private abbrev query (t : Layers (Field sel)) (seed : Bytes) :=
  BatchBytes.exactRead (BatchBytes.many NativeFri.words 512)
    (p.hash.b3 (seed ++ CausalFri.emit sel.field t.final) (512*4))

def phase : Option (Tape P sel × Option (GoldEnvelope.Native sel)) := do
  let h := scheme p P sel roots digest
  let msg := message p P sel roots i digest
  let (t,rs,seed) ← save h (fun m => (NativeFri.challenge p.hash p.fuel sel.field m).toOption)
    (CausalFri.emit sel.field) (height P+1) (generator sel (GoldRequest.active P+2049))
    ((layout P).shift sel) msg i.late
  let words ← query p sel t seed
  let ids := CheckedPaths.picked (height P+1) words
  if depth : t.challenges.length = height P+1 then
    if count : ids.length = 512 then
      let tape : Tape P sel := ⟨t.challenges,ids,depth,count⟩
      return (tape,packet p P sel u roots i digest t rs words tape)
    else failure
  else failure

private theorem packet_eq (t : Layers (Field sel)) (seed : Bytes)
    (words : List CheckedPaths.Word32) (tape : Tape P sel)
    (betas : tape.betas = t.challenges)
    (same : replay (generator sel (GoldRequest.active P+2049)) ((layout P).shift sel)
      i.late t.challenges = t)
    (fold : (((t.roots (scheme p P sel roots digest)).zip t.challenges).foldl
      (fun acc (d,b) => acc ++ d ++ CausalFri.emit sel.field b)
      (message p P sel roots i digest)) = seed)
    (hit : query p sel t seed = some words) :
    packet p P sel u roots i digest t (t.roots (scheme p P sel roots digest)) words tape =
      FriEnvelope.nativeAfter p P sel u roots i digest tape := by
  unfold packet FriEnvelope.nativeAfter
  apply congrArg (Option.bind _)
  funext weights
  let rs := t.roots (scheme p P sel roots digest)
  let head := {GoldLateHonest.header digest (height P) with initial := rs.head?.getD []}
  let before : NativeFri.Transcript sel.field :=
    ⟨head,i.claim.1,generator sel (GoldRequest.active P+2049),(layout P).shift sel,
      u,weights,rs,t.challenges,t.final,[]⟩
  have drawn : GoldLateHonest.query p.hash (start p P roots) before = some words := by
    rw [← fold] at hit
    exact hit
  simp only [native,nativeBody,betas,same,openings_eq]
  rw [drawn]
  rfl

theorem phase_eq :
    phase p P sel u roots i digest =
      (FriEnvelope.lateTape p P sel roots i digest).map fun tape =>
        (tape,FriEnvelope.nativeAfter p P sel u roots i digest tape) := by
  unfold phase FriEnvelope.lateTape late
  dsimp only
  rw [save_eq]
  simp only [Option.bind_eq_bind,Option.map_bind,Option.bind_map,Function.comp_def,scheme,message]
  cases h : play (GoldLateHonest.scheme p.hash sel.field (start p P roots) digest (height P))
      (fun m => (NativeFri.challenge p.hash p.fuel sel.field m).toOption)
      (CausalFri.emit sel.field) (height P+1) (generator sel (GoldRequest.active P+2049))
      ((layout P).shift sel) (message p P sel roots i digest) i.late with
  | none => rfl
  | some result =>
    obtain ⟨t,seed⟩ := result
    have ⟨len,same,fold⟩ := played _ _ _ h
    simp only [Option.bind_some,dif_pos len,query]
    cases q : BatchBytes.exactRead _ _ with
    | none => rfl
    | some words =>
      simp only [Option.bind_some]
      split
      · exact congrArg (fun n => some (_,n))
          (packet_eq p P sel u roots i digest t seed words _ rfl same fold q)
      · rfl

#print axioms phase_eq
end No.GoldPaddedFolds
