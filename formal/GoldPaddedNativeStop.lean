import GoldPaddedNativeInputs

/- A failed guarded native packet has either an exhausted weight
   request or a failed field challenge on one of its reached layers. -/
namespace No.GoldPaddedNativeStop
open NativeProjection (Selection)
open LinkedComplete (Field)
open ProtectedPrefix (Prefix layout height)
open Encoding (Bytes)
open GoldPaddedVector (prepare finish start)
open NativeWorld (Tape hashes xof)
open GoldPaddedScope
open GoldPaddedNativeStable (roots weights digest)
open GoldPaddedNativeInputs
open GoldPaddedTape (Prior)
open SingleRelease (Source)
noncomputable section

private theorem ready (p : Prefix) (P : Record.Plan) (s : Selection) (u : Field s)
    (a b c : SaltedBatch.Word) (i : FriEnvelope.Input s)
    {ws : ProtectedWeights.Native s} {t : Bytes}
    (sample : ProtectedWeights.native p P s u [a,b,c] i.claim = some ws)
    (tab : ProtectedDraws.table p P s u [a,b,c] i.claim = some t)
    (run : (FriEnvelope.lateTape p P s [a,b,c] i t).isSome) :
    (start p P s u a b c i.claim i.late).ok = true := by
  let r : SaltedBatch.Schedule.Roots := [a,b,c]
  have got := sample
  unfold ProtectedWeights.native at got
  obtain ⟨_,_,got⟩ := Option.bind_eq_some_iff.mp got
  rw [tab] at got
  obtain ⟨_,d,got⟩ := Option.bind_eq_some_iff.mp got
  cases d
  obtain ⟨_,mix,_⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨tape,done⟩ := Option.isSome_iff_exists.mp run
  have packet : (FriEnvelope.native p P s u r i).isSome := by
    simp only [FriEnvelope.native,r,tab,Option.bind_eq_bind,Option.bind_some,done,
      FriEnvelope.nativeAfter,mix]
    rfl
  change ((ProtectedWeights.native p P s u [a,b,c] i.claim).isSome &&
    (finish p P s r (prepare p P s u r i.claim i.late) i.early).packet.isSome) = true
  rw [GoldPaddedVector.finish_eq,SimulationVector.packet,sample,packet]
  rfl

private theorem complete {p : Prefix} (law : NativeJoint.Xof p.hash) {P : Record.Plan}
    (s : Selection) (r : SaltedBatch.Schedule.Roots) (i : FriEnvelope.Input s) (t : Bytes) :
    let z := (layout P).shift s
    let g := LinkedComplete.generator s (GoldRequest.active P + 2049)
    let h := GoldLateHonest.scheme p.hash s.field (ProtectedDraws.start p P r) t (height P)
    let msg := NativeFri.start s.field (ProtectedDraws.start p P r)
      (GoldLateHonest.header t (height P)) z i.claim.1
    (FriEnvelope.lateTape p P s r i t).isSome ∨
      ∃ m ∈ GoldPlain.foldInputs p.hash p.fuel h (height P+1) g z msg i.late,
        NativeFri.challenge p.hash p.fuel s.field m = .error .exhausted := by
  intro z g h msg
  rcases GoldPlain.fold_inputs_or_exhausted law p.fuel h (height P+1) g z msg i.late with
    ⟨layers,last,played,len⟩ | hit
  · left
    obtain ⟨words,read,count⟩ := CausalFri.query_words (m:=512)
      (b:=p.hash.b3 (last ++ CausalFri.emit s.field layers.final) (512*4)) (law.size .blake _ _)
    have size : (CheckedPaths.picked (height P+1) words).length = 512 := by
      rw [CheckedPaths.picked,List.length_map,count]
    unfold h g msg z at played
    simp only [FriEnvelope.lateTape,FriVector.late,played,Option.bind_eq_bind,Option.bind_some,
      BatchBytes.exact_iff.mpr read,dif_pos len,dif_pos size]
    rfl
  · exact .inr hit

def extras : List (UInt8 × UInt8) :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

private theorem failed {hash : NativeFri.Suite} {fuel : Nat} {q : PrimeField.Modulus} {msg : Bytes}
    (stop : GoldRotatedLate.extraWeights hash fuel q msg = none) :
    ∃ ij ∈ extras, ∃ e, NativeFri.challenge hash fuel q (msg ++ [ij.1,ij.2]) = .error e := by
  apply Classical.byContradiction
  intro denied
  have all (ij : UInt8 × UInt8) (mem : ij ∈ extras) :
      ∃ v, (NativeFri.challenge hash fuel q (msg ++ [ij.1,ij.2])).toOption = some v := by
    cases h : NativeFri.challenge hash fuel q (msg ++ [ij.1,ij.2]) with
    | error e => exact False.elim (denied ⟨ij,mem,e,h⟩)
    | ok v => exact ⟨v,rfl⟩
  simp only [extras,List.forall_mem_cons] at all
  obtain ⟨⟨_,a⟩,⟨_,b⟩,⟨_,c⟩,⟨_,d⟩,⟨_,e⟩,⟨_,f⟩,⟨_,g⟩,⟨_,h⟩,⟨_,i⟩,_⟩ := all
  simp [GoldRotatedLate.extraWeights,a,b,c,d,e,f,g,h,i] at stop

def stages : List Stage := (List.range 15).map Stage.mix ++ extras.map Stage.extra ++
  .scalar :: (List.range 16).map Stage.fold

private theorem error_of_none {A B : Type} {v : Except A B} (h : v.toOption = none) :
    ∃ e, v = .error e := by
  cases v with
  | error e => exact ⟨e,rfl⟩
  | ok => contradiction

variable {P : Record.Plan} (src : Source P) (words : List Nat) (prior : Prior)
    (f : (s : Selection) → List (Field s))

theorem stop (fuel : src.fuel = 256) (x : Tape) (s : Selection) (u : Field s)
    (selectedAt : selected src words prior s x) (chosen : point src words prior f s x = some u)
    (fail : (GoldPaddedWriter.fold (ctx src prior x) P (first src words prior x)
      (late src words prior f s x) u ((late src words prior f s x).table.claim u)).ok = false) :
    ∃ k ∈ stages, ∃ m p b t, Fixed src words prior f x s p b t u ∧
      request src words prior f k x s p b t u = some m ∧
        ∃ e, NativeFri.challenge (hashes x) 256 s.field m = .error e := by
  let pre := ctx src prior x
  let a := head (P:=P) words prior f s u
  let rs := roots src words prior f s x
  let pin := key src words prior x
  let i : FriEnvelope.Input s := ⟨a,array src words prior f x s u,#[]⟩
  have law : NativeJoint.Xof pre.hash := xof x
  have budget : pre.fuel = 256 := fuel
  change (table src words prior f s x).bind (ProtectedPrefix.draw pre P s pin) = some u at chosen
  obtain ⟨b,base,draw⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨t,tab⟩ := GoldEnvelope.table_live (p:=pre) (fun msg => law.size .blake msg _) P s u rs a
  have fixed : Fixed src words prior f x s pin b t u := ⟨selectedAt,rfl,base,draw,tab⟩
  rcases GoldEnvelope.weights_or_stop (p:=pre) (r:=rs) (P:=P) (law.size .blake) base tab with
    ⟨ws,sampled⟩ | bad
  · rcases complete (p:=pre) (P:=P) law s rs i t with done | miss
    · let z := first src words prior x
      let n := late src words prior f s x
      have ok := ready pre P s u z.root n.trace n.aux i sampled tab done
      exact False.elim (Bool.noConfusion (ok.symm.trans fail))
    · rw [budget] at miss
      obtain ⟨m,mem,err⟩ := miss
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
      have small := Nat.lt_of_lt_of_le hj (folds_length src words prior f x s u pin t)
      exact ⟨.fold j,List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_map_of_mem (List.mem_range.mpr small))),m,pin,b,t,fixed,
        List.getElem?_eq_some_iff.mpr ⟨hj,eq⟩,.exhausted,err⟩
  · rcases bad with err | ⟨ws,_,extra⟩
    · unfold NativeFri.mix at err
      obtain ⟨j,mem,hit⟩ := GoldEnvelope.map_error err
      rw [budget] at hit
      exact ⟨.mix j,List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mem)),
        _,pin,b,t,fixed,rfl,.exhausted,hit⟩
    rcases extra with err | ⟨_,_,err⟩
    · obtain ⟨ij,mem,e,hit⟩ := failed err
      rw [budget] at hit
      exact ⟨.extra ij,List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mem)),
        _,pin,b,t,fixed,rfl,e,hit⟩
    · unfold ProtectedWeights.quotient GoldLate.quotientWeight at err
      rw [budget] at err
      exact ⟨.scalar,List.mem_append_right _ List.mem_cons_self,_,pin,b,t,fixed,rfl,error_of_none err⟩

#print axioms stop
end
end No.GoldPaddedNativeStop
