import GoldReady

/- Localize failures on the branch of the actual view. We require
   correct XOF lengths, with no blanket success hypothesis on field
   draws. The selector and the outside point precede this branch. -/
namespace No.GoldEnvelope
open Encoding ProtectedPrefix
open ProtectedDraws (start table nativeDraw)
open ProtectedWire.Shape (Parts)
open SaltedBatch.Schedule (Roots)
open ScalarView.Script (Observation)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open Goldilocks (F)
open GoldCubic (E)
noncomputable section

variable {p : Prefix} {P : Record.Plan} {sel : Selection} {u : Field sel}
  {r : Roots} {o : Observation sel F E} {parts : Parts}

private theorem exhausted {hash : NativeFri.Suite} (size : ∀ m n, (hash.b3 m n).length = n)
    (M : PrimeField.Modulus) (m : Bytes) {n j : Nat} {e : NativeFri.Error}
    (stop : NativeFri.draw hash M m j n = .error e) : e = .exhausted := by
  induction n generalizing j with
  | zero => cases stop; rfl
  | succ n ih =>
    rw [NativeFri.draw] at stop
    let a := hash.b3 m (j+32)
    have req : (if a.length = j+32 then Except.ok (ε:=NativeFri.Error) a
        else .error .badLength) = .ok a := if_pos (size m _)
    change ((if a.length = j+32 then Except.ok (ε:=NativeFri.Error) a
        else .error .badLength) >>= _) = _ at stop
    rw [req] at stop
    simp only [Except.bind,bind] at stop
    split at stop
    · contradiction
    · exact ih stop

private theorem map_error {I A B : Type} {xs : List I} {f : I → Except B A} {e : B}
    (err : xs.mapM f = .error e) : ∃ i ∈ xs, f i = .error e := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at err
    cases first : f x with
    | error e =>
      rw [first] at err
      cases err
      exact ⟨x,List.mem_cons_self,first⟩
    | ok a =>
      rw [first] at err
      cases later : xs.mapM f with
      | error e =>
        rw [later] at err
        cases err
        obtain ⟨i,mem,hit⟩ := ih later
        exact ⟨i,List.mem_cons_of_mem x mem,hit⟩
      | ok b => rw [later] at err; contradiction

-- The native weight stream consists of fifteen ordinary scalars,
-- nine auxiliary scalars and one quotient scalar, in execution order.
def WeightStop (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)
    (r : Roots) (a : AdaptiveScaled.Head (Field sel)) (base d : Bytes) : Prop :=
  let z := (layout P).shift sel
  let mix := NativeFri.mix p.hash p.fuel sel.field (start p P r)
    (GoldLateHonest.header d (height P)) z a.1
  let rot := GoldRotatedLate.rotation sel (4*rows P) z
  let more := GoldRotatedLate.extraWeights p.hash p.fuel sel.field
    (GoldRotatedLate.message base u rot a.1 a.2)
  mix = .error .exhausted ∨
    ∃ ws, mix = .ok ws ∧ (more = none ∨
      ∃ ys, more = some ys ∧ ProtectedWeights.quotient p P sel u a d = none)

private theorem weights_or_stop (size : ∀ m n, (p.hash.b3 m n).length = n)
    {base d : Bytes} {a : AdaptiveScaled.Head (Field sel)}
    (hb : binding p P (start p P r) (word (r[1]?.getD 0)) (word (r[2]?.getD 0)) = some base)
    (hd : table p P sel u r a = some d) :
    (∃ ws, ProtectedWeights.native p P sel u r a = some ws) ∨
      WeightStop p P sel u r a base d := by
  let z := (layout P).shift sel
  let rot := GoldRotatedLate.rotation sel (4*rows P) z
  cases mix : NativeFri.mix p.hash p.fuel sel.field (start p P r)
      (GoldLateHonest.header d (height P)) z a.1 with
  | error e =>
    right; left
    have failed := mix
    unfold NativeFri.mix at failed
    obtain ⟨i,_,bad⟩ := map_error failed
    have eq := exhausted size sel.field _ (j:=0) (n:=p.fuel) bad
    exact eq ▸ mix
  | ok ws =>
    cases ext : GoldRotatedLate.extraWeights p.hash p.fuel sel.field
        (GoldRotatedLate.message base u rot a.1 a.2) with
    | none => exact .inr (.inr ⟨ws,mix,.inl ext⟩)
    | some ys =>
      cases quo : ProtectedWeights.quotient p P sel u a d with
      | none => exact .inr (.inr ⟨ws,mix,.inr ⟨ys,ext,quo⟩⟩)
      | some c =>
        left
        have len : (c :: (ws ++ GoldRotatedLate.coefficients ys)).length = 25 := by
          rw [List.length_cons,List.length_append,(NativeAddress.weights mix).1]; rfl
        dsimp only [rot,z] at ext mix
        simp only [ProtectedWeights.native,hb,hd,mix,ext,quo,Except.toOption,
          Option.bind_eq_bind,Option.bind_some,dif_pos len]
        exact ⟨_,rfl⟩

-- Field sampling can fail before all fold roots are known. Retain
-- the actual failed native draw as well as the exhausted challenge.
def FoldStop (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)
    (r : Roots) (o : Observation sel F E) : Prop :=
  nativeDraw p P sel u r (AdaptiveScaled.head o.1.1) o.1.2.1 = none ∧
  ∃ msg, NativeFri.challenge p.hash p.fuel sel.field msg = .error .exhausted

private theorem native_or_stop (size : ∀ m n, (p.hash.b3 m n).length = n)
    (fit : Fits P sel u o) {ws}
    (sample : ProtectedWeights.native p P sel u r (AdaptiveScaled.head o.1.1) = some ws) :
    (∃ n, native p P sel u r o.1 = some n) ∨ FoldStop p P sel u r o := by
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp sample
  obtain ⟨d,hd,later⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨_,mix,_⟩ := Option.bind_eq_some_iff.mp later
  cases hit : nativeDraw p P sel u r (AdaptiveScaled.head o.1.1) o.1.2.1 with
  | some tape =>
    left
    simp only [native,hd,hit,mix,Option.bind_eq_bind,Option.bind_some]
    exact ⟨_,rfl⟩
  | none =>
    right
    refine ⟨hit,?_⟩
    have ran := GoldLateHonest.complete (hash:=p.hash) (fuel:=p.fuel)
      (sel:=sel) (pin:=start p P r) (table:=d) (claim:=o.1.1.outside)
      fit.late (fun m => size m _)
    rcases ran with ⟨tape,draw⟩ | ⟨m,e,err⟩
    · unfold nativeDraw at hit
      rw [hd] at hit
      exact False.elim (Option.noConfusion (hit.symm.trans draw))
    · have eq := exhausted size sel.field m (j:=0) (n:=p.fuel) err
      exact ⟨m,eq ▸ err⟩

def EarlyStop (p : Prefix) (P : Record.Plan) (r : Roots)
    (V : E → E) (c : Bytes) : Prop :=
  let msg := GoldMix.seed c (keys p r) ++ "weights".toUTF8.data.toList
  let ctx := GoldMix.context p.hash.b3 c (keys p r)
  GoldSampler.challenges 177 (p.hash.b3 msg (8*1024)) = none ∨
    ((GoldMix.weights p.hash.b3 c (keys p r)).isSome ∧
    ∃ input ∈ GoldFriBuild.inputs p.hash.b3 (2^gold P) ctx V,
      GoldSampler.challenge (p.hash.b3 input (8*256)) = none)

-- Each alternative includes the earlier successful calls which
-- determined the failed stream. The early fold list ends on refusal.
def Refused (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)
    (r : Roots) (o : Observation sel F E) : Prop :=
  let a := AdaptiveScaled.head o.1.1
  ∃ base d,
    binding p P (start p P r) (word (r[1]?.getD 0)) (word (r[2]?.getD 0)) = some base ∧
    table p P sel u r a = some d ∧
    (WeightStop p P sel u r a base d ∨
      ∃ ws, ProtectedWeights.native p P sel u r a = some ws ∧
        (FoldStop p P sel u r o ∨
          ∃ c, commitment p P sel u r o.1 = some c ∧ EarlyStop p P r o.2.2.2.1 c))

private theorem early_or_stop (size : ∀ m n, (p.hash.b3 m n).length = n)
    (limit : ProtectedSetup.Limits P) (fit : Fits P sel u o)
    {c : Bytes} (ran : commitment p P sel u r o.1 = some c) :
    ((∃ ws, ProtectedWeights.gold p P sel u r o.1 = some ws) ∧
    ∃ ctx out, context p P sel u r o.1 = some ctx ∧
      GoldFriBuild.build p.hash.b3 (2^gold P) ctx o.2.2.2.1 = some out) ∨
    EarlyStop p P r o.2.2.2.1 c := by
  let msg := GoldMix.seed c (keys p r) ++ "weights".toUTF8.data.toList
  cases success : GoldSampler.challenges 177 (p.hash.b3 msg (8*1024)) with
  | none => exact .inr (.inl success)
  | some ws =>
    have count : ws.length = 177 := by
      unfold GoldSampler.challenges at success
      dsimp only at success
      split at success
      · rename_i le
        cases success
        rw [List.length_take,Nat.min_eq_left le]
      · contradiction
    have drawn : GoldMix.weights p.hash.b3 c (keys p r) = some ws := by
      unfold msg at success
      simp [GoldMix.weights,size,success,count,guard]
    let ctx := GoldMix.context p.hash.b3 c (keys p r)
    cases hit : GoldFriBuild.build p.hash.b3 (2^gold P) ctx o.2.2.2.1 with
    | some out =>
      exact .inl ⟨⟨ws,by rw [ProtectedWeights.gold,ran]; exact drawn⟩,
        ctx,out,by rw [context,ran]; rfl,hit⟩
    | none =>
      obtain ⟨lo,hi⟩ := depth_bounds limit
      have len : ctx.length = 32 := size _ _
      exact .inr (.inr ⟨Option.isSome_iff_exists.mpr ⟨_,drawn⟩,
        GoldFriBuild.refused ⟨len,Nat.pow_le_pow_right (by decide : 0 < 2) lo,
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega),by rw [Nat.log2_two_pow]⟩
          fit.early (fun m => size m _) hit⟩)

theorem complete (roots : Roots) (size : ∀ m n, (p.hash.b3 m n).length = n)
    (limit : ProtectedSetup.Limits P) (fit : Fits P sel u o) (nonce : p.nonce.length = 32)
    (nz : (layout P).shift sel ≠ 0) (small : GoldParts.Bounded parts) :
    ((∃ ws, ProtectedWeights.native p P sel u roots (AdaptiveScaled.head o.1.1) = some ws) ∧
      (∃ ws, ProtectedWeights.gold p P sel u roots o.1 = some ws) ∧
      Ready p P sel u roots o parts) ∨ Refused p P sel u roots o := by
  have width : NativeMerkle.Proper p.hash := fun m => size m _
  obtain ⟨d,hd⟩ := table_live width P sel u roots (AdaptiveScaled.head o.1.1)
  obtain ⟨b,hb,_⟩ := Option.bind_eq_some_iff.mp hd
  rcases weights_or_stop size hb hd with ⟨ws,paid⟩ | stop
  · rcases native_or_stop size fit paid with ⟨n,hit⟩ | stopped
    · obtain ⟨c,ran⟩ := commitment_live width fit hit
      rcases early_or_stop size limit fit ran with ⟨good,ctx,out,hc,last⟩ | refused
      · exact .inl ⟨⟨_,paid⟩,good,n,ctx,out,hit,hc,last,
          (limits width limit nonce nz small hit last).2.2.2⟩
      · exact .inr ⟨b,d,hb,hd,.inr ⟨_,paid,.inr ⟨c,ran,refused⟩⟩⟩
    · exact .inr ⟨b,d,hb,hd,.inr ⟨_,paid,.inl stopped⟩⟩
  · exact .inr ⟨b,d,hb,hd,.inl stop⟩

#print axioms complete
end
end No.GoldEnvelope
