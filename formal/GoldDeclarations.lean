import GoldRaw

/- Every declaration needed by replay is published within a BLAKE3
   input. The final path draw on each side includes every fold root. -/
namespace No.GoldDeclarations
open Encoding GoldLink GoldPublication MerklePrefix
open NativeWorld (Tape hashes xof)
open GoldProtocol (Mode)
open NativeMerkle (pin)
open GoldRaw (Asked)
variable {m : Mode} {P : Record.Plan} {source : String} {fuel : Nat}
  {proof : Bytes} {v : View} {hash : NativeFri.Suite} {root : Pin} {b : Bytes}

private def Block (root : Pin) (b : Bytes) : Prop := ∃ x y : Bytes, b = x ++ root.val ++ y

private theorem Block.window (h : Block root b) : root ∈ windows b := by
  obtain ⟨x,y,rfl⟩ := h
  exact contains x y root

private theorem Block.append (h : Block root b) (s : Bytes) : Block root (b ++ s) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨x,y ++ s,List.append_assoc ..⟩

private theorem at_end (s : Bytes) (r : Pin) : Block r (s ++ r.val) :=
  ⟨s,[],(List.append_nil _).symm⟩

private theorem first_eq (read : General hash fuel m source proof v) :
    v.keys.first = pin v.frame.early := by
  obtain ⟨_,_,_,_,_,f,found,_,_,_,_,h,_⟩ := GoldProtocol.linkedMember read.2.1
  obtain rfl := Option.some.inj (found.symm.trans read.1)
  rw [(root_eq read.2.2.1).1, h]

private theorem helper {r : GoldTables.Roots} (ctx tail : Bytes)
    (mem : root ∈ r.last :: r.mask.toList) :
    root ∈ windows (GoldMix.seed ctx r ++ tail) := by
  apply Block.window
  apply Block.append
  rw [GoldMix.seed]
  rcases List.mem_cons.mp mem with rfl|mask
  · exact (at_end _ _).append _
  · have eq := Option.mem_toList.mp mask
    rw [show r.mask = some root from eq]
    exact ⟨"No/gold/agreement/v3".toUTF8.data.toList ++ ctx ++ r.last.val ++ [1],[],by simp⟩

private theorem early_chain (ls : List GoldFri.Layer) (state : Bytes)
    (hit : Block root state ∨ root ∈ ls.map Prod.fst) :
    Block root (GoldEarlyAgenda.finish state ls) := by
  induction ls generalizing state with
  | nil => exact hit.resolve_right (by simp)
  | cons head tail ih =>
    obtain ⟨d,beta⟩ := head
    rw [GoldEarlyAgenda.finish,GoldEarlyAgenda.foldInput]
    apply ih
    rcases hit with h|h
    · exact .inl ((h.append _).append _)
    rcases List.mem_cons.mp h with same|rest
    · change root = d at same
      subst d
      exact .inl ((at_end _ _).append _)
    · exact .inr rest

private theorem late_chain {M : PrimeField.Modulus}
    (ls : List (Bytes × PrimeField.Residue M)) (state : Bytes)
    (hit : Block root state ∨ root.val ∈ ls.map Prod.fst) :
    Block root (GoldLateAgenda.chain M state ls).2 := by
  induction ls generalizing state with
  | nil => exact hit.resolve_right (by simp)
  | cons head tail ih =>
    obtain ⟨d,beta⟩ := head
    rw [GoldLateAgenda.chain]
    apply ih
    rcases hit with h|h
    · exact .inl ((h.append _).append _)
    rcases List.mem_cons.mp h with same|rest
    · change root.val = d at same
      subst d
      exact .inl ((at_end _ _).append _)
    · exact .inr rest

private theorem late_shape (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    let r := v.run.late
    r.transcript.betas.length = r.transcript.roots.length ∧
    (∀ d ∈ r.transcript.roots, d.length = 32) ∧
    ∃ extra messages ws,
      GoldTyped.late hash fuel P source v m =
        GoldLateRegistry.requests (params m P) fuel v.run.pin r
          (GoldLateRegistry.frame v.frame.late r extra) messages ws := by
  have call := GoldReplay.routedGeneral parsed read
  cases m with
  | plain =>
    have verified := (GoldProtocol.plain call).1
    obtain ⟨_,_,_,_,_,derived⟩ := GoldLate.sources verified
    obtain ⟨c,hit,_⟩ := GoldLateAgenda.plain_sources (hist:=[]) (p:=params .plain P) verified
    refine ⟨(NativeMerkle.derived_lengths derived).1,(GoldLateRoles.plain_frame verified).width,?_⟩
    change GoldLate.quotientWeight hash fuel v.run.late.transcript = some c at hit
    rw [GoldTyped.late,GoldLateRegistry.plain]
    rw [hit]
    exact ⟨_,_,_,rfl⟩
  | padded =>
    have verified := GoldReplay.padded call
    obtain ⟨_,_,_,_,_,derived⟩ := GoldRotatedLate.sources verified
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pre,_⟩ := GoldRotatedLate.derived derived
    obtain ⟨_,_,_,_,_,_,_,aligned⟩ := pre
    obtain ⟨_,_,_,bind,_,draw,hit,_⟩ :=
      GoldLateAgenda.padded_sources (hist:=[]) (p:=params .padded P) verified
    refine ⟨aligned,(GoldLateRoles.padded_frame verified).width,?_⟩
    simp only [GoldTyped.late,GoldLateRegistry.padded,bind,draw,hit]
    exact ⟨_,_,_,rfl⟩

private theorem early_path (read : General hash fuel m source proof v)
    (hit : root ∈ v.packet.fri.commitments.map Prod.fst) :
    ∃ d ∈ GoldEarlyRegistry.requests (params m P) hash v.keys v.packet v.run.late.context m.r v.spec,
      root ∈ windows (GoldEarlyRole.message d) := by
  rw [GoldEarlyRegistry.requests,dif_pos (GoldEarlyAgenda.inputs read.2.2.2.2).1]
  refine ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self),?_⟩
  rw [GoldEarlyRole.message,GoldEarlyAgenda.pathInput]
  exact ((early_chain _ _ (.inr hit)).append _).window

private theorem late_path (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) {d : Bytes}
    (hit : d ∈ v.run.late.transcript.roots) :
    ∃ a ∈ GoldTyped.late hash fuel P source v m, pin d ∈ windows a.msg := by
  obtain ⟨aligned,width,_,_,_,eq⟩ := late_shape parsed read
  rw [eq,GoldLateRegistry.requests]
  refine ⟨_,List.mem_append_right _ List.mem_cons_self,?_⟩
  have inside : (pin d).val ∈ (v.run.late.transcript.roots.zip
      v.run.late.transcript.betas).map Prod.fst := by
    rw [List.map_fst_zip (Nat.le_of_eq aligned.symm)]
    simpa [NativeMerkle.pin,width d hit] using hit
  exact ((late_chain _ _ (.inr inside)).append _).window

private theorem parts (read : General hash fuel m source proof v)
    (proper : NativeMerkle.Proper hash)
    (hit : Event.declare root ∈ GoldRelease.traffic proper m v) :
    Event.declare root ∈ GoldLate.declarations v.frame.late v.run.late ∨
      root ∈ GoldTableHistory.roots v.keys v.packet := by
  rcases List.mem_append.mp hit with late|early
  · left
    cases m
    · rcases List.mem_append.mp late with h|h
      · exact h
      obtain ⟨_,bad⟩ := GoldLate.digests_raw proper _ _ _ h
      cases bad
    · rcases List.mem_append.mp late with h|h
      · exact h
      obtain ⟨_,bad⟩ := GoldRotatedLate.digests_raw proper _ _ _ _ h
      cases bad
  · right
    rcases List.mem_append.mp early with h|h
    · obtain ⟨d,mem,same⟩ := List.mem_map.mp h
      exact (Event.declare.inj same) ▸ mem
    obtain ⟨_,bad⟩ := GoldTableHistory.emitted read.2.2.2.2 _ h
    cases bad

theorem declarations (ω : Tape) (parsed : TextRecord.decodePlan source = some P)
    (read : General (hashes ω) fuel m source proof v) {es : List NativeCalls.Entry}
    (wrappers : GoldRaw.Wrappers m P source ω v es)
    (issued : ∀ id ∈ GoldZero.requests parsed read, ∃ k ∈ GoldTyped.inputs id, Asked es k)
    (hit : Event.declare root ∈ GoldRelease.traffic (NativeJoint.proper xof ω) m v) :
    ∃ b, Asked es (.blake,b) ∧ root ∈ windows b := by
  let valid := NativeJoint.proper xof ω
  have outer (role : GoldOuterRole.Role)
      (mem : role ∈ GoldOuterReplay.calls valid m P source v) (r : Pin)
      (ref : r ∈ role.references) : ∃ b, Asked es (.blake,b) ∧ r ∈ windows b :=
    ⟨_,wrappers.1 role mem,GoldOuterRole.contains role ref⟩
  rcases parts read valid hit with late|early
  · obtain ⟨d,mem,eq⟩ := List.mem_map.mp late
    have same : pin d = root := Event.declare.inj eq
    subst root
    rcases List.mem_cons.mp mem with rfl|tail
    · exact outer (GoldOuterReplay.trace P v) (by simp [GoldOuterReplay.calls])
        _ (.tail _ List.mem_cons_self)
    rcases List.mem_cons.mp tail with rfl|layer
    · exact outer (GoldOuterReplay.pair valid m P source v) (by simp [GoldOuterReplay.calls])
        _ (.tail _ (.tail _ List.mem_cons_self))
    obtain ⟨a,mem,ref⟩ := late_path parsed read layer
    obtain ⟨k,stream,ask⟩ := issued (.late a)
      (List.mem_append_left _ (.tail _ (List.mem_map_of_mem mem)))
    obtain rfl := List.mem_singleton.mp stream
    exact ⟨_,ask,ref⟩
  · rw [GoldTableHistory.roots,List.mem_cons,List.mem_cons,List.mem_append] at early
    rcases early with rfl|rfl|mask|layer
    · rw [first_eq read]
      exact outer (GoldOuterReplay.selector valid m P source v.frame) (by simp [GoldOuterReplay.calls])
        _ (.tail _ (.tail _ List.mem_cons_self))
    · exact ⟨_,wrappers.2,helper _ _ List.mem_cons_self⟩
    · exact ⟨_,wrappers.2,helper _ _ (.tail _ mask)⟩
    obtain ⟨d,mem,ref⟩ := early_path (P:=P) read layer
    obtain ⟨k,stream,ask⟩ := issued (.early d)
      (List.mem_append_right _ (List.mem_map_of_mem mem))
    rw [GoldTyped.inputs,GoldEarlyRole.inputs_eq,List.mem_singleton] at stream
    exact ⟨_,stream ▸ ask,ref⟩

#print axioms declarations

private theorem weaken {hist : History} {a : Pin}
    (dep : GoldWatch.Depends GoldReferences.watch hist a root) :
    GoldWatch.Depends windows hist a root := by
  induction dep with
  | root => exact .root
  | step _ msg ref ih => exact .step ih msg ((GoldReferences.reserved _).2 ref)

open GoldLateRegistry in
private theorem weight_root {p : LinkedRetry.Parameters} {s : NativeProjection.Selection}
    {d : Descriptor p} (fuel : Nat) (f : Frame s) (prev ws : List (F s)) (msgs : List Bytes)
    (mem : d ∈ weights p fuel f prev msgs ws) : roots d = f.roots := by
  induction msgs generalizing prev ws with
  | nil => simp [weights] at mem
  | cons m tail ih =>
    cases ws with
    | nil => simp [weights] at mem
    | cons x xs =>
      rw [weights,List.mem_cons] at mem
      rcases mem with rfl|h
      · rfl
      exact ih _ _ h

open GoldLateRegistry in
private theorem fold_root {p : LinkedRetry.Parameters} {s : NativeProjection.Selection}
    {d : Descriptor p} (fuel : Nat) (g z : F s) (state : Bytes)
    (ls : List (Bytes × F s)) (sizes : ∀ x ∈ ls, x.1.length = 32)
    (mem : d ∈ folds p fuel s g z (GoldLateAgenda.chain s.field state ls).1 ls)
    (key : root ∈ roots d) : root ∈ windows d.msg := by
  induction ls generalizing state g z with
  | nil => simp [GoldLateAgenda.chain,folds] at mem
  | cons head tail ih =>
    obtain ⟨r,a⟩ := head
    simp only [GoldLateAgenda.chain,folds,List.mem_cons] at mem
    rcases mem with rfl|h
    · obtain rfl := List.mem_singleton.mp key
      have len : r.length = 32 := sizes _ List.mem_cons_self
      change pin r ∈ windows (state ++ r)
      rw [NativeMerkle.pin,dif_pos len]
      exact (at_end state ⟨r,len⟩).window
    exact ih _ _ _ (fun _ hit => sizes _ (.tail _ hit)) h

open GoldLateRegistry in
private theorem late_root (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) {d : Descriptor (params m P)}
    (mem : d ∈ GoldTyped.late hash fuel P source v m) (key : root ∈ roots d) :
    root ∈ [pin v.frame.late.trace,pin v.frame.late.mask] ∨ root ∈ windows d.msg := by
  obtain ⟨_,width,extra,msgs,ws,eq⟩ := late_shape parsed read
  have sizes : ∀ x ∈ v.run.late.transcript.roots.zip v.run.late.transcript.betas,
      x.1.length = 32 := fun _ hit => width _ ((List.of_mem_zip hit).1)
  rw [eq,requests] at mem
  rcases List.mem_append.mp mem with support|last
  · rcases List.mem_append.mp support with w|f
    · rw [weight_root _ _ _ _ _ w] at key
      exact .inl key
    · exact .inr (fold_root _ _ _ _ _ sizes f key)
  obtain rfl := List.mem_singleton.mp last
  rcases List.mem_append.mp key with base|layer
  · exact .inl base
  obtain ⟨⟨r,beta⟩,inLs,rfl⟩ := List.mem_map.mp layer
  have len : r.length = 32 := sizes _ inLs
  have hit := List.mem_map_of_mem (f:=Prod.fst) inLs
  have ref : (pin r).val ∈ (v.run.late.transcript.roots.zip
      v.run.late.transcript.betas).map Prod.fst := by
    simpa [NativeMerkle.pin,len] using hit
  exact .inr ((late_chain _ _ (.inr ref)).append _).window

open GoldEarlyRegistry GoldEarlyRole in
private theorem early_root {hist : History}
    (read : General hash fuel m source proof v)
    (logged : Published hist hash v.run.late.context v.keys)
    {d : Descriptor (params m P)}
    (mem : d ∈ requests (params m P) hash v.keys v.packet v.run.late.context m.r v.spec)
    (key : root ∈ roots d) :
    root = v.keys.first ∨ ∃ origin ∈ windows (message d),
      GoldWatch.Depends windows hist origin root := by
  have ok := read.2.2.2.2
  obtain ⟨_,r,name,src,_,resolved⟩ := recovered ok mem
  cases r with
  | context => contradiction
  | weights previous =>
    change previous = _ at src
    subst previous
    obtain rfl := Option.some.inj resolved
    rcases List.mem_cons.mp key with eq|rest
    · exact .inl eq
    right
    refine ⟨root,?_,.root⟩
    rw [GoldEarlyRole.message,GoldEarlyRole.bytes,seed_eq (sizes ok).1]
    exact helper _ _ rest
  | fold ctx depth past r =>
    obtain rfl := Option.some.inj resolved
    obtain rfl := List.mem_singleton.mp key
    exact .inr ⟨_,(at_end _ _).window,.root⟩
  | paths ctx depth ls terminal =>
    obtain rfl := Option.some.inj resolved
    rcases List.mem_append.mp key with base|layers
    · rcases List.mem_cons.mp base with eq|rest
      · exact .inl eq
      right
      have ref := parent_window (.paths ctx depth ls terminal)
      rw [GoldEarlyRole.parent,src.1] at ref
      refine ⟨_,?_,.step .root logged (helper _ _ rest)⟩
      rw [GoldEarlyRole.message,src.1]
      exact ref
    · exact .inr ⟨root,((early_chain _ _ (.inr layers)).append _).window,.root⟩

theorem declared_before {hist : History} {id : GoldTyped.Request m P}
    (parsed : TextRecord.decodePlan source = some P) (read : General hash fuel m source proof v)
    (proper : NativeMerkle.Proper hash) (logged : GoldPriorBytes.Logged proper m P source v hist)
    (req : id ∈ GoldZero.requests parsed read) (hit : (.blake,b) ∈ GoldTyped.inputs id)
    (r : Pin) (mem : r ∈ GoldTyped.roots id) :
    ∃ origin ∈ windows b, GoldWatch.Depends windows hist origin r := by
  obtain ⟨origin,mark,_,bits,trace,mask⟩ :=
    GoldPriorBytes.reachable proper parsed read logged req hit
  have first := (GoldReferences.reserved b).2 mark
  rw [GoldZero.requests,List.mem_append,List.mem_cons] at req
  rcases req with (rfl|late)|early
  · change r ∈ [pin v.frame.early,pin v.frame.late.trace,pin v.frame.late.mask] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨_,first,weaken bits⟩
    · exact ⟨_,first,weaken trace⟩
    · exact ⟨_,first,weaken mask⟩
  · obtain ⟨d,h,rfl⟩ := List.mem_map.mp late
    rcases late_root parsed read h mem with top|window
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at top
      rcases top with rfl|rfl
      · exact ⟨_,first,weaken trace⟩
      · exact ⟨_,first,weaken mask⟩
    have eq : b = d.msg := congrArg Prod.snd (List.mem_singleton.mp hit)
    exact ⟨r,eq.symm ▸ window,.root⟩
  · obtain ⟨d,h,rfl⟩ := List.mem_map.mp early
    rw [GoldTyped.inputs,GoldEarlyRole.inputs_eq,List.mem_singleton] at hit
    have eq : b = GoldEarlyRole.message d := congrArg Prod.snd hit
    rcases early_root read logged.context h mem with same|linked
    · rw [same,first_eq read]
      exact ⟨_,first,weaken bits⟩
    · rw [eq]
      exact linked

#print axioms declared_before
end No.GoldDeclarations
