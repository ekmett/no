import CaseHead

/- The projected dependent handler keeps its constructor's exact
   telescope. Only its conclusion changes, to the outer motive applied
   to the indices produced by that constructor. -/
namespace No.EventText.CasePrefix
open Index IndexEvents IndexPositive
open Eliminators (telescope)

private theorem under_index (j : Nat) :
    MotiveBody.underIndex (motiveId j) = motiveId j := by
  funext n
  simp [MotiveBody.underIndex,liftFree,ren,motiveId,renAll,boundIndices_rename]

private theorem rename_motive (τ κ : Nat → Nat) (j : Nat) :
    renAll id τ κ ∘ motiveId j = motiveId (κ j) := by
  funext n
  simp only [Function.comp_apply,motiveId,renAll]
  rw [← liftMany_id n,boundIndices_rename]

-- While traversing ordinary fields and erased binders, only a motive
-- binder changes the lexical rank of the enclosing result family.
private theorem projected_arm {ks : Roles} {head f t k count c a}
    (key : Form.dataRaw head = .atom k)
    (ctor : resolve ks f .nil = some c)
    (arm : projectedArm .dependent head (count+1+ks.length) [] f = some t)
    (read : resolve (ks ++ methodScope count) t .nil = some a) :
    Track (motiveId (ks.count .motive)) (telescope f.dataRaw).1.length
      (normal c) (normal a) := by
  induction f generalizing ks c a t with
  | all _ _ ih | allMotive _ _ _ ih | implicitNat _ ih =>
    simp [resolve,projectedArm,shiftPending,Option.bind_eq_some_iff] at ctor arm
    obtain ⟨_,base,rfl⟩ := ctor
    obtain ⟨_,branch,rfl⟩ := arm
    simp [resolve,Option.bind_eq_some_iff] at read
    obtain ⟨_,inside,rfl⟩ := read
    simp only [Form.dataRaw,telescope,List.length_cons,normal]
    have tracked := ih base branch inside
    simp at tracked
    first
    | exact Track.ty (by rwa [weakenTy,ren,rename_motive])
    | exact Track.motive (by rwa [weakenMotive,rename_motive])
    | exact Track.ix (by rwa [under_index])
  | arr _ q dom _ _ ih =>
    simp [projectedArm,recursiveIndex,shiftPending,Option.bind_eq_some_iff] at arm
    obtain ⟨_,branch,rfl⟩ := arm
    by_cases nat : dom = .atom 0
    · simp [resolve,nat,Option.bind_eq_some_iff] at ctor read
      obtain ⟨_,base,rfl⟩ := ctor
      obtain ⟨_,inside,rfl⟩ := read
      simp only [Form.dataRaw,telescope,List.length_cons,normal]
      apply Track.ix
      rw [under_index]
      simpa [List.count_cons] using ih base branch inside
    · obtain ⟨_,field,_,base,rfl⟩ := implication nat ctor
      obtain ⟨_,arg,_,inside,rfl⟩ := implication nat read
      obtain rfl := Option.some.inj (arg.symm.trans (resolve_append field (methodScope count)))
      simp only [Form.dataRaw,telescope,List.length_cons,normal]
      apply Track.arrow
      simpa [List.count_cons] using ih base branch inside
  | atom | head | natArg =>
    rw [projectedArm] at arm
    obtain ⟨xs,sp,rfl⟩ := Option.map_eq_some_iff.mp arm
    rw [natSpine_raw key sp,telescope_apps (h:=.atom k) rfl]
    rw [natSpine_eq sp] at ctor
    obtain ⟨ys,ix,found⟩ := resolve_nats key ctor
    rw [projectedResult,motive_read ix] at read
    cases read
    exact Track.closed found _
  | _ => simp [projectedArm] at arm

private theorem outer_indices {ks : Roles} {f i m c a body}
    (n : Nat) (ctor : readTy [] f = some c)
    (read : resolve ks (implicitParams (List.replicate n .nat) body) .nil = some a)
    (finish : ∀ b, resolve (List.replicate n .index ++ ks) body .nil = some b →
      Head i m (telescope f.dataRaw).1.length 0 (normal c) (normal b)) :
    Head i m (telescope f.dataRaw).1.length n (normal c) (normal a) := by
  induction n generalizing ks a with
  | zero => exact finish _ read
  | succ n ih =>
    simp [List.replicate_succ,implicitParams,resolve,Option.bind_eq_some_iff] at read
    obtain ⟨_,read,rfl⟩ := read
    apply Head.ix
    rw [weaken,ren,← normal_renAll,read_fixed ctor]
    refine ih read ?_
    intro b next
    exact finish _ (by simpa [List.replicate_succ',List.append_assoc] using next)

private theorem map_length {f : α → Option β} {xs ys} (ok : List.mapM f xs = some ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons _ _ ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,tail,rfl⟩ := ok
    simp [ih tail]

theorem projected {d : DataBlock} {i name f t c a}
    (chosen : d.ctors[i]? = some (name,f)) (product : d.projected .dependent = some t)
    (ctor : readTy [] f = some c) (elim : readTy [] t = some a) :
    Head i d.ctors.length (telescope f.dataRaw).1.length (d.params.length+1)
      (normal c) (normal a) := by
  obtain ⟨_,first,rest,arms,rfl⟩ := DataBlock.projected_shape product
  have head := d.checkedCase.1
  have ne : d.head ≠ .atom 0 := by intro h; rw [h] at head; contradiction
  have length := map_length arms
  simp only [List.length_map,List.length_cons] at length
  have hit : (d.ctors.map Prod.snd)[i]? = some f := by simp [chosen]
  obtain ⟨_,arm,found⟩ := mapped_slot arms hit
  simp [readTy,projectedCase,resolve,guard,Option.bind_eq_some_iff,-List.map_reverse] at elim
  obtain ⟨_,⟨_,body,rfl⟩,_⟩ := elim
  rw [length,normal]
  apply Head.motive
  rw [weakenMotive,← normal_renAll,read_fixed ctor]
  refine outer_indices d.params.length ctor body ?_
  intro term bind
  obtain ⟨_,subj,_,arrows,rfl⟩ := implication (not_nat _ ne) bind
  obtain ⟨_,table,_,last,rfl⟩ := implication (table_not_nat arms) arrows
  rw [subject_nats] at subj
  obtain ⟨ys,indices,atSubj⟩ := resolve_nats head subj
  obtain rfl := Option.some.inj (last.symm.trans (projected_target _ indices))
  obtain ⟨_,read,choice⟩ := select_tuple found table
  simp [readTy,guard,Option.bind_eq_some_iff] at ctor
  have method := projected_arm (ks:=[]) (count:=d.params.length) head ctor.2.1 arm read
  rw [normal,normal]
  exact Head.done (choice.map normal (fun _ _ => rfl)) (.dependent method (Track.closed atSubj 0))

#print axioms projected
end No.EventText.CasePrefix
