import GoldAdmissionStream
import GoldAdmissionAdaptive
import GoldLFSearchPrivacy

/- The marked and LF preparations used by CheckProjection. Retain
   the fixed disclosure line and the LF claim alongside the two
   stream programs. Neither depends on the entropy or hash suite. -/
namespace No.GoldAdmissionStream
set_option autoImplicit false

-- The disclosure comes from the checked original record, even
-- when the specialized statement then requires limb conversion.
theorem marked (d : GoldAdmissionAdaptive.Case) {v : ByteArray}
    (ok : PublicBatch.Published d.toStatement v) :
    (∃ line : String, line.toUTF8 = d.claims ∧ ∀ h, ∃ job,
      PublicAdmission.writer h 256 .padded d.plan d.relation v = .ok (line,job)) ∧
    Prepared d.link v
      (fun h => (PublicAdmission.writer h 256 .padded d.plan d.relation v).map Prod.snd)
      (fun h => PublicAdmission.prepare h 256 .padded d.plan d.relation d.claims) := by
  obtain ⟨_,_,original,_,_⟩ := GoldAdmissionAdaptive.linked d ok
  obtain ⟨_,_,ys,_,_,_,_,_,compiled,mapped⟩ := original
  obtain ⟨line,published,claims⟩ := Option.map_eq_some_iff.mp ok
  rw [← claims] at compiled
  have written := fun h => PublicAdmission.writer_iff.mpr
    ⟨published,_,_,compiled,GoldAdmission.Crossing.prepared d.selected mapped h⟩
  refine ⟨⟨line,claims,fun h => ⟨_,written h⟩⟩,ok,?_,?_⟩
  · intro h
    refine ⟨_,by rw [written h]; rfl,?_⟩
    intro tape
    change _ = PublicAdmission.issue h .padded d.plan d.relation v tape
    rw [PublicAdmission.issue,written]
    rfl
  · intro h
    apply PublicAdmission.prepare_iff.mpr
    exact ⟨_,_,d.derived,d.rendered,by rw [GoldAdmission.prepareReader,d.selected]; rfl⟩

-- A graph and a source-only search can use the same simulator for
-- the fixed public source. The record is private and used only to
-- index the existing release theorem. The actual jobs use the
-- original graph or search preparation and the source-only reader.
theorem spine (d : GoldLFAdaptive.Case) {request : GoldLFSearchPrivacy.Request}
    (ok : (GoldLFSearchPrivacy.prepare d.source request).isSome) :
    (∀ h, ∃ r, GoldLFAdmission.prepare h 256 .padded d.source = .ok (d.claim,r)) ∧
    ∃ full, GoldLFSearchPrivacy.prepare d.source request = some (d.text,full) ∧
      Prepared (GoldLFSearchPrivacy.link d) full.toUTF8
        (fun h => GoldLFSearchPrivacy.job d.source h request)
        (fun h => (GoldLFAdmission.prepare h 256 .padded d.source).map Prod.snd) := by
  obtain ⟨full,_,_,prepared,mapped,written⟩ := GoldLFSearchPrivacy.prepared d ok
  have read (h : NativeFri.Suite) : GoldLFAdmission.prepare h 256 .padded d.source =
      .ok (d.claim,GoldVerifierInput.reader h 256 .padded d.route.text) :=
    GoldLFAdmission.prepare_iff.mpr ⟨_,d.built,by rw [GoldAdmission.prepareReader,d.selected]⟩
  refine ⟨fun h => ⟨_,read h⟩,full,prepared,⟨_,mapped.parsed,mapped.original⟩,?_,?_⟩
  · intro h
    refine ⟨_,written h,?_⟩
    intro tape
    change _ = GoldAdmission.issue h .padded d.text.toUTF8 full.toUTF8 tape
    rw [GoldAdmission.issue,GoldAdmission.Crossing.prepared d.selected mapped]
    rfl
  · intro h
    rw [read]
    rfl

#print axioms marked
#print axioms spine
end No.GoldAdmissionStream
