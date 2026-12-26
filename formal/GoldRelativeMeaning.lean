import GoldLFAdmissionSound
import LFRelativeTapeMeaning

/- A proof-side consequence of the existing single-file reader. All
   eligible interpretations refer to the same decoded witness. No
   tracking choice, interpretation or extra check enters the verifier. -/
namespace No.GoldRelative
set_option autoImplicit false
open LFRelative (Target Solution Track Valid Actions Holds uniformSortedWith sortedWith)
open GoldSpine (Original)
open LFRelativeRoute (select)

variable {input : ByteArray} {path source : String} {t : Target source path}

def Interpreted (input : ByteArray) (t : Target source path) :=
  Claim input (.relative t) ∧
    ∃ xs e, Record.check t.tape xs = true ∧ t.read xs = some e ∧ Solution t e ∧
      ∀ m : Track, uniformSortedWith m t.s t.bs →
        sortedWith m t.s.signature t.s.goal e ∧
        ∀ M, Valid M t.s.decls → Actions m M t.s.decls → Holds M [] t.s.goal

theorem interpreted (raw : Original input source) (built : select path source = some (.relative t))
    (ok : Established input path) : Interpreted input t := by
  obtain ⟨xs,checked⟩ := (established_iff raw built).mp ok
  obtain ⟨e,read,solution⟩ := t.extract checked
  obtain ⟨_,_,chosen⟩ := solution.picked
  refine ⟨(fixed raw built).mp (inhabited ok),xs,e,checked,read,solution,fun m all => ?_⟩
  have covered := LFRelative.uniform_sortedWith all chosen
  exact ⟨covered,solution.holdsWith covered⟩

theorem Interpreted.holdsWith {m : Track} (claim : Interpreted input t)
    (all : uniformSortedWith m t.s t.bs) (M : LFRelative.Model)
    (valid : Valid M t.s.decls) (actions : Actions m M t.s.decls) : Holds M [] t.s.goal := by
  obtain ⟨_,_,_,_,_,_,each⟩ := claim
  exact (each m all).2 M valid actions

theorem Interpreted.holds (claim : Interpreted input t)
    (all : LFRelative.uniformSorted t.s t.bs) (M : LFRelative.Model)
    (valid : Valid M t.s.decls) : Holds M [] t.s.goal :=
  claim.holdsWith all M valid (Actions.none _ _)

#print axioms interpreted
#print axioms Interpreted.holdsWith
#print axioms Interpreted.holds
end No.GoldRelative

namespace No.GoldLFAdmission
set_option autoImplicit false
open NativeWorld (hashes)

-- The same monitored event bounds failure of the original claim or
-- of any conditional interpretation. No separate draw is needed.
theorem relative_models {path source : String} {input : ByteArray}
    {t : LFRelative.Target source path} (raw : GoldSpine.Original input source)
    (built : LFRelativeRoute.select path source = some (.relative t))
    (mode : GoldProtocol.Mode) (obs : GoldFinish.Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some t.text) mode obs) (fun ω =>
      ∃ b ∈ obs.value (hashes ω), ∃ c reader,
        prepare (hashes ω) 256 mode (.file path input) = .ok (c,reader) ∧
        reader.run b = true ∧ ¬ (c = .relative ∧ GoldRelative.Interpreted input t)) := by
  have bound := sound (.file path input) mode obs
  rw [monitor,relative_statement raw built] at bound
  refine ⟨bound.1,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) bound.2⟩
  rintro ω _ ⟨b,sent,c,reader,ready,pass,no⟩
  obtain ⟨_,compiled,_⟩ := prepare_iff.mp ready
  have plan : GoldRelative.plan input path = some t.text :=
    GoldRelative.plan_iff.mpr ⟨_,raw,_,built,rfl⟩
  simp only [compile,plan,Option.map_some,Option.some.injEq,Prod.mk.injEq] at compiled
  exact ⟨⟨b,sent,by rw [read,ready]; exact pass⟩,
    fun ok => no ⟨compiled.1.symm,GoldRelative.interpreted raw built ok⟩⟩

#print axioms relative_models
end No.GoldLFAdmission
