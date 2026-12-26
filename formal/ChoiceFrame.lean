import ChoiceExact

/- Append public words after the entire selector block. They bind no
   private inputs. Original positions keep their absolute addresses. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open Record (prepare values)
open PermutationTape (payload)

def framed (p : Tape) (post : List Nat) : Record.Plan :=
  { p.plan with slots := p.plan.slots ++ post.map some }

variable {ns js words cells post : List Nat} {ts : List Observation} {p : Tape}

theorem width (hit : build ns ts = some p) : p.plan.width = 256 := by
  obtain ⟨_,_,_,_,rfl⟩ := built hit
  rfl

theorem framed_sound (hit : build ns ts = some p)
    (ready : prepare (framed p post) words = some cells)
    (ok : Record.check (framed p post) words = true) :
    Valid ns ts (p.decode (values cells)) ∧ p.encode (p.decode (values cells)) = some words := by
  obtain ⟨_,bind,_,pass⟩ := Record.check_iff.mp ok
  cases bind.unique (Record.prepare_iff.mp ready).1
  have unit : (framed p post).slots[0]? = some (some 1) := by
    obtain ⟨_,_,_,_,rfl⟩ := built hit
    rfl
  have same := PermutationTape.bound_words (v:=values cells) (start:=0)
    bind (fun i x h => by simp [values,h])
  simp only [framed,PermutationTape.payload_append,PermutationTape.public_payload,
    List.append_nil] at same
  simpa only [same] using canonical hit (bind.literal unit) pass

theorem framed_complete (hit : build ns ts = some p) (small : ∀ k ∈ post, k < 2^256)
    (valid : Valid ns ts js) :
    ∃ words cells, p.encode js = some words ∧ prepare (framed p post) words = some cells ∧
      Record.check (framed p post) words = true ∧ p.decode (values cells) = js := by
  obtain ⟨ws,enc,bound,tiny,read⟩ := realize hit valid
  have binding : Record.Binds (framed p post).slots ws ((1::ws) ++ post) := by
    simpa only [List.append_nil,framed] using
      PermutationTape.bind_append bound (PermutationTape.public_bind post)
  have fits : Record.InRange (framed p post) ((1::ws) ++ post) := by
    rw [Record.InRange,framed,width hit]
    refine ⟨List.forall_mem_append.mpr ⟨List.forall_mem_cons.mpr
      ⟨by decide,fun x h => Nat.lt_of_le_of_lt (tiny _ h) (by decide)⟩,small⟩,?_⟩
    rw [List.length_append,bound.width]
    exact fun g hg i hi => Nat.lt_of_lt_of_le ((limits hit).2.2 g hg i hi) (Nat.le_add_right ..)
  obtain ⟨ok,same⟩ := read _ (PermutationTape.stored [] (1::ws) post)
  exact ⟨ws,_,enc,Record.prepare_iff.mpr ⟨binding,fits⟩,
    Record.check_iff.mpr ⟨_,binding,fits,ok⟩,same⟩

theorem framed_exact_iff (hit : build ns ts = some p) (small : ∀ k ∈ post, k < 2^256) :
    p.encode js = some words ↔ ∃ cells,
      prepare (framed p post) words = some cells ∧
      Record.check (framed p post) words = true ∧ p.decode (values cells) = js := by
  constructor
  · intro enc
    have valid := (encode_iff hit).mp (Option.isSome_iff_exists.mpr ⟨_,enc⟩)
    obtain ⟨_,cells,known,ready,checked,read⟩ := framed_complete hit small valid
    cases Option.some.inj (known.symm.trans enc)
    exact ⟨_,ready,checked,read⟩
  · rintro ⟨_,ready,checked,rfl⟩
    exact (framed_sound hit ready checked).2

theorem framed_iff (hit : build ns ts = some p) (small : ∀ k ∈ post, k < 2^256) :
    Record.check (framed p post) words = true ↔ Record.check p.plan words = true := by
  constructor
  · intro ok
    obtain ⟨_,b,r,_⟩ := Record.check_iff.mp ok
    have enc := (framed_sound hit (Record.prepare_iff.mpr ⟨b,r⟩) ok).2
    obtain ⟨_,_,pass,_⟩ := (exact_iff hit).mp enc
    exact pass
  · intro ok
    obtain ⟨_,b,r,_⟩ := Record.check_iff.mp ok
    have enc := (sound hit (Record.prepare_iff.mpr ⟨b,r⟩) ok).2
    obtain ⟨_,_,pass,_⟩ := (framed_exact_iff hit small).mp enc
    exact pass

#print axioms framed_sound
#print axioms framed_complete
#print axioms framed_exact_iff
#print axioms framed_iff
end No.ChoiceRelation
