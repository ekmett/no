import GroupedDraw
import AffineCursor
import OpeningRanks
import BoundaryWriter

/- A successful probe can supply its own compact record. It need not
   search for the private representative that the census would pick. -/
namespace No.ProbeOpening
open SignedText SignedOpening AnswerSupport AnswerShuffle

def write (d : Problem) (a : Array Int) : Option (String × ByteArray) := do
  let wire ← statement d
  let data ← OpeningRanks.payload d a
  return (wire,(Boundary.render data).toUTF8)

def Issued (width source : String) (d : Problem) (wire : String) (a : Array Int) :=
  ∃ raw text body, write d a = some (wire,raw) ∧
    String.fromUTF8? raw = some text ∧ RecordLimbs.compactBytes wire raw = some body ∧
    SignedText.link width source (Compare.render d.ring) text = some (d,a) ∧
    Association d text body a

-- Both plans read this exact compact file. Reordering can change
-- the bytes of the expanded record, and each proof still needs its
-- own commitment. The ordered statement must itself fit the format.
theorem issue {width source d wire a full} (src : problem width source = some d)
    (chosen : statement d = some wire) (built : build d a = some full) :
    Issued width source d wire a := by
  have checked := (build_iff.mp built).1
  obtain ⟨xs,bind,fit,_⟩ := Record.check_iff.mp checked
  have ready := Record.prepare_iff.mpr ⟨bind,fit⟩
  let t := target d
  let moved := DestinationOrder.unorder t.plan t.inverse xs
  have made : produce d full = some (wire,moved) := by
    simp [produce,chosen,ready,guard,checked,moved,t]
  obtain ⟨_,decoded,zs,other,_,restored,valid⟩ := produced made
  obtain rfl := Option.some.inj (other.symm.trans ready)
  obtain ⟨ys,bound,range,_⟩ := Record.check_iff.mp valid
  have prepared := Record.prepare_iff.mpr ⟨bound,range⟩
  have eq := (Boundary.unique_payload prepared valid _).mp restored
  obtain ⟨_,_,bytes⟩ := Boundary.emitted decoded prepared valid
  rw [← eq] at bytes
  have parsed := (problem_ok src).2.2
  obtain ⟨read,original,_⟩ := Boundary.emitted parsed ready checked
  have linked := SignedText.link_build_iff.mpr ⟨src,parsed,_,original,built⟩
  obtain ⟨_,_,utf,got,opened⟩ := associated src decoded bytes
  obtain rfl := Option.some.inj (utf.symm.trans read)
  obtain rfl := (Prod.mk.inj (Option.some.inj (got.symm.trans linked))).2
  exact ⟨_,_,_,by simp [write,chosen,OpeningRanks.payload,built,ready],read,bytes,linked,opened⟩

theorem write_iff {width source d a} (src : problem width source = some d) :
    (write d a).isSome = true ↔
      (statement d).isSome = true ∧ d.call.Realizes a ∧ Fits d.plan.k d.query a := by
  rw [← application_iff src,Option.isSome_iff_exists,Option.isSome_iff_exists,
    Option.isSome_iff_exists]
  constructor
  · rintro ⟨out,ok⟩
    simp [write,OpeningRanks.payload,Option.bind_eq_some_iff] at ok
    obtain ⟨wire,chosen,_,⟨full,built,_⟩,_⟩ := ok
    exact ⟨⟨wire,chosen⟩,⟨full,built⟩⟩
  · rintro ⟨⟨wire,chosen⟩,⟨full,built⟩⟩
    obtain ⟨_,_,_,written,_⟩ := issue src chosen built
    exact ⟨_,written⟩

-- Restarting with a larger slice reaches the exact witness where a
-- suspended cursor later succeeds. Earlier rejections stay conclusive.
theorem resumed {p rows fuel deck ts u i rest extra row}
    (held : first p rows fuel deck ts = .waiting u i rest)
    (hit : advance rows u.key i extra = .done (some row)) :
    first p rows (fuel+extra) deck ts = .found u.key row := by
  rw [←first_add,held,retry,hit]

private theorem inspection {p rows fuel deck ts key row}
    (hit : first p rows fuel deck ts = .found key row) :
    advance rows key 0 fuel = .done (some row) := by
  induction ts generalizing deck with
  | nil => rw [first] at hit; split at hit <;> contradiction
  | cons slot ts ih =>
    rw [first] at hit
    split at hit
    · contradiction
    · split at hit
      · contradiction
      · exact ih hit
      · next ok => cases hit; exact ok

-- The checked row suffices to issue its opening. Claiming that its key
-- is first also needs a valid public projection and a live slot prefix.
theorem opened {width source d wire p rows fuel ts key row}
    (src : problem width source = some d) (chosen : statement d = some wire)
    (ok : ExactProbe (analysis d.call) (display d.call) (within d) rows)
    (hit : first p rows fuel (start p.size) ts = .found key row) :
    key = (d.call.shown row.toArray).toList ∧ Issued width source d wire row.toArray ∧
      ∀ (_ : Valid (analysis d.call) (display d.call) (within d) p) later,
        ts ++ later ∈ transcripts p.size →
          ∃ tail, sample p (ts ++ later) = some (key :: tail) := by
  obtain ⟨stmt,pass,shown⟩ := probe_witness ok (inspection hit)
  have valid : Statement d.query row.toArray := by rw [d.source]; exact (analysis_iff ..).mp stmt
  obtain ⟨_,built⟩ := SignedText.complete (d:=d) valid (within_iff.mp pass)
  exact ⟨by rw [← shown,display_eq],issue src chosen built,
    fun plan _ live => (first_prefix ok plan hit live).1⟩

-- For an affine plan built from this signed application the row
-- obligations are derived. Only claiming the first draw would require
-- a valid public slot transcript. The opening uses the actual hit.
theorem cursor_hit {n width source d wire state fuel c} {s : AffineCover.Sampler n}
    (src : problem width source = some d) (chosen : statement d = some wire)
    (plan : AffineCover.build n [AffineCover.Sampler.input d.call (within d)] = some s)
    (hit : (DrawCursor.next s.cursor state fuel).status = .found c) :
    ∃ row : List Int, s.candidates.key? c.rank = some (d.call.shown row.toArray).toList ∧
      s.recover c = some (AffineCover.Sampler.input d.call (within d),row) ∧
      Issued width source d wire row.toArray := by
  obtain ⟨key,read,claim⟩ := AffineCover.Sampler.found_witness plan hit
  obtain ⟨_,row,recovered,member,valid⟩ := AffineCover.Sampler.recovered read claim
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨stmt,pass,shown⟩ := valid
  have statement : Statement d.query row.toArray := by rw [d.source]; exact (analysis_iff ..).mp stmt
  obtain ⟨_,built⟩ := SignedText.complete (d:=d) statement (within_iff.mp pass)
  have visible : (d.call.shown row.toArray).toList = key := by
    simpa [AffineCover.Sampler.input,display_eq] using shown
  exact ⟨row,by rw [visible,read],recovered,issue src chosen built⟩

-- Issue the exact row reached by a grouped cursor. No assumption about
-- earlier choices, a canonical private order, or acceptance of all
-- siblings is needed. A claim about the public order additionally uses
-- DrawCursor.Grouped.sampled.
theorem grouped_hit {width source d wire rows order fault state fuel c}
    (src : problem width source = some d) (chosen : statement d = some wire)
    (built : computed d.call = some rows ∨ LateChoice.rows d.call.query = some rows)
    (hit : (DrawCursor.next (DrawCursor.Grouped.plan (tabulate d.call rows) (within d)
      order fault) state fuel).status = .found c) :
    ∃ key row, (index d.call rows (within d)).key? c.rank = some key ∧
      DrawCursor.Grouped.recover (tabulate d.call rows) order c = some (key,row) ∧
      (preimages d.call rows key)[order key c.row]? = some row ∧
      key ++ (d.call.hidden row.toArray).toList = row ∧
      Issued width source d wire row.toArray := by
  obtain ⟨key,read,live,valid⟩ := DrawCursor.Grouped.found_witness hit
  rw [DrawCursor.Grouped.original (problem_ok src).1 built] at valid
  obtain ⟨row,cell,real,passed,join⟩ := valid
  have fits := (application_iff src row.toArray).mpr ⟨real,within_iff.mp passed⟩
  obtain ⟨_,made⟩ := Option.isSome_iff_exists.mp fits
  exact ⟨key,row,read,DrawCursor.Grouped.recovered read live
    (by simpa only [tabulate_group,List.getElem?_toArray] using cell),
    cell,join,issue src chosen made⟩

#print axioms grouped_hit
#print axioms cursor_hit
#print axioms issue
#print axioms write_iff
#print axioms resumed
#print axioms opened
end No.ProbeOpening
