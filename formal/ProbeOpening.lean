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


-- A physical input row keeps its offset in the original unfiltered
-- group. The order only changes when that offset is visited.
private theorem reordered {xs : List Key} {x : Key} {f : Nat → Nat}
    (nd : xs.Nodup) (mem : x ∈ xs)
    (perm : ((List.range xs.length).map f).Perm (List.range xs.length)) (i) :
    i < xs.length ∧ xs[f i]? = some x ↔
      i = ((List.range xs.length).map f).idxOf (xs.idxOf x) := by
  have atSlot := (OpeningRanks.index_iff nd mem (xs.idxOf x)).mpr rfl
  have known : xs.idxOf x ∈ (List.range xs.length).map f :=
    perm.mem_iff.mpr (List.mem_range.mpr (List.getElem?_eq_some_iff.mp atSlot).choose)
  rw [← OpeningRanks.index_iff (perm.symm.nodup List.nodup_range) known,
    OpeningRanks.index_iff nd mem,List.getElem?_map]
  by_cases inside : i < xs.length <;> simp [inside]

def locate (d : Application) (table : RowTable) (order : DrawCursor.Grouped.Order)
    (a : Array Int) : DrawCursor.Cursor :=
  let key := (d.shown a).toList
  let group := (table.group key).toList
  let visits := (List.range group.length).map (order key)
  ⟨table.keys.toList.idxOf key,0,visits.idxOf (group.idxOf a.toList)⟩

-- Compact fields identify a single cursor. Past-the-end offsets cannot
-- wrap to a live position under reversal.
theorem locate_iff {width source d text body a rows order}
    (src : problem width source = some d)
    (opened : Association d text body a)
    (built : computed d.call = some rows ∨ LateChoice.rows d.call.query = some rows)
    (perm : LocalOrder ((tabulate d.call rows).privateRows (within d)) order)
    (c : DrawCursor.Cursor) :
    (∃ key row, DrawCursor.Grouped.recover (tabulate d.call rows) order c = some (key,row) ∧
      OpeningRanks.payload d row.toArray = OpeningRanks.read text) ↔
      c = locate d.call (tabulate d.call rows) order a := by
  let table := tabulate d.call rows
  let key := (d.call.shown a).toList
  let group := preimages d.call rows key
  let visits := (List.range group.length).map (order key)
  obtain ⟨nd,valid⟩ : rows.Nodup ∧ ∀ row, row ∈ rows ↔ Statement d.call.query row.toArray := by
    rcases built with direct | late
    · exact ⟨(computed_exact direct).1,(computed_exact direct).2.2⟩
    · have scope := Application.wellScoped (Application.legal (problem_ok src).1).2
      exact ⟨LateChoice.rows_distinct scope late,(LateChoice.rows_ok scope late).2⟩
  have live : Statement d.call.query a := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,stmt,_⟩ := opened
    rw [←d.source]
    exact stmt
  have matchKey : select (display d.call) a.toList = key := by simp [display_eq,key]
  have keys : (index d.call rows (fun _ => true)).keys = table.keys.toList := by
    simp [index,RowTable.project,Projection.keys_index,table]
  have unique : table.keys.toList.Nodup := keys ▸ (index_order ..).1
  have member : key ∈ table.keys.toList := by
    rw [←keys]
    have present := (index_exact valid (fun _ => true)).exact key
    exact (List.mem_filter.mp (present.mpr ⟨a.toList,by simpa using live,rfl,matchKey⟩)).1
  obtain ⟨once,grouped⟩ := preimages_rows nd valid key
  have found : a.toList ∈ group := (grouped _).mpr (by simp [live,key])
  have scheduled : visits.Perm (List.range group.length) := by
    simpa only [visits,group,group_size] using perm key
  have slot := reordered once found scheduled c.row
  have rank := OpeningRanks.index_iff unique member c.rank
  change (∃ k row, DrawCursor.Grouped.recover table order c = some (k,row) ∧ _) ↔ _
  have slots : (table.group key).toList = group := by simp [table,tabulate_group,group]
  simp only [locate,show tabulate d.call rows = table from rfl,
    show (d.call.shown a).toList = key from rfl,slots]
  constructor
  · rintro ⟨k,row,hit,exact⟩
    have eq := (OpeningRanks.identifies opened row.toArray).mp exact
    obtain rfl : row = a.toList := by rw [←eq,List.toList_toArray]
    simp [DrawCursor.Grouped.recover,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨branch,returned,atKey,inside,seen,ident⟩ := hit
    subst returned
    have printed := ((preimages_rows nd valid k).2 a.toList).mp (List.mem_of_getElem? (i:=order k c.row) (by
      simpa [table,tabulate_group] using seen))
    have same : k = key := by simpa [key] using printed.2.symm
    subst k
    have atIndex := rank.mp (by simpa using atKey)
    have atOffset := slot.mp (by simpa [table,tabulate_group,group] using And.intro inside seen)
    cases c
    rw [DrawCursor.Cursor.mk.injEq]
    exact ⟨atIndex,branch,atOffset⟩
  · intro same
    subst c
    refine ⟨key,a.toList,?_,(OpeningRanks.identifies opened _).mpr (by simp)⟩
    have address := (OpeningRanks.index_iff unique member (table.keys.toList.idxOf key)).mpr rfl
    have digit := (reordered once found scheduled (visits.idxOf (group.idxOf a.toList))).mpr rfl
    simp [DrawCursor.Grouped.recover,guard,Option.bind_eq_some_iff,←Array.getElem?_toList,
      address,slots]
    rw [show (table.group key).size = group.length by simp [←slots]]
    exact digit

#print axioms locate_iff
#print axioms grouped_hit
#print axioms cursor_hit
#print axioms issue
#print axioms write_iff
#print axioms resumed
#print axioms opened
end No.ProbeOpening
