import SimulationContinuation
import SimulationByteRun

/- Charge the two observer transcripts in the returned observation.
   The support bounds input lengths, the block cap bounds replies.
   These are traffic bounds, independent of the observer's own work. -/
namespace No.SimulationObserver
open Encoding (Bytes)
open NativeCalls (Entry Program Request)
open NativeRaw (Support)
open NativeFri (Suite)
open ProtectedPrefix (Prefix height gold)
open SingleRelease (Observation Source)
open SaltedBatch (Key)
open SimulationIndexed (setup)
open SimulationTraffic (charge)

variable {P : Record.Plan} {A B : Type} {hash : Suite} {s : Support}
    {before : Program B} {after : List Entry × B → RawPrivacy.Observer A}

-- Used only in bounds. No support enumeration occurs in the simulator.
def longest (s : Support) := s.foldr (fun a n => max a.2.length n) 0

private theorem member {a} (hit : a ∈ s) : a.2.length ≤ longest s := by
  induction s with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp hit with rfl | mem
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih mem) (Nat.le_max_right ..)

def inputs (es : List Entry) := (es.map fun e => e.query.input.length).sum
def replies (es : List Entry) := (es.map fun e => e.reply.length).sum

structure Trace (s : Support) (count blocks : Nat) (es : List Entry) : Prop where
  calls : es.length ≤ count
  covered : ∀ e ∈ es, (e.query.engine,e.query.input) ∈ s ∧
    e.query.input.length ≤ longest s ∧ e.reply.length = e.query.width ∧ e.query.width ≤ blocks*32
  inputs : SimulationObserver.inputs es ≤ count * longest s
  widths : charge id es = SimulationObserver.replies es
  replies : SimulationObserver.replies es ≤ count * (blocks*32)

private theorem volume {es : List Entry} {f : Entry → Nat} {n k : Nat}
    (size : es.length ≤ n) (each : ∀ e ∈ es, f e ≤ k) :
    (es.map f).sum ≤ n*k := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right k size)
  clear size
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ h => each _ (List.mem_cons_of_mem _ h)))
      (each _ List.mem_cons_self)

theorem trace {prog : Program A} {count blocks : Nat}
    (fit : NativeManifest.Fits prog s count blocks) (law : NativeJoint.Xof hash) :
    Trace s count blocks (prog.run hash).1 := by
  obtain ⟨size,all⟩ := fit.2 hash law
  have width (e : Entry) (hit : e ∈ (prog.run hash).1) : e.reply.length = e.query.width := by
    rw [← prog.agrees e hit]
    exact law.size ..
  exact ⟨size,fun e h => ⟨(all e h).1,member (all e h).1,width e h,(all e h).2⟩,
    volume size (fun e h => member (all e h).1),SimulationTraffic.reply_bytes prog law,
    volume size (fun e h => Nat.le_trans (Nat.le_of_eq (width e h)) (all e h).2)⟩

-- Count a key whenever a request names a protected leaf, including
-- repeated keys and locally answered openings. A key contains a tag,
-- an index and a salt, as well as the header and the entire row.
def keys (p : Prefix) (P : Record.Plan) (es : List Entry) :=
  es.filterMap fun e => RawPrivacy.key p P e.query

def payload (ks : List Key) := (ks.map fun k => 2+8+32+k.row.length).sum

theorem key_size {p : Prefix} {q : Request} {k : Key}
    (hit : RawPrivacy.key p P q = some k) :
    2+8+32+k.row.length ≤ q.input.length := by
  have seen : ProtectedOverlay.lookup p.nonce (height P) (gold P) q.input = some k := by
    rcases q with ⟨_|_,msg,n⟩
    · by_cases zero : n = 0
      · subst n; contradiction
      · exact (if_neg zero).symm.trans hit
    · contradiction
  obtain ⟨frame,_,_,_,t,i,_,salt,row,msg,rfl⟩ := ProtectedOverlay.lookup_iff.mp seen
  rw [msg]
  simp only [ProtectedOverlay.Frame.typed,ProtectedOverlay.Frame.message,SaltedMerkle.leaf,
    SaltedMerkle.id,ProtectedWire.Shape.word,List.length_append,List.length_cons,
    List.length_nil,Encoding.little_length]
  omega

theorem key_cost (p : Prefix) (P : Record.Plan) (es : List Entry) :
    (keys p P es).length = RawPrivacy.spent p P es ∧
      payload (keys p P es) ≤ inputs es := by
  induction es with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons e es ih =>
    simp only [keys,List.filterMap_cons,RawPrivacy.spent,inputs,List.map_cons,List.sum_cons]
    cases seen : RawPrivacy.key p P e.query with
    | none => exact ⟨ih.1,Nat.le_add_left_of_le ih.2⟩
    | some k =>
      exact ⟨congrArg Nat.succ ih.1,Nat.add_le_add (key_size seen) ih.2⟩

structure Within (p : Prefix) (P : Record.Plan) (f : RawManifest.Profile before after)
    (out : Observation B A) : Prop where
  first : out.1 = before.run p.hash
  short : ∀ b, out.2.1 = some b → b.length ≤ 8*2^20
  later : ∃ h, NativeJoint.Xof h ∧ out.2.2 = (after out.1 out.2.1).run h
  early : Trace f.support f.Q f.W out.1.1
  late : Trace f.support f.N f.W out.2.2.1
  lookups : (keys p P out.2.2.1).length ≤ f.N
  payload : SimulationObserver.payload (keys p P out.2.2.1) ≤ inputs out.2.2.1

theorem observed (c : Source P) (nonce : Bytes) (prior : ByteArray) (fields : Bytes)
    (f : RawManifest.Profile before after) (xof : NativeJoint.Xof hash) (bg salt : ByteArray) :
    Within (setup c hash nonce) P f
      (SimulationContinuation.run c hash nonce f.N before after prior bg salt fields).2.2 := by
  rw [SimulationContinuation.run_eq]
  obtain ⟨first,short,h,law,later⟩ := SimulationBytes.observed c nonce prior fields f xof bg salt
  have early := trace f.before xof
  have late := trace (f.after hash xof _ short) law
  rw [← first] at early
  rw [← first,← later] at late
  obtain ⟨spent,bytes⟩ := key_cost (setup c hash nonce) P
    (SimulationBytes.run c hash f.N before after nonce prior bg salt fields).2.2.1
  exact ⟨first,short,⟨h,law,later⟩,early,late,by
    rw [spent]
    exact Nat.le_trans (RawPrivacy.spent_le ..) late.calls,bytes⟩

#print axioms trace
#print axioms key_size
#print axioms key_cost
#print axioms observed
end No.SimulationObserver
