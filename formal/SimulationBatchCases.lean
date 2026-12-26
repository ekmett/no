import SimulationBatchStream

/- Exercise the byte-facing interpreter on a protected row and synthetic
   replies. No hashing, field selection or proof issuance is required. -/
namespace No.SimulationBatch.Cases
set_option autoImplicit false
open Encoding (Bytes)
open NativeCalls (Program Request Entry)
open BatchAdaptive (Event Strategy Output)
open SaltedBatch (Key Word)
open ProtectedPrefix (height gold)
open ProtectedOverlay (Frame)
open ProtectedWire.Shape (word)

private def base : NativeFri.Suite :=
  ⟨fun _ n => List.replicate n 41,fun _ n => List.replicate n 73⟩

private def plan : Record.Plan := ⟨16,[none,none],[.eq 0 1]⟩

private def logged (e : Entry) := (e.query,e.reply)

private def event : Event → Option (Request × Bytes) × Option Bytes
  | .read e => (some (logged e),none)
  | .release f => (none,f)

private def view (x : Output Bytes Bytes) :=
  ((x.1.1.map logged,x.1.2),x.2.1.map event,x.2.2)

private def matchesKey (k k' : Key) :=
  k.site == k'.site && k.salt == k'.salt && k.row == k'.row

private def frame (n : UInt8) : Option Frame :=
  if h : height plan + 2 ≤ 17 ∧ gold plan + 2 ≤ 20 then
    some ⟨List.replicate 32 n,rfl,0,height plan,gold plan,h.1,h.2⟩
  else none

private def row (bias : Nat) :=
  GoldMerkle.early.emit (fun j => Goldilocks.encoding.cast (bias+j.val))

-- The prelude sees the complete installation. A later slot with the
-- same nonce cannot replace a hit or take over a miss in the first.
private def history : Bool := Id.run do
  let some a := frame 1 | return false
  let some b := frame 2 | return false
  let key := a.typed .bits 0 7 (row 1)
  let msg := a.message .bits 0 7 (row 1)
  let other := a.message .bits 0 7 (row 2)
  let unused := a.message .bits 0 8 (row 2)
  let peer := b.message .bits 0 7 (row 2)
  let first : Slot := ⟨a.nonce,none,fun k => if matchesKey k key then some 19 else none⟩
  let next : Slot := ⟨a.nonce,some [9],fun _ => some 55⟩
  let later : Slot := ⟨b.nonce,some [31],fun _ => none⟩
  let slots := [first,next,later]
  let draw : Nat → Word := fun i => Fin.ofNat _ (100+i)
  let before : Program Bytes := .ask ⟨.blake,unused,0⟩ fun _ =>
    .ask ⟨.blake,msg,1⟩ fun _ => .ask ⟨.blake,other,5⟩ .done
  let after : Strategy Bytes Bytes := fun pre =>
    .attempt fun
      | some _ => .stop []
      | none => .ask ⟨.blake,other,35⟩ fun wide =>
        if wide.take 5 != pre.2 then .stop []
        else .ask ⟨.shake,msg,3⟩ fun _ =>
          .ask ⟨.blake,peer,32⟩ fun _ =>
          .attempt fun
            | none => .stop []
            | some data => .ask ⟨.blake,msg,32⟩ fun localReply => .stop (data ++ localReply)
  let read := fun m n (r : Bytes) => ((⟨.blake,m,n⟩ : Request),r)
  let initial := [read unused 0 [],read msg 1 ((word 19).take 1),read other 5 ((word (draw 0)).take 5)]
  let extended := read other 35 (word (draw 0) ++ (base.b3 other 35).drop 32)
  let shake := ((⟨.shake,msg,3⟩ : Request),base.shake msg 3)
  let distinct := read peer 32 (word (draw 1))
  let hit := read msg 32 (word 19)
  let exposed := [extended,shake,distinct,hit]
  let result := run plan base 8 before after slots draw
  let expected := ((initial,(word (draw 0)).take 5),
    [(none,none),(some extended,none),(some shake,none),
     (some distinct,none),(none,next.frame),(some hit,none)],
    some ([9] ++ word 19))
  -- Compare the compiled pre/post log with direct overlay installation.
  let miss := stamp slots.length 0 (a.typed .bits 0 7 (row 2))
  let bg := fun k => if matchesKey k miss then draw 0 else draw 1
  let installed := BatchSuite.install plan base (layers slots.length 0 bg slots)
  let (journal,actual) := (join before after slots).run installed
  -- The repeated, wider query reuses the prelude's background word.
  let reads := translate plan base slots (SimulationBatchStream.cap 8 (join before after slots)) 8
  let blocks := fun i => if i < 2 then some (ByteArray.mk (word (draw i)).toArray) else none
  let some packed := SimulationBackground.stream reads blocks | return false
  let some seen := packed.value | return false
  return packed.draws == 2 && packed.reads == 3 && view seen == expected &&
    (SimulationBackground.stream reads (fun _ => none)).isNone &&
    (SimulationBackground.stream reads (fun _ => some ByteArray.empty)).isNone &&
    view result == expected && view actual == expected &&
    journal.map logged == initial ++ exposed

#guard history

-- Reaching the slot limit logs no invented refusal. A real refusal
-- consumes one slot even when the observer immediately asks again.
#guard Id.run do
  let some a := frame 1 | return false
  let q : Request := ⟨.blake,a.message .bits 0 7 (row 1),3⟩
  let pre : Program Bytes := .ask q .done
  let draw := fun (_ : Nat) => (0 : Word)
  let refused : Slot := ⟨a.nonce,none,fun _ => some 7⟩
  let twice : Strategy Bytes Bytes := fun _ =>
    .attempt fun _ => .attempt fun _ => .stop []
  let empty := view (run plan base 0 pre twice [] draw)
  let once := view (run plan base 0 pre twice [refused] draw)
  let stop := view (run plan base 0 pre (fun p => .stop p.2) [refused] draw)
  let value := (word 7).take q.width
  return empty == (([(q,q.answer base)],q.answer base),[],none) &&
    once == (([(q,value)],value),[(none,none)],none) &&
    stop == (([(q,value)],value),[],some value)

-- A public prelude request spends budget even with no slot or background reads.
#guard Id.run do
  let some ⟨_,c⟩ := GoldPaddedWriter.source 0 (Compare.render plan) | return false
  let pre : Program Bytes := .ask ⟨.shake,[],1⟩ .done
  let stop : Strategy Bytes Bytes := fun p => .stop p.2
  let test := fun n => SimulationBatchStream.replay c base 0 n 0 pre stop
    (fun _ => none) (fun _ => none)
  let some out := test 1 | return false
  return (test 0).isNone && out.value.2.2 == some [73] && out.draws == 0

end No.SimulationBatch.Cases
