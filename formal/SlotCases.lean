import ForwardSweep
import CorrectionRepair
import ExactCursor
import RecordBytes
import PlanText

/- Cross-check the field allocator's actual first reads and colors. The
   sweep tests use arbitrary weights and wire values. The storage theorem
   is independent of the validity of either endpoint as a record. -/
open No No.SlotSweep No.ResidualSweep

-- Rust leaves the u16 sentinel on wires with no arithmetic uses.
-- Compare the actual slot numbers only on an unpermuted allocation.
private def sameSlots (p : Record.Plan) (rust : Colors) :=
  let c := FieldAllocation.allocate p
  c.peak == rust.peak &&
    c.slots.map (fun k => if k == c.peak then 65535 else k) == rust.slots

private def firstReads (p : Record.Plan) : Array Nat := Id.run do
  let mut expected := Array.replicate p.slots.length 65535
  for (row,k) in (FieldAllocation.rows p).zipIdx do
    for i in row.births do expected := expected.setIfInBounds i k
  return expected

private def exercise (p : Record.Plan) (c : Colors) (first : Array Nat) : Bool := Id.run do
  let gates := p.gates.zipIdx.filter (fun (g,_) => (Wiring.layout g).isSome)
  let u := fun i : Nat => (i+2 : Rat)
  let v := fun i : Nat => (i*i+1 : Rat)
  for j in Extraction.slots do
    let es := timeline p.slots.toArray j p.gates ∅ []
    if es.length != gates.length then return false
    for (e,(g,k)) in es.zip gates do
      for i in g.reads do
        if (access e).close i != (first[i]? == some k) then return false
    for mode in [Mode.residual,Mode.expanded] do
      let count := if mode == .expanded then es.length else (es.filterMap Event.seed).length
      let seeds := (List.range count).map fun i => ((i%7+1 : Nat) : Rat)
      let some ts := FusedSweep.pair mode es seeds | return false
      let fused := Pass.fused mode v (FusedSweep.record u v)
      let passes := if mode == .expanded then [fused] else [Pass.ordinary u, Pass.delta u v, fused]
      for pass in passes do
        let actual := physical c pass p.slots.length ts
        if actual.bias != (logical pass p.slots.length ts).bias then return false
        if actual.data != Array.replicate c.peak 0 then return false
  return true

-- Both integer walks share the full gate clock. Visiting a previously
-- checked boundary skips test gates, including any comparisons after
-- the final publication. Every actual operand read retains its position.
private def integerTrace (p : Record.Plan) (c : Colors)
    (checked lazyWalk released : String) : Bool := Id.run do
  let mut full := "checked"
  let mut visit := "lazy"
  let mut freed := "released"
  let mut pending := 0
  let mut cursor := 0
  let first := firstReads p
  for (e,ids) in (FreeList.tag ExactSweep.Event.reads (ExactSweep.events p)).2 do
    match e with
    | .emit i =>
      cursor := ExactCursor.advance p.gates.length c (fun j => first[j]?.getD 65535) cursor i
      if cursor != pending then return false
      let token := s!" e{i}@{pending}"
      full := full ++ token
      visit := visit ++ token
    | _ =>
      let mut step := s!" g{pending}"
      for i in e.inputs do step := step ++ s!" r{i}"
      if let some d := e.definition then
        step := step ++ s!" w{d.z}"
        visit := visit ++ step
      full := full ++ step
      pending := pending + 1
    for i in ids do
      if c.slot i < c.peak then freed := freed ++ s!" q{i}@{pending-1}"
  return checked == full && lazyWalk == visit && released == freed

private def fieldReleases (p : Record.Plan) : String := Id.run do
  let mut freed := "retired"
  for ((_,ids),k) in (FreeList.tag FieldAllocation.Row.operands (FieldAllocation.rows p)).2.zipIdx do
    for i in ids do freed := freed ++ s!" q{i}@{k}"
  return freed

-- First observations depend on the retained rows of this layout,
-- while addresses always come from the common closed intervals.
private def fieldTrace (p : Record.Plan) (c : Colors) (mode : Mode)
    (trace : String) (misses : List Nat) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := ∅
  let mut loaded : Std.HashSet Nat := ∅
  let mut log := if mode == .expanded then "expanded" else "residual"
  let mut fresh := []
  let slots := p.slots.toArray
  for (g,k) in p.gates.zipIdx do
    if ForwardSweep.selected mode slots seen g then
      log := log ++ s!" g{k}"
      for i in g.reads do
        let first := !loaded.contains i
        if first then
          fresh := i::fresh
          loaded := loaded.insert i
        let tag := if first then "m" else "f"
        log := log ++ s!" {tag}{i}@{c.slot i}"
    seen := seen.insertMany g.reads
  return log == trace && misses == fresh

-- Compare fresh projections against the number observed inside Rust,
-- and the ordered five-column sums against an uncached rational gather.
-- The test pin is the declaration-order word vector itself.
private def forward (p : Record.Plan) (scratch : Colors) (data xs : List Nat)
    (params expanded residual : String) (claim : Option SlotPeak.Witness) : Bool := Id.run do
  let some (a :: b :: peak :: slots) := (params.splitOn " ").mapM String.toNat? | return false
  let field := Colors.mk peak slots.toArray
  if !sameSlots p field || !SlotPeak.optimal p field claim then return false
  let cast := fun i : Nat => (i : Rat)
  let digest : ForwardSweep.Digest (List Nat) := ⟨[],fun h i => i::h,fun h => h == xs.reverse⟩
  for (mode,count,trace) in [(Mode.expanded,a,expanded),(.residual,b,residual)] do
    let gs := ForwardSweep.chosen mode p
    let rows := gs.filterMap (Air.lower (cast ∘ Record.values xs))
    let points := (List.range rows.length).map fun i : Nat => (i+1 : Rat)
    let n := rows.length + 2
    let z : Rat := -2
    let sample := fun d => ForwardSweep.openings mode p scratch field data cast d n z points
    let some (misses,answer) := sample digest | return false
    if !fieldTrace p field mode trace misses then return false
    if (sample {digest with matchesPin := fun _ => false}).isSome then return false
    let reads := (List.range xs.length).filter (ExactSweep.used gs)
    if misses.length != count || misses.mergeSort != reads then return false
    for j in Extraction.slots do
      let direct := (points.zip rows).foldl (fun total (x,r) =>
        total + Wiring.weight n z x * Extraction.column (fun _ => r) j 0) 0
      if direct != answer j then return false
  return true

-- Compare word starts in units of 16-bit limbs, even when equal
-- values would hide a swapped address or an erroneous alias.
private def offset (n : Nat) : RecordLimbs.Inputs.Address → String
  | .literal j => s!"k{j*n}"
  | .supplied j => s!"v{j*n}"
  | .cut j => s!"c{j*n}"
  | .computed => "-"

private def checkInputs (p : Record.Plan) (mode : Boundary.Purpose) (xs data : List Nat)
    (offsets : String) : Bool := Id.run do
  let n := p.width/16
  let some table := RecordLimbs.Inputs.build mode n p data | return false
  if offsets != String.intercalate " " ("offsets" :: table.address.toList.map (offset n)) then return false
  if mode == .opening then
    let pending := RecordLimbs.Inputs.pending n p
    if (pending (table.inputs.push 0)).isSome then return false
    if !table.inputs.isEmpty then
      if (pending table.inputs.pop).isSome then return false
      if (pending (table.inputs.setIfInBounds 0 65536)).isSome then return false
  let slots := Boundary.mask p.slots (Boundary.definitions mode p)
  let some seed := Record.fill slots (Boundary.inputs mode p xs) | return false
  if RecordLimbs.Inputs.seed mode p data != some seed then return false
  let values := Record.values seed
  for i in [:seed.length] do
    if RecordLimbs.digits n (values i) != some (table.read i) then return false
  return true

private def exactCase (mode source : String) (p : Record.Plan) (c : Colors)
    (input words : String) (claim scratch : Option SlotPeak.Witness) : Bool := Id.run do
  if !ExactSweep.validate p c then return mode == "reuse"
  let original := mode == "exact" || mode == "invalid"
  if original then
    let actual := ExactAllocation.allocate p
    if actual.peak != c.peak || actual.slots != c.slots then return false
  let accepted := ExactPeak.optimal p c scratch
  let expected := match mode,scratch with
    | "suboptimal_exact",some w => !accepted && ExactPeak.witness p w && w.wires.length < c.peak
    | "invalid_exact_witness",some w => !accepted && !ExactPeak.witness p w
    | "exact",_ | "invalid",_ => accepted
    | _,_ => false
  if !expected then return false
  let "$boundary" :: tokens := input.splitOn " " | return false
  let bytes := if original then RecordLimbs.compactBytes source input.toUTF8
    else RecordLimbs.framed p c input.toUTF8
  let some data := tokens.mapM TextRecord.number | return mode == "invalid" && bytes.isNone
  if tokens != data.map toString then return mode == "invalid" && bytes.isNone
  let reference := do
    let full ← Boundary.reconstruct p data
    guard (Record.check p full)
    Record.prepare p full
  let live := ExactSweep.replayExact p c data
  if live != reference || bytes != live.map (Encoding.cells (p.width/16)) then return false
  let some xs := live | do
    -- Even a permissive pin cannot release provisional results after
    -- a late exact failure. This includes the maximum-size negative.
    let dense := Colors.mk p.slots.length (List.range p.slots.length).toArray
    if !SlotSweep.check p dense then return false
    let pin : ForwardSweep.Digest Unit := ⟨(),fun _ _ => (),fun _ => true⟩
    let provisional := ForwardSweep.checkedFold .residual p c dense data
      (fun v => (v : Rat)) (fun count _ => count+1) (0 : Nat) pin
    return mode == "invalid" && provisional.isNone
  for n in [0,1,xs.length / 2,xs.length,xs.length + 1] do
    if ExactSweep.visit p c data n != some (xs.take n) then return false
  let [emitted, tape, projections, raw, offsets, checked, lazyWalk, expanded, residual,
       released, retired] := words.splitOn "|" | return false
  if !integerTrace p c checked lazyWalk released || fieldReleases p != retired then return false
  let some payload := bytes | return false
  if raw != String.intercalate " " ("bytes" :: payload.map (toString ·.toNat)) then return false
  let some buffer := TextRecord.decodeValues tape | return false
  if buffer != Boundary.tapeInputs p data xs then return false
  if !checkInputs p .opening xs data offsets || !checkInputs p .affine xs buffer offsets then return false
  return mode != "invalid" && TextRecord.decodeValues emitted == some xs &&
    forward p c data xs projections expanded residual claim

-- Compare every write and retained correction in order, in the field
-- selected by the Rust run. Read each prior/current boundary independently.
private def compact (p : Record.Plan) (input : String) : Option (List Nat) := do
  let "$boundary" :: tokens := input.splitOn " " | failure
  let data ← tokens.mapM String.toNat?
  let full ← Boundary.reconstruct p data
  guard (Record.check p full)
  return Boundary.tapeInputs p data (← Record.prepare p full)

private def sparseCase (p : Record.Plan) (c : Colors) (old new writes notes live : String)
    (claim : Option SlotPeak.Witness) : Bool :=
  Id.run do
    if !sameSlots p c || !SlotPeak.optimal p c claim then return false
    let some prev := compact p old | return false
    let some now := compact p new | return false
    let some (q :: scratch) := (writes.splitOn " ").mapM String.toNat? | return false
    let .succ pred := q | return false
    let "notes" :: words := notes.splitOn " " | return false
    let some stored := words.mapM String.toNat? | return false
    let some t := SparseSweep.replay p c (Fin.ofNat (pred+1)) prev now .x | return false
    -- An absent correction leaves its current product available.
    -- A malformed entry must fail even if every other entry works.
    let accepts := CorrectionCheck.checkLines p c (Fin.ofNat (pred+1)) now
    let repair := CorrectionRepair.repair p c (Fin.ofNat (pred+1)) now
    if !accepts [] || !accepts t.notes || !accepts t.notes.tail then return false
    let .ok ⟨[],[]⟩ := repair [] | return false
    let .ok clean := repair t.notes | return false
    if clean.kept.length != t.notes.length || !clean.stale.isEmpty then return false
    if let (i,m) :: rest := t.notes then
      let stale := (i,{m with bias := m.bias + 1})
      if accepts (stale :: rest) || accepts ((i,m)::t.notes) then return false
      let .ok fixed := repair (stale :: rest) | return false
      if fixed.stale.map Prod.fst != [i] || fixed.kept.length != rest.length then return false
      if !accepts fixed.kept then return false
      let .error (.duplicate key) := repair [stale,stale] | return false
      if key != i then return false
      let .error (.conflict key) := repair [stale,(i,m)] | return false
      if key != i then return false
      if accepts [(p.gates.length,m)] then return false
      let .error (.foreign key) := repair [(p.gates.length,m)] | return false
      if key != p.gates.length then return false
      if !rest.isEmpty then
        if accepts t.notes.reverse then return false
        let .error (.descending _ _) := repair t.notes.reverse | return false
    let log := t.writes.flatMap fun (i,k,z) => [i,k,z.val]
    let lines := t.notes.flatMap fun (i,m) => [i,m.x.val,m.y.val,m.bias.val]
    let "live" :: fields := live.splitOn " " | return false
    let some samples := fields.mapM String.toNat? | return false
    let some rows := CurrentSweep.fold p c (Fin.ofNat (pred+1)) now .x CurrentSweep.reads [] | return false
    let seen := rows.flatMap fun (i,vs) => i :: vs.map Fin.val
    return scratch == log && stored == lines && samples == seen

private def parseWitness (proof : String) : IO (Option SlotPeak.Witness) := do
  if proof == "none" then return none
  let some (gate::ids) := (proof.splitOn " ").mapM String.toNat? |
    throw (IO.userError "bad peak witness")
  return some ⟨gate,ids⟩

def main : IO Unit := do
  let cases := (← (← IO.getStdin).readToEnd).trim.splitOn "\n\n"
  for (item,n) in cases.zipIdx do
    let header :: inputs :: rest := item.splitOn "\n" | throw (IO.userError "missing schedule")
    let schedule :: proof :: extra := header.splitOn "|" | throw (IO.userError "missing peak witness")
    let claim ← parseWitness proof
    let verdict :: bound :: wires := schedule.splitOn " " | throw (IO.userError "missing peak")
    let some slots := wires.mapM String.toNat? | throw (IO.userError "bad slots")
    let some peak := bound.toNat? | throw (IO.userError "bad peak")
    let c := Colors.mk peak slots.toArray
    let field := ["accept","renamed","reject","suboptimal","invalid_witness"].contains verdict
    if (field || verdict == "sparse") && !extra.isEmpty then
      throw (IO.userError "unexpected integer witness")
    let body := if field then rest else rest.drop (if verdict == "sparse" then 4 else 1)
    let source := String.intercalate "\n" body
    let some p := TextRecord.decodePlan source |
      throw (IO.userError s!"bad plan in case {n}")
    if field then
      let some first := (inputs.splitOn " ").mapM String.toNat? | throw (IO.userError "bad first uses")
      let ok := SlotSweep.check p c
      let accepted := SlotPeak.optimal p c claim
      let correct := match verdict,claim with
        | "accept",_ => accepted && sameSlots p c && firstReads p == first.toArray
        | "renamed",_ => accepted
        | "reject",_ => !ok
        | "suboptimal",some w => ok && !accepted && SlotPeak.witness p w && w.wires.length < c.peak
        | "invalid_witness",some w => ok && !accepted && !SlotPeak.witness p w
        | _,_ => false
      unless correct do
        throw (IO.userError s!"unexpected schedule or peak verdict in case {n}")
      if ok && !exercise p c first.toArray then
        throw (IO.userError s!"physical sweep mismatch in case {n}")
    else if verdict == "sparse" then
      let now :: writes :: notes :: live :: _ := rest | throw (IO.userError "missing change log")
      unless sparseCase p c inputs now writes notes live claim do
        throw (IO.userError s!"sparse replay mismatch in case {n}")
    else
      let words :: _ := rest | throw (IO.userError "missing output words")
      let [bound] := extra | throw (IO.userError "missing integer witness")
      let scratch ← parseWitness bound
      unless exactCase verdict source p c inputs words claim scratch do
        throw (IO.userError s!"integer replay mismatch in case {n}")
  IO.println s!"Checked {cases.length} field and integer schedules and mutations"
