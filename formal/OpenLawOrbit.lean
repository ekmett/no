import PermutationOrbit
import OpenLawOrder

namespace No.OpenLaw.Template
set_option autoImplicit false
open Explicit (Raw)
open EventText (closeLams)
open EventText.Subject.Replay (Has)
open PermutationRelation (Row Valid)
open Related (Batch accept)
open EventText.ModuleSource (Source)

variable {src : Source}

structure Problem (src : Source) where
  request : Request
  parsed : parse src = some request
  frame : Service request
  prepared : service request = some frame
  batch : Batch frame
  checked : request.claims.foldlM (accept frame) {} = some batch
  grid : Grid
  typed : Grid.Typed frame grid frame.result
  conditions : Tests grid batch

variable (p : Problem src)

def Problem.rows : List (Row Raw) :=
  Grid.rows (supply p.frame.binders) p.grid ++ p.conditions.pins.map Pin.row

def Problem.tests := p.conditions.tests

def Problem.construct (orders : Orders) : Option Raw := do
  let (body,post) ← Grid.consume (slots p.frame.binders) p.grid orders
  guard (post = p.conditions.pins.map Pin.order)
  return body

def Problem.choices (body : Raw) : Option Orders := do
  return (← Grid.read (slots p.frame.binders) p.grid body) ++ p.conditions.pins.map Pin.order

structure Certified (p : Problem src) (body : Raw) : Prop where
  openBranch : p.frame.Branch p.frame.result body
  term : ∃ u,
    Has p.frame.signature (closeLams p.frame.binders.length body)
      p.request.layout.header.target.dataRaw u ∧
    Has p.frame.signature (closeLams p.frame.binders.length body)
      p.frame.expanded.dataRaw u ∧ ∀ rest, Usage.run u rest = some rest
  claims : ∀ a ∈ p.request.claims, Proved (p.frame.after body) a

-- Counting even the first complete orbit at each free component
-- gives a lower bound on the selectors and their intermediate sums.
-- This is a capacity policy for full supports, independent of pruning
-- by any particular enumeration procedure.
private def independent : Raw → Bool
  | .pi grade a b =>
    (grade != .one || decide (Eliminators.Ref.bound 0 ∉ Eliminators.refs 0 b)) &&
    independent a && independent b
  | .both a b => independent a && independent b
  | _ => true

private def counts : Need → Raw → Nat × Nat
  | .fixed _,_ => (0,1)
  | .free,.both a b =>
    let l := counts .free a
    let r := counts .free b
    (l.1+r.1,l.2+r.2)
  | .both x y,.both a b =>
    let l := counts x a
    let r := counts y b
    (l.1+r.1,l.2+r.2)
  | _,_ => (1,0)
termination_by _ a => sizeOf a

def large (frameSlots : Nat) {q : Request} {s : Service q} (b : Batch s) : Bool :=
  let (openCount,pinned) := counts b.guide.val s.result
  openCount > 0 && s.binders.length < 256 &&
    let n := min 4097 (Permutation.orbit (supply s.binders))
    n > 1 && 1 + openCount * (n + (n-2)) + pinned + frameSlots > 4096 &&
      s.binders.all (fun v => independent v.2)

variable {p} {js : Orders} {body : Raw}

private theorem forced {pins : List Pin}
    (ok : PermutationRelation.Allowed (pins.map Pin.row) js) : js = pins.map Pin.order := by
  induction pins generalizing js with
  | nil => cases ok; rfl
  | cons pin pins ih =>
    cases ok with | cons h rest => simp [pin.only _ h,ih rest]

theorem Problem.realized (valid : Valid p.rows p.tests js) :
    ∃ body, p.construct js = some body ∧ p.choices body = some js ∧ Certified p body := by
  obtain ⟨orders,extra,eq,fit,literals⟩ := Grid.split_allowed valid.1
  have pinned := forced literals
  subst extra js
  obtain ⟨t,picked,h⟩ := Grid.realized p.typed fit
  have built := Grid.consume_read (slots_distinct _) picked (p.conditions.pins.map Pin.order)
  refine ⟨t,by simp [construct,built,guard],by simp [choices,picked],h,?_,?_⟩
  · obtain ⟨u,typed,paid⟩ := h.close
    rw [← p.frame.shape] at typed
    exact ⟨u,.convert typed ⟨_,.refl,p.frame.exposed⟩,typed,paid⟩
  · intro c mem
    have all : p.batch.reversed.map Sigma.fst = p.request.claims.reverse := by
      simpa using Related.accepted p.checked
    have found := List.mem_reverse.mpr mem
    rw [← all] at found
    obtain ⟨⟨_,w⟩,present,rfl⟩ := List.mem_map.mp found
    exact Related.Test.proved ((p.conditions.exact picked).mp valid.2 _ present)

theorem Problem.inverse (valid : Valid p.rows p.tests js) :
    p.construct js = some body ↔ p.choices body = some js := by
  constructor
  · obtain ⟨x,left,right,_⟩ := realized valid
    intro h
    cases Option.some.inj (left.symm.trans h)
    exact right
  · intro h
    simp [choices,Option.bind_eq_some_iff] at h
    obtain ⟨_,hit,rfl⟩ := h
    simp [construct,Grid.consume_read (slots_distinct _) hit,guard]

theorem Problem.certified (picked : p.choices body = some js) (valid : Valid p.rows p.tests js) :
    Certified p body := by
  obtain ⟨x,left,_,h⟩ := realized valid
  cases Option.some.inj (left.symm.trans ((inverse valid).mpr picked))
  exact h

#print axioms Problem.realized
#print axioms Problem.inverse
#print axioms Problem.certified

def compileAt {q : Request} {s : Service q} (parsed : parse src = some q)
    (prepared : service q = some s) (batch : Batch s)
    (checked : q.claims.foldlM (accept s) {} = some batch) : Option (Problem src) := do
  let result ← Grid.schedule s 256 batch.guide.val s.result batch.guide.property
    Eliminators.Signature.revealLimit
  let n := s.binders.length
  guard (result.measure.1 + n ≤ 32768 && result.measure.2 + n ≤ 256)
  return ⟨q,parsed,s,prepared,batch,checked,result.grid,result.typed,
    ← tests result.grid batch result.remaining⟩

def compile (src : Source) : Option (Problem src) := do
  let ⟨q,parsed⟩ ← (parse src).attach
  let ⟨s,prepared⟩ ← (service q).attach
  let ⟨batch,checked⟩ ← (q.claims.foldlM (accept s) {}).attach
  compileAt parsed prepared batch checked

theorem compile_at {q : Request} {s : Service q} (parsed : parse src = some q)
    (prepared : service q = some s) (batch : Batch s)
    (checked : q.claims.foldlM (accept s) {} = some batch) :
    compile src = compileAt parsed prepared batch checked := by
  simp only [compile,Option.attach_eq_some _ ⟨_,parsed⟩,Option.attach_eq_some _ ⟨_,prepared⟩,
    Option.attach_eq_some _ ⟨_,checked⟩,Option.bind_eq_bind,Option.bind_some]

#print axioms compile_at

-- Selection of one template leaves its full type-preserving orbit.
-- This counts open LF terms, before any comparison or pin restricts
-- them. The proof enumerates nothing during plan construction.
theorem Example.support {q : Request} {s : Service q} {a} (ex : Example s a) :
    ∃ xs : List Raw, xs.Nodup ∧ xs.length = Permutation.orbit (supply s.binders) ∧
      ∀ t ∈ xs, s.Branch a t ∧ ∃ js,
        Permutation.Assigned (supply s.binders) ex.shape.demand js ∧
        ex.shape.read (slots s.binders) t = some js := by
  obtain ⟨orders,nd,len,complete⟩ := ex.assigned.orbit_witnesses
  let value := fun js => (ex.shape.fill (slots s.binders) js).getD .universe
  have exactAt (js) (hit : js ∈ orders) :
      s.Branch a (value js) ∧ ex.shape.read (slots s.binders) (value js) = some js := by
    obtain ⟨x,done,back,_,branch⟩ := ex.typed.filled (complete js hit)
    simpa [value,done] using And.intro branch back
  refine ⟨orders.map value,?_,by simpa,?_⟩
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    have left := (exactAt _ (List.getElem_mem hi)).2
    have right := (exactAt _ (List.getElem_mem hj)).2
    rw [eq] at left
    exact (List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd) i j hi hj lt)
      (Option.some.inj (left.symm.trans right))
  · intro t mem
    obtain ⟨js,hit,rfl⟩ := List.mem_map.mp mem
    exact ⟨(exactAt js hit).1,js,complete js hit,(exactAt js hit).2⟩

#print axioms Example.support
end No.OpenLaw.Template
