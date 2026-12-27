import PlanTreeFrame

/- The ordinary plan's retained recipe fixes one actual caller.
   Choice ordinals and original resource addresses are separate. -/
namespace No.PlanTree
set_option autoImplicit false
open Index Pattern Record

private theorem ordered {supply demand : List Label} {ns : List Nat}
    (hit : Exchange.align supply demand = some ns) :
    Permutation.Assigned supply demand (Exchange.move ns (List.range supply.length)) := by
  apply (assigned_iff (Exchange.aligned hit)).mp
  refine ⟨Permutation.matches_iff.mpr ?_,.refl _⟩
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp

variable {s : Scope} {a : Ty} {i : Nat} {h : ChoiceTape.Block} {b : PermutationTape.Block}

-- Every successful leaf has a canonical order. The move acts on
-- addresses, so even equal labels keep distinct lexical positions.
theorem first_leaf (r : Route s a)
    (heads : ChoiceTape.build r.bases i = some h)
    (ports : PermutationTape.build s.supply r.demand (i+h.slots.length) = some b) :
    ∃ ns ws, Exchange.align s.supply r.demand = some ns ∧
      let js := Exchange.move ns (List.range s.supply.length)
      let es := ChoiceTape.zeros r.bases
      Permutation.Assigned s.supply r.demand js ∧ ChoiceTape.Within r.bases es ∧
      r.positions (r.fill js es) = some (js,es) ∧
      (assemble r heads ports).inputs (r.fill js es) = some ws ∧
      ∀ tail, firstLeaf s.supply r.demand h b tail = some (ws ++ tail) := by
  obtain ⟨ns,ok⟩ := Option.isSome_iff_exists.mp
    (Exchange.align_iff.mpr (PermutationTape.build_perm ports))
  have perm := ordered ok
  obtain ⟨picks,first⟩ := ChoiceTape.first_ok heads
  have back := (r.filled perm.1 (perm.2.symm.nodup List.nodup_range) picks).2
  obtain ⟨ws,_,found,_⟩ := PermutationTape.complete ports perm
  refine ⟨ns,ChoiceTape.first h.slots ++ ws,ok,perm,picks,back,?_,?_⟩
  · simp [assemble,back,first,found,-Scope.supply_length]
  · intro tail
    simp [firstLeaf,ok,found,-Scope.supply_length]

private theorem append_inside {l r : Slots} {g f : List Gate}
    (left : PermutationTape.Inside i (i+l.length) g)
    (right : PermutationTape.Inside (i+l.length) (i+l.length+r.length) f) :
    PermutationTape.Inside i (i+(l ++ r).length) (g ++ f) := by
  intro gate hit j read
  rw [List.length_append]
  rcases List.mem_append.mp hit with h | h
  · have := left gate h j read; omega
  · have := right gate h j read; omega

variable {slots : Slots} {gates : List Gate} {term : Values → Proof} {d : Draft}

theorem Placement.selected (built : Placement i slots gates term d) :
    ∃ ws xs e, (∀ tail, d tail = some (ws ++ tail)) ∧
      Binds slots ws xs ∧ (∀ x ∈ xs, x < 2^256) ∧
      PermutationTape.Inside i (i+slots.length) gates ∧
      ∀ v, Compare.Stores v i xs → Accept gates v ∧ term v = e := by
  induction built with
  | leaf r heads ports =>
    obtain ⟨_,_,align,assigned,picks,_,back,emit⟩ := first_leaf r heads ports
    obtain ⟨_,_,encoded,bind,fit,put⟩ := complete r heads ports assigned picks
    cases Option.some.inj (back.symm.trans encoded)
    exact ⟨_,_,_,emit,bind,fit,append_inside (ChoiceTape.local_addresses heads)
      (PermutationTape.local_addresses ports),put⟩
  | @bind _ _ _ _ _ wrap _ _ ih =>
    obtain ⟨ws,xs,e,emit,bind,fit,inside,put⟩ := ih
    exact ⟨ws,xs,wrap e,emit,bind,fit,inside,fun v ok =>
      ⟨(put v ok).1,congrArg wrap (put v ok).2⟩⟩
  | both _ _ left right =>
    obtain ⟨u,xs,x,first,bx,fx,lx,vx⟩ := left
    obtain ⟨w,ys,y,second,by',fy,ly,vy⟩ := right
    refine ⟨u ++ w,xs ++ ys,.pair x y,?_,PermutationTape.bind_append bx by',
      List.forall_mem_append.mpr ⟨fx,fy⟩,append_inside lx ly,?_⟩
    · intro tail
      simp [firstPair,second,first]
    intro v held
    obtain ⟨xv,yv⟩ := (Compare.stores_append ..).mp held
    rw [bx.width] at yv
    exact ⟨(independent v).mpr ⟨(vx v xv).1,(vy v yv).1⟩,
      by simp only [(vx v xv).2,(vy v yv).2]⟩

variable {header : EventText.Header} {p : Program header} {pick : Picker}

theorem Origin.checked (made : Origin p pick) (frame : String) :
    ∃ ws, pick () = some ws ∧ Record.check (p.plan frame) ws = true := by
  obtain ⟨_,built,rfl⟩ := made
  obtain ⟨ws,_,_,emit,bind,fit,inside,pass⟩ := built.selected
  refine ⟨ws,by simpa using emit [],?_⟩
  exact (frame_ok p bind fit (fun g hg j hj => by simpa using (inside g hg j hj).2)
    (fun v ok => (pass v ok).1) frame).2

theorem Origin.replayed (made : Origin p pick) (frame : String) {ws}
    (hit : pick () = some ws) :
    Record.check (p.plan frame) ws = true ∧
    ∃ xs, prepare (p.plan frame) ws = some xs ∧
      Index.verify (p.declarations.map normal) (normal p.target) (p.evidence (values xs)) = true ∧
      p.tree.inputs (p.evidence (values xs)) = some ws := by
  obtain ⟨_,eq,pass⟩ := made.checked frame
  cases Option.some.inj (hit.symm.trans eq)
  obtain ⟨xs,bind,fit,_⟩ := check_iff.mp pass
  have ready := prepare_iff.mpr ⟨bind,fit⟩
  exact ⟨pass,xs,ready,replay p ready pass⟩

#print axioms first_leaf
#print axioms Placement.selected
#print axioms Origin.checked
#print axioms Origin.replayed

-- Existence here refers to the caller reconstructed by this particular
-- decoder and frame. Numeric words alone do not identify a caller.
def Program.Represents (p : Program header) (source : String) (e : Proof) :=
  ∃ ws xs, prepare (p.plan source) ws = some xs ∧ Record.check (p.plan source) ws = true ∧
    p.evidence (values xs) = e ∧ p.tree.inputs e = some ws

private theorem framed_iff (made : ∃ pick, Origin p pick)
    (realized : ∀ {v}, Pinned v 0 p.tree.slots → Accept p.tree.gates v →
      p.tree.Realizes (p.tree.term v)) (frame : String) (e : Proof) :
    p.Represents frame e ↔ p.tree.Realizes e := by
  constructor
  · rintro ⟨ws,xs,ready,ok,rfl,_⟩
    have bind := (prepare_iff.mp ready).1
    obtain ⟨ys,also,_,pass⟩ := check_iff.mp ok
    cases also.unique bind
    apply realized _ pass
    intro j k hit
    rw [Nat.zero_add]
    apply Scalar.constant bind
    change (p.tree.slots ++ Compare.publicWords frame)[j]? = some (some k)
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  · rintro ⟨ws,xs,bind,le,valid⟩
    obtain ⟨_,_,trace,_⟩ := made
    obtain ⟨_,_,_,_,_,_,inside,_⟩ := trace.selected
    obtain ⟨ready,ok⟩ := frame_ok p bind le
      (fun g hg j hj => by simpa using (inside g hg j hj).2)
      (fun v atV => (valid v atV).1) frame
    have stored : Compare.Stores (values (xs ++ Compare.publicData frame)) 0 xs := by
      rw [Compare.stores_values]
      intro j lt
      simp [values,List.getElem?_append_left lt,lt]
    have term := (valid _ stored).2
    refine ⟨_,_,ready,ok,term,?_⟩
    rw [← term]
    exact (replay p ready ok).2

theorem Program.Extension.represented {next : Program header} (h : p.Extension next) :
    ∃ n, ∀ frame e, next.Represents frame e ↔
      p.Represents frame e ∨ e ∈ Prefix.options header p.declarations p.target n := by
  obtain ⟨n,all⟩ := h.exact
  exact ⟨n,fun frame e => by
    rw [framed_iff h.oldOrigin h.previous,framed_iff h.newOrigin h.current,all]⟩

#print axioms Program.Extension.represented
end No.PlanTree
