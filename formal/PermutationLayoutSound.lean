import PermutationLayout

/- Local exactness of the concatenation, before observations. Each
   exposed port still refers to its own block after reassociation. -/
namespace No.PermutationRelation
set_option autoImplicit false
open PermutationTape (payload payload_append Inside)
open Record (Binds)

variable {α : Type} {rs : List (Row α)} {p : Layout}
  {i : Nat} {v : Values} {js : List (List Nat)}

def Powered (rs : List (Row α)) (p : Layout) (v : Values) :=
  ∀ n r, rs[n]? = some r → ∃ x, (p.decode v)[n]? = some x ∧
    r.Allows x ∧ Powers v r.supply.length (port p.wires.toArray n) x

def Local (rs : List (Row α)) (p : Layout) (i : Nat) :=
  ∀ n r, rs[n]? = some r → ∀ j < r.supply.length, port p.wires.toArray n j < i+p.slots.length

variable [DecidableEq α]

private theorem placed {r : Row α} (hit : place i (r::rs) = some p) :
    ∃ b q, slice i r = some b ∧ place (i+b.slots.length) rs = some q ∧ p = prepend b q := by
  simp [place,Option.bind_eq_some_iff] at hit
  obtain ⟨b,hd,q,tl,eq⟩ := hit
  exact ⟨b,q,hd,tl,eq.symm⟩

theorem place_sound (hit : place i rs = some p)
    (fixed : Fixed v i p.slots) (pass : Accept p.gates v) :
    Allowed rs (p.decode v) ∧ p.inputs (p.decode v) = some (payload v i p.slots) ∧
      Powered rs p v := by
  induction rs generalizing i p with
  | nil =>
    simp [place] at hit
    subst p
    exact ⟨.nil,rfl,by simp [Powered]⟩
  | cons r rs ih =>
    obtain ⟨b,q,hd,tl,rfl⟩ := placed hit
    obtain ⟨front,rest⟩ := PermutationTape.split_fixed fixed
    obtain ⟨first,later⟩ := (independent ..).mp pass
    obtain ⟨a,enc,pow⟩ := slice_sound hd front first
    obtain ⟨as,more,powers⟩ := ih tl rest later
    refine ⟨.cons a as,?_,?_⟩
    · simp [prepend,payload_append,enc,more]
    intro n row read
    cases n with
    | zero =>
      cases read
      exact ⟨b.order v,rfl,a,by simpa [port,prepend] using pow⟩
    | succ n =>
      simpa [prepend,port] using powers n row (by simpa using read)

theorem place_complete (hit : place i rs = some p) (valid : Allowed rs js) :
    ∃ ws cells, p.inputs js = some ws ∧ Binds p.slots ws cells ∧
      (∀ n ∈ cells, n < 2^256) ∧
      ∀ v, Compare.Stores v i cells → Accept p.gates v ∧ p.decode v = js := by
  induction valid generalizing i p with
  | nil =>
    simp [place] at hit
    subst p
    exact ⟨[],[],rfl,.nil,by simp,fun _ _ => ⟨by simp [Accept,empty],rfl⟩⟩
  | cons a _ ih =>
    obtain ⟨b,q,hd,tl,rfl⟩ := placed hit
    obtain ⟨w,x,enc,bind,small,head⟩ := slice_complete hd a
    obtain ⟨ws,xs,more,bound,tiny,tail⟩ := ih tl
    refine ⟨w ++ ws,x ++ xs,by simp [prepend,enc,more],PermutationTape.bind_append bind bound,
      List.forall_mem_append.mpr ⟨small,tiny⟩,?_⟩
    intro v store
    obtain ⟨front,rest⟩ := (Compare.stores_append ..).mp store
    rw [bind.width] at rest
    obtain ⟨pass,eq⟩ := head v front
    obtain ⟨all,shape⟩ := tail v rest
    simp [prepend,independent,pass,all,eq,shape]

theorem place_limits (hit : place i rs = some p) (room : i ≤ 4096) :
    i + p.slots.length ≤ 4096 ∧ p.gates.length ≤ 2 * (widths rs).sum ∧
    Inside i (i+p.slots.length) p.gates ∧ Local rs p i := by
  induction rs generalizing i p with
  | nil =>
    simp [place] at hit
    subst p
    simp [empty,widths,Inside,Local,room]
  | cons r rs ih =>
    obtain ⟨b,q,hd,tl,rfl⟩ := placed hit
    obtain ⟨fits,ok,before⟩ := slice_limits hd
    obtain ⟨used,le,inside,localPorts⟩ := ih tl fits
    have := (slice_cost hd).2.2
    simp only [prepend,List.length_append,widths,List.map_cons,List.sum_cons] at *
    refine ⟨by omega,by omega,?_,?_⟩
    · intro g hg j hj
      rcases List.mem_append.mp hg with first | later
      · have := ok g first j hj
        omega
      · have := inside g later j hj
        omega
    intro n row read j hj
    simp only [port,List.getElem?_toArray,List.length_append]
    cases n with
    | zero =>
      cases read
      simp only [List.getElem?_cons_zero,Option.getD_some]
      have := before j hj
      omega
    | succ n =>
      have later := localPorts n row (by simpa using read) j hj
      simp only [List.getElem?_cons_succ]
      simpa only [port,List.getElem?_toArray,Nat.add_assoc] using later

theorem place_iff (start : i ≤ 4096) :
    (place i rs).isSome ↔ (∀ r ∈ rs, r.WellFormed) ∧
      i + (rs.map Row.cost).sum ≤ 4096 := by
  induction rs generalizing i with
  | nil => simp [place,start]
  | cons r rs ih =>
    simp only [List.forall_mem_cons,List.map_cons,List.sum_cons]
    constructor
    · intro ok
      obtain ⟨q,eq⟩ := Option.isSome_iff_exists.mp ok
      obtain ⟨b,p,hd,tl,_⟩ := placed eq
      obtain ⟨first,limit⟩ := slice_iff.mp (Option.isSome_iff_exists.mpr ⟨b,hd⟩)
      rw [← (slice_cost hd).1] at limit
      obtain ⟨other,room⟩ := (ih limit).mp (Option.isSome_iff_exists.mpr ⟨p,tl⟩)
      refine ⟨⟨first,other⟩,?_⟩
      rwa [(slice_cost hd).1,Nat.add_assoc] at room
    · rintro ⟨⟨first,other⟩,room⟩
      obtain ⟨b,hd⟩ := Option.isSome_iff_exists.mp
        (slice_iff.mpr ⟨first,show i + r.cost ≤ 4096 by omega⟩)
      obtain ⟨p,tl⟩ := Option.isSome_iff_exists.mp
        ((ih (i:=i+b.slots.length) (by rw [(slice_cost hd).1]; omega)).mpr
          ⟨other,by rwa [(slice_cost hd).1,Nat.add_assoc]⟩)
      simp [place,hd,tl]

#print axioms place_iff
#print axioms place_sound
#print axioms place_complete
#print axioms place_limits
end No.PermutationRelation
