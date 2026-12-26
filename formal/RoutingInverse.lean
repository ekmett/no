import RoutingRead

/- The actual left-biased inverse may take another matching arm.
   Its own successful annotation match gives the membership proof
   needed to reconstruct that arm. Account for all disabled cells. -/
namespace No.Routing
set_option autoImplicit false
open Core Footprint
open Applications (LocalBounds)

variable {Γ : Scope} {a b c : Ty} {n i on d : Nat}
    {l r : Block} {x : Option Evidence} {u v : Usage.Counts}

private theorem paired_off (one : Produces n on i l none zero)
    (two : Produces n on (i+l.slots.length) r none zero) :
    Produces n on i (paired l r) none zero := by
  obtain ⟨p,pl,hl⟩ := one
  obtain ⟨q,qr,hr⟩ := two
  refine ⟨p.paired q,?_,Image.paired hl hr rfl rfl (fun _ _ _ _ h => nomatch h)⟩
  simp [paired,Routing.two,Option.mapM,pl,qr]

private theorem sequence_off {f : Values → Evidence} {undo : Evidence → Option (Evidence × Evidence)}
    (one : Produces n on (i+2) l none zero)
    (two : Produces n on (i+2+l.slots.length) r none zero) :
    Produces n on i (sequence i l r f undo) none zero := by
  obtain ⟨p,pl,hl⟩ := one
  obtain ⟨q,qr,hr⟩ := two
  refine ⟨p.sequence q,?_,
    Image.sequence hl hr (fun _ => .inl rfl) rfl rfl (fun _ _ _ _ h => nomatch h)⟩
  simp [sequence,Routing.two,Option.mapM,pl,qr]

private theorem choose_left {f g : Rule Γ a}
    (first : Produces n i (i+4) (build d f i (i+4)) x u)
    (later : Produces n (i+1) (i+4+(build d f i (i+4)).slots.length)
      (build d g (i+1) (i+4+(build d f i (i+4)).slots.length)) none zero) :
    Produces n on i (build d (.choice f g) on i) x u := by
  obtain ⟨p,pl,hl⟩ := first
  obtain ⟨q,qr,hr⟩ := later
  refine ⟨Output.arms x none p q,?_,
    Image.choice hl hr (fun _ => .inr rfl) (.inl ⟨rfl,rfl⟩)⟩
  cases x <;> simp [build,select,pl,qr,Output.arms,flag]

private theorem choose_right {f g : Rule Γ a} {e : Evidence}
    (miss : (build d f i (i+4)).inputs (some e) = none)
    (first : Produces n i (i+4) (build d f i (i+4)) none zero)
    (later : Produces n (i+1) (i+4+(build d f i (i+4)).slots.length)
      (build d g (i+1) (i+4+(build d f i (i+4)).slots.length)) (some e) u) :
    Produces n on i (build d (.choice f g) on i) (some e) u := by
  obtain ⟨p,pl,hl⟩ := first
  obtain ⟨q,qr,hr⟩ := later
  refine ⟨Output.arms none (some e) p q,?_,?_⟩
  · simp [build,select,miss,pl,qr,Output.arms,flag]
  have merged : merge zero u = u := by funext j; simp [merge,zero]
  exact merged ▸ Image.choice (on:=on) hl hr (fun _ => .inl rfl) (.inr ⟨rfl,rfl⟩)

private theorem linear_body {t : Rule ((a,true)::Γ) b}
    (body : Produces n on (i+3) (build d t on (i+3)) x u)
    (used : u 0 = flag x) (off : x = none → u = zero) :
    Produces n on i (build d (.lam true t) on i) (x.map Evidence.lam) (lower u) := by
  obtain ⟨o,ok,h⟩ := body
  refine ⟨o.close,?_,h.lam used off⟩
  cases x <;> simp [build,Option.mapM,unlam,ok,Output.close]

private theorem product {f : Rule Γ a} {g : Rule Γ b} {t z}
    (first : Produces n on i (build d f on i) (some t) u)
    (later : Produces n on (i+(build d f on i).slots.length)
      (build d g on (i+(build d f on i).slots.length)) (some z) u) :
    Produces n on i (build d (.pair f g) on i) (some (.pair t z)) u := by
  obtain ⟨p,pl,hl⟩ := first
  obtain ⟨q,qr,hr⟩ := later
  refine ⟨p.paired q,?_,Image.paired hl hr rfl rfl ?_⟩
  · simp [build,paired,two,Option.mapM,pl,qr]
  intro w h k y eq
  cases eq
  rw [h _ rfl,k _ rfl]

private theorem linear_app {f : Rule Γ (.arr a b .one)} {g : Rule Γ a} {t z}
    (first : Produces n on (i+2) (build d f on (i+2)) (some t) u)
    (later : Produces n on (i+2+(build d f on (i+2)).slots.length)
      (build d g on (i+2+(build d f on (i+2)).slots.length)) (some z) v)
    (sep : disjoint u v) :
    Produces n on i (build d (.app true f g) on i) (some (.app .one a t z)) (merge u v) := by
  obtain ⟨p,pl,hl⟩ := first
  obtain ⟨q,qr,hr⟩ := later
  rw [build]
  refine ⟨p.sequence q,?_,Image.sequence hl hr sep rfl rfl ?_⟩
  · simp [sequence,two,Option.mapM,pl,qr]
  intro w h k y eq
  cases eq
  rw [h _ rfl,k _ rfl]

private theorem share_app {f : Rule Γ (.arr a b .many)} {g : Rule Γ a} {t z}
    (first : Produces n on i (build d f on i) (some t) u)
    (later : Produces n on (i+(build d f on i).slots.length)
      (build d g on (i+(build d f on i).slots.length)) (some z) zero) :
    Produces n on i (build d (.app false f g) on i) (some (.app .many a t z)) u := by
  obtain ⟨p,pl,hl⟩ := first
  obtain ⟨q,qr,hr⟩ := later
  refine ⟨p.paired q,?_,Image.reusable hl hr rfl rfl ?_⟩
  · simp [build,two,Option.mapM,pl,qr]
  intro l r h k y eq
  cases eq
  rw [h _ rfl,k _ rfl]

private theorem share_off {f : Rule Γ (.arr a b .many)} {g : Rule Γ a}
    (first : Produces n on i (build d f on i) none zero)
    (later : Produces n on (i+(build d f on i).slots.length)
      (build d g on (i+(build d f on i).slots.length)) none zero) :
    Produces n on i (build d (.app false f g) on i) none zero := by
  obtain ⟨p,pl,hl⟩ := first
  obtain ⟨q,qr,hr⟩ := later
  refine ⟨p.paired q,?_,Image.reusable hl hr rfl rfl (fun _ _ _ _ _ h => nomatch h)⟩
  simp [build,two,Option.mapM,pl,qr]

def Inverts (r : Rule Γ a) (n : Nat) :=
  ∀ {on i e u}, 2 ≤ i → Request r on e u → Produces n on i (build (n-1) r on i) e u

private theorem choose {f g : Rule Γ a} (left : Inverts f n) (right : Inverts g n) :
    Inverts (.choice f g) n := by
  intro on i e u room req
  have lo := left (on:=i) (i:=i+4) (by omega) (.off (by omega))
  have ro := right (on:=i+1) (i:=i+4+(build (n-1) f i (i+4)).slots.length)
    (by omega) (.off (by omega))
  cases req with
  | off => exact choose_left lo ro
  | @live term u mem use =>
    cases hit : (build (n-1) f i (i+4)).inputs (some term) with
    | some o =>
      have exactLeft := Member.of_inverse mem.fragment hit
      exact choose_left (left (by omega) (.live exactLeft use)) ro
    | none =>
      have exactRight : Member g term := by
        cases mem with
        | right m => exact m
        | left m =>
          obtain ⟨_,got,_⟩ := left (on:=i) (i:=i+4) (by omega) (.live m use)
          rw [hit] at got; contradiction
      exact choose_right hit lo (right (by omega) (.live exactRight use))

-- Keep the grade index abstract when inverting the lambda rule.
private def Body : {Γ : Scope} → {a : Ty} → Rule Γ a → Evidence → Prop
  | _,_,.lam _ t,e => ∃ x, e = .lam x ∧ Member t x
  | _,_,_,_ => True

private theorem body_of {r : Rule Γ a} {e} (h : Member r e) : Body r e := by
  cases h with
  | lam member => exact ⟨_,rfl,member⟩
  | _ => trivial

-- Every supported active term and every disabled branch can be
-- encoded at any offset beyond the two shared zero and one cells.
theorem inverts {r : Rule Γ a} (bounds : LocalBounds r) (width : r.bits ≤ n)
    (small : n ≤ 256) : Inverts r n := by
  induction r with
  | read lin =>
    intro on i e u room use
    rw [build]
    exact read_produces bounds small width use
  | lam q body ih =>
    have child : Inverts body n := ih bounds width
    intro on i e u room use
    cases use with
    | off off =>
      cases q
      · rw [build]
        exact (child room (.off off)).wrap _ _ rfl
      exact linear_body (child (by omega) (.off off)) rfl (fun _ => rfl)
    | live mem used =>
      obtain ⟨e,rfl,h⟩ := body_of mem
      cases q
      · rw [build]
        exact (child room (.live h used)).wrap _ _ rfl
      cases used with
      | bind cost once =>
        exact linear_body (child (by omega) (.live h cost)) once (by simp)
  | app q f arg fn x =>
    have left : Inverts f n := fn bounds.1 (Nat.max_le.mp width).1
    have right : Inverts arg n := x bounds.2 (Nat.max_le.mp width).2
    intro on i e u room use
    cases use with
    | off off =>
      cases q
      · exact share_off (left room (.off off)) (right (by omega) (.off off))
      rw [build]
      exact sequence_off (left (by omega) (.off off)) (right (by omega) (.off off))
    | live mem paid =>
      cases mem with
      | app f t =>
        cases paid with
        | seq first later sep =>
          cases q
          · cases later with
            | many child =>
              exact share_app (left room (.live f first)) (right (by omega) (.live t child))
          exact linear_app (left (by omega) (.live f first)) (right (by omega) (.live t later)) sep
  | pair l r il ir =>
    have left : Inverts l n := il bounds.1 (Nat.max_le.mp width).1
    have right : Inverts r n := ir bounds.2 (Nat.max_le.mp width).2
    intro on i e u room use
    cases use with
    | off off =>
      rw [build]
      exact paired_off (left room (.off off)) (right (by omega) (.off off))
    | live mem paid =>
      cases mem with
      | pair a b =>
        cases paid with
        | alt first second =>
          exact product (left room (.live a first)) (right (by omega) (.live b second))
  | fst p ih | snd p ih =>
    have child : Inverts p n := ih bounds width
    intro on i e u room use
    cases use with
    | off off =>
      rw [build]
      exact (child room (.off off)).wrap _ _ rfl
    | live mem paid =>
      rw [build]
      cases mem
      rename_i _ h
      exact (child room (.live h paid)).wrap _ _ (by simp [Option.mapM])
  | inl t ih | inr t ih =>
    intro on i e u room use
    cases use with
    | live mem => cases mem
    | off off =>
      rw [build]
      exact (ih bounds width room (.off off)).wrap _ _ rfl
  | cases sub l r subject lhs rhs =>
    obtain ⟨lead,arms⟩ := Nat.max_le.mp width
    obtain ⟨first,last⟩ := Nat.max_le.mp arms
    intro on i e u room use
    cases use with
    | live mem => cases mem
    | off off =>
      rw [build]
      exact sequence_off (subject bounds.1 lead (by omega) (.off off))
        (paired_off (lhs bounds.2.1 first (by omega) (.off off))
          (rhs bounds.2.2 last (by omega) (.off off)))
  | choice l r il ir =>
    exact choose (il bounds.1 (Nat.max_le.mp width).1) (ir bounds.2 (Nat.max_le.mp width).2)

theorem Member.produces {r : Rule Γ a} {e} (member : Member r e)
    (bounds : LocalBounds r) (paid : Uses (Quantitative.flow (grades Γ) a e) u) :
    Produces r.bits 1 (prefixSlots r.bits).length (assemble r r.bits) (some e) u :=
  inverts bounds (Nat.le_refl _) (Applications.ScopeBounds.bits bounds)
    (by cases r.bits <;> simp [prefixSlots]) (.live member paid)

#print axioms inverts
#print axioms Member.produces
end No.Routing
