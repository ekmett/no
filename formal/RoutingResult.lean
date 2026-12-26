import RoutingFrame
import RoutingInverse
import RoutingUsage

/- A successful proposal has already paid for the selected allocation.
   The resulting assignment reopens the same public routing plan. -/
namespace No.Routing.Proposal
set_option autoImplicit false
open Core

private theorem spent {amount fuel : Nat} {z}
    (done : (spend amount).run fuel = some z) : fuel = amount + z.2 := by
  simp [spend,guard] at done
  split at done
  · cases done
    dsimp; omega
  contradiction

private theorem guarded {p : Prop} [Decidable p] {fuel : Nat} {z}
    (done : (guard p : Work Unit).run fuel = some z) : fuel = z.2 := by
  unfold guard at done
  split at done <;> cases done
  rfl

private theorem charged {p : Pick} {d fuel : Nat} {env : Tokens} {z}
    (done : (fill d env p).run fuel = some z) : fuel = cost d p + z.2 := by
  induction p generalizing d env z fuel <;>
    simp only [fill,StateT.run_bind,StateT.run_pure,Option.pure_def,
      Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at done <;> rw [cost]
  case unrestricted =>
    obtain ⟨_,h,rfl⟩ := done
    exact spent h
  case linear =>
    obtain ⟨_,h,rest⟩ := done
    split at rest <;> cases rest
    exact spent h
  case lam ih =>
    obtain ⟨_,body,_,tick,_,check,rfl⟩ := done
    rw [ih body,spent tick,guarded check]; simp only [Nat.add_assoc]
  case app l r =>
    obtain ⟨_,tick,_,first,_,last,rfl⟩ := done
    rw [spent tick,l first,r last]; simp only [Nat.add_assoc]
  case pair l r =>
    obtain ⟨_,tick,_,first,_,second,_,extra,_,check,rfl⟩ := done
    rw [spent tick,l first,r second,spent extra,guarded check]; simp only [Nat.add_assoc]
  all_goals
    rename_i ih
    obtain ⟨_,tick,_,next,rfl⟩ := done
    rw [spent tick,ih next,Nat.add_assoc]

variable {globals : Ctx} {a : Ty} {r : Rule (outer globals) a} {e : Evidence} {fuel : Nat}

theorem proposed (ok : propose r fuel = some e) :
    Member r e ∧ Quantitative.verify globals (List.replicate globals.length .many) a e [] =
      some [] := by
  have first := ok
  unfold propose at first
  have showRun {α} (m : Work α) (i : Nat) : m.run' i = (m.run i).map Prod.fst := rfl
  rw [showRun,StateT.run_bind,Option.map_eq_some_iff] at first
  obtain ⟨z,run,_⟩ := first
  obtain ⟨⟨rows,left⟩,gathered,tail⟩ := Option.bind_eq_some_iff.mp run
  change (match rows[0]? with
    | some (#[],p) => do
      let (e,[]) ← fill 0 [] p | failure
      return e
    | _ => failure : Work Evidence).run left = some z at tail
  cases data : rows[0]? with
  | none => rw [data] at tail; contradiction
  | some entry =>
    obtain ⟨⟨ds⟩,p⟩ := entry
    cases ds with
    | cons => rw [data] at tail; contradiction
    | nil =>
      rw [data] at tail
      change (do
        let (t,[]) ← fill 0 [] p | failure
        return t : Work Evidence).run left = some z at tail
      rw [StateT.run_bind] at tail
      obtain ⟨_,sent,_⟩ := Option.bind_eq_some_iff.mp tail
      have price := charged sent
      obtain ⟨_,found,member,checked⟩ := member_root gathered data (by omega)
      cases Option.some.inj (ok.symm.trans found)
      exact ⟨member,checked⟩

theorem reprojects {source text : String}
    (decoded : TextRecord.decodePlan text = some ((assemble r r.bits).plan source r.bits))
    (bounds : Applications.LocalBounds r) (ok : propose r fuel = some e) :
    ∃ words cells, (assemble r r.bits).project e = some words ∧
      Record.prepare ((assemble r r.bits).plan source r.bits) words = some cells ∧
      Record.check ((assemble r r.bits).plan source r.bits) words = true ∧
      (assemble r r.bits).term (Record.values cells) = e := by
  obtain ⟨member,verified⟩ := proposed ok
  have qs : grades (outer globals) = List.replicate globals.length .many := by
    simp [grades,outer,Function.comp_def,grade,List.map_const']
  unfold Quantitative.verify at verified
  split at verified <;> try contradiction
  obtain ⟨foot,usage,fit⟩ := Footprint.extract verified
  have zero : foot = Footprint.zero := by
    funext i
    simpa [Usage.units,Footprint.zero] using fit i
  subst foot
  rw [← qs] at usage
  exact Produces.frame decoded (Applications.ScopeBounds.bits bounds) (member.produces bounds usage)

-- The measured rule is the one in the selected compiler. Reprojection
-- here is the Core inverse. Naming and surface occurrence limits remain
-- separate checks in the source bridge.
theorem target {source path : String} {old : Applications.Target source path}
    {s : EventText.Signature} {parsed} {c : Applications.Compiler source s}
    (selected : old.program = .core s parsed c) (routing : c.route.isSome)
    (ok : propose (c.route.get routing).val fuel = some e) :
    ∃ words cells, c.inputs e = some words ∧
      Record.prepare old.program.tape words = some cells ∧
      Record.check old.program.tape words = true ∧ c.evidence (Record.values cells) = e := by
  have emitted := old.built
  have decoded := old.decoded
  rw [selected] at emitted decoded ⊢
  obtain ⟨same,inputs,evidence⟩ := (c.route.get routing).property
  change TextRecord.decodePlan old.text = some c.tape at decoded
  rw [same] at decoded
  have bounds := Applications.local_reads (Applications.route_derived emitted routing) decoded
  obtain ⟨ws,cells,back,ready,checked,eq⟩ := reprojects decoded bounds ok
  rw [← same] at ready checked
  exact ⟨ws,cells,(congrFun inputs e).trans back,ready,checked,(congrFun evidence _).trans eq⟩

#print axioms proposed
#print axioms reprojects
#print axioms target
end No.Routing.Proposal
