import LFGroundRules
import LFRelativeSound

/- Reconstruct a checked closed application using the original global
   type and each argument's own LF derivation. Only application changes
   the flow. Every child, including an erased one, must check. -/
namespace No.LFRelative.Ground
set_option autoImplicit false
open Explicit (Raw)
open Kernel (Grade)
open Usage (Flow)
open Eliminators (Signature Spine instantiate apps)

def Checks (s : Source) (t : Raw) (i : Nat) :=
  ∃ u, s.signature.check (.atom i) t = some u ∧ Usage.run u [] = some []

inductive CheckedArgs (s : Source) : List Raw → List Nat → Prop where
  | nil : CheckedArgs s [] []
  | cons {t i ts is} : Checks s t i → CheckedArgs s ts is → CheckedArgs s (t::ts) (i::is)

variable {s : Source} {ts : List Raw} {bs : List (Grade × Nat)}

private theorem consume (ok : CheckedArgs s ts (bs.map Prod.snd)) (previous : List Raw)
    (out : Nat) {u : Flow} (used : Usage.run u [] = some []) :
    ∃ v, s.signature.consume ⟨bind bs out,previous,u⟩ ts =
      some ⟨.atom out,ts.reverse ++ previous,v⟩ ∧ Usage.run v [] = some [] := by
  induction bs generalizing ts previous u with
  | nil => cases ok; exact ⟨_,rfl,used⟩
  | cons b bs ih =>
    obtain ⟨q,a⟩ := b
    cases ok with
    | @cons x _ ts _ head tail =>
      obtain ⟨w,test,live⟩ := head
      have paid : Usage.run (.seq u (Quantitative.arg q w)) [] = some [] := by
        cases q <;> simp [Quantitative.arg,Usage.run,used,live]
      obtain ⟨v,done,empty⟩ := ih tail (x::previous) paid
      refine ⟨v,?_,empty⟩
      simp only [bind,List.foldr_cons,Signature.consume_cons,instantiate,test,
        Option.bind_some,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact done

theorem application {head out : Nat} (decl : s.signature.globals head = some (bind bs out))
    (ok : CheckedArgs s ts (bs.map Prod.snd)) : Checks s (apps (.atom head) ts) out := by
  obtain ⟨v,done,empty⟩ := consume ok [] out (u:=.skip) rfl
  refine ⟨v,?_,empty⟩
  rw [Signature.check_apps decl,done,Option.bind_some]
  simp [Signature.fit,Signature.agrees,Spine.ty,instantiate]

variable {rs : List Rule} {g h k : Nat} {t : Raw}

theorem checked (ok : extract s = some (rs,g)) (hit : Derives rs k h t) :
    Checks s t k :=
  Derives.rec (motive_1 := fun a _ e _ => Checks s e a)
    (motive_2 := fun _ is xs _ => CheckedArgs s xs is)
    (fun mem _ children => application (declared ok mem) children)
    CheckedArgs.nil (fun _ _ head tail => .cons head tail) hit

theorem typed (ok : extract s = some (rs,g)) (hit : Derives rs g h t) :
    ∃ u, s.signature.check s.goal t = some u ∧ Usage.run u [] = some [] := by
  rw [exact_goal ok]
  exact checked ok hit

-- A type between two objects occupies its original declaration slot.
-- The three uses of seed follow three separate binder grades.
#guard Id.run do
  let src := "a : type\nseed : a\nb : type\nwrap : {0 x : a} -> a -o a -> b\n%synth go : b\n"
  let some s := parse src | return false
  let some u := s.signature.check s.goal (apps (.atom 6) [.atom 4,.atom 4,.atom 4]) | return false
  return (sourceMeter s).isOk && Usage.run u [] == some [] &&
    extract s == some ([⟨4,[],3⟩,⟨6,[(.zero,3),(.one,3),(.many,3)],5⟩],5)

#guard (parse "seed : void\n%synth go : void\n").bind extract == some ([⟨3,[],1⟩],1)
#guard (parse "a : type\nh : {0 x : a} -> a\n%synth go : a\n").any
  (fun s => (sourceMeter s).isOk && extract s == some ([⟨4,[(.zero,3)],3⟩],3))

#print axioms application
#print axioms checked
#print axioms typed
end No.LFRelative.Ground
