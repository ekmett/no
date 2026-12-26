import LFGroundOpenRulesSound
import LFGroundProduct
import LFRelativeSource

/- Connect the charged tree to the original LF signature. Each node
   is checked even when its surrounding product erases its usage. -/
namespace No.LFRelative.Ground.Open
set_option autoImplicit false
open Explicit (Raw)
open Kernel (Grade)
open Usage (Flow)
open Quantitative (arg)
open Eliminators (apps)

-- Descent through a product records how the surrounding call uses
-- the argument. In particular an erased ancestor suppresses even a
-- reusable inner call, while a reusable parent needs empty reads.
private theorem advance {m q : Grade} {u v : Flow} {xs ys : List Nat}
    (left : reads m u = some xs) (right : reads (descend m q) v = some ys) :
    reads m (.seq u (arg q v)) = some (xs ++ ys) := by
  cases m <;> cases q <;>
    simp [descend,reads,arg,footprint] at left right ⊢ <;>
    simp_all

private theorem relabel_apps (cut : Nat) (head : Raw) (ts : List Raw) :
    relabel cut (apps head ts) = apps (relabel cut head) (ts.map (relabel cut)) := by
  induction ts generalizing head with
  | nil => rfl
  | cons x xs ih => exact ih (.app head x)

variable {p : Spec} {h k : Nat} {m : Grade} {t : Raw} {xs : List Nat}

-- Start the flow at the head, before the first operand. A live local
-- contributes its own slot even when it has several arguments.
private theorem paid_head {r : Rule} (inside : ∀ f ∈ p.rules, f.head < p.cut)
    (mem : r ∈ product p) (out : r.out = key m k) :
    ∃ u bs, Head p (relabel p.cut (.atom r.head)) u bs k ∧
      reads m u = some (charge p.cut r.out r.head) ∧
      r.needs = bs.map (fun b => key (descend m b.1) b.2) := by
  rcases mem_product.mp mem with ⟨q,f,decl,rfl⟩ | ⟨i,d,q,slot,live,rfl⟩
  · obtain ⟨rfl,rfl⟩ := key_eq.mp out
    have low := Nat.not_le.mpr (inside _ decl)
    refine ⟨.skip,f.args,?_,?_,(specialized_args q f).2⟩
    · simpa [specialize,relabel,low] using Head.global decl
    · cases q <;> simp [reads,arg,footprint,specialize,charge_key,low]
  · obtain ⟨rfl,rfl⟩ := key_eq.mp out
    refine ⟨.read i,d.args,?_,?_,(specialized_args q _).2⟩
    · simpa [specialize,Domain.rule,relabel] using Head.var slot
    · cases q <;> simp_all [reads,arg,footprint,specialize,Domain.rule,charge_key]

private theorem Head.paid {u : Flow} {bs : List (Grade × Nat)}
    (head : Head p t u bs k) (inside : ∀ r ∈ p.rules, r.head < p.cut)
    (read : reads m u = some xs) :
    ∃ r, specialize m r ∈ product p ∧ r.out = k ∧ r.args = bs ∧
      relabel p.cut (.atom r.head) = t ∧ charge p.cut (key m k) r.head = xs := by
  cases head with
  | @global f decl =>
    have low := Nat.not_le.mpr (inside _ decl)
    refine ⟨f,mem_product.mpr (.inl ⟨m,f,decl,rfl⟩),rfl,rfl,by simp [relabel,low],?_⟩
    cases m <;> cases read <;> simp [charge_key,low]
  | @var i d slot =>
    have live : m ≠ .many := by rintro rfl; contradiction
    refine ⟨d.rule (p.cut+i),mem_product.mpr (.inr ⟨i,d,m,slot,live,rfl⟩),rfl,rfl,?_,?_⟩
    · simp [Domain.rule,relabel]
    · cases m <;> cases read <;> simp [Domain.rule,charge_key]

-- Keep the prefix flow of a partially consumed application. At the
-- end the reads are exactly the prefix followed by all child charges.
theorem paid_calls (inside : ∀ r ∈ p.rules, r.head < p.cut)
    (paid : Paid (product p) p.cut (key m k) h t xs) :
    ∃ u, Calls p k (relabel p.cut t) u ∧ reads m u = some xs := by
  refine Paid.rec
    (motive_1 := fun i _ e js _ => ∀ q n, i = key q n →
      ∃ u, Calls p n (relabel p.cut e) u ∧ reads q u = some js)
    (motive_2 := fun _ is ts js _ => ∀ (q : Grade) (bs : List (Grade × Nat)),
      is = bs.map (fun b => key (descend q b.1) b.2) →
      ∀ u pre, reads q u = some pre →
      ∃ w, CallArgs p bs (ts.map (relabel p.cut)) u w ∧ reads q w = some (pre ++ js))
    ?_ ?_ ?_ paid m k rfl
  · intro r d ts js mem args ih q n eq
    obtain ⟨u,bs,head,start,needs⟩ := paid_head inside mem eq
    obtain ⟨w,typed,usage⟩ := ih q bs needs _ _ start
    rw [relabel_apps]
    exact ⟨w,.apply head typed,usage⟩
  · intro d q bs eq u pre start
    cases bs with
    | nil => exact ⟨_,.nil,by simpa using start⟩
    | cons => contradiction
  · intro d i x is ts js ks first rest ih tail q bs eq u pre start
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨a,n⟩ := b
      obtain ⟨key',more⟩ := List.cons.inj eq
      obtain ⟨v,head,cost⟩ := ih _ _ key'
      obtain ⟨w,children,total⟩ := tail q bs more _ _ (advance start cost)
      exact ⟨_,.cons head children,by simpa [List.append_assoc] using total⟩

theorem replay {s : Source} (ok : extract s = some p)
    (paid : Paid (product p) p.cut (key .one p.goal) h t xs) :
    ∃ u, s.signature.check s.goal (close p t) = some u ∧
      (Usage.run u [] = some [] ↔ xs.Perm (List.range p.locals.length)) := by
  obtain ⟨u,call,flow⟩ := paid_calls (fun _ mem => head_lt ok mem) paid
  exact ⟨_,typed ok call flow⟩

-- The same local appears erased, linear and under erasure inside a
-- reusable call. Direct reuse and missing the linear read must fail.
#guard Id.run do
  let src := "a : type\nb : type\nbase : a\nforget : {0 z : a} -> a\n" ++
    "send : {0 e : a} -> (1 x : a) -> {w y : a} -> b\n%synth go : a -o b\n"
  let some s := parse src | return false
  let some p := extract s | return false
  let x : Raw := .atom p.cut
  let erased : Raw := .app (.atom 6) x
  let run := fun y z => do
    let f ← s.signature.check s.goal (close p (apps (.atom 7) [x,y,z]))
    return Usage.run f [] == some []
  return run x erased == some true && run x x == some false &&
    run (.atom 5) erased == some false

-- For g {f x} (f x) the first subtree is erased. In the live subtree
-- the function consumes its slot before the argument consumes its own.
#guard Id.run do
  let src := "a : type\n%synth go : (a -o a) -o ({0 e : a} -> a -o a) -o a -o a\n"
  let some s := parse src | return false
  let some p := extract s | return false
  let x : Raw := .atom p.cut
  let f : Raw := .atom (p.cut+2)
  let fx : Raw := .app f x
  let run := fun y => do
    let t := apps (.atom (p.cut+1)) [fx,y]
    let u ← s.signature.check s.goal (close p t)
    let .bind (.bind (.bind body)) := u | failure
    return (← footprint body,Usage.run u [] == some [])
  return run fx == some ([1,2,0],true) && run x == some ([1,0],false) &&
    run (.app f fx) == some ([1,2,2,0],false)

#print axioms paid_calls
#print axioms replay

-- Count a fully applied source rule once, regardless of its arity.
-- This is different from the graph reader's binary application depth.
def callHeight : Raw → Nat
  | .app f x => max (callHeight f) (callHeight x + 1)
  | _ => 1

private theorem app_height (f : Raw) (ts : List Raw) (h : Nat) :
    callHeight (apps f ts) ≤ h+1 ↔ callHeight f ≤ h+1 ∧ ∀ x ∈ ts, callHeight x ≤ h := by
  induction ts generalizing f with
  | nil => simp [apps]
  | cons x xs ih =>
    rw [show apps f (x::xs) = apps (.app f x) xs from rfl,ih,callHeight]
    simp [Nat.max_le,and_assoc]

theorem Paid.height_le {rs : List Rule} {cut : Nat} (tree : Paid rs cut k h t xs) :
    callHeight (relabel cut t) ≤ h := by
  induction tree using Paid.rec
    (motive_2 := fun d _ ts _ _ => ∀ x ∈ ts.map (relabel cut), callHeight x ≤ d) with
  | node _ _ ih =>
    rw [relabel_apps,app_height]
    refine ⟨?_,ih⟩
    simp only [relabel]
    split <;> simp [callHeight]
  | nil => rename_i x mem; cases mem
  | cons _ _ hd tl =>
    rename_i x mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact hd
    · exact tl _ tail

private theorem split_reads {m q : Grade} {u v : Flow}
    (ok : reads m (.seq u (arg q v)) = some xs) :
    ∃ ys zs, reads m u = some ys ∧ reads (descend m q) v = some zs ∧ xs = ys ++ zs := by
  cases m with
  | zero => cases ok; exact ⟨[],[],rfl,by cases q <;> rfl,rfl⟩
  | one =>
    change footprint (.seq u (arg q v)) = some xs at ok
    simp [footprint,Option.bind_eq_some_iff] at ok
    obtain ⟨ys,a,zs,b,rfl⟩ := ok
    exact ⟨ys,zs,a,by cases q <;> exact b,rfl⟩
  | many =>
    change (if footprint (.seq u (arg q v)) = some [] then some [] else none) = some xs at ok
    split at ok
    · rename_i done
      cases ok
      simp [footprint,Option.bind_eq_some_iff] at done
      refine ⟨[],[],?_,?_,rfl⟩
      · simp [reads,arg,footprint,done.1]
      · cases q <;> simp_all [reads,arg,footprint,descend]
    · contradiction

-- Reconstruct a charged tree from the source grammar. The mode at a
-- child is forced by the actual grade and the context of its parent.
theorem calls_paid {u : Flow} (inside : ∀ r ∈ p.rules, r.head < p.cut)
    (call : Calls p k t u) (flow : reads m u = some xs) (fits : callHeight t ≤ h) :
    ∃ e, Paid (product p) p.cut (key m k) h e xs ∧ relabel p.cut e = t := by
  refine Calls.rec
    (motive_1 := fun k t u _ => ∀ m xs h, reads m u = some xs → callHeight t ≤ h →
      ∃ e, Paid (product p) p.cut (key m k) h e xs ∧ relabel p.cut e = t)
    (motive_2 := fun bs ts u v _ => ∀ m xs h, reads m v = some xs →
      (∀ t ∈ ts, callHeight t ≤ h) →
      ∃ front rest es, reads m u = some front ∧ xs = front ++ rest ∧
        PaidArgs (product p) p.cut h (bs.map (fun b => key (descend m b.1) b.2)) es rest ∧
        es.map (relabel p.cut) = ts)
    ?_ ?_ ?_ call m xs h flow fits
  · intro term init bs k ts v head args ih q ys d read room
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by
      rintro rfl
      have pos (a : Raw) : 0 < callHeight a := by cases a <;> simp [callHeight] <;> omega
      exact Nat.not_lt_of_ge room (pos _))
    obtain ⟨front,rest,es,start,eq,typed,done⟩ :=
      ih q ys d read ((app_height _ _ _).mp room).2
    obtain ⟨r,row,rfl,rfl,back,rfl⟩ := head.paid inside start
    rw [← (specialized_args q r).2] at typed
    subst ys
    exact ⟨_,.node row typed,by simp [specialize,relabel_apps,back,done]⟩
  · intro u q ys d read _
    exact ⟨ys,[],[],read,by simp,.nil,rfl⟩
  · intro q k x v bs ts u w _ _ hd tl m ys d read room
    obtain ⟨prev,rest,es,prior,eq,typed,done⟩ :=
      tl m ys d read (List.forall_mem_cons.mp room).2
    obtain ⟨front,cost,left,right,rfl⟩ := split_reads prior
    obtain ⟨e,tree,back⟩ := hd _ _ d right (List.forall_mem_cons.mp room).1
    exact ⟨front,cost ++ rest,e::es,left,by simpa only [List.append_assoc] using eq,
      .cons tree typed,by simp [back,done]⟩

#print axioms Paid.height_le
#print axioms calls_paid

-- A caller in the original grammar, checked under the original
-- signature. There are no mode indices, synthetic names or sites here.
def SourceCall (s : Source) (p : Spec) (body : Raw) : Prop :=
  ∃ u v, Calls p p.goal body u ∧
    s.signature.check s.goal (EventText.closeLams p.locals.length body) = some v ∧
    Usage.run v [] = some []

theorem source_iff {s : Source} (ok : extract s = some p) :
    SourceCall s p t ∧ callHeight t ≤ h ↔
      ∃ e xs, Paid (product p) p.cut (key .one p.goal) h e xs ∧
        xs.Perm (List.range p.locals.length) ∧ relabel p.cut e = t := by
  have inside : ∀ r ∈ p.rules, r.head < p.cut := fun _ mem => head_lt ok mem
  constructor
  · rintro ⟨⟨u,v,call,check,live⟩,room⟩
    rw [check_call ok call] at check
    cases check
    obtain ⟨ys,flow,perm⟩ := (usage_iff ok u).mp live
    obtain ⟨e,paid,back⟩ := calls_paid (m:=.one) inside call flow room
    exact ⟨e,ys,paid,perm,back⟩
  · rintro ⟨e,ys,paid,perm,rfl⟩
    obtain ⟨u,call,flow⟩ := paid_calls inside paid
    exact ⟨⟨_,_,call,check_call ok call,(usage_iff ok u).mpr ⟨ys,flow,perm⟩⟩,paid.height_le⟩

#print axioms source_iff
end No.LFRelative.Ground.Open
