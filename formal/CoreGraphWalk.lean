import CoreGraphBound
import LFRelativeSearch
import RoutingResult

/- A checked Core caller retains every binder and argument during
   conversion to the de Bruijn graph syntax. -/
namespace No.CoreGraph
set_option autoImplicit false
open Core EventText LFProducer
open Recovery (walk additive)
open Index.Dimensions (next join)

variable {h : Header} {s : Signature} {e : Evidence} {a : Ty}

private theorem size_map {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,found,rfl⟩ := ok
    exact Nat.succ_inj.mpr (ih found)

theorem declarations (ok : core h = some s) : s.globals.length = h.objects.length := by
  simp [core,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,done,_,_,rfl⟩ := ok
  simpa [Signature.globals] using (size_map done).symm

private theorem dim_pos (x : Evidence) : 0 < (dim x).1 ∧ 0 < (dim x).2 := by
  cases x <;> simp [dim,next,join]

private theorem walk_full {globals locals : Ctx} {fuel depth : Nat}
    (count : globals.length = h.objects.length)
    (normal : Normal e) (typed : check (locals ++ globals) a e = true)
    (room : (dim e).1 ≤ fuel) (high : (dim e).2 ≤ depth) :
    ∃ t, walk additive depth fuel locals.length e = some (t,fuel-(dim e).1) ∧
      Plain h locals.length t ∧ ∀ k, CoreReduct.extent [] k t = dim e := by
  induction e generalizing a locals fuel depth <;> try contradiction
  all_goals
    have pos : 0 < fuel ∧ 0 < depth := ⟨Nat.lt_of_lt_of_le (dim_pos _).1 room,Nat.lt_of_lt_of_le (dim_pos _).2 high⟩
    obtain ⟨height,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos.2)
    obtain ⟨roomLeft,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos.1)
  case var j =>
    have whereJ : (locals ++ globals)[j]? = some a := of_decide_eq_true typed
    have hi := (List.getElem?_eq_some_iff.mp whereJ).choose
    rw [List.length_append,count] at hi
    by_cases localIndex : j < locals.length
    · refine ⟨.var j,by simp [Recovery.walk,additive,Recovery.core,localIndex,dim],.var localIndex,?_⟩
      intro k; simp [CoreReduct.extent,dim]
    exact ⟨.atom (objectKey (j-locals.length)),by simp [Recovery.walk,additive,Recovery.core,localIndex,dim],
      .global (by omega),fun _ => rfl⟩
  case lam body ih =>
    cases a <;> try contradiction
    rename_i a b q
    simp only [dim,next] at room high
    obtain ⟨t,read,part,extent⟩ := ih (locals:=a::locals) (a:=b)
      (fuel:=roomLeft) (depth:=height) normal typed (by omega) (by omega)
    refine ⟨.lam t,?_,.lam part,?_⟩
    · rw [List.length_cons] at read
      simp [Recovery.walk,additive,Recovery.core,read,dim,next]
    intro k
    simp [CoreReduct.extent,extent,dim]
  case app q dom f x hf hx =>
    simp only [dim,join] at room high
    obtain ⟨tf,rf,pf,ef⟩ := hf (fuel:=roomLeft) (depth:=height) (a:=.arr dom a q)
      (locals:=locals) normal.2.1 (Bool.and_eq_true_iff.mp typed).1 (by omega) (by omega)
    obtain ⟨tx,rx,px,ex⟩ := hx (fuel:=roomLeft-(dim f).1) (depth:=height) (a:=dom)
      (locals:=locals) normal.2.2 (Bool.and_eq_true_iff.mp typed).2 (by omega) (by omega)
    refine ⟨.app tf tx,?_,.app pf px,?_⟩
    · simp [Recovery.walk,additive,Recovery.core,rf,rx,dim,join,Nat.sub_sub]
    intro k
    simp [CoreReduct.extent,ef,ex,dim]
  case pair x y hx hy =>
    cases a <;> try contradiction
    rename_i a b
    simp only [dim,join] at room high
    obtain ⟨tx,rx,px,ex⟩ := hx (fuel:=roomLeft) (depth:=height) (a:=a)
      (locals:=locals) normal.1 (Bool.and_eq_true_iff.mp typed).1 (by omega) (by omega)
    obtain ⟨ty,ry,py,ey⟩ := hy (fuel:=roomLeft-(dim x).1) (depth:=height) (a:=b)
      (locals:=locals) normal.2 (Bool.and_eq_true_iff.mp typed).2 (by omega) (by omega)
    refine ⟨.pair tx ty,?_,.pair px py,?_⟩
    · simp [Recovery.walk,additive,rx,ry,dim,join,Nat.sub_sub]
    intro k
    simp [CoreReduct.extent,ex,ey,dim]
  case fst b p ih =>
    simp only [dim,next] at room high
    obtain ⟨t,read,part,extent⟩ := ih (a:=.both a b)
      (locals:=locals) (fuel:=roomLeft) (depth:=height) normal.2 typed (by omega) (by omega)
    exact ⟨.proj true t,by simp [Recovery.walk,additive,read,dim,next],.proj part,
      fun k => by simp [CoreReduct.extent,extent,dim]⟩
  case snd b p ih =>
    simp only [dim,next] at room high
    obtain ⟨t,read,part,extent⟩ := ih (a:=.both b a)
      (locals:=locals) (fuel:=roomLeft) (depth:=height) normal.2 typed (by omega) (by omega)
    exact ⟨.proj false t,by simp [Recovery.walk,additive,read,dim,next],.proj part,
      fun k => by simp [CoreReduct.extent,extent,dim]⟩

theorem walked {r : Routing.Rule (Routing.outer s.globals) s.target.ty}
    (parsed : core h = some s) (made : Applications.derive s = some r)
    (mem : Routing.Member r e) :
    ∃ t, Recovery.walk additive 256 32768 0 e = some (t,32768-(dim e).1) ∧
      Plain h 0 t ∧ Normal e ∧ check s.globals s.target.ty e = true ∧
      (CoreReduct.dimensions t).1 ≤ 16384 ∧ (CoreReduct.dimensions t).2 ≤ 256 := by
  obtain ⟨normal,size,high⟩ := derived made mem
  have typed := mem.check
  have ctx : Routing.types (Routing.outer s.globals) = s.globals := by
    simp [Routing.types,Routing.outer,Function.comp_def]
  rw [ctx] at typed
  obtain ⟨raw,read,p,eq⟩ := walk_full (locals:=[]) (a:=s.target.ty) (fuel:=32768)
    (declarations parsed) normal typed (by omega) high
  refine ⟨raw,read,p,normal,typed,?_⟩
  rw [CoreReduct.dimensions,eq]
  exact ⟨size,high⟩

theorem selected {source path : String} {old : Applications.Target source path}
    {s : Signature} {parsed} {c : Applications.Compiler source s} {fuel : Nat}
    (chosen : old.program = .core s parsed c) (route : c.route.isSome)
    (proposal : Routing.Proposal.propose (c.route.get route).val fuel = some e) :
    ∃ t, Recovery.walk additive 256 32768 0 e = some (t,32768-(dim e).1) ∧
      Plain old.header 0 t ∧ Normal e ∧ check s.globals s.target.ty e = true ∧
      (CoreReduct.dimensions t).1 ≤ 16384 ∧ (CoreReduct.dimensions t).2 ≤ 256 := by
  have built := old.built
  rw [chosen] at built
  exact walked parsed (Applications.route_derived built route) (Routing.Proposal.proposed proposal).1

#print axioms walked
#print axioms selected
end No.CoreGraph
