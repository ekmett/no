import GoldNativeInputs
import GoldLocal

/- A selected member and its two native roots determine the next
   outside request. Later requests are charged only along the actual
   sequence of successful draws. -/
namespace No.GoldNativeCost
open Encoding (Bytes)
open NativeWorld (Tape pool hashes xof)
open NativeRaw (Support Agree)
open NativeProjection (Selection select)
open MerklePrefix (Pin)
open GoldPlain (Source Data height shift)
open GoldLateHonest (header)
open GoldPlainPins (value)
open GoldRoleSeparation (Issued)
open GoldNativeInputs
open LinkedComplete (Field)
open GoldLocal (Space)
open Distance (count)
noncomputable section

variable {P : Record.Plan} {support : Support} {horizon : Nat}
    (src : Source P) (d : Data P) (b : Pin)

private structure Fixed (x : Tape) (s : Selection) (p t : Bytes) : Prop where
  key : p = value src d b x
  selected : select (hashes x) (value src d b x) = some s
  bound : GoldLate.binding (hashes x) (GoldPlain.raw (hashes x) src)
    (GoldPlain.compiled (hashes x) P) (value src d b x) (GoldRequest.active P) 0
    (GoldRequest.payload P) (GoldPlainLate.initial (hashes x) (value src d b x) d s) = some t

private theorem unique {x a s p q t v}
    (left : Fixed src d b x a p t) (right : Fixed src d b x s q v) :
    a = s ∧ p = q ∧ t = v := by
  obtain rfl := Option.some.inj (left.selected.symm.trans right.selected)
  exact ⟨rfl,left.key.trans right.key.symm,Option.some.inj (left.bound.symm.trans right.bound)⟩

private theorem sizes {x s p t} (h : Fixed src d b x s p t) :
    p.length = 32 ∧ t.length = 32 := by
  have proper : NativeMerkle.Proper (hashes x) := fun msg => (xof x).size .blake msg 32
  obtain ⟨v,bind,len⟩ := GoldLate.binding_total (hashes x) proper
    (GoldPlain.raw (hashes x) src) (GoldPlain.compiled (hashes x) P) (value src d b x)
    (GoldRequest.active P) 0 (GoldRequest.payload P)
    (GoldPlainLate.initial (hashes x) (value src d b x) d s)
  obtain rfl := Option.some.inj (h.bound.symm.trans bind)
  exact ⟨by rw [h.key]; exact proper _,len⟩

private theorem stable {x y s p t m} (h : Fixed src d b x s p t) (role : Issued .late m)
    (eq : Agree (hashes x) (hashes y) .blake m 0) : Fixed src d b y s p t :=
  ⟨h.key.trans (GoldPlainStable.value src d b (.inl role) eq),
   (GoldPlainStable.selection src d b (.inl role) eq).symm.trans h.selected,
   (GoldPlainStable.binding src d b s (.inl role) eq).symm.trans h.bound⟩

private inductive Stage where
  | mix (i : Nat)
  | scalar
  | fold (i : Nat)

private def Reached (k : Stage) (x : Tape) (s : Selection) (p t : Bytes) (u : Field s)
    (m : Bytes) : Prop :=
  let mix := NativeFri.mix (hashes x) 256 s.field p (header t (height P)) (shift P s) (d.trace s u)
  match k with
  | .mix i => m = weight d s p t u i
  | .scalar => ∃ ws, mix = .ok ws ∧ m = quotient d s t u
  | .fold i => ∃ ws c, mix = .ok ws ∧
    GoldLate.quotientWeight (hashes x) 256 (GoldPlainLate.before P s t (d.trace s u) u ws) = some c ∧
    (requests d x s p t u ws c)[i]? = some m

private def Path (k : Stage) (x : Tape) (s : Selection) (m : Bytes) :=
  ∃ p t, Fixed src d b x s p t ∧ ∃ u,
    NativeFri.outsidePoint (hashes x) 256 s.field p (header t (height P)) (shift P s) = .ok u ∧
    Reached d k x s p t u m

private theorem determined (k : Stage) {x a s m n}
    (left : Path src d b k x a m) (right : Path src d b k x s n) :
    a = s ∧ m = n := by
  obtain ⟨p,t,first,u,point,hm⟩ := left
  obtain ⟨q,v,second,w,point',hn⟩ := right
  obtain ⟨rfl,rfl,rfl⟩ := unique src d b first second
  obtain rfl := Except.ok.inj (point.symm.trans point')
  refine ⟨rfl,?_⟩
  cases k with
  | mix => exact hm.trans hn.symm
  | scalar =>
    obtain ⟨_,_,rfl⟩ := hm
    obtain ⟨_,_,rfl⟩ := hn
    rfl
  | fold =>
    obtain ⟨ws,c,mix,draw,read⟩ := hm
    obtain ⟨ws',c',mix',draw',read'⟩ := hn
    obtain rfl := Except.ok.inj (mix.symm.trans mix')
    obtain rfl := Option.some.inj (draw.symm.trans draw')
    exact Option.some.inj (read.symm.trans read')

private theorem independent (k : Stage) {x s m} (hit : Path src d b k x s m) :
    m.length ≤ 8192 ∧
      ∀ y, Agree (hashes x) (hashes y) .blake m 0 → Path src d b k y s m := by
  obtain ⟨p,t,first,u,point,here⟩ := hit
  obtain ⟨hp,ht⟩ := sizes src d b first
  suffices Issued .late m ∧ 156 < m.length ∧ m.length ≤ 8192 ∧
      ∀ y, Agree (hashes x) (hashes y) .blake m 0 → Reached d k y s p t u m by
    obtain ⟨role,long,short,keep⟩ := this
    exact ⟨short,fun y same =>
      ⟨p,t,stable src d b first role same,u,(outside_eq hp ht P s long same).symm.trans point,
        keep y same⟩⟩
  cases k with
  | mix i =>
    change m = weight d s p t u i at here
    subst m
    have len := weight_size hp ht d s u i
    exact ⟨weight_role ..,by omega,by omega,fun _ _ => rfl⟩
  | scalar =>
    obtain ⟨ws,mix,rfl⟩ := here
    have len := quotient_size ht d s u
    exact ⟨quotient_role ..,by omega,by omega,fun _ same =>
      ⟨ws,(mix_eq hp ht d s u (by omega) same).symm.trans mix,rfl⟩⟩
  | fold i =>
    obtain ⟨ws,c,mix,draw,read⟩ := here
    obtain ⟨role,long,short,constant⟩ := request hp ht d read
    refine ⟨role,by omega,short,fun y same => ⟨ws,c,?_,?_,constant y same⟩⟩
    · exact (mix_eq hp ht d s u (by omega) same).symm.trans mix
    · exact (quotient_eq ht d s u ws (by omega) same).symm.trans draw

private def outside (x : Tape) :=
  ∃ s p t, Fixed src d b x s p t ∧ ∃ e,
    NativeFri.outsidePoint (hashes x) 256 s.field p (header t (height P)) (shift P s) = .error e

private def failed (k : Stage) (x : Tape) :=
  ∃ s m, Path src d b k x s m ∧ ∃ e, NativeFri.challenge (hashes x) 256 s.field m = .error e

private def stages :=
  (List.range 15).map Stage.mix ++ .scalar :: (List.range 16).map Stage.fold

private theorem error_of_none {A B : Type} {v : Except A B} (h : v.toOption = none) :
    ∃ e, v = .error e := by
  cases v with
  | error e => exact ⟨e,rfl⟩
  | ok => contradiction

private theorem cover (x : Tape) (stop : GoldLocal.Native src d b x) :
    outside src d b x ∨ ∃ k ∈ stages, failed src d b k x := by
  let p := value src d b x
  obtain ⟨s,sel,t,binding,rest⟩ := stop
  have fixed : Fixed src d b x s p t := ⟨rfl,sel,binding⟩
  rcases rest with err | err | ⟨u,point,mixed⟩
  · exact .inl ⟨s,p,t,fixed,_,err⟩
  · exact .inl ⟨s,p,t,fixed,_,err⟩
  right
  rcases mixed with err | ⟨ws,mix,next⟩
  · unfold NativeFri.mix at err
    obtain ⟨i,mem,draw⟩ := GoldEnvelope.map_error err
    exact ⟨.mix i,List.mem_append_left _ (List.mem_map_of_mem mem),s,weight d s p t u i,
      ⟨p,t,fixed,u,point,rfl⟩,.exhausted,draw⟩
  rcases next with err | ⟨c,draw,_,m,mem,bad⟩
  · refine ⟨.scalar,List.mem_append_right _ List.mem_cons_self,s,quotient d s t u,
      ⟨p,t,fixed,u,point,ws,mix,rfl⟩,?_⟩
    change (NativeFri.challenge (hashes x) 256 s.field (quotient d s t u)).toOption = none at err
    exact error_of_none err
  · obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    have inside := Nat.lt_of_lt_of_le hi (requests_length d x s p t u ws c)
    refine ⟨.fold i,List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_range.mpr inside))),s,m,
      ⟨p,t,fixed,u,point,ws,c,mix,draw,?_⟩,.exhausted,bad⟩
    exact List.getElem?_eq_some_iff.mpr ⟨hi,eq⟩

private theorem union {A B : Type} (xs : List A) (f : B → A → Prop)
    (each : ∀ i, 2^256 * count xs (f i) ≤ xs.length) (ks : List B) :
    2^256 * count xs (fun x => ∃ i ∈ ks, f i x) ≤ ks.length * xs.length := by
  induction ks with
  | nil =>
    rw [Distance.count_zero (by simp),List.length_nil,Nat.zero_mul,Nat.mul_zero]
    exact Nat.le_refl _
  | cons k ks ih =>
    have step : count xs (fun x => ∃ i ∈ k::ks, f i x) ≤
        count xs (f k) + count xs (fun x => ∃ i ∈ ks, f i x) := by
      refine Nat.le_trans (Distance.mono ?_) (Distance.union xs)
      rintro x _ ⟨i,mem,bad⟩
      rcases List.mem_cons.mp mem with rfl | here
      · exact .inl bad
      · exact .inr ⟨i,here,bad⟩
    apply Nat.le_trans (Nat.mul_le_mul_left _ step)
    rw [Nat.mul_add,List.length_cons,Nat.succ_mul ks.length xs.length,Nat.add_comm _ xs.length]
    exact Nat.add_le_add (each k) ih

theorem bound (space : Space support horizon) (src : Source P) (d : Data P) (b : Pin) :
    2^256 * count (pool support horizon) (GoldLocal.Native src d b) ≤
      35 * (pool support horizon).length := by
  let xs := pool support horizon
  have out : 2^256 * count xs (outside src d b) ≤ 3*xs.length :=
    GoldLocal.outside space d (Fixed src d b) (unique src d b)
      (fun {_ _ s p t i} h _ same =>
        stable src d b h (point_role P s p t i) same) (sizes src d b)
  have each (k : Stage) : 2^256 * count xs (failed src d b k) ≤ xs.length :=
    GoldLocal.field space (Path src d b k) (determined src d b k)
      (fun hit => (independent src d b k hit).2 _) (fun hit => (independent src d b k hit).1)
  have step : count xs (GoldLocal.Native src d b) ≤
      count xs (outside src d b) + count xs (fun x => ∃ k ∈ stages, failed src d b k x) :=
    Nat.le_trans (Distance.mono (fun x _ => cover src d b x)) (Distance.union xs)
  refine Nat.le_trans (Nat.mul_le_mul_left _ step) ?_
  rw [Nat.mul_add,show 35 = 3 + stages.length by decide,Nat.add_mul]
  exact Nat.add_le_add out (union xs _ each stages)

#print axioms bound
end
end No.GoldNativeCost
