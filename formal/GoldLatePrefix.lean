import GoldLateFold

/- Replay the strictly earlier coefficients in canonical order. The
   current stream and all later answers are absent from this lookup. -/
namespace No.GoldLateRecovery
open Encoding
open NativeAddress (scope row cell row_length weight_distinct)
open GoldLateRegistry (F Descriptor Frame weights)
open GoldLateRoles (Role Framing parse parse_iff)
open NativeProjection (Selection)
open NativeFri (Suite)
open PrimeField

def Agree (a b : Suite) (except : Bytes) :=
  ∀ input, input ≠ except → ∀ n, a.b3 input n = b.b3 input n

def before (msg : Bytes) : List Bytes → List Bytes
  | [] => []
  | x::xs => if x=msg then [] else x::before msg xs

def earlier (hash : Suite) (fuel : Nat) (s : Selection) (msg : Bytes) (msgs : List Bytes) :=
  ((before msg msgs).mapM (NativeFri.challenge hash fuel s.field)).toOption

variable {p : LinkedRetry.Parameters} {s : Selection} {fuel : Nat}
  {hash alt : Suite} {pin : Bytes} {t : NativeFri.Transcript s.field}
  {msgs : List Bytes} {ws : List (F s)} {msg : Bytes}

theorem earlier_all (read : msgs.mapM (NativeFri.challenge hash fuel s.field) = .ok ws)
    (other : msg ∉ msgs) (same : Agree alt hash msg) :
    earlier alt fuel s msg msgs = some ws := by
  suffices (before msg msgs).mapM (NativeFri.challenge alt fuel s.field) =
      msgs.mapM (NativeFri.challenge hash fuel s.field) by
    rw [earlier,this,read]; rfl
  clear read
  induction msgs with
  | nil => rfl
  | cons x xs ih =>
    have ne : x ≠ msg := fun eq => other (by simp [eq])
    have seen : msg ∉ xs := fun hit => other (List.mem_cons_of_mem _ hit)
    rw [before,if_neg ne,List.mapM_cons,List.mapM_cons,NativeFri.challenge_eq (same x ne),ih seen]

theorem weight_msg {f : Frame s} {prior : List (F s)} {d : Descriptor p}
    (mem : d ∈ weights p fuel f prior msgs ws) : d.msg ∈ msgs := by
  induction msgs generalizing prior ws with
  | nil => simp [weights] at mem
  | cons x xs ih =>
    cases ws with
    | nil => simp [weights] at mem
    | cons b bs =>
      rw [weights,List.mem_cons] at mem
      rcases mem with rfl|later
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih later)

theorem earlier_weight {f : Frame s} {prior : List (F s)} {d : Descriptor p}
    (read : msgs.mapM (NativeFri.challenge hash fuel s.field) = .ok ws)
    (distinct : msgs.Nodup) (mem : d ∈ weights p fuel f prior msgs ws)
    (same : Agree alt hash d.msg) :
    ∃ got, earlier alt fuel s d.msg msgs = some got ∧
      d = ⟨s,d.msg,.weight f (prior ++ got) fuel⟩ := by
  induction msgs generalizing ws prior with
  | nil => simp [weights] at mem
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    cases head : NativeFri.challenge hash fuel s.field x with
    | error => rw [head] at read; contradiction
    | ok b =>
      rw [head] at read
      cases tail : xs.mapM (NativeFri.challenge hash fuel s.field) with
      | error => rw [tail] at read; contradiction
      | ok bs =>
        rw [tail] at read
        cases read
        rw [List.nodup_cons] at distinct
        rw [weights,List.mem_cons] at mem
        rcases mem with rfl|next
        · refine ⟨[],?_,by rw [List.append_nil]⟩
          simp [earlier,before]; rfl
        have later := weight_msg next
        obtain ⟨got,eq,out⟩ := ih tail distinct.2 next
        have ne : x ≠ d.msg := fun e => distinct.1 (e.symm ▸ later)
        unfold earlier at eq
        cases l : (before d.msg xs).mapM (NativeFri.challenge alt fuel s.field) with
        | error => rw [l] at eq; contradiction
        | ok vs =>
          rw [l] at eq
          cases eq
          refine ⟨b::got,?_,by simpa only [List.append_assoc,List.singleton_append] using out⟩
          rw [earlier,before,if_neg ne,List.mapM_cons,NativeFri.challenge_eq (same x ne),head,l]
          rfl

theorem common_mark {M : Modulus} {t : NativeFri.Transcript M} {b : Bytes}
    (mem : b ∈ GoldLateAgenda.common pin t) : b[3]? = some 97 ∨ b[3]? = some 113 := by
  rcases List.mem_cons.mp mem with rfl|later
  · exact .inl rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp later
  exact .inr rfl

theorem common_distinct {M : Modulus} {t : NativeFri.Transcript M} (good : Framing pin t) :
    (GoldLateAgenda.common pin t).Nodup := by
  have eq : GoldLateAgenda.common pin t = GoldLateAgenda.quotient t ::
      (List.range 15).map (fun i => (NativeAddress.Address.weight (scope pin t.header t.shift)
        (row t.claim) i).bytes) := by
    unfold GoldLateAgenda.common
    congr 1
  rw [eq]
  apply List.nodup_cons.mpr
  refine ⟨?_,weight_distinct good.valid (row_length t.claim)⟩
  intro bad
  obtain ⟨i,_,eq⟩ := List.mem_map.mp bad
  have ne : (some (113:UInt8)) ≠ some 97 := by decide
  exact ne (congrArg (fun b : Bytes => b[3]?) eq)

theorem extra_distinct (pre : Bytes) : (GoldLateAgenda.extra pre).Nodup := by
  let suffixes : List Bytes :=
    [[0,0],[0,1],[0,2],[1,0],[1,1],[1,2],[2,0],[2,1],[2,2]]
  change (suffixes.map (fun bs => pre ++ bs)).Nodup
  apply List.pairwise_map.mpr
  exact (show suffixes.Nodup by decide).imp (fun h eq => h (List.append_cancel_left eq))

theorem joined_distinct (good : Framing pin t) {pre : Bytes} (tag : pre[3]? = some 103) :
    (GoldLateAgenda.common pin t ++ GoldLateAgenda.extra pre).Nodup := by
  refine List.nodup_append.mpr ⟨common_distinct good,extra_distinct pre,?_⟩
  rintro b hit _ extra rfl
  have len : 3 < pre.length := (List.getElem?_eq_some_iff.mp tag).choose
  obtain ⟨_,_,later⟩ := List.mem_flatMap.mp extra
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp later
  have cases := common_mark hit
  rw [List.getElem?_append_left len,tag] at cases
  contradiction

#print axioms earlier_weight
#print axioms joined_distinct
end No.GoldLateRecovery
