import GoldReaders

/- A registry programs reads with finite descriptors. The script
   supplies the root declarations and serialized inputs. The registry
   supplies the typed challenge interpretation at the time of issue. -/
namespace No.GoldRegistry
open Classical GoldJournal GoldScript GoldAgenda
open NativeRaw (Support)
open LinkedRetry (Parameters Stage)
open NativeWorld (Tape hashes pool xof)
open Encoding (Bytes)

structure Registry (p : Parameters) (I : Type) where
  inputs : I → Support
  roots : I → List MerklePrefix.Pin
  added : I → Tree → Reply → Cache p
  stable : ∀ i tree a later, (∀ root ∈ roots i, MerklePrefix.Event.declare root ∈ tree) →
    added i (later ++ tree) a = added i tree a

-- A reuse refers to the original registration. It neither takes
-- another first-issue step nor changes the interpretation of a key.
inductive Script (I : Type) where
  | send (proofs : List Bytes)
  | declare (root : MerklePrefix.Pin) (next : Script I)
  | issue (id : I) (left : Reply → List Stage) (next : Reply → Script I)

variable {p : Parameters} {I : Type} (reg : Registry p I)

def write (id : I) (x : State p) (a : Reply) := reg.added id x.tree a ++ x.cache

def compile : Script I → State p → Program p
  | .send proofs,_ => .send proofs
  | .declare root next,x => .declare root
      (compile next {x with tree := .declare root :: x.tree})
  | .issue id left next,x =>
    .openGroup (reg.inputs id) (write reg id x) left (fun a =>
      compile (next a) (advance x (reg.inputs id) (write reg id x) a))

noncomputable def response (ω : Tape) (id : I) := observe hashes (reg.inputs id) ω

noncomputable def registered (ω : Tape) : Script I → List I
  | .send _ => []
  | .declare _ next => registered ω next
  | .issue id _ next => id :: registered ω (next (response reg ω id))

-- This trace needs only the stream names, byte outputs and root
-- declarations. It is independent of the semantic interpretation.
noncomputable def events (ω : Tape) : Script I → Tree → Tree
  | .send _,tree => tree
  | .declare root next,tree => events ω next (.declare root :: tree)
  | .issue id _ next,tree =>
    let a := response reg ω id
    events ω (next a) (extend a (reg.inputs id) tree)

def Ordered (ω : Tape) : Script I → Tree → Prop
  | .send _,_ => True
  | .declare root next,tree => Ordered ω next (.declare root :: tree)
  | .issue id _ next,tree =>
    let a := response reg ω id
    (∀ root ∈ reg.roots id, MerklePrefix.Event.declare root ∈ tree) ∧
    Ordered ω (next a) (extend a (reg.inputs id) tree)

variable {ω : Tape} {prog : Script I} {x : State p} {tree : Tree}

private theorem grows (keys : Support) (a : Reply) (tree : Tree) :
    ∃ later, extend a keys tree = later ++ tree := by
  induction keys generalizing tree with
  | nil => exact ⟨[],rfl⟩
  | cons k keys ih =>
    obtain ⟨g,msg⟩ := k
    cases g with
    | shake => exact ih tree
    | blake =>
      let e := MerklePrefix.Event.digest msg (NativeMerkle.pin (a .blake msg 32))
      obtain ⟨later,eq⟩ := ih (e :: tree)
      exact ⟨later ++ [e],by rw [List.append_assoc]; exact eq⟩

-- Every stored draw keeps its full interpretation. Even a much
-- later replay can therefore use the issuer's actual cached answer.
theorem persistent (ordered : Ordered reg ω prog x.tree) :
    let final := (execute ω (compile reg prog x) x).1
    final.tree = events reg ω prog x.tree ∧
    (∃ later, final.tree = later ++ x.tree) ∧
    x.cache ⊆ final.cache ∧
    ∀ id ∈ registered reg ω prog, reg.added id final.tree (response reg ω id) ⊆ final.cache := by
  induction prog generalizing x with
  | send => exact ⟨rfl,⟨[],rfl⟩,List.Subset.refl _,fun _ hit => by contradiction⟩
  | declare root next ih =>
    obtain ⟨same,⟨later,eq⟩,sub,entries⟩ := ih (x:={x with tree := .declare root :: x.tree}) ordered
    refine ⟨same,⟨later ++ [.declare root],?_⟩,sub,entries⟩
    rw [List.append_assoc]
    exact eq
  | issue id left next ih =>
    let a := response reg ω id
    let y := advance x (reg.inputs id) (write reg id x) a
    let out := (execute ω (compile reg (next a) y) y).1
    obtain ⟨roots,remaining⟩ := ordered
    obtain ⟨same,⟨later,eq⟩,sub,entries⟩ := ih a (x:=y) remaining
    obtain ⟨front,more⟩ := grows (reg.inputs id) a x.tree
    have extendsTree : out.tree = later ++ front ++ x.tree := by
      rw [List.append_assoc,← more]
      exact eq
    refine ⟨same,⟨_,extendsTree⟩,?_,?_⟩
    · exact fun _ hit => sub (List.mem_append_right _ hit)
    intro d hit
    change reg.added d out.tree (response reg ω d) ⊆ out.cache
    rcases List.mem_cons.mp hit with rfl | prev
    · rw [extendsTree,reg.stable _ _ _ _ roots]
      exact fun _ present => sub (List.mem_append_left _ present)
    exact entries d prev

private theorem lookup {d : Draw p} (unique : (x.cache.map Draw.key).Nodup)
    (present : d ∈ x.cache) : GoldFiles.fetch x d.key = some d := by
  unfold GoldFiles.fetch
  generalize x.cache = xs at *
  induction xs with
  | nil => contradiction
  | cons e xs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rw [List.find?_cons]
    rcases List.mem_cons.mp present with rfl | old
    · simp
    have diff : e.key ≠ d.key := fun eq => unique.1
      (List.mem_map.mpr ⟨d,old,eq.symm⟩)
    simp [diff,ih unique.2 old]

variable {support : Support} {horizon fuel D R : Nat} {z : List Stage}

private theorem unique (code : Program p)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon) (den : p.N = Goldilocks.p^3)
    (schedule : ∀ ω ∈ pool support horizon, GoldReaders.Scheduled fuel support ω code (start _) D R z)
    (mem : ω ∈ pool support horizon) : ((state code ω).cache.map Draw.key).Nodup := by
  have game := GoldScript.realize (final:=state code) (release:=fun _ _ => True) code
    (GoldBlind.Scoped.start hashes (pool support horizon))
    (fun w h => GoldReaders.legal fit room den (schedule w h))
    (fun _ _ => rfl) (fun _ _ => trivial)
  exact (released game (by simp [start]) mem).2

theorem fetch (fit : fuel ≤ horizon) (room : 256 ≤ horizon) (den : p.N = Goldilocks.p^3)
    (schedule : ∀ ω ∈ pool support horizon, GoldReaders.Scheduled fuel support ω
      (compile reg prog (start p)) (start p) D R z)
    (mem : ω ∈ pool support horizon) (order : Ordered reg ω prog [])
    (id : I) (hit : id ∈ registered reg ω prog) :
    let x := state (compile reg prog (start p)) ω
    ∀ d ∈ reg.added id x.tree (response reg ω id), GoldFiles.fetch x d.key = some d :=
  fun _ present => lookup (unique _ fit room den schedule mem)
    ((persistent reg (x:=start p) order).2.2.2 id hit present)

#print axioms persistent
#print axioms fetch
end No.GoldRegistry
