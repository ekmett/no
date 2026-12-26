import GoldRegistry

/- A candidate counter refers only to the bits root, salt context
   and pin. It does not refer to any late or helper oracle. -/
namespace No.GoldCandidateRegistry
open GoldAgenda GoldJournal GoldLink
open GoldProtocol (Mode)
open NativeRaw (Support)
open PriorFixation (Pin Counter)
open Encoding (Bytes)

structure Descriptor (m : Mode) (P : Record.Plan) where
  fit : Fit m P
  root : Pin
  nonce : Bytes
  pin : Pin
  counter : Counter

variable {m : Mode} {P : Record.Plan}

def inputs (d : Descriptor m P) : Support :=
  [(.shake,PriorFixation.projection d.pin d.counter)]

def roots (d : Descriptor m P) := [d.root]

noncomputable def first (d : Descriptor m P) (tree : Tree) : GoldSample.First GoldCubic.E :=
  fun i x => GoldCubic.embed
    (GoldTables.fixed (m.saltNonce d.nonce) .bits GoldMerkle.early (width m P)
      d.fit tree d.root x i)

noncomputable def added (d : Descriptor m P) (tree : Tree) (r : Reply) : Cache (params m P) :=
  [GoldFirst.candidate (params m P) (GoldFirstDecode.suite r) (exp m P (first d tree))
    d.pin d.counter]

theorem stable (d : Descriptor m P) (tree : Tree) (r : Reply) (later : Tree)
    (decl : ∀ root ∈ roots d, MerklePrefix.Event.declare root ∈ tree) :
    added d (later ++ tree) r = added d tree r := by
  have eq : first d (later ++ tree) = first d tree := by
    funext i x
    rw [first,first,GoldTables.stable (decl _ List.mem_cons_self) later]
  rw [added,added,eq]

def requests (fit : Fit m P) (v : View) : List (Descriptor m P) :=
  (List.range (v.run.late.sel.counter+1)).map fun i =>
    ⟨fit,NativeMerkle.pin v.frame.early,v.frame.nonce,NativeMerkle.pin v.run.pin,Fin.ofNat _ i⟩

theorem covered (fit : Fit m P) (v : View) (hash : NativeFri.Suite) (tree : Tree)
    (a : Draw (params m P))
    (hit : a ∈ GoldFirst.candidates (params m P) hash
      (exp m P (oracle m P fit (GoldTableHistory.prefixes tree) v.frame))
      (NativeMerkle.pin v.run.pin) v.run.late.sel) :
    ∃ d ∈ requests fit v, a ∈ added d tree (observe (fun _ : Unit => hash) (inputs d) ()) := by
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
  refine ⟨_,List.mem_map.mpr ⟨i,mem,rfl⟩,?_⟩
  rw [added,GoldFirstDecode.candidate_read _ _ _ (by exact List.mem_cons_self)]
  exact List.mem_cons_self

theorem reader (d : Descriptor m P) (tree : Tree) {cache : Cache (params m P)} {fuel : Nat}
    {z rest : List LinkedRetry.Stage}
    (new : GoldReaders.FreshKey cache (GoldFirstDecode.key d.pin d.counter))
    (spent : z.Perm (.candidate::rest)) :
    GoldReaders.Reader fuel cache z (inputs d)
      (fun r => added d tree r ++ cache) (fun _ => rest) :=
  .candidate d.pin d.counter (exp m P (first d tree)) new spent

#print axioms stable
#print axioms covered
#print axioms reader
end No.GoldCandidateRegistry
