/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step16.CpfApi
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step16.RkModel
public import Library.ParkingComplex.Step16.RkVertex
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step4.RelPreds
public import Library.ParkingComplex.Step4.RelChain
public import Library.ParkingComplex.Step5.CC

@[expose] public section

/-!
# The complex `CPF(W)` and the complexes of invariant faces

HAND PROOF. The file collects the first properties of three complexes; the proofs are in the other
files of this folder. (1) `CPF(W)` and the cluster complex are simplicial complexes, `W` acts on
`CPF(W)`, and the vertices of a face have different roots. (2) For a complex `Y` and a map `T` of
its vertices, an atom is a minimal non-empty `T`-invariant face, and the faces of the complex
`O_T(Y)` are the sets of atoms whose union is a face of `Y`. Taking the union is a bijection from
the faces of `O_T(Y)` to the `T`-invariant faces of `Y` (`orbitC_faces`), and the vertices of
`O_T(Y)` are the atoms. (3) `K(F, w)` is `O_T(CPF(W))` for the map `T` that is `w` followed by the
reflection `F`; so it is a complex. The clause `root_Rx_Sx` is true by the definitions.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F16

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section API

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i := by
  exact CpfApi.mem_aPos cs a

theorem gammaC_isComplex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∅ ∈ gammaC χ ∧ ∀ s ∈ gammaC χ, ∀ t, t ⊆ s → t ∈ gammaC χ := by
  exact CpfApi.gammaC_isComplex cs χ

theorem cpf_isComplex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    IsComplex (cpf cs χ) := by
  exact CpfApi.cpf_isComplex cs χ

theorem singleton_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : CPFVtx B) :
    {v} ∈ cpf cs χ ↔
      v.root ∈ aPos cs ∧ ∃ u : W, v.pt = CoxeterSystem.geometricRepresentation cs u (xv χ v.root) := by
  exact CpfApi.singleton_mem_cpf cs χ v

theorem cpf_face_subset_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ s ∈ cpf cs χ, s ⊆ verts (cpf cs χ) := by
  intro s hs v hv
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨s, hs, hv⟩, (cpf_isComplex cs χ).2 s hs {v} (Finset.singleton_subset_iff.mpr hv)⟩

theorem cpf_root_injOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ s ∈ cpf cs χ, ∀ v ∈ s, ∀ v' ∈ s, v.root = v'.root → v = v' := by
  exact CpfApi.cpf_root_injOn cs χ

theorem act_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ s ∈ cpf cs χ, ∀ u : W, s.image (act cs u) ∈ cpf cs χ := by
  exact CpfApi.act_mem_cpf cs χ

theorem root_Rx_Sx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (v : CPFVtx B) :
    (Rx χ v).root = Rphi χ v.root ∧ (Sx χ v).root = Sphi χ v.root ∧
      (SRx χ v).root = Sphi χ (Rphi χ v.root) := by
  exact ⟨rfl, rfl, rfl⟩

end API

section OrbitAPI

variable {V : Type*} [LinearOrder V]

theorem orbitC_isComplex (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) :
    IsComplex (orbitC Y T) := by
  exact OrbitApi.orbitC_isComplex Y T hY

theorem atoms_spec (Y : Finset (Finset V)) (T : V → V) :
    ∀ a ∈ atoms Y T, a ∈ Y ∧ a.Nonempty ∧ a.image T = a := by
  intro a ha
  unfold atoms at ha
  rw [Finset.mem_filter] at ha
  exact ⟨ha.1, ha.2.1, ha.2.2.1⟩

theorem orbitC_faces (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y) :
    (orbitC Y T).image (fun A => A.biUnion AtomOf.val) = Y.filter (fun s => s.image T = s) ∧
      Set.InjOn (fun A : Finset (AtomOf V) => A.biUnion AtomOf.val) ↑(orbitC Y T) := by
  exact OrbitApi.orbitC_faces Y T hY

theorem verts_orbitC (Y : Finset (Finset V)) (T : V → V) :
    verts (orbitC Y T) = (atoms Y T).map (AtomOf.emb V) := by
  exact OrbitApi.verts_orbitC Y T

end OrbitAPI

section API2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem Kfw_isComplex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (w : W) : IsComplex (Kfw cs χ F w) := by
  exact orbitC_isComplex (cpf cs χ) (Tmap χ F w) (cpf_isComplex cs χ)

end API2

end F16
