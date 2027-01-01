/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.ExactnessStatement
public import Library.MilnorTools.ShellOfKey
public import Library.MilnorTools.BTopEqBot

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The parts of the comparison of top cochains with the cycles of the facets

HAND PROOF. (1) `boundary_squared`: the square of the simplicial boundary is `0`. (2) `shellable_boundary_exact`: for a shellable complex the boundary sequence
is exact below the top dimension. (3) `dualExt_cob_on_face`: the coboundary of a cochain is the dual of the boundary map, face by face. (4) `dual_link_kernel`
(linear algebra over `ℤ`): let `im d = ker e`, and let `F` map the dual of the source of `d` onto `ker d` and kill the image of the dual map `d*`. Then `ker F =
im d*`. The two groups have the same rank, and the cokernel of `d*` has no torsion, because `im d` is a kernel. (5) `cfacet_injective`, `cfacet_top`: different
pairs (cluster, group element) give different facets, and each of them has the top dimension. (6) `phi_cycle`: the map `Φ` sends a cochain to a combination of
the cycles attached to the pairs, so if each of these is a cycle, so is the value of `Φ`. (7) `phi_onto`: a combination `∑ k(D, z)` of these cycles is `Φ φ`,
where `φ` has at the facet of `(D, z)` the value `k(D, z)` times the two signs. This `φ` exists by (5), and the signs have square `1`.

FIDELITY. Support file. It states no printed result of the paper. That the attached chains are cycles, and that they generate, are hypotheses in (6) and (7).
-/

namespace P6V
end P6V

namespace P6THAW

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The link map on a top cochain `φ`: the sum over the facets `(D, z)` of the coordinate of `φ` on `o[D, z]` times `LK(D, z)`. -/
noncomputable def Phi [Finite W] (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (φ : Finset (CPFVtx B) → ℤ)
    (s : Finset (CPFVtx B)) : ℤ :=
  letI : Fintype W := Fintype.ofFinite W
  ∑ D ∈ P6V.clusters χ, ∑ z : W, (o D * P6V.osign χ D z * φ (P6V.cfacet χ D z)) * P6V.LKc χ o D z s

/-- The coboundary of a cochain `ψ` on the ridges, evaluated on a face `s`. -/
noncomputable def cob (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) : ℤ :=
  ∑ v ∈ s, F1.sign s v * ψ (s.erase v)

/-- The sign of the re-sorting of the vertices of `s` under the vertex map `g`. -/
noncomputable def vsign (g : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B)) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card

/-- Lemma 4.3 (2) and the composite identity of (3): `Φ` kills coboundaries, and `u S Φ = (-1)^n Φ u SR`. -/
def LINK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ),
      P6V.IsTopCycle χ o → (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) →
      (∀ (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)), Phi χ o (cob ψ) s = 0) ∧
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          φ' (s.image (act cs u ∘ Fx χ F16.Refl.SR)) = vsign (act cs u ∘ Fx χ F16.Refl.SR) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          Phi χ o φ' (s.image (act cs u ∘ Fx χ F16.Refl.S)) =
            (-1) ^ Fintype.card B * (vsign (act cs u ∘ Fx χ F16.Refl.S) s * Phi χ o φ s))

/-- Theorem A on the objects of the sixth paper. -/
def THMA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ),
      P6V.IsTopCycle χ o → (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) →
      (∀ φ : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => Phi χ o φ s.1) = 0) ∧
      (∀ φ : Finset (CPFVtx B) → ℤ,
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), Phi χ o φ s = 0) ↔
          ∃ ψ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ s = cob ψ s) ∧
      (∀ c : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
        ∃ φ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), c s = Phi χ o φ s) ∧
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          φ' (s.image (act cs u ∘ Fx χ F16.Refl.SR)) = vsign (act cs u ∘ Fx χ F16.Refl.SR) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          Phi χ o φ' (s.image (act cs u ∘ Fx χ F16.Refl.S)) =
            (-1) ^ Fintype.card B * (vsign (act cs u ∘ Fx χ F16.Refl.S) s * Phi χ o φ s))

/-- Theorem A relative to Lemma 4.3 and the second sentence of Proposition 5.2. -/
def UNIT_P6THAW : Prop := P6V.UNIT_P6S4C → P6V.UNIT_P6S5 → LINK → THMA

end P6THAW

namespace HXP6THAWAux

open F1 F16 P6V P6THAW

attribute [local instance] F16.CPFVtx.linearOrder

private theorem boundary_squared {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (i : ℤ) (c : Chains X (i + 1)) :
    bd X i (i - 1) (bd X (i + 1) i c) = 0 := by
  classical
  let A := X.biUnion id
  let f := A.orderEmbOfFin rfl
  let Y := (Finset.univ : Finset (Finset (Fin A.card))).filter
    (fun s => s.map f.toEmbedding ∈ X)
  have hpush : Y.image (Finset.map f.toEmbedding) = X := by
    ext t
    rw [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (Finset.mem_filter.mp hs).2
    · intro ht
      have hsub : t ⊆ Finset.univ.map f.toEmbedding := by
        rw [show Finset.univ.map f.toEmbedding = A from A.map_orderEmbOfFin_univ rfl]
        exact fun x hx => Finset.mem_biUnion.mpr ⟨t, ht, hx⟩
      obtain ⟨s, _, he⟩ := Finset.subset_map_iff.mp hsub
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ ht⟩, he.symm⟩
  revert c
  rw [← hpush] at hX ⊢
  intro c
  have hY := (HXSHCMAux.push_isComplex_iff f Y).mp hX
  apply (HXSHCMAux.pchainEquiv f Y (i - 1)).injective
  rw [map_zero, HXSHCMAux.bd_pchainEquiv, HXSHCMAux.bd_pchainEquiv]
  apply F1.Bridge.extZ_injective Y (i - 1)
  rw [map_zero, F1.Bridge.extZ_bd Y hY i (i - 1) (by omega),
    F1.Bridge.extZ_bd Y hY (i + 1) i rfl, F1.Chain.gbd_gbd]

private theorem shellable_boundary_exact {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : SHL.Shellable X) (i : ℤ) (hi : i < dim X) :
    LinearMap.range (bd X (i + 1) i) = LinearMap.ker (bd X i (i - 1)) := by
  have hcm := SHCM.unitProof_SHCM.{0, 0}.2.1 V X hX
  have hvan := (HXSPHHAux.homology_of_isCM X hcm).1 i (ne_of_lt hi)
  refine le_antisymm ?_ ((F4.TopUct.subsingleton_homology_iff X i).mp hvan)
  rintro _ ⟨c, rfl⟩
  exact LinearMap.mem_ker.mpr (boundary_squared X hcm.1 i c)

private theorem dualExt_cob_on_face {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (m n : ℤ) (hmn : m = n + 1) (ψ : Cochains X n) (s : faces X m) :
    F1.Bridge.dualExt X m (cobd X n m ψ) s.1 =
      ∑ v ∈ s.1, F1.sign s.1 v * F1.Bridge.dualExt X n ψ (s.1.erase v) := by
  classical
  rw [F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ s.2, F1.Bridge.dcoord_cobd]
  simp only [bdMatrix, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hs, hcard⟩ := F1.Glue.mem_faces_iff.mp s.2
  have ht : s.1.erase v ∈ faces X n := F1.Glue.mem_faces_iff.mpr
    ⟨hX.2 _ hs _ (Finset.erase_subset _ _), by
      have hc := Finset.card_erase_add_one hv
      omega⟩
  rw [Finset.sum_eq_single (⟨s.1.erase v, ht⟩ : faces X n)]
  · rw [ite_eq_left rfl, F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ ht]
  · intro t _ hne
    exact ite_eq_right (fun h => hne (Subtype.ext h.symm))
  · simp

private theorem dual_link_kernel {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (d : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (e : (κ → ℤ) →ₗ[ℤ] (μ → ℤ))
    (hex : LinearMap.range d = LinearMap.ker e)
    (F : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] LinearMap.ker d) (hsurj : Function.Surjective F)
    (hkill : ∀ ψ, F (d.dualMap ψ) = 0) (φ : Module.Dual ℤ (ι → ℤ)) :
    F φ = 0 ↔ ∃ ψ, d.dualMap ψ = φ := by
  let boundaries := LinearMap.range d.dualMap
  have hle : boundaries ≤ LinearMap.ker F := by
    rintro _ ⟨ψ, rfl⟩
    exact LinearMap.mem_ker.mpr (hkill ψ)
  let Q := boundaries.liftQ F hle
  obtain ⟨E⟩ := F4.TopUct.dual_coker_equiv d e hex
  let G := Q.comp E.symm.toLinearMap
  have heval (p : Module.Dual ℤ (ι → ℤ)) : G (E (Submodule.Quotient.mk p)) = F p := by
    change Q (E.symm (E (Submodule.Quotient.mk p))) = F p
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hG : Function.Surjective G := by
    intro c
    obtain ⟨p, rfl⟩ := hsurj c
    exact ⟨E (Submodule.Quotient.mk p), heval p⟩
  obtain ⟨hfin, hfree⟩ := F4.TopUct.ker_finite_free d
  let := hfin
  let := hfree
  have hinj := (P6THA.unitProof_P6THA _ G hG).1
  constructor
  · intro hφ
    have hzero : G (E (Submodule.Quotient.mk φ)) = G (E 0) := by
      rw [heval, hφ, map_zero, map_zero]
    change φ ∈ boundaries
    rw [← Submodule.Quotient.mk_eq_zero]
    exact E.injective (hinj hzero)
  · rintro ⟨ψ, rfl⟩
    exact hkill ψ

section Coxeter

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs}

private theorem cfacet_eq_FF (C : Finset (B →₀ ℝ)) (z : W) :
    cfacet χ C z = F60.Ridge.FF cs χ C (z * χ.prod false) := by
  classical
  unfold cfacet F60.Ridge.FF
  apply Finset.image_congr
  intro a _
  simp only [P6V.vtx, lpt, F16.Glue.geometricRepresentation_mul_apply]

private theorem cfacet_top {D : Finset (B →₀ ℝ)} (hD : D ∈ clusters χ) (z : W) :
    cfacet χ D z ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) := by
  classical
  let : LinearOrder (B →₀ ℝ) := P6V.rootOrder B
  change D ∈ F1.facets (gammaC χ) at hD
  obtain ⟨hface, hmax⟩ := F1.Glue.mem_facets_iff.mp hD
  obtain ⟨C, hC, hDC, hcard⟩ := (F60.gamma_pure cs χ D hface).2
  have hDcard := (congrArg Finset.card (hmax C hC hDC)).trans hcard
  rw [cfacet_eq_FF, F1.Glue.mem_faces_iff, F60.Ridge.card_FF]
  exact ⟨(F60.Ridge.mem_cpf' cs χ _).mpr ⟨D, hface, _, rfl⟩, by omega⟩

private theorem cfacet_injective [DecidableEq B] (hirr : IsIrreducible M) :
    Function.Injective (fun p : (clusters χ) × W => cfacet χ p.1.1 p.2) := by
  rintro ⟨⟨C, hC⟩, z⟩ ⟨⟨D, hD⟩, w⟩ h
  change cfacet χ C z = cfacet χ D w at h
  simp only [cfacet_eq_FF] at h
  have hCD := F60.Ridge.FF_inj_f cs χ h
  subst D
  refine Prod.ext rfl (HXP6JUAux.eq_of_action_on_cluster hirr hC ?_)
  intro a ha
  have ha' := (F60.Ridge.FF_subset_iff cs χ C C _ _).mp h.subset a ha
  simpa only [lpt, F16.Glue.geometricRepresentation_mul_apply] using ha'.2

private theorem phi_congr {o : Finset (B →₀ ℝ) → ℤ} {φ ψ : Finset (CPFVtx B) → ℤ}
    (h : ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ s = ψ s) :
    Phi χ o φ = Phi χ o ψ := by
  funext s
  unfold Phi
  exact Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun z _ => by
    rw [h _ (cfacet_top hD z)]

private theorem phi_cycle (o : Finset (B →₀ ℝ) → ℤ)
    (hcycle : ∀ D ∈ clusters χ, ∀ z : W,
      bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
        (fun s => LKc χ o D z s.1) = 0) (φ : Finset (CPFVtx B) → ℤ) :
    bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
      (fun s => Phi χ o φ s.1) = 0 := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have hsum : (fun s : faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) => Phi χ o φ s.1) =
      ∑ D ∈ clusters χ, ∑ z : W, (o D * osign χ D z * φ (cfacet χ D z)) •
        (fun s : faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) => LKc χ o D z s.1) := by
    funext s
    simp only [Phi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun D hD => ?_
  rw [map_sum]
  exact Finset.sum_eq_zero fun z _ => by rw [map_smul, hcycle D hD z, smul_zero]

private theorem phi_onto [DecidableEq B] (hirr : IsIrreducible M) (o : Finset (B →₀ ℝ) → ℤ)
    (ho : ∀ D ∈ clusters χ, o D = 1 ∨ o D = -1) {c : Finset (CPFVtx B) → ℤ}
    (k : Finset (B →₀ ℝ) → W → ℤ)
    (hk : letI : Fintype W := Fintype.ofFinite W
      ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        c s = ∑ D ∈ clusters χ, ∑ z : W, k D z * LKc χ o D z s) :
    ∃ φ : Finset (CPFVtx B) → ℤ, ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      c s = Phi χ o φ s := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let f (p : (clusters χ) × W) := cfacet χ p.1.1 p.2
  let g (p : (clusters χ) × W) := o p.1.1 * osign χ p.1.1 p.2 * k p.1.1 p.2
  let φ := Function.extend f g (fun _ => 0)
  have hφ (D) (hD : D ∈ clusters χ) (z : W) :
      φ (cfacet χ D z) = o D * osign χ D z * k D z :=
    (cfacet_injective (χ := χ) hirr).extend_apply g (fun _ => 0) (⟨D, hD⟩, z)
  refine ⟨φ, fun s hs => ?_⟩
  rw [hk s hs]
  unfold Phi
  refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun z _ => ?_
  rw [hφ D hD z]
  have hsg : osign χ D z * osign χ D z = 1 := by
    unfold osign
    rw [← mul_pow]
    norm_num
  have ho' : o D * o D = 1 := by
    rcases ho D hD with h | h <;> rw [h] <;> norm_num
  have hprod : (o D * osign χ D z) * (o D * osign χ D z) = 1 := by
    rw [mul_mul_mul_comm, ho', hsg, one_mul]
  rw [← mul_assoc, hprod, one_mul]

end Coxeter

end HXP6THAWAux
