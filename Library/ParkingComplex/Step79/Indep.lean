/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.Kit

@[expose] public section

/-!
# The rays of a facet are linearly independent

HAND PROOF. Hypothesis: the statement `OrG` on the sign of the determinant of a pair of clusters. A facet of the doubled complex is a sheet moved by a
group element `u`. Its rays are the images of the rays of the sheet under `u × u`. In the basis of the vectors `x_a` of the first cluster, the
determinant of the rays of the sheet is not `0` (`sheetDet_ne_zero`). The map `u × u` multiplies the determinant by `det(u)²`, which is not `0`. So
the determinant of the rays of the facet is not `0`, and they are independent.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F79.Indep

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY ClusterSpans)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xi_indep (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hORG : OrG cs χ) :
    ∀ c ∈ facets (Xi cs χ ω k), LinearIndependent ℝ (fun a : c => xiRay χ k (a : XiVtx B)) := by
  intro c hc
  obtain ⟨e, e', u, r, he, he', hC, hC', hr, hce⟩ := F79.Kit.exists_sheet_enum cs χ ω k hc
  obtain ⟨b, hb⟩ := F79.Kit.exists_labelBasis cs hM χ e hC
  have h0 := F79.Kit.sheetDet_ne_zero hT77 hT79 cs hM χ ω hω k hk hORG e e' he he' hC hC' r hr b hb
  have h1 : (b.prod b).det (LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs u)
      (CoxeterSystem.geometricRepresentation cs u) ∘ F79.Kit.sheetFam χ k r e e') ≠ 0 := by
    rw [hT79.2.1 b (CoxeterSystem.geometricRepresentation cs u) (F79.Kit.sheetFam χ k r e e')]
    exact mul_ne_zero (pow_ne_zero 2 (F79.Kit.det_rep_ne_zero cs u)) h0
  have h2 := F79.Kit.linearIndependent_of_det_ne_zero _ _ h1
  have h3 : xiRay χ k ∘ F79.Kit.sheetVtx cs χ u r e e' =
      LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs u) (CoxeterSystem.geometricRepresentation cs u) ∘
        F79.Kit.sheetFam χ k r e e' :=
    funext (F79.Kit.xiRay_sheetVtx cs χ k u r e e')
  rw [← h3] at h2
  exact F79.Kit.linearIndependent_of_enum (F79.Kit.sheetVtx cs χ u r e e')
    (F79.Kit.sheetVtx_injective cs χ u r e e' he he') (xiRay χ k) c hce h2

end U3

end F79.Indep
