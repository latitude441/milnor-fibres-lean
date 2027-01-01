/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.Coordinates

public section

/-!
# A compact set is dominated by a finite simplicial complex inside each neighbourhood

`dominate`: for a compact set `P` in a real normed space and a `δ > 0` there are a space `K` of finite CW type and maps `i : P → K`,
`q : K → E`, such that `q (i x)` is within `δ` of `x`, and each `q y` is within `δ` of a point of `P`.

HAND PROOF. Cover `P` by finitely many balls of radius `δ/2` with centres `c` in `P`. Let `φ_c(x) = max(δ/2 - |x - c|, 0)`, divided by the sum.
`K` is the realization of the complex of the finite sets `s` of centres with a point `x` of `P` at a distance `< δ/2` from each `c` in `s`. The map `i` has the
coordinates `φ_c`, and `q(t) = ∑ t_c c`. If `y` has the support `s`, and `x` is a point for `s`, then `q y` is a convex combination of points that are nearer than `δ/2` to `x`.
-/

noncomputable section
open Set Filter Topology TauCeti TauCeti.SetLike AbstractSimplicialComplex

namespace WLevel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem comb_near {ι : Type} {s : Finset ι} {t : ι → ℝ} (c : ι → E) (h0 : ∀ i ∈ s, 0 ≤ t i) (h1 : ∑ i ∈ s, t i = 1) {x : E} {r : ℝ}
    (h : ∀ i ∈ s, t i ≠ 0 → ‖c i - x‖ < r) : ‖∑ i ∈ s, t i • c i - x‖ < r := by
  have h2 : ∑ i ∈ s, t i • c i - x = ∑ i ∈ s, t i • (c i - x) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h1, one_smul]
  rw [h2]
  obtain ⟨j, hj, hj0⟩ : ∃ j ∈ s, t j ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero)
  calc ‖∑ i ∈ s, t i • (c i - x)‖ ≤ ∑ i ∈ s, ‖t i • (c i - x)‖ := norm_sum_le _ _
    _ < ∑ i ∈ s, t i * r := by
      refine Finset.sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 i hi)]
        by_cases h3 : t i = 0
        · rw [h3]; simp
        · exact mul_le_mul_of_nonneg_left (h i hi h3).le (h0 i hi)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 j hj)]
        exact mul_lt_mul_of_pos_left (h j hj hj0) (lt_of_le_of_ne (h0 j hj) hj0.symm)
    _ = r := by rw [← Finset.sum_mul, h1, one_mul]

theorem dominate {P : Set E} (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CWType K) (i : C(P, K)) (q : C(K, E)),
      (∀ x : P, ‖q (i x) - x‖ < δ) ∧ ∀ y, ∃ x ∈ P, ‖q y - x‖ < δ := by
  classical
  obtain ⟨T, hTP, hT⟩ := hP.elim_nhds_subcover (fun x => Metric.ball x δ) fun x _ => Metric.ball_mem_nhds x hδ
  let ι : Type := {c // c ∈ T}
  let c : ι → E := fun c => c.1
  let L : AbstractSimplicialComplex ι :=
    { faces := {s | s.Nonempty ∧ ∃ x ∈ P, ∀ j ∈ s, ‖c j - x‖ < δ}
      isRelLowerSet_faces := by
        intro s hs
        exact ⟨hs.1, fun t hts ht => ⟨ht, hs.2.imp fun x hx => ⟨hx.1, fun j hj => hx.2 j (hts hj)⟩⟩⟩
      singleton_mem := fun v => ⟨Finset.singleton_nonempty v, v.1, hTP _ v.2, fun j hj => by
        rw [Finset.mem_singleton.1 hj]; simpa [c] using hδ⟩ }
  have hfin : L.faces.Finite := Set.toFinite _
  have hFF : Finite (Face L) := Finite.of_injective (fun s : Face L => s.1) Subtype.val_injective
  let ψ : ι → E → ℝ := fun j x => max (δ - ‖c j - x‖) 0
  have ψc : ∀ j, Continuous (ψ j) := fun j => by fun_prop
  have ψ0 : ∀ j x, 0 ≤ ψ j x := fun j x => le_max_right _ _
  have ψp : ∀ j x, ψ j x ≠ 0 → ‖c j - x‖ < δ := fun j x h => by
    by_contra h2
    push Not at h2
    exact h (max_eq_right (by linarith))
  let S : E → ℝ := fun x => ∑ j, ψ j x
  have Sc : Continuous S := continuous_finsetSum _ fun j _ => ψc j
  have Sp : ∀ x ∈ P, 0 < S x := fun x hx => by
    obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.1 (hT hx)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => ψ0 i x) (Finset.mem_univ (⟨j, hj⟩ : ι)))
    refine lt_max_of_lt_left ?_
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hjx
    show 0 < δ - ‖j - x‖
    linarith
  let co : E → ι →₀ ℝ := fun x => Finsupp.equivFunOnFinite.symm fun j => ψ j x / S x
  have hco : ∀ x ∈ P, co x ∈ (standardGeometricComplex L).space := fun x hx => by
    rw [mem_standardGeometricComplex_space_iff]
    have h1 : ∑ j, ψ j x / S x = 1 := by rw [← Finset.sum_div]; exact div_self (Sp x hx).ne'
    refine ⟨fun j => div_nonneg (ψ0 j x) (Sp x hx).le, ?_, ?_, x, hx, fun j hj => ?_⟩
    · rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact h1
    · rw [Finsupp.support_nonempty_iff]
      intro h2
      have h3 : ∀ j, ψ j x / S x = 0 := fun j => DFunLike.congr_fun h2 j
      rw [Finset.sum_eq_zero fun j _ => h3 j] at h1
      exact zero_ne_one h1
    · refine ψp j x fun h2 => Finsupp.mem_support_iff.1 hj ?_
      show ψ j x / S x = 0
      rw [h2, zero_div]
  have hemb := L.isClosedEmbedding_realization_coe hfin
  refine ⟨Realization L, inferInstance, inferInstance, ⟨fun x => ⟨co x.1, hco x.1 x.2⟩, ?_⟩, ⟨fun y => ∑ j, (y.1 j) • c j, ?_⟩, fun x => ?_, fun y => ?_⟩
  · rw [hemb.isInducing.continuous_iff]
    refine continuous_pi fun j => ?_
    show Continuous fun x : P => ψ j x.1 / S x.1
    exact ((ψc j).comp continuous_subtype_val).div (Sc.comp continuous_subtype_val) fun x => (Sp x.1 x.2).ne'
  · exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp hemb.continuous).smul continuous_const
  · have h1 : ∑ j, ψ j x.1 / S x.1 = 1 := by rw [← Finset.sum_div]; exact div_self (Sp x.1 x.2).ne'
    refine comb_near (t := fun j => ψ j x.1 / S x.1) c (fun j _ => div_nonneg (ψ0 j _) (Sp x.1 x.2).le) h1 fun j _ h2 => ψp j x.1 fun h3 => h2 ?_
    show ψ j x.1 / S x.1 = 0
    rw [h3, zero_div]
  · obtain ⟨h0, h1, h2, x, hx, h3⟩ := mem_standardGeometricComplex_space_iff.1 y.2
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
    exact ⟨x, hx, comb_near c (fun j _ => h0 j) h1 fun j _ h4 => h3 j (Finsupp.mem_support_iff.2 h4)⟩

end WLevel
end
end
