/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.RidgePlus

@[expose] public section

/-!
# Separation at a wall in the first copy

HAND PROOF. Two facets `c`, `c'` of the doubled complex share all vertices of `c` but one, `a`, in the first copy. The theorem gives a linear
functional with value `1` on the ray of `a`, `0` on the other rays of `c`, and negative on the new ray of `c'`. By `ridge_plus`, `c'` has the second
cluster `C'`, and its first cluster `D` is `C` with one root replaced; its group element is `u'`. The determinant of the rays of the first sheet has
the sign `o(C) o(C')` in the basis of the labels of `C`; that of the second sheet has the sign `o(D) o(C')` in the basis of the labels of `D`. A
change of basis of `V` changes a determinant in `V × V` by a square, and `u × u` and `u' × u'` also give squares, so in one basis the two determinants
have these signs. By the hypothesis on flips `o(C)` and `o(D)` are opposite. So the product is negative, and `sep_functional` gives the functional.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F79.SepPlus

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY ClusterSpans)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xi_sep_plus (hT77 : HX77) (hT79 : HX79) (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hORG : OrG cs χ)
    (hFZF : FlipSign χ) :
    ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, a.half = false → ∀ c' ∈ facets (Xi cs χ ω k), c' ≠ c → c.erase a ⊆ c' →
      ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ℓ (xiRay χ k a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (xiRay χ k b) = 0) ∧
        ∀ b ∈ c', b ∉ c → ℓ (xiRay χ k b) < 0 := by
  intro c hc a ha hhalf c' hc' hne hsub
  obtain ⟨e, e', u, r, he, he', hC, hC', hr, hce⟩ := F79.Kit.exists_sheet_enum cs χ ω k hc
  obtain ⟨i0, a1, u', r', rfl, ha1, hD, hr', hagree, hframe, hce'⟩ :=
    F79.RidgePlus.ridge_plus cs hM χ ω hω k e e' u r he he' hC hC' hr hce hc' a ha hhalf hne hsub
  have he1 : Function.Injective (Function.update e i0 a1) := F79.Kit.injective_update e he i0 a1 ha1
  obtain ⟨b, hb⟩ := F79.Kit.exists_labelBasis cs hM χ e hC
  obtain ⟨b1, hb1⟩ := F79.Kit.exists_labelBasis cs hM χ (Function.update e i0 a1) hD
  obtain ⟨a', ha'⟩ : ∃ a' : XiVtx B,
      a' = F79.Kit.sheetVtx cs χ u' r' (Function.update e i0 a1) e' (Sum.inl i0) := ⟨_, rfl⟩
  have hvtx : F79.Kit.sheetVtx cs χ u' r' (Function.update e i0 a1) e' =
      Function.update (F79.Kit.sheetVtx cs χ u r e e') (Sum.inl i0) a' := by
    funext s
    rcases s with i | j
    · by_cases hi : i = i0
      · subst hi
        rw [Function.update_self, ha']
      · rw [Function.update_of_ne (show (Sum.inl i : B ⊕ B) ≠ Sum.inl i0 from fun h => hi (Sum.inl_injective h)),
          F79.Kit.sheetVtx_inl,
          F79.Kit.sheetVtx_inl, Function.update_of_ne hi, hagree i hi]
    · rw [Function.update_of_ne (show (Sum.inr j : B ⊕ B) ≠ Sum.inl i0 from Sum.inr_ne_inl), F79.Kit.sheetVtx_inr,
        F79.Kit.sheetVtx_inr, hframe]
  have hupd : Function.update (xiRay χ k ∘ F79.Kit.sheetVtx cs χ u r e e') (Sum.inl i0) (xiRay χ k a') =
      xiRay χ k ∘ F79.Kit.sheetVtx cs χ u' r' (Function.update e i0 a1) e' := by
    rw [hvtx, Function.comp_update]
  have hrays : xiRay χ k ∘ F79.Kit.sheetVtx cs χ u r e e' =
      LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs u) (CoxeterSystem.geometricRepresentation cs u) ∘
        F79.Kit.sheetFam χ k r e e' :=
    funext (F79.Kit.xiRay_sheetVtx cs χ k u r e e')
  have hrays' : xiRay χ k ∘ F79.Kit.sheetVtx cs χ u' r' (Function.update e i0 a1) e' =
      LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs u') (CoxeterSystem.geometricRepresentation cs u') ∘
        F79.Kit.sheetFam χ k r' (Function.update e i0 a1) e' :=
    funext (F79.Kit.xiRay_sheetVtx cs χ k u' r' (Function.update e i0 a1) e')
  have hdetu : 0 < LinearMap.det (CoxeterSystem.geometricRepresentation cs u) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (F79.Kit.det_rep_ne_zero cs u)))
  have hdetu' : 0 < LinearMap.det (CoxeterSystem.geometricRepresentation cs u') ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (F79.Kit.det_rep_ne_zero cs u')))
  have hbb1 : 0 < b.det b1 ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (b.isUnit_det b1).ne_zero))
  have hS := F79.Kit.sheetDet_sign hT77 hT79 cs hM χ ω hω k hk hORG e e' he he' hC hC' r hr b hb
  have hS1 := F79.Kit.sheetDet_sign hT77 hT79 cs hM χ ω hω k hk hORG (Function.update e i0 a1) e' he1 he' hD hC'
    r' hr' b1 hb1
  have hX : SignType.sign ((b.prod b).det (xiRay χ k ∘ F79.Kit.sheetVtx cs χ u r e e')) =
      SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det e') *
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det e) := by
    rw [hrays, hT79.2.1 b (CoxeterSystem.geometricRepresentation cs u) (F79.Kit.sheetFam χ k r e e'), sign_mul,
      sign_pos hdetu, one_mul, hS]
    exact mul_comm _ _
  have hY : SignType.sign ((b.prod b).det (xiRay χ k ∘ F79.Kit.sheetVtx cs χ u' r' (Function.update e i0 a1) e')) =
      SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det e') *
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update e i0 a1)) := by
    rw [hrays', hT79.2.1 b (CoxeterSystem.geometricRepresentation cs u')
        (F79.Kit.sheetFam χ k r' (Function.update e i0 a1) e'),
      F79.Kit.det_change (b.prod b) (b1.prod b1) (F79.Kit.sheetFam χ k r' (Function.update e i0 a1) e'),
      hT79.2.2.1 b b1, sign_mul, sign_mul, sign_pos hdetu', sign_pos hbb1, one_mul, one_mul, hS1]
    exact mul_comm _ _
  have hneg : (b.prod b).det (xiRay χ k ∘ F79.Kit.sheetVtx cs χ u r e e') *
      (b.prod b).det (Function.update (xiRay χ k ∘ F79.Kit.sheetVtx cs χ u r e e') (Sum.inl i0)
        (xiRay χ k a')) < 0 := by
    rw [hupd]
    exact F79.Kit.mul_neg_of_signs _ _ _ _ _ hX hY (F79.Kit.rootDet_ne_zero cs χ hORG e' he' hC')
      (hFZF e i0 a1 he ha1 hC hD)
  obtain ⟨ℓ, h1, h0, hw⟩ := F79.SepFun.sep_functional hT79 (b.prod b)
    (xiRay χ k ∘ F79.Kit.sheetVtx cs χ u r e e') (Sum.inl i0) (xiRay χ k a') hneg
  have hnew : ∀ x ∈ c', x ∉ c → x = a' := by
    intro x hx hxc
    obtain ⟨s, hs⟩ := (hce' x).1 hx
    have hs2 := congrFun hvtx s
    by_cases hsi : s = Sum.inl i0
    · subst hsi
      rw [Function.update_self] at hs2
      exact hs.symm.trans hs2
    · rw [Function.update_of_ne hsi] at hs2
      exact absurd ((hce x).2 ⟨s, hs2.symm.trans hs⟩) hxc
  exact ⟨ℓ, F79.Kit.sep_of_enum (xiRay χ k) (F79.Kit.sheetVtx cs χ u r e e') c c' hce (Sum.inl i0) a' hnew ℓ
    h1 h0 hw⟩

end U3

end F79.SepPlus
