/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Taylor

@[expose] public section

/-!
# The normal form at finitely many critical points, with different values

`multi`: let `f0` be small of second order at each point of a finite set `S` (hypothesis `Sm`). Then there is a function `f` of class C^1, equal to `f0` outside a given neighbourhood `U`
of `S` and nearer than `η` to `f0`, that has the normal form at each point of `S`, different values on `S`, and no new critical point outside `S`.

HAND PROOF. Use `loc` at one point after the other, in neighbourhoods without the other points and where `f0` was not changed yet. Choose the constant `κ` outside the finite set of the
earlier values.
-/

noncomputable section
open Set Topology Filter

namespace WLevel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}

theorem nn_small (L : E ≃L[ℝ] WW d × WW d) (p : E) {W : Set E} (hW : W ∈ 𝓝 p) : ∃ r > 0, ∀ z, nn L p z < r → z ∈ W := by
  let K : ℝ := ‖(L.symm : WW d × WW d →L[ℝ] E)‖ + 1
  have K0 : 0 < K := by positivity
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hW
  refine ⟨(δ / K) ^ 2, by positivity, fun z hz => hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖z - p‖ ≤ K * ‖L (z - p)‖ := by
    have := ((L.symm : WW d × WW d →L[ℝ] E).le_opNorm (L (z - p))).trans (mul_le_mul_of_nonneg_right (show _ ≤ K by simp [K]) (norm_nonneg _))
    rwa [show (L.symm : WW d × WW d →L[ℝ] E) (L (z - p)) = z - p from L.symm_apply_apply _] at this
  have h2 : ‖L (z - p)‖ < δ / K := lt_of_pow_lt_pow_left₀ 2 (by positivity) ((w_le _).trans_lt hz)
  rw [lt_div_iff₀' K0] at h2
  exact h1.trans_lt h2

theorem sm_congr {f f0 : E → ℝ} {p : E} {L : E ≃L[ℝ] WW d × WW d} (h : f =ᶠ[𝓝 p] f0) (hS : Sm f0 p L) : Sm f p L := by
  intro ε hε
  obtain ⟨r1, h1, h2⟩ := hS ε hε
  obtain ⟨r2, h3, h4⟩ := nn_small L p h.eventuallyEq_nhds
  refine ⟨min r1 r2, lt_min h1 h3, fun z hz => ?_⟩
  have h5 : f =ᶠ[𝓝 z] f0 := h4 z (hz.trans_le (min_le_right _ _))
  have h6 := h2 z (hz.trans_le (min_le_left _ _))
  rw [h5.eq_of_nhds, h5.fderiv_eq, h.eq_of_nhds]
  exact h6

theorem multi {f0 : E → ℝ} (hf0 : ContDiff ℝ 1 f0) (S : Finset E) (hS : ∀ p ∈ S, ∃ L : E ≃L[ℝ] WW d × WW d, Sm f0 p L) {U : Set E} (hU : IsOpen U)
    (hSU : ∀ p ∈ S, p ∈ U) {η : ℝ} (hη : 0 < η) : ∀ T : Finset E, T ⊆ S → ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ (∀ z, z ∉ U → f z = f0 z) ∧ (∀ z, |f z - f0 z| < η) ∧
      (∀ p ∈ T, ∃ (L : E ≃L[ℝ] WW d × WW d) (ρ : ℝ), Nf f p (f p) L ρ) ∧ Set.InjOn f T ∧ (∀ p ∈ S, p ∉ T → f =ᶠ[𝓝 p] f0) ∧
      ∀ z, fderiv ℝ f z = 0 → fderiv ℝ f0 z = 0 ∨ z ∈ S := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨f0, hf0, fun _ _ => rfl, fun z => by rw [sub_self, abs_zero]; exact hη, by simp, by simp, fun _ _ _ => EventuallyEq.rfl, fun z h => Or.inl h⟩
  | insert p T hpT ih =>
    intro hT
    obtain ⟨f, c1, c2, c3, c4, c5, c6, c7⟩ := ih fun q hq => hT (Finset.mem_insert_of_mem hq)
    have hpS : p ∈ S := hT (Finset.mem_insert_self _ _)
    obtain ⟨L, hL⟩ := hS p hpS
    have e0 := c6 p hpS hpT
    have hfin : ((S.erase p : Finset E) : Set E)ᶜ ∈ 𝓝 p := (S.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨r0, hr0, hW⟩ := nn_small L p (inter_mem (inter_mem e0 (hU.mem_nhds (hSU p hpS))) hfin)
    obtain ⟨r, rp, rr, κ0, hκ0, hκ⟩ := loc c1 (sm_congr e0 hL) hr0 hη
    obtain ⟨κ, k1, k2⟩ := (Ioo_infinite (show -κ0 < κ0 by linarith)).exists_notMem_finset (T.image fun q => f q - f p)
    obtain ⟨f1, d1, d2, d3, d4, d5⟩ := hκ κ (abs_lt.2 k1)
    have hfar : ∀ z, r < nn L p z → f1 =ᶠ[𝓝 z] f := fun z hz => by
      filter_upwards [(nn_cd L p).continuous.continuousAt.eventually_const_lt hz] with w hw using d2 w hw.le
    have hq : ∀ q ∈ S, q ≠ p → f1 =ᶠ[𝓝 q] f := fun q hqS hqp => hfar q (by
      by_contra h
      exact (hW q (by linarith)).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hqp, hqS⟩)))
    have hfp : f1 p = f p + κ := by
      obtain ⟨ρ, hρ⟩ := d4
      have h1 : nn L p p = 0 := by unfold nn; rw [sub_self, L.map_zero]; simp
      have h2 : qq L p p = 0 := by unfold qq; rw [sub_self, L.map_zero]; simp
      rw [hρ.eq p (by rw [h1]; exact hρ.pos), h2, add_zero]
    have hne : ∀ q ∈ T, q ≠ p := fun q hq h => hpT (h ▸ hq)
    have hTS : ∀ q ∈ T, q ∈ S := fun q hq => hT (Finset.mem_insert_of_mem hq)
    have hval : ∀ q ∈ T, f1 q = f q := fun q h => (hq q (hTS q h) (hne q h)).eq_of_nhds
    have hpv : ∀ q ∈ T, f1 q ≠ f1 p := fun q h h2 => k2 (Finset.mem_image.2 ⟨q, h, by rw [← hval q h, h2, hfp]; ring⟩)
    refine ⟨f1, d1, fun z hz => ?_, fun z => ?_, fun q hqT => ?_, ?_, fun q hqS hqT => ?_, fun z hz => ?_⟩
    · rw [d2 z ?_, c2 z hz]
      by_contra h
      exact hz (hW z (by linarith)).1.2
    · rcases le_total r (nn L p z) with h | h
      · rw [d2 z h]; exact c3 z
      · have h1 : f z = f0 z := (hW z (by linarith)).1.1
        rw [← h1]; exact d3 z
    · rcases Finset.mem_insert.1 hqT with rfl | h
      · rw [hfp]; exact ⟨L, d4⟩
      · obtain ⟨L', ρ, hρ⟩ := c4 q h
        obtain ⟨r', hr', h'⟩ := nn_small L' q (hq q (hTS q h) (hne q h))
        refine ⟨L', min ρ r', lt_min hρ.pos hr', fun z hz => ?_⟩
        rw [hval q h, ← hρ.eq z (hz.trans_le (min_le_left _ _))]
        exact h' z (hz.trans_le (min_le_right _ _))
    · rw [Finset.coe_insert]
      refine (Set.injOn_insert (by simpa using hpT)).2 ⟨fun x hx y hy hxy => c5 hx hy (by rwa [hval x hx, hval y hy] at hxy), ?_⟩
      rintro ⟨q, h, h2⟩
      exact hpv q h h2
    · exact (hq q hqS fun h => hqT (h ▸ Finset.mem_insert_self _ _)).trans (c6 q hqS fun h => hqT (Finset.mem_insert_of_mem h))
    · rcases le_or_gt (nn L p z) r with h | h
      · rw [d5 z h hz]; exact Or.inr hpS
      · exact c7 z ((hfar z h).fderiv_eq.symm.trans hz)

end WLevel
end
end
