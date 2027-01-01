/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LnkOfLkd

@[expose] public section

/-!
# The rays of two linked clusters satisfy no relation of one sign

HAND PROOF. Let `D = mh + 2`, and let `x`, `y` be two clusters of labels with times in `[0, D)`, `y` moved by `u ∈ W`, such that each label of `x` is linked with each label of `y`. The claim: if `∑ p_i sin(m t_i π/D) l(x_i) + ∑ q_j sin((m t'_j + 1) π/D) u l(y_j) = 0` with all `p, q ≥ 0`, then each coefficient is `0`. Call the coefficients `a_i`, `b_j`.
1. Windows. `Yt(t)` is the same sum with one inverse Coxeter element at each label with a time larger than `t`, and with no `u`. The products inside one cluster do not depend on the window (`claimB`).
2. `nrg`: compare the square of `Yt(t)` with the square of the given sum, which is `0`. Only the mixed products differ, and by the link rule each difference has a known sign. Under two sign rules on `a_i b_j` the square of `Yt(t)` is `≤ 0`, so `Yt(t) = 0`, because the form is positive definite.
3. `good`: the signs of the sines are known on each half turn (`sg`). So the sign rules hold for the windows that begin near a half turn, and `Yt = 0` for these windows.
4. `block`: let `Yt` be `0` at two windows at a distance of at most `h`. The difference, after one Coxeter element, is the sum of the terms `a_i x_i`, `b_j y_j` over the labels with times between the two windows, now with the roots and not the weights (`w - c w` is the root). These roots are in one positive system. So if the coefficients have one sign, they are all `0` (`half`).
5. `cover`: each time in `[0, D)` is in such a block. The block begins at `0`, at `kh + 1` or at `kh + 2`; the proof goes by the cases `2k < m`, `2k = m`, `2k > m`, and compares the bounds.
`unitProof_FUSSPT` is step 5 at the time of each label.

FIDELITY. This is a support file and states no printed result. It is for each finite irreducible `W`, each two-colouring and each `m ≥ 2`, with no other hypothesis.
-/

namespace FUSSP1

open F1 F16 F74

def UNIT_FUSSPT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ m : ℕ, 2 ≤ m → ∀ x y : B → ℤ × (B →₀ ℝ), Lst cs χ m x → Lst cs χ m y → ∀ u : W,
    (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j)))) →
    ∀ p q : B → ℝ, (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
      (∑ i, (p i * Real.sin ((m : ℝ) * ((x i).1 : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2))) • lw χ (x i)) +
        (∑ j, (q j * Real.sin (((m : ℝ) * ((y j).1 : ℝ) + 1) * Real.pi / ((m : ℝ) * χ.order + 2))) • cs.geometricRepresentation u (lw χ (y j))) = 0 →
      (∀ i, p i * Real.sin ((m : ℝ) * ((x i).1 : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) = 0) ∧
      ∀ j, q j * Real.sin (((m : ℝ) * ((y j).1 : ℝ) + 1) * Real.pi / ((m : ℝ) * χ.order + 2)) = 0

end FUSSP1

namespace FUSSP1

open F1 F16 F74 Finset MGAL

/-- A combination, with one sign, of roots of one positive system that is 0 has only zero coefficients. -/
theorem half {V : Type} [AddCommGroup V] [Module ℝ V] (G : SGAL.Gal V) {ι : Type*} [Fintype ι] {z : ι → V} {r : ι → ℤ} {q : ι → ℝ} {s : ℤ} {σ : ℝ} (hσ : σ ≠ 0)
    (h1 : ∀ i, q i ≠ 0 → z i ∈ G.Fr (r i) ∧ s ≤ r i ∧ r i < s + G.h) (h2 : ∀ i, 0 ≤ σ * q i) (h3 : ∑ i, q i • z i = 0) : ∀ i, q i = 0 := by
  by_contra! hcon
  obtain ⟨i, hi⟩ := hcon
  have key : ∀ f : V →ₗ[ℝ] ℝ, (∀ j, q j ≠ 0 → 0 ≤ f (z j)) → f (z i) = 0 := by
    intro f hf
    have h4 : ∑ j, σ * q j * f (z j) = 0 := by
      have h5 := congrArg (fun v => σ * f v) h3
      simp only [map_sum, map_smul, smul_eq_mul, map_zero, mul_zero, Finset.mul_sum] at h5
      rw [← h5]; exact Finset.sum_congr rfl fun j _ => by ring
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ?_).mp h4 i (mem_univ i)
    · exact (mul_eq_zero.mp h5).resolve_left (mul_ne_zero hσ hi)
    · by_cases hj : q j = 0
      · rw [hj]; simp
      · exact mul_nonneg (h2 j) (hf j hj)
  obtain ⟨hz, h4, h5⟩ := h1 i hi
  refine SGAL.Gal.ne_zero_of_mem hz ?_
  have h := G.expand (s - 1) (z i)
  rw [sub_add_cancel] at h
  rw [h, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro a ha
    rw [key (G.B (G.c (G.X a))) fun j hj => G.cwt_nonneg ha (by have := (h1 j hj).2; omega) (by have := (h1 j hj).2; omega) (h1 j hj).1, zero_smul]
  · intro a ha
    rw [key (G.B (G.X a)) fun j hj => G.wt_pos ha (h1 j hj).2.1 (h1 j hj).2.2 (h1 j hj).1, zero_smul]

/-- the sine on the half turn number `k` -/
theorem sg {L N k : ℤ} (hL : 0 < L) (h1 : k * L ≤ N) (h2 : N ≤ (k + 1) * L) : 0 ≤ (-1 : ℝ) ^ k * Real.sin ((N : ℝ) * Real.pi / (L : ℝ)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← Real.sin_sub_int_mul_pi]
  have e : (N : ℝ) * Real.pi / L - k * Real.pi = ((N : ℝ) - k * L) / L * Real.pi := by field_simp
  have a1 : (k : ℝ) * L ≤ N := by exact_mod_cast h1
  have a2 : (N : ℝ) ≤ (k + 1) * L := by exact_mod_cast h2
  rw [e]
  refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (div_nonneg (by linarith) hL'.le) Real.pi_pos.le) ?_
  have : ((N : ℝ) - k * L) / L ≤ 1 := by rw [div_le_one hL']; linarith
  nlinarith [Real.pi_pos]

theorem ee (k : ℤ) : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by rw [← mul_zpow]; norm_num

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M) {m : ℕ}

local notation "V" => (B →₀ ℝ)

local notation "ρ" => CoxeterSystem.geometricRepresentation

local notation "GG" => SGINST.gal cs χ hM

local notation "gg" => SGINST.cox cs χ

theorem g_ginv (v : V) : (GG).c (ρ cs (gg ^ (-1 : ℤ)) v) = v := by
  change ρ cs gg _ = _
  rw [← F16.Glue.geometricRepresentation_mul_apply, zpow_neg_one, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]

theorem key1 (u v : V) : (GG).B ((GG).X u) ((GG).X v) - (GG).B ((GG).X u) (ρ cs (gg ^ (-1 : ℤ)) ((GG).X v)) = (GG).B ((GG).X v) u := by
  rw [← (GG).iso _ (ρ cs (gg ^ (-1 : ℤ)) ((GG).X v)), g_ginv, ← LinearMap.sub_apply, ← map_sub, (GG).X_sub, (GG).symm]

/-- the sum of the terms in the window that ends at `t`, with one group element for all letters -/
noncomputable def Yt (x y : B → ℤ × V) (a b : B → ℝ) (t : ℤ) : V :=
  ∑ i, a i • ρ cs (gg ^ (kp (x i).1 t)) (lw χ (x i)) + ∑ j, b j • ρ cs (gg ^ (kp (y j).1 t)) (lw χ (y j))

theorem expandB (U U' : B → V) (a b : B → ℝ) : (GG).B (∑ i, a i • U i + ∑ j, b j • U' j) (∑ i, a i • U i + ∑ j, b j • U' j) =
    ∑ i, ∑ i', a i * a i' * (GG).B (U i) (U i') + 2 * ∑ i, ∑ j, a i * b j * (GG).B (U i) (U' j) + ∑ j, ∑ j', b j * b j' * (GG).B (U' j) (U' j') := by
  have h1 : ∀ (f g : B → V) (c d : B → ℝ), (GG).B (∑ i, c i • f i) (∑ j, d j • g j) = ∑ i, ∑ j, c i * d j * (GG).B (f i) (g j) := by
    intro f g c d
    rw [map_sum (GG).B, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, (GG).symm (∑ j, b j • U' j) (∑ i, a i • U i), h1, h1, h1]
  ring

variable {x y : B → ℤ × (B →₀ ℝ)} (hm2 : 2 ≤ m) (hx : Lst cs χ m x) (hy : Lst cs χ m y) {u : W}
  (hl : ∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, ρ cs u (lw χ (y j)))) {a b : B → ℝ}
  (h0 : ∑ i, a i • lw χ (x i) + ∑ j, b j • ρ cs u (lw χ (y j)) = 0)

include hM hm2 hx hy hl h0 in
/-- ENERGY: under the two sign rules at `t` the sum of the window is 0. -/
theorem nrg {t : ℤ} (hα : ∀ i j, (x i).1 ≤ t → t < (y j).1 → (y j).1 ≤ (x i).1 + χ.order → a i * b j ≤ 0)
    (hβ : ∀ i j, (y j).1 < (x i).1 → ((x i).1 ≤ t ∨ t < (y j).1) → (y j).1 + per χ m ≤ (x i).1 + χ.order → (-1 : ℝ) ^ m * (a i * b j) ≤ 0) :
    Yt cs χ x y a b t = 0 := by
  have hlk := lnk_of_lkd cs χ hM hm2 hx hy hl
  have hbx := hx.bs cs χ hM m
  have hby := hy.bs cs χ hM m
  have hL0 := per_pos cs χ m
  have hh : (GG).h = χ.order := SGINST.gal_h cs χ hM
  have hmx : ∀ i, (x i).2 ∈ lf cs χ hM m x (x i).1 := fun i => (mem_lf cs χ hM hx).mpr ⟨i, 0, by ring, ((tw cs χ hM m).zero _).symm⟩
  have hmy : ∀ j, (y j).2 ∈ lf cs χ hM m y (y j).1 := fun j => (mem_lf cs χ hM hy).mpr ⟨j, 0, by ring, ((tw cs χ hM m).zero _).symm⟩
  have hmy1 : ∀ j, (tw cs χ hM m).S 1 (y j).2 ∈ lf cs χ hM m y ((y j).1 + per χ m) := fun j => (mem_lf cs χ hM hy).mpr ⟨j, 1, by ring, rfl⟩
  have hε : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; norm_num
  have term : ∀ i j, 0 ≤ a i * b j * ((GG).B (lw χ (x i)) (ρ cs u (lw χ (y j))) -
      (GG).B (ρ cs (gg ^ (kp (x i).1 t)) (lw χ (x i))) (ρ cs (gg ^ (kp (y j).1 t)) (lw χ (y j)))) := by
    intro i j
    have e0 : (GG).B (lw χ (x i)) (ρ cs u (lw χ (y j))) = (GG).B (ρ cs (gg ^ (kp (x i).1 (y j).1)) (lw χ (x i))) (lw χ (y j)) := by
      rw [(GG).symm, (GG).symm (ρ cs (gg ^ (kp (x i).1 (y j).1)) (lw χ (x i)))]; exact claimA cs χ hM hm2 hx hy hl i j
    rw [e0]
    have k1 := key1 cs χ hM (x i).2 (y j).2
    have k2 := key1 cs χ hM (y j).2 (x i).2
    change (GG).B (lw χ (x i)) (lw χ (y j)) - (GG).B (lw χ (x i)) (ρ cs (gg ^ (-1 : ℤ)) (lw χ (y j))) = (GG).B ((GG).X (y j).2) (x i).2 at k1
    change (GG).B (lw χ (y j)) (lw χ (x i)) - (GG).B (lw χ (y j)) (ρ cs (gg ^ (-1 : ℤ)) (lw χ (x i))) = (GG).B ((GG).X (x i).2) (y j).2 at k2
    rcases le_or_gt (x i).1 (y j).1 with h1 | h1
    · have e1 : kp (x i).1 (y j).1 = 0 := by unfold kp; rw [ite_eq_left h1]
      rw [e1, rep_zero]
      by_cases h2 : (x i).1 ≤ t <;> by_cases h3 : (y j).1 ≤ t
      · have e2 : kp (x i).1 t = 0 := by unfold kp; rw [ite_eq_left h2]
        have e3 : kp (y j).1 t = 0 := by unfold kp; rw [ite_eq_left h3]
        rw [e2, e3, rep_zero, rep_zero, sub_self, mul_zero]
      · have e2 : kp (x i).1 t = 0 := by unfold kp; rw [ite_eq_left h2]
        have e3 : kp (y j).1 t = -1 := by unfold kp; rw [ite_eq_right h3]
        rw [e2, e3, rep_zero, k1]
        rcases le_or_gt (y j).1 ((x i).1 + χ.order) with h4 | h4
        · refine mul_nonneg_of_nonpos_of_nonpos (hα i j h2 (not_le.mp h3) h4) ?_
          exact (GG).wt_nonpos (hby.fr j) (by rw [hh]; omega) (by omega) (hbx.fr i)
        · rw [hlk _ _ _ _ (hmx i) (hmy j) (by rw [hh]; omega) (by have := (hy.lbl j).2.2; have := (hx.lbl i).2.1; omega), mul_zero]
      · omega
      · have e2 : kp (x i).1 t = -1 := by unfold kp; rw [ite_eq_right h2]
        have e3 : kp (y j).1 t = -1 := by unfold kp; rw [ite_eq_right h3]
        rw [e2, e3, B_rep, sub_self, mul_zero]
    · have e1 : kp (x i).1 (y j).1 = -1 := by unfold kp; rw [ite_eq_right (by omega)]
      rw [e1]
      have main : ((x i).1 ≤ t ∨ t < (y j).1) → 0 ≤ a i * b j * ((GG).B (ρ cs (gg ^ (-1 : ℤ)) (lw χ (x i))) (lw χ (y j)) - (GG).B (lw χ (x i)) (lw χ (y j))) := by
        intro h2
        have e5 : (GG).B (ρ cs (gg ^ (-1 : ℤ)) (lw χ (x i))) (lw χ (y j)) - (GG).B (lw χ (x i)) (lw χ (y j)) = -(GG).B ((GG).X (x i).2) (y j).2 := by
          rw [← k2, (GG).symm (ρ cs (gg ^ (-1 : ℤ)) (lw χ (x i))), (GG).symm (lw χ (x i))]; ring
        have e6 : (GG).B ((GG).X ((tw cs χ hM m).S 1 (y j).2)) (x i).2 = (-1 : ℝ) ^ m * -(GG).B ((GG).X (x i).2) (y j).2 := by
          rw [(tw cs χ hM m).one, Xdeck, (GG).euler']
        rw [e5]
        rcases le_or_gt ((y j).1 + per χ m) ((x i).1 + χ.order) with h4 | h4
        · have h5 := hβ i j h1 h2 h4
          have h6 := (GG).wt_nonpos ((clu_lft (T := tw cs χ hM m) hL0 (eps_ne m) hby).sub _ (hmy1 j)) (s := (x i).1) (by rw [hh]; omega)
            (by have := (hx.lbl i).2.2; have := (hy.lbl j).2.1; omega) (hbx.fr i)
          rw [e6] at h6
          have h7 := mul_nonneg_of_nonpos_of_nonpos h5 h6
          have h8 : (-1 : ℝ) ^ m * (a i * b j) * ((-1 : ℝ) ^ m * -(GG).B ((GG).X (x i).2) (y j).2) = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (a i * b j * -(GG).B ((GG).X (x i).2) (y j).2) := by ring
          rw [h8, hε, one_mul] at h7; exact h7
        · have h6 := hlk _ _ _ _ (hmx i) (hmy1 j) (by rw [hh]; omega) (by omega)
          rw [e6] at h6
          rw [(mul_eq_zero.mp h6).resolve_left (eps_ne m), mul_zero]
      by_cases h2 : (x i).1 ≤ t <;> by_cases h3 : (y j).1 ≤ t
      · have e2 : kp (x i).1 t = 0 := by unfold kp; rw [ite_eq_left h2]
        have e3 : kp (y j).1 t = 0 := by unfold kp; rw [ite_eq_left h3]
        rw [e2, e3, rep_zero, rep_zero]; exact main (Or.inl h2)
      · omega
      · have e2 : kp (x i).1 t = -1 := by unfold kp; rw [ite_eq_right h2]
        have e3 : kp (y j).1 t = 0 := by unfold kp; rw [ite_eq_left h3]
        rw [e2, e3, rep_zero, sub_self, mul_zero]
      · have e2 : kp (x i).1 t = -1 := by unfold kp; rw [ite_eq_right h2]
        have e3 : kp (y j).1 t = -1 := by unfold kp; rw [ite_eq_right h3]
        rw [e2, e3, B_rep]; exact main (Or.inr (not_le.mp h3))
  have hP := expandB cs χ hM (fun i => lw χ (x i)) (fun j => ρ cs u (lw χ (y j))) a b
  have hY := expandB cs χ hM (fun i => ρ cs (gg ^ (kp (x i).1 t)) (lw χ (x i))) (fun j => ρ cs (gg ^ (kp (y j).1 t)) (lw χ (y j))) a b
  rw [h0, map_zero] at hP
  have f1 : ∀ i i', (GG).B (ρ cs (gg ^ (kp (x i).1 t)) (lw χ (x i))) (ρ cs (gg ^ (kp (x i').1 t)) (lw χ (x i'))) = (GG).B (lw χ (x i)) (lw χ (x i')) :=
    fun i i' => claimB cs χ hM hx i i' t
  have f2 : ∀ i i', (GG).B (ρ cs (gg ^ (kp (y i).1 t)) (lw χ (y i))) (ρ cs (gg ^ (kp (y i').1 t)) (lw χ (y i'))) = (GG).B (ρ cs u (lw χ (y i))) (ρ cs u (lw χ (y i'))) :=
    fun i i' => (claimB cs χ hM hy i i' t).trans (B_rep cs χ hM u _ _).symm
  have h1 : 0 ≤ ∑ i, ∑ j, a i * b j * ((GG).B (lw χ (x i)) (ρ cs u (lw χ (y j))) -
      (GG).B (ρ cs (gg ^ (kp (x i).1 t)) (lw χ (x i))) (ρ cs (gg ^ (kp (y j).1 t)) (lw χ (y j)))) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => term i j
  simp only [mul_sub, Finset.sum_sub_distrib] at h1
  simp only [f1, f2] at hY
  have h2 : (GG).B (Yt cs χ x y a b t) (Yt cs χ x y a b t) ≤ 0 := by
    unfold Yt; rw [hY]
    linarith
  by_contra hne
  have := F16.Glue.geometricForm_pos cs _ hne
  rw [B_eq] at h2; linarith

include hM in
/-- BLOCK: two zero windows at a distance of at most `h` and one sign between them -/
theorem block {s s' : ℤ} (hx : Lst cs χ m x) (hy : Lst cs χ m y) (h1 : Yt cs χ x y a b (s - 1) = 0) (h2 : Yt cs χ x y a b (s' - 1) = 0) (h4 : s' ≤ s + χ.order) (h5 : s ≤ s') {σ : ℝ} (hσ : σ ≠ 0)
    (ha : ∀ i, s ≤ (x i).1 → (x i).1 < s' → 0 ≤ σ * a i) (hb : ∀ j, s ≤ (y j).1 → (y j).1 < s' → 0 ≤ σ * b j) :
    (∀ i, s ≤ (x i).1 → (x i).1 < s' → a i = 0) ∧ ∀ j, s ≤ (y j).1 → (y j).1 < s' → b j = 0 := by
  classical
  have hh : (GG).h = χ.order := SGINST.gal_h cs χ hM
  have one : ∀ (z : ℤ × V), (GG).c (ρ cs (gg ^ (kp z.1 (s - 1))) (lw χ z)) - (GG).c (ρ cs (gg ^ (kp z.1 (s' - 1))) (lw χ z)) = if s ≤ z.1 ∧ z.1 < s' then z.2 else 0 := by
    intro z
    unfold kp
    by_cases h6 : s ≤ z.1 ∧ z.1 < s'
    · rw [ite_eq_left h6, ite_eq_right (by omega), ite_eq_left (by omega), g_ginv, rep_zero]
      exact (GG).X_sub z.2
    · rw [ite_eq_right h6]
      by_cases h7 : z.1 ≤ s - 1
      · rw [ite_eq_left h7, ite_eq_left (by omega), sub_self]
      · rw [ite_eq_right h7, ite_eq_right (by omega), sub_self]
  have h6 : ∑ i, a i • (if s ≤ (x i).1 ∧ (x i).1 < s' then (x i).2 else 0) + ∑ j, b j • (if s ≤ (y j).1 ∧ (y j).1 < s' then (y j).2 else 0) = 0 := by
    have h7 : (GG).c (Yt cs χ x y a b (s - 1)) - (GG).c (Yt cs χ x y a b (s' - 1)) = 0 := by rw [h1, h2, sub_self]
    unfold Yt at h7
    simp only [map_add, map_sum, map_smul] at h7
    refine Eq.trans ?_ h7
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [← one, smul_sub]
    · exact Finset.sum_congr rfl fun i _ => by rw [← one, smul_sub]
  have h7 := half (GG) (ι := B ⊕ B) (z := Sum.elim (fun i => (x i).2) (fun j => (y j).2)) (r := Sum.elim (fun i => (x i).1) (fun j => (y j).1))
    (q := Sum.elim (fun i => if s ≤ (x i).1 ∧ (x i).1 < s' then a i else 0) (fun j => if s ≤ (y j).1 ∧ (y j).1 < s' then b j else 0)) (s := s) hσ ?_ ?_ ?_
  · constructor
    · intro i h8 h9
      have := h7 (Sum.inl i)
      rw [Sum.elim_inl, ite_eq_left ⟨h8, h9⟩] at this; exact this
    · intro i h8 h9
      have := h7 (Sum.inr i)
      rw [Sum.elim_inr, ite_eq_left ⟨h8, h9⟩] at this; exact this
  · rintro (i | i) hi
    · rw [Sum.elim_inl] at hi
      by_cases h8 : s ≤ (x i).1 ∧ (x i).1 < s'
      · exact ⟨(hx.bs cs χ hM m).fr i, h8.1, by rw [hh]; change (x i).1 < _; omega⟩
      · rw [ite_eq_right h8] at hi; exact absurd rfl hi
    · rw [Sum.elim_inr] at hi
      by_cases h8 : s ≤ (y i).1 ∧ (y i).1 < s'
      · exact ⟨(hy.bs cs χ hM m).fr i, h8.1, by rw [hh]; change (y i).1 < _; omega⟩
      · rw [ite_eq_right h8] at hi; exact absurd rfl hi
  · rintro (i | i)
    · rw [Sum.elim_inl]; split_ifs with h8
      · exact ha i h8.1 h8.2
      · rw [mul_zero]
    · rw [Sum.elim_inr]; split_ifs with h8
      · exact hb i h8.1 h8.2
      · rw [mul_zero]
  · rw [Fintype.sum_sum_type]
    refine Eq.trans ?_ h6
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Sum.elim_inl, Sum.elim_inl]; split_ifs
      · rfl
      · rw [zero_smul, smul_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Sum.elim_inr, Sum.elim_inr]; split_ifs
      · rfl
      · rw [zero_smul, smul_zero]

/-- the two sines, with integer arguments -/
noncomputable def sa (χ : Bicolouring cs) (m : ℕ) (t : ℤ) : ℝ := Real.sin ((((m : ℤ) * t : ℤ) : ℝ) * Real.pi / ((per χ m : ℤ) : ℝ))

noncomputable def sb (χ : Bicolouring cs) (m : ℕ) (t : ℤ) : ℝ := Real.sin ((((m : ℤ) * t + 1 : ℤ) : ℝ) * Real.pi / ((per χ m : ℤ) : ℝ))

variable {p q : B → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
  (h0' : ∑ i, (p i * sa cs χ m (x i).1) • lw χ (x i) + ∑ j, (q j * sb cs χ m (y j).1) • ρ cs u (lw χ (y j)) = 0)

include hM hm2 hx hy hl h0' hp hq in
/-- the windows that begin near a half turn -/
theorem good {s k : ℤ} (h1 : 0 ≤ s) (h2 : s ≤ per χ m - χ.order) (h3 : 2 * k - 1 ≤ (m : ℤ) * s - m * k * χ.order) (h4 : (m : ℤ) * s - m * k * χ.order ≤ m + 2 * k) :
    Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (s - 1) = 0 := by
  have hL0 := per_pos cs χ m
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hper : per χ m = (m : ℤ) * χ.order + 2 := rfl
  have hm3 : (2 : ℤ) ≤ m := by exact_mod_cast hm2
  refine nrg cs χ hM hm2 hx hy hl h0' (fun i j h5 h6 h7 => ?_) fun i j h5 h6 h7 => ?_
  · have e1 := mul_le_mul_of_nonneg_left (show (x i).1 ≤ s - 1 by omega) hm0
    have e2 := mul_le_mul_of_nonneg_left (show s - χ.order ≤ (x i).1 by omega) hm0
    have e3 := mul_le_mul_of_nonneg_left (show s ≤ (y j).1 by omega) hm0
    have e4 := mul_le_mul_of_nonneg_left (show (y j).1 ≤ s - 1 + χ.order by omega) hm0
    have a1 := sg (N := (m : ℤ) * (x i).1) (k := k - 1) hL0 (by rw [hper]; linarith) (by rw [hper]; linarith)
    have a2 := sg (N := (m : ℤ) * (y j).1 + 1) (k := k) hL0 (by rw [hper]; linarith) (by rw [hper]; linarith)
    rw [zpow_sub_one₀ (by norm_num)] at a1
    have a3 := mul_nonneg a1 a2
    have a4 : ((-1 : ℝ) ^ k * (-1)⁻¹ * sa cs χ m (x i).1) * ((-1 : ℝ) ^ k * sb cs χ m (y j).1) = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * -(sa cs χ m (x i).1 * sb cs χ m (y j).1) := by
      rw [show ((-1 : ℝ))⁻¹ = -1 by norm_num]; ring
    change 0 ≤ ((-1 : ℝ) ^ k * (-1)⁻¹ * sa cs χ m (x i).1) * ((-1 : ℝ) ^ k * sb cs χ m (y j).1) at a3
    rw [a4, ee, one_mul] at a3
    have a5 := mul_nonneg (mul_nonneg (hp i) (hq j)) a3
    calc p i * sa cs χ m (x i).1 * (q j * sb cs χ m (y j).1) = -(p i * q j * -(sa cs χ m (x i).1 * sb cs χ m (y j).1)) := by ring
      _ ≤ 0 := by linarith
  · have r1 := (hx.lbl i).2.2
    have r2 := (hy.lbl j).2.1
    have h8 : s ≤ (y j).1 := by rcases h6 with h6 | h6 <;> omega
    have e1 := mul_le_mul_of_nonneg_left (show (x i).1 ≤ per χ m by omega) hm0
    have e2 := mul_le_mul_of_nonneg_left (show per χ m - χ.order ≤ (x i).1 by omega) hm0
    have e3 := mul_le_mul_of_nonneg_left r2 hm0
    have e4 := mul_le_mul_of_nonneg_left (show (y j).1 ≤ χ.order - 1 by omega) hm0
    have a1 := sg (N := (m : ℤ) * (x i).1) (k := (m : ℤ) - 1) hL0 (by rw [mul_sub] at e2; linarith) (by linarith)
    have a2 := sg (N := (m : ℤ) * (y j).1 + 1) (k := 0) hL0 (by linarith) (by rw [hper]; linarith)
    rw [zpow_sub_one₀ (by norm_num), zpow_natCast] at a1
    rw [zpow_zero, one_mul] at a2
    have a3 := mul_nonneg a1 a2
    change 0 ≤ ((-1 : ℝ) ^ m * (-1)⁻¹ * sa cs χ m (x i).1) * sb cs χ m (y j).1 at a3
    have a5 := mul_nonneg (mul_nonneg (hp i) (hq j)) a3
    calc (-1 : ℝ) ^ m * (p i * sa cs χ m (x i).1 * (q j * sb cs χ m (y j).1)) = -(p i * q j * ((-1 : ℝ) ^ m * (-1)⁻¹ * sa cs χ m (x i).1 * sb cs χ m (y j).1)) := by
          rw [show ((-1 : ℝ))⁻¹ = -1 by norm_num]; ring
      _ ≤ 0 := by linarith

include hM hm2 hx hy hl h0' hp hq in
/-- each time lies in a block -/
theorem cover {τ : ℤ} (h1 : 0 ≤ τ) (h2 : τ < per χ m) : (∀ i, (x i).1 = τ → p i * sa cs χ m (x i).1 = 0) ∧ ∀ j, (y j).1 = τ → q j * sb cs χ m (y j).1 = 0 := by
  have hL0 := per_pos cs χ m
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hm2' : (2 : ℤ) ≤ m := by exact_mod_cast hm2
  have hper : per χ m = (m : ℤ) * χ.order + 2 := rfl
  have hh2 : (2 : ℤ) ≤ χ.order := by exact_mod_cast two_le_ord cs χ hM
  have gd := fun {s k : ℤ} => good (s := s) (k := k) cs χ hM hm2 hx hy hl hp hq h0'
  have last : Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (per χ m - 1) = 0 := by
    have h3 := gd (s := 0) (k := 0) le_rfl (by rw [hper]; nlinarith) (by simp) (by simp)
    have h4 : (GG).c (Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (0 - 1)) =
        Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (per χ m - 1) := by
      unfold Yt
      simp only [map_add, map_sum, map_smul]
      have h5 : ∀ (z : B → ℤ × V), Lst cs χ m z → ∀ i, (GG).c (ρ cs (gg ^ (kp (z i).1 (0 - 1))) (lw χ (z i))) = ρ cs (gg ^ (kp (z i).1 (per χ m - 1))) (lw χ (z i)) := by
        intro z hz i
        have := (hz.lbl i).2
        unfold kp
        rw [ite_eq_right (by omega), ite_eq_left (by omega), g_ginv, rep_zero]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [h5 x hx]
      · exact Finset.sum_congr rfl fun i _ => by rw [h5 y hy]
    rw [← h4, h3, map_zero]
  have blk : ∀ s s' k : ℤ, Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (s - 1) = 0 →
      Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (s' - 1) = 0 → s ≤ τ → τ < s' → s' ≤ s + χ.order →
      k * per χ m ≤ m * s → (m : ℤ) * (s' - 1) + 1 ≤ (k + 1) * per χ m →
      (∀ i, (x i).1 = τ → p i * sa cs χ m (x i).1 = 0) ∧ ∀ j, (y j).1 = τ → q j * sb cs χ m (y j).1 = 0 := by
    intro s s' k g1 g2 g3 g4 g5 g6 g7
    have h3 := block cs χ hM hx hy g1 g2 g5 (by omega) (σ := (-1 : ℝ) ^ k) (zpow_ne_zero _ (by norm_num)) (fun i h5 h6 => ?_) fun i h5 h6 => ?_
    · exact ⟨fun i h => h3.1 i (by omega) (by omega), fun i h => h3.2 i (by omega) (by omega)⟩
    · have e1 := mul_le_mul_of_nonneg_left h5 hm0
      have e2 := mul_le_mul_of_nonneg_left (show (x i).1 ≤ s' - 1 by omega) hm0
      have := mul_nonneg (hp i) (sg (N := (m : ℤ) * (x i).1) (k := k) hL0 (by linarith) (by linarith))
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by change _ = (-1 : ℝ) ^ k * (p i * Real.sin _); ring
    · have e1 := mul_le_mul_of_nonneg_left h5 hm0
      have e2 := mul_le_mul_of_nonneg_left (show (y i).1 ≤ s' - 1 by omega) hm0
      have := mul_nonneg (hq i) (sg (N := (m : ℤ) * (y i).1 + 1) (k := k) hL0 (by linarith) (by linarith))
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by change _ = (-1 : ℝ) ^ k * (q i * Real.sin _); ring
  rcases eq_or_lt_of_le h1 with rfl | h3
  ·
    exact blk 0 1 0 (gd (k := 0) le_rfl (by rw [hper]; nlinarith) (by simp) (by simp)) (gd (s := 1) (k := 0) (by norm_num) (by rw [hper]; nlinarith) (by simp) (by simp)) le_rfl (by norm_num)
      (by linarith) (by simp) (by rw [hper]; nlinarith)
  obtain ⟨k, j, hk, hj0, hj1⟩ : ∃ k j : ℤ, τ = k * χ.order + 1 + j ∧ 0 ≤ j ∧ j < χ.order := by
    refine ⟨(τ - 1) / χ.order, (τ - 1) % χ.order, ?_, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have := Int.emod_add_mul_ediv (τ - 1) χ.order
    linarith [mul_comm (χ.order : ℤ) ((τ - 1) / χ.order)]
  have hk0 : 0 ≤ k := by
    by_contra hcon
    have : k * χ.order ≤ -1 * χ.order := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hkm : k ≤ m := by
    by_contra hcon
    have : ((m : ℤ) + 1) * χ.order ≤ k * χ.order := mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [hper] at h2; linarith
  have gA : ∀ k : ℤ, 0 ≤ k → 2 * k - 1 ≤ m → Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (k * χ.order + 1 - 1) = 0 := by
    intro k g1 g2
    have g3 : k ≤ (m : ℤ) - 1 := by omega
    have g4 := mul_le_mul_of_nonneg_right g3 (show (0 : ℤ) ≤ χ.order by omega)
    have g5 := mul_nonneg g1 (show (0 : ℤ) ≤ χ.order by omega)
    exact gd (k := k) (by linarith) (by rw [hper]; linarith) (by linarith) (by linarith)
  have gB : ∀ k : ℤ, 0 ≤ k → (m : ℤ) ≤ 2 * k → k ≤ m → Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (k * χ.order + 2 - 1) = 0 := by
    intro k g1 g2 g3
    rcases eq_or_lt_of_le g3 with rfl | g3
    · exact last
    · have g4 := mul_le_mul_of_nonneg_right (show k ≤ (m : ℤ) - 1 by omega) (show (0 : ℤ) ≤ χ.order by omega)
      have g5 := mul_nonneg g1 (show (0 : ℤ) ≤ χ.order by omega)
      exact gd (k := k) (by linarith) (by rw [hper]; linarith) (by linarith) (by linarith)
  have gB' : ∀ k : ℤ, 0 ≤ k → (m : ℤ) ≤ 2 * k → 2 * k - 1 ≤ m → Yt cs χ x y (fun i => p i * sa cs χ m (x i).1) (fun j => q j * sb cs χ m (y j).1) (k * χ.order + 2 - 1) = 0 :=
    fun k g1 g2 g3 => gB k g1 g2 (by omega)
  by_cases c1 : 2 * k < m
  ·
    refine blk (k * χ.order + 1) ((k + 1) * χ.order + 1) k (gA k hk0 (by omega)) (gA (k + 1) (by omega) (by omega)) (by omega) (by linarith) (by linarith) (by rw [hper]; linarith) (by rw [hper]; linarith)
  · by_cases c2 : j = 0
    · subst c2
      by_cases c3 : 2 * k - 1 ≤ m
      ·
        by_cases c4 : 2 * k = m
        · exact blk (k * χ.order + 1) (k * χ.order + 2) k (gA k hk0 c3) (gB' k hk0 (by omega) c3) (by omega) (by omega) (by omega) (by rw [hper]; linarith) (by rw [hper]; linarith)
        · have c5 : (m : ℤ) + 1 ≤ 2 * k := by omega
          exact blk (k * χ.order + 1) (k * χ.order + 2) (k - 1) (gA k hk0 c3) (gB' k hk0 (by omega) c3) (by omega) (by omega) (by omega) (by rw [hper]; nlinarith) (by rw [hper]; linarith)
      · exact blk ((k - 1) * χ.order + 2) (k * χ.order + 2) (k - 1) (gB (k - 1) (by omega) (by omega) (by omega)) (gB k hk0 (by omega) hkm) (by linarith) (by omega) (by linarith)
          (by rw [hper]; linarith) (by rw [hper]; linarith)
    · have hkm' : k ≤ (m : ℤ) - 1 := by
        by_contra hcon
        have : k = m := by omega
        rw [this] at hk; rw [hper] at h2; omega
      exact blk (k * χ.order + 2) ((k + 1) * χ.order + 2) k (gB k hk0 (by omega) hkm) (gB (k + 1) (by omega) (by omega) (by omega)) (by omega) (by linarith) (by linarith)
        (by rw [hper]; linarith) (by rw [hper]; linarith)

end

theorem unitProof_FUSSPT : UNIT_FUSSPT := by
  intro B W _ _ M _ _ cs hM χ m hm x y hx hy u hl p q hp hq h0
  have ea : ∀ t : ℤ, Real.sin ((m : ℝ) * (t : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) = sa cs χ m t := fun t => by
    unfold sa per; push_cast; rfl
  have eb : ∀ t : ℤ, Real.sin (((m : ℝ) * (t : ℝ) + 1) * Real.pi / ((m : ℝ) * χ.order + 2)) = sb cs χ m t := fun t => by
    unfold sb per; push_cast; rfl
  simp only [ea, eb] at h0 ⊢
  constructor
  · intro i
    exact (cover cs χ hM hm hx hy hl hp hq h0 (hx.lbl i).2.1 (hx.lbl i).2.2).1 i rfl
  · intro j
    exact (cover cs χ hM hm hx hy hl hp hq h0 (hy.lbl j).2.1 (hy.lbl j).2.2).2 j rfl

end FUSSP1
