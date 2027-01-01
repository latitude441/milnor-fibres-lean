/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorSteps.SqMulRe

@[expose] public section

/-!
# The model fibre and the dual map

HAND PROOF. The model space `Mo` is the set of the `(ξ, η, l)` with `l^D (ξ⁴ - 1 + ∑ η_i²) = 1`. (1) `ch` is the projective chart `z = s - i`, `y_i = s² η_i / (2 - 2i)` with `s = 2i/(1 + ξ)`. By computation `(ξ⁴ - 1 + ∑ η²)(1 - iz)⁴ = 8i · (-G(z, y))` with `G = z³ - z + ∑ y²` (`ch_G`), because `1 - iz = -is`, `sξ = 2i - s` and `(2 - 2i)² = -8i`. So the last coordinate `l` times the branch `bf` is a `D`-th root of unity `mf` (`mf_pow`). The roots of unity are isolated (`root_iso`), so `mf` is locally constant where it is continuous. (2) The closed set `Cs` is given by `|1 + ξ| ≥ 1/2`, `ch ∈ Kc` and `mf = 1`. The dual map `q0` is the quotient of the normal coordinates by the tube function `df` on `Cs` where `df > 0`, and `∞` elsewhere. (3) `ch_size`: for a point with `ch ∈ Kc` the strict estimates of `Kc` give `9/10 ≤ |s| ≤ 3`, so `|1 + ξ| > 1/2` and `|ξ|, |η_i| ≤ 6`. (4) `q0_cont`: by (3) and the strict inequalities on `Kc` the part of `Cs` with `df > 0` is open. Where `df = 0` on `Cs`, the normal coordinates are not 0, because `|nf| = min(1, |G|)/100 > 0`. So the collapse is continuous (`coll_cont`). (5) `q0_supp`: the points that do not go to `∞` are bounded by 6, by (3).

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

namespace PLTOP

open Topology OnePoint Set Filter Complex

section

variable {D m : ℕ}

/-- the model polynomial `ξ⁴ - 1 + Σ η²` -/
noncomputable def Gs (p : ℂ × (Fin m → ℂ)) : ℂ := p.1 ^ 4 - 1 + ∑ i, p.2 i ^ 2

theorem Gs_cont : Continuous (Gs (m := m)) := by unfold Gs; fun_prop

variable (D m)

/-- the model space `l^D G = 1` -/
def Mo : Type := {p : (ℂ × (Fin m → ℂ)) × ℂ // p.2 ^ D * Gs p.1 = 1}

noncomputable instance : TopologicalSpace (Mo D m) := instTopologicalSpaceSubtype

variable {D m}

/-- the chart `(z, y)` -/
noncomputable def ch (p : ℂ × (Fin m → ℂ)) : ℂ × (Fin m → ℂ) := (2 * I / (1 + p.1) - I, fun i => (2 * I / (1 + p.1)) ^ 2 / (2 - 2 * I) * p.2 i)

theorem two_sub : (2 - 2 * I : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

theorem two_sub_sq : (2 - 2 * I : ℂ) ^ 2 = -8 * I := by linear_combination 4 * I_sq

theorem ch_G {p : ℂ × (Fin m → ℂ)} (h : 1 + p.1 ≠ 0) : Gs p * (1 - I * (ch p).1) ^ 4 = 8 * I * (-Gf (ch p)) := by
  have hs : (2 * I / (1 + p.1)) * (1 + p.1) = 2 * I := div_mul_cancel₀ _ h
  set s := 2 * I / (1 + p.1) with hsd
  have e1 : (ch p).1 = s - I := rfl
  have e2 : ∀ i, (ch p).2 i = s ^ 2 / (2 - 2 * I) * p.2 i := fun i => rfl
  have e3 : (1 - I * (s - I)) ^ 4 = s ^ 4 := by
    have : 1 - I * (s - I) = -I * s := by linear_combination I_sq
    rw [this, mul_pow, neg_pow, I_pow_four]; ring
  have e4 : s * p.1 = 2 * I - s := by linear_combination hs
  have e5 : ∑ i, (ch p).2 i ^ 2 = s ^ 4 * (I / 8) * ∑ i, p.2 i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2, mul_pow, div_pow, two_sub_sq]
    have : (s ^ 2) ^ 2 / (-8 * I) = s ^ 4 * (I / 8) := by
      rw [div_eq_iff (by simp)]
      linear_combination (s ^ 4) * I_sq
    rw [this]
  have e6 : p.1 ^ 4 * s ^ 4 = (2 * I - s) ^ 4 := by rw [← e4]; ring
  unfold Gs Gf
  rw [e1, e3, e5]
  linear_combination e6 + (8 * I ^ 2 - 8 * I * s + s ^ 4 * ∑ i, p.2 i ^ 2) * I_sq

/-- the branch -/
noncomputable def mf (p : Mo D m) : ℂ := p.1.2 * bf D (ch p.1.1)

theorem Gs_ne (hD : D ≠ 0) (p : Mo D m) : Gs p.1.1 ≠ 0 := fun h => by have := p.2; rw [h, mul_zero] at this; exact zero_ne_one this

theorem Gf_ne (hD : D ≠ 0) (p : Mo D m) (h : 1 + p.1.1.1 ≠ 0) (h' : 1 - I * (ch p.1.1).1 ≠ 0) : Gf (ch p.1.1) ≠ 0 := fun h1 => by
  have h2 := ch_G h
  rw [h1, neg_zero, mul_zero] at h2
  exact mul_ne_zero (Gs_ne hD p) (pow_ne_zero _ h') h2

theorem ch_im {p : ℂ × (Fin m → ℂ)} (h : 1 + p.1 ≠ 0) : 1 - I * (ch p).1 ≠ 0 := by
  have : 1 - I * (ch p).1 = 2 / (1 + p.1) := by
    change 1 - I * (2 * I / (1 + p.1) - I) = _
    field_simp
    linear_combination (-1 + p.1) * I_sq
  rw [this]; exact div_ne_zero two_ne_zero h

theorem mf_pow (hD : D ≠ 0) (p : Mo D m) (h : 1 + p.1.1.1 ≠ 0) : mf p ^ D = 1 := by
  have h1 := ch_im h
  rw [mf, mul_pow, bf_pow hD (Gf_ne hD p h h1) h1, ← ch_G h, mul_div_cancel_right₀ _ (pow_ne_zero _ h1)]
  exact p.2

theorem root_iso (hD : D ≠ 0) : ∃ e > 0, ∀ w : ℂ, w ^ D = 1 → ‖w - 1‖ < e → w = 1 := by
  have h1 : {w : ℂ | w ^ D = 1}.Finite := by
    have h2 : {w : ℂ | w ^ D = 1} = ↑(Polynomial.nthRootsFinset D (1 : ℂ)) := by
      ext w; simp [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hD)]
    rw [h2]; exact Finset.finite_toSet _
  have h3 : IsOpen ({w : ℂ | w ^ D = 1} \ {1})ᶜ := (h1.subset diff_subset).isClosed.isOpen_compl
  obtain ⟨e, he, h4⟩ := Metric.isOpen_iff.1 h3 1 (fun h => h.2 rfl)
  refine ⟨e, he, fun w hw h5 => ?_⟩
  by_contra h6
  exact h4 (mem_ball_iff_norm.2 h5) ⟨hw, h6⟩

/-- the closed set that holds the tube -/
def Cs (D m : ℕ) : Set (Mo D m) := {p | (1 / 2 ≤ ‖1 + p.1.1.1‖ ∧ ch p.1.1 ∈ Kc) ∧ mf p = 1}

/-- the dual map: the collapse onto the normal space of the disc -/
noncomputable def q0 (D m : ℕ) : Mo D m → OnePoint (Nn m) := coll (Cs D m) (fun p => nf (ch p.1.1)) fun p => df (ch p.1.1)

theorem ne_of_half {ξ : ℂ} (h : 1 / 2 ≤ ‖1 + ξ‖) : 1 + ξ ≠ 0 := norm_pos_iff.1 (by linarith)

theorem ch_cont : ContinuousOn (ch (m := m)) {p | 1 / 2 ≤ ‖1 + p.1‖} := by
  have h1 : ContinuousOn (fun p : ℂ × (Fin m → ℂ) => 2 * I / (1 + p.1)) {p | 1 / 2 ≤ ‖1 + p.1‖} :=
    continuousOn_const.div (by fun_prop) fun p hp => ne_of_half hp
  refine (h1.sub continuousOn_const).prodMk (continuousOn_pi.2 fun i => ((h1.pow 2).div_const _).mul (by fun_prop))

theorem ch_size {p : ℂ × (Fin m → ℂ)} (h : 1 + p.1 ≠ 0) (hK : ch p ∈ Kc) (h0 : Gf (ch p) ≠ 0) : 1 / 2 < ‖1 + p.1‖ ∧ ‖p.1‖ ≤ 6 ∧ ∀ i, ‖p.2 i‖ ≤ 6 := by
  obtain ⟨h1, h2, h3, -, h4⟩ := Kc_strict hK h0
  set s := 2 * I / (1 + p.1) with hs
  have e1 : (ch p).1 = s - I := rfl
  have h5 := (nn_fst (ch p)).trans h4
  rw [e1] at h1 h2 h5
  simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero] at h1 h2 h5
  rw [abs_le] at h5
  have h6 : ‖s‖ ≤ 3 := (Complex.norm_le_abs_re_add_abs_im s).trans (by rw [abs_of_pos h1, abs_of_pos (by linarith [h5.1])]; linarith [h5.2])
  have h7 : 9 / 10 ≤ ‖s‖ := le_trans (by linarith [h5.1]) ((le_abs_self _).trans (Complex.abs_im_le_norm s))
  have h8 : ‖s‖ * ‖1 + p.1‖ = 2 := by rw [← norm_mul, hs, div_mul_cancel₀ _ h]; simp
  have h9 : ‖1 + p.1‖ ≤ 5 := by nlinarith [norm_nonneg (1 + p.1)]
  refine ⟨by nlinarith [norm_nonneg (1 + p.1)], ?_, fun i => ?_⟩
  · calc ‖p.1‖ = ‖(1 + p.1) - 1‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖1 + p.1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 6 := by rw [norm_one]; linarith
  · have e2 : (ch p).2 i = s ^ 2 / (2 - 2 * I) * p.2 i := rfl
    have h10 : ((ch p).2 i).re ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => ((ch p).2 i).re ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans h3
    have h11 : ((ch p).2 i).im ^ 2 ≤ 1 := ((Finset.single_le_sum (f := fun i => ((ch p).2 i).im ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans (nn_snd (ch p))).trans (by nlinarith [norm_nonneg (nf (ch p))])
    have h12 : ‖(ch p).2 i‖ ^ 2 ≤ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
    have h13 : ‖(2 - 2 * I : ℂ)‖ ^ 2 = 8 := by rw [← norm_pow, two_sub_sq]; simp
    have h14 : ‖s‖ ^ 2 * ‖p.2 i‖ = ‖(ch p).2 i‖ * ‖(2 - 2 * I : ℂ)‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_mul, e2, div_mul_eq_mul_div, div_mul_cancel₀ _ two_sub]
    have h15 : ‖(ch p).2 i‖ * ‖(2 - 2 * I : ℂ)‖ ≤ 4 := by
      refine abs_le_of_sq_le_sq' (b := 4) ?_ (by norm_num) |>.2
      rw [mul_pow, h13]; linarith
    have h16 : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (p.2 i)]

theorem q0_cont (hD : D ≠ 0) : Continuous (q0 D m) := by
  have hp : Continuous fun p : Mo D m => p.1.1 := continuous_fst.comp continuous_subtype_val
  let S0 : Set (Mo D m) := {p | 1 / 2 ≤ ‖1 + p.1.1.1‖}
  have hS0 : IsClosed S0 := isClosed_le continuous_const (by fun_prop)
  have hc : ContinuousOn (fun p : Mo D m => ch p.1.1) S0 := ch_cont.comp hp.continuousOn fun p h => h
  have hS1 : IsClosed (S0 ∩ (fun p : Mo D m => ch p.1.1) ⁻¹' Kc) := hc.preimage_isClosed_of_isClosed hS0 Kc_closed
  have hG : ∀ p ∈ S0, Gf (ch p.1.1) ≠ 0 := fun p h => Gf_ne hD p (ne_of_half h) (ch_im (ne_of_half h))
  have hm : ContinuousOn (mf (D := D) (m := m)) (S0 ∩ (fun p : Mo D m => ch p.1.1) ⁻¹' Kc) :=
    (continuous_snd.comp continuous_subtype_val).continuousOn.mul ((bf_cont D).comp (hc.mono inter_subset_left) fun p h => ⟨h.2, hG p h.1⟩)
  have hC : IsClosed (Cs D m) := hm.preimage_isClosed_of_isClosed hS1 isClosed_singleton
  have hcC : ContinuousOn (fun p : Mo D m => ch p.1.1) (Cs D m) := hc.mono fun p h => h.1.1
  refine coll_cont hC (nf_cont.comp_continuousOn hcC) (df_cont.comp_continuousOn hcC) ?_ ?_
  · obtain ⟨e, he, h1⟩ := root_iso hD
    let S2 : Set (Mo D m) := {p | 1 / 2 < ‖1 + p.1.1.1‖}
    have hS2 : IsOpen S2 := isOpen_lt continuous_const (by fun_prop)
    have hS20 : S2 ⊆ S0 := fun p h => le_of_lt (show 1 / 2 < ‖1 + p.1.1.1‖ from h)
    have hO : IsOpen (S2 ∩ (fun p : Mo D m => ch p.1.1) ⁻¹' Ko) := (hc.mono hS20).isOpen_inter_preimage hS2 Ko_open
    have h2 : {p : Mo D m | p ∈ Cs D m ∧ 0 < df (ch p.1.1)} = (S2 ∩ (fun p : Mo D m => ch p.1.1) ⁻¹' Ko) ∩ mf ⁻¹' Metric.ball 1 e := by
      ext p
      constructor
      · rintro ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
        exact ⟨⟨(ch_size (ne_of_half h3) h4 (hG p h3)).1, Kc_open h4 (hG p h3) h6⟩, by rw [mem_preimage, h5]; exact Metric.mem_ball_self he⟩
      · rintro ⟨⟨h3, h4⟩, h5⟩
        exact ⟨⟨⟨hS20 h3, Ko_sub h4⟩, h1 _ (mf_pow hD p (ne_of_half (hS20 h3))) (mem_ball_iff_norm.1 h5)⟩, h4.2.2.2⟩
    rw [h2]
    have h7 : S2 ∩ (fun p : Mo D m => ch p.1.1) ⁻¹' Ko ⊆ S0 ∩ (fun p : Mo D m => ch p.1.1) ⁻¹' Kc := fun p h => ⟨hS20 h.1, Ko_sub h.2⟩
    exact (hm.mono h7).isOpen_inter_preimage hO Metric.isOpen_ball
  · intro p hp h1 h2
    have h3 : 1 / 100 * min 1 ‖Gf (ch p.1.1)‖ - ‖nf (ch p.1.1)‖ = 0 := h1
    rw [h2, norm_zero, sub_zero] at h3
    have := norm_pos_iff.2 (hG p hp.1.1)
    have h4 : 0 < min 1 ‖Gf (ch p.1.1)‖ := by positivity
    linarith

theorem q0_supp (hD : D ≠ 0) {p : Mo D m} (h : q0 D m p ≠ ∞) : ‖p.1.1.1‖ ≤ 6 ∧ ∀ i, ‖p.1.1.2 i‖ ≤ 6 := by
  by_cases h1 : p ∈ Cs D m ∧ 0 < df (ch p.1.1)
  · have h2 := ne_of_half h1.1.1.1
    exact (ch_size h2 h1.1.1.2 (Gf_ne hD p h2 (ch_im h2))).2
  · exact absurd (coll_out h1) h

end

end PLTOP
