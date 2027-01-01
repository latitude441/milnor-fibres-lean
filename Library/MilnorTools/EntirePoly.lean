/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TurnUniq

@[expose] public section

/-!
# The global solutions of even level are polynomials

HAND PROOF. (1) `entire_poly`: an entire function of one variable that grows at most like a power is a polynomial, by induction on the power with Liouville's
theorem at the start. Several variables are treated on lines. (2) `ex_A`: the solutions on a tube are continued across the walls. A half turn round a wall acts
on the solutions by a linear map, and for even level this map has order two (`Tr_Tr`), so the continuation is a representation of `W`. (3) `glob`: hence each
solution on the tube extends to one single-valued solution on all points off the mirrors. (4) `glob_bdd`: it is bounded on bounded sets, so it extends over the
mirrors; `glob_hom`: it is homogeneous of degree `(m/2) h + 1`. (5) `glob_poly`: by (1) it is a homogeneous polynomial of this degree. (6) `polys`: the simple
reflections act on these polynomials by the matrices of (2), because the identity holds on the tubes and these are dense. The Jacobian determinant is a constant
times the `m`-th power of the product of the mirror forms. The identity holds on one tube, and the two sides are analytic. The constant is not `0`, because the
Jacobian is not `0` at a point of the tube.

FIDELITY. Support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace POLYM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism)

open CLHREAL (wC)

open OBEDGE (tube)

/-- the regular points of `V_ℂ`: the points on no mirror -/
def Rg {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) : Set (B → ℂ) := {z | ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0}

end POLYM

section

open Topology Filter

namespace POLYM

/-- a function that is holomorphic and locally bounded off a finite set extends to an entire function -/
theorem rem_fin (Z : Finset ℂ) : ∀ g : ℂ → ℂ, (∀ ζ ∉ Z, DifferentiableAt ℂ g ζ) → (∀ R : ℝ, ∃ C : ℝ, ∀ ζ ∉ Z, ‖ζ‖ ≤ R → ‖g ζ‖ ≤ C) → ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ ζ ∉ Z, G ζ = g ζ := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact fun g h _ => ⟨g, fun ζ => h ζ (Finset.notMem_empty _), fun _ _ => rfl⟩
  | insert c Z hc ih =>
    intro g h hb
    set g₁ := Function.update g c (limUnder (𝓝[≠] c) g) with hg₁
    have e1 : ∀ ζ, ζ ≠ c → g₁ ζ = g ζ := fun ζ hζ => Function.update_of_ne hζ _ _
    set s : Set ℂ := (Z : Set ℂ)ᶜ ∩ Metric.ball c 1 with hs
    have hso : IsOpen s := Z.finite_toSet.isClosed.isOpen_compl.inter Metric.isOpen_ball
    have hsc : c ∈ s := ⟨hc, Metric.mem_ball_self one_pos⟩
    have h1 : DifferentiableOn ℂ g₁ s := by
      refine Complex.differentiableOn_update_limUnder_of_bddAbove (hso.mem_nhds hsc) (fun ζ hζ => (h ζ ?_).differentiableWithinAt) ?_
      · rw [Finset.mem_insert]; push Not; exact ⟨hζ.2, hζ.1.1⟩
      · obtain ⟨C, hC⟩ := hb (‖c‖ + 1)
        refine ⟨C, ?_⟩
        rintro _ ⟨ζ, hζ, rfl⟩
        refine hC ζ (by rw [Finset.mem_insert]; push Not; exact ⟨hζ.2, hζ.1.1⟩) ?_
        have h2 := Metric.mem_ball.1 hζ.1.2
        rw [dist_eq_norm] at h2
        have h3 := norm_add_le (ζ - c) c
        rw [sub_add_cancel] at h3
        linarith
    have k1 : ∀ ζ ∉ Z, DifferentiableAt ℂ g₁ ζ := fun ζ hζ => by
      by_cases h2 : ζ = c
      · subst h2; exact (h1 ζ hsc).differentiableAt (hso.mem_nhds hsc)
      · refine (h ζ (by rw [Finset.mem_insert]; push Not; exact ⟨h2, hζ⟩)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds h2] with y hy using e1 y hy
    have k2 : ∀ R : ℝ, ∃ C : ℝ, ∀ ζ ∉ Z, ‖ζ‖ ≤ R → ‖g₁ ζ‖ ≤ C := fun R => by
      obtain ⟨C, hC⟩ := hb R
      refine ⟨max C ‖g₁ c‖, fun ζ hζ hR => ?_⟩
      by_cases h2 : ζ = c
      · subst h2; exact le_max_right _ _
      · rw [e1 ζ h2]; exact (hC ζ (by rw [Finset.mem_insert]; push Not; exact ⟨h2, hζ⟩) hR).trans (le_max_left _ _)
    obtain ⟨G, hG, hGe⟩ := ih g₁ k1 k2
    refine ⟨G, hG, fun ζ hζ => ?_⟩
    rw [Finset.mem_insert] at hζ
    push Not at hζ
    rw [hGe ζ hζ.2, e1 ζ hζ.1]

/-- an entire function of growth `d` is a polynomial of degree at most `d` -/
theorem entire_poly (d : ℕ) : ∀ g : ℂ → ℂ, Differentiable ℂ g → (∃ C R : ℝ, 1 ≤ R ∧ ∀ ζ, R ≤ ‖ζ‖ → ‖g ζ‖ ≤ C * ‖ζ‖ ^ d) → ∃ r : ℕ → ℂ, ∀ ζ, g ζ = ∑ k ∈ Finset.range (d + 1), r k * ζ ^ k := by
  induction d with
  | zero =>
    rintro g hg ⟨C, R, -, h⟩
    have hb : Bornology.IsBounded (Set.range g) := by
      obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg.continuous.continuousOn
      refine isBounded_iff_forall_norm_le.2 ⟨max C C', ?_⟩
      rintro _ ⟨ζ, rfl⟩
      rcases le_total R ‖ζ‖ with h1 | h1
      · exact (by simpa using h ζ h1 : ‖g ζ‖ ≤ C).trans (le_max_left _ _)
      · exact (hC' ζ (by simpa using h1)).trans (le_max_right _ _)
    exact ⟨fun _ => g 0, fun ζ => by simpa using hg.apply_eq_apply_of_bounded hb ζ 0⟩
  | succ d ih =>
    rintro g hg ⟨C, R, hR, h⟩
    have h1 : Differentiable ℂ (dslope g 0) := by
      rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]; exact hg.differentiableOn
    have h2 : ∀ ζ, ζ ≠ 0 → dslope g 0 ζ = (g ζ - g 0) / ζ := fun ζ hζ => by
      rw [dslope_of_ne _ hζ, slope_def_field, sub_zero]
    obtain ⟨r, hr⟩ := ih _ h1 ⟨C + ‖g 0‖, R, hR, fun ζ hζ => by
      have h3 : 0 < ‖ζ‖ := by linarith
      have h4 : (1 : ℝ) ≤ ‖ζ‖ ^ (d + 1) := one_le_pow₀ (hR.trans hζ)
      rw [h2 ζ (norm_pos_iff.1 h3), norm_div, div_le_iff₀ h3]
      calc ‖g ζ - g 0‖ ≤ ‖g ζ‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ C * ‖ζ‖ ^ (d + 1) + ‖g 0‖ * ‖ζ‖ ^ (d + 1) := add_le_add (h ζ hζ) (le_mul_of_one_le_right (norm_nonneg _) h4)
        _ = _ := by ring⟩
    refine ⟨fun k => if k = 0 then g 0 else r (k - 1), fun ζ => ?_⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel, if_true, pow_zero, mul_one]
    by_cases hζ : ζ = 0
    · subst hζ
      rw [Finset.sum_eq_zero fun k _ => by rw [pow_succ, mul_zero, mul_zero], zero_add]
    · have h3 := hr ζ
      rw [h2 ζ hζ, div_eq_iff hζ, Finset.sum_mul] at h3
      rw [← sub_eq_iff_eq_add, h3]
      exact Finset.sum_congr rfl fun k _ => by ring

/-- the coefficient of `ξ^d` -/
theorem coef_uniq {c r : ℕ → ℂ} {n : ℕ} (h : ∀ᶠ ξ : ℂ in 𝓝 0, HasSum (fun k => ξ ^ k • c k) (∑ k ∈ Finset.range n, r k * ξ ^ k)) {d : ℕ} (hd : d < n) : c d = r d := by
  let p₁ : FormalMultilinearSeries ℂ ℂ ℂ := fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (c k)
  let p₂ : FormalMultilinearSeries ℂ ℂ ℂ := fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (if k < n then r k else 0)
  have h1 : HasFPowerSeriesAt (fun ξ : ℂ => ∑ k ∈ Finset.range n, r k * ξ ^ k) p₁ 0 := by
    refine hasFPowerSeriesAt_iff.2 ?_
    filter_upwards [h] with ξ hξ
    rw [zero_add]
    have : ∀ k, p₁.coeff k = c k := fun k => by simp [p₁, FormalMultilinearSeries.coeff]
    simpa only [this] using hξ
  have h2 : HasFPowerSeriesAt (fun ξ : ℂ => ∑ k ∈ Finset.range n, r k * ξ ^ k) p₂ 0 := by
    refine hasFPowerSeriesAt_iff.2 (Eventually.of_forall fun ξ => ?_)
    rw [zero_add]
    have : ∀ k, p₂.coeff k = if k < n then r k else 0 := fun k => by simp [p₂, FormalMultilinearSeries.coeff]
    simp only [this]
    have h3 : ∑ k ∈ Finset.range n, r k * ξ ^ k = ∑ k ∈ Finset.range n, ξ ^ k • (if k < n then r k else 0) := Finset.sum_congr rfl fun k hk => by
      rw [if_pos (Finset.mem_range.1 hk), smul_eq_mul, mul_comm]
    rw [h3]
    exact hasSum_sum_of_ne_finset_zero fun k hk => by rw [if_neg (fun h => hk (Finset.mem_range.2 h)), smul_zero]
  have h3 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff d) (h1.eq_formalMultilinearSeries h2)
  simpa [p₁, p₂, FormalMultilinearSeries.coeff, hd] using h3

section Pol

variable {B : Type} [Fintype B] [DecidableEq B]

/-- a homogeneous function that is analytic at `u`, and holomorphic and locally bounded on the line `z + ζ u` off a finite set, has at `z` the value of the coefficient of degree `d` of its power series at `u` -/
theorem line_val {P : (B → ℂ) → ℂ} {u : B → ℂ} {ps : FormalMultilinearSeries ℂ (B → ℂ) ℂ} (hps : HasFPowerSeriesAt P ps u) {d : ℕ} {z : B → ℂ} {Z : Finset ℂ} (h0 : (0 : ℂ) ∉ Z)
    (hd : ∀ ζ ∉ Z, DifferentiableAt ℂ (fun ζ : ℂ => P (z + ζ • u)) ζ) (hb : ∀ R : ℝ, ∃ C : ℝ, ∀ ζ ∉ Z, ‖ζ‖ ≤ R → ‖P (z + ζ • u)‖ ≤ C)
    (hh : ∀ᶠ ξ : ℂ in 𝓝 0, ξ ≠ 0 → P (z + ξ⁻¹ • u) = ξ⁻¹ ^ d * P (u + ξ • z)) : P z = ps d fun _ => z := by
  obtain ⟨G, hG, hGe⟩ := rem_fin Z _ hd hb
  have hc : Tendsto (fun ξ : ℂ => u + ξ • z) (𝓝 0) (𝓝 u) := by
    have h1 : Continuous fun ξ : ℂ => u + ξ • z := by fun_prop
    have h2 := h1.tendsto 0
    rwa [zero_smul, add_zero] at h2
  have hZ : ∀ᶠ ξ : ℂ in 𝓝 0, ξ ≠ 0 → ξ⁻¹ ∉ Z := by
    have h1 : ∀ᶠ ξ : ℂ in 𝓝 0, ∀ c ∈ Z, ξ * c ≠ 1 := by
      rw [Filter.eventually_all_finset]
      intro c _
      have h2 : Continuous fun ξ : ℂ => ξ * c := by fun_prop
      have h3 := h2.tendsto 0
      rw [zero_mul] at h3
      exact h3.eventually_ne zero_ne_one
    filter_upwards [h1] with ξ h2 h3 h4
    exact h2 _ h4 (mul_inv_cancel₀ h3)
  have hrel : ∀ᶠ ξ : ℂ in 𝓝 0, ξ ≠ 0 → G ξ⁻¹ = ξ⁻¹ ^ d * P (u + ξ • z) := by
    filter_upwards [hZ, hh] with ξ h1 h2 h3
    rw [hGe _ (h1 h3)]; exact h2 h3
  have hbd : ∀ᶠ ξ : ℂ in 𝓝 0, ‖P (u + ξ • z)‖ ≤ ‖P u‖ + 1 := by
    have h1 := (hps.continuousAt.tendsto.comp hc).norm
    exact (h1.eventually (gt_mem_nhds (lt_add_one ‖P u‖))).mono fun ξ h => h.le
  obtain ⟨r, hr⟩ := entire_poly d G hG (by
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hrel.and hbd)
    refine ⟨‖P u‖ + 1, max 1 (2 / ε), le_max_left _ _, fun ζ hζ => ?_⟩
    have h2 : 2 / ε ≤ ‖ζ‖ := (le_max_right _ _).trans hζ
    have h3 : 0 < ‖ζ‖ := lt_of_lt_of_le (by positivity) h2
    have h4 : dist ζ⁻¹ 0 < ε := by
      rw [dist_zero_right, norm_inv, inv_lt_comm₀ h3 hε]
      refine lt_of_lt_of_le ?_ h2
      rw [inv_eq_one_div]; exact div_lt_div_of_pos_right one_lt_two hε
    obtain ⟨h5, h6⟩ := h1 h4
    have h7 := h5 (inv_ne_zero (norm_pos_iff.1 h3))
    rw [inv_inv] at h7
    rw [h7, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right h6 (by positivity))
  have h1 : (ps d fun _ => z) = r (d - d) := by
    refine coef_uniq (c := fun k => ps k fun _ => z) (r := fun k => r (d - k)) (n := d + 1) ?_ (Nat.lt_succ_self d)
    have h2 : ∀ᶠ ξ : ℂ in 𝓝 0, HasSum (fun k => ξ ^ k • ps k fun _ => z) (P (u + ξ • z)) := by
      have h3 : Tendsto (fun ξ : ℂ => ξ • z) (𝓝 0) (𝓝 0) := by
        have h4 : Continuous fun ξ : ℂ => ξ • z := by fun_prop
        have h5 := h4.tendsto 0
        rwa [zero_smul] at h5
      filter_upwards [h3.eventually hps.eventually_hasSum] with ξ hξ
      refine hξ.congr_fun fun k => ?_
      have := (ps k).map_smul_univ (fun _ => ξ) (fun _ => z)
      simpa using this.symm
    have h3 : ∀ᶠ ξ : ℂ in 𝓝 0, ξ ≠ 0 → P (u + ξ • z) = ∑ k ∈ Finset.range (d + 1), r (d - k) * ξ ^ k := by
      filter_upwards [hrel] with ξ h4 h5
      have h6 := h4 h5
      rw [hr, inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero d h5)] at h6
      rw [← h6, Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h7 : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have h8 : d + 1 - 1 - k = d - k := by omega
      rw [h8]
      have h9 : ξ ^ d = ξ ^ k * ξ ^ (d - k) := by rw [← pow_add]; congr 1; omega
      rw [h9, inv_pow]
      field_simp
    have hcP : ContinuousAt (fun ξ : ℂ => P (u + ξ • z)) 0 := by
      have h4 : ContinuousAt P (u + (0 : ℂ) • z) := by rw [zero_smul, add_zero]; exact hps.continuousAt
      exact ContinuousAt.comp (f := fun ξ : ℂ => u + ξ • z) h4 (by fun_prop)
    have h4 : P (u + (0 : ℂ) • z) = ∑ k ∈ Finset.range (d + 1), r (d - k) * (0 : ℂ) ^ k := by
      have h5 : ContinuousAt (fun ξ : ℂ => ∑ k ∈ Finset.range (d + 1), r (d - k) * ξ ^ k) 0 := by fun_prop
      refine tendsto_nhds_unique ((hcP.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[≠] (0 : ℂ)) _)) ((h5.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with ξ h6 h7 using (h6 h7).symm
    filter_upwards [h2, h3] with ξ h5 h6
    by_cases h7 : ξ = 0
    · subst h7; rw [← h4]; exact h5
    · rw [← h6 h7]; exact h5
  rw [h1, Nat.sub_self]
  have h2 := hr 0
  rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [zero_pow hk, mul_zero]) (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos d)) h), pow_zero, mul_one] at h2
  rw [← h2, hGe 0 h0, zero_smul, add_zero]

/-- the polynomial of a multilinear form on the diagonal -/
theorem diag_poly {d : ℕ} (φ : ContinuousMultilinearMap ℂ (fun _ : Fin d => (B → ℂ)) ℂ) : ∃ P : MvPolynomial B ℂ, P.IsHomogeneous d ∧ ∀ z, MvPolynomial.eval z P = φ fun _ => z := by
  refine ⟨∑ r : Fin d → B, MvPolynomial.C (φ fun i => Pi.single (r i) 1) * ∏ i, MvPolynomial.X (r i), ?_, fun z => ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => ?_
    have h1 : (∏ i : Fin d, (MvPolynomial.X (r i) : MvPolynomial B ℂ)).IsHomogeneous (∑ _i : Fin d, 1) := MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    have h2 := (MvPolynomial.isHomogeneous_C B (φ fun i => Pi.single (r i) 1)).mul h1
    simpa using h2
  · have h1 : z = ∑ b, z b • (Pi.single b 1 : B → ℂ) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
    have h2 : (φ fun _ => z) = φ fun _ : Fin d => ∑ b, z b • (Pi.single b 1 : B → ℂ) := by rw [← h1]
    rw [h2, ContinuousMultilinearMap.map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [φ.map_smul_univ (fun i => z (r i)) fun i => Pi.single (r i) 1, map_mul, MvPolynomial.eval_C, map_prod, smul_eq_mul, mul_comm]
    simp only [MvPolynomial.eval_X]

end Pol

end POLYM

end

section

open Topology Filter

namespace POLYM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open BOUNDM (BVm expand)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube)

open CLBOUND (re2c_cl)

open HREALM

open CLHREAL (wC wC_mul wC_one wC_inv wC_inv' wC_ptt PR mem_PR simple_PR pr_cv pr_wC cv_add cv_smul ptt ptt_surj gf_pos Up isOpen_Up convex_Up noM_iff noM_Up rho_ex pre isOpen_pre convex_pre noM_pre ptt_tube ptt_Up lc gen ptt_tube_iff ptt_Up_iff Bx isOpen_Bx convex_Bx box_Bx mem_Bx ex_Bx ex_g om_cCh pb pb_or pb_mem pr_neg)

open CLHREAL.Alg (Tr)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Glob

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {a : B → B → ℂ}

theorem Rg_iff {z : B → ℂ} : z ∈ Rg cs ↔ ∀ b ∈ PR cs, pr M b z ≠ 0 := by
  have h := noM_iff cs (U := {z})
  constructor
  · intro hz; exact h.1 (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hz) z rfl
  · intro hz; exact h.2 (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hz) z rfl

theorem Rg_open : IsOpen (Rg cs) := by
  have h : Rg cs = ⋂ b ∈ PR cs, {z | pr M b z ≠ 0} := by ext z; simp only [Rg_iff, Set.mem_iInter, Set.mem_setOf_eq]
  rw [h]
  exact isOpen_biInter_finset fun b _ => isOpen_ne_fun (pr M b).continuous continuous_const

theorem Rg_tube : Tb ⊆ Rg cs := noMirror_tube cs

theorem Rg_wC (g : W) {z : B → ℂ} (hz : z ∈ Rg cs) : wC cs g z ∈ Rg cs := by
  have h := noM_pre cs g⁻¹ (U := Rg cs) fun y hy => hy
  exact h _ (by show wC cs g⁻¹ (wC cs g z) ∈ Rg cs; rw [wC_inv]; exact hz)

/-- a half turn of an even level has order 2 -/
theorem Tr_Tr (ha : ∀ j, a j j = -2) (j : B) (c : B → ℂ) : Tr a j (Tr a j c) = c := by
  rw [CLHREAL.Alg.Tr_apply a j (Tr a j c)]
  have h1 : ∑ k, a j k * Tr a j c k = -∑ k, a j k * c k := by
    have h2 : ∀ k, a j k * Tr a j c k = a j k * c k + (∑ l, a j l * c l) * (a j k * (Pi.single j 1 : B → ℂ) k) := fun k => by
      rw [CLHREAL.Alg.Tr_apply]
      show a j k * (c k + (∑ l, a j l * c l) * (Pi.single j 1 : B → ℂ) k) = _
      ring
    have h3 : ∑ k, a j k * (Pi.single j 1 : B → ℂ) k = -2 := by
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, ha, mul_one]
    simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h3]
    ring
  rw [h1, CLHREAL.Alg.Tr_apply]
  funext i
  simp

section

variable (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q)
  (ht : ∀ j k, IsTurnm cs χ m 1 j (p k) (fun z => p k z + a j k * p j z)) (ha : ∀ j, a j j = -2)

include hm hM hω E ht ha

/-- **the continuations through `V + iC` form a representation of `W`** -/
theorem ex_A : ∃ A : W → (B → ℂ) → B → ℂ, (∀ w c, Viam cs χ m w (lc p c) (lc p (A w c))) ∧ (∀ c, A 1 c = c) ∧ (∀ w k c, A (w * cs.simple k) c = Tr a k (A w c)) ∧ ∀ u w c, A (u * w) c = A w (A u c) := by
  have h1 : ∀ w c, ∃ c', Viam cs χ m w (lc p c) (lc p c') := fun w c => by
    obtain ⟨g, hg, F, k1, k2, k3⟩ := via_ex cs hM w (lc_sol cs E c)
    obtain ⟨c', hc'⟩ := lc_ex cs hm hM hω E hg
    exact ⟨c', F, k1, k2, fun z hz hz' => by rw [← hc' z hz]; exact k3 z hz hz'⟩
  choose A hA using h1
  have hu : ∀ {w c c'}, Viam cs χ m w (lc p c) (lc p c') → A w c = c' := fun {w c c'} h => lc_inj cs hM hω E (via_uniq cs (lc_sol cs E _) (lc_sol cs E _) (hA w c) h)
  have h2 : ∀ c, A 1 c = c := fun c => hu (via_one cs hM (lc_sol cs E c))
  have h3 : ∀ w k c, σ w (simpleRoot k) ∈ PR cs → A (w * cs.simple k) c = Tr a k (A w c) := fun w k c hp =>
    hu (via_step cs hp (lc_sol cs E _) (lc_sol cs E _) (hA w c) (lc_turn cs ht k _))
  have h4 : ∀ w k c, A (w * cs.simple k) c = Tr a k (A w c) := fun w k c => by
    have hr := F16.Glue.geometricRepresentation_mem_roots cs w (F16.Glue.simpleRoot_mem_roots cs k)
    rcases (F73.Bridge.root_nonneg_or_nonpos cs hr).1 with h | h
    · exact h3 w k c ((mem_PR cs).2 ⟨hr, h⟩)
    · have h5 : σ (w * cs.simple k) (simpleRoot k) = -σ w (simpleRoot k) := by rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg]
      have h6 : σ (w * cs.simple k) (simpleRoot k) ∈ PR cs := by
        refine (mem_PR cs).2 ⟨F16.Glue.geometricRepresentation_mem_roots cs _ (F16.Glue.simpleRoot_mem_roots cs k), fun i => ?_⟩
        rw [h5]; have := h i; simpa using this
      have h7 := h3 (w * cs.simple k) k c h6
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one] at h7
      rw [h7, Tr_Tr ha]
  refine ⟨A, hA, h2, h4, fun u w => ?_⟩
  refine cs.simple_induction_right (p := fun w => ∀ c, A (u * w) c = A w (A u c)) w (fun c => ?_) (fun w k ih c => ?_)
  · rw [mul_one, h2]
  · rw [← mul_assoc, h4, h4, ih]

end

/-- on `O` the function `F` is the global solution of the vector `c` -/
def OnC (cs : CoxeterSystem M W) (p : B → (B → ℂ) → ℂ) (A : W → (B → ℂ) → B → ℂ) (c : B → ℂ) (F : (B → ℂ) → ℂ) (O : Set (B → ℂ)) : Prop :=
  ∀ g : W, ∀ z ∈ O, wC cs g z ∈ OBEDGE.tube M → F z = lc p (A g⁻¹ c) (wC cs g z)

section

variable (hM : IsIrreducible M) (E : EBm cs χ m ω p q) {A : W → (B → ℂ) → B → ℂ}
  (hA : ∀ w c, Viam cs χ m w (lc p c) (lc p (A w c))) (hA' : ∀ u w c, A (u * w) c = A w (A u c))

include hM E hA hA'

/-- the global solution on `k⁻¹(V + iC)` -/
theorem up_glob (k : W) (c : B → ℂ) : ∃ F, (∀ z ∈ pre cs k (Up M), IsSolm cs χ m F z) ∧ OnC cs p A c F (pre cs k (Up M)) := by
  obtain ⟨r, hr⟩ := rho_ex cs
  have h0 : ptt r r ∈ Up M := by
    have := ptt_Up cs hr 1 r
    rwa [inv_one, F16.Glue.geometricRepresentation_one_apply, wC_one] at this
  set c0 := A k⁻¹ c with hc0
  obtain ⟨G, h1, h2⟩ := sol_ext cs χ m hM isOpen_Up convex_Up (noM_Up cs) isOpen_tube convex_tube h0 (ptt_tube hr r) (lc_sol cs E c0)
  refine ⟨fun z => G (wC cs k z), fun z hz => sol_pre cs χ m k h1 z hz, fun g z hz hz' => ?_⟩
  obtain ⟨G', k1, k2, k3⟩ := hA (k * g⁻¹) c0
  have h3 : Set.EqOn G G' (Up M) := sol_eqOn cs χ m convex_Up h1 k1 isOpen_tube h0 (ptt_tube hr r) (fun z hz hz' => by rw [h2 z hz hz', k2 z hz hz']) isOpen_Up
  have h4 : wC cs (k * g⁻¹) (wC cs g z) = wC cs k z := by rw [← wC_mul, inv_mul_cancel_right]
  have h5 := k3 _ hz' (by rw [h4]; exact hz)
  rw [h4, ← h3 hz, hc0, ← hA', ← mul_assoc, inv_mul_cancel, one_mul] at h5
  exact h5.symm

/-- the global solution on a product box -/
theorem box_glob (c : B → ℂ) {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O) (hbox : ∀ x y x' y', ptt x y ∈ O → ptt x' y' ∈ O → ptt x y' ∈ O) (hN : CLSOL.NoMirror cs O) {z₀ : B → ℂ} (h0 : z₀ ∈ O) :
    ∃ F, (∀ z ∈ O, IsSolm cs χ m F z) ∧ OnC cs p A c F O := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨x0, y0, rfl⟩ := ptt_surj z₀
  obtain ⟨ys, hys, k, hk⟩ : ∃ ys, ptt x0 ys ∈ O ∧ ∃ k : W, ∀ i, 0 < gf (simpleRoot i) (σ k ys) := by
    have t1 : Tendsto (fun t : ℝ => ptt x0 (y0 + t • r)) (𝓝[>] 0) (𝓝 (ptt x0 y0)) := by
      have h3 : Continuous fun t : ℝ => (ptt x0 y0 + (Complex.I * t) • cv r : B → ℂ) := by fun_prop
      have h4 := h3.tendsto 0
      simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero] at h4
      refine (h4.mono_left nhdsWithin_le_nhds).congr fun t => ?_
      rw [ptt, ptt, cv_add, cv_smul, smul_add, smul_smul, add_assoc]
    obtain ⟨t, h3, h4⟩ := ((t1.eventually (hO.mem_nhds h0)).and (gen cs hr y0)).exists
    exact ⟨_, h3, h4⟩
  have u0 : ptt x0 ys ∈ pre cs k (Up M) := (ptt_Up_iff cs k _ _).2 hk
  have oU := isOpen_pre cs k (isOpen_Up (M := M))
  have cU := convex_pre cs k (convex_Up (M := M))
  obtain ⟨F₀, k1, k2⟩ := up_glob cs hM E hA hA' k c
  obtain ⟨F, h1, h2⟩ := sol_ext cs χ m hM hO hOc hN oU cU hys u0 k1
  refine ⟨F, h1, fun g z hz hz' => ?_⟩
  obtain ⟨x1, y1, rfl⟩ := ptt_surj z
  have p1 : ptt x1 ys ∈ O := hbox _ _ _ _ hz hys
  have u1 : ptt x1 ys ∈ pre cs k (Up M) := (ptt_Up_iff cs k _ _).2 hk
  have q1 : wC cs g (ptt x1 ys) ∈ Tb := (ptt_tube_iff cs g _ _).2 ((ptt_tube_iff cs g _ _).1 hz')
  exact sol_eqOn cs χ m (U := O ∩ pre cs g Tb) (f := F) (g := fun z => lc p (A g⁻¹ c) (wC cs g z)) (hOc.inter (convex_pre cs g convex_tube)) (fun z hz => h1 z hz.1) (fun z hz => sol_pre cs χ m g (lc_sol cs E _) z hz.2) oU ⟨p1, q1⟩ u1
    (fun z hz hz' => by rw [h2 z hz hz'.1]; exact k2 g z hz hz'.2) (hO.inter (isOpen_pre cs g isOpen_tube)) ⟨hz, hz'⟩

theorem box_ex {z : B → ℂ} (hz : z ∈ Rg cs) : ∃ r, 0 < r ∧ CLSOL.NoMirror cs (Bx z r) := by
  obtain ⟨r, hr, h⟩ := ex_Bx ((Rg_open cs).mem_nhds hz)
  exact ⟨r, hr, h⟩

/-- **the global solution** -/
theorem glob (c : B → ℂ) : ∃ P : (B → ℂ) → ℂ, (∀ z ∈ Rg cs, IsSolm cs χ m P z) ∧ OnC cs p A c P (Rg cs) := by
  have h1 : ∀ z, ∃ F : (B → ℂ) → ℂ, z ∈ Rg cs → ∃ r, 0 < r ∧ (∀ y ∈ Bx z r, IsSolm cs χ m F y) ∧ OnC cs p A c F (Bx z r) := fun z => by
    by_cases hz : z ∈ Rg cs
    · obtain ⟨r, hr, hN⟩ := box_ex cs hM E hA hA' hz
      obtain ⟨F, h2, h3⟩ := box_glob cs hM E hA hA' c (isOpen_Bx z r) (convex_Bx z r) (box_Bx z r) hN (mem_Bx z hr)
      exact ⟨F, fun _ => ⟨r, hr, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose F hF using h1
  have key : ∀ z₀ ∈ Rg cs, ∀ r, 0 < r → (∀ y ∈ Bx z₀ r, IsSolm cs χ m (F z₀) y) → OnC cs p A c (F z₀) (Bx z₀ r) → ∀ z ∈ Bx z₀ r, z ∈ Rg cs → F z z = F z₀ z := fun z₀ h0 r hr h2 h3 z hz hzR => by
    obtain ⟨r', hr', k2, k3⟩ := hF z hzR
    have hO := (isOpen_Bx z₀ r).inter (isOpen_Bx z r')
    have hzO : z ∈ Bx z₀ r ∩ Bx z r' := ⟨hz, mem_Bx z hr'⟩
    obtain ⟨g, hg⟩ := ex_g cs z
    obtain ⟨z₁, h4, h5⟩ := (hg.and_eventually (hO.eventually_mem hzO)).exists
    exact sol_eqOn cs χ m ((convex_Bx z₀ r).inter (convex_Bx z r')) (fun y hy => k2 y hy.2) (fun y hy => h2 y hy.1) (isOpen_pre cs g isOpen_tube) h5 h4 (fun y hy hy' => by rw [k3 g y hy'.2 hy, h3 g y hy'.1 hy]) hO hzO
  refine ⟨fun z => F z z, fun z hz => ?_, fun g z hz hz' => ?_⟩
  · obtain ⟨r, hr, h2, h3⟩ := hF z hz
    refine SOLM.isSol_congr cs χ m ?_ (h2 z (mem_Bx z hr))
    filter_upwards [(isOpen_Bx z r).mem_nhds (mem_Bx z hr), (Rg_open cs).mem_nhds hz] with y hy hy' using (key z hz r hr h2 h3 y hy hy').symm
  · obtain ⟨r, hr, h2, h3⟩ := hF z hz
    exact h3 g z (mem_Bx z hr) hz'

end

/-- the regular points of the tubes are dense: a property that holds on the tubes and is closed holds at all points -/
theorem dense_tubes {S : Set (B → ℂ)} (hS : IsClosed S) (h : ∀ z ∈ Rg cs, (∃ g : W, wC cs g z ∈ Tb) → z ∈ S) (z : B → ℂ) : z ∈ S := by
  obtain ⟨g, hg⟩ := ex_g cs z
  refine hS.mem_of_frequently_of_tendsto (f := id) (b := 𝓝 z) (hg.mono fun y hy => h y ?_ ⟨g, hy⟩) tendsto_id
  have h1 := Rg_wC cs g⁻¹ (Rg_tube cs hy)
  rwa [wC_inv] at h1

section

variable (hM : IsIrreducible M) (E : EBm cs χ m ω p q) {A : W → (B → ℂ) → B → ℂ} {c : B → ℂ} {P : (B → ℂ) → ℂ}
  (h1 : ∀ z ∈ Rg cs, IsSolm cs χ m P z) (h2 : OnC cs p A c P (Rg cs))

include hM E h1

include h2 in
/-- the global solution is bounded on bounded sets -/
theorem glob_bdd (R : ℝ) : ∃ C : ℝ, ∀ z ∈ Rg cs, ‖z‖ ≤ R → ‖P z‖ ≤ C := by
  have hc : ∀ c, ContinuousOn (lc p c) (closure Tb) := fun c => (BOUNDM.BVm.sum cs χ m E.bv c Finset.univ).2
  have h3 : ∀ g : W, ∃ C : ℝ, ∀ z, wC cs g z ∈ Tb → ‖z‖ ≤ R + 1 → ‖lc p (A g⁻¹ c) (wC cs g z)‖ ≤ C := fun g => by
    have hK : IsCompact (closure Tb ∩ Metric.closedBall 0 (‖wC cs g‖ * (R + 1))) := (isCompact_closedBall _ _).inter_left isClosed_closure
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hc (A g⁻¹ c)).mono Set.inter_subset_left)
    refine ⟨C, fun z hz hR => hC _ ⟨subset_closure hz, ?_⟩⟩
    rw [mem_closedBall_zero_iff]
    exact ((wC cs g).le_opNorm z).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
  choose C hC using h3
  have := Fintype.ofFinite W
  refine ⟨∑ g, |C g|, fun z hz hR => ?_⟩
  by_contra hc'
  push Not at hc'
  have h4 : ∀ᶠ y in 𝓝 z, (∑ g, |C g|) < ‖P y‖ := (h1 z hz).1.continuousAt.norm.eventually (lt_mem_nhds hc')
  have h5 : ∀ᶠ y : B → ℂ in 𝓝 z, ‖y‖ < R + 1 := continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨g, hg⟩ := ex_g cs z
  obtain ⟨y, h6, ⟨h7, h8⟩, h9⟩ := (hg.and_eventually ((h4.and h5).and ((Rg_open cs).eventually_mem hz))).exists
  rw [h2 g y h9 h6] at h7
  have h10 := hC g y h6 h8.le
  have h11 := Finset.single_le_sum (f := fun g => |C g|) (fun _ _ => abs_nonneg _) (Finset.mem_univ g)
  linarith [le_abs_self (C g)]

/-- the global solution is homogeneous of degree `d = (m/2) h + 1` under complex scalings -/
theorem glob_hom {d : ℕ} (hd : (d : ℂ) = ((m : ℂ) * (χ.order : ℂ) + 2) / 2) {z : B → ℂ} (hz : z ∈ Rg cs) {ζ : ℂ} (hζ : ζ ≠ 0) : P (ζ • z) = ζ ^ d * P z := by
  have hR : ∀ ζ : ℂ, ζ ≠ 0 → ζ • z ∈ Rg cs := fun ζ hζ => (Rg_iff cs).2 fun b hb => by rw [map_smul, smul_eq_mul]; exact mul_ne_zero hζ ((Rg_iff cs).1 hz b hb)
  have h3 : ∀ ζ ∈ ({0}ᶜ : Set ℂ), HasDerivAt (fun ζ : ℂ => (ζ ^ d)⁻¹ * P (ζ • z)) 0 ζ := fun ζ hζ => by
    have hζ' : ζ ≠ 0 := hζ
    have hs := h1 _ (hR ζ hζ')
    have a1 : HasDerivAt (fun ζ : ℂ => ζ • z) z ζ := by simpa using (hasDerivAt_id ζ).smul_const z
    have a2 : HasDerivAt (fun ζ : ℂ => P (ζ • z)) (fderiv ℂ P (ζ • z) z) ζ := hs.1.differentiableAt.hasFDerivAt.comp_hasDerivAt ζ a1
    have a3 := ((hasDerivAt_pow d ζ).inv (pow_ne_zero d hζ')).mul a2
    have a4 : ζ * fderiv ℂ P (ζ • z) z = d * P (ζ • z) := by
      have := hs.2.self_of_nhds.2
      rw [map_smul, smul_eq_mul, ← hd] at this; exact this
    refine a3.congr_deriv ?_
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      have : fderiv ℂ P (ζ • z) z = 0 := by
        rw [Nat.cast_zero, zero_mul] at a4
        exact (mul_eq_zero.1 a4).resolve_left hζ'
      rw [this]; simp
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      have a5 : fderiv ℂ P (ζ • z) z = ((k + 1 : ℕ) : ℂ) * P (ζ • z) / ζ := by rw [eq_div_iff hζ', mul_comm]; exact a4
      rw [a5]
      simp only [Nat.add_sub_cancel, Pi.inv_apply]
      field_simp
      ring
  have h4 : IsPreconnected ({0}ᶜ : Set ℂ) := (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected
  have h5 := isOpen_compl_singleton.is_const_of_deriv_eq_zero h4 (fun ζ hζ => (h3 ζ hζ).differentiableAt.differentiableWithinAt) (fun ζ hζ => (h3 ζ hζ).deriv) (show ζ ∈ ({0}ᶜ : Set ℂ) from hζ) (show (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) from one_ne_zero)
  simp only [one_pow, inv_one, one_mul, one_smul] at h5
  rw [← h5, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hζ), one_mul]

include h2 in
/-- **the global solution is a polynomial** -/
theorem glob_poly {d : ℕ} (hd : (d : ℂ) = ((m : ℂ) * (χ.order : ℂ) + 2) / 2) : ∃ Q : MvPolynomial B ℂ, Q.IsHomogeneous d ∧ ∀ z ∈ Rg cs, MvPolynomial.eval z Q = P z := by
  classical
  obtain ⟨r, hr⟩ := rho_ex cs
  set u : B → ℂ := cv r with hu
  have hub : ∀ b ∈ PR cs, pr M b u ≠ 0 := fun b hb => by
    rw [hu, pr_cv]; exact_mod_cast (gf_pos cs hb fun i => by rw [hr]; exact one_pos).ne'
  have huR : u ∈ Rg cs := (Rg_iff cs).2 hub
  obtain ⟨ps, hps⟩ := (h1 u huR).1
  obtain ⟨Q, h3, h4⟩ := diag_poly (ps d)
  refine ⟨Q, h3, fun z hz => ?_⟩
  rw [h4]
  have hzb := (Rg_iff cs).1 hz
  set Z : Finset ℂ := (PR cs).image fun b => -(pr M b z / pr M b u) with hZ
  have hreg : ∀ ζ ∉ Z, z + ζ • u ∈ Rg cs := fun ζ hζ => (Rg_iff cs).2 fun b hb h0 => hζ (by
    rw [hZ, Finset.mem_image]
    refine ⟨b, hb, ?_⟩
    rw [map_add, map_smul, smul_eq_mul] at h0
    have := hub b hb
    have h9 : pr M b z = -(ζ * pr M b u) := by linear_combination h0
    rw [h9, neg_div, neg_neg, mul_div_assoc, div_self this, mul_one])
  refine (line_val hps (Z := Z) (fun h => ?_) (fun ζ hζ => ?_) (fun R => ?_) ?_).symm
  · obtain ⟨b, hb, h0⟩ := Finset.mem_image.1 h
    exact div_ne_zero (hzb b hb) (hub b hb) (neg_eq_zero.1 h0)
  · have h5 := (h1 _ (hreg ζ hζ)).1.differentiableAt
    exact DifferentiableAt.comp (f := fun ζ : ℂ => z + ζ • u) ζ h5 (by fun_prop)
  · obtain ⟨C, hC⟩ := glob_bdd cs hM E h1 h2 (‖z‖ + R * ‖u‖)
    refine ⟨C, fun ζ hζ hR => hC _ (hreg ζ hζ) ((norm_add_le _ _).trans ?_)⟩
    rw [norm_smul]
    have := mul_le_mul_of_nonneg_right hR (norm_nonneg u)
    linarith
  · have h5 : Tendsto (fun ξ : ℂ => u + ξ • z) (𝓝 0) (𝓝 u) := by
      have h1 : Continuous fun ξ : ℂ => u + ξ • z := by fun_prop
      have h2 := h1.tendsto 0
      rwa [zero_smul, add_zero] at h2
    filter_upwards [h5.eventually ((Rg_open cs).mem_nhds huR)] with ξ h6 h7
    rw [← glob_hom cs hM E h1 hd h6 (inv_ne_zero h7), smul_add, smul_smul, inv_mul_cancel₀ h7, one_smul, add_comm]

end

end Glob

end POLYM

end

section

open Topology Filter

namespace POLYM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube)

open HREALM

open CLHREAL (wC wC_mul wC_one wC_inv PR pr_cv ptt ptt_tube rho_ex lc)

open CLHREAL.Alg (Tr)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

theorem eval_an {B : Type} [Fintype B] (P : MvPolynomial B ℂ) (z : B → ℂ) : AnalyticAt ℂ (fun z => MvPolynomial.eval z P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add P Q h1 h2 => simp only [map_add]; exact h1.add h2
  | mul_X P i h =>
    have h1 : AnalyticAt ℂ (fun z : B → ℂ => z i) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) i).analyticAt z
    simp only [map_mul, MvPolynomial.eval_X]; exact h.mul h1

section Fin

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "Tb" => OBEDGE.tube M

theorem A_lin {a : B → B → ℂ} {A : W → (B → ℂ) → B → ℂ} (h1 : ∀ c, A 1 c = c) (h2 : ∀ w k c, A (w * cs.simple k) c = Tr a k (A w c)) (w : W) :
    ∀ (c c' : B → ℂ) (x : ℂ), A w (c + x • c') = A w c + x • A w c' := by
  refine cs.simple_induction_right (p := fun w => ∀ (c c' : B → ℂ) (x : ℂ), A w (c + x • c') = A w c + x • A w c') w (fun c c' x => by simp only [h1]) (fun w k ih c c' x => ?_)
  rw [h2, h2, h2, ih, map_add, map_smul]

theorem lc_add (p : B → (B → ℂ) → ℂ) (c c' : B → ℂ) (x : ℂ) (z : B → ℂ) : lc p (c + x • c') z = lc p c z + x * lc p c' z := by
  show ∑ i, (c i + x * c' i) * p i z = ∑ i, c i * p i z + x * ∑ i, c' i * p i z
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lc_single (p : B → (B → ℂ) → ℂ) (j : B) (z : B → ℂ) : lc p (Pi.single j 1) z = p j z := by
  show ∑ i, (Pi.single j 1 : B → ℂ) i * p i z = _
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_mul]

theorem Tr_single (a : B → B → ℂ) (j k : B) : Tr a j (Pi.single k 1) = Pi.single k 1 + a j k • (Pi.single j 1 : B → ℂ) := by
  rw [CLHREAL.Alg.Tr_apply, Finset.sum_eq_single k (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero]) (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, mul_one]

/-- the determinant of the partial derivatives is analytic -/
theorem Jm_an (P : B → MvPolynomial B ℂ) (z : B → ℂ) : AnalyticAt ℂ (fun z => (CLSOL.Jm (fun i z => MvPolynomial.eval z (P i)) z).det) z := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : B → ℂ)).analyticAt _).comp (eval_an (P (s i)) z).fderiv

theorem prodF_an (z : B → ℂ) : AnalyticAt ℂ (CLSOL.prodF cs) z := by
  unfold CLSOL.prodF
  refine Finset.analyticAt_fun_prod _ fun u _ => ?_
  split_ifs
  · exact (pr M u.1).analyticAt z
  · exact analyticAt_const

/-- solutions near a point with independent gradients span all solutions near the point -/
theorem span_uniq {P : B → (B → ℂ) → ℂ} {z₀ : B → ℂ} (hz : z₀ ∈ Rg cs) (hP : ∀ j, IsSolm cs χ m (P j) z₀) (hd : (CLSOL.Jm P z₀).det ≠ 0) {f : (B → ℂ) → ℂ} (hf : IsSolm cs χ m f z₀) :
    ∃! c : B → ℂ, ∀ᶠ z in 𝓝 z₀, f z = ∑ j, c j * P j z := by
  have hu : IsUnit (CLSOL.Jm P z₀).det := isUnit_iff_ne_zero.2 hd
  set g : B → ℂ := fun k => fderiv ℂ f z₀ (Pi.single k 1) with hg
  have hD : ∀ c : B → ℂ, ∀ k, fderiv ℂ (fun z => ∑ j, c j * P j z) z₀ (Pi.single k 1) = Matrix.vecMul c (CLSOL.Jm P z₀) k := fun c k => by
    have h1 : HasFDerivAt (fun z => ∑ j, c j * P j z) (∑ j, c j • fderiv ℂ (P j) z₀) z₀ := HasFDerivAt.fun_sum fun j _ => (hP j).1.differentiableAt.hasFDerivAt.const_mul (c j)
    rw [h1.fderiv, sum_apply]; rfl
  have hext : ∀ L L' : (B → ℂ) →L[ℂ] ℂ, (∀ k, L (Pi.single k 1) = L' (Pi.single k 1)) → L = L' := fun L L' h => by
    ext w
    have h1 : w = ∑ k, w k • (Pi.single k 1 : B → ℂ) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, h k]
  refine ⟨Matrix.vecMul g (CLSOL.Jm P z₀)⁻¹, ?_, fun c hc => ?_⟩
  · have h1 := sol_sum cs χ m Finset.univ hP (Matrix.vecMul g (CLSOL.Jm P z₀)⁻¹)
    obtain ⟨h2, h3⟩ := SOLM.isSol_lin cs χ m hf h1 1 (-1)
    have h4 : fderiv ℂ f z₀ = fderiv ℂ (fun z => ∑ j, Matrix.vecMul g (CLSOL.Jm P z₀)⁻¹ j * P j z) z₀ := hext _ _ fun k => by
      rw [hD, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
    have h5 := SOLM.sol_zero cs χ m h2 hz (by rw [h3, ← h4]; ext w; simp)
    exact h5.mono fun z hz => by linear_combination hz
  · have h1 : g = Matrix.vecMul c (CLSOL.Jm P z₀) := funext fun k => by rw [← hD, hg]; simp only; rw [Filter.EventuallyEq.fderiv_eq hc]
    show c = _
    rw [h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]

/-- **the polynomials, with the action of the simple reflections** -/
theorem polys (hm : 1 ≤ m) (he : Even m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) {a : B → B → ℂ}
    (ht : ∀ j k, IsTurnm cs χ m 1 j (p k) (fun z => p k z + a j k * p j z)) (ha : ∀ j, a j j = -2) : ∃ P : B → MvPolynomial B ℂ,
    (∀ j, (P j).IsHomogeneous (m / 2 * χ.order + 1)) ∧ (∀ j, ∀ z ∈ closure Tb, MvPolynomial.eval z (P j) = p j z) ∧ (∀ j, ∀ z ∈ Rg cs, IsSolm cs χ m (fun z => MvPolynomial.eval z (P j)) z) ∧
    (∀ j k z, MvPolynomial.eval (wC cs (cs.simple j) z) (P k) = MvPolynomial.eval z (P k) + a j k * MvPolynomial.eval z (P j)) ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, (CLSOL.Jm (fun i z => MvPolynomial.eval z (P i)) z).det = c * CLSOL.prodF cs z ^ m := by
  obtain ⟨A, h1, h2, h3, h4⟩ := ex_A cs hm hM hω E ht ha
  have hd : ((m / 2 * χ.order + 1 : ℕ) : ℂ) = ((m : ℂ) * (χ.order : ℂ) + 2) / 2 := by
    obtain ⟨k, rfl⟩ := he
    have : (k + k) / 2 = k := by omega
    rw [this]; push_cast; ring
  choose P hP1 hP2 using fun j : B => glob cs hM E h1 h4 (Pi.single j 1)
  choose Q hQ1 hQ2 using fun j : B => glob_poly cs hM E (hP1 j) (hP2 j) hd
  have hcont : ∀ j, Continuous fun z => MvPolynomial.eval z (Q j) := fun j => continuous_iff_continuousAt.2 fun z => (eval_an (Q j) z).continuousAt
  have hT : ∀ j, ∀ z ∈ Tb, MvPolynomial.eval z (Q j) = p j z := fun j z hz => by
    rw [hQ2 j z (Rg_tube cs hz)]
    have := hP2 j 1 z (Rg_tube cs hz) (by rw [wC_one]; exact hz)
    rwa [inv_one, h2, wC_one, lc_single] at this
  have hsol : ∀ j, ∀ z ∈ Rg cs, IsSolm cs χ m (fun z => MvPolynomial.eval z (Q j)) z := fun j z hz =>
    SOLM.isSol_congr cs χ m (by filter_upwards [(Rg_open cs).mem_nhds hz] with y hy using (hQ2 j y hy).symm) (hP1 j z hz)
  refine ⟨Q, hQ1, fun j => CLBOUND.eq_cl (hcont j).continuousOn (E.bv j).2 (hT j), hsol, fun j k z => ?_, ?_⟩
  · refine dense_tubes cs (S := {z | MvPolynomial.eval (wC cs (cs.simple j) z) (Q k) = MvPolynomial.eval z (Q k) + a j k * MvPolynomial.eval z (Q j)}) ?_ (fun z hz ⟨g, hg⟩ => ?_) z
    · exact isClosed_eq ((hcont k).comp (wC cs (cs.simple j)).continuous) ((hcont k).add (continuous_const.mul (hcont j)))
    · have e1 : wC cs (g * cs.simple j) (wC cs (cs.simple j) z) = wC cs g z := by rw [← wC_mul, mul_assoc, cs.simple_mul_simple_self, mul_one]
      have e2 := hP2 k (g * cs.simple j) _ (Rg_wC cs (cs.simple j) hz) (by rw [e1]; exact hg)
      have e3 : A (cs.simple j) (Pi.single k 1) = Pi.single k 1 + a j k • (Pi.single j 1 : B → ℂ) := by
        have := h3 1 j (Pi.single k 1)
        rwa [one_mul, h2, Tr_single] at this
      rw [e1, mul_inv_rev, cs.inv_simple, h4, e3, A_lin cs h2 h3, lc_add] at e2
      show MvPolynomial.eval (wC cs (cs.simple j) z) (Q k) = MvPolynomial.eval z (Q k) + a j k * MvPolynomial.eval z (Q j)
      rw [hQ2 k _ (Rg_wC cs (cs.simple j) hz), e2, hQ2 k z hz, hQ2 j z hz, hP2 k g z hz hg, hP2 j g z hz hg]
  · obtain ⟨c, hc⟩ := SOLM.det_const cs χ m isOpen_tube convex_tube (noMirror_tube cs) (p := fun j z => MvPolynomial.eval z (Q j)) fun i z hz => hsol i z (Rg_tube cs hz)
    obtain ⟨r, hr⟩ := rho_ex cs
    have hz0 : ptt r r ∈ Tb := ptt_tube hr r
    refine ⟨c, fun h0 => Jm_ne cs hm hM hω E hz0 ?_, fun z => ?_⟩
    · have e1 := hc _ hz0
      rw [h0, zero_mul] at e1
      rw [← e1]
      congr 1
      ext i k
      show fderiv ℂ (p i) _ _ = fderiv ℂ (fun z => MvPolynomial.eval z (Q i)) _ _
      have : p i =ᶠ[𝓝 (ptt r r)] fun z => MvPolynomial.eval z (Q i) := by filter_upwards [isOpen_tube.mem_nhds hz0] with y hy using (hT i y hy).symm
      rw [this.fderiv_eq]
    · exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Set.univ) (fun z _ => Jm_an Q z) (fun z _ => analyticAt_const.mul ((prodF_an cs z).pow m)) isPreconnected_univ (Set.mem_univ (ptt r r))
        (by filter_upwards [isOpen_tube.mem_nhds hz0] with y hy using hc y hy) (Set.mem_univ z)

end Fin

end POLYM

end
