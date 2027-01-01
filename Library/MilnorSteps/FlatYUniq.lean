/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.LemSigclosed
public import Library.MilnorSteps.TurnCongr

@[expose] public section

/-!
# Flat functions on a sector: continuous extension and restriction to the mirrors of a point

HAND PROOF. Let `Y` be the intersection of the mirrors through `z`, and `S` a sector at `z`. (1) `grow`, `lim_unif`: a bounded solution of `t g' = μ g + t a` with bounded `a` and `μ ≥ 0` has a limit at `t = 0`, uniformly, and the limit is 0 if `μ > 0`. (2) `spec`: the form `∑ (b, ·) b` over the positive roots `b` with `b(z) = 0` has an orthonormal basis of eigenvectors `η_i` with eigenvalues `l_i ≥ 0`; those with `l_i = 0` span `Y`. (3) `grad_lim`: along a ray from a point `y` of `Y` into `S` the components of the gradient of a flat function in this basis satisfy the equation in (1) with `μ = m l_i`. So the gradient has a uniform limit `w(y) ∈ Y`. (4) `restr`: the limit `w` is a solution of the system restricted to `Y`, because the derivatives converge uniformly; and the function tends to `(y, w(y))/κ`, `κ = (mh + 2)/2`, by homogeneity. (5) `flatY_uniq`: a solution of the restricted system on a convex set is determined by one value, by the uniqueness for linear differential equations. So a flat function is 0 on `Y` near `z` exactly if `w(z) = 0` (`zr_w`). (6) `has_z`: there are `dim Y` flat functions on `S` with independent restrictions to `Y`. At a real point of the closed chamber these are the edge functions `p_i` with `α_i(z) ≠ 0` (`face_has`), and the group carries each real point into the closed chamber. The number does not depend on the sector, because one can continue flat functions from one sector to another (`has_all`), and it is locally constant on the points of a flat (`zr_loc`). A general `z = x + iy` is joined to a real point by the line `x + ζ y`, where only finitely many `ζ` are exceptional; the complement of these is connected. (7) `lam_ex`: so the map from `f` to `w(z)` is linear and onto `Y`, and its kernel is the space of the flat functions that vanish on `Y` near `z`. (8) `lem_sector` collects these facts; the dimension formula is the count of the dimensions in (7), and each solution of the restricted system comes from a flat function by (5) and (7).

FIDELITY. `lem_sector` is the library form of the lemma on sectors, Lemma 3.1 (`lem:sector`) of the paper on Milnor fibres. The statement that is compared with the printed text is `MilnorFibres.Sectors.sector`; this file is a support file for it. Here a sector is given by `IsSector`, continuation by `IsCont`, and the restricted system by `IsFlatY`, with the sum over the positive roots `b` with `b(z) ≠ 0`.
-/

set_option autoImplicit false


noncomputable section

namespace Z3Sec

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism)

open CLSOL (NoMirror)

open CLHREAL (wC PR)

open LOC6Z (bil)

open OBEDGE (tube re2c cCh oCh prR)

open Z3Flat

open scoped RealInnerProductSpace

theorem grow {g a : ℝ → ℂ} {μ A : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hg : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt g (((μ / t : ℝ) : ℂ) * g t + a t) t) (ha : ∀ t ∈ Ioc (0 : ℝ) 1, ‖a t‖ ≤ A)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1) : ‖((r ^ μ * s ^ (-μ) : ℝ) : ℂ) * g s - g r‖ ≤ A * (s - r) := by
  have h1 : ∀ t ∈ Icc r s, HasDerivWithinAt (fun t => ((r ^ μ * t ^ (-μ) : ℝ) : ℂ) * g t) (((r ^ μ * t ^ (-μ) : ℝ) : ℂ) * a t) (Icc r s) t := fun t ht => by
    have ht0 : 0 < t := hr.trans_le ht.1
    have h2 : HasDerivAt (fun t : ℝ => ((r ^ μ * t ^ (-μ) : ℝ) : ℂ)) ((r ^ μ * (-μ * t ^ (-μ - 1)) : ℝ) : ℂ) t := ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).const_mul (r ^ μ)).ofReal_comp
    refine ((h2.mul (hg t ⟨ht0, ht.2.trans hs⟩)).congr_deriv ?_).hasDerivWithinAt
    have h3 : t ^ (-μ - 1) = t ^ (-μ) / t := by rw [Real.rpow_sub ht0, Real.rpow_one]
    rw [h3]
    have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
    push_cast; field_simp; ring
  have h2 : ∀ t ∈ Icc r s, ‖((r ^ μ * t ^ (-μ) : ℝ) : ℂ) * a t‖ ≤ A := fun t ht => by
    have ht0 : 0 < t := hr.trans_le ht.1
    have h3 : r ^ μ * t ^ (-μ) ≤ 1 := by
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv]
      exact div_le_one_of_le₀ (Real.rpow_le_rpow hr.le ht.1 hμ) (Real.rpow_nonneg ht0.le _)
    have h4 : 0 ≤ r ^ μ * t ^ (-μ) := mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg ht0.le _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h4]
    exact (mul_le_mul h3 (ha t ⟨ht0, ht.2.trans hs⟩) (norm_nonneg _) zero_le_one).trans_eq (one_mul A)
  have h3 := (convex_Icc r s).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 (left_mem_Icc.2 hrs) (right_mem_Icc.2 hrs)
  have h4 : r ^ μ * r ^ (-μ) = 1 := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  rwa [h4, Complex.ofReal_one, one_mul, Real.norm_of_nonneg (sub_nonneg.2 hrs)] at h3

/-- a bounded solution of `t g' = μ g + t a`, `a` bounded, has a limit at `0`, uniformly; for `μ > 0` the limit is `0` -/
theorem lim_unif (μ A G : ℝ) (hμ : 0 ≤ μ) (hA : 0 ≤ A) : ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ g a : ℝ → ℂ, (∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt g (((μ / t : ℝ) : ℂ) * g t + a t) t) → (∀ t ∈ Ioc (0 : ℝ) 1, ‖a t‖ ≤ A) → (∀ t ∈ Ioc (0 : ℝ) 1, ‖g t‖ ≤ G) →
      ∃ L : ℂ, (μ ≠ 0 → L = 0) ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ‖g r - L‖ ≤ e r := by
  by_cases h0 : μ = 0
  · subst h0
    refine ⟨fun r => A * r, ?_, fun g a hg ha hG => ?_⟩
    · have : Tendsto (fun r : ℝ => A * r) (𝓝 0) (𝓝 (A * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ 1 → ‖g s - g r‖ ≤ A * (s - r) := fun r s hr hrs hs => by
      have := grow le_rfl hA hg ha hr hrs hs
      simpa using this
    have h2 : Cauchy (map g (𝓝[>] 0)) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 ∧ A * r < ε := by
        refine (show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).and ?_
        have : Tendsto (fun r : ℝ => A * r) (𝓝 0) (𝓝 (A * 0)) := (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this
        exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
      refine ⟨_, image_mem_map h3, ?_⟩
      rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩ _ ⟨s, ⟨hs, hs'⟩, rfl⟩
      rcases le_total r s with h | h
      · rw [dist_comm, dist_eq_norm]
        exact (h1 r s hr.1 h hs.2).trans_lt (by nlinarith [hr.1, mul_nonneg hA hr.1.le])
      · rw [dist_eq_norm]
        exact (h1 s r hs.1 h hr.2).trans_lt (by nlinarith [hs.1, mul_nonneg hA hs.1.le])
    obtain ⟨L, hL⟩ := CompleteSpace.complete h2
    refine ⟨L, fun h => absurd rfl h, fun r hr => ?_⟩
    have h3 : Tendsto (fun s => ‖g r - g s‖) (𝓝[>] 0) (𝓝 ‖g r - L‖) := (tendsto_const_nhds.sub hL).norm
    refine le_of_tendsto h3 ?_
    filter_upwards [Ioc_mem_nhdsGT hr.1] with s hs
    exact (h1 s r hs.1 hs.2 hr.2).trans (by nlinarith [mul_nonneg hA hs.1.le])
  · have hμ' : 0 < μ := lt_of_le_of_ne hμ (Ne.symm h0)
    refine ⟨fun r => r ^ (μ / 2) * |G| + A * r ^ (1 / 2 : ℝ), ?_, fun g a hg ha hG => ⟨0, fun _ => rfl, fun r hr => ?_⟩⟩
    · have h1 : ∀ q : ℝ, 0 < q → Tendsto (fun r : ℝ => r ^ q) (𝓝[>] 0) (𝓝 0) := fun q hq => by
        have := (Real.continuous_rpow_const hq.le).tendsto 0
        rw [Real.zero_rpow hq.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := ((h1 (μ / 2) (by positivity)).mul_const |G|).add ((h1 (1 / 2) (by norm_num)).const_mul A)
      simpa using this
    have hs0 : 0 < r ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr.1 _
    have hs1 : r ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hr.1.le hr.2 (by norm_num)
    have hrs : r ≤ r ^ (1 / 2 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h1 := grow hμ hA hg ha hr.1 hrs hs1
    have h2 : r ^ μ * (r ^ (1 / 2 : ℝ)) ^ (-μ) = r ^ (μ / 2) := by
      rw [← Real.rpow_mul hr.1.le, ← Real.rpow_add hr.1]; congr 1; ring
    rw [h2] at h1
    have h3 : ‖((r ^ (μ / 2) : ℝ) : ℂ) * g (r ^ (1 / 2 : ℝ))‖ ≤ r ^ (μ / 2) * |G| := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
      exact mul_le_mul_of_nonneg_left ((hG _ ⟨hs0, hs1⟩).trans (le_abs_self G)) (Real.rpow_nonneg hr.1.le _)
    rw [sub_zero]
    have h4 : ‖g r‖ ≤ ‖((r ^ (μ / 2) : ℝ) : ℂ) * g (r ^ (1 / 2 : ℝ))‖ + ‖((r ^ (μ / 2) : ℝ) : ℂ) * g (r ^ (1 / 2 : ℝ)) - g r‖ := by
      have := norm_sub_le (((r ^ (μ / 2) : ℝ) : ℂ) * g (r ^ (1 / 2 : ℝ))) (((r ^ (μ / 2) : ℝ) : ℂ) * g (r ^ (1 / 2 : ℝ)) - g r)
      rwa [sub_sub_cancel] at this
    nlinarith [mul_nonneg hA hr.1.le]

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

local notation "gm" => F16.CoxeterMatrix.geometricForm M

theorem spec (cs : CoxeterSystem M W) (P : Finset (B →₀ ℝ)) : ∃ (η : B → B →₀ ℝ) (l : B → ℝ), (∀ i, 0 ≤ l i) ∧ (∀ i, l i = 0 → ∀ b ∈ P, gm b (η i) = 0) ∧
    (∀ i, ∑ b ∈ P, gm b (η i) • b = l i • η i) ∧ (∀ i j, gm (η i) (η j) = if i = j then 1 else 0) ∧ ∀ x : B →₀ ℝ, x = ∑ i, gm (η i) x • η i := by
  obtain ⟨Z⟩ := C86.exists_real cs
  let T : C86.EV (Fintype.card B) →ₗ[ℝ] C86.EV (Fintype.card B) := ∑ b ∈ P, (innerₛₗ ℝ (Z.φ b)).smulRight (Z.φ b)
  have hT : ∀ x, T x = ∑ b ∈ P, ⟪Z.φ b, x⟫ • Z.φ b := fun x => by simp [T, LinearMap.sum_apply]
  have hs : T.IsSymmetric := fun x y => by
    rw [hT, hT, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (Z.φ b) x]; ring
  have hn : Module.finrank ℝ (C86.EV (Fintype.card B)) = Fintype.card B := finrank_euclideanSpace_fin
  let E := (hs.eigenvectorBasis hn).reindex (Fintype.equivFin B).symm
  let l : B → ℝ := fun i => hs.eigenvalues hn (Fintype.equivFin B i)
  have hE : ∀ i, T (E i) = l i • E i := fun i => by
    have := hs.apply_eigenvectorBasis hn (Fintype.equivFin B i)
    simpa [E, l] using this
  have hφ : ∀ x y, gm (Z.φ.symm x) (Z.φ.symm y) = ⟪x, y⟫ := fun x y => by rw [← Z.inner, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hφ' : ∀ b y, gm b (Z.φ.symm y) = ⟪Z.φ b, y⟫ := fun b y => by rw [← Z.inner, LinearEquiv.apply_symm_apply]
  have hl : ∀ i, l i = ∑ b ∈ P, ⟪Z.φ b, E i⟫ ^ 2 := fun i => by
    have h1 : ⟪T (E i), E i⟫ = l i := by rw [hE, real_inner_smul_left, real_inner_self_eq_norm_sq, E.norm_eq_one]; ring
    rw [← h1, hT, sum_inner]
    exact Finset.sum_congr rfl fun b _ => by rw [real_inner_smul_left]; ring
  refine ⟨fun i => Z.φ.symm (E i), l, fun i => ?_, fun i h b hb => ?_, fun i => ?_, fun i j => ?_, fun x => ?_⟩
  · rw [hl]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [hl] at h
    rw [hφ']
    exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h b hb)
  · apply Z.φ.injective
    rw [map_sum, map_smul, LinearEquiv.apply_symm_apply, ← hE, hT]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, hφ']
  · rw [hφ, orthonormal_iff_ite.1 E.orthonormal]
  · apply Z.φ.injective
    rw [map_sum, ← E.sum_repr (Z.φ x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearEquiv.apply_symm_apply, E.repr_apply_apply]
    congr 1
    rw [← Z.inner, LinearEquiv.apply_symm_apply]

theorem cv_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) (u : ι → B →₀ ℝ) : cv (∑ i ∈ s, c i • u i) = ∑ i ∈ s, (c i : ℂ) • cv (u i) := by
  funext k
  have h : (∑ i ∈ s, c i • u i) k = ∑ i ∈ s, c i * u i k := by simp [Finset.sum_apply]
  show (((∑ i ∈ s, c i • u i) k : ℝ) : ℂ) = _
  rw [h, Finset.sum_apply]
  push_cast
  exact Finset.sum_congr rfl fun i _ => rfl

/-- the expansion of a complex vector in an orthonormal basis of real vectors -/
theorem expand_c {η : B → B →₀ ℝ} (h : ∀ x : B →₀ ℝ, x = ∑ i, gm (η i) x • η i) (ξ : B → ℂ) : ξ = ∑ i, pr M (η i) ξ • cv (η i) := by
  have h1 : (ContinuousLinearMap.id ℂ (B → ℂ) : (B → ℂ) →ₗ[ℂ] (B → ℂ)) = ((∑ i, (pr M (η i)).smulRight (cv (η i)) : (B → ℂ) →L[ℂ] (B → ℂ)) : (B → ℂ) →ₗ[ℂ] (B → ℂ)) := by
    refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
    have h2 : (LinearMap.single ℂ (fun _ : B => ℂ) k) 1 = cv (simpleRoot k) := by
      funext j
      simp only [cv, LinearMap.coe_single, simpleRoot, Finsupp.single_apply, Pi.single_apply]
      by_cases hj : j = k
      · simp [hj]
      · simp [hj, Ne.symm hj]
    simp only [LinearMap.comp_apply, h2]
    show cv (simpleRoot k) = (∑ i, (pr M (η i)).smulRight (cv (η i)) : (B → ℂ) →L[ℂ] (B → ℂ)) (cv (simpleRoot k))
    rw [ContinuousLinearMap.sum_apply]
    conv_lhs => rw [h (simpleRoot k), cv_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ContinuousLinearMap.smulRight_apply, CLSOL.pr_cv]
  have h2 := congrArg (fun l : (B → ℂ) →ₗ[ℂ] (B → ℂ) => l ξ) h1
  have h3 : ξ = (∑ i, (pr M (η i)).smulRight (cv (η i)) : (B → ℂ) →L[ℂ] (B → ℂ)) ξ := h2
  rw [ContinuousLinearMap.sum_apply] at h3
  simpa using h3

theorem bil_cv' (u : B →₀ ℝ) (ξ : B → ℂ) : bil M (cv u) ξ = pr M u ξ := by rw [LOC6Z.bil_cv, CLHREAL.pr_sum]; rfl

theorem bil_sum {ι : Type} (s : Finset ι) (c : ι → ℂ) (x : ι → B → ℂ) (ξ : B → ℂ) : bil M (∑ i ∈ s, c i • x i) ξ = ∑ i ∈ s, c i * bil M (x i) ξ := by
  simp only [LOC6Z.bil_cv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- `Y_ℂ` for the smallest flat `Y` with `z ∈ Y_ℂ`: the points on all mirrors through `z` -/
def YC (cs : CoxeterSystem M W) (z : B → ℂ) : Submodule ℂ (B → ℂ) where
  carrier := {y | ∀ b ∈ roots cs, pr M b z = 0 → pr M b y = 0}
  add_mem' := fun {x y} hx hy b hb h => by rw [map_add, hx b hb h, hy b hb h, add_zero]
  zero_mem' := fun b _ _ => map_zero _
  smul_mem' := fun c x hx b hb h => by rw [map_smul, hx b hb h, smul_zero]

theorem self_YC (z : B → ℂ) : z ∈ YC cs z := fun _ _ h => h

/-- `S` is an open convex set of regular points, and all points of `Y_ℂ` near `z` are in its closure (a sector has this property) -/
structure Nr (cs : CoxeterSystem M W) (z : B → ℂ) (S : Set (B → ℂ)) : Prop where
  nice : Nice cs S
  ne : S.Nonempty
  near : ∀ᶠ y in 𝓝 z, y ∈ YC cs z → y ∈ closure S

theorem Nr.of_sector {z : B → ℂ} {S : Set (B → ℂ)} (h : IsSector cs z S) : Nr cs z S := by
  obtain ⟨h1, h2, -, r, hr, -, -, h3⟩ := sector_nice h
  exact ⟨h1, h2, by filter_upwards [Metric.ball_mem_nhds z hr] with y hy hy' using h3 y hy hy'⟩

/-- a direction `v` into `S` that serves for all points of `Y_ℂ` near `z`, and a bound for the roots that are not `0` at `z` -/
structure SD (cs : CoxeterSystem M W) (z : B → ℂ) (S : Set (B → ℂ)) (v : B → ℂ) (ρ δ : ℝ) : Prop where
  rp : 0 < ρ
  dp : 0 < δ
  cl : ∀ y ∈ YC cs z, y ∈ Metric.ball z ρ → y ∈ closure S
  ray : ∀ y ∈ YC cs z, y ∈ Metric.ball z ρ → ∀ s ∈ Ioc (0 : ℝ) 1, y + (s : ℂ) • v ∈ S
  low : ∀ y ∈ Metric.ball z ρ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ b ∈ roots cs, pr M b z ≠ 0 → δ ≤ ‖pr M b (y + (s : ℂ) • v)‖

theorem Nr.sd {z : B → ℂ} {S : Set (B → ℂ)} (h : Nr cs z S) : ∃ v ρ δ, SD cs z S v ρ δ := by
  obtain ⟨u, hu⟩ := h.ne
  obtain ⟨r₁, h1, h2⟩ := Metric.eventually_nhds_iff_ball.1 h.near
  obtain ⟨r₂, h3, h4⟩ := Metric.isOpen_iff.1 h.nice.1 u hu
  obtain ⟨δ, h5, h6⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ roots cs, pr M b z ≠ 0 → δ ≤ ‖pr M b z‖ / 2 := by
    have h7 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b ∈ roots cs, pr M b z ≠ 0 → δ ≤ ‖pr M b z‖ / 2 := (CLBOUND.roots_fin cs).eventually_all.2 fun b _ => by
      by_cases hb : pr M b z = 0
      · exact Eventually.of_forall fun _ h' => absurd hb h'
      · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < ‖pr M b z‖ / 2 by have := norm_pos_iff.2 hb; positivity)] with δ hδ _ using hδ.2
    obtain ⟨δ, h8, h9⟩ := (h7.and self_mem_nhdsWithin).exists
    exact ⟨δ, h9, h8⟩
  obtain ⟨r₃, h7, h8⟩ : ∃ r > 0, ∀ x ∈ Metric.ball z r, ∀ b ∈ roots cs, pr M b z ≠ 0 → δ ≤ ‖pr M b x‖ := by
    refine Metric.eventually_nhds_iff_ball.1 ((CLBOUND.roots_fin cs).eventually_all.2 fun b hb => ?_)
    by_cases hb0 : pr M b z = 0
    · exact Eventually.of_forall fun _ h' => absurd hb0 h'
    · have h9 : ‖pr M b z‖ / 2 < ‖pr M b z‖ := by have := norm_pos_iff.2 hb0; linarith
      filter_upwards [((pr M b).continuous.norm.continuousAt (x := z)).eventually (lt_mem_nhds h9)] with x hx _
      exact (h6 b hb hb0).trans hx.le
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * ‖u - z‖ < r₃ / 2 := by
    have h9 : Tendsto (fun t : ℝ => t * ‖u - z‖) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t * ‖u - z‖) (𝓝 0) (𝓝 (0 * ‖u - z‖)) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h10, h11⟩ := ((h9.eventually (gt_mem_nhds (by positivity : 0 < r₃ / 2))).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ⟨t, h11.1, h11.2, h10⟩
  have hv : ‖(t : ℂ) • (u - z)‖ < r₃ / 2 := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht2
  refine ⟨(t : ℂ) • (u - z), min r₁ (min r₂ (r₃ / 2)), δ, by positivity, h5, fun y hy hy' => h2 y (Metric.ball_subset_ball (min_le_left _ _) hy') hy, fun y hy hy' s hs => ?_, fun y hy s hs b hb hb0 => h8 _ ?_ b hb hb0⟩
  · have hc := h2 y (Metric.ball_subset_ball (min_le_left _ _) hy') hy
    have hu' : u + (y - z) ∈ S := h4 (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
      exact Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy')
    have := seg_mem h.nice.1 h.nice.2.1 hu' hc (s := s * t) (mul_pos hs.1 ht) (mul_le_one₀ hs.2 ht.le ht1)
    convert this using 2
    rw [smul_smul]; push_cast; congr 1; ring
  · rw [Metric.mem_ball, dist_eq_norm]
    have h9 : ‖y - z‖ < r₃ / 2 := by rw [← dist_eq_norm]; exact Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy
    have h10 : ‖(s : ℂ) • (t : ℂ) • (u - z)‖ ≤ ‖(t : ℂ) • (u - z)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    calc ‖y + (s : ℂ) • (t : ℂ) • (u - z) - z‖ = ‖(y - z) + (s : ℂ) • (t : ℂ) • (u - z)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < r₃ := by linarith

/-- the equation of a flat function at a point, as a sum over the positive roots -/
theorem sol_eq {f : (B → ℂ) → ℂ} {x : B → ℂ} (hf : IsSolm cs χ m f x) (ξ η : B → ℂ) :
    fderiv ℂ (fun w => fderiv ℂ f w η) x ξ = ∑ b ∈ PR cs, (m : ℂ) * (pr M b ξ * pr M b η / pr M b x * fderiv ℂ f x (cv b)) := by
  rw [(hf.2.self_of_nhds).1 ξ η]
  exact CLHREAL.sum_PR cs fun b => (m : ℂ) * (pr M b ξ * pr M b η / pr M b x * fderiv ℂ f x (cv b))

/-- **the limit of the gradient at the points of `Y_ℂ` near `z`**: it exists, uniformly, and it is in `Y_ℂ` -/
theorem grad_lim (hM : IsIrreducible M) (hm : 1 ≤ m) {z v : B → ℂ} {S : Set (B → ℂ)} {ρ δ : ℝ} (hS : Nice cs S) (D : SD cs z S v ρ δ) {f : (B → ℂ) → ℂ} (hf : ∀ x ∈ S, IsSolm cs χ m f x) :
    ∃ (w : (B → ℂ) → B → ℂ) (e : ℝ → ℝ), Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ y ∈ YC cs z, y ∈ Metric.ball z ρ → w y ∈ YC cs z ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ‖fderiv ℂ f (y + (r : ℂ) • v) - bil M (w y)‖ ≤ e r := by
  classical
  obtain ⟨C₀, hC₀⟩ := ((good_nice (χ := χ) (m := m) hM hS).2.2.2 f hf).1 (‖z‖ + ρ + ‖v‖)
  set C := |C₀|
  have hC : ∀ y ∈ YC cs z, y ∈ Metric.ball z ρ → ∀ t ∈ Ioc (0 : ℝ) 1, ‖fderiv ℂ f (y + (t : ℂ) • v)‖ ≤ C := fun y hy hy' t ht => by
    refine (hC₀ _ (D.ray y hy hy' t ht) ?_).trans (le_abs_self _)
    have h1 : ‖y‖ ≤ ‖z‖ + ρ := by
      have := norm_le_norm_add_norm_sub' y z
      have h2 : ‖y - z‖ < ρ := by rw [← dist_eq_norm]; exact hy'
      linarith
    have h2 : ‖(t : ℂ) • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  let P := (PR cs).filter fun b => pr M b z = 0
  obtain ⟨η, l, hl0, hlz, hle, ho, hx⟩ := spec cs P
  let A : B → ℝ := fun i => ∑ b ∈ (PR cs).filter fun b => ¬ pr M b z = 0, (m : ℝ) * (‖pr M b v‖ * |gm b (η i)| / δ * (C * ‖(cv b : B → ℂ)‖))
  have hA : ∀ i, 0 ≤ A i := fun i => Finset.sum_nonneg fun b _ => by have := D.dp; have := abs_nonneg C₀; positivity
  choose e he hg using fun i => lim_unif (m * l i) (A i) (C * ‖(cv (η i) : B → ℂ)‖) (mul_nonneg (Nat.cast_nonneg m) (hl0 i)) (hA i)
  have key : ∀ y : B → ℂ, y ∈ YC cs z → y ∈ Metric.ball z ρ → ∀ i, ∃ L : ℂ, ((m : ℝ) * l i ≠ 0 → L = 0) ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ‖fderiv ℂ f (y + (r : ℂ) • v) (cv (η i)) - L‖ ≤ e i r := fun y hy hy' i => by
    refine hg i (fun t => fderiv ℂ f (y + (t : ℂ) • v) (cv (η i)))
      (fun t => ∑ b ∈ (PR cs).filter fun b => ¬ pr M b z = 0, (m : ℂ) * (pr M b v * pr M b (cv (η i)) / pr M b (y + (t : ℂ) • v) * fderiv ℂ f (y + (t : ℂ) • v) (cv b))) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · have hxS := D.ray y hy hy' t ht
      have h1 : HasFDerivAt (fun x => fderiv ℂ f x (cv (η i))) (fderiv ℂ (fun x => fderiv ℂ f x (cv (η i))) (y + (t : ℂ) • v)) (y + (t : ℂ) • v) :=
        (((hf _ hxS).1.fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => y + (t : ℂ) • v) v t := by
        simpa using (((hasDerivAt_id t).ofReal_comp).smul_const v).const_add y
      refine ((h1.restrictScalars ℝ).comp_hasDerivAt t h2).congr_deriv ?_
      show fderiv ℂ (fun x => fderiv ℂ f x (cv (η i))) (y + (t : ℂ) • v) v = _
      rw [sol_eq (hf _ hxS), ← Finset.sum_filter_add_sum_filter_not (PR cs) (fun b => pr M b z = 0)]
      congr 1
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.1.ne'
      have h3 : ∀ b ∈ P, (m : ℂ) * (pr M b v * pr M b (cv (η i)) / pr M b (y + (t : ℂ) • v) * fderiv ℂ f (y + (t : ℂ) • v) (cv b)) = ((m : ℂ) / t) * fderiv ℂ f (y + (t : ℂ) • v) ((gm b (η i) : ℂ) • cv b) := fun b hb => by
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
        have hbr := ((CLHREAL.mem_PR cs).1 hb1).1
        have h4 : pr M b (y + (t : ℂ) • v) = t * pr M b v := by rw [map_add, map_smul, hy b hbr hb2, zero_add, smul_eq_mul]
        have h5 := nm_iff.1 hS.2.2 _ hxS b hbr
        rw [h4] at h5
        have h6 := right_ne_zero_of_mul h5
        rw [h4, map_smul, smul_eq_mul, CLSOL.pr_cv]
        field_simp
      show ∑ b ∈ P, _ = _
      rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, ← map_sum, ← cv_sum, hle, show l i • η i = ∑ _j ∈ {i}, l i • η i by simp, cv_sum]
      simp only [Finset.sum_singleton, map_smul, smul_eq_mul]
      push_cast; ring
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      have h1 := D.low y hy' t ⟨ht.1.le, ht.2⟩ b ((CLHREAL.mem_PR cs).1 hb1).1 hb2
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_natCast, CLSOL.pr_cv, Complex.norm_real, Real.norm_eq_abs]
      have := D.dp
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)) (Nat.cast_nonneg m)
      · exact div_le_div_of_nonneg_left (by positivity) this h1
      · exact ((fderiv ℂ f _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC y hy hy' t ht) (norm_nonneg _))
    · exact ((fderiv ℂ f _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC y hy hy' t ht) (norm_nonneg _))
  choose! L hL0 hL using key
  refine ⟨fun y => ∑ i, L y i • cv (η i), fun r => ∑ i, ‖pr M (η i)‖ * e i r, ?_, fun y hy hy' => ⟨?_, fun r hr => ?_⟩⟩
  · have := tendsto_finsetSum (Finset.univ : Finset B) fun i _ => (he i).const_mul ‖pr M (η i)‖
    simpa using this
  · refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h1 : L y i = 0
    · rw [h1, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ fun b hb hbz => ?_
    have h2 : l i = 0 := by
      by_contra h3
      exact h1 (hL0 y hy hy' i (mul_ne_zero (by exact_mod_cast (by omega : m ≠ 0)) h3))
    rw [CLSOL.pr_cv]
    rcases (F73.Bridge.root_nonneg_or_nonpos cs hb).1 with h3 | h3
    · rw [hlz i h2 b (Finset.mem_filter.2 ⟨(CLHREAL.mem_PR cs).2 ⟨hb, h3⟩, hbz⟩), Complex.ofReal_zero]
    · have h4 : -b ∈ P := Finset.mem_filter.2 ⟨(CLHREAL.mem_PR cs).2 ⟨CLBOUND.neg_root cs hb, fun i => by have := h3 i; simpa using this⟩, by rw [CLSOL.pr_neg, hbz, neg_zero]⟩
      have h5 := hlz i h2 _ h4
      rw [map_neg, LinearMap.neg_apply, neg_eq_zero] at h5
      rw [h5, Complex.ofReal_zero]
  · have he0 : ∀ i, 0 ≤ e i r := fun i => (norm_nonneg _).trans (hL y hy hy' i r hr)
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (he0 i)) fun ξ => ?_
    have h1 : (fderiv ℂ f (y + (r : ℂ) • v) - bil M (∑ i, L y i • cv (η i))) ξ = ∑ i, pr M (η i) ξ * (fderiv ℂ f (y + (r : ℂ) • v) (cv (η i)) - L y i) := by
      rw [ContinuousLinearMap.sub_apply, bil_sum]
      conv_lhs => rw [expand_c hx ξ]
      rw [map_sum, ← expand_c hx ξ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, bil_cv', smul_eq_mul]; ring
    rw [h1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    calc _ ≤ (‖pr M (η i)‖ * ‖ξ‖) * e i r := mul_le_mul ((pr M (η i)).le_opNorm ξ) (hL y hy hy' i r hr) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- the positive roots that are not `0` at `z` -/
def Nz (cs : CoxeterSystem M W) (z : B → ℂ) : Finset (B →₀ ℝ) := open Classical in (PR cs).filter fun b => ¬ pr M b z = 0

theorem mem_Nz {z : B → ℂ} {b : B →₀ ℝ} : b ∈ Nz cs z ↔ b ∈ PR cs ∧ ¬ pr M b z = 0 := by classical exact Finset.mem_filter

theorem ap_tend {f : ℕ → (B → ℂ) →L[ℂ] ℂ} {g : (B → ℂ) →L[ℂ] ℂ} {x : ℕ → B → ℂ} {y : B → ℂ} (h : Tendsto f atTop (𝓝 g)) (h' : Tendsto x atTop (𝓝 y)) : Tendsto (fun n => f n (x n)) atTop (𝓝 (g y)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (g, y)).comp (h.prodMk_nhds h')

theorem nsum {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (s : Finset ι) (a : ι → ℂ) (T : ι → E →L[ℂ] F) : ‖∑ b ∈ s, a b • T b‖ ≤ ∑ b ∈ s, ‖a b‖ * ‖T b‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (norm_smul _ _).le)

theorem ssub {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (s : Finset ι) (a a' : ι → ℂ) (T : ι → E →L[ℂ] F) : ‖∑ b ∈ s, a b • T b - ∑ b ∈ s, a' b • T b‖ ≤ ∑ b ∈ s, ‖a b - a' b‖ * ‖T b‖ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun b _ => (sub_smul (a b) (a' b) (T b)).symm]; exact nsum _ _ _

/-- the right side of the restricted system `dw = m ∑_{b|_Y ≠ 0} dlog(b|_Y) π_b w` at the point `y` of `Y_ℂ`, as a linear map on `Y_ℂ`; the sum is over the positive roots `b` (of length 1) with `b(z) ≠ 0`, `π_b w = (b, w) b` -/
def OmY (cs : CoxeterSystem M W) (m : ℕ) (z : B → ℂ) (y : YC cs z) (x : B → ℂ) : YC cs z →L[ℂ] (B → ℂ) :=
  ∑ b ∈ Nz cs z, ((m : ℂ) * (pr M b x / pr M b y.1)) • ((pr M b).comp (YC cs z).subtypeL).smulRight (cv b)

/-- `w` is a solution of the restricted system on `N`, with values in `Y_ℂ` -/
def IsFlatY (cs : CoxeterSystem M W) (m : ℕ) (z : B → ℂ) (w : YC cs z → B → ℂ) (N : Set (YC cs z)) : Prop :=
  ∀ y ∈ N, w y ∈ YC cs z ∧ HasFDerivAt w (OmY cs m z y (w y)) y

theorem OmY_apply (z : B → ℂ) (y : YC cs z) (x : B → ℂ) (ξ : YC cs z) : OmY cs m z y x ξ = ∑ b ∈ Nz cs z, ((m : ℂ) * (pr M b x / pr M b y.1)) • pr M b ξ.1 • cv b := by
  simp [OmY, ContinuousLinearMap.sum_apply]

theorem OmY_sub (z : B → ℂ) (y : YC cs z) (x x' : B → ℂ) : OmY cs m z y (x - x') = OmY cs m z y x - OmY cs m z y x' := by
  classical
  refine ContinuousLinearMap.ext fun ξ => ?_
  rw [ContinuousLinearMap.sub_apply, OmY_apply, OmY_apply, OmY_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sub_smul, map_sub]; congr 1; ring

theorem OmY_bd {z : B → ℂ} {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, ∀ y : YC cs z, (∀ b ∈ roots cs, pr M b z ≠ 0 → δ ≤ ‖pr M b y.1‖) → ∀ x, ‖OmY cs m z y x‖ ≤ K * ‖x‖ := by
  classical
  refine ⟨∑ b ∈ Nz cs z, (m : ℝ) * (‖pr M b‖ / δ) * ‖(((pr M b).comp (YC cs z).subtypeL).smulRight (cv b) : YC cs z →L[ℂ] (B → ℂ))‖, fun y hy x => ?_⟩
  unfold OmY
  rw [Finset.sum_mul]
  refine (nsum (E := YC cs z) (F := B → ℂ) _ _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  obtain ⟨hb1, hb2⟩ := mem_Nz.1 hb
  have h1 := hy b ((CLHREAL.mem_PR cs).1 hb1).1 hb2
  rw [norm_mul, norm_div, Complex.norm_natCast]
  have h2 : ‖pr M b x‖ / ‖pr M b y.1‖ ≤ ‖pr M b‖ * ‖x‖ / δ := div_le_div₀ (by positivity) ((pr M b).le_opNorm x) hδ h1
  calc _ ≤ (m : ℝ) * (‖pr M b‖ * ‖x‖ / δ) * ‖(((pr M b).comp (YC cs z).subtypeL).smulRight (cv b) : YC cs z →L[ℂ] (B → ℂ))‖ := by gcongr
    _ = _ := by ring

/-- a solution of the restricted system on a convex set is determined by one value -/
theorem flatY_uniq {z : B → ℂ} {δ : ℝ} (hδ : 0 < δ) {N : Set (YC cs z)} (hN : Convex ℝ N) (hl : ∀ y ∈ N, ∀ b ∈ roots cs, pr M b z ≠ 0 → δ ≤ ‖pr M b y.1‖) {w w' : YC cs z → B → ℂ}
    (h : IsFlatY cs m z w N) (h' : IsFlatY cs m z w' N) {y₀ : YC cs z} (h0 : y₀ ∈ N) (he : w y₀ = w' y₀) : ∀ y ∈ N, w y = w' y := fun y hy => by
  obtain ⟨K, hK⟩ := OmY_bd (cs := cs) (m := m) (z := z) hδ
  let γ : ℝ → YC cs z := fun t => y₀ + t • (y - y₀)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ N := fun t ht => hN.add_smul_sub_mem h0 hy ht
  have hγ' : ∀ t, HasDerivAt γ (y - y₀) t := fun t => by
    have := ((hasDerivAt_id t).smul_const (y - y₀)).const_add y₀
    rw [one_smul] at this; exact this
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => w (γ t) - w' (γ t)) (OmY cs m z (γ t) (w (γ t) - w' (γ t)) (y - y₀)) t := fun t ht => by
    rw [OmY_sub]
    exact (((h _ (hγ t ht)).2.restrictScalars ℝ).comp_hasDerivAt t (hγ' t)).sub (((h' _ (hγ t ht)).2.restrictScalars ℝ).comp_hasDerivAt t (hγ' t))
  have h2 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K * ‖y - y₀‖) (a := 0) (b := 1) (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [γ, he]) (fun t ht => by
      have h3 := hK (γ t) (hl _ (hγ t (Ico_subset_Icc_self ht))) (w (γ t) - w' (γ t))
      calc _ ≤ ‖OmY cs m z (γ t) (w (γ t) - w' (γ t))‖ * ‖y - y₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * ‖w (γ t) - w' (γ t)‖) * ‖y - y₀‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ = _ := by ring) 1 (right_mem_Icc.2 zero_le_one)
  have h3 : γ 1 = y := by simp [γ]
  rw [h3] at h2
  exact sub_eq_zero.1 h2

/-- the ball round `z` in `Y_ℂ` -/
def BY (cs : CoxeterSystem M W) (z : B → ℂ) (ρ : ℝ) : Set (YC cs z) := {y | y.1 ∈ Metric.ball z ρ}

theorem BY_open (z : B → ℂ) (ρ : ℝ) : IsOpen (BY cs z ρ) := Metric.isOpen_ball.preimage continuous_subtype_val

theorem BY_convex (z : B → ℂ) (ρ : ℝ) : Convex ℝ (BY cs z ρ) := fun x hx y hy s t hs ht hst => convex_ball z ρ hx hy hs ht hst

theorem BY_self {z : B → ℂ} {ρ : ℝ} (h : 0 < ρ) : (⟨z, self_YC z⟩ : YC cs z) ∈ BY cs z ρ := Metric.mem_ball_self h

/-- a sequence of small numbers -/
def sq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem sq_mem (n : ℕ) : sq n ∈ Ioc (0 : ℝ) 1 := ⟨by unfold sq; positivity, by unfold sq; rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith⟩

theorem sq_tend : Tendsto sq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => (sq_mem n).1⟩

theorem unif_of {E F : Type*} [SeminormedAddCommGroup F] {f : ℕ → E → F} {g : E → F} {s : Set E} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (h : ∀ n, ∀ x ∈ s, ‖f n x - g x‖ ≤ e n) : TendstoUniformlyOn f g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_comm, dist_eq_norm]; exact (h n x hx).trans_lt hn

/-- **the restriction of a flat function to `Y_ℂ`**: there is a solution `w` of the restricted system with `f = (y, w(y)) / κ` and `df = (w, dy)` on `Y_ℂ` near `z` -/
theorem restr (hM : IsIrreducible M) (hm : 1 ≤ m) {z v : B → ℂ} {S : Set (B → ℂ)} {ρ δ : ℝ} (hS : Nice cs S) (D : SD cs z S v ρ δ) {f : (B → ℂ) → ℂ} (hf : ∀ x ∈ S, IsSolm cs χ m f x) :
    ∃ w : YC cs z → B → ℂ, IsFlatY cs m z w (BY cs z ρ) ∧ (∀ y ∈ BY cs z ρ, Tendsto (fun n => fderiv ℂ f (y.1 + (sq n : ℂ) • v)) atTop (𝓝 (bil M (w y)))) ∧
      (∀ y ∈ BY cs z ρ, Tendsto f (𝓝[S] y.1) (𝓝 (2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y)))) ∧
      ∀ y ∈ BY cs z ρ, HasFDerivAt (fun y : YC cs z => 2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y)) ((bil M (w y)).comp (YC cs z).subtypeL) y := by
  classical
  obtain ⟨w, e, he, hw⟩ := grad_lim hM hm hS D hf
  obtain ⟨η, l, -, -, -, ho, hx⟩ := spec cs ∅
  have he' : Tendsto (fun n => e (sq n)) atTop (𝓝 0) := he.comp sq_tend
  have hκ := BOUNDM.hh2 cs χ m
  have hray : ∀ n, ∀ y ∈ BY cs z ρ, y.1 + (sq n : ℂ) • v ∈ S := fun n y hy => D.ray y.1 y.2 hy _ (sq_mem n)
  have hinc : ∀ n (y : YC cs z), HasFDerivAt (fun y : YC cs z => y.1 + (sq n : ℂ) • v) (YC cs z).subtypeL y := fun n y => ((YC cs z).subtypeL.hasFDerivAt (x := y)).add_const _
  have hgr : ∀ y ∈ BY cs z ρ, Tendsto (fun n => fderiv ℂ f (y.1 + (sq n : ℂ) • v)) atTop (𝓝 (bil M (w y.1))) := fun y hy =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hw y.1 y.2 hy).2 _ (sq_mem n)) he')
  have hseq : ∀ y ∈ BY cs z ρ, Tendsto (fun n => y.1 + (sq n : ℂ) • v) atTop (𝓝[S] y.1) := fun y hy =>
    tendsto_nhdsWithin_iff.2 ⟨(dir_tend y.1 v).comp sq_tend, Eventually.of_forall fun n => hray n y hy⟩
  have hval : ∀ y ∈ BY cs z ρ, Tendsto f (𝓝[S] y.1) (𝓝 (2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y.1))) := fun y hy => by
    obtain ⟨c, hc⟩ := lim_ex hM hS hf (D.cl y.1 y.2 hy)
    have h1 := hc.comp (hseq y hy)
    have h2 : Tendsto (fun n => fderiv ℂ f (y.1 + (sq n : ℂ) • v) (y.1 + (sq n : ℂ) • v)) atTop (𝓝 (bil M (w y.1) y.1)) :=
      ap_tend (hgr y hy) ((hseq y hy).mono_right nhdsWithin_le_nhds)
    have h3 : Tendsto (fun n => ((m : ℂ) * χ.order + 2) / 2 * f (y.1 + (sq n : ℂ) • v)) atTop (𝓝 (bil M (w y.1) y.1)) :=
      h2.congr fun n => ((hf _ (hray n y hy)).2.self_of_nhds).2
    have h4 := tendsto_nhds_unique h3 (h1.const_mul _)
    have h5 : bil M y.1 (w y.1) = bil M (w y.1) y.1 := CLBOUND.bil_symm _ _
    rw [h5, h4]
    have : 2 / ((m : ℂ) * χ.order + 2) * (((m : ℂ) * χ.order + 2) / 2 * c) = c := by field_simp
    rw [this]; exact hc
  refine ⟨fun y => w y.1, fun y hy => ⟨(hw y.1 y.2 hy).1, ?_⟩, hgr, hval, fun y hy => ?_⟩
  ·
    let X : (B → ℂ) → B → ℂ := fun x => ∑ i, fderiv ℂ f x (cv (η i)) • cv (η i)
    let c : (B →₀ ℝ) → ℕ → YC cs z → ℂ := fun b n y => (m : ℂ) * (fderiv ℂ f (y.1 + (sq n : ℂ) • v) (cv b) / pr M b (y.1 + (sq n : ℂ) • v))
    let T : (B →₀ ℝ) → YC cs z →L[ℂ] (B → ℂ) := fun b => ((pr M b).comp (YC cs z).subtypeL).smulRight (cv b)
    have hX : ∀ n, ∀ y ∈ BY cs z ρ, HasFDerivAt (fun y : YC cs z => X (y.1 + (sq n : ℂ) • v)) (∑ b ∈ Nz cs z, c b n y • T b) y := fun n y hy => by
      have hxS := hray n y hy
      have h1 : HasFDerivAt X (∑ i, (fderiv ℂ (fun x => fderiv ℂ f x (cv (η i))) (y.1 + (sq n : ℂ) • v)).smulRight (cv (η i))) (y.1 + (sq n : ℂ) • v) :=
        HasFDerivAt.fun_sum fun i _ => (((hf _ hxS).1.fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt.smul_const _
      refine (h1.comp y (hinc n y)).congr_fderiv (ContinuousLinearMap.ext fun ξ => ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply]
      have h2 : ∀ i, fderiv ℂ (fun x => fderiv ℂ f x (cv (η i))) (y.1 + (sq n : ℂ) • v) ((YC cs z).subtypeL ξ) = ∑ b ∈ Nz cs z, c b n y * pr M b ξ.1 * (gm b (η i) : ℂ) := fun i => by
        rw [sol_eq (hf _ hxS), ← Finset.sum_filter_add_sum_filter_not (PR cs) (fun b => pr M b z = 0), Finset.sum_eq_zero, zero_add]
        · show ∑ b ∈ Nz cs z, _ = _
          refine Finset.sum_congr rfl fun b _ => ?_
          show (m : ℂ) * (pr M b ξ.1 * _ / _ * _) = (m : ℂ) * (_ / _) * _ * _
          rw [CLSOL.pr_cv]; ring
        · intro b hb
          obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
          have h3 : pr M b ((YC cs z).subtypeL ξ) = 0 := ξ.2 b ((CLHREAL.mem_PR cs).1 hb1).1 hb2
          rw [h3]; simp
      rw [Finset.sum_congr rfl fun i _ => by rw [h2 i, Finset.sum_smul], Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h3 : (cv b : B → ℂ) = ∑ i, (gm (η i) b : ℂ) • cv (η i) := by conv_lhs => rw [hx b, cv_sum]
      show _ = c b n y • (pr M b ξ.1 • cv b)
      conv_rhs => rw [h3, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul, F16.Glue.geometricForm_comm (M := M) b (η i)]
    have hlim : ∀ y ∈ BY cs z ρ, Tendsto (fun n => X (y.1 + (sq n : ℂ) • v)) atTop (𝓝 (w y.1)) := fun y hy => by
      have h1 : w y.1 = ∑ i, bil M (w y.1) (cv (η i)) • cv (η i) := by
        conv_lhs => rw [expand_c hx (w y.1)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [CLBOUND.bil_symm, bil_cv']
      rw [h1]
      exact tendsto_finsetSum _ fun i _ => (ap_tend (hgr y hy) tendsto_const_nhds).smul_const _
    refine hasFDerivAt_of_tendstoUniformlyOn (f := fun n (y : YC cs z) => X (y.1 + (sq n : ℂ) • v)) (g' := fun y => OmY cs m z y (w y.1)) (BY_open z ρ) ?_ hX hlim hy
    obtain ⟨C₀, hC₀⟩ := ((good_nice (χ := χ) (m := m) hM hS).2.2.2 f hf).1 (‖z‖ + ρ + ‖v‖)
    have hC : ∀ n, ∀ y ∈ BY cs z ρ, ‖fderiv ℂ f (y.1 + (sq n : ℂ) • v)‖ ≤ |C₀| := fun n y hy => by
      refine (hC₀ _ (hray n y hy) ?_).trans (le_abs_self _)
      have h1 : ‖y.1‖ ≤ ‖z‖ + ρ := by
        have := norm_le_norm_add_norm_sub' y.1 z
        have h2 : ‖y.1 - z‖ < ρ := by rw [← dist_eq_norm]; exact hy
        linarith
      have h2 : ‖(sq n : ℂ) • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_mem n).1.le]; exact mul_le_of_le_one_left (norm_nonneg _) (sq_mem n).2
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hcb : ∀ b ∈ Nz cs z, ∀ n, ∀ y ∈ BY cs z ρ, ‖c b n y - (m : ℂ) * (pr M b (w y.1) / pr M b y.1)‖ ≤
        (m : ℝ) * (e (sq n) * ‖(cv b : B → ℂ)‖ / δ + |C₀| * ‖(cv b : B → ℂ)‖ * (sq n * ‖pr M b v‖) / δ ^ 2) := fun b hb n y hy => by
      obtain ⟨hb1, hb2⟩ := mem_Nz.1 hb
      have hbr := ((CLHREAL.mem_PR cs).1 hb1).1
      have d0 := D.dp
      have h1 := D.low y.1 hy (sq n) (Ioc_subset_Icc_self (sq_mem n)) b hbr hb2
      have h2 := D.low y.1 hy 0 (left_mem_Icc.2 zero_le_one) b hbr hb2
      rw [Complex.ofReal_zero, zero_smul, add_zero] at h2
      have h1' : pr M b (y.1 + (sq n : ℂ) • v) ≠ 0 := norm_pos_iff.1 (d0.trans_le h1)
      have h2' : pr M b y.1 ≠ 0 := norm_pos_iff.1 (d0.trans_le h2)
      set d := fderiv ℂ f (y.1 + (sq n : ℂ) • v) (cv b) with hd
      have h3 : ‖d - pr M b (w y.1)‖ ≤ e (sq n) * ‖(cv b : B → ℂ)‖ := by
        have h4 := (hw y.1 y.2 hy).2 _ (sq_mem n)
        have h5 := (fderiv ℂ f (y.1 + (sq n : ℂ) • v) - bil M (w y.1)).le_opNorm (cv b)
        rw [ContinuousLinearMap.sub_apply, CLBOUND.bil_symm, bil_cv'] at h5
        exact h5.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      have h4 : ‖d‖ ≤ |C₀| * ‖(cv b : B → ℂ)‖ := ((fderiv ℂ f _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC n y hy) (norm_nonneg _))
      have h5 : c b n y - (m : ℂ) * (pr M b (w y.1) / pr M b y.1) = (m : ℂ) * ((d - pr M b (w y.1)) / pr M b y.1 - d * (sq n * pr M b v) / (pr M b y.1 * pr M b (y.1 + (sq n : ℂ) • v))) := by
        show (m : ℂ) * (d / _) - _ = _
        have h6 : pr M b (y.1 + (sq n : ℂ) • v) = pr M b y.1 + sq n * pr M b v := by rw [map_add, map_smul, smul_eq_mul]
        rw [h6] at h1' ⊢
        field_simp; ring
      rw [h5, norm_mul, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (Nat.cast_nonneg m)
      · rw [norm_div]; exact div_le_div₀ ((norm_nonneg _).trans h3) h3 d0 h2
      · rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_mem n).1.le]
        have h6 := (sq_mem n).1.le
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity) (by rw [pow_two]; exact mul_le_mul h2 h1 d0.le (norm_nonneg _))
    refine unif_of (e := fun n => ∑ b ∈ Nz cs z, (m : ℝ) * (e (sq n) * ‖(cv b : B → ℂ)‖ / δ + |C₀| * ‖(cv b : B → ℂ)‖ * (sq n * ‖pr M b v‖) / δ ^ 2) * ‖T b‖) ?_ fun n y hy => ?_
    · have h1 : Tendsto sq atTop (𝓝 0) := sq_tend.mono_right nhdsWithin_le_nhds
      have h2 := tendsto_finsetSum (Nz cs z) fun b _ => ((((he'.mul_const ‖(cv b : B → ℂ)‖).div_const δ).add (((h1.mul_const ‖pr M b v‖).const_mul (|C₀| * ‖(cv b : B → ℂ)‖)).div_const (δ ^ 2))).const_mul (m : ℝ)).mul_const ‖T b‖
      simpa using h2
    · show ‖_ - OmY cs m z y (w y.1)‖ ≤ _
      unfold OmY
      refine (ssub (E := YC cs z) (F := B → ℂ) _ _ _ T).trans (Finset.sum_le_sum fun b hb => ?_)
      exact mul_le_mul_of_nonneg_right (hcb b hb n y hy) (norm_nonneg _)
  · refine hasFDerivAt_of_tendstoUniformlyOn (f := fun n (y : YC cs z) => f (y.1 + (sq n : ℂ) • v)) (f' := fun n y => (fderiv ℂ f (y.1 + (sq n : ℂ) • v)).comp (YC cs z).subtypeL)
      (g' := fun y => (bil M (w y.1)).comp (YC cs z).subtypeL) (BY_open z ρ) ?_ (fun n y hy => ((hf _ (hray n y hy)).1.differentiableAt.hasFDerivAt).comp y (hinc n y)) (fun y hy => (hval y hy).comp (hseq y hy)) hy
    refine unif_of (e := fun n => e (sq n) * ‖(YC cs z).subtypeL‖) (by simpa using he'.mul_const ‖(YC cs z).subtypeL‖) fun n y hy => ?_
    rw [← ContinuousLinearMap.sub_comp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ((hw y.1 y.2 hy).2 _ (sq_mem n)) (norm_nonneg _))

/-- the flat function `f` on `S` vanishes on `Y_ℂ` near `z` -/
def Zr (cs : CoxeterSystem M W) (z : B → ℂ) (S : Set (B → ℂ)) (f : (B → ℂ) → ℂ) : Prop := ∀ᶠ y in 𝓝 z, y ∈ YC cs z → Tendsto f (𝓝[S] y) (𝓝 0)

theorem YC_nondeg {z x : B → ℂ} (hx : x ∈ YC cs z) (h : ∀ ξ ∈ YC cs z, bil M x ξ = 0) : x = 0 := by
  classical
  obtain ⟨η, l, -, hlz, hle, ho, he⟩ := spec cs ((PR cs).filter fun b => pr M b z = 0)
  rw [expand_c he x]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : pr M (η i) x = 0 := by
    by_cases hl : l i = 0
    · have h2 : cv (η i) ∈ YC cs z := fun b hb hbz => by
        rw [CLSOL.pr_cv]
        rcases (F73.Bridge.root_nonneg_or_nonpos cs hb).1 with h3 | h3
        · rw [hlz i hl b (Finset.mem_filter.2 ⟨(CLHREAL.mem_PR cs).2 ⟨hb, h3⟩, hbz⟩), Complex.ofReal_zero]
        · have h5 := hlz i hl (-b) (Finset.mem_filter.2 ⟨(CLHREAL.mem_PR cs).2 ⟨CLBOUND.neg_root cs hb, fun i => by have := h3 i; simpa using this⟩, by rw [CLSOL.pr_neg, hbz, neg_zero]⟩)
          rw [map_neg, LinearMap.neg_apply, neg_eq_zero] at h5
          rw [h5, Complex.ofReal_zero]
      rw [← bil_cv', CLBOUND.bil_symm]; exact h _ h2
    · have h2 : (l i : ℂ) * pr M (η i) x = 0 := by
        rw [← Z3Wall.pr_sm, ← hle, ← bil_cv', cv_sum, bil_sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
        rw [bil_cv', hx b ((CLHREAL.mem_PR cs).1 hb1).1 hb2, mul_zero]
      exact (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 hl)
  rw [h1, zero_smul]

theorem OmY_zero (z : B → ℂ) (y : YC cs z) : OmY cs m z y 0 = 0 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  rw [OmY_apply]; simp

theorem flatY_zero (z : B → ℂ) (N : Set (YC cs z)) : IsFlatY cs m z (fun _ => 0) N := fun y _ => ⟨Submodule.zero_mem _, by dsimp only; rw [OmY_zero]; exact hasFDerivAt_const _ _⟩

section Loc

variable {z v : B → ℂ} {S : Set (B → ℂ)} {ρ δ : ℝ}

theorem SD.low' (D : SD cs z S v ρ δ) : ∀ y ∈ BY cs z ρ, ∀ b ∈ roots cs, pr M b z ≠ 0 → δ ≤ ‖pr M b y.1‖ := fun y hy b hb h => by
  have := D.low y.1 hy 0 (left_mem_Icc.2 zero_le_one) b hb h
  rwa [Complex.ofReal_zero, zero_smul, add_zero] at this

theorem SD.nb (D : SD cs z S v ρ δ) {y : B → ℂ} (hy : y ∈ YC cs z) (hb : y ∈ Metric.ball z ρ) : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (D.cl y hy hb)

/-- `f` vanishes on `Y_ℂ` near a point `y₁` if and only if `w(y₁) = 0` -/
theorem zr_w (hM : IsIrreducible M) (hm : 1 ≤ m) (D : SD cs z S v ρ δ) {f : (B → ℂ) → ℂ} {w : YC cs z → B → ℂ} (h1 : IsFlatY cs m z w (BY cs z ρ))
    (h3 : ∀ y ∈ BY cs z ρ, Tendsto f (𝓝[S] y.1) (𝓝 (2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y))))
    (h4 : ∀ y ∈ BY cs z ρ, HasFDerivAt (fun y : YC cs z => 2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y)) ((bil M (w y)).comp (YC cs z).subtypeL) y)
    {y₁ : YC cs z} (hy : y₁ ∈ BY cs z ρ) : (∀ᶠ y in 𝓝 y₁.1, y ∈ YC cs z → Tendsto f (𝓝[S] y) (𝓝 0)) ↔ w y₁ = 0 := by
  constructor
  · intro h
    refine YC_nondeg (h1 y₁ hy).1 fun ξ hξ => ?_
    have h5 : ∀ᶠ y : YC cs z in 𝓝 y₁, 2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y) = 0 := by
      filter_upwards [(continuous_subtype_val.tendsto y₁).eventually h, (BY_open z ρ).mem_nhds hy] with y h6 h7
      haveI := D.nb y.2 h7
      exact tendsto_nhds_unique (h3 y h7) (h6 y.2)
    have h6 := (h4 y₁ hy).unique ((hasFDerivAt_const (0 : ℂ) y₁).congr_of_eventuallyEq h5)
    exact congrArg (fun l : YC cs z →L[ℂ] ℂ => l ⟨ξ, hξ⟩) h6
  · intro h
    have h5 := flatY_uniq D.dp (BY_convex z ρ) D.low' h1 (flatY_zero z _) hy h
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with y h6 h7
    have h8 := h3 ⟨y, h7⟩ h6
    rw [h5 ⟨y, h7⟩ h6] at h8
    simpa using h8

theorem YC_eq {z' : B → ℂ} (h : z' ∈ YC cs z) (h' : ∀ b ∈ roots cs, pr M b z ≠ 0 → pr M b z' ≠ 0) : YC cs z' = YC cs z := by
  ext y
  exact ⟨fun hy b hb h1 => hy b hb (h b hb h1), fun hy b hb h1 => hy b hb (by by_contra h2; exact h' b hb h2 h1)⟩

/-- the vanishing on `Y_ℂ` near a point does not depend on the point of the regular part of `Y_ℂ`, locally -/
theorem zr_loc (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) (hN : Nr cs z S) : ∀ᶠ z' in 𝓝 z, z' ∈ YC cs z → YC cs z' = YC cs z ∧ Nr cs z' S ∧ ∀ f, (∀ x ∈ S, IsSolm cs χ m f x) → (Zr cs z' S f ↔ Zr cs z S f) := by
  obtain ⟨v, ρ, δ, D⟩ := hN.sd
  filter_upwards [Metric.ball_mem_nhds z D.rp] with z' hz' h
  have h1 : YC cs z' = YC cs z := YC_eq h fun b hb hb0 => norm_pos_iff.1 (D.dp.trans_le (D.low' ⟨z', h⟩ hz' b hb hb0))
  refine ⟨h1, ⟨hN.nice, hN.ne, ?_⟩, fun f hf => ?_⟩
  · rw [h1]; filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with y hy hy' using D.cl y hy' hy
  · obtain ⟨w, h2, -, h3, h4⟩ := restr hM hm hN.nice D hf
    have h5 := zr_w hM hm D h2 h3 h4 (y₁ := ⟨z', h⟩) hz'
    have h6 := zr_w hM hm D h2 h3 h4 (BY_self D.rp)
    unfold Zr; rw [h1, h5, h6]
    exact ⟨fun h7 => flatY_uniq D.dp (BY_convex z ρ) D.low' h2 (flatY_zero z _) hz' h7 _ (BY_self D.rp), fun h7 => flatY_uniq D.dp (BY_convex z ρ) D.low' h2 (flatY_zero z _) (BY_self D.rp) h7 _ hz'⟩

end Loc

theorem flat_sum {S : Set (B → ℂ)} {ι : Type} [Fintype ι] {f : ι → (B → ℂ) → ℂ} (hf : ∀ i, ∀ x ∈ S, IsSolm cs χ m (f i) x) (a : ι → ℂ) : ∀ x ∈ S, IsSolm cs χ m (fun x => ∑ i, a i * f i x) x := by
  classical
  intro x hx
  have h : ∀ s : Finset ι, IsSolm cs χ m (fun x => ∑ i ∈ s, a i * f i x) x := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using SOLM.isSol_zero cs χ m x
    | insert i s hi ih =>
      refine SOLM.isSol_congr cs χ m (Eventually.of_forall fun y => ?_) (SOLM.isSol_lin cs χ m (hf i x hx) ih (a i) 1).1
      dsimp only; rw [Finset.sum_insert hi, one_mul]
  exact h Finset.univ

/-- the restrictions of the `f_i` to `Y_ℂ` near `z` are independent -/
def Ind (cs : CoxeterSystem M W) (z : B → ℂ) (S : Set (B → ℂ)) {n : ℕ} (f : Fin n → (B → ℂ) → ℂ) : Prop := ∀ a : Fin n → ℂ, Zr cs z S (fun x => ∑ i, a i * f i x) → a = 0

/-- there are `n` flat functions on `S` with independent restrictions to `Y_ℂ` near `z` -/
def Has (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m n : ℕ) (z : B → ℂ) (S : Set (B → ℂ)) : Prop := ∃ f : Fin n → (B → ℂ) → ℂ, (∀ i, ∀ x ∈ S, IsSolm cs χ m (f i) x) ∧ Ind cs z S f

theorem cl_inter {S S' : Set (B → ℂ)} (h : Nice cs S) (h' : Nice cs S') {p y : B → ℂ} (hp : p ∈ S) (hp' : p ∈ S') (hy : y ∈ closure S) (hy' : y ∈ closure S') : y ∈ closure (S ∩ S') :=
  mem_closure_of_tendsto (dir_tend y (p - y)) (by filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using ⟨seg_mem h.1 h.2.1 hp hy hs.1 hs.2, seg_mem h'.1 h'.2.1 hp' hy' hs.1 hs.2⟩)

theorem has_move (hM : IsIrreducible M) {n : ℕ} {z : B → ℂ} {S S' : Set (B → ℂ)} (h : Nr cs z S) (h' : Nr cs z S') {p : B → ℂ} (hp : p ∈ S) (hp' : p ∈ S') (H : Has cs χ m n z S) : Has cs χ m n z S' := by
  obtain ⟨f, hf, hi⟩ := H
  choose g hg hfg using fun i => HREALM.sol_ext cs χ m hM h'.nice.1 h'.nice.2.1 h'.nice.2.2 h.nice.1 h.nice.2.1 hp' hp (hf i)
  refine ⟨g, hg, fun a ha => hi a ?_⟩
  unfold Zr at ha ⊢
  filter_upwards [ha, h.near, h'.near] with y h1 h2 h3 hy
  obtain ⟨c, hc⟩ := lim_ex hM h.nice (flat_sum hf a) (h2 hy)
  haveI : (𝓝[S ∩ S'] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (cl_inter h.nice h'.nice hp hp' (h2 hy) (h3 hy))
  have h4 : c = 0 := tendsto_nhds_unique (hc.mono_left (nhdsWithin_mono _ inter_subset_left)) (((h1 hy).mono_left (nhdsWithin_mono _ inter_subset_right)).congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Finset.sum_congr rfl fun i _ => by rw [hfg i x hx.1 hx.2]))
  rw [← h4]; exact hc

/-- each regular point near `z` is in a sector at `z` -/
theorem sec_at {z : B → ℂ} {r : ℝ} (hr : 0 < r) (hs : ∀ x ∈ Metric.ball z r, ∀ b ∈ roots cs, pr M b z ≠ 0 → pr M b x ≠ 0) {u : B → ℂ} (hu : u ∈ Metric.ball z r) (hur : ∀ b ∈ roots cs, pr M b u ≠ 0) : ∃ S, IsSector cs z S ∧ u ∈ S := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ b ∈ roots cs, (pr M b u).re - t * (pr M b u).im ≠ 0 := by
    have h1 : ({t : ℝ | ∃ b ∈ roots cs, (pr M b u).re - t * (pr M b u).im = 0}).Finite := by
      have : {t : ℝ | ∃ b ∈ roots cs, (pr M b u).re - t * (pr M b u).im = 0} = ⋃ b ∈ roots cs, {t : ℝ | (pr M b u).re - t * (pr M b u).im = 0} := by ext t; simp
      rw [this]
      refine (CLBOUND.roots_fin cs).biUnion fun b hb => Set.Subsingleton.finite fun t h2 t' h3 => ?_
      have h2 : (pr M b u).re - t * (pr M b u).im = 0 := h2
      have h3 : (pr M b u).re - t' * (pr M b u).im = 0 := h3
      by_contra hne
      have h4 : (pr M b u).im = 0 := by
        have : (t' - t) * (pr M b u).im = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))
      rw [h4, mul_zero, sub_zero] at h2
      exact hur b hb (Complex.ext h2 h4)
    obtain ⟨t, ht⟩ := h1.infinite_compl.nonempty
    exact ⟨t, fun b hb h => ht ⟨b, hb, h⟩⟩
  have h0 : (1 + (t : ℂ) * Complex.I) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  let e : ℂ := ((‖(1 + (t : ℂ) * Complex.I)‖⁻¹ : ℝ) : ℂ) * (1 + (t : ℂ) * Complex.I)
  have he : ‖e‖ = 1 := by
    show ‖_ * _‖ = 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hm0 : u ∈ {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → (e * pr M b x).re ≠ 0} := ⟨hu, fun b hb _ => by
    show (_ * _ * _ : ℂ).re ≠ 0
    rw [mul_assoc, Complex.re_ofReal_mul]
    refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h0)) ?_
    have := ht b hb
    simpa [Complex.add_re, Complex.mul_re, add_mul, sub_eq_add_neg] using this⟩
  exact ⟨_, ⟨e, r, u, he, hr, hs, hm0, rfl⟩, mem_connectedComponentIn hm0⟩

/-- the number of independent restrictions does not depend on the set `S` -/
theorem has_all (hM : IsIrreducible M) {n : ℕ} {z : B → ℂ} {S S' : Set (B → ℂ)} (h : Nr cs z S) (h' : Nr cs z S') (H : Has cs χ m n z S) : Has cs χ m n z S' := by
  obtain ⟨r, hr, h1⟩ := small_ex cs z
  have hz : z ∈ closure S := h.near.self_of_nhds (self_YC z)
  have hz' : z ∈ closure S' := h'.near.self_of_nhds (self_YC z)
  obtain ⟨u, hu, huS⟩ := mem_closure_iff_nhds.1 hz _ (Metric.ball_mem_nhds z hr)
  obtain ⟨u', hu', huS'⟩ := mem_closure_iff_nhds.1 hz' _ (Metric.ball_mem_nhds z hr)
  let P : (B → ℂ) → Prop := fun x => ∃ T, Nr cs z T ∧ x ∈ T ∧ Has cs χ m n z T
  have key : ∀ x ∈ {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b x ≠ 0}, P x := by
    refine RAYM.const_on (reg_conn cs Metric.isOpen_ball (convex_ball z r)) (p := P) (fun x hx => ?_) (t₁ := u) ⟨hu, fun b hb => nm_iff.1 h.nice.2.2 u huS b hb⟩ ⟨S, h, huS, H⟩
    obtain ⟨T, hT, hxT⟩ := sec_at hr h1 hx.1 hx.2
    have hT' := Nr.of_sector hT
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hT'.nice.1.mem_nhds hxT)] with x' hx'
    exact ⟨fun ⟨T', h2, h3, h4⟩ => ⟨T, hT', hxT, has_move hM h2 hT' h3 hx' h4⟩, fun ⟨T', h2, h3, h4⟩ => ⟨T, hT', hx', has_move hM h2 hT' h3 hxT h4⟩⟩
  obtain ⟨T, h2, h3, h4⟩ := key u' ⟨hu', fun b hb => nm_iff.1 h'.nice.2.2 u' huS' b hb⟩
  exact has_move hM h2 h' h3 huS' h4

section Face

variable {z : B → ℂ}

theorem root_sum {b : B →₀ ℝ} (hb : b ∈ roots cs) {x : B → ℂ} (hx : ∀ j, (pr M (simpleRoot j) x).im = 0 ∧ 0 ≤ (pr M (simpleRoot j) x).re) : pr M b x = 0 ↔ ∀ i, b i = 0 ∨ pr M (simpleRoot i) x = 0 := by
  have hr : ∀ i, pr M (simpleRoot i) x = (((pr M (simpleRoot i) x).re : ℝ) : ℂ) := fun i => Complex.ext rfl (by simp [(hx i).1])
  have h1 : pr M b x = ((∑ i, b i * (pr M (simpleRoot i) x).re : ℝ) : ℂ) := by
    rw [CLHREAL.pr_sum]; push_cast; exact Finset.sum_congr rfl fun i _ => by rw [← hr i]
  constructor
  · intro h i
    rw [h1, Complex.ofReal_eq_zero] at h
    have h2 : b i * (pr M (simpleRoot i) x).re = 0 := by
      rcases (F73.Bridge.root_nonneg_or_nonpos cs hb).1 with h3 | h3
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (h3 k) (hx k).2).1 h i (Finset.mem_univ i)
      · exact (Finset.sum_eq_zero_iff_of_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (h3 k) (hx k).2).1 h i (Finset.mem_univ i)
    refine (mul_eq_zero.1 h2).imp id fun h3 => ?_
    rw [hr i, h3, Complex.ofReal_zero]
  · intro h
    rw [CLHREAL.pr_sum]
    exact Finset.sum_eq_zero fun i _ => by rcases h i with h2 | h2 <;> rw [h2] <;> simp

theorem pr_om {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) (b : B →₀ ℝ) (i : B) : pr M b (cv (ω i)) = (b i : ℂ) := by
  have h1 : ∀ k, gm (simpleRoot k) (ω i) = if k = i then 1 else 0 := hω i
  rw [CLHREAL.pr_sum, Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · rw [CLSOL.pr_cv, h1, if_pos rfl]; simp
  · rw [CLSOL.pr_cv, h1, if_neg hk]; simp

/-- `Y_ℂ` at a real point of the closed chamber: the coordinates `α_i`, `α_i(z) ≠ 0`, are coordinates on it -/
theorem face_dim (hx : ∀ j, (pr M (simpleRoot j) z).im = 0 ∧ 0 ≤ (pr M (simpleRoot j) z).re) : Module.finrank ℂ (YC cs z) = Fintype.card {i // pr M (simpleRoot i) z ≠ 0} := by
  classical
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  let L : YC cs z →ₗ[ℂ] ({i // pr M (simpleRoot i) z ≠ 0} → ℂ) := LinearMap.pi fun i => (pr M (simpleRoot i.1) : (B → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (YC cs z).subtype
  have hL : ∀ y i, L y i = pr M (simpleRoot i.1) y.1 := fun y i => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    refine Subtype.ext (EV6Q.pr_ext (c := fun _ => (1 : ℝ)) (fun _ => one_ne_zero) hω fun j => ?_)
    rw [show ((0 : YC cs z) : B → ℂ) = 0 from rfl, map_zero]
    by_cases hj : pr M (simpleRoot j) z = 0
    · exact y.2 _ (F16.Glue.simpleRoot_mem_roots cs j) hj
    · exact congrFun hy ⟨j, hj⟩
  have hsur : Function.Surjective L := fun c => by
    refine ⟨⟨∑ i, c i • cv (ω i.1), Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ fun b hb hbz => ?_⟩, funext fun j => ?_⟩
    · rw [pr_om hω, ((root_sum hb hx).1 hbz i.1).resolve_right i.2, Complex.ofReal_zero]
    · rw [hL]; show pr M _ (∑ i, c i • cv (ω i.1)) = _
      rw [map_sum, Finset.sum_eq_single j (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ j) h)]
      · rw [map_smul, pr_om hω, F16.Glue.simpleRoot_apply_self]; simp
      · rw [map_smul, pr_om hω, show (simpleRoot j.1 : B →₀ ℝ) k.1 = 0 from Finsupp.single_eq_of_ne fun h => hk (Subtype.ext h)]; simp
  rw [(LinearEquiv.ofBijective L ⟨hinj, hsur⟩).finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem Nr.tube (hM : IsIrreducible M) (χ : Bicolouring cs) (hx : ∀ j, (pr M (simpleRoot j) z).im = 0 ∧ 0 ≤ (pr M (simpleRoot j) z).re) : Nr cs z (tube M) := by
  refine ⟨⟨OBEDGE.isOpen_tube, OBEDGE.convex_tube, OBEDGE.noMirror_tube cs⟩, CLENDS.tube_ne cs, ?_⟩
  have h : ∀ᶠ y in 𝓝 z, ∀ j, 0 < (pr M (simpleRoot j) z).re → 0 < (pr M (simpleRoot j) y).re := eventually_all.2 fun j => by
    by_cases hj : 0 < (pr M (simpleRoot j) z).re
    · filter_upwards [((Complex.continuous_re.comp (pr M (simpleRoot j)).continuous).continuousAt (x := z)).eventually (lt_mem_nhds hj)] with y hy _ using hy
    · exact Eventually.of_forall fun _ h => absurd h hj
  filter_upwards [h] with y h1 hy
  rw [CLBOUND.closure_tube cs χ hM]
  intro j
  rcases (hx j).2.eq_or_lt with h2 | h2
  · rw [hy _ (F16.Glue.simpleRoot_mem_roots cs j) (Complex.ext h2.symm (hx j).1)]; exact le_rfl
  · exact (h1 j h2).le

/-- at a real point of the closed chamber the edge functions `p_i`, `α_i(z) ≠ 0`, have independent restrictions -/
theorem face_has (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) (hx : ∀ j, (pr M (simpleRoot j) z).im = 0 ∧ 0 ≤ (pr M (simpleRoot j) z).re) : Has cs χ m (Module.finrank ℂ (YC cs z)) z (tube M) := by
  classical
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨p, hb, hd, -⟩ := (BOUNDM.unitProof_BOUNDM B W M cs hM χ m hm).2.2.2.2.2 ω hω
  let ε : Fin (Module.finrank ℂ (YC cs z)) ≃ {i // pr M (simpleRoot i) z ≠ 0} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, face_dim hx])
  refine ⟨fun i => p (ε i).1, fun i => (hb _).1, fun a ha => funext fun k₀ => ?_⟩
  set F : (B → ℂ) → ℂ := fun x => ∑ i, a i * p (ε i).1 x with hF
  have hFs : ∀ x ∈ tube M, IsSolm cs χ m F x := flat_sum (fun i => (hb (ε i).1).1) a
  have hFc : ContinuousOn F (closure (tube M)) := continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hb _).2
  let k := (ε k₀).1
  have hk : pr M (simpleRoot k) z ≠ 0 := (ε k₀).2
  let y : ℝ → B → ℂ := fun t => ((1 - t : ℝ) : ℂ) • z + (t : ℂ) • cv (ω k)
  have hy : Continuous y := by fun_prop
  have hyp : ∀ t j, pr M (simpleRoot j) (y t) = ((1 - t : ℝ) : ℂ) * pr M (simpleRoot j) z + if j = k then (t : ℂ) else 0 := fun t j => by
    show pr M _ (_ • z + _ • cv (ω k)) = _
    rw [map_add, map_smul, map_smul, pr_om hω, smul_eq_mul, smul_eq_mul]
    congr 1
    split_ifs with h
    · rw [h, F16.Glue.simpleRoot_apply_self]; simp
    · rw [show (simpleRoot j : B →₀ ℝ) k = 0 from Finsupp.single_eq_of_ne (Ne.symm h)]; simp
  have hyc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, (pr M (simpleRoot j) (y t)).im = 0 ∧ 0 ≤ (pr M (simpleRoot j) (y t)).re := fun t ht j => by
    rw [hyp]
    have h1 := mul_nonneg (sub_nonneg.2 ht.2) (hx j).2
    split_ifs
    · refine ⟨by simp [(hx j).1, Complex.im_ofReal_mul], ?_⟩
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; linarith [ht.1]
    · refine ⟨by rw [add_zero, Complex.im_ofReal_mul, (hx j).1, mul_zero], ?_⟩
      rw [add_zero, Complex.re_ofReal_mul]; exact h1
  have hy0 : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j, pr M (simpleRoot j) (y t) = 0 ↔ pr M (simpleRoot j) z = 0 := fun t ht j => by
    have h1 : 0 < 1 - t := sub_pos.2 ht.2
    rw [hyp]
    constructor
    · intro h
      have h2 := congrArg Complex.re h
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at h2
      have h3 : 0 ≤ (if j = k then (t : ℂ) else 0).re := by split_ifs <;> simp [ht.1]
      have h4 := mul_nonneg h1.le (hx j).2
      have h5 : (1 - t) * (pr M (simpleRoot j) z).re = 0 := by linarith
      exact Complex.ext ((mul_eq_zero.1 h5).resolve_left h1.ne') (hx j).1
    · intro h
      rw [h, if_neg (fun h' : j = k => hk (by rw [← h']; exact h)), mul_zero, add_zero]
  have hyY : ∀ t ∈ Ico (0 : ℝ) 1, YC cs (y t) = YC cs z := fun t ht => by
    have h1 : ∀ b ∈ roots cs, pr M b (y t) = 0 ↔ pr M b z = 0 := fun b hb => by
      rw [root_sum hb (hyc t (Ico_subset_Icc_self ht)), root_sum hb hx]
      exact forall_congr' fun i => or_congr Iff.rfl (hy0 t ht i)
    ext x
    exact ⟨fun h b hb hbz => h b hb ((h1 b hb).2 hbz), fun h b hb hbz => h b hb ((h1 b hb).1 hbz)⟩
  have key : ∀ t ∈ Ico (0 : ℝ) 1, Zr cs (y t) (tube M) F := by
    refine RAYM.const_on isPreconnected_Ico (p := fun t => Zr cs (y t) (tube M) F) (fun t ht => ?_) (t₁ := 0) ⟨le_rfl, zero_lt_one⟩ (by simpa [y] using ha)
    have h1 := zr_loc hM χ hm (Nr.tube hM χ (hyc t (Ico_subset_Icc_self ht)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hy.continuousAt.eventually h1), self_mem_nhdsWithin] with t' h2 ht'
    exact (h2 (by rw [hyY t ht, ← hyY t' ht']; exact self_YC _)).2.2 F hFs
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ closure (tube M) := fun t ht => by
    rw [CLBOUND.closure_tube cs χ hM]; exact fun j => (hyc t ht j).2
  have h1 : ∀ t ∈ Ico (0 : ℝ) 1, F (y t) = 0 := fun t ht => by
    have h2 := hcl t (Ico_subset_Icc_self ht)
    haveI : (𝓝[tube M] (y t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
    exact tendsto_nhds_unique ((hFc _ h2).mono subset_closure) ((key t ht).self_of_nhds (self_YC _))
  have h2 : F (y 1) = 0 := by
    have h3 : ContinuousOn (fun t => F (y t)) (Icc 0 1) := hFc.comp hy.continuousOn hcl
    haveI : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one
    exact tendsto_nhds_unique ((h3 1 (right_mem_Icc.2 zero_le_one)).mono Ico_subset_Icc_self) (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (h1 t ht).symm))
  have h3 : y 1 = cv (ω k) := by simp [y]
  rw [h3] at h2
  have h4 : F (cv (ω k)) = a k₀ := by
    show ∑ i, a i * p (ε i).1 (cv (ω k)) = _
    rw [Finset.sum_eq_single k₀ (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h), hd, if_pos rfl, mul_one]
    rw [hd, if_neg (fun h => hi (ε.injective (Subtype.ext h)).symm), mul_zero]
  rw [← h4]; exact h2

end Face

theorem YC_w (g : W) (z y : B → ℂ) : wC cs g y ∈ YC cs (wC cs g z) ↔ y ∈ YC cs z := by
  have h : ∀ (g : W) (z y : B → ℂ), y ∈ YC cs z → wC cs g y ∈ YC cs (wC cs g z) := fun g z y h b hb hbz => by
    rw [CLHREAL.pr_wC] at hbz ⊢
    exact h _ (F16.Glue.geometricRepresentation_mem_roots cs g⁻¹ hb) hbz
  refine ⟨fun h' => ?_, h g z y⟩
  have := h g⁻¹ _ _ h'
  rwa [CLHREAL.wC_inv, CLHREAL.wC_inv] at this

theorem fin_w (g : W) (z : B → ℂ) : Module.finrank ℂ (YC cs (wC cs g z)) = Module.finrank ℂ (YC cs z) := by
  have hinj : Function.Injective (wC cs g) := fun x y h => by rw [← CLHREAL.wC_inv cs g x, h, CLHREAL.wC_inv]
  have : YC cs (wC cs g z) = (YC cs z).map (wC cs g : (B → ℂ) →ₗ[ℂ] (B → ℂ)) := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · intro h
      exact ⟨wC cs g⁻¹ y, (YC_w g z _).1 (by rw [CLHREAL.wC_inv']; exact h), CLHREAL.wC_inv' cs g y⟩
    · rintro ⟨x, hx, rfl⟩; exact (YC_w g z x).2 hx
  rw [this]
  exact (Submodule.equivMapOfInjective (wC cs g : (B → ℂ) →ₗ[ℂ] (B → ℂ)) hinj (YC cs z)).finrank_eq.symm

theorem has_w (g : W) {n : ℕ} {z : B → ℂ} {S : Set (B → ℂ)} (hN : Nr cs (wC cs g z) S) (H : Has cs χ m n (wC cs g z) S) : Nr cs z (CLHREAL.pre cs g S) ∧ Has cs χ m n z (CLHREAL.pre cs g S) := by
  have hm1 : ∀ x ∈ S, wC cs g⁻¹ x ∈ CLHREAL.pre cs g S := fun x hx => by show wC cs g (wC cs g⁻¹ x) ∈ S; rw [CLHREAL.wC_inv']; exact hx
  have hc : ∀ y, wC cs g y ∈ closure S → y ∈ closure (CLHREAL.pre cs g S) := fun y hy => by
    have := map_mem_closure (wC cs g⁻¹).continuous hy hm1
    rwa [CLHREAL.wC_inv] at this
  have hcs : ∀ {P : (B → ℂ) → Prop}, (∀ᶠ y in 𝓝 (wC cs g z), P y) → ∀ᶠ y in 𝓝 z, P (wC cs g y) := fun h => ((wC cs g).continuous.tendsto z).eventually h
  refine ⟨⟨⟨CLHREAL.isOpen_pre cs g hN.nice.1, CLHREAL.convex_pre cs g hN.nice.2.1, CLHREAL.noM_pre cs g hN.nice.2.2⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := hN.ne; exact ⟨_, hm1 x hx⟩
  · filter_upwards [hcs hN.near] with y hy hy' using hc y (hy ((YC_w g z y).2 hy'))
  obtain ⟨f, hf, hi⟩ := H
  refine ⟨fun i x => f i (wC cs g x), fun i x hx => HREALM.sol_act cs χ m g (hf i _ hx), fun a ha => hi a ?_⟩
  have h1 : ∀ᶠ y in 𝓝 (wC cs g z), wC cs g⁻¹ y ∈ YC cs z → Tendsto (fun x => ∑ i, a i * f i (wC cs g x)) (𝓝[CLHREAL.pre cs g S] (wC cs g⁻¹ y)) (𝓝 0) := by
    have := (wC cs g⁻¹).continuous.tendsto (wC cs g z)
    rw [CLHREAL.wC_inv] at this
    exact this.eventually ha
  unfold Zr
  filter_upwards [h1] with y hy hy'
  have h2 := hy ((YC_w g z _).1 (by rw [CLHREAL.wC_inv']; exact hy'))
  have h3 : Tendsto (wC cs g⁻¹) (𝓝[S] y) (𝓝[CLHREAL.pre cs g S] (wC cs g⁻¹ y)) :=
    tendsto_nhdsWithin_iff.2 ⟨((wC cs g⁻¹).continuous.tendsto y).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with x hx using hm1 x hx⟩
  refine (h2.comp h3).congr fun x => ?_
  simp only [Function.comp_apply, CLHREAL.wC_inv']

/-- **at each point `z` there are `dim Y` flat functions with independent restrictions to `Y_ℂ`** -/
theorem has_z (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) {z : B → ℂ} {S : Set (B → ℂ)} (hN : Nr cs z S) : Has cs χ m (Module.finrank ℂ (YC cs z)) z S := by
  let x : B → ℂ := fun i => ((z i).re : ℂ)
  let y : B → ℂ := fun i => ((z i).im : ℂ)
  let l : ℂ → B → ℂ := fun ζ => x + ζ • y
  have hl : Continuous l := by fun_prop
  have hlI : l Complex.I = z := by
    funext i; show ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ) = z i
    rw [mul_comm]; exact Complex.re_add_im (z i)
  have hrx : ∀ b, pr M b x = ((pr M b z).re : ℂ) := fun b => by
    rw [pr_apply, pr_apply, Complex.re_sum, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul]; push_cast; rfl
  have hry : ∀ b, pr M b y = ((pr M b z).im : ℂ) := fun b => by
    rw [pr_apply, pr_apply, Complex.im_sum, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Complex.im_ofReal_mul]; push_cast; rfl
  have hlb : ∀ b ζ, pr M b (l ζ) = (pr M b z).re + ζ * (pr M b z).im := fun b ζ => by
    show pr M b (x + ζ • y) = _
    rw [map_add, map_smul, hrx, hry, smul_eq_mul]
  let T : Set ℂ := {ζ | ∃ b ∈ roots cs, pr M b z ≠ 0 ∧ pr M b (l ζ) = 0}
  have hT : T.Finite := by
    have : T = ⋃ b ∈ roots cs, {ζ | pr M b z ≠ 0 ∧ pr M b (l ζ) = 0} := by ext ζ; simp only [T, mem_setOf_eq, mem_iUnion, exists_prop]
    rw [this]
    refine (CLBOUND.roots_fin cs).biUnion fun b hb => Set.Subsingleton.finite ?_
    rintro ζ ⟨h0, h1⟩ ζ' ⟨-, h2⟩
    rw [hlb] at h1 h2
    by_contra hne
    have h3 : (ζ - ζ') * ((pr M b z).im : ℂ) = 0 := by linear_combination h1 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
    rw [h4, mul_zero, add_zero] at h1
    exact h0 (Complex.ext (Complex.ofReal_eq_zero.1 h1) (Complex.ofReal_eq_zero.1 h4))
  have hYl : ∀ ζ ∈ Tᶜ, YC cs (l ζ) = YC cs z := fun ζ hζ => YC_eq (fun b hb hbz => by rw [hlb, hbz]; simp) fun b hb hbz h => hζ ⟨b, hb, hbz, h⟩
  have hconn : IsPreconnected Tᶜ := (hT.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hI : Complex.I ∈ Tᶜ := fun ⟨b, hb, h0, h1⟩ => h0 (by rw [hlI] at h1; exact h1)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : ℂ) ∈ Tᶜ := by
    have : ((fun t : ℝ => (t : ℂ)) ⁻¹' T).Finite := hT.preimage Complex.ofReal_injective.injOn
    exact this.infinite_compl.nonempty
  set n := Module.finrank ℂ (YC cs z)
  let P : ℂ → Prop := fun ζ => ∃ T', Nr cs (l ζ) T' ∧ Has cs χ m n (l ζ) T'
  have h1 : P t := by
    obtain ⟨g, hg⟩ := CLHREAL.ex_g cs (l t)
    have h2 : wC cs g (l t) ∈ closure (tube M) := by
      refine mem_closure_iff_frequently.2 ?_
      exact ((wC cs g).continuous.tendsto (l t)).frequently hg
    have h3 : ∀ j, (pr M (simpleRoot j) (wC cs g (l t))).im = 0 ∧ 0 ≤ (pr M (simpleRoot j) (wC cs g (l t))).re := fun j => by
      refine ⟨?_, by rw [CLBOUND.closure_tube cs χ hM] at h2; exact h2 j⟩
      rw [CLHREAL.pr_wC, hlb]; simp
    have h4 := face_has (m := m) hM χ hm h3
    rw [fin_w, hYl _ ht] at h4
    obtain ⟨h5, h6⟩ := has_w g (Nr.tube hM χ h3) h4
    exact ⟨_, h5, h6⟩
  have h2 : ∀ ζ ∈ Tᶜ, P ζ := by
    refine RAYM.const_on hconn (p := P) (fun ζ hζ => ?_) ht h1
    obtain ⟨S₀, hS₀⟩ := sector_ex hM χ (l ζ)
    have h3 := zr_loc hM χ hm (Nr.of_sector hS₀)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hl.continuousAt.eventually h3), self_mem_nhdsWithin] with ζ' h4 hζ'
    obtain ⟨-, h5, h6⟩ := h4 (by rw [hYl ζ hζ, ← hYl ζ' hζ']; exact self_YC _)
    have h7 : Has cs χ m n (l ζ') S₀ ↔ Has cs χ m n (l ζ) S₀ := by
      constructor
      · rintro ⟨f, hf, hi⟩; exact ⟨f, hf, fun a ha => hi a ((h6 _ (flat_sum hf a)).2 ha)⟩
      · rintro ⟨f, hf, hi⟩; exact ⟨f, hf, fun a ha => hi a ((h6 _ (flat_sum hf a)).1 ha)⟩
    exact ⟨fun ⟨T', h8, h9⟩ => ⟨S₀, Nr.of_sector hS₀, h7.1 (has_all hM h8 h5 h9)⟩, fun ⟨T', h8, h9⟩ => ⟨S₀, h5, h7.2 (has_all hM h8 (Nr.of_sector hS₀) h9)⟩⟩
  obtain ⟨T', h3, h4⟩ := h2 _ hI
  rw [hlI] at h3 h4
  exact has_all hM h3 hN h4

theorem bil_inj (cs : CoxeterSystem M W) {x x' : B → ℂ} (h : bil M x = bil M x') : x = x' := by
  obtain ⟨η, l, -, -, -, -, he⟩ := spec cs ∅
  rw [expand_c he x, expand_c he x']
  exact Finset.sum_congr rfl fun i _ => by rw [← bil_cv', ← bil_cv', CLBOUND.bil_symm, h, CLBOUND.bil_symm]

theorem irr_ne' (hM : IsIrreducible M) : Nonempty B := by
  first
    | exact hM.1
    | exact hM.nonempty
    | exact hM.1.nonempty

/-- each flat function on `S` is, on `S`, an element of the solution space of the library -/
theorem to_Sol (hM : IsIrreducible M) {S : Set (B → ℂ)} (hS : Nice cs S) (hne : S.Nonempty) {f : (B → ℂ) → ℂ} (hf : ∀ x ∈ S, IsSolm cs χ m f x) : ∃ F ∈ SOLM.Sol cs χ m S, EqOn F f S := by
  classical
  refine ⟨fun x => if x ∈ S then f x else 0, ⟨fun x hx => ?_, fun x hx => if_neg hx⟩, fun x hx => if_pos hx⟩
  exact SOLM.isSol_congr cs χ m (by filter_upwards [hS.1.mem_nhds hx] with y hy using (if_pos hy).symm) (hf x hx)

section Lam

variable {z : B → ℂ} {S : Set (B → ℂ)}

theorem eqOn_tend {S : Set (B → ℂ)} {F f : (B → ℂ) → ℂ} (h : EqOn F f S) {y : B → ℂ} {c : ℂ} (hF : Tendsto F (𝓝[S] y) (𝓝 c)) : Tendsto f (𝓝[S] y) (𝓝 c) :=
  hF.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using h hx)

/-- **the limit map**: a linear map from the flat functions on `S` onto `Y_ℂ`; its kernel are the flat functions that vanish on `Y_ℂ` near `z` -/
theorem lam_ex (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) (hN : Nr cs z S) {v : B → ℂ} {ρ δ : ℝ} (D : SD cs z S v ρ δ) :
    ∃ Λ : SOLM.Sol cs χ m S →ₗ[ℂ] YC cs z, Function.Surjective Λ ∧ (∀ f, Λ f = 0 ↔ Zr cs z S f.1) ∧
      ∀ f, ∃ w : YC cs z → B → ℂ, w ⟨z, self_YC z⟩ = (Λ f).1 ∧ IsFlatY cs m z w (BY cs z ρ) ∧ ∀ y ∈ BY cs z ρ, Tendsto f.1 (𝓝[S] y.1) (𝓝 (2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y))) := by
  let z' : YC cs z := ⟨z, self_YC z⟩
  have hz' : z' ∈ BY cs z ρ := BY_self D.rp
  choose w h1 h2 h3 h4 using fun f : SOLM.Sol cs χ m S => restr hM hm hN.nice D f.2.1
  have hd : ∀ (f : SOLM.Sol cs χ m S) n, DifferentiableAt ℂ f.1 (z + (sq n : ℂ) • v) := fun f n => (f.2.1 _ (D.ray z (self_YC z) hz' _ (sq_mem n))).1.differentiableAt
  let Λ : SOLM.Sol cs χ m S →ₗ[ℂ] YC cs z :=
    { toFun := fun f => ⟨w f z', (h1 f z' hz').1⟩
      map_add' := fun f g => Subtype.ext (bil_inj cs (tendsto_nhds_unique (h2 (f + g) z' hz') (by
        have h5 : bil M (w f z' + w g z') = bil M (w f z') + bil M (w g z') := by
          refine ContinuousLinearMap.ext fun ξ => ?_
          rw [ContinuousLinearMap.add_apply]; simp only [LOC6Z.bil_cv, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        show Tendsto _ _ (𝓝 (bil M (w f z' + w g z')))
        rw [h5]
        exact ((h2 f z' hz').add (h2 g z' hz')).congr fun n => (fderiv_add (hd f n) (hd g n)).symm)))
      map_smul' := fun c f => Subtype.ext (bil_inj cs (tendsto_nhds_unique (h2 (c • f) z' hz') (by
        have h5 : bil M (c • w f z') = c • bil M (w f z') := by
          refine ContinuousLinearMap.ext fun ξ => ?_
          rw [ContinuousLinearMap.smul_apply]; simp only [LOC6Z.bil_cv, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
        show Tendsto _ _ (𝓝 (bil M (c • w f z')))
        rw [h5]
        exact ((h2 f z' hz').const_smul c).congr fun n => (fderiv_const_smul (hd f n) c).symm))) }
  have hk : ∀ f, Λ f = 0 ↔ Zr cs z S f.1 := fun f => by
    have h5 := zr_w hM hm D (h1 f) (h3 f) (h4 f) hz'
    exact ⟨fun h => h5.2 (congrArg Subtype.val h), fun h => Subtype.ext (h5.1 h)⟩
  refine ⟨Λ, ?_, hk, fun f => ⟨w f, rfl, h1 f, h3 f⟩⟩
  obtain ⟨f, hf, hi⟩ := has_z hM χ hm hN
  choose F hF hFf using fun i => to_Sol hM hN.nice hN.ne (hf i)
  let L : (Fin (Module.finrank ℂ (YC cs z)) → ℂ) →ₗ[ℂ] SOLM.Sol cs χ m S := Fintype.linearCombination ℂ fun i => (⟨F i, hF i⟩ : SOLM.Sol cs χ m S)
  have hL : ∀ a x, (L a).1 x = ∑ i, a i * F i x := fun a x => by
    have : (L a).1 = ∑ i, a i • F i := by
      show ((∑ i, a i • (⟨F i, hF i⟩ : SOLM.Sol cs χ m S) : SOLM.Sol cs χ m S) : (B → ℂ) → ℂ) = _
      rw [Submodule.coe_sum]; rfl
    rw [this, Finset.sum_apply]; rfl
  have hinj : Function.Injective (Λ ∘ₗ L) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    refine hi a ?_
    have h5 := (hk (L a)).1 ha
    unfold Zr at h5 ⊢
    filter_upwards [h5] with y hy hy'
    refine eqOn_tend (fun x hx => ?_) (hy hy')
    rw [hL]; exact Finset.sum_congr rfl fun i _ => by rw [hFf i hx]
  have hsur : Function.Surjective (Λ ∘ₗ L) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_fin_fun])).1 hinj
  exact fun y => by obtain ⟨a, ha⟩ := hsur y; exact ⟨L a, ha⟩

end Lam

/-- the space of the flat functions on `S` that vanish on `Y_ℂ` near `z` -/
def Kz (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (z : B → ℂ) (S : Set (B → ℂ)) : Submodule ℂ (SOLM.Sol cs χ m S) where
  carrier := {f | Zr cs z S f.1}
  add_mem' := fun {f g} hf hg => by
    show Zr cs z S (f.1 + g.1)
    have hf : Zr cs z S f.1 := hf
    have hg : Zr cs z S g.1 := hg
    unfold Zr at *
    filter_upwards [hf, hg] with y h1 h2 h3
    have := (h1 h3).add (h2 h3)
    rw [add_zero] at this; exact this
  zero_mem' := Eventually.of_forall fun y _ => tendsto_const_nhds
  smul_mem' := fun c f hf => by
    show Zr cs z S (c • f.1)
    have hf : Zr cs z S f.1 := hf
    unfold Zr at *
    filter_upwards [hf] with y h1 h3
    have := (h1 h3).const_smul c
    rw [smul_zero] at this; exact this

/-- the system in the directions of `Y` at a regular point `y` of `Y_ℂ` maps `Y_ℂ` into itself -/
theorem stab (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) {z : B → ℂ} {x : B → ℂ} (hx : x ∈ YC cs z) (ξ : YC cs z) : OmY cs m z ⟨z, self_YC z⟩ x ξ ∈ YC cs z := by
  obtain ⟨S, hS⟩ := sector_ex hM χ z
  have hN := Nr.of_sector hS
  obtain ⟨v, ρ, δ, D⟩ := hN.sd
  obtain ⟨Λ, h1, -, h2⟩ := lam_ex (m := m) hM χ hm hN D
  obtain ⟨f, hf⟩ := h1 ⟨x, hx⟩
  obtain ⟨w, h3, h4, -⟩ := h2 f
  rw [hf] at h3
  have h5 := (h4 _ (BY_self D.rp)).2
  rw [h3] at h5
  intro b hb hbz
  have h6 : HasFDerivAt (fun y => pr M b (w y)) ((pr M b).comp (OmY cs m z ⟨z, self_YC z⟩ x)) ⟨z, self_YC z⟩ := (pr M b).hasFDerivAt.comp _ h5
  have h7 : (fun y => pr M b (w y)) =ᶠ[𝓝 (⟨z, self_YC z⟩ : YC cs z)] fun _ => 0 := by
    filter_upwards [(BY_open z ρ).mem_nhds (BY_self D.rp)] with y hy using (h4 y hy).1 b hb hbz
  exact congrArg (fun l : YC cs z →L[ℂ] ℂ => l ξ) (h6.unique ((hasFDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq h7))

/-- **lem:sector**: source, hand proof and fidelity statement are in the head of the file. -/
theorem lem_sector (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) {z : B → ℂ} {S : Set (B → ℂ)} (hS : IsSector cs z S) :
    (∀ f, (∀ x ∈ S, IsSolm cs χ m f x) → ∃ F, ContinuousOn F (closure S) ∧ EqOn F f S) ∧
    ∃ ρ > 0, (∀ y ∈ YC cs z, y ∈ Metric.ball z ρ → y ∈ closure S) ∧
      (∀ S', IsSector cs z S' → ∃ r > 0, ∀ (γ : ℝ → B → ℂ) (G : ℝ → (B → ℂ) → ℂ), ContinuousOn γ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b (γ t) ≠ 0) → IsCont cs χ m γ G →
        γ 0 ∈ S → γ 1 ∈ S' → ∀ f f', (∀ x ∈ S, IsSolm cs χ m f x) → (∀ x ∈ S', IsSolm cs χ m f' x) → f =ᶠ[𝓝 (γ 0)] G 0 → f' =ᶠ[𝓝 (γ 1)] G 1 →
          ∀ y ∈ YC cs z, y ∈ Metric.ball z r → ∃ c, Tendsto f (𝓝[S] y) (𝓝 c) ∧ Tendsto f' (𝓝[S'] y) (𝓝 c)) ∧
      (∀ y ∈ YC cs z, (∀ b ∈ roots cs, pr M b z ≠ 0 → pr M b y ≠ 0) → ∀ x ∈ YC cs z, ∀ ξ ∈ YC cs z, ∑ b ∈ Nz cs z, ((m : ℂ) * (pr M b x / pr M b y)) • pr M b ξ • cv b ∈ YC cs z) ∧
      (∀ f, (∀ x ∈ S, IsSolm cs χ m f x) → ∃ w, IsFlatY cs m z w (BY cs z ρ) ∧ ∀ y ∈ BY cs z ρ, Tendsto f (𝓝[S] y.1) (𝓝 (2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y)))) ∧
      (∀ r, 0 < r → r ≤ ρ → ∀ w, IsFlatY cs m z w (BY cs z r) → ∃ f, (∀ x ∈ S, IsSolm cs χ m f x) ∧ ∀ y ∈ BY cs z r, Tendsto f (𝓝[S] y.1) (𝓝 (2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y)))) ∧
      Module.finrank ℂ (Kz cs χ m z S) + Module.finrank ℂ (YC cs z) = Fintype.card B := by
  have hN := Nr.of_sector hS
  obtain ⟨v, ρ, δ, D⟩ := hN.sd
  obtain ⟨Λ, hsur, hker, hw⟩ := lam_ex (m := m) hM χ hm hN D
  refine ⟨fun f hf => ((good_nice (χ := χ) (m := m) hM hN.nice).2.2.2 f hf).2.2, ρ, D.rp, D.cl, fun S' hS' => ?_, fun y hy hy0 x hx ξ hξ => ?_, fun f hf => ?_, fun r hr hrρ w h1 => ?_, ?_⟩
  · have hN' := Nr.of_sector hS'
    obtain ⟨r₀, hr₀, h0⟩ := small_ex cs z
    obtain ⟨r₁, h1, h2⟩ := Metric.eventually_nhds_iff_ball.1 hN'.near
    refine ⟨min ρ (min r₀ r₁), lt_min D.rp (lt_min hr₀ h1), fun γ G hγ hγr hG hγ0 hγ1 f f' hf hf' h3 h4 y hy hyr => ?_⟩
    have hyS := D.cl y hy (Metric.ball_subset_ball (min_le_left _ _) hyr)
    have hyS' := h2 y (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hyr) hy
    obtain ⟨c, hc⟩ := lim_ex hM hN.nice hf hyS
    obtain ⟨c', hc'⟩ := lim_ex hM hN'.nice hf' hyS'
    have hU : Small cs y (Metric.ball z (min ρ (min r₀ r₁))) := ⟨Metric.isOpen_ball, convex_ball _ _, hyr, fun x hx b hb hby =>
      h0 x (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx) b hb fun h => hby (hy b hb h)⟩
    have h5 := cont_val hM hU hγ hγr hG (val_of hN.nice hf hγ0 hyS h3 hc) 1 (right_mem_Icc.2 zero_le_one)
    have h6 := val_uniq (Filter.EventuallyEq.refl _ _) h5 (val_of hN'.nice hf' hγ1 hyS' h4 hc')
    exact ⟨c, hc, h6 ▸ hc'⟩
  · have hY : YC cs y = YC cs z := YC_eq hy hy0
    have hNz : Nz cs z = Nz cs y := by
      ext b
      rw [mem_Nz, mem_Nz]
      refine and_congr_right fun hb => ⟨fun h => hy0 b ((CLHREAL.mem_PR cs).1 hb).1 h, fun h h' => h (hy b ((CLHREAL.mem_PR cs).1 hb).1 h')⟩
    have h1 := stab (m := m) hM χ hm (z := y) (x := x) (by rw [hY]; exact hx) ⟨ξ, by rw [hY]; exact hξ⟩
    rw [OmY_apply] at h1
    rw [hNz, ← hY]; exact h1
  · obtain ⟨w, h1, -, h2, -⟩ := restr hM hm hN.nice D hf
    exact ⟨w, h1, h2⟩
  · obtain ⟨f, hf⟩ := hsur ⟨w ⟨z, self_YC z⟩, (h1 _ (BY_self hr)).1⟩
    obtain ⟨w', h2, h3, h4⟩ := hw f
    rw [hf] at h2
    have hsub : BY cs z r ⊆ BY cs z ρ := fun y hy => Metric.ball_subset_ball hrρ hy
    have h5 := flatY_uniq D.dp (BY_convex z r) (fun y hy => D.low' y (hsub hy)) (fun y hy => h3 y (hsub hy)) h1 (BY_self hr) h2
    exact ⟨f.1, f.2.1, fun y hy => by rw [← h5 y hy]; exact h4 y (hsub hy)⟩
  · have h1 : Kz cs χ m z S = LinearMap.ker Λ := by ext f; rw [LinearMap.mem_ker, hker]; rfl
    have h2 := SOLM.finrank_Sol cs χ m hM hN.nice.1 hN.nice.2.1 hN.nice.2.2 hN.ne
    haveI : Module.Finite ℂ (SOLM.Sol cs χ m S) := by
      haveI : Nonempty B := irr_ne' hM
      exact Module.finite_of_finrank_pos (by rw [h2]; exact Fintype.card_pos)
    have h3 := LinearMap.finrank_range_add_finrank_ker Λ
    rw [LinearMap.range_eq_top.2 hsur, finrank_top, h2] at h3
    rw [h1, add_comm]; exact h3

end Z3Sec

end
