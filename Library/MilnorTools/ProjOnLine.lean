/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.InnerNonnegOfPos

@[expose] public section

/-!
# The connection of a folded root system is the restriction of the connection

HAND PROOF. A point of `V_ℂ` is a pair (real part, imaginary part); `cval b z` is the value of the root `b` at `z`, and `omega` is the connection form `m ∑_(b > 0) (b(u) / b(x)) (b(w) / 2) b`. `U` is a subspace of `E`, `P` the orthogonal projection to `U`, and `Ψ` the root system of the
restricted group; `RestrictHyp` contains the relations between the two systems.
(1) Let `r` be a root of `Ψ` with `(r, r) = 2` and let `P b` be on the line of `r`. Then `P b = ((b, r) / 2) r` (`proj_on_line`). For the positive roots `b` over the line of `r` the hypotheses say `∑ (b, r)² = 4` and `∑ (b, r)(b - P b) = 0`; so `∑ (b, r) b = 2 r` (`line_expansion`).
(2) Each root `b` is over the line of exactly one positive root of `Ψ` (`exists_line`, `unique_line`): the lines of the projections are the lines of the reflections, a vector on such a line can be scaled to the norm of a root, and two positive roots of the same norm on one line are equal.
(3) `restrict_omega`. For `x, u ∈ U_ℂ` sort the sum by the lines of (2). For `b` over the line of `r` the quotient `b(u) / b(x)` is `r(u) / r(x)`, because `b` is a multiple of `r` on `U`. The rest of the sum over these `b` is `∑ (b, r) b(w) = 2 r(w)` by (1). So the projection of the connection of
`Φ` is the connection of `Ψ`, applied to `P w`.
(4) `restrict_wall`. Let `w` be a real flat field on the chamber with the limit `0` of `(x, w(x))` on the wall `j`. The chamber of `Ψ` is the intersection of `U` with the chamber of `Φ`. By (3) and the chain rule `P w` is flat on it. For `x ∈ U` the function `(x, P w(x))` is `(x, w(x))`, and
the wall of the class of `j` is in the wall `j`; so the limit on it is `0`.

FIDELITY. This is a support file. It states no printed result. The relations between the two root systems are hypotheses (`RestrictHyp`).
-/

set_option linter.unusedSectionVars false

set_option linter.unusedDecidableInType false

set_option linter.unusedFintypeInType false

set_option linter.unusedTactic false

open scoped InnerProductSpace Topology

open Finset

namespace FOLDU

section FlatDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point of `V_ℂ` is a pair `z = (x, y)`, for `x + i y`. `cval b z = b(z) = ⟪b, x⟫ + i ⟪b, y⟫`. -/
noncomputable def cval (b : E) (z : E × E) : ℂ := ⟨⟪b, z.1⟫_ℝ, ⟪b, z.2⟫_ℝ⟩

/-- The vector `c b` of `V_ℂ`, for a complex number `c` and a real vector `b`. -/
def cvec (c : ℂ) (b : E) : E × E := (c.re • b, c.im • b)

/-- The complex bilinear extension of the inner product. -/
noncomputable def cdot (z w : E × E) : ℂ :=
  ⟨⟪z.1, w.1⟫_ℝ - ⟪z.2, w.2⟫_ℝ, ⟪z.1, w.2⟫_ℝ + ⟪z.2, w.1⟫_ℝ⟩

variable {ι : Type*} [Fintype ι]

/-- The level-`m` connection form at the point `x`, on the tangent vector `u`, applied to `w`:
`m ∑_(b > 0) (b(u) / b(x)) (b(w) / 2) b`. -/
noncomputable def omega (Φ : Set E) (a : ι → E) (m : ℕ) (x u w : E × E) : E × E :=
  (m : ℝ) • ∑ᶠ b ∈ posRoots Φ a, cvec (cval b u / cval b x * (cval b w / 2)) b

/-- `w` is a real flat vector on the chamber `C` of `a` whose flat function `x ↦ ⟪x, w x⟫` is `0` on the wall `j` of `C`
(as a limit from `C`): the elements of `S_(H_j)` that are real on `C`. -/
def IsWallFlat (Φ : Set E) (a : ι → E) (m : ℕ) (j : ι) (w : E → E) : Prop :=
  (∀ x ∈ chamber a, DifferentiableAt ℝ w x ∧
    ∀ u, (fderiv ℝ w x u, (0 : E)) = omega Φ a m (x, 0) (u, 0) (w x, 0)) ∧
  ∀ y ∈ closure (chamber a), ⟪a j, y⟫_ℝ = 0 → Filter.Tendsto (fun x => ⟪x, w x⟫_ℝ) (𝓝[chamber a] y) (𝓝 0)

/-- `c` is a path from the real chamber `C` to `x`, in the regular points for all times `< 1`. -/
structure IsPath (Φ : Set E) (a : ι → E) (c : ℝ → E × E) (x : E × E) : Prop where
  cont : ContinuousOn c (Set.Icc 0 1)
  diff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ c t
  start_real : (c 0).2 = 0
  start_mem : (c 0).1 ∈ chamber a
  stop : c 1 = x
  regular : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ b ∈ Φ, cval b (c t) ≠ 0

/-- `W` is a flat vector along the path `c`. -/
def IsFlatAlong (Φ : Set E) (a : ι → E) (m : ℕ) (c W : ℝ → E × E) : Prop :=
  ContinuousOn W (Set.Ico 0 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W (omega Φ a m (c t) (deriv c t) (W t)) t

/-- The inclusion `U_ℂ → V_ℂ`. -/
def incl {U : Submodule ℝ E} (z : U × U) : E × E := (z.1, z.2)

end FlatDefs

section E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Set E} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {a : ι → E} {U : Submodule ℝ E} {Ψ : Set U} {γ : κ → U} {π : ι → κ}

/-- The projection `V_ℂ → U_ℂ`. -/
noncomputable def projC (U : Submodule ℝ E) : (E × E) →L[ℝ] (U × U) :=
  U.orthogonalProjectionOnto.prodMap U.orthogonalProjectionOnto

theorem projC_apply (z : E × E) : projC U z = (proj U z.1, proj U z.2) := rfl

theorem projC_cvec (c : ℂ) (b : E) : projC U (cvec c b) = cvec c (proj U b) := by
  simp [projC_apply, cvec, proj]

theorem cval_incl (b : E) (z : U × U) : cval b (incl z) = cval (proj U b) z := by
  unfold cval incl; rw [inner_proj, inner_proj]

theorem cval_proj (r : U) (w : E × E) : cval (r : E) w = cval r (projC U w) := by
  unfold cval
  rw [projC_apply]
  simp only
  rw [real_inner_comm (proj U w.1), real_inner_comm (proj U w.2), inner_proj, inner_proj,
    real_inner_comm w.1, real_inner_comm w.2]

theorem cdot_incl (z : U × U) (w : E × E) : cdot (incl z) w = cdot z (projC U w) := by
  unfold cdot incl
  rw [projC_apply]
  simp only
  have : ∀ (x : U) (v : E), ⟪(x : E), v⟫_ℝ = ⟪x, proj U v⟫_ℝ := fun x v => by
    rw [real_inner_comm, ← inner_proj, real_inner_comm]
  simp only [this]

theorem cval_smul (s : ℝ) (r : E) (z : E × E) : cval (s • r) z = s * cval r z := by
  apply Complex.ext <;> simp [cval, real_inner_smul_left]

theorem cvec_smul (c : ℂ) (s : ℝ) (r : E) : cvec c (s • r) = cvec (s * c) r := by
  simp [cvec, smul_smul, mul_comm]

theorem cvec_sum {α : Type*} (s : Finset α) (f : α → ℂ) (r : E) :
    ∑ i ∈ s, cvec (f i) r = cvec (∑ i ∈ s, f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cvec]; rfl
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, ih]; simp [cvec, add_smul]

/-- For `b` over the line of `r`: `P b = (⟪b, r⟫ / 2) r`. -/
theorem proj_on_line {r : U} (hr : ⟪r, r⟫_ℝ = 2) {b : E} (hb : proj U b ∈ ℝ ∙ r) :
    proj U b = (⟪b, (r : E)⟫_ℝ / 2) • r := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hb
  rw [← inner_proj, ← hc, real_inner_smul_left, hr]
  congr 1; ring

theorem finite_pos (h : IsRootSystem Φ) : (posRoots Φ a).Finite := h.finite.subset fun _ hb => hb.1

/-- (H2) in the form used in step (1): `∑ ⟪b, r⟫ b = 2 r`, over the positive roots `b` over the line of `r`. -/
theorem line_expansion (H : RestrictHyp Φ a U Ψ γ π) {r : U} (hr : r ∈ Ψ)
    (B : Finset E) (hB : ∀ b, b ∈ B ↔ b ∈ posRoots Φ a ∧ proj U b ∈ ℝ ∙ r) :
    ∑ b ∈ B, ⟪b, (r : E)⟫_ℝ • b = (2 : ℝ) • (r : E) := by
  have hn := H.rootSystem.norm r hr
  have hset : {b | b ∈ posRoots Φ a ∧ proj U b ∈ ℝ ∙ r} = (B : Set E) := by
    ext b; simp [hB]
  have h1 := H.h2_sq r hr
  have h2 := H.h2_perp r hr
  rw [hset, finsum_mem_coe_finset] at h1 h2
  have h20 : √(2:ℝ) ≠ 0 := by positivity
  have h22 : √(2:ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1' : ∑ b ∈ B, ⟪b, (r : E)⟫_ℝ ^ 2 = 4 := by
    have : ∀ b ∈ B, ⟪b, (r : E)⟫_ℝ ^ 2 = 2 * (⟪b, (r : E)⟫_ℝ / √2) ^ 2 := fun b _ => by
      rw [div_pow, h22]; ring
    rw [sum_congr rfl this, ← mul_sum, h1]; norm_num
  have h2' : ∑ b ∈ B, ⟪b, (r : E)⟫_ℝ • (b - (proj U b : E)) = 0 := by
    have : ∀ b ∈ B, ⟪b, (r : E)⟫_ℝ • (b - (proj U b : E))
        = √2 • ((⟪b, (r : E)⟫_ℝ / √2) • (b - (proj U b : E))) := fun b _ => by
      rw [smul_smul]; congr 1; field_simp
    rw [sum_congr rfl this, ← smul_sum, h2, smul_zero]
  have h3 : ∀ b ∈ B, ⟪b, (r : E)⟫_ℝ • b
      = ⟪b, (r : E)⟫_ℝ • (b - (proj U b : E)) + (⟪b, (r : E)⟫_ℝ ^ 2 / 2) • (r : E) := by
    intro b hb
    have h4 := proj_on_line hn ((hB b).1 hb).2
    have h5 : (proj U b : E) = (⟪b, (r : E)⟫_ℝ / 2) • (r : E) := by
      conv_lhs => rw [h4]
      rfl
    rw [h5, smul_sub, smul_smul, show ⟪b, (r : E)⟫_ℝ * (⟪b, (r : E)⟫_ℝ / 2) = ⟪b, (r : E)⟫_ℝ ^ 2 / 2 by ring]
    abel
  rw [sum_congr rfl h3, sum_add_distrib, h2', zero_add, ← sum_smul, ← sum_div, h1']
  norm_num

/-- Each root of `W'` is over the line of exactly one positive root of `W`. -/
theorem exists_line (H : RestrictHyp Φ a U Ψ γ π) {b : E} (hb : b ∈ Φ) :
    ∃ r ∈ posRoots Ψ γ, proj U b ∈ ℝ ∙ r := by
  have h1 : (ℝ ∙ proj U b) ∈ {L : Submodule ℝ U | ∃ b ∈ Φ, L = ℝ ∙ proj U b} := ⟨b, hb, rfl⟩
  rw [H.h1_lines] at h1
  obtain ⟨r, hr, hW, hL⟩ := h1
  have hn : 0 < ⟪r, r⟫_ℝ := real_inner_self_pos.2 hr
  have hs : 0 < √(2 / ⟪r, r⟫_ℝ) := Real.sqrt_pos.2 (by positivity)
  have hsq : √(2 / ⟪r, r⟫_ℝ) * √(2 / ⟪r, r⟫_ℝ) = 2 / ⟪r, r⟫_ℝ := Real.mul_self_sqrt (by positivity)
  have hm : √(2 / ⟪r, r⟫_ℝ) • r ∈ Ψ := by
    rw [H.h1_roots]
    refine ⟨?_, by rw [refl_smul hs.ne']; exact hW⟩
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc, hsq]
    field_simp
  have hmem : proj U b ∈ ℝ ∙ (√(2 / ⟪r, r⟫_ℝ) • r) := by
    rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hs.ne'), ← hL]
    exact Submodule.mem_span_singleton_self _
  rcases pos_or_neg H.rootSystem H.h4_simple hm with hp | hp
  · exact ⟨_, hp, hmem⟩
  · refine ⟨_, hp, ?_⟩
    rw [← neg_one_smul ℝ (√(2 / ⟪r, r⟫_ℝ) • r), Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by norm_num))]
    exact hmem

theorem unique_line (H : RestrictHyp Φ a U Ψ γ π) {b : E} (hb : b ∈ Φ) {r s : U} (hr : r ∈ posRoots Ψ γ)
    (hs : s ∈ posRoots Ψ γ) (h1 : proj U b ∈ ℝ ∙ r) (h2 : proj U b ∈ ℝ ∙ s) : r = s := by
  have nr := H.rootSystem.norm r hr.1
  have ns := H.rootSystem.norm s hs.1
  have h0 := H.h1_ne b hb
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1 h2
  have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by rw [← hc, zero_smul])
  have h3 : r = (c⁻¹ * e) • s := by rw [← smul_smul, he, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have h4 := nr
  rw [h3, real_inner_smul_left, inner_smul_right, ns] at h4
  have h5 : (c⁻¹ * e - 1) * (c⁻¹ * e + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h6 | h6
  · rw [h3, show c⁻¹ * e = 1 by linarith, one_smul]
  · exfalso
    rw [show c⁻¹ * e = -1 by linarith, neg_one_smul] at h3
    exact not_pos_neg H.rootSystem H.h4_simple hs (by rw [← h3]; exact hr)

/-- **Step (1) of Lemma RESTRICT, the identity (RI):** the connection of `W'` restricts to the connection of `W`. -/
theorem restrict_omega (h : IsRootSystem Φ) (H : RestrictHyp Φ a U Ψ γ π) (m : ℕ) {x : U × U}
    (_hx : ∀ r ∈ Ψ, cval r x ≠ 0) (u : U × U) (w : E × E) :
    projC U (omega Φ a m (incl x) (incl u) w) = omega Ψ γ m x u (projC U w) := by
  classical
  unfold omega
  rw [map_smul]
  congr 1
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_pos (a := a) h),
    finsum_mem_eq_finite_toFinset_sum _ (finite_pos (a := γ) H.rootSystem), map_sum]
  choose! ρ hρ1 hρ2 using fun b (hb : b ∈ Φ) => exists_line H hb
  rw [← sum_fiberwise_of_maps_to (g := ρ) (t := (finite_pos (a := γ) H.rootSystem).toFinset) (fun b hb => by
    rw [Set.Finite.mem_toFinset] at hb ⊢; exact hρ1 b hb.1)]
  refine sum_congr rfl fun r hr => ?_
  rw [Set.Finite.mem_toFinset] at hr
  have hn := H.rootSystem.norm r hr.1
  have hB : ∀ b, b ∈ (finite_pos (a := a) h).toFinset.filter (fun b => ρ b = r)
      ↔ b ∈ posRoots Φ a ∧ proj U b ∈ ℝ ∙ r := by
    intro b
    rw [mem_filter, Set.Finite.mem_toFinset]
    refine and_congr_right fun hb => ⟨fun h1 => by rw [← h1]; exact hρ2 b hb.1, fun h1 => ?_⟩
    exact unique_line H hb.1 (hρ1 b hb.1) hr (hρ2 b hb.1) h1
  have hexp := line_expansion H hr.1 _ hB
  have hterm : ∀ b ∈ (finite_pos (a := a) h).toFinset.filter (fun b => ρ b = r),
      projC U (cvec (cval b (incl u) / cval b (incl x) * (cval b w / 2)) b)
        = cvec (cval r u / cval r x / 4 * (⟪b, (r : E)⟫_ℝ * cval b w)) r := by
    intro b hb
    have h1 := proj_on_line hn ((hB b).1 hb).2
    have h2 : ⟪b, (r : E)⟫_ℝ / 2 ≠ 0 := by
      intro h0; rw [h0, zero_smul] at h1; exact H.h1_ne b ((hB b).1 hb).1.1 h1
    have h2' : ((⟪b, (r : E)⟫_ℝ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
    rw [projC_cvec, cval_incl, cval_incl, h1, cval_smul, cval_smul, cvec_smul, mul_div_mul_left _ _ h2']
    congr 1
    push_cast
    ring
  rw [sum_congr rfl hterm, cvec_sum, ← mul_sum]
  congr 1
  have hs : ∑ b ∈ (finite_pos (a := a) h).toFinset.filter (fun b => ρ b = r), (⟪b, (r : E)⟫_ℝ : ℂ) * cval b w
      = 2 * cval r (projC U w) := by
    rw [← cval_proj]
    have h1 : ∀ v : E, ∑ b ∈ (finite_pos (a := a) h).toFinset.filter (fun b => ρ b = r),
        ⟪b, (r : E)⟫_ℝ * ⟪b, v⟫_ℝ = 2 * ⟪(r : E), v⟫_ℝ := by
      intro v
      have h2 := congrArg (fun z => ⟪z, v⟫_ℝ) hexp
      simpa [sum_inner, real_inner_smul_left] using h2
    apply Complex.ext
    · simpa [cval] using h1 w.1
    · simpa [cval] using h1 w.2
  rw [hs]; ring

theorem continuous_incl : Continuous (incl : U × U → E × E) := by
  unfold incl; fun_prop

/-- **Steps (3), (4) of Lemma RESTRICT, clause (a):** a real flat vector of `W'` on `C'` whose flat function is `0` on the wall `j`
projects to a real flat vector of `W` on `C` whose flat function is `0` on the wall `[j]`; the flat function is the restriction. -/
theorem restrict_wall (h : IsRootSystem Φ) (H : RestrictHyp Φ a U Ψ γ π) {m : ℕ} {j : ι} {w : E → E}
    (hw : IsWallFlat Φ a m j w) : IsWallFlat Ψ γ m (π j) fun x : U => proj U (w x) := by
  refine ⟨fun x hx => ?_, fun y hy h0 => ?_⟩
  · have hx' := (H.h4_chamber x).1 hx
    obtain ⟨hd, hf⟩ := hw.1 _ hx'
    have h1 : HasFDerivAt (fun x : U => proj U (w x))
        (U.orthogonalProjectionOnto.comp ((fderiv ℝ w (x : E)).comp U.subtypeL)) x :=
      U.orthogonalProjectionOnto.hasFDerivAt.comp x (HasFDerivAt.comp x hd.hasFDerivAt U.subtypeL.hasFDerivAt)
    refine ⟨h1.differentiableAt, fun u => ?_⟩
    rw [h1.fderiv]
    have hreg : ∀ r ∈ Ψ, cval r ((x, 0) : U × U) ≠ 0 := by
      intro r hr h2
      have h3 : ⟪r, x⟫_ℝ = 0 := congrArg Complex.re h2
      rcases pos_or_neg H.rootSystem H.h4_simple hr with hp | hp
      · exact (inner_pos_of_pos H.rootSystem hp hx).ne' h3
      · have := inner_pos_of_pos H.rootSystem hp hx
        rw [inner_neg_left, h3] at this; simp at this
    have h2 := restrict_omega h H m hreg (u, 0) (w x, 0)
    have h3 : (incl ((x, 0) : U × U)) = ((x : E), (0 : E)) := by simp [incl]
    have h4 : (incl ((u, 0) : U × U)) = ((u : E), (0 : E)) := by simp [incl]
    rw [h3, h4, ← hf u] at h2
    have h5 : projC U ((w x, 0) : E × E) = (proj U (w x), 0) := by simp [projC_apply, proj]
    rw [h5] at h2
    rw [← h2]
    simp [projC_apply, proj]
  · have hy' : (y : E) ∈ closure (chamber a) :=
      map_mem_closure continuous_subtype_val hy fun x hx => (H.h4_chamber x).1 hx
    obtain ⟨t, _, ht⟩ := H.h4_ray j
    have h1 : ⟪a j, (y : E)⟫_ℝ = 0 := by rw [← inner_proj, ht, real_inner_smul_left, h0, mul_zero]
    have h2 := hw.2 _ hy' h1
    have h3 : Filter.Tendsto (fun x : U => (x : E)) (𝓝[chamber γ] y) (𝓝[chamber a] (y : E)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_subtype_val.tendsto y).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun x hx => (H.h4_chamber x).1 hx⟩
    refine (h2.comp h3).congr fun x => ?_
    simp only [Function.comp_apply]
    rw [real_inner_comm, ← inner_proj, real_inner_comm]

end E

end FOLDU
