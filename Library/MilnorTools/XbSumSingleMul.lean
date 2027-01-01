/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FixStcMap
public import Library.MilnorTools.DvdDetOfComb

@[expose] public section

/-!
# A group of orthogonal matrices and its reflections: change of notation

HAND PROOF. Let `ρ` be a faithful representation of a finite group `G` by orthogonal real matrices,
and let `W` be the group of the isometries `ρ(g)`. The file compares two descriptions of the
reflections. In the first a reflection of `G` has a root `a` with `ρ(s) x = x - (a, x) a`. In the
second a reflection of `W` has a unit normal vector `b` with `s(x) = x - 2 (b, x) b`. Apply both to
the unit vectors: `2 b_i b_j = a_i a_j` for all `i, j` (`xb_root`). So the two forms of a term `(a,
u)(a, w) a / (a, x)` agree (`xb_term`), and the map from the reflections of `G` to those of `W` is a
bijection (`xb_phi_inj`, `xb_phi_surj`, `xb_card`).

Other statements: a polynomial that vanishes at all points off the mirrors is `0`, since its product
with the root forms vanishes everywhere (`xb_zero_of_off`). The product of the simple reflections is
a Coxeter element (`xb_cox`). `xb_inv`: let `F = ∑ α_j(p) ∇p_j`, where the `p_j` are the basic
invariants. This field satisfies `F(w x) = w F(x)`, and `w` is orthogonal, so the polynomial `(x,
F(x))` is invariant under `ρ`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

namespace FLATMAP

namespace X2

variable {n : ℕ}

theorem xb_normal {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (h : IsRefl g) : ∃ b : NCL.EV n, IsReflIn b g ∧ ‖b‖ = 1 := by
  obtain ⟨b, hb⟩ := h
  have hb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb.1
  refine ⟨(‖b‖)⁻¹ • b, ⟨smul_ne_zero (inv_ne_zero hb0) hb.1, fun x => ?_⟩, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0]⟩
  have hbb : ⟪b, b⟫ ≠ 0 := inner_self_ne_zero.mpr hb.1
  rw [hb.2, inner_smul_left, inner_smul_left, inner_smul_right, smul_smul]
  congr 2
  simp only [conj_trivial]
  field_simp

/-- the product of the simple reflections of a simple system is a Coxeter element -/
theorem xb_cox {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {α : Basis (Fin n) ℝ (NCL.EV n)} {s : Fin n → W} (h : NCL.Sys W α s) :
    ∃ c : W, IsCoxeterElt W c := by
  have hn : finrank ℝ (NCL.EV n) = n := finrank_euclideanSpace_fin
  refine ⟨(List.ofFn s).prod, ?_⟩
  unfold IsCoxeterElt
  rw [hn]
  exact ⟨α, s, h.unit, h.refl, h.gram, h.gen, rfl⟩

end X2

end FLATMAP

end

noncomputable section

open MvPolynomial Matrix

open scoped RealInnerProductSpace

namespace N3LAST

namespace FEX

section

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- A polynomial that vanishes at all points on no mirror is `0`. -/
theorem xb_zero_of_off {q : Po n} (h : ∀ x : Fin n → ℂ, (∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0) → eval x q = 0) : q = 0 := by
  have h1 : q * (∏ s ∈ refs ρ, rtP (rt ρ s)) = 0 := by
    apply poly_ext
    intro y
    rw [map_mul, map_zero, mul_eq_zero]
    by_cases hy : eval y (∏ s ∈ refs ρ, rtP (rt ρ s)) = 0
    · exact Or.inr hy
    · exact Or.inl (h y (mir_eval.1 hy))
  exact (mul_eq_zero.1 h1).resolve_right mir_ne

theorem xb_sum_single_mul (f : Fin n → ℂ) (j : Fin n) : ∑ k, (Pi.single j 1 : Fin n → ℂ) k * f k = f j := by
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, one_mul]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem xb_cdot_basis (a : Fin n → ℝ) (j : Fin n) : cdot a (Pi.single j 1 : Fin n → ℂ) = (a j : ℂ) := by
  simp only [cdot]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype G] in
theorem xb_mat (ho : Orth ρ) (g : G) : NCL.mat (N3ORTH.isoH ho g) = ρ g :=
  NCL.mext fun x => by rw [NCL.mat_ofLp]; exact N3ORTH.isoH_ap ho g x

omit [Fintype G] in
theorem xb_cmat (ho : Orth ρ) (g : G) : NCL.cmat (N3ORTH.isoH ho g) = cm (ρ g) := by
  show (NCL.mat (N3ORTH.isoH ho g)).map (algebraMap ℝ ℂ) = (ρ g).map (algebraMap ℝ ℂ)
  rw [xb_mat]

theorem xb_dot_single (a : Fin n → ℝ) (j : Fin n) : a ⬝ᵥ (Pi.single j 1 : Fin n → ℝ) = a j := by
  rw [dotProduct, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro b _ hb; rw [Pi.single_eq_of_ne hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype G] in
theorem xb_isRefl (ho : Orth ρ) {s : G} {a : Fin n → ℝ} (h : IsRefl (ρ s) a) :
    NCCount.IsReflIn (WithLp.toLp 2 a : NCL.EV n) (N3ORTH.isoH ho s) := by
  have h2 : ⟪(WithLp.toLp 2 a : NCL.EV n), WithLp.toLp 2 a⟫ = 2 := by rw [NCL.inner_dot]; exact h.1
  refine ⟨fun h0 => ?_, fun x => WithLp.ofLp_injective 2 ?_⟩
  · rw [h0, inner_zero_left] at h2; norm_num at h2
  · rw [N3ORTH.isoH_ap, refl_apply h, h2, NCL.inner_dot, mul_div_cancel_left₀ _ two_ne_zero]; rfl

omit [Fintype G] in
theorem xb_unit (ho : Orth ρ) {g : G} {b : NCL.EV n} (hb : NCCount.IsReflIn b (N3ORTH.isoH ho g)) (hb1 : ‖b‖ = 1) :
    ∃ a, IsRefl (ρ g) a := by
  have h2 : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb1]; norm_num
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hbb : b.ofLp ⬝ᵥ b.ofLp = 1 := by rw [← NCL.inner_dot]; exact h2
  refine ⟨Real.sqrt 2 • b.ofLp, ?_, NCL.mext fun x => funext fun i => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hbb, mul_one, hs]
  · have h1 : (ρ g *ᵥ x.ofLp) i = x.ofLp i - 2 * (b.ofLp ⬝ᵥ x.ofLp) * b.ofLp i := by
      rw [← N3ORTH.isoH_ap ho g x, hb.2 x, h2, NCL.inner_dot, div_one]; rfl
    have h3 : ((1 - Matrix.vecMulVec (Real.sqrt 2 • b.ofLp) (Real.sqrt 2 • b.ofLp)) *ᵥ x.ofLp) i =
        x.ofLp i - (Real.sqrt 2 * (b.ofLp ⬝ᵥ x.ofLp)) * (Real.sqrt 2 * b.ofLp i) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, vmv, smul_dotProduct, smul_eq_mul]; rfl
    rw [h1, h3]
    linear_combination ((b.ofLp ⬝ᵥ x.ofLp) * b.ofLp i) * hs

omit [Fintype G] in
theorem xb_root (ho : Orth ρ) {s : G} {a : Fin n → ℝ} (h : IsRefl (ρ s) a) {b : NCL.EV n}
    (hb : NCCount.IsReflIn b (N3ORTH.isoH ho s)) (hb1 : ‖b‖ = 1) (i j : Fin n) : 2 * b.ofLp i * b.ofLp j = a i * a j := by
  have h2 : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb1]; norm_num
  have h1 : (N3ORTH.isoH ho s (WithLp.toLp 2 (Pi.single j 1))).ofLp i = (Pi.single j 1 : Fin n → ℝ) i - 2 * b.ofLp j * b.ofLp i := by
    rw [hb.2, h2, NCL.inner_dot, div_one]
    show (Pi.single j 1 : Fin n → ℝ) i - (2 * (b.ofLp ⬝ᵥ (Pi.single j 1 : Fin n → ℝ))) * b.ofLp i = _
    rw [xb_dot_single]
  have h3 : (N3ORTH.isoH ho s (WithLp.toLp 2 (Pi.single j 1))).ofLp i = (Pi.single j 1 : Fin n → ℝ) i - a j * a i := by
    rw [N3ORTH.isoH_ap, refl_apply h]
    show (Pi.single j 1 : Fin n → ℝ) i - (a ⬝ᵥ (Pi.single j 1 : Fin n → ℝ)) * a i = _
    rw [xb_dot_single]
  linear_combination (-1 : ℝ) * (h1.symm.trans h3)

theorem xb_k1 {a b : Fin n → ℝ} (hK : ∀ i j, 2 * b i * b j = a i * a j) (u : Fin n → ℂ) (t : Fin n) :
    cdot a u * (a t : ℂ) = 2 * (NCL.cr b ⬝ᵥ u) * (b t : ℂ) := by
  have eL : cdot a u * (a t : ℂ) = ∑ i, (a i : ℂ) * u i * (a t : ℂ) := by
    simp only [cdot]; rw [Finset.sum_mul]
  have eR : 2 * (NCL.cr b ⬝ᵥ u) * (b t : ℂ) = ∑ i, 2 * ((b i : ℂ) * u i) * (b t : ℂ) := by
    rw [dotProduct, Finset.mul_sum, Finset.sum_mul]; rfl
  rw [eL, eR]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (2 : ℂ) * (b i : ℂ) * (b t : ℂ) = (a i : ℂ) * (a t : ℂ) := by exact_mod_cast hK i t
  linear_combination (-(u i)) * h

theorem xb_k2 {a b : Fin n → ℝ} (hK : ∀ i j, 2 * b i * b j = a i * a j) (v x : Fin n → ℂ) :
    cdot a v * cdot a x = 2 * (NCL.cr b ⬝ᵥ v) * (NCL.cr b ⬝ᵥ x) := by
  have eL : cdot a v * (∑ t, (a t : ℂ) * x t) = ∑ t, cdot a v * (a t : ℂ) * x t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  have eR : 2 * (NCL.cr b ⬝ᵥ v) * (∑ t, (b t : ℂ) * x t) = ∑ t, 2 * (NCL.cr b ⬝ᵥ v) * (b t : ℂ) * x t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  show cdot a v * (∑ t, (a t : ℂ) * x t) = 2 * (NCL.cr b ⬝ᵥ v) * (∑ t, (b t : ℂ) * x t)
  rw [eL, eR]
  exact Finset.sum_congr rfl fun t _ => by rw [xb_k1 hK v t]

/-- the two forms of one term of the product `⋆` agree -/
theorem xb_term {a b : Fin n → ℝ} (hK : ∀ i j, 2 * b i * b j = a i * a j) {x : Fin n → ℂ} (hA : cdot a x ≠ 0) (u w : Fin n → ℂ) (t : Fin n) :
    cdot a u / cdot a x * (cdot a w * (a t : ℂ)) =
      2 * (NCL.cr b ⬝ᵥ u) / (NCL.cr b ⬝ᵥ x) * ((NCL.cr b ⬝ᵥ w) * ((b t : ℝ) : ℂ)) := by
  have e1 := xb_k1 hK u t
  have e2 := xb_k2 hK w x
  have e3 := xb_k2 hK x x
  have hB : NCL.cr b ⬝ᵥ x ≠ 0 := fun h0 => by
    have h4 : cdot a x * cdot a x = 0 := by rw [e3, h0]; ring
    exact hA (mul_self_eq_zero.mp h4)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hA hB]
  refine mul_right_cancel₀ hA ?_
  linear_combination (cdot a w * cdot a x * (NCL.cr b ⬝ᵥ x)) * e1 + (2 * (NCL.cr b ⬝ᵥ u) * (b t : ℂ) * (NCL.cr b ⬝ᵥ x)) * e2 -
    (2 * (NCL.cr b ⬝ᵥ u) * (NCL.cr b ⬝ᵥ w) * (b t : ℂ)) * e3

/-- the reflection of `W` of a reflection `s` of `ρ` -/
def xb_phi (ho : Orth ρ) {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} (m1 : ∀ g : G, N3ORTH.isoH ho g ∈ W) (s : G) (hs : s ∈ refs ρ) :
    FLATMAP.Refl W :=
  ⟨N3ORTH.isoH ho s, m1 s, Exists.intro (WithLp.toLp 2 (rt ρ s)) (xb_isRefl ho (rt_spec hs))⟩

theorem xb_phi_inj (ho : Orth ρ) (hf : Function.Injective ρ) {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)}
    (m1 : ∀ g : G, N3ORTH.isoH ho g ∈ W) {s₁ s₂ : G} (h₁ : s₁ ∈ refs ρ) (h₂ : s₂ ∈ refs ρ)
    (h : xb_phi ho m1 s₁ h₁ = xb_phi ho m1 s₂ h₂) : s₁ = s₂ :=
  N3ORTH.isoH_inj ho hf (congrArg Subtype.val h)

theorem xb_phi_surj (ho : Orth ρ) {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} (m1 : ∀ g : G, N3ORTH.isoH ho g ∈ W)
    (m2 : ∀ w ∈ W, ∃ g : G, N3ORTH.isoH ho g = w) {β : FLATMAP.Refl W → NCL.EV n} (hβ : ∀ s, NCCount.IsReflIn (β s) s.1)
    (hβ1 : ∀ s, ‖β s‖ = 1) (s' : FLATMAP.Refl W) : ∃ s, ∃ hs : s ∈ refs ρ, xb_phi ho m1 s hs = s' := by
  obtain ⟨g, hg⟩ := m2 s'.1 s'.2.1
  have hb : NCCount.IsReflIn (β s') (N3ORTH.isoH ho g) := by rw [hg]; exact hβ s'
  exact ⟨g, mem_refs.2 (xb_unit ho hb (hβ1 s')), Subtype.ext hg⟩

theorem xb_card (ho : Orth ρ) (hf : Function.Injective ρ) {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype (FLATMAP.Refl W)]
    (m1 : ∀ g : G, N3ORTH.isoH ho g ∈ W) (m2 : ∀ w ∈ W, ∃ g : G, N3ORTH.isoH ho g = w) {β : FLATMAP.Refl W → NCL.EV n}
    (hβ : ∀ s, NCCount.IsReflIn (β s) s.1) (hβ1 : ∀ s, ‖β s‖ = 1) : (refs ρ).card = Fintype.card (FLATMAP.Refl W) := by
  rw [← Finset.card_univ]
  exact Finset.card_bij (fun s hs => xb_phi ho m1 s hs) (fun _ _ => Finset.mem_univ _)
    (fun s₁ h₁ s₂ h₂ h => xb_phi_inj ho hf m1 h₁ h₂ h) (fun s' _ => xb_phi_surj ho m1 m2 hβ hβ1 s')

omit [Fintype G] in
/-- `x·g` is invariant for `ρ`, for the field `g = FF D α` of a data `D` of the group `W ⊇ range (isoH ρ)` -/
theorem xb_inv (ho : Orth ρ) {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (FLATMAP.Refl W)]
    (m1 : ∀ g : G, N3ORTH.isoH ho g ∈ W) (D : NCL.Dat (Fin n) W) (hρ : D.ρ = NCL.matH W) (α : Fin n → MvPolynomial (Fin n) ℂ) :
    InvPoly ρ (∑ t, X t * FLATMAP.FF D α t) := fun g => poly_ext fun x => by
  rw [pact_eq, eval_lsub]
  obtain ⟨w, hw⟩ : ∃ w : W, w.1 = N3ORTH.isoH ho g⁻¹ := ⟨⟨_, m1 g⁻¹⟩, rfl⟩
  have e0 : cm (ρ g⁻¹) = NCL.cmat w.1 := by rw [hw, xb_cmat]
  have e1 : ∀ s, eval (NCL.cmat w.1 *ᵥ x) (FLATMAP.FF D α s) = (NCL.cmat w.1 *ᵥ fun r => eval x (FLATMAP.FF D α r)) s := fun s => by
    have h := FLATMAP.FF_act D α w x s
    rw [FLATMAP.act_eq D hρ, FLATMAP.R_eq D hρ] at h
    exact h
  have e2 : ∀ y : Fin n → ℂ, eval y (∑ t, X t * FLATMAP.FF D α t) = y ⬝ᵥ fun t => eval y (FLATMAP.FF D α t) := fun y => by
    rw [map_sum, dotProduct]; exact Finset.sum_congr rfl fun t _ => by rw [map_mul, eval_X]
  rw [e0, e2, e2, funext e1]
  exact NCL.cmat_dot w x _

end

end FEX

end N3LAST

end
