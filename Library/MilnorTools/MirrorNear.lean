/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SecConvex
public import Library.MilnorTools.DenseRr
public import Library.MilnorTools.ZeroIff
public import Library.MilnorTools.RegIff
public import Library.MilnorTools.DomProd

@[expose] public section

/-!
# Extension of the chart function over the mirrors

HAND PROOF. `V` is a complex vector space with mirrors `α_j = 0`, `Φ` a homeomorphism of `V` onto the space of a fan with rays `r_i` and coordinates `c_i`, and `h` a function at the regular points that is, on each of finitely many closed pieces, a branch of a holomorphic class minus an affine function (`Dat`).
(1) The translation `u ↦ Φ⁻¹(Φ(u) + s r_i)`, for `s > -c_i`, changes only the coordinate `c_i` and keeps it positive. So it keeps the mirrors through a point, and it has an inverse of the same form (`trc`, `Sh_D`). On each piece it is holomorphic in the flat coordinates; so it is holomorphic at the regular points (`Sh_an`), and by continuity on the whole domain (`Sh_hol`).
(2) `k_loc`: near a regular point, the difference `k(u) = h(u + s r_i) - h(u)` is one difference of two branches of the class and a constant.
(3) `k_bdd`: near a point on exactly one mirror, `k` is bounded. The translation maps the mirror to itself with an invertible derivative, so it changes the linear form of the mirror by a factor that is not `0` (`kap`). So the branches of the class at the translated point are branches with bounded sectors at the first point, and the theorem `WINB.unitProof_BND` gives the bound.
(4) `unitProof_TREXT`: a continuous function that is holomorphic off the mirrors and bounded near the points on exactly one mirror extends continuously over all the mirrors (`HART.ext`). So `k` extends to a continuous function of `(p, s)`.
(5) `unitProof_HEXT`: with the estimate `|h(l p) - l h(p)| ≤ C l^a`, `a > 0`, and with (4), the extension theorem for a fan (`STAIR.Dat.ext`) gives a continuous extension of `h` to each set `{c_i ≤ η}`, `η < δ`. The regular points are dense, so these extensions agree, and they give a continuous function on `{c_i < δ}`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


namespace TREXTP

open Topology Filter Set

open EXTENDM (Rr)

section Def

variable {V M' E' J I K : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup M'] [NormedSpace ℝ M'] [Fintype I]

/-- **THE DATA NEAR THE VERTEX, WITH FINITELY MANY PIECES.** `V` = the space of the smaller groups with the mirrors `α_j = 0`, `Φ` = their period map onto the fan space `M'` (rays `r`, coordinates `c`), `h` = the ONE function of the plan, `S` = the class (`S u g`: `g` is a branch at `u`), `δ` = the size of the region, `Pc A` = the points that belong to the facet `A`, `F A` = the flat coordinates of `A`, `T A` = the function `t_A`:
(dat) the fan; (mir) the mirrors through a point depend only on its cone; (an) the class is holomorphic; (cl, cov) the pieces are closed and cover; (aff) a translation inside the cone along a ray keeps the pieces, and `F A`, `T A` are affine along the rays on `Pc A`; (cont) `h` is continuous at the small regular points;
(chart) at a small regular `u₀`, for EACH `A` to which `Φ(u₀)` belongs, `F A ∘ Φ` is, on the points near `u₀` that belong to `A`, a holomorphic chart; (germ) and there `h = g - T A ∘ Φ` for a germ `g` of the class; (win) the class has bounded branches on sectors near each small point on exactly one mirror. -/
structure Dat (α : J → V →L[ℂ] ℂ) (Φ : V ≃ₜ M') (r : I → M') (c : M' → I → ℝ) (Pc : K → Set M') (F : K → M' → E') (T : K → M' → ℂ) (S : V → (V → ℂ) → Prop) (h : V → ℂ) (δ : ℝ) : Prop where
  dat : STAIR.Dat r c univ {p | Φ.symm p ∈ Rr α}
  mir : ∀ p p', (∀ i, c p i = 0 ↔ c p' i = 0) → ∀ j, α j (Φ.symm p) = 0 ↔ α j (Φ.symm p') = 0
  an : ∀ u g, S u g → AnalyticAt ℂ g u
  cl : ∀ A, IsClosed (Pc A)
  cov : ∀ p, ∃ A, p ∈ Pc A
  aff : ∀ A, ∀ p ∈ Pc A, ∀ i (s : ℝ), 0 < c p i → -c p i < s → p + s • r i ∈ Pc A ∧ F A (p + s • r i) = F A p + s • F A (r i) ∧ T A (p + s • r i) = T A p + s • T A (r i)
  cont : ∀ u₀ ∈ Rr α, (∀ i, c (Φ u₀) i < δ) → ContinuousAt h u₀
  chart : ∀ u₀ ∈ Rr α, (∀ i, c (Φ u₀) i < δ) → ∀ A, Φ u₀ ∈ Pc A → ∃ w : V → E', AnalyticAt ℂ w u₀ ∧ (fderiv ℂ w u₀).IsInvertible ∧ ∀ᶠ u in 𝓝 u₀, Φ u ∈ Pc A → F A (Φ u) = w u
  germ : ∀ u₀ ∈ Rr α, (∀ i, c (Φ u₀) i < δ) → ∀ A, Φ u₀ ∈ Pc A → ∃ g, S u₀ g ∧ ∀ᶠ u in 𝓝 u₀, Φ u ∈ Pc A → h u = g u - T A (Φ u)
  win : ∀ u₁ j, HART.One α u₁ j → (∀ i, c (Φ u₁) i < δ) → WINB.Wnd S (fun u => α j u) u₁

end Def

/-- **(E), the translations extend.** The difference `h(Φ⁻¹(p + s r_i)) - h(Φ⁻¹ p)` extends from the regular `p` to a continuous function of `(p, s)` over all mirrors, on the small points with `c_i(p) > 0`, `c_i(p) + s > 0`. -/
def UNIT_TREXT : Prop :=
  ∀ (V M' E' J I K : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup M'] [NormedSpace ℝ M'] [FiniteDimensional ℝ M'] [Finite J] [Finite K] [Fintype I] (α : J → V →L[ℂ] ℂ) (Φ : V ≃ₜ M') (r : I → M') (c : M' → I → ℝ) (Pc : K → Set M') (F : K → M' → E') (T : K → M' → ℂ)
    (S : V → (V → ℂ) → Prop) (h : V → ℂ) (δ : ℝ), (∀ j, α j ≠ 0) → Dat α Φ r c Pc F T S h δ → ∀ i,
      ∃ Dl : M' × ℝ → ℂ, ContinuousOn Dl {q | (∀ k, c q.1 k < δ) ∧ 0 < c q.1 i ∧ -c q.1 i < q.2 ∧ c q.1 i + q.2 < δ} ∧
        ∀ p s, (∀ k, c p k < δ) → 0 < c p i → -c p i < s → c p i + s < δ → Φ.symm p ∈ Rr α → h (Φ.symm (p + s • r i)) - h (Φ.symm p) = Dl (p, s)

/-- **THE EXTENSION OF THE CHART OVER THE MIRRORS**: with the estimate (Sc) `|h(lam p) - lam h(p)| ≤ C lam^al` the function `h` extends continuously from the small regular points to all small points, `0` included. -/
def UNIT_HEXT : Prop :=
  ∀ (V M' E' J I K : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup M'] [NormedSpace ℝ M'] [FiniteDimensional ℝ M'] [Finite J] [Finite K] [Fintype I] (α : J → V →L[ℂ] ℂ) (Φ : V ≃ₜ M') (r : I → M') (c : M' → I → ℝ) (Pc : K → Set M') (F : K → M' → E') (T : K → M' → ℂ)
    (S : V → (V → ℂ) → Prop) (h : V → ℂ) (δ : ℝ), (∀ j, α j ≠ 0) → 0 < δ → Dat α Φ r c Pc F T S h δ → (∀ p (l : ℝ), 0 ≤ l → c (l • p) = fun i => l * c p i) →
      ∀ C al : ℝ, 0 < al → (∀ p, (∀ k, c p k < δ) → Φ.symm p ∈ Rr α → ∀ l : ℝ, 0 < l → l ≤ 1 → ‖h (Φ.symm (l • p)) - l * h (Φ.symm p)‖ ≤ C * l ^ al) →
      ∃ H : V → ℂ, ContinuousOn H {u | ∀ k, c (Φ u) k < δ} ∧ ∀ u ∈ Rr α, (∀ k, c (Φ u) k < δ) → H u = h u

end TREXTP

namespace TREXTP

open Topology Filter Set

open EXTENDM (Rr Rr_open)

section Pf

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- division by a linear form, with a quotient that is continuous at one point -/
theorem kap {t : V →L[ℂ] ℂ} (ht : t ≠ 0) {u₁ : V} (h1 : t u₁ = 0) {G : V → ℂ} {G' : V →L[ℂ] ℂ} (hG : HasStrictFDerivAt G G' u₁) (h0 : ∀ᶠ u in 𝓝 u₁, t u = 0 → G u = 0) (hn : G' ≠ 0) :
    ∃ κ : V → ℂ, ContinuousAt κ u₁ ∧ κ u₁ ≠ 0 ∧ ∀ᶠ u in 𝓝 u₁, G u = κ u * t u := by
  classical
  obtain ⟨d0, hd0⟩ : ∃ d, t d ≠ 0 := by
    by_contra h; push Not at h; exact ht (ContinuousLinearMap.ext h)
  obtain ⟨d, hd⟩ : ∃ d, t d = 1 := ⟨(t d0)⁻¹ • d0, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hd0]⟩
  have hk : ∀ v, t v = 0 → G' v = 0 := fun v hv => by
    have h2 : HasDerivAt (fun s : ℂ => G (u₁ + s • v)) (G' v) 0 := by
      have h3 : HasDerivAt (fun s : ℂ => u₁ + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add u₁
      have h4 : HasFDerivAt G G' ((fun s : ℂ => u₁ + s • v) 0) := by simpa using hG.hasFDerivAt
      exact h4.comp_hasDerivAt 0 h3
    have h5 : (fun s : ℂ => G (u₁ + s • v)) =ᶠ[𝓝 0] fun _ => 0 := by
      have hc : Tendsto (fun s : ℂ => u₁ + s • v) (𝓝 0) (𝓝 u₁) := by
        have : Continuous fun s : ℂ => u₁ + s • v := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hc.eventually h0] with s hs using hs (by rw [map_add, map_smul, h1, hv]; simp)
    exact h2.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq h5)
  have hv : ∀ v, G' v = t v * G' d := fun v => by
    have := hk (v - t v • d) (by rw [map_sub, map_smul, hd]; simp)
    rw [map_sub, map_smul, sub_eq_zero] at this
    exact this
  have hdn : G' d ≠ 0 := fun h => hn (ContinuousLinearMap.ext fun v => by rw [hv, h, mul_zero]; rfl)
  refine ⟨fun u => if t u = 0 then G' d else G u / t u, ?_, by simp only [h1, if_true]; exact hdn, ?_⟩
  · have e1 : (fun u : V => if t u = 0 then G' d else G u / t u) u₁ = G' d := by simp [h1]
    unfold ContinuousAt
    rw [e1, Metric.tendsto_nhds]
    intro ε hε
    have hd1 : 0 < ‖d‖ + 1 := by positivity
    have h2 := hG.isLittleO.def (c := ε / (2 * (‖d‖ + 1))) (by positivity)
    have hc : Tendsto (fun u : V => (u, u - t u • d)) (𝓝 u₁) (𝓝 (u₁, u₁)) := by
      have : Continuous fun u : V => (u, u - t u • d) := by fun_prop
      simpa [h1] using this.tendsto u₁
    have hc2 : Tendsto (fun u : V => u - t u • d) (𝓝 u₁) (𝓝 u₁) := by
      have : Continuous fun u : V => u - t u • d := by fun_prop
      simpa [h1] using this.tendsto u₁
    filter_upwards [hc.eventually h2, hc2.eventually h0] with u k1 k2
    have k3 : G (u - t u • d) = 0 := k2 (by rw [map_sub, map_smul, hd]; simp)
    simp only [k3, sub_zero, sub_sub_cancel, map_smul, smul_eq_mul, norm_smul] at k1
    by_cases hu : t u = 0
    · simp [hu, hε]
    · rw [if_neg hu, dist_eq_norm]
      have hp : 0 < ‖t u‖ := norm_pos_iff.2 hu
      have k4 : G u / t u - G' d = (G u - t u * G' d) / t u := by field_simp
      rw [k4, norm_div, div_lt_iff₀ hp]
      refine lt_of_le_of_lt k1 ?_
      have k5 : ε / (2 * (‖d‖ + 1)) * (‖t u‖ * ‖d‖) = ε * ‖t u‖ * (‖d‖ / (2 * (‖d‖ + 1))) := by field_simp
      rw [k5]
      have k6 : ‖d‖ / (2 * (‖d‖ + 1)) < 1 := by rw [div_lt_one (by positivity)]; have := norm_nonneg d; linarith
      nlinarith [mul_pos hε hp]
  · filter_upwards [h0] with u hu
    by_cases h : t u = 0
    · rw [if_pos h, h, mul_zero, hu h]
    · rw [if_neg h, div_mul_cancel₀ _ h]

/-- windows stay when constants are added -/
theorem wnd_const {S S' : V → (V → ℂ) → Prop} {t : V → ℂ} {u₁ : V} (h : WINB.Wnd S t u₁) (h' : ∀ u g, S' u g → ∃ (F : V → ℂ) (b : ℂ), S u F ∧ g = fun u' => F u' + b) : WINB.Wnd S' t u₁ := fun a a0 a1 c hc => by
  obtain ⟨N, hN, h2⟩ := h a a0 a1 c hc
  refine ⟨N, hN, fun u₀ hu g hg => ?_⟩
  obtain ⟨F, b, hF, rfl⟩ := h' u₀ g hg
  obtain ⟨G, g1, g2, C, g3⟩ := h2 u₀ hu F hF
  exact ⟨fun u => G u + b, fun u hu => (g1 u hu).add analyticAt_const, g2.add (EventuallyEq.refl _ _), C + ‖b‖, fun u hu => (norm_add_le _ _).trans (add_le_add_left (g3 u hu) _)⟩

end Pf

section Main

variable {V M' E' J I K : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup M'] [NormedSpace ℝ M'] [FiniteDimensional ℝ M'] [Finite J] [Finite K] [Fintype I] {α : J → V →L[ℂ] ℂ} {Φ : V ≃ₜ M'} {r : I → M'} {c : M' → I → ℝ} {Pc : K → Set M'} {F : K → M' → E'} {T : K → M' → ℂ}
    {S : V → (V → ℂ) → Prop} {h : V → ℂ} {δ : ℝ} (H : Dat α Φ r c Pc F T S h δ)

include H

/-- the coordinates after a translation -/
theorem trc {p : M'} {i : I} {s : ℝ} (h0 : 0 < c p i) (h1 : -c p i < s) : (c (p + s • r i) i = c p i + s ∧ ∀ k, k ≠ i → c (p + s • r i) k = c p k) ∧ ∀ k, c p k = 0 ↔ c (p + s • r i) k = 0 := by
  classical
  set t : I → ℝ := fun k => c p k + if k = i then s else 0 with ht
  have e : p + s • r i = STAIR.pt r t := by
    conv_lhs => rw [← H.dat.rep p]
    unfold STAIR.pt
    simp only [ht, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have ti : t i = c p i + s := by simp [ht]
  have tk : ∀ k, k ≠ i → t k = c p k := fun k hk => by simp [ht, hk]
  have e2 : c (p + s • r i) = t := by
    rw [e]
    refine (H.dat.cone p (mem_univ _) t (fun k => ?_) fun k hk => ?_).2
    · by_cases hki : k = i
      · subst hki; rw [ti]; linarith
      · rw [tk k hki]; exact H.dat.nn p k
    · by_cases hki : k = i
      · subst hki; exact absurd hk h0.ne'
      · rw [tk k hki, hk]
  rw [e2]
  refine ⟨⟨ti, tk⟩, fun k => ?_⟩
  by_cases hki : k = i
  · subst hki; rw [ti]; constructor <;> intro h <;> linarith
  · rw [tk k hki]

/-- the translation on the space with the system -/
def Sh (Φ : V ≃ₜ M') (r : I → M') (i : I) (s : ℝ) (u : V) : V := Φ.symm (Φ u + s • r i)

/-- the domain -/
def Dm (Φ : V ≃ₜ M') (c : M' → I → ℝ) (δ : ℝ) (i : I) : Set (ℝ × V) := {q | (∀ k, c (Φ q.2) k < δ) ∧ 0 < c (Φ q.2) i ∧ -c (Φ q.2) i < q.1 ∧ c (Φ q.2) i + q.1 < δ}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ M'] [Finite J] in
theorem Dm_open (i : I) : IsOpen (Dm Φ c δ i) := by
  have hk : ∀ k, Continuous fun q : ℝ × V => c (Φ q.2) k := fun k => (continuous_apply k).comp (H.dat.cont.comp (Φ.continuous.comp continuous_snd))
  have : Dm Φ c δ i = (⋂ k, {q : ℝ × V | c (Φ q.2) k < δ}) ∩ ({q | 0 < c (Φ q.2) i} ∩ ({q | -c (Φ q.2) i < q.1} ∩ {q | c (Φ q.2) i + q.1 < δ})) := by ext q; simp [Dm]
  rw [this]
  exact (isOpen_iInter_of_finite fun k => isOpen_lt (hk k) continuous_const).inter ((isOpen_lt continuous_const (hk i)).inter ((isOpen_lt (hk i).neg continuous_fst).inter (isOpen_lt ((hk i).add continuous_fst) continuous_const)))

omit H [FiniteDimensional ℂ V] [FiniteDimensional ℝ M'] in
theorem Sh_cont (i : I) : Continuous fun q : ℝ × V => Sh Φ r i q.1 q.2 := by
  unfold Sh; exact Φ.symm.continuous.comp ((Φ.continuous.comp continuous_snd).add (continuous_fst.smul continuous_const))

/-- the translated point: small, the inverse translation is allowed, the same zero coordinates -/
theorem Sh_D {i : I} {s : ℝ} {u : V} (hq : (s, u) ∈ Dm Φ c δ i) : (-s, Sh Φ r i s u) ∈ Dm Φ c δ i ∧ Sh Φ r i (-s) (Sh Φ r i s u) = u ∧ (∀ k, c (Φ u) k = 0 ↔ c (Φ (Sh Φ r i s u)) k = 0) ∧ ∀ j, α j u = 0 ↔ α j (Sh Φ r i s u) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  obtain ⟨⟨k1, k2⟩, k3⟩ := trc H h2 h3
  have e : Φ (Sh Φ r i s u) = Φ u + s • r i := Φ.apply_symm_apply _
  refine ⟨⟨fun k => ?_, ?_, ?_, ?_⟩, ?_, fun k => by rw [e]; exact k3 k, fun j => ?_⟩
  · show c (Φ (Sh Φ r i s u)) k < δ
    rw [e]
    by_cases hk : k = i
    · subst hk; rw [k1]; exact h4
    · rw [k2 k hk]; exact h1 k
  · show 0 < c (Φ (Sh Φ r i s u)) i
    rw [e, k1]; have : -c (Φ u) i < s := h3; linarith
  · show -c (Φ (Sh Φ r i s u)) i < -s
    rw [e, k1]; have : 0 < c (Φ u) i := h2; linarith
  · show c (Φ (Sh Φ r i s u)) i + -s < δ
    rw [e, k1]; have := h1 i; change c (Φ u) i < δ at this; linarith
  · unfold Sh; rw [Φ.apply_symm_apply, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero, Φ.symm_apply_apply]
  · have := H.mir (Φ u) (Φ u + s • r i) k3 j
    rwa [Φ.symm_apply_apply] at this

/-- near a point only its own pieces count -/
theorem near_pc (u₀ : V) : ∀ᶠ u in 𝓝 u₀, ∀ A, Φ u ∈ Pc A → Φ u₀ ∈ Pc A := by
  rw [eventually_all]; intro A
  by_cases h0 : Φ u₀ ∈ Pc A
  · exact Eventually.of_forall fun _ _ => h0
  · filter_upwards [Φ.continuous.continuousAt.eventually ((H.cl A).isOpen_compl.mem_nhds h0)] with u hu h1 using absurd h1 hu

/-- the translation is holomorphic at the regular points -/
theorem Sh_an {i : I} {s : ℝ} {u₀ : V} (hq : (s, u₀) ∈ Dm Φ c δ i) (hR : u₀ ∈ Rr α) : AnalyticAt ℂ (Sh Φ r i s) u₀ := by
  have hU : IsOpen {u | (s, u) ∈ Dm Φ c δ i} := (Dm_open H i).preimage (Continuous.prodMk_right s)
  have hc : Continuous (Sh Φ r i s) := (Sh_cont i).comp (Continuous.prodMk_right s)
  obtain ⟨d1, d2, d3, d4⟩ := Sh_D H hq
  have hR' : Sh Φ r i s u₀ ∈ Rr α := fun j h0 => hR j ((d4 j).2 h0)
  have key : ∀ A : {A // Φ u₀ ∈ Pc A}, ∃ G : V → V, AnalyticAt ℂ G u₀ ∧ ∀ᶠ u in 𝓝 u₀, Φ u ∈ Pc A.1 → Sh Φ r i s u = G u := fun ⟨A, hA⟩ => by
    have hA' : Φ (Sh Φ r i s u₀) ∈ Pc A := by
      show Φ (Φ.symm _) ∈ _; rw [Φ.apply_symm_apply]; exact (H.aff A _ hA i s hq.2.1 hq.2.2.1).1
    obtain ⟨w0, a0, -, e0⟩ := H.chart u₀ hR hq.1 A hA
    obtain ⟨w, a1, ⟨f', hf'⟩, e1⟩ := H.chart _ hR' d1.1 A hA'
    haveI : FiniteDimensional ℂ E' := f'.toLinearEquiv.finiteDimensional
    haveI : CompleteSpace E' := FiniteDimensional.complete ℂ E'
    have hs : HasStrictFDerivAt w (f' : V →L[ℂ] E') (Sh Φ r i s u₀) := by rw [hf']; exact a1.hasStrictFDerivAt
    have ev : ∀ᶠ u in 𝓝 u₀, Φ u ∈ Pc A → Sh Φ r i s u = hs.localInverse w f' _ (w0 u + s • F A (r i)) := by
      filter_upwards [(hc.tendsto u₀).eventually hs.eventually_left_inverse, hU.mem_nhds hq, e0, (hc.tendsto u₀).eventually e1] with u k1 k2 k3 k4 hu
      obtain ⟨m1, m2, -⟩ := H.aff A _ hu i s k2.2.1 k2.2.2.1
      have k5 : Φ (Sh Φ r i s u) = Φ u + s • r i := Φ.apply_symm_apply _
      have k6 := k4 (by rw [k5]; exact m1)
      rw [k5, m2, k3 hu] at k6
      rw [k6]; exact k1.symm
    have k3 : w0 u₀ + s • F A (r i) = w (Sh Φ r i s u₀) := by
      have k5 : Φ (Sh Φ r i s u₀) = Φ u₀ + s • r i := Φ.apply_symm_apply _
      rw [← e1.self_of_nhds hA', k5, (H.aff A _ hA i s hq.2.1 hq.2.2.1).2.1, e0.self_of_nhds hA]
    have cdi : AnalyticAt ℂ (hs.localInverse w f' _) (w0 u₀ + s • F A (r i)) := by
      rw [k3]
      have := (a1.contDiffAt (n := ⊤)).to_localInverse hs.hasFDerivAt (by simp)
      exact this.analyticAt
    exact ⟨_, AnalyticAt.comp (f := fun u => w0 u + s • F A (r i)) cdi (a0.add analyticAt_const), ev⟩
  choose G g1 g2 using key
  refine ONEG.unitProof_ONEGERMV V V {A // Φ u₀ ∈ Pc A} u₀ (Sh Φ r i s) G (Eventually.of_forall fun u => hc.continuousAt) g1 ?_
  filter_upwards [near_pc H u₀, eventually_all.2 g2] with u k1 k2
  obtain ⟨A, hA⟩ := H.cov (Φ u)
  exact ⟨⟨A, k1 A hA⟩, k2 ⟨A, k1 A hA⟩ hA⟩

/-- the translation is holomorphic -/
theorem Sh_hol (hα : ∀ j, α j ≠ 0) (i : I) (s : ℝ) : ContDiffOn ℂ 1 (Sh Φ r i s) {u | (s, u) ∈ Dm Φ c δ i} :=
  HART.cd α hα ((Dm_open H i).preimage (Continuous.prodMk_right s)) ((Sh_cont i).comp (Continuous.prodMk_right s)).continuousOn fun u₀ hu => (Sh_an H hu.1 hu.2).contDiffAt.contDiffWithinAt

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ M'] in
theorem h_cont {u : V} (hR : u ∈ Rr α) (hs : ∀ k, c (Φ u) k < δ) : ContinuousAt h u := H.cont u hR hs

/-- the difference near a regular point is ONE difference of two germs of the class and a constant -/
theorem k_loc {i : I} {s : ℝ} {u₀ : V} (hq : (s, u₀) ∈ Dm Φ c δ i) (hR : u₀ ∈ Rr α) :
    ∃ g₁ g₀ b, S (Sh Φ r i s u₀) g₁ ∧ S u₀ g₀ ∧ ∀ᶠ u in 𝓝 u₀, h (Sh Φ r i s u) - h u = g₁ (Sh Φ r i s u) + b - g₀ u := by
  have hU : IsOpen {u | (s, u) ∈ Dm Φ c δ i} := (Dm_open H i).preimage (Continuous.prodMk_right s)
  have hc : Continuous (Sh Φ r i s) := (Sh_cont i).comp (Continuous.prodMk_right s)
  obtain ⟨d1, d2, d3, d4⟩ := Sh_D H hq
  have hR' : Sh Φ r i s u₀ ∈ Rr α := fun j h0 => hR j ((d4 j).2 h0)
  have key : ∀ A : {A // Φ u₀ ∈ Pc A}, ∃ g₁ g₀, S (Sh Φ r i s u₀) g₁ ∧ S u₀ g₀ ∧ ∀ᶠ u in 𝓝 u₀, Φ u ∈ Pc A.1 → h (Sh Φ r i s u) - h u = g₁ (Sh Φ r i s u) + -(s • T A.1 (r i)) - g₀ u := fun ⟨A, hA⟩ => by
    have hA' : Φ (Sh Φ r i s u₀) ∈ Pc A := by
      show Φ (Φ.symm _) ∈ _; rw [Φ.apply_symm_apply]; exact (H.aff A _ hA i s hq.2.1 hq.2.2.1).1
    obtain ⟨g₀, hg₀, e₀⟩ := H.germ u₀ hR hq.1 A hA
    obtain ⟨g₁, hg₁, e₁⟩ := H.germ _ hR' d1.1 A hA'
    refine ⟨g₁, g₀, hg₁, hg₀, ?_⟩
    filter_upwards [e₀, (hc.tendsto u₀).eventually e₁, hU.mem_nhds hq] with u k0 k1 k2 hu
    obtain ⟨m1, -, m3⟩ := H.aff A _ hu i s k2.2.1 k2.2.2.1
    have k5 : Φ (Sh Φ r i s u) = Φ u + s • r i := Φ.apply_symm_apply _
    have k6 := k1 (by rw [k5]; exact m1)
    rw [k0 hu, k6, k5, m3]; ring
  choose g₁ g₀ g1 g2 g3 using key
  have rg : ∀ᶠ u in 𝓝 u₀, u ∈ Rr α := (Rr_open α).mem_nhds hR
  obtain ⟨A, hA⟩ := ONEG.unitProof_ONEGERM V {A // Φ u₀ ∈ Pc A} u₀ (fun u => h (Sh Φ r i s u) - h u) (fun A u => g₁ A (Sh Φ r i s u) + -(s • T A.1 (r i)) - g₀ A u) (by
      filter_upwards [rg, hU.mem_nhds hq] with u k1 k2
      obtain ⟨m1, -, -, m4⟩ := Sh_D H k2
      exact (ContinuousAt.comp (f := Sh Φ r i s) (h_cont H (fun j h0 => k1 j ((m4 j).2 h0)) m1.1) hc.continuousAt).sub (h_cont H k1 k2.1))
    (fun A => ((AnalyticAt.comp (f := Sh Φ r i s) (H.an _ _ (g1 A)) (Sh_an H hq hR)).add analyticAt_const).sub (H.an _ _ (g2 A))) (by
      filter_upwards [near_pc H u₀, eventually_all.2 g3] with u k1 k2
      obtain ⟨A, hA⟩ := H.cov (Φ u)
      exact ⟨⟨A, k1 A hA⟩, k2 ⟨A, k1 A hA⟩ hA⟩)
  exact ⟨g₁ A, g₀ A, _, g1 A, g2 A, hA⟩

theorem mirror_near {u₁ : V} {j : J} (hα : ∀ j, α j ≠ 0) (h1 : HART.One α u₁ j) : ∀ᶠ u in 𝓝 u₁, α j u ≠ 0 → u ∈ Rr α := by
  have : ∀ i, ∀ᶠ u in 𝓝 u₁, α j u ≠ 0 → α i u ≠ 0 := fun i => by
    by_cases hi : α i u₁ = 0
    · obtain ⟨a, ha⟩ := h1.2 i hi
      have a0 : a ≠ 0 := fun h => hα i (by rw [ha, h]; ext v; simp)
      exact Eventually.of_forall fun u hu => by rw [ha]; exact mul_ne_zero a0 hu
    · filter_upwards [(α i).continuous.continuousAt.eventually_ne hi] with u hu _ using hu
  filter_upwards [eventually_all.2 this] with u hu hj i using hu i hj

/-- the bound near a point on exactly one mirror -/
theorem k_bdd (hα : ∀ j, α j ≠ 0) {i : I} {s : ℝ} {u₁ : V} (hq : (s, u₁) ∈ Dm Φ c δ i) {j : J} (h1 : HART.One α u₁ j) : ∃ C : ℝ, ∀ᶠ u in 𝓝 u₁, u ∈ Rr α → ‖h (Sh Φ r i s u) - h u‖ ≤ C := by
  have hUs : ∀ s, IsOpen {u | (s, u) ∈ Dm Φ c δ i} := fun s => (Dm_open H i).preimage (Continuous.prodMk_right s)
  obtain ⟨d1, d2, d3, d4⟩ := Sh_D H hq
  have hol : ∀ s u, (s, u) ∈ Dm Φ c δ i → AnalyticAt ℂ (Sh Φ r i s) u := fun s u hu => CLSOL.AN.analyticAt_fd ((Sh_hol H hα i s).differentiableOn one_ne_zero) ((hUs s).mem_nhds hu)
  have a1 := hol s u₁ hq
  have a2 := hol (-s) _ d1
  have one' : HART.One α (Sh Φ r i s u₁) j := ⟨(d4 j).1 h1.1, fun k hk => h1.2 k ((d4 k).2 hk)⟩
  have hG : HasStrictFDerivAt (fun u => α j (Sh Φ r i s u)) ((α j).comp (fderiv ℂ (Sh Φ r i s) u₁)) u₁ := HasStrictFDerivAt.comp u₁ (α j).hasStrictFDerivAt a1.hasStrictFDerivAt
  have hn : (α j).comp (fderiv ℂ (Sh Φ r i s) u₁) ≠ 0 := fun h0 => by
    have e1 : Sh Φ r i s (Sh Φ r i (-s) (Sh Φ r i s u₁)) = Sh Φ r i s u₁ := by rw [d2]
    have c1 : HasFDerivAt (fun x => Sh Φ r i s (Sh Φ r i (-s) x)) ((fderiv ℂ (Sh Φ r i s) u₁).comp (fderiv ℂ (Sh Φ r i (-s)) (Sh Φ r i s u₁))) (Sh Φ r i s u₁) := by
      have q1 : HasFDerivAt (Sh Φ r i s) (fderiv ℂ (Sh Φ r i s) u₁) (Sh Φ r i (-s) (Sh Φ r i s u₁)) := by rw [d2]; exact a1.differentiableAt.hasFDerivAt
      have q2 : HasFDerivAt (Sh Φ r i (-s)) (fderiv ℂ (Sh Φ r i (-s)) (Sh Φ r i s u₁)) (Sh Φ r i s u₁) := a2.differentiableAt.hasFDerivAt
      exact HasFDerivAt.comp (Sh Φ r i s u₁) q1 q2
    have c2 : (fun x => Sh Φ r i s (Sh Φ r i (-s) x)) =ᶠ[𝓝 (Sh Φ r i s u₁)] id := by
      filter_upwards [(hUs (-s)).mem_nhds d1] with x hx
      have := (Sh_D H hx).2.1
      rwa [neg_neg] at this
    have c3 := c1.unique ((hasFDerivAt_id (𝕜 := ℂ) (Sh Φ r i s u₁)).congr_of_eventuallyEq c2)
    refine hα j (ContinuousLinearMap.ext fun v => ?_)
    have c4 : v = fderiv ℂ (Sh Φ r i s) u₁ (fderiv ℂ (Sh Φ r i (-s)) (Sh Φ r i s u₁) v) := by
      have := congrArg (fun L : V →L[ℂ] V => L v) c3; exact this.symm
    have c5 := congrArg (fun L : V →L[ℂ] ℂ => L (fderiv ℂ (Sh Φ r i (-s)) (Sh Φ r i s u₁) v)) h0
    rw [c4]; exact c5
  obtain ⟨κ, k1, k2, k3⟩ := kap (hα j) h1.1 hG (by filter_upwards [(hUs s).mem_nhds hq] with u hu h0 using ((Sh_D H hu).2.2.2 j).1 h0) hn
  let S₀ : V → (V → ℂ) → Prop := fun u g => ∃ F, S (Sh Φ r i s u) F ∧ g = fun u' => F (Sh Φ r i s u')
  let S₁ : V → (V → ℂ) → Prop := fun u g => ∃ F b, S (Sh Φ r i s u) F ∧ g = fun u' => F (Sh Φ r i s u') + b
  have w0 : WINB.Wnd S₀ (fun u => α j u) u₁ := WINB.unitProof_PULL V V S S₀ (fun u => α j u) (fun u => α j u) (Sh Φ r i s) κ (fun _ => 0) u₁ a1 analyticAt_const k1 k2 k3
    (Eventually.of_forall fun u g ⟨F, hF, e⟩ => ⟨F, hF, by rw [e]; exact Eventually.of_forall fun _ => (add_zero _).symm⟩) (H.win _ j one' d1.1)
  have w1 : WINB.Wnd S₁ (fun u => α j u) u₁ := wnd_const w0 fun u g ⟨F, b, hF, e⟩ => ⟨_, b, ⟨F, hF, rfl⟩, e⟩
  obtain ⟨C, hC⟩ := WINB.unitProof_BND V S₁ S (α j) u₁ (fun u => h (Sh Φ r i s u) - h u) w1 (H.win _ j h1 hq.1) (by
    filter_upwards [mirror_near H hα h1, (hUs s).mem_nhds hq] with u m1 m2 m3
    obtain ⟨g₁, g₀, b, l1, l2, l3⟩ := k_loc H m2 (m1 m3)
    refine ⟨AnalyticAt.congr ((((H.an _ _ l1).comp (hol s u m2)).add analyticAt_const).sub (H.an _ _ l2)) (l3.mono fun _ h => h.symm), _, g₀, ⟨g₁, b, l1, rfl⟩, l2, l3⟩)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with u hu hR using hu (hR j)

end Main

theorem unitProof_TREXT : UNIT_TREXT := by
  intro V M' E' J I K _ _ _ _ _ _ _ _ _ _ _ α Φ r c Pc F T S h δ hα H i
  have hsub : ∀ q ∈ Dm Φ c δ i, q.2 ∈ Rr α → Sh Φ r i q.1 q.2 ∈ Rr α := fun q hq hR j h0 => hR j (((Sh_D H (s := q.1) (u := q.2) hq).2.2.2 j).2 h0)
  obtain ⟨k', c1, c2⟩ := HART.ext α hα (D := Dm Φ c δ i) (k := fun q => h (Sh Φ r i q.1 q.2) - h q.2) (fun q hq => by
      obtain ⟨T', U, t1, t2, t3, t4, t5⟩ := isOpen_prod_iff.1 (Dm_open H i) q.1 q.2 hq
      exact ⟨T', U, t3, t4, t2, t5, mem_nhdsWithin_of_mem_nhds ((t1.prod t2).mem_nhds ⟨t3, t4⟩)⟩)
    (fun q hq => by
      have hD : (q.1, q.2) ∈ Dm Φ c δ i := hq.1
      have a1 : ContinuousAt h (Sh Φ r i q.1 q.2) := h_cont H (hsub q hq.1 hq.2) (Sh_D H hD).1.1
      have a2 : ContinuousAt h q.2 := h_cont H hq.2 hq.1.1
      exact ((ContinuousAt.comp (f := fun q : ℝ × V => Sh Φ r i q.1 q.2) a1 (Sh_cont i).continuousAt).sub (ContinuousAt.comp (f := fun q : ℝ × V => q.2) a2 continuous_snd.continuousAt)).continuousWithinAt)
    (fun s U hU hs u hu => by
      have hD := hs u hu.1
      obtain ⟨g₁, g₀, b, l1, l2, l3⟩ := k_loc H hD hu.2
      have m1 : ContDiffAt ℂ 1 (Sh Φ r i s) u := (Sh_hol H hα i s).contDiffAt (((Dm_open H i).preimage (Continuous.prodMk_right s)).mem_nhds hD)
      exact ((((H.an _ _ l1).contDiffAt.comp u m1).add contDiffAt_const).sub (H.an _ _ l2).contDiffAt).congr_of_eventuallyEq l3 |>.contDiffWithinAt)
    (fun q hq j hj => k_bdd H hα (s := q.1) (u₁ := q.2) hq hj)
  refine ⟨fun q => k' (q.2, Φ.symm q.1), ?_, fun p s h1 h2 h3 h4 hR => ?_⟩
  · refine c1.comp ((continuous_snd.prodMk (Φ.symm.continuous.comp continuous_fst)).continuousOn) fun q hq => ?_
    show (_ : Prop)
    simp only [Dm, mem_setOf_eq, Φ.apply_symm_apply]; exact hq
  · have hD : (s, Φ.symm p) ∈ Dm Φ c δ i := by simp only [Dm, mem_setOf_eq, Φ.apply_symm_apply]; exact ⟨h1, h2, h3, h4⟩
    have := c2 (s, Φ.symm p) hD hR
    show _ = k' (s, Φ.symm p)
    rw [this]; simp only [Sh, Φ.apply_symm_apply]

theorem unitProof_HEXT : UNIT_HEXT := by
  intro V M' E' J I K _ _ _ _ _ _ _ _ _ _ _ α Φ r c Pc F T S h δ hα hδ H scal C al hal hSc
  have hc : ∀ k, Continuous fun p => c p k := fun k => (continuous_apply k).comp H.dat.cont
  have hd : Dense {p : M' | Φ.symm p ∈ Rr α} := (HART.dense_Rr α hα).preimage Φ.symm.isOpenMap
  have key : ∀ η : ℝ, 0 < η → η < δ → ∃ ψ : M' → ℂ, ContinuousOn ψ {p | ∀ k, c p k ≤ η} ∧ ∀ p, (∀ k, c p k ≤ η) → Φ.symm p ∈ Rr α → h (Φ.symm p) = ψ p := fun η h0 h1 => by
    have reg : ∀ {p : M'} {l : ℝ}, 0 < l → (Φ.symm (l • p) ∈ Rr α ↔ Φ.symm p ∈ Rr α) := fun {p l} hl => by
      have := H.mir p (l • p) fun i => by rw [scal p l hl.le]; simp [hl.ne']
      exact forall_congr' fun j => not_congr (this j).symm
    have sm : ∀ {p : M'}, p ∈ STAIR.KK c univ → ∀ k, c (η • p) k ≤ η := fun {p} hp k => by
      rw [scal p η h0.le]; have := hp.2 k; have := H.dat.nn p k
      show η * c p k ≤ η
      nlinarith
    have hT : STAIR.TrExt r c univ {p | Φ.symm p ∈ Rr α} (fun p => h (Φ.symm (η • p))) := fun i => by
      obtain ⟨Dl, e1, e2⟩ := unitProof_TREXT V M' E' J I K α Φ r c Pc F T S h δ hα H i
      have dm : ∀ p ∈ STAIR.KK c univ, ∀ s, 0 < c p i → 0 ≤ s → s < c p i → 0 < c (η • p) i ∧ -c (η • p) i < -(η * s) ∧ c (η • p) i + -(η * s) < δ := fun p hp s k1 k2 k3 => by
        have := sm hp i
        rw [scal p η h0.le] at this ⊢
        change η * c p i ≤ η at this
        refine ⟨mul_pos h0 k1, ?_, ?_⟩
        · show -(η * c p i) < -(η * s); have := mul_lt_mul_of_pos_left k3 h0; linarith
        · show η * c p i + -(η * s) < δ; have := mul_nonneg h0.le k2; linarith
      refine ⟨fun q => Dl (η • q.1, -(η * q.2)), e1.comp (by fun_prop) fun q hq => ⟨fun k => (sm hq.1 k).trans_lt h1, dm q.1 hq.1 q.2 hq.2.1 hq.2.2.1 hq.2.2.2⟩, fun p hp hR s k2 k3 => ?_⟩
      have k1 : 0 < c p i := k2.trans_lt k3
      obtain ⟨b1, b2, b3⟩ := dm p hp s k1 k2 k3
      have := e2 (η • p) (-(η * s)) (fun k => (sm hp k).trans_lt h1) b1 b2 b3 ((reg h0).2 hR)
      show h (Φ.symm (η • (p - s • r i))) - h (Φ.symm (η • p)) = _
      refine Eq.trans ?_ this
      rw [smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg]
    have hden : STAIR.KK c univ ⊆ closure (STAIR.KK c univ ∩ {p | Φ.symm p ∈ Rr α}) := fun p hp => by
      have hlt : ∀ l : ℝ, 0 ≤ l → l < 1 → l • p ∈ closure (STAIR.KK c univ ∩ {p | Φ.symm p ∈ Rr α}) := fun l l0 l1 => by
        have ho : IsOpen {q : M' | ∀ i, c q i < 1} := by
          simp only [setOf_forall]
          exact isOpen_iInter_of_finite fun i => isOpen_lt (hc i) continuous_const
        have hm : l • p ∈ {q : M' | ∀ i, c q i < 1} := fun i => by
          rw [scal p l l0]; have h2 := hp.2 i; have h3 := H.dat.nn p i
          show l * c p i < 1
          nlinarith
        refine closure_mono ?_ (hd.open_subset_closure_inter ho hm)
        exact fun q hq => ⟨⟨mem_univ _, fun i => (hq.1 i).le⟩, hq.2⟩
      have ht : Tendsto (fun l : ℝ => l • p) (𝓝[<] 1) (𝓝 p) := by
        have h : Continuous fun l : ℝ => l • p := by fun_prop
        have h1 := h.tendsto 1
        rw [one_smul] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      refine isClosed_closure.mem_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with l hl using hlt l hl.1.le hl.2
    obtain ⟨ψ, e1, e2⟩ := H.dat.ext hT hden hal (C := C) fun p hp hR l l0 l1 => by
      have := hSc (η • p) (fun k => (sm hp k).trans_lt h1) ((reg h0).2 hR) l l0 l1
      show ‖h (Φ.symm (η • l • p)) - l • h (Φ.symm (η • p))‖ ≤ _
      rw [smul_comm η l p, Complex.real_smul]; exact this
    refine ⟨fun p => ψ (η⁻¹ • p), e1.comp (t := STAIR.KK c univ) (by fun_prop) fun p hp => show η⁻¹ • p ∈ STAIR.KK c univ from ⟨mem_univ _, fun k => ?_⟩, fun p hp hR => ?_⟩
    · rw [scal p _ (inv_pos.2 h0).le]; show η⁻¹ * c p k ≤ 1
      rw [inv_mul_le_iff₀ h0, mul_one]; exact hp k
    · have hK : η⁻¹ • p ∈ STAIR.KK c univ := ⟨mem_univ _, fun k => by
        rw [scal p _ (inv_pos.2 h0).le]; show η⁻¹ * c p k ≤ 1
        rw [inv_mul_le_iff₀ h0, mul_one]; exact hp k⟩
      have := e2 _ hK ((reg (inv_pos.2 h0)).2 hR)
      show _ = ψ (η⁻¹ • p)
      rw [← this]; show _ = h (Φ.symm (η • η⁻¹ • p))
      rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  have hopen : ∀ η : ℝ, IsOpen {u : V | ∀ k, c (Φ u) k < η} := fun η => by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt ((hc k).comp Φ.continuous) continuous_const
  have hcl : {u : V | ∀ k, c (Φ u) k < δ} ⊆ closure (Rr α) := fun u _ => HART.dense_Rr α hα u
  refine ⟨extendFrom (Rr α) h, continuousOn_extendFrom hcl fun u hu => ?_, fun u hR hu => extendFrom_eq (subset_closure hR) ((h_cont H hR hu).tendsto.mono_left nhdsWithin_le_nhds)⟩
  obtain ⟨η, h0, h1, h2⟩ : ∃ η : ℝ, 0 < η ∧ η < δ ∧ ∀ k, c (Φ u) k < η := by
    have : ∀ᶠ η in 𝓝[<] δ, 0 < η ∧ η < δ ∧ ∀ k, c (Φ u) k < η := by
      have b1 : ∀ᶠ η in 𝓝[<] δ, 0 < η := nhdsWithin_le_nhds (lt_mem_nhds hδ)
      have b2 : ∀ᶠ η in 𝓝[<] δ, η < δ := self_mem_nhdsWithin
      have b3 : ∀ᶠ η in 𝓝[<] δ, ∀ k, c (Φ u) k < η := eventually_all.2 fun k => nhdsWithin_le_nhds (lt_mem_nhds (hu k))
      filter_upwards [b1, b2, b3] with η q1 q2 q3 using ⟨q1, q2, q3⟩
    exact this.exists
  obtain ⟨ψ, e1, e2⟩ := key η h0 h1
  have e3 : ContinuousAt (fun u => ψ (Φ u)) u := by
    have h3 : {u : V | ∀ k, c (Φ u) k < η} ∈ 𝓝 u := (hopen η).mem_nhds h2
    exact ((e1.comp Φ.continuous.continuousOn (s := {u : V | ∀ k, c (Φ u) k < η}) fun v hv k => (hv k).le).continuousAt h3)
  refine ⟨ψ (Φ u), (e3.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hopen η).mem_nhds h2)] with v hv hv'
  have := e2 (Φ v) (fun k => (hv' k).le) (by rwa [Φ.symm_apply_apply])
  rw [Φ.symm_apply_apply] at this
  exact this.symm

end TREXTP
