/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.Interfaces
public import Library.MilnorBase.RootSystem.Bridge
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

/-!
# The form of a finite Coxeter group is positive definite

HAND PROOF. Let `W` be finite, and let `Q(u, v) = ∑_w ⟨σ(w) u, σ(w) v⟩`, with the standard scalar product in the coordinates of the simple roots. `Q` is symmetric, positive definite and `W`-invariant. (1) The quotient `B(v, v) / Q(v, v)` is continuous on the unit sphere, so it has a least value `λ`, at a vector `u ≠ 0`. So the form `φ = B - λ Q` is `≥ 0`, is `W`-invariant, and has
`φ(u, u) = 0`. The discriminant of `t ↦ φ(u + t y, u + t y)` gives `φ(u, y) = 0` for all `y`. (2) Some `B(α_i, u)` is not `0`. If all were `0`, each `s_k` would fix `u`, so `Q(u, α_k) = Q(u, -α_k) = 0` for all `k` and `Q(u, u) = 0`, a contradiction. (3) `s_i u` is in the radical of `φ` too, and `u - s_i u` is a multiple of `α_i` that is not `0`. So `φ(α_i, α_i) = 0`, that is `1 = λ Q(α_i, α_i)`,
and `λ > 0`. So `B(v, v) ≥ λ Q(v, v) > 0` for `v ≠ 0`.

Consequences. If `M_ij = ∞`, then `B(α_i + α_j, α_i + α_j) = 1 + 1 - 1 - 1 = 0`, which is excluded. If the Coxeter graph had a circuit with the set of nodes `S`, then each node of `S` would have two neighbours in `S`, each with an entry `≤ -1/2`, and all other entries off the diagonal are `≤ 0`. So each row sum over `S` would be `≤ 0`, and `B(∑_S α, ∑_S α) ≤ 0`, which is excluded. So the graph is a forest, and
it has a proper colouring with two colours: two nodes of one colour have `M_ij = 2`.

FIDELITY. This is a support file and it states no printed result. The proof does not use the classification and does not use that the representation is irreducible.
-/

namespace F8.PD

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

/-- An entry `0` (read as `∞`) gives the Gram entry `-1`. -/
theorem gram_of_eq_zero {k l : B} (h : M k l = 0) : -cos (π / M k l) = -1 := by
  rw [h, Nat.cast_zero, div_zero, cos_zero]

/-- The diagonal Gram entries are `1`. -/
theorem gram_diag (k : B) : -cos (π / M k k) = 1 := by
  rw [M.diagonal, Nat.cast_one, div_one, cos_pi, neg_neg]

/-- Off the diagonal, the Gram entries are `≤ 0`. -/
theorem gram_nonpos {k l : B} (hkl : k ≠ l) : -cos (π / M k l) ≤ 0 := by
  have h1 : M k l ≠ 1 := M.off_diagonal k l hkl
  by_cases h0 : M k l = 0
  · rw [gram_of_eq_zero h0]; norm_num
  · have h2 : (2 : ℝ) ≤ (M k l : ℝ) := by exact_mod_cast (by omega : 2 ≤ M k l)
    have hle : π / (M k l : ℝ) ≤ π / 2 :=
      div_le_div_of_nonneg_left pi_pos.le (by norm_num) h2
    have hnn : 0 ≤ π / (M k l : ℝ) := div_nonneg pi_pos.le (by linarith)
    have : 0 ≤ cos (π / M k l) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hle⟩
    linarith

/-- An edge `k ~ l` of the Coxeter graph (`M k l ≠ 2`) gives a Gram entry `≤ -1/2`. -/
theorem gram_le_neg_half {k l : B} (hkl : k ≠ l) (h2 : M k l ≠ 2) :
    -cos (π / M k l) ≤ -1 / 2 := by
  have h1 : M k l ≠ 1 := M.off_diagonal k l hkl
  by_cases h0 : M k l = 0
  · rw [gram_of_eq_zero h0]; norm_num
  · have h3 : (3 : ℝ) ≤ (M k l : ℝ) := by exact_mod_cast (by omega : 3 ≤ M k l)
    have hle : π / (M k l : ℝ) ≤ π / 3 :=
      div_le_div_of_nonneg_left pi_pos.le (by norm_num) h3
    have hnn : 0 ≤ π / (M k l : ℝ) := div_nonneg pi_pos.le (by linarith)
    have : cos (π / 3) ≤ cos (π / M k l) :=
      cos_le_cos_of_nonneg_of_le_pi hnn (by linarith [pi_pos]) hle
    rw [cos_pi_div_three] at this
    linarith

/-- `B(Σ_{k ∈ S} α_k, Σ_{l ∈ S} α_l) = Σ_{k ∈ S} Σ_{l ∈ S} -cos (π / M k l)`. -/
theorem geometricForm_sum_sum (S : Finset B) :
    CoxeterMatrix.geometricForm M (∑ k ∈ S, simpleRoot k) (∑ l ∈ S, simpleRoot l) =
      ∑ k ∈ S, ∑ l ∈ S, -cos (π / M k l) := by
  simp only [map_sum, LinearMap.sum_apply, Bridge.geometricForm_simpleRoot_simpleRoot]
  exact Finset.sum_comm

/-- `Σ_{l ∈ S} α_l ≠ 0` for `S` nonempty. -/
theorem sum_simpleRoot_ne_zero {S : Finset B} {k : B} (hk : k ∈ S) :
    (∑ l ∈ S, simpleRoot l) ≠ 0 := by
  classical
  intro h
  have h' := congrArg (fun v : B →₀ ℝ => v k) h
  simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply, simpleRoot,
    Finsupp.single_apply] at h'
  simp [hk] at h'

/-- Adjacency in the Coxeter graph. -/
theorem coxeterGraph_adj_iff {k l : B} : (coxeterGraph M).Adj k l ↔ k ≠ l ∧ M k l ≠ 2 := by
  rw [coxeterGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hkl, h | h⟩
    · exact ⟨hkl, h⟩
    · exact ⟨hkl, by rwa [M.symmetric]⟩
  · rintro ⟨hkl, h⟩
    exact ⟨hkl, Or.inl h⟩

/-- If every vertex of `S` has two distinct neighbours in `S` (in the Coxeter graph), then
`B(Σ_S α, Σ_S α) ≤ 0`: every row sum `1 + Σ_{l ≠ k} -cos (π / M k l)` is `≤ 1 - 1/2 - 1/2 = 0`. -/
theorem geometricForm_sum_nonpos (S : Finset B)
    (hS : ∀ k ∈ S, ∃ x y : B, x ≠ y ∧ x ∈ S ∧ y ∈ S ∧
      (coxeterGraph M).Adj k x ∧ (coxeterGraph M).Adj k y) :
    CoxeterMatrix.geometricForm M (∑ k ∈ S, simpleRoot k) (∑ l ∈ S, simpleRoot l) ≤ 0 := by
  classical
  rw [geometricForm_sum_sum]
  apply Finset.sum_nonpos
  intro k hk
  obtain ⟨x, y, hxy, hx, hy, hkx, hky⟩ := hS k hk
  rw [coxeterGraph_adj_iff] at hkx hky
  rw [← Finset.add_sum_erase S _ hk, gram_diag]
  have hsub : ({x, y} : Finset B) ⊆ S.erase k := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hkx.1.symm, hx⟩
    · exact Finset.mem_erase.mpr ⟨hky.1.symm, hy⟩
  have h1 : ∑ l ∈ S.erase k, -cos (π / M k l) ≤ ∑ l ∈ ({x, y} : Finset B), -cos (π / M k l) := by
    apply Finset.sum_le_sum_of_subset_of_nonpos hsub
    intro l hl _
    exact gram_nonpos (Finset.mem_erase.mp hl).1.symm
  rw [Finset.sum_pair hxy] at h1
  have h2 := gram_le_neg_half hkx.1 hkx.2
  have h3 := gram_le_neg_half hky.1 hky.2
  linarith

section InvForm

/-- Expansion in the first argument: `β v y = Σ_a v_a β(α_a, y)`. -/
theorem bilin_expand [Fintype B] (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) (v y : B →₀ ℝ) :
    β v y = ∑ a : B, v a * β (simpleRoot a) y := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

variable [Fintype W] [Fintype B]

/-- `Q(u, v) = Σ_{w ∈ W} Σ_k (σ w u)_k (σ w v)_k`. -/
noncomputable def invForm (cs : CoxeterSystem M W) : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  ∑ w : W, ∑ k : B, (LinearMap.mul ℝ ℝ).compl₁₂
    ((Finsupp.lapply k).comp (CoxeterSystem.geometricRepresentation cs w))
    ((Finsupp.lapply k).comp (CoxeterSystem.geometricRepresentation cs w))

theorem invForm_apply (cs : CoxeterSystem M W) (u v : B →₀ ℝ) :
    invForm cs u v = ∑ w : W, ∑ k : B,
      CoxeterSystem.geometricRepresentation cs w u k *
        CoxeterSystem.geometricRepresentation cs w v k := by
  simp only [invForm, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply]

theorem invForm_comm (cs : CoxeterSystem M W) (u v : B →₀ ℝ) :
    invForm cs u v = invForm cs v u := by
  rw [invForm_apply, invForm_apply]
  simp_rw [mul_comm]

theorem invForm_self_pos (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < invForm cs v v := by
  rw [invForm_apply]
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Finsupp.ext h)
  have hterm : ∀ (w : W) (a : B), 0 ≤ CoxeterSystem.geometricRepresentation cs w v a *
      CoxeterSystem.geometricRepresentation cs w v a := fun _ _ => mul_self_nonneg _
  calc (0 : ℝ) < v k * v k := mul_self_pos.mpr hk
    _ = CoxeterSystem.geometricRepresentation cs 1 v k *
          CoxeterSystem.geometricRepresentation cs 1 v k := by
        rw [Bridge.geometricRepresentation_one_apply]
    _ ≤ ∑ a : B, CoxeterSystem.geometricRepresentation cs 1 v a *
          CoxeterSystem.geometricRepresentation cs 1 v a :=
        Finset.single_le_sum (f := fun a => CoxeterSystem.geometricRepresentation cs 1 v a *
          CoxeterSystem.geometricRepresentation cs 1 v a) (fun a _ => hterm 1 a)
          (Finset.mem_univ k)
    _ ≤ ∑ w : W, ∑ a : B, CoxeterSystem.geometricRepresentation cs w v a *
          CoxeterSystem.geometricRepresentation cs w v a :=
        Finset.single_le_sum (f := fun w => ∑ a : B, CoxeterSystem.geometricRepresentation cs w v a *
          CoxeterSystem.geometricRepresentation cs w v a)
          (fun w _ => Finset.sum_nonneg fun a _ => hterm w a) (Finset.mem_univ 1)

/-- `Q` is `σ`-invariant (reindex `w ↦ w g`). -/
theorem invForm_invariant (cs : CoxeterSystem M W) (g : W) (u v : B →₀ ℝ) :
    invForm cs (CoxeterSystem.geometricRepresentation cs g u)
        (CoxeterSystem.geometricRepresentation cs g v) = invForm cs u v := by
  rw [invForm_apply, invForm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun w => ?_
  simp only [Equiv.coe_mulRight, Bridge.geometricRepresentation_mul_apply]

end InvForm

theorem psd_radical {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, φ x y = φ y x) (hpsd : ∀ x, 0 ≤ φ x x) {u : V} (hu : φ u u = 0) (y : V) :
    φ u y = 0 := by
  have h : ∀ t : ℝ, 0 ≤ φ y y * (t * t) + (2 * φ u y) * t + φ u u := by
    intro t
    have hexp : φ (u + t • y) (u + t • y) = φ y y * (t * t) + (2 * φ u y) * t + φ u u := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsymm y u]
      ring
    rw [← hexp]
    exact hpsd _
  have hd := discrim_le_zero h
  rw [discrim, hu, mul_zero, sub_zero] at hd
  have h2 : (2 * φ u y) ^ 2 = 0 := le_antisymm hd (sq_nonneg _)
  have h3 : 2 * φ u y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
  linarith

section Minimise

/-- The coordinate isomorphism `(B → ℝ) ≃ₗ (B →₀ ℝ)`. -/
noncomputable def coordEquiv [Finite B] : (B → ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm

variable [Fintype B]

theorem continuous_quad (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) :
    Continuous fun x : B → ℝ => β (coordEquiv x) (coordEquiv x) := by
  have h : (fun x : B → ℝ => β (coordEquiv x) (coordEquiv x)) =
      fun x => ∑ a : B, x a * ((β (simpleRoot a)).comp (coordEquiv (B := B)).toLinearMap) x := by
    funext x
    rw [bilin_expand β]
    rfl
  rw [h]
  refine continuous_finsetSum _ fun a _ => (continuous_apply a).mul ?_
  exact LinearMap.continuous_of_finiteDimensional _

theorem quad_smul (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) (c : ℝ) (x : B → ℝ) :
    β (coordEquiv (c • x)) (coordEquiv (c • x)) = c * c * β (coordEquiv x) (coordEquiv x) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

variable [Fintype W]

/-- The least value `λ` of `B(v, v) / Q(v, v)`, attained at some `u ≠ 0`. -/
theorem exists_min_ratio [Nonempty B] (cs : CoxeterSystem M W) :
    ∃ (lam : ℝ) (u : B →₀ ℝ), u ≠ 0 ∧
      (∀ v : B →₀ ℝ, lam * invForm cs v v ≤ CoxeterMatrix.geometricForm M v v) ∧
      CoxeterMatrix.geometricForm M u u = lam * invForm cs u u := by
  set F : (B → ℝ) → ℝ := fun x =>
    CoxeterMatrix.geometricForm M (coordEquiv x) (coordEquiv x) with hF
  set G : (B → ℝ) → ℝ := fun x => invForm cs (coordEquiv x) (coordEquiv x) with hG
  have hGpos : ∀ x : B → ℝ, x ≠ 0 → 0 < G x := fun x hx =>
    invForm_self_pos cs _ ((LinearEquiv.map_ne_zero_iff coordEquiv).mpr hx)
  have hsph : ∀ x ∈ Metric.sphere (0 : B → ℝ) 1, x ≠ 0 := by
    intro x hx h
    rw [mem_sphere_zero_iff_norm, h, norm_zero] at hx
    exact zero_ne_one hx
  have hK : IsCompact (Metric.sphere (0 : B → ℝ) 1) := isCompact_sphere 0 1
  have hKne : (Metric.sphere (0 : B → ℝ) 1).Nonempty :=
    (NormedSpace.sphere_nonempty).mpr zero_le_one
  have hcont : ContinuousOn (fun x => F x / G x) (Metric.sphere (0 : B → ℝ) 1) :=
    (continuous_quad _).continuousOn.div (continuous_quad _).continuousOn
      fun x hx => (hGpos x (hsph x hx)).ne'
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hcont
  have hx₀ne := hsph x₀ hx₀
  refine ⟨F x₀ / G x₀, coordEquiv x₀, (LinearEquiv.map_ne_zero_iff coordEquiv).mpr hx₀ne,
    fun v => ?_, ?_⟩
  · set x : B → ℝ := (coordEquiv (B := B)).symm v with hx
    have hv : coordEquiv x = v := by rw [hx, LinearEquiv.apply_symm_apply]
    rw [← hv]
    by_cases hx0 : x = 0
    · rw [hx0]
      simp
    have hc : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx0)
    have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : B → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have h1 := isMinOn_iff.mp hmin _ hy
    simp only [hF, hG, quad_smul] at h1
    rw [mul_div_mul_left _ _ (mul_ne_zero hc hc)] at h1
    exact (le_div_iff₀ (hGpos x hx0)).mp h1
  · exact (div_mul_cancel₀ _ (hGpos x₀ hx₀ne).ne').symm

theorem pd_of_fintype (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  rcases isEmpty_or_nonempty B with hB | hB
  · exact absurd (Finsupp.ext fun a => isEmptyElim a) hv
  obtain ⟨lam, u, hu0, hle, heq⟩ := exists_min_ratio cs
  let φ : LinearMap.BilinForm ℝ (B →₀ ℝ) := CoxeterMatrix.geometricForm M - lam • invForm cs
  have hφapp : ∀ x y, φ x y =
      CoxeterMatrix.geometricForm M x y - lam * invForm cs x y := fun x y => by
    simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hφsymm : ∀ x y, φ x y = φ y x := by
    intro x y
    rw [hφapp, hφapp, Bridge.geometricForm_comm, invForm_comm]
  have hφpsd : ∀ x, 0 ≤ φ x x := fun x => by
    rw [hφapp]
    linarith [hle x]
  have hφu : φ u u = 0 := by
    rw [hφapp, heq]
    ring
  have hrad : ∀ y, φ u y = 0 := psd_radical φ hφsymm hφpsd hφu
  have hφinv : ∀ (g : W) (x y : B →₀ ℝ), φ (CoxeterSystem.geometricRepresentation cs g x)
      (CoxeterSystem.geometricRepresentation cs g y) = φ x y := by
    intro g x y
    rw [hφapp, hφapp, Bridge.geometricForm_geometricRepresentation, invForm_invariant]
  obtain ⟨i, hi⟩ : ∃ i, CoxeterMatrix.geometricForm M (simpleRoot i) u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply (invForm_self_pos cs u hu0).ne'
    have hfix : ∀ k, CoxeterSystem.geometricRepresentation cs (cs.simple k) u = u := fun k => by
      rw [Bridge.geometricRepresentation_simple_apply, hcon k, mul_zero, zero_smul, sub_zero]
    have hQk : ∀ k, invForm cs u (simpleRoot k) = 0 := by
      intro k
      have h1 := invForm_invariant cs (cs.simple k) u (simpleRoot k)
      rw [hfix k, Bridge.geometricRepresentation_simple_simpleRoot, map_neg] at h1
      linarith
    rw [bilin_expand (invForm cs) u u]
    exact Finset.sum_eq_zero fun a _ => by rw [invForm_comm, hQk, mul_zero]
  have hrad' : ∀ y, φ (CoxeterSystem.geometricRepresentation cs (cs.simple i) u) y = 0 := by
    intro y
    have h1 := hφinv (cs.simple i) u
      (CoxeterSystem.geometricRepresentation cs (cs.simple i)⁻¹ y)
    rw [Bridge.geometricRepresentation_apply_inv_apply] at h1
    rw [h1, hrad]
  have hαrad : φ (simpleRoot i) (simpleRoot i) = 0 := by
    have h1 := hrad (simpleRoot i)
    have h2 := hrad' (simpleRoot i)
    rw [Bridge.geometricRepresentation_simple_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, h1] at h2
    have hc : 2 * CoxeterMatrix.geometricForm M (simpleRoot i) u ≠ 0 :=
      mul_ne_zero two_ne_zero hi
    have h3 : (2 * CoxeterMatrix.geometricForm M (simpleRoot i) u) *
        φ (simpleRoot i) (simpleRoot i) = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hc
  have hlam : 0 < lam := by
    rw [hφapp, Bridge.geometricForm_simpleRoot_self] at hαrad
    have hQ := invForm_self_pos cs (simpleRoot i) (Bridge.simpleRoot_ne_zero i)
    by_contra h
    push Not at h
    nlinarith
  calc 0 < lam * invForm cs v v := mul_pos hlam (invForm_self_pos cs v hv)
    _ ≤ CoxeterMatrix.geometricForm M v v := hle v

end Minimise

theorem geometricForm_pos' [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  have : Finite B := Bridge.finite_index cs
  have : Fintype W := Fintype.ofFinite W
  have : Fintype B := Fintype.ofFinite B
  exact pd_of_fintype cs v hv

theorem coxeterMatrix_ne_zero' (hPD : PDFacts M) (i j : B) : M i j ≠ 0 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal]
    exact one_ne_zero
  · intro h0
    classical
    have hne := sum_simpleRoot_ne_zero (S := {i, j}) (k := i) (Finset.mem_insert_self i {j})
    have hpos := hPD _ hne
    rw [geometricForm_sum_sum] at hpos
    simp only [Finset.sum_pair hij] at hpos
    rw [gram_diag, gram_diag, M.symmetric j i, gram_of_eq_zero h0] at hpos
    norm_num at hpos

theorem coxeterGraph_isAcyclic' (hPD : PDFacts M) : (coxeterGraph M).IsAcyclic := by
  classical
  intro u p hp
  have hS : ∀ k ∈ p.support.toFinset, ∃ x y : B, x ≠ y ∧ x ∈ p.support.toFinset ∧
      y ∈ p.support.toFinset ∧ (coxeterGraph M).Adj k x ∧ (coxeterGraph M).Adj k y := by
    intro k hk
    rw [List.mem_toFinset] at hk
    obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp (hp.ncard_neighborSet_toSubgraph_eq_two hk)
    have hx : p.toSubgraph.Adj k x := by
      have : x ∈ p.toSubgraph.neighborSet k := by
        rw [hset]
        exact Set.mem_insert x {y}
      exact this
    have hy : p.toSubgraph.Adj k y := by
      have : y ∈ p.toSubgraph.neighborSet k := by
        rw [hset]
        exact Set.mem_insert_of_mem x rfl
      exact this
    refine ⟨x, y, hxy, ?_, ?_, p.toSubgraph.adj_sub hx, p.toSubgraph.adj_sub hy⟩
    · exact List.mem_toFinset.mpr (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hx.symm)
    · exact List.mem_toFinset.mpr (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hy.symm)
  have hne : (∑ k ∈ p.support.toFinset, simpleRoot k) ≠ 0 :=
    sum_simpleRoot_ne_zero (k := u) (List.mem_toFinset.mpr p.start_mem_support)
  have h1 := hPD _ hne
  have h2 := geometricForm_sum_nonpos (M := M) p.support.toFinset hS
  linarith

theorem exists_bipartition' (hPD : PDFacts M) :
    ∃ c : B → Bool, ∀ i j : B, i ≠ j → c i = c j → M i j = 2 := by
  classical
  let col := (coxeterGraph_isAcyclic' hPD).coloringTwo
  refine ⟨fun i => decide (col i = 0), fun i j hij hc => ?_⟩
  by_contra h2
  have hadj : (coxeterGraph M).Adj i j := coxeterGraph_adj_iff.mpr ⟨hij, h2⟩
  apply col.valid hadj
  have key : ∀ a b : Fin 2, decide (a = 0) = decide (b = 0) → a = b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  exact key _ _ hc

end F8.PD
