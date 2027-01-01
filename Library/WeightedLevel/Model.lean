/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.HopfGeTwo
public import Library.WeightedLevel.Step
public import Library.WeightedLevel.Descent

@[expose] public section

/-!
# The model of a handle

`W = ℝ^(d+1)`. In `W × W` put `X = |x|^2`, `Y = |y|^2`, and `μ(s) = max(3e - s, 0)^2 / (8e)`.
`model_contr`: `{Y + 2X < 4e, X - Y - μ(Y + 2X) < -e}` is contractible. `model_sph`: `{Y + 2X < 4e, X - Y < -e}` is `Sph d 1`.

HAND PROOF. Both sets are closed under `(x, y) ↦ (t x, y)`, `0 ≤ t ≤ 1`, because `X ↦ X - μ(Y + 2X)` increases. So each is homotopy equivalent to its part
with `x = 0`. For the first set this is the ball `Y < 4e`, because `Y + μ(Y) > e` for all `Y ≥ 0`. For the second set it is the shell
`e < Y < 4e`, which is homotopy equivalent to the sphere.
-/

noncomputable section
open Set Topology ContinuousMap CategoryTheory

namespace WLevel

theorem step' {E : Type} [TopologicalSpace E] [LocallyPathConnectedSpace E] {A B : Set E} (hA : IsOpen A) (hB : IsOpen B) (hc : ContractibleSpace B) {d s : ℕ}
    (hd : 2 ≤ d) (hI : Sph d 1 (A ∩ B : Set E)) (hX : Sph d s (A ∪ B : Set E)) : Sph d (s + 1) A := by
  let U : Set (A ∪ B : Set E) := Subtype.val ⁻¹' A
  let V : Set (A ∪ B : Set E) := Subtype.val ⁻¹' B
  have : LocallyPathConnectedSpace (A ∪ B : Set E) := (hA.union hB).locallyPathConnectedSpace
  let eU : U ≃ₜ A := ⟨⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let eV : V ≃ₜ B := ⟨⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, Or.inr x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let eI : (A ∩ B : Set E) ≃ₜ (Subtype.val ⁻¹' U : Set V) :=
    ⟨⟨fun x => ⟨⟨⟨x.1, Or.inl x.2.1⟩, x.2.2⟩, x.2.1⟩, fun x => ⟨x.1.1.1, x.2, x.1.2⟩, fun _ => rfl, fun _ => rfl⟩,
    ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _,
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have : ContractibleSpace V := eV.contractibleSpace
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => x.2
  exact (step (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) hUV hd (hI.of_he eI.toHomotopyEquiv) hX).of_he eU.toHomotopyEquiv

/-- a set closed under the shrinking of the first coordinate -/
def shrink {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (S : Set (W × W)) (h : ∀ x y (t : ℝ), 0 ≤ t → t ≤ 1 → (x, y) ∈ S → (t • x, y) ∈ S) :
    S ≃ₕ {y : W | ((0 : W), y) ∈ S} where
  toFun := ⟨fun z => ⟨z.1.2, by have := h z.1.1 z.1.2 0 le_rfl zero_le_one z.2; rwa [zero_smul] at this⟩, by fun_prop⟩
  invFun := ⟨fun y => ⟨(0, y.1), y.2⟩, by fun_prop⟩
  left_inv := ⟨{
    toFun := fun q => ⟨((q.1 : ℝ) • q.2.1.1, q.2.1.2), h _ _ _ q.1.2.1 q.1.2.2 q.2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (Prod.ext (zero_smul ℝ _) rfl)
    map_one_left := fun z => Subtype.ext (Prod.ext (one_smul ℝ _) rfl) }⟩
  right_inv := by
    have : (⟨fun z => ⟨z.1.2, by have := h z.1.1 z.1.2 0 le_rfl zero_le_one z.2; rwa [zero_smul] at this⟩, by fun_prop⟩ : C(S, {y : W | ((0 : W), y) ∈ S})).comp
      ⟨fun y => ⟨(0, y.1), y.2⟩, by fun_prop⟩ = ContinuousMap.id _ := by ext; rfl
    rw [this]

/-- a shell and the unit sphere -/
def shell {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {a b r : ℝ} (ha : 0 ≤ a) (h1 : a < r) (h2 : r < b) :
    {y : W | a < ‖y‖ ∧ ‖y‖ < b} ≃ₕ Metric.sphere (0 : W) 1 where
  toFun := ⟨fun y => ⟨‖y.1‖⁻¹ • y.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ha.trans_lt y.2.1).ne']⟩,
    by exact ((continuous_subtype_val.norm.inv₀ fun y => (ha.trans_lt y.2.1).ne').smul continuous_subtype_val).subtype_mk _⟩
  invFun := ⟨fun u => ⟨r • u.1, by
    have : ‖r • u.1‖ = r := by rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs, abs_of_pos (ha.trans_lt h1)]
    exact ⟨h1.trans_eq this.symm, this.trans_lt h2⟩⟩, by exact (continuous_subtype_val.const_smul r).subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun q => ⟨((1 - (q.1 : ℝ)) * (r * ‖q.2.1‖⁻¹) + q.1) • q.2.1, by
      have h0 := ha.trans_lt q.2.2.1
      have hr := ha.trans_lt h1
      have ht := q.1.2.1
      have ht' := q.1.2.2
      have e : ‖((1 - (q.1 : ℝ)) * (r * ‖q.2.1‖⁻¹) + q.1) • q.2.1‖ = (1 - (q.1 : ℝ)) * r + q.1 * ‖q.2.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have := sub_nonneg.2 ht'; positivity)]
        field_simp
      have hy := q.2.2
      constructor
      · rw [e]
        have m := lt_min h1 hy.1
        nlinarith [mul_le_mul_of_nonneg_left (min_le_left r ‖q.2.1‖) (sub_nonneg.2 ht'), mul_le_mul_of_nonneg_left (min_le_right r ‖q.2.1‖) ht]
      · rw [e]
        have m := max_lt h2 hy.2
        nlinarith [mul_le_mul_of_nonneg_left (le_max_left r ‖q.2.1‖) (sub_nonneg.2 ht'), mul_le_mul_of_nonneg_left (le_max_right r ‖q.2.1‖) ht]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.smul ?_ (by fun_prop)) _
      refine Continuous.add (Continuous.mul (by fun_prop) (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun q => (ha.trans_lt q.2.2.1).ne'))) (by fun_prop)
    map_zero_left := fun z => Subtype.ext (by simp [smul_smul])
    map_one_left := fun z => Subtype.ext (by simp) }⟩
  right_inv := by
    have key : ∀ f : C(Metric.sphere (0 : W) 1, Metric.sphere (0 : W) 1), (∀ u, (f u).1 = u.1) → f.Homotopic (ContinuousMap.id _) := fun f h => by
      rw [show f = ContinuousMap.id _ from ContinuousMap.ext fun u => Subtype.ext (h u)]
    refine key _ fun u => ?_
    have hr := ha.trans_lt h1
    have : ‖r • u.1‖ = r := by rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    show ‖r • u.1‖⁻¹ • r • u.1 = u.1
    rw [this, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem sph_sphere {d : ℕ} (hd : 2 ≤ d) : Sph d 1 (TopCat.sphere.{0} d) := by
  have f := fun q => ModuleCat.finrank_singularHomology_sphere (k := ℤ) (M := ModuleCat.of ℤ ℤ) d q
  have a : ∀ q, Module.Free ℤ (HH q (TopCat.sphere.{0} d)) := fun q => ModuleCat.free_singularHomology_sphere (k := ℤ) (M := ModuleCat.of ℤ ℤ) d q
  have b : ∀ q, Module.Finite ℤ (HH q (TopCat.sphere.{0} d)) := fun q => ModuleCat.finite_singularHomology_sphere (k := ℤ) (M := ModuleCat.of ℤ ℤ) d q
  refine ⟨?_, fun k h1 h2 => ?_, a d, b d, ?_⟩
  · exact MILROT.sph_sc hd
  · have h3 : Module.finrank ℤ (HH k (TopCat.sphere.{0} d)) = 0 := (f k).trans (by rw [ite_eq_right h2, ite_eq_right (by omega)])
    have := a k; have := b k
    have := Module.finrank_zero_iff.1 h3
    exact ModuleCat.isZero_of_subsingleton _
  · refine (f d).trans ?_
    rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero]
    exact Module.finrank_self ℤ

/-- the cutoff of the handle -/
def mu (e s : ℝ) : ℝ := (max (3 * e - s) 0) ^ 2 / (8 * e)

theorem mu_lip {e s t : ℝ} (he : 0 < e) (h0 : 0 ≤ s) (h : s ≤ t) : mu e s - mu e t ≤ 3 / 4 * (t - s) := by
  unfold mu
  rw [← sub_div, div_le_iff₀ (by positivity)]
  have h1 : max (3 * e - s) 0 - max (3 * e - t) 0 ≤ t - s := by
    rcases max_cases (3 * e - s) 0 with h2 | h2 <;> rcases max_cases (3 * e - t) 0 with h3 | h3 <;> linarith
  have h2 : max (3 * e - t) 0 ≤ max (3 * e - s) 0 := max_le_max (by linarith) le_rfl
  have h3 : max (3 * e - s) 0 ≤ 3 * e := max_le (by linarith) (by linarith)
  have h4 : 0 ≤ max (3 * e - t) 0 := le_max_right _ _
  nlinarith [mul_le_mul h1 (add_le_add h3 (h2.trans h3)) (by linarith) (by linarith)]

theorem mu_anti {e s t : ℝ} (he : 0 < e) (h : s ≤ t) : mu e t ≤ mu e s := by
  unfold mu
  have h2 : max (3 * e - t) 0 ≤ max (3 * e - s) 0 := max_le_max (by linarith) le_rfl
  have h4 : 0 ≤ max (3 * e - t) 0 := le_max_right _ _
  gcongr

theorem mu_zero {e : ℝ} (he : 0 < e) : mu e 0 = 9 / 8 * e := by
  unfold mu; rw [max_eq_left (by linarith)]; field_simp; ring

theorem mu_far {e s : ℝ} (h : 3 * e ≤ s) : mu e s = 0 := by
  unfold mu; rw [max_eq_right (by linarith)]; simp

abbrev WW (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

def mV (d : ℕ) (e : ℝ) : Set (WW d × WW d) := {z | ‖z.2‖ ^ 2 + 2 * ‖z.1‖ ^ 2 < 4 * e ∧ ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 - mu e (‖z.2‖ ^ 2 + 2 * ‖z.1‖ ^ 2) < -e}
def mA (d : ℕ) (e : ℝ) : Set (WW d × WW d) := {z | ‖z.2‖ ^ 2 + 2 * ‖z.1‖ ^ 2 < 4 * e ∧ ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 < -e}

theorem sm_sq {d : ℕ} (x : WW d) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖t • x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  have : t * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) h1
  gcongr

theorem model_contr (d : ℕ) {e : ℝ} (he : 0 < e) : ContractibleSpace (mV d e) := by
  have h := shrink (mV d e) fun x y t h0 h1 hz => by
    have h2 := sm_sq x h0 h1
    refine ⟨by have := hz.1; dsimp only at this ⊢; linarith, ?_⟩
    have h3 := hz.2
    have h4 := mu_anti he (s := ‖y‖ ^ 2 + 2 * ‖t • x‖ ^ 2) (t := ‖y‖ ^ 2 + 2 * ‖x‖ ^ 2) (by linarith)
    dsimp only at h3 ⊢
    linarith
  have h2 : {y : WW d | ((0 : WW d), y) ∈ mV d e} = Metric.ball 0 (2 * √e) := by
    ext y
    have hs : (2 * √e) ^ 2 = 4 * e := by rw [mul_pow, Real.sq_sqrt he.le]; ring
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by positivity), hs]
    show (‖y‖ ^ 2 + 2 * ‖(0 : WW d)‖ ^ 2 < 4 * e ∧ ‖(0 : WW d)‖ ^ 2 - ‖y‖ ^ 2 - mu e (‖y‖ ^ 2 + 2 * ‖(0 : WW d)‖ ^ 2) < -e) ↔ _
    have h3 := mu_lip he le_rfl (sq_nonneg ‖y‖)
    rw [mu_zero he] at h3
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, by nlinarith [sq_nonneg ‖y‖]⟩⟩
  have h3 : ContractibleSpace {y : WW d | ((0 : WW d), y) ∈ mV d e} := by
    rw [h2]
    exact (convex_ball _ _).contractibleSpace ⟨0, Metric.mem_ball_self (by positivity)⟩
  exact h.contractibleSpace

theorem model_sph {d : ℕ} (hd : 2 ≤ d) {e : ℝ} (he : 0 < e) : Sph d 1 (mA d e) := by
  have h := shrink (mA d e) fun x y t h0 h1 hz => by
    have h2 := sm_sq x h0 h1
    have h3 := hz.1
    have h4 := hz.2
    dsimp only at h3 h4
    exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  have hs : (2 * √e) ^ 2 = 4 * e := by rw [mul_pow, Real.sq_sqrt he.le]; ring
  have hp := Real.sqrt_pos.2 he
  have h2 : {y : WW d | ((0 : WW d), y) ∈ mA d e} = {y | √e < ‖y‖ ∧ ‖y‖ < 2 * √e} := by
    ext y
    show (‖y‖ ^ 2 + 2 * ‖(0 : WW d)‖ ^ 2 < 4 * e ∧ ‖(0 : WW d)‖ ^ 2 - ‖y‖ ^ 2 < -e) ↔ (√e < ‖y‖ ∧ ‖y‖ < 2 * √e)
    rw [← sq_lt_sq₀ (norm_nonneg y) (by positivity), ← sq_lt_sq₀ hp.le (norm_nonneg y), hs, Real.sq_sqrt he.le]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h2] at h
  exact ((sph_sphere hd).of_he Homeomorph.ulift.toHomotopyEquiv).of_he ((shell (r := 3 / 2 * √e) hp.le (by linarith) (by linarith)).symm.trans h.symm)

end WLevel
end
end
