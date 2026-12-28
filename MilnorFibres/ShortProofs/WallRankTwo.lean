/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.SimpleRR
import Library.MilnorTools.LcESBridge

/-!
# Lemma 3.2, step: the number of a half turn in rank two

HAND PROOF. Let `W = I_2(N)`, `N ≥ 3`, with the simple roots `α_w`, `α_b`, let `σ` be the reflection that exchanges them, `J` the rotation by `π/2`, `κ = 1 + mN/2`.
Take `x` on the bisector of the chamber `C` and the isotropic point `x_1 = x - iJx` (or its conjugate). Then `R_θ x_1` is `e^{iθ} x_1` (or `e^{-iθ} x_1`).
(1) `iso_turn`. For `0 ≤ θ ≤ π/N` the arc `e^{-iθ} x_1` lies in the region `D_w` of the half turn `T_w` (the real part of each positive root other than `α_w` is positive), it starts in `C + iV`, and it ends at `s_w σ x_1`.
A flat function is homogeneous of degree `κ`; so along the arc it is multiplied by `e^{-iπκ/N} = (-i)^m e^{-iπ/N}`. Hence `(T_w f)(σ x_1) = K f(x_1)` for each flat function `f`, with `K = (-i)^m e^{-iπ/N}`.
(2) `num_two`. Put `r = p_w(x_1)`, `s = p_b(x_1)`; by the symmetry `p_b = p_w ∘ σ` we have `p_w(σ x_1) = s`, `p_b(σ x_1) = r`. Write `T_w p_b = p_b + a p_w` and `T_w p_w = (-1)^(m+1) p_w`. By (1) for `p_w` and `p_b`:
`(-1)^(m+1) s = K r` and `r + a s = K s`. An isotropic point is regular, so `r`, `s` are not both `0`, and then none is. So `a = K - r/s = K + (-1)^m K^{-1} = (-i)^m (e^{-iπ/N} + e^{iπ/N}) = (-i)^m 2 cos (π/N)`. QED
For the other direction of the half turn the number is the complex conjugate, `i^m 2 cos (π/N)`.

FIDELITY STATEMENT. A support file of Lemma 3.2. `R2 χ w b` says that the group has the two simple reflections `w`, `b` and is irreducible; `χ.order = N` is the Coxeter number, which is `m_wb` here. `IsTurnm cs χ m (-1) w f g` says `T_w^{-1} f = g`, by a flat function on the convex region
`{Re b > 0 for the positive roots b ≠ α_w, Im α_w < 0}`. `EBm` is the family of the wall functions with their real values. `m ≥ 1`. No published theorem is a hypothesis.
REMARK ON THE PRINT. The level stays `m`. The print does the same.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.WallRankTwo
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open CLRANK2 CLRK2HOL
open SOLM (IsSolm)
open ORTHM (IsEdgeBasism)
open HREALM (IsTurnm EBm)
open CLHREAL (Dj wa wa_eq wC mem_Dj)
open OBEDGE (tube)
open CLNUM (iso_ro iso_arc sb_sg)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}
local notation "η" => eta (Bicolouring.order χ)
local notation "ϑ" => th (Bicolouring.order χ)

/-- **transport along the isotropic orbit**: a half turn through `D_w^-`, seen at an isotropic point `z`, is the multiplication by `(-i)^m / η` and the exchange of the walls -/
theorem iso_turn (r : R2 χ w b) {z : B → ℂ} (ht : z ∈ tube M) (hz : zmL χ w b z = 0) {f g : (B → ℂ) → ℂ} (h : IsTurnm cs χ m (-1) w f g) :
    g (sg w b z) = (-Complex.I) ^ m * η⁻¹ * f z := by
  obtain ⟨h1, h2⟩ := iso_ro r hz
  obtain ⟨F, f1, f2, f3⟩ := h
  have he : Complex.exp (-((ϑ : ℂ) * Complex.I)) = η⁻¹ := by rw [eta_eq, Complex.exp_neg]
  have ht' : sg w b z ∈ tube M := (sg_tube r).2 ht
  have harc := fun τ (hτ : τ ∈ Set.Icc (0 : ℝ) 1) => iso_arc r ht hz hτ
  have a0 : z ∈ Dj cs (-1) w := by have := harc 0 ⟨le_rfl, zero_le_one⟩; simpa using this
  have a1 : η⁻¹ • z ∈ Dj cs (-1) w := by have := harc 1 ⟨zero_le_one, le_rfl⟩; rwa [Complex.ofReal_one, one_mul, he] at this
  have g1 := RK2M.hom_path (χ := χ) (m := m) (f := F) (z := z) (s := -((ϑ : ℂ) * Complex.I)) fun τ hτ => f1 _ (harc τ hτ)
  rw [he, f2 z ht a0] at g1
  have g2 := f3 (sg w b z) ht' (by rw [wa_eq, h1]; exact a1)
  rw [wa_eq, h1, g1] at g2
  have hk : Complex.exp (RK2M.km χ m * -((ϑ : ℂ) * Complex.I)) = (-Complex.I) ^ m * η⁻¹ := by
    have h3 : (RK2M.km χ m * -((ϑ : ℂ) * Complex.I)) = (m : ℂ) * -((Real.pi : ℂ) / 2 * Complex.I) + -((ϑ : ℂ) * Complex.I) := by
      have h4 : ((χ.order : ℂ)) * (ϑ : ℂ) = (Real.pi : ℂ) := by exact_mod_cast th_mul (hm3 r)
      unfold RK2M.km; linear_combination (-((m : ℂ) * Complex.I / 2)) * h4
    rw [h3, Complex.exp_add, he, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [g2, hk]

/-- **the numbers of the half turns in rank two**, at each level -/
theorem num_two (r : R2 χ w b) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) {a c : ℂ}
    (h : IsTurnm cs χ m (-1) w (p b) fun z => p b z + a * p w z) (h' : IsTurnm cs χ m (-1) w (p w) fun z => p w z + c * p w z) (hc : 1 + c = (-1) ^ (m + 1)) :
    a = (-Complex.I) ^ m * ((2 * Real.cos (Real.pi / χ.order) : ℝ) : ℂ) := by
  have hp : IsEdgeBasism cs χ m ω p := ⟨E.bv, E.edge cs hω⟩
  set z := RK2M.c0 χ w b ω with hzd
  have ht : z ∈ tube M := RK2M.c0_tube r hω
  have hz : zmL χ w b z = 0 := NUMM.c0_iso r hω
  have k1 := iso_turn r ht hz h
  have k2 := iso_turn r ht hz h'
  rw [RK2M.p_sg r hm hω hp (subset_closure ht)] at k1 k2
  rw [RK2M.p_sg' r hm hω hp (subset_closure ht)] at k1
  have hη := eta_ne χ.order
  have hI : (-Complex.I : ℂ) ^ m * (-Complex.I) ^ m = (-1) ^ m := by rw [← mul_pow]; congr 1; linear_combination Complex.I_mul_I
  have hs : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hIn : (-Complex.I : ℂ) ^ m ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)
  have hne : p b z ≠ 0 := fun h0 => by
    rw [h0] at k2
    refine RK2M.nz2 r hω hm E ht h0 ?_
    have : (-Complex.I) ^ m * η⁻¹ * p w z = 0 := by rw [← k2]; ring
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hIn (inv_ne_zero hη))
  have k3 : -(-1) ^ m * p b z = (-Complex.I) ^ m * η⁻¹ * p w z := by rw [← k2]; rw [pow_succ] at hc; linear_combination (-(p b z)) * hc
  have k4 : p w z = -(-Complex.I) ^ m * η * p b z := by
    have e : (-Complex.I) ^ m * ((-Complex.I) ^ m * η⁻¹ * p w z) * η = (-1) ^ m * p w z := by
      rw [← hI]; field_simp
    rw [← k3] at e
    linear_combination (-(-1) ^ m) * e - ((-Complex.I) ^ m * η * p b z + p w z) * hs
  have h9 : (((2 * Real.cos (Real.pi / χ.order) : ℝ) : ℂ)) = η + η⁻¹ := eta_cc χ.order
  rw [h9]
  refine mul_right_cancel₀ hne ?_
  rw [k4] at k1
  linear_combination k1
end MilnorFibres.WallRankTwo
#print axioms MilnorFibres.WallRankTwo.num_two
