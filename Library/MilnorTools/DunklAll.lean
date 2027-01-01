/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.DerSumApply

@[expose] public section

/-!
# The Dunkl equation in all directions

HAND PROOF. Let `g` be a field that satisfies the equation in the direction of `Ξ`, the field dual to the invariant of highest degree, and let `V_j = δ (∂_j g -
c ∂_j ⋆ g)`, with `δ = det J`. The claim is `V_j = 0` for all `j`. (1) `V_alg`, `V_x`: by the commutation rules and the associativity of the product `⋆`, the
fields `V_j` satisfy the linear equation `Ξ V_j - (Ξ δ/δ) V_j = c X ⋆ V_j` off the mirrors. (2) `N_alt`: the functions `N_ij = ∇p_i · V_j` change by the sign
character under `W`, so `N_ij = δ w_ij(p)` with polynomials `w_ij` in the basic invariants. (3) `V_zero`: `w_ij` is homogeneous of a known weight, and for fixed
`j` the vector `(w_ij)_i` satisfies the same linear system along the last coordinate. The weights are not those that a solution different from `0` must have, so
`w = 0` by the uniqueness statement `uniq_ode`. Hence `Jᵀ V_j = 0`, and `V_j = 0`, as `J` is invertible off the mirrors and the fields are polynomial. (4)
`dunkl_all`: the equation in each direction `u` is a linear combination of the equations for the `∂_j`.

FIDELITY. Support file. It states no printed result of the paper.
-/

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace FLATMAP

namespace X2

variable {n : ℕ}

/-- the algebra of the step: two derivations `A`, `B` with `d (AB - BA) = A(d) B - B(d) A`, a function `g` with
`A g = e ∑ A(φ_s) r_s k_s`, and `V = B g - e ∑ B(φ_s) r_s k_s` -/
theorem V_alg {ι : Type*} (S : Finset ι) (A B : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (d : MvPolynomial (Fin n) ℂ)
    (hcomm : ∀ f, d * (A (B f) - B (A f)) = A d * B f - B d * A f) (g : MvPolynomial (Fin n) ℂ) (φ r : ι → MvPolynomial (Fin n) ℂ)
    (k : ι → ℂ) (e : ℂ) (hA : A g = C e * ∑ s ∈ S, A (φ s) * r s * C (k s)) :
    d * A (B g - C e * ∑ s ∈ S, B (φ s) * r s * C (k s)) - A d * (B g - C e * ∑ s ∈ S, B (φ s) * r s * C (k s)) =
      C e * (d * ∑ s ∈ S, (A (φ s) * B (r s) - B (φ s) * A (r s)) * C (k s)) := by
  have h1 : A (B g - C e * ∑ s ∈ S, B (φ s) * r s * C (k s)) =
      A (B g) - C e * ∑ s ∈ S, (A (B (φ s)) * r s + B (φ s) * A (r s)) * C (k s) := by
    rw [map_sub, der_C_mul, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [der_mul_C, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h2 : B (A g) = C e * ∑ s ∈ S, (B (A (φ s)) * r s + A (φ s) * B (r s)) * C (k s) := by
    rw [hA, der_C_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [der_mul_C, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h3 := hcomm g
  have h4 : d * ∑ s ∈ S, (A (B (φ s)) * r s + B (φ s) * A (r s)) * C (k s) - A d * ∑ s ∈ S, B (φ s) * r s * C (k s) +
      B d * ∑ s ∈ S, A (φ s) * r s * C (k s) - d * ∑ s ∈ S, (B (A (φ s)) * r s + A (φ s) * B (r s)) * C (k s) =
      -(d * ∑ s ∈ S, (A (φ s) * B (r s) - B (φ s) * A (r s)) * C (k s)) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    linear_combination (r s * C (k s)) * hcomm (φ s)
  rw [h1]
  linear_combination h3 + d * h2 - B d * hA - C e * h4

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W) (β : Refl W → NCL.EV n)

/-- `V_j = δ (∂_{∂/∂p_j} g - c (∂/∂p_j) ⋆ g)`, `g = Jᵀ a(p)`, `β_s·g = b_s r_s` -/
noncomputable def Vv (c : ℂ) (a : Fin n → MvPolynomial (Fin n) ℂ) (r : Refl W → MvPolynomial (Fin n) ℂ) (j t : Fin n) : MvPolynomial (Fin n) ℂ :=
  Xj D j (FF D a t) - C (2 * c) * ∑ s, Xj D j (lf (β s)) * r s * C (NCL.cr (β s).ofLp t)

variable {a : Fin n → MvPolynomial (Fin n) ℂ} {r : Refl W → MvPolynomial (Fin n) ℂ} (hr : ∀ s, pair (β s) (FF D a) = lf (β s) * r s)

include hr in
theorem r_ev {x : Fin n → ℂ} (hx : Off β x) (s : Refl W) :
    eval x (r s) = (NCL.cr (β s).ofLp ⬝ᵥ fun t => eval x (FF D a t)) / (NCL.cr (β s).ofLp ⬝ᵥ x) := by
  have h := congrArg (eval x) (hr s)
  rw [eval_pair, map_mul, eval_lf] at h
  rw [eq_div_iff (hx s), h, mul_comm]

include hr in
theorem sum_ev (c : ℂ) (j : Fin n) {x : Fin n → ℂ} (hx : Off β x) (t : Fin n) :
    eval x (C (2 * c) * ∑ s, Xj D j (lf (β s)) * r s * C (NCL.cr (β s).ofLp t)) =
      c * st β x (Yx D j x) (fun t => eval x (FF D a t)) t := by
  rw [map_mul, eval_C, map_sum, st_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_mul, eval_C, eval_Xj_lf, r_ev D β hr hx]; ring

include hr in
theorem V_ev (c : ℂ) (j : Fin n) {x : Fin n → ℂ} (hx : Off β x) :
    (fun t => eval x (Vv D β c a r j t)) =
      (fun t => eval x (Xj D j (FF D a t))) - c • st β x (Yx D j x) (fun t => eval x (FF D a t)) := funext fun t => by
  rw [Vv, map_sub, sum_ev D β hr c j hx t]; rfl

variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))

variable (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W) (hβ1 : ∀ s, ‖β s‖ = 1)

variable {Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
  (hCx : ∀ x, Off β x → ∀ i j, tri β x (Xx D x) (gp D i x) (gp D j x) = eval x (del D) * eval (D.P x) (Cm i j))

variable {c : ℂ} (ha : ∀ i, Lam D Γ a i = C c * ∑ j, Cm i j * a j)

include hr hΓ hβ hρ hβ1 hCx ha in
theorem G2 (t : Fin n) : Xi D (FF D a t) = C (2 * c) * ∑ s, Xi D (lf (β s)) * r s * C (NCL.cr (β s).ofLp t) :=
  eq_off β hβ fun x hx => by
    have h := congrFun (Xi_g D β hΓ hβ hρ hβ1 hCx ha hx) t
    have h1 := sum_ev D β hr c D.last hx t
    rw [← Xi_eq] at h1
    rw [h1]; exact h

include hr hΓ hβ hρ hβ1 hCx ha in
theorem V_poly (j t : Fin n) : del D * Xi D (Vv D β c a r j t) - Xi D (del D) * Vv D β c a r j t =
    C (2 * c) * (del D * ∑ s, (Xi D (lf (β s)) * Xj D j (r s) - Xj D j (lf (β s)) * Xi D (r s)) * C (NCL.cr (β s).ofLp t)) := by
  unfold Vv
  exact V_alg Finset.univ (Xi D) (Xj D j) (del D) (Xj_comm D j) (FF D a t) (fun s => lf (β s)) r (fun s => NCL.cr (β s).ofLp t) (2 * c)
    (G2 D β hr hΓ hβ hρ hβ1 hCx ha t)

variable (hass : ∀ x, Off β x → ∀ u v w : Fin n → ℂ, st β x u (st β x v w) = st β x v (st β x u w))

include hr hΓ hβ hρ hβ1 hCx ha hass in
/-- **Step 5 of route M1, the equation**: `Ξ(V_j) - (Ξ(δ)/δ) V_j = c X ⋆ V_j` at a point off the mirrors -/
theorem V_x (j : Fin n) {x : Fin n → ℂ} (hx : Off β x) :
    (fun t => eval x (del D * Xi D (Vv D β c a r j t) - Xi D (del D) * Vv D β c a r j t)) =
      (c * eval x (del D)) • st β x (Xx D x) (fun t => eval x (Vv D β c a r j t)) := by
  have hκ : ∀ s, eval x (Xi D (lf (β s)) * Xj D j (r s) - Xj D j (lf (β s)) * Xi D (r s)) =
      ((NCL.cr (β s).ofLp ⬝ᵥ Xx D x) * (NCL.cr (β s).ofLp ⬝ᵥ fun t => eval x (Xj D j (FF D a t))) -
        (NCL.cr (β s).ofLp ⬝ᵥ Yx D j x) * (NCL.cr (β s).ofLp ⬝ᵥ fun t => eval x (Xi D (FF D a t)))) / (NCL.cr (β s).ofLp ⬝ᵥ x) := fun s => by
    have h1 := der_pair (Xi D) (β s) (FF D a)
    have h2 := der_pair (Xj D j) (β s) (FF D a)
    rw [hr s, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1 h2
    have h3 : (Xi D (lf (β s)) * Xj D j (r s) - Xj D j (lf (β s)) * Xi D (r s)) * lf (β s) =
        Xi D (lf (β s)) * pair (β s) (fun i => Xj D j (FF D a i)) - Xj D j (lf (β s)) * pair (β s) (fun i => Xi D (FF D a i)) := by
      rw [← h1, ← h2]; ring
    have h4 := congrArg (eval x) h3
    rw [map_mul, eval_lf, map_sub (eval x) (_ * pair _ _), map_mul (eval x) _ (pair _ _), map_mul (eval x) _ (pair _ _), eval_pair, eval_pair,
      eval_Xj_lf, Xi_eq, eval_Xj_lf] at h4
    rw [eq_div_iff (hx s)]
    exact h4
  have hV := V_ev D β hr c j hx
  have hA := Xi_g D β hΓ hβ hρ hβ1 hCx ha hx
  have hB : (fun t => eval x (Xj D j (FF D a t))) =
      (fun t => eval x (Vv D β c a r j t)) + c • st β x (Yx D j x) (fun t => eval x (FF D a t)) := by rw [hV, sub_add_cancel]
  have hE : ∀ t, eval x (del D * Xi D (Vv D β c a r j t) - Xi D (del D) * Vv D β c a r j t) =
      (c * eval x (del D)) * (st β x (Xx D x) (fun t => eval x (Xj D j (FF D a t))) t - st β x (Yx D j x) (fun t => eval x (Xi D (FF D a t))) t) := fun t => by
    have e0 : ∀ q : MvPolynomial (Fin n) ℂ, eval x (C (2 * c) * (del D * q)) = 2 * c * (eval x (del D) * eval x q) := fun q => by
      rw [eval_mul, eval_C, eval_mul]
    rw [V_poly D β hr hΓ hβ hρ hβ1 hCx ha j t, e0, map_sum, st_apply, st_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, eval_C, hκ s]; ring
  funext t
  rw [hE t, hB, hA, st_add, st_smul, st_smul, hass x hx (Xx D x) (Yx D j x)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `N_ij = ∇p_i · V_j` -/
noncomputable def Nn (c : ℂ) (a : Fin n → MvPolynomial (Fin n) ℂ) (r : Refl W → MvPolynomial (Fin n) ℂ) (j i : Fin n) : MvPolynomial (Fin n) ℂ :=
  ∑ t, pderiv t (D.p i) * Vv D β c a r j t

theorem N_ev (c : ℂ) (j i : Fin n) (x : Fin n → ℂ) : eval x (Nn D β c a r j i) = gp D i x ⬝ᵥ fun t => eval x (Vv D β c a r j t) := by
  rw [Nn, map_sum]; exact Finset.sum_congr rfl fun t _ => by rw [map_mul]; rfl

include hr hβ hρ hβ1 in
theorem N_alt (c : ℂ) (j i : Fin n) (w : W) (x : Fin n → ℂ) :
    eval (D.act w x) (Nn D β c a r j i) = (D.R w).det * eval x (Nn D β c a r j i) := by
  have h0 : NCL.sub (D.R w) (Nn D β c a r j i) = C (D.R w).det * Nn D β c a r j i := eq_off β hβ fun x hx => by
    have hx' : Off β (D.R w *ᵥ x) := by rw [R_eq D hρ]; exact hx.act D β hβ hρ hβ1 w
    have e1 : gp D i (D.R w *ᵥ x) = D.R w *ᵥ gp D i x := by rw [R_eq D hρ]; exact gp_act D hρ i w x
    have e2 : Yx D j (D.R w *ᵥ x) = (D.R w).det • (D.R w *ᵥ Yx D j x) := Yx_act D j w x
    have e3 : (fun t => eval (D.R w *ᵥ x) (Xj D j (FF D a t))) = (D.R w).det • (D.R w *ᵥ fun t => eval x (Xj D j (FF D a t))) := XjFF_act D j a w x
    have e4 : (fun t => eval (D.R w *ᵥ x) (FF D a t)) = D.R w *ᵥ fun t => eval x (FF D a t) := by rw [R_eq D hρ]; exact FF_eq D hρ a w x
    have e5 : ∀ u v : Fin n → ℂ, (D.R w *ᵥ u) ⬝ᵥ (D.R w *ᵥ v) = u ⬝ᵥ v := fun u v => D.dot_act w u v
    have e6 : ∀ u v z : Fin n → ℂ, tri β (D.R w *ᵥ x) (D.R w *ᵥ u) (D.R w *ᵥ v) (D.R w *ᵥ z) = tri β x u v z := fun u v z => by
      rw [R_eq D hρ]; exact tri_act D β hβ hρ hβ1 w x u v z
    rw [NCL.eval_sub, map_mul, eval_C, N_ev, N_ev, V_ev D β hr c j hx, V_ev D β hr c j hx', dotProduct_sub, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, dot_st, dot_st, e1, e2, e3, e4, dotProduct_smul, e5, tri_smul, e6]
    simp only [smul_eq_mul]; ring
  have h1 := congrArg (eval x) h0
  rwa [NCL.eval_sub, map_mul, eval_C] at h1

theorem FF_HX {ω : ℂ} (hw : ∀ j, WH D (a j) (ω - D.d j)) (t : Fin n) : HX (FF D a t) (ω - 1) :=
  HX.sum _ _ _ fun j _ => ((HX.of_WH D (hw j)).mul ((HX.of_hom ((D.hom j).pderiv (i := t))).congr (by
    have := D.d_ge j
    rw [Nat.cast_sub (by omega), Nat.cast_one]))).congr (by ring)

include hr hβ in
theorem V_HX {ω : ℂ} (hw : ∀ j, WH D (a j) (ω - D.d j)) (c : ℂ) (j t : Fin n) : HX (Vv D β c a r j t) (ω - 1 + (Nd D - D.d j)) := by
  have a2 : ∀ s, HX (lf (β s)) 1 := fun s => (HX.of_hom (lf_hom (β s))).congr Nat.cast_one
  have a3 : ∀ s, HX (r s) (ω - 1 - 1) := fun s => (a2 s).cancel (lf_irr (hβ s).1).ne_zero (by
    rw [← hr s]; exact HX.pair (fun t => FF_HX D hw t) (β s))
  refine ((FF_HX D hw t).Xj D j).sub (HX.C_mul (HX.sum _ _ _ fun s _ => ?_) _)
  rw [mul_comm]
  exact ((((a2 s).Xj D j).mul (a3 s)).C_mul _).congr (by ring)

include hr hΓ hβ hρ hβ1 hCx ha hass in
/-- **Steps 4 and 5 of route M1**: all the fields `V_j` are `0` -/
theorem V_zero (hC : WM D Cm (fun _ => 1)) {ω : ℂ} (hw : ∀ j, WH D (a j) (ω - D.d j)) (hc : (D.h : ℂ) * c = ω - 1) (j t : Fin n) :
    Vv D β c a r j t = 0 := by
  choose w hwN using fun i => alt_exists D β hβ hρ hβ1 (Nn D β c a r j i) (N_alt D β hr hβ hρ hβ1 c j i)
  have hww : ∀ i, WH D (w i) ((D.d i : ℂ) - 1 + (ω - 1) - D.d j) := fun i => by
    have h1 : HX (Nn D β c a r j i) ((D.d i : ℂ) - 1 + (ω - 1 + (Nd D - D.d j))) := HX.sum _ _ _ fun t _ =>
      (((HX.of_hom ((D.hom i).pderiv (i := t))).congr (by
        have := D.d_ge i
        rw [Nat.cast_sub (by omega), Nat.cast_one]))).mul (V_HX D β hr hβ hw c j t)
    rw [hwN i] at h1
    exact (WH.of_HX D ((HX.of_hom (del_hom D)).cancel (del_ne D) h1)).congr (by ring)
  have hode : ∀ i, (Bm D).det * pderiv D.last (w i) = ∑ l, (Γ l i + C c * Cm l i) * ((Bm D).adjugate *ᵥ w) l := fun i => by
    refine D.aeval_inj (eq_off β hβ fun x hx => ?_)
    have hd : eval x (del D) ≠ 0 := by rw [eval_del]; exact J_ne D β hβ hρ hβ1 hx
    obtain ⟨d, hdd⟩ : ∃ d, d = eval x (del D) := ⟨_, rfl⟩
    obtain ⟨V, hVV⟩ : ∃ V : Fin n → ℂ, V = fun t => eval x (Vv D β c a r j t) := ⟨_, rfl⟩
    obtain ⟨om, hom⟩ : ∃ om : Fin n → ℂ, om = fun m => eval (D.P x) (w m) := ⟨_, rfl⟩
    obtain ⟨Wv, hWv⟩ : ∃ Wv : Fin n → ℂ, Wv = (D.B (D.P x)).adjugate *ᵥ om := ⟨_, rfl⟩
    have hdJ : (D.J x).det = d := by rw [hdd, eval_del]
    have hd0 : d ≠ 0 := by rw [hdd]; exact hd
    have h1 : D.J x *ᵥ V = d • om := funext fun i => by
      rw [← gp_dot, hVV, ← N_ev, hwN i, map_mul, NCL.eval_aeval, hdd, hom]; rfl
    have h2 : V = (D.J x).adjugate *ᵥ om := by
      have h3 := congrArg (fun v => (D.J x).adjugate *ᵥ v) h1
      simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, hdJ] at h3
      exact smul_right_injective _ hd0 h3
    have h4 : (D.J x)ᵀ *ᵥ Wv = d • V := by
      rw [hWv, D.B_P, adjugate_mul_distrib, mulVec_mulVec, ← Matrix.mul_assoc, mul_adjugate, det_transpose, hdJ, smul_mul_assoc, one_mul,
        smul_mulVec, ← h2]
    have h5 : d • V = ∑ l, Wv l • gp D l x := by
      rw [← h4]; funext t
      rw [Finset.sum_apply, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
    have h6 := V_x D β hr hΓ hβ hρ hβ1 hCx ha hass j hx
    rw [← hVV, ← hdd] at h6
    have h7 : Xi D (Nn D β c a r j i) = ∑ t, (Xi D (pderiv t (D.p i)) * Vv D β c a r j t + pderiv t (D.p i) * Xi D (Vv D β c a r j t)) := by
      rw [Nn, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h8 : Xi D (Nn D β c a r j i) = Xi D (del D) * aeval D.p (w i) + del D * (del D * aeval D.p (pderiv D.last (w i))) := by
      rw [hwN i, Derivation.leibniz, Xi_aeval, smul_eq_mul, smul_eq_mul]; ring
    have h9 : d * eval x (Xi D (Nn D β c a r j i)) =
        d * (∑ t, eval x (Xi D (pderiv t (D.p i))) * V t) + eval x (Xi D (del D)) * (d * om i) + c * d * tri β x (Xx D x) V (gp D i x) := by
      have g1 : ∀ t, d * eval x (Xi D (Vv D β c a r j t)) = eval x (Xi D (del D)) * V t + c * d * st β x (Xx D x) V t := fun t => by
        have g2 := congrFun h6 t
        simp only [Pi.smul_apply, smul_eq_mul, map_sub, map_mul] at g2
        rw [← hdd] at g2
        rw [hVV] at g2 ⊢
        linear_combination g2
      have g3 : d * om i = gp D i x ⬝ᵥ V := by
        have := congrFun h1 i
        rw [Pi.smul_apply, smul_eq_mul] at this
        rw [← this]; rfl
      rw [h7, map_sum, g3, ← dot_st, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_add, map_mul, map_mul]
      have g4 : eval x (Vv D β c a r j t) = V t := by rw [hVV]
      have g5 : eval x (pderiv t (D.p i)) = gp D i x t := rfl
      rw [g4, g5]
      linear_combination (gp D i x t) * g1 t
    have h10 : d ^ 2 * eval (D.P x) (pderiv D.last (w i)) =
        ∑ t, eval x (Xi D (pderiv t (D.p i))) * V t + c * tri β x (Xx D x) V (gp D i x) := by
      rw [h8, map_add, map_mul, map_mul, map_mul, NCL.eval_aeval, NCL.eval_aeval, ← hdd] at h9
      change d * (eval x (Xi D (del D)) * eval (D.P x) (w i) + d * (d * eval (D.P x) (pderiv D.last (w i)))) = _ at h9
      have g1 : eval (D.P x) (w i) = om i := by rw [hom]
      rw [g1] at h9
      refine mul_left_cancel₀ hd0 ?_
      linear_combination h9
    have h11 : d * ∑ t, eval x (Xi D (pderiv t (D.p i))) * V t = ∑ l, Wv l * (d * eval (D.P x) (Γ l i)) := by
      have g1 : ∀ l, d * eval (D.P x) (Γ l i) = ∑ t, gp D l x t * eval x (Xi D (pderiv t (D.p i))) := fun l => by
        have g2 := congrArg (eval x) (hΓ l i)
        rw [map_mul, NCL.eval_aeval, ← hdd, uu_def, map_sum] at g2
        refine g2.symm.trans ?_
        exact Finset.sum_congr rfl fun t _ => by rw [map_mul]; rfl
      have g3 : ∀ t, d * V t = ∑ l, Wv l * gp D l x t := fun t => by
        have := congrFun h5 t
        rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
        rw [this]; rfl
      simp only [g1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show d * (eval x (Xi D (pderiv t (D.p i))) * V t) = eval x (Xi D (pderiv t (D.p i))) * (d * V t) by ring, g3 t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h12 : d * tri β x (Xx D x) V (gp D i x) = ∑ l, Wv l * (d * eval (D.P x) (Cm l i)) := by
      rw [tri_comm23, ← tri_smul3, h5, tri_sum3]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [tri_comm23, hCx x hx l i, hdd]
    have h13 : (D.B (D.P x)).det = d ^ 2 := by rw [D.B_P, det_mul, det_transpose, hdJ, pow_two]
    have h14 : ∀ l, eval (D.P x) (((Bm D).adjugate *ᵥ w) l) = Wv l := fun l => by
      rw [hWv, hom, mulVec, mulVec, dotProduct, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [map_mul, Bm_adj]
    rw [NCL.eval_aeval, NCL.eval_aeval]
    change eval (D.P x) _ = eval (D.P x) _
    rw [map_mul, Bm_det, h13, map_sum]
    refine mul_left_cancel₀ hd0 ?_
    rw [h10, mul_add, mul_left_comm d c, h11, h12, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, h14, map_add, map_mul, eval_C]; ring
  have hz := uniq_ode D (Gm_WM D hΓ) hC c ω hc j w hww hode
  refine zero_off β hβ fun x hx => ?_
  have h1 : D.J x *ᵥ (fun t => eval x (Vv D β c a r j t)) = 0 := funext fun i => by
    rw [← gp_dot, ← N_ev, hwN i, hz i, map_zero, mul_zero, map_zero, Pi.zero_apply]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (J_ne D β hβ hρ hβ1 hx) h1) t

include hΓ hβ hρ hβ1 hCx ha hass in
/-- **The Dunkl equation in all directions**: `∂_u g = c u ⋆ g` off the mirrors, for `g = Jᵀ a(p)` and each solution `a` of
`B ∂_n a + Γ a = c C a` with the weights `ω - d_j`, `h c = ω - 1`. -/
theorem dunkl_all (hC : WM D Cm (fun _ => 1)) {ω : ℂ} (hw : ∀ j, WH D (a j) (ω - D.d j)) (hc : (D.h : ℂ) * c = ω - 1)
    {x : Fin n → ℂ} (hx : Off β x) (u : Fin n → ℂ) (t : Fin n) :
    ∑ s, u s * eval x (pderiv s (FF D a t)) = c * tri β x u (fun t => eval x (FF D a t)) (Pi.single t 1) := by
  choose r hr using fun s => pair_FF_dvd D β hβ hρ a s
  have hY : ∀ j, eval x (Xj D j (FF D a t)) = c * tri β x (Yx D j x) (fun t => eval x (FF D a t)) (Pi.single t 1) := fun j => by
    have h1 := congrFun (V_ev D β hr c j hx) t
    have h2 := V_zero D β hr hΓ hβ hρ hβ1 hCx ha hass hC hw hc j t
    simp only [h2, map_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have hd : (D.J x).det ≠ 0 := J_ne D β hβ hρ hβ1 hx
  have hu : (D.J x).det • u = ∑ j, (D.J x *ᵥ u) j • Yx D j x := by
    have h1 : (D.J x).adjugate *ᵥ (D.J x *ᵥ u) = (D.J x).det • u := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rw [← h1]; funext s
    rw [Finset.sum_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, Yx_eq, mul_comm]
  have hL : ∀ v : Fin n → ℂ, ∑ s, v s * eval x (pderiv s (FF D a t)) = v ⬝ᵥ NCL.Dat.grad (FF D a t) x := fun v => rfl
  have hT : ∀ v : Fin n → ℂ, tri β x v (fun t => eval x (FF D a t)) (Pi.single t 1) = tri β x (fun t => eval x (FF D a t)) (Pi.single t 1) v := fun v => by
    rw [tri_comm12, tri_comm23]
  refine mul_left_cancel₀ hd ?_
  rw [hL, hT, ← smul_eq_mul, ← smul_dotProduct, hu, mul_left_comm, ← tri_smul3, hu, tri_sum3, sum_dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_dotProduct, ← eval_Xj, hY j, hT, smul_eq_mul]; ring

end

end X2

end FLATMAP

end
