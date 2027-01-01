/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.CoeffXPderiv

@[expose] public section

/-!
# Derivations of polynomials and the fields dual to the basic invariants

HAND PROOF. (1) `der_repr`: a derivation `K` of the polynomial ring is `∑_s K(x_s) ∂_s`. (2) Let `J` be the Jacobian matrix of the basic invariants `p_i`, and
let `Ξ_j = ∑_s adj(J)_(s j) ∂_s`. Then `Ξ_j p_i = δ_ij det J` (`Xj_p`). (3) `der_zero`: a derivation that kills all `p_i` is `0`, because its coefficient vector
is in the kernel of `J` and `det J ≠ 0`. (4) By (3) an identity between derivations is proved on the `p_i`. This gives the commutation rule `Xj_comm` and the
degree rule `eux_Xj`. (5) `Yx_act`, `Xj_act`, `XjFF_act`: the fields are equivariant under `W` up to the factor `det w`. (6) `tri` and `st` are the symmetric
trilinear form and the product that it defines; their linearity rules are direct. (7) `J_Xi_FF`, `Xi_g`: let `a` solve the linear system `Λ a = c C a` and let
`g = Jᵀ a(p)`. To see `Ξ g = c X ⋆ g` off the mirrors, multiply by `J`, use the system, and cancel `J`, whose determinant is not `0` there.

FIDELITY. Support file. It states no printed result of the paper.
-/

section

open MvPolynomial Matrix Module NCCount

open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace FLATMAP

namespace X2

variable {n : ℕ}

theorem der_sum_apply (φ : Fin n → MvPolynomial (Fin n) ℂ) (q : MvPolynomial (Fin n) ℂ) :
    (∑ s, φ s • (pderiv s : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))) q = ∑ s, φ s * pderiv s q := by
  have h := congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ => φ q)
    (Derivation.coe_sum_linearMap (Finset.univ : Finset (Fin n)) fun s => φ s • (pderiv s : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)))
  simp only [LinearMap.sum_apply] at h
  exact h

theorem der_repr (K : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (f : MvPolynomial (Fin n) ℂ) :
    K f = ∑ s, K (X s) * pderiv s f := by
  have h : K = ∑ s, K (X s) • (pderiv s : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) := derivation_ext fun i => by
    rw [der_sum_apply, Finset.sum_eq_single i]
    · rw [pderiv_X_self, mul_one]
    · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 := DFunLike.congr_fun h f
  rwa [der_sum_apply] at h1

theorem der_C_mul (K : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (c : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    K (C c * q) = C c * K q := by
  rw [Derivation.leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul]

theorem der_mul_C (K : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (c : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    K (q * C c) = K q * C c := by
  rw [mul_comm, der_C_mul, mul_comm]

theorem der_pair (K : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (b : NCL.EV n) (f : Fin n → MvPolynomial (Fin n) ℂ) :
    K (pair b f) = pair b (fun i => K (f i)) := by
  rw [pair, pair, map_sum]; exact Finset.sum_congr rfl fun i _ => der_C_mul K _ _

section

variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)

/-- `Y_j = adj(J) e_j` -/
noncomputable def Yv (j i : Fin n) : MvPolynomial (Fin n) ℂ := (Jac D.p).adjugate i j

/-- the derivation `Ξ_j = δ ∂/∂p_j` -/
noncomputable def Xj (j : Fin n) : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) := ∑ s, Yv D j s • pderiv s

theorem Xj_apply (j : Fin n) (q : MvPolynomial (Fin n) ℂ) : Xj D j q = ∑ s, Yv D j s * pderiv s q := der_sum_apply _ _

theorem Xi_eq : Xi D = Xj D D.last := rfl

theorem Xj_p (j i : Fin n) : Xj D j (D.p i) = if i = j then del D else 0 := by
  have h := congrFun (congrFun (mul_adjugate (Jac D.p)) i) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [Xj_apply, del, ← h]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- a derivation that kills the basic invariants is `0` -/
theorem der_zero (K : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (h : ∀ i, K (D.p i) = 0) (f : MvPolynomial (Fin n) ℂ) :
    K f = 0 := by
  have h1 : Jac D.p *ᵥ (fun s => K (X s)) = 0 := funext fun i => by
    rw [mulVec, dotProduct, Pi.zero_apply, ← h i, der_repr K (D.p i)]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero (det_ne D) h1
  rw [der_repr K f]
  exact Finset.sum_eq_zero fun s _ => by rw [congrFun h2 s, Pi.zero_apply, zero_mul]

/-- the fields `δ⁻¹ Ξ` and `δ⁻¹ Ξ_j` commute -/
theorem Xj_comm (j : Fin n) (f : MvPolynomial (Fin n) ℂ) :
    del D * (Xi D (Xj D j f) - Xj D j (Xi D f)) = Xi D (del D) * Xj D j f - Xj D j (del D) * Xi D f := by
  have h := der_zero D (del D • ⁅Xi D, Xj D j⁆ - Xi D (del D) • Xj D j + Xj D j (del D) • Xi D) (fun i => by
    rw [Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, Derivation.smul_apply,
      Derivation.commutator_apply, Xj_p, Xi_eq, Xj_p]
    simp only [smul_eq_mul]
    split_ifs <;> (try simp only [map_zero, mul_zero, sub_zero, zero_sub, add_zero]) <;> ring) f
  rw [Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, Derivation.smul_apply,
    Derivation.commutator_apply] at h
  simp only [smul_eq_mul] at h
  linear_combination h

theorem eux_Xj (j : Fin n) (f : MvPolynomial (Fin n) ℂ) :
    eux (Xj D j f) = Xj D j (eux f) + C ((Nd D : ℂ) - D.d j) * Xj D j f := by
  have e1 : eux (del D) = C (Nd D : ℂ) * del D := HX.of_hom (del_hom D)
  have h := der_zero D (⁅eux, Xj D j⁆ - (C ((Nd D : ℂ) - D.d j) : MvPolynomial (Fin n) ℂ) • Xj D j) (fun i => by
    have e2 : eux (D.p i) = C (D.d i : ℂ) * D.p i := HX.of_hom (D.hom i)
    rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.commutator_apply, e2, der_C_mul, Xj_p, smul_eq_mul]
    split_ifs with hij
    · rw [e1, hij, C_sub]; ring
    · rw [map_zero, mul_zero, mul_zero, sub_zero, sub_zero]) f
  rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.commutator_apply, smul_eq_mul] at h
  linear_combination h

theorem HX.Xj {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : HX q κ) (j : Fin n) : HX (Xj D j q) (κ + (Nd D - D.d j)) := by
  have h' : eux q = MvPolynomial.C κ * q := h
  show eux _ = _
  rw [eux_Xj, h', der_C_mul, MvPolynomial.C_add]; ring

/-- the field `Y_j` at `x` -/
noncomputable def Yx (j : Fin n) (x : Fin n → ℂ) : Fin n → ℂ := fun i => eval x (Yv D j i)

theorem Yx_eq (j : Fin n) (x : Fin n → ℂ) (i : Fin n) : Yx D j x i = (D.J x).adjugate i j := by
  have h := congrFun (congrFun (RingHom.map_adjugate (eval x) (Jac D.p)) i) j
  rw [J_eq] at h; exact h

theorem eval_Xj (j : Fin n) (y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) : eval y (Xj D j q) = Yx D j y ⬝ᵥ NCL.Dat.grad q y := by
  rw [Xj_apply, map_sum, dotProduct]; exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl

theorem eval_Xj_lf (j : Fin n) (b : NCL.EV n) (x : Fin n → ℂ) : eval x (Xj D j (lf b)) = NCL.cr b.ofLp ⬝ᵥ Yx D j x := by
  have h : ∀ s, pderiv s (lf b) = C ((b.ofLp s : ℝ) : ℂ) := fun s => by
    rw [lf, map_sum, Finset.sum_eq_single s]
    · simp
    · intro j _ hj; simp [pderiv_X_of_ne hj]
    · simp
  rw [eval_Xj, dotProduct_comm, dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun s _ => by
    show eval x (pderiv s (lf b)) * _ = _
    rw [h, eval_C]; rfl

theorem Yx_act (j : Fin n) (w : W) (x : Fin n → ℂ) : Yx D j (D.act w x) = (D.R w).det • (D.R w *ᵥ Yx D j x) := by
  have h1 : ((D.R w)ᵀ).adjugate = (D.R w).det • D.R w := by
    calc ((D.R w)ᵀ).adjugate = ((D.R w)ᵀ).adjugate * ((D.R w)ᵀ * D.R w) := by rw [D.R_orth, mul_one]
      _ = _ := by rw [← mul_assoc, adjugate_mul, det_transpose, smul_mul_assoc, one_mul]
  funext i
  rw [Yx_eq, J_act, adjugate_mul_distrib, h1, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Pi.smul_apply, mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [Yx_eq]

theorem Xj_act (j : Fin n) (w : W) (x : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) :
    eval (D.act w x) (Xj D j q) = (D.R w).det * eval x (Xj D j (NCL.sub (D.R w) q)) := by
  rw [eval_Xj, eval_Xj, Yx_act, NCL.Dat.grad_sub, smul_dotProduct, smul_eq_mul]
  congr 1
  rw [dotProduct_mulVec, vecMul_transpose]; rfl

theorem XjFF_act (j : Fin n) (a : Fin n → MvPolynomial (Fin n) ℂ) (w : W) (x : Fin n → ℂ) :
    (fun t => eval (D.act w x) (Xj D j (FF D a t))) = (D.R w).det • D.act w (fun t => eval x (Xj D j (FF D a t))) := by
  have h1 : ∀ t, NCL.sub (D.R w) (FF D a t) = ∑ r, (D.R w t r) • FF D a r := fun t => NCL.pext fun y => by
    rw [NCL.eval_sub, map_sum]
    refine (FF_act D a w y t).trans ?_
    exact Finset.sum_congr rfl fun r _ => by rw [smul_eval]
  funext t
  rw [Xj_act, h1, map_sum, map_sum, Pi.smul_apply, smul_eq_mul, D.act_apply, mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [Derivation.map_smul, smul_eval]

variable (β : Refl W → NCL.EV n)

theorem tri_comm12 (x a b c : Fin n → ℂ) : tri β x a b c = tri β x b a c := by
  unfold tri; exact Finset.sum_congr rfl fun s _ => by ring

theorem tri_comm23 (x a b c : Fin n → ℂ) : tri β x a b c = tri β x a c b := by
  unfold tri; exact Finset.sum_congr rfl fun s _ => by ring

theorem tri_add3 (x a b c c' : Fin n → ℂ) : tri β x a b (c + c') = tri β x a b c + tri β x a b c' := by
  unfold tri; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_add]; ring

theorem tri_smul3 (r : ℂ) (x a b c : Fin n → ℂ) : tri β x a b (r • c) = r * tri β x a b c := by
  unfold tri; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_smul, smul_eq_mul]; ring

theorem tri_sum3 {ι : Type*} (S : Finset ι) (r : ι → ℂ) (v : ι → Fin n → ℂ) (x a b : Fin n → ℂ) :
    tri β x a b (∑ j ∈ S, r j • v j) = ∑ j ∈ S, r j * tri β x a b (v j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have := tri_smul3 β 0 x a b 0
    rwa [zero_smul, zero_mul] at this
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tri_add3, tri_smul3, ih]

/-- the product `u ⋆ v` at `x` -/
noncomputable def st (x u v : Fin n → ℂ) : Fin n → ℂ := fun t => tri β x u v (Pi.single t 1)

theorem dot_st (x u v y : Fin n → ℂ) : y ⬝ᵥ st β x u v = tri β x u v y := by
  have h : y = ∑ t, y t • (Pi.single t 1 : Fin n → ℂ) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro b _ hb; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_rhs => rw [h, tri_sum3]
  rfl

theorem st_apply (x u v : Fin n → ℂ) (t : Fin n) :
    st β x u v t = ∑ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ u) * (NCL.cr (β s).ofLp ⬝ᵥ v) / (NCL.cr (β s).ofLp ⬝ᵥ x) * NCL.cr (β s).ofLp t := by
  rw [st, tri]
  exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_single_one]; ring

theorem st_add (x u v v' : Fin n → ℂ) : st β x u (v + v') = st β x u v + st β x u v' := funext fun t => by
  show tri β x u (v + v') _ = tri β x u v _ + tri β x u v' _
  rw [tri_comm23, tri_add3, tri_comm23, tri_comm23 β x u _ v']

theorem st_smul (r : ℂ) (x u v : Fin n → ℂ) : st β x u (r • v) = r • st β x u v := funext fun t => by
  show tri β x u (r • v) _ = r * tri β x u v _
  rw [tri_comm23, tri_smul3, tri_comm23]

theorem gp_dot (i : Fin n) (x v : Fin n → ℂ) : gp D i x ⬝ᵥ v = (D.J x *ᵥ v) i := rfl

theorem FF_ev (a : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    (fun t => eval x (FF D a t)) = ∑ j, eval (D.P x) (a j) • gp D j x := by
  funext t
  rw [FF, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, NCL.eval_aeval, Pi.smul_apply, smul_eq_mul]; rfl

variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))

include hΓ in
theorem J_Xi_FF (a : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) :
    ∑ s, pderiv s (D.p i) * Xi D (FF D a s) = del D * aeval D.p (Lam D Γ a i) := by
  have hB : ∀ i j, aeval D.p (D.Bp i j) = ∑ s, pderiv s (D.p i) * pderiv s (D.p j) := fun i j => (D.exists_Bp.choose_spec i j).symm
  have h1 : ∀ s, Xi D (FF D a s) = ∑ j, (aeval D.p (a j) * Xi D (pderiv s (D.p j)) + pderiv s (D.p j) * (del D * aeval D.p (pderiv D.last (a j)))) := fun s => by
    rw [FF, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h5 := Derivation.leibniz (Xi D) (aeval D.p (a j)) (pderiv s (D.p j))
    rw [Xi_aeval, smul_eq_mul, smul_eq_mul] at h5
    exact h5
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm, Lam_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := hΓ i j
  rw [uu_def] at h2
  rw [map_add, map_mul, map_mul, hB, mul_add, show del D * (aeval D.p (Γ i j) * aeval D.p (a j)) =
    aeval D.p (a j) * (del D * aeval D.p (Γ i j)) by ring, ← h2, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

variable (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W) (hβ1 : ∀ s, ‖β s‖ = 1)

include hβ hρ hβ1 in
theorem J_ne {x : Fin n → ℂ} (hx : Off β x) : (D.J x).det ≠ 0 := by
  obtain ⟨c, hc, hdel⟩ := del_eq β hβ D hρ hβ1
  rw [← eval_del, hdel, map_mul, eval_C, map_prod]
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun s _ => by rw [eval_lf]; exact hx s)

variable {Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
  (hCx : ∀ x, Off β x → ∀ i j, tri β x (Xx D x) (gp D i x) (gp D j x) = eval x (del D) * eval (D.P x) (Cm i j))

include hΓ hβ hρ hβ1 hCx in
/-- step 4 of route M1 in the direction `X`, at a point off the mirrors -/
theorem Xi_g {a : Fin n → MvPolynomial (Fin n) ℂ} {c : ℂ} (ha : ∀ i, Lam D Γ a i = C c * ∑ j, Cm i j * a j) {x : Fin n → ℂ} (hx : Off β x) :
    (fun t => eval x (Xi D (FF D a t))) = c • st β x (Xx D x) (fun t => eval x (FF D a t)) := by
  have h1 : D.J x *ᵥ ((fun t => eval x (Xi D (FF D a t))) - c • st β x (Xx D x) (fun t => eval x (FF D a t))) = 0 := by
    funext i
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, ← gp_dot, ← gp_dot, dot_st, tri_comm23, FF_ev, tri_sum3, Pi.zero_apply, sub_eq_zero]
    have h2 := congrArg (eval x) (J_Xi_FF D hΓ a i)
    rw [map_sum, map_mul, NCL.eval_aeval, ha i, map_mul, eval_C, map_sum] at h2
    have h3 : gp D i x ⬝ᵥ (fun t => eval x (Xi D (FF D a t))) = ∑ s, eval x (pderiv s (D.p i) * Xi D (FF D a s)) :=
      Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl
    rw [h3, h2, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hCx x hx i j, map_mul]
    change _ = c * (eval (D.P x) (a j) * _)
    change eval x (del D) * (c * (eval (D.P x) (Cm i j) * eval (D.P x) (a j))) = _
    ring
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero (J_ne D β hβ hρ hβ1 hx) h1)

end

end X2

end FLATMAP

end
