/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LocOfDeriv

@[expose] public section

/-!
# Rank two: the flip rule of the charts and a lower bound for the coordinates

HAND PROOF. `w` and `b` are the two nodes, `m` is the order of `s_w s_b`, and `c = 2 cos(π/m)`.
1. `x_lev`, `x_per`, `mesh`. The labels are `x_0 = -α_w`, `x_1 = α_b` and `x_(n+2) = R x_n`. They have the period `m + 2`, are different within one period, and satisfy `x_(n+2) = -x_n + c x_(n+1)` for `n + 1 ≤ m`. The proof is a computation with the two reflections.
2. `compat_X`, `lists_cl`. The labels `x_t` and `x_(t+1)` are compatible, so `C_t = {x_t, x_(t+1)}` is a cluster.
3. `flip`. The mutation rule and the mesh relation give the change from the chart of `C_t` to that of `C_(t+1)`: `(a, b)` goes to `(b + c min(a, 0), -a)`.
4. For the rest `S` is any space with the chart rules `ChartRules`. Let `(a, b)` be the coordinates in the chart where both lie in `H = {z ≠ 0, 0 ≤ arg z < π}`, and let `J` be `Im(b conj a)`. Rotate until a coordinate reaches the negative real axis. There the chart changes. The coordinates then change by a linear map that depends only on the sign of `J`: `K(a, b) = (b + c a, -a)` for `J < 0`, `Σ(a, b) = (-b, a)` for `J > 0`, and `-1` for `J = 0` (`cross_c`, `cross_b`, `cross_d`). These maps keep `J` (`J_mS`).
5. `orbit_all`. So after a rotation by any angle `θ` the coordinates in the chart of `H × H` are `e^(iθ) T^k (a, b)`, with `T` one of the three maps and `k` an integer. The set of the angles with this property is open and closed (`loc_step`).
6. `K_form`, `K_pow_mem`, `mS_per`. The map `K` has the eigenvalues `e^(±iπ/m)`, and `Σ` has `±i`. So `T^(4m) = 1`, and only a finite number of powers occur. For `(a, b)` in `H × H` the first coordinate of `T^k (a, b)` is never zero. For `K` it is a combination of `a` and `b` with the coefficients `sin((k+1)π/m)` and `sin(kπ/m)`, up to a common factor. These have no opposite signs and are not both zero (`sin_step`, `H_comb`).
7. `mS_low`, `low`. By continuity the first coordinates of all `T^k u` are bounded from below by some `δ > 0` for `u` near a given point. Rotate the point `p₀` of `S` a little, so that both coordinates have a positive imaginary part. Then the same chart serves for all points near `p₀`, and by step 5 the coordinates in each chart of `H × H` are images under the maps `T^k`. So their absolute values are at least `δ`.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF

open HXT41 (levIdx)

open FANCHAR (Lists mem_ap)

section Plane

/-- `2 cos(π/m)`. -/
noncomputable def cc (m : ℕ) : ℝ := 2 * Real.cos (Real.pi / m)

/-- `e^(iπ/m)` -/
noncomputable def eta (m : ℕ) : ℂ := Complex.exp ((Real.pi / m : ℝ) * Complex.I)

/-- `H × H`, `H = {z ≠ 0, 0 ≤ arg z < π}`. -/
def HH2 : Set (ℂ × ℂ) := {u | u.1 ∈ Hhalf ∧ u.2 ∈ Hhalf}

/-- the flip at the first coordinate on complex coordinates (real and imaginary part separately) -/
noncomputable def flc (c : ℝ) (u : ℂ × ℂ) : ℂ × ℂ := (u.2 + (c : ℂ) * (((min u.1.re 0 : ℝ) : ℂ) + ((min u.1.im 0 : ℝ) : ℂ) * Complex.I), -u.1)

/-- the linear map `K(a, b) = (b + c a, -a)` -/
noncomputable def Keq (c : ℂ) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun u := (u.2 + c * u.1, -u.1)
  invFun u := (-u.2, u.1 + c * u.2)
  map_add' u v := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' l v := Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
  left_inv u := Prod.ext (by simp) (by simp)
  right_inv u := Prod.ext (by simp) (by simp)

/-- the linear map `Σ(a, b) = (-b, a)` -/
noncomputable def Seq : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun u := (-u.2, u.1)
  invFun u := (u.2, -u.1)
  map_add' u v := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (by simp only [Prod.fst_add, Prod.snd_add])
  map_smul' l v := Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply])
  left_inv u := Prod.ext (by simp) (by simp)
  right_inv u := Prod.ext (by simp) (by simp)

/-- `Im(b conj a)` for `u = (a, b)`: it has the sign of the imaginary part of the ratio `b/a`. -/
noncomputable def J (u : ℂ × ℂ) : ℝ := u.2.im * u.1.re - u.2.re * u.1.im

/-- the step of the label: `+1` for `Im u < 0`, `-1` for `Im u > 0`, `-2` for `u > 0` -/
noncomputable def dS (j : ℝ) : ℤ := if j < 0 then 1 else if 0 < j then -1 else -2

/-- the matrix of the step: `K` for `Im u < 0`, `Σ` for `Im u > 0`, `-1` for `u > 0` -/
noncomputable def mS (m : ℕ) (j : ℝ) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) := if j < 0 then Keq (cc m) else if 0 < j then Seq else LinearEquiv.neg ℂ

/-- The chart rules of the space `S` in rank two: a space with the maps `W t = (w_t, w_(t+1))`, `t ∈ ℤ/(m+2)`, and an action `act` of `ℂ`. Each point has exactly one chart `t` with both coordinates in `H`
(`ex`, `uniq`); `W t` is injective, has all of `H × H` in its image, and gives the topology of the space; the flip rule; `act` is a continuous action; `act(iθ)` multiplies by `e^(iθ)` for `0 ≤ θ ≤ π/2` in the chart with both coordinates
in `H`; `act(iπ)` moves the charts by `2`; `act(ρ)` multiplies by `e^ρ` for real `ρ`. -/
structure ChartRules (S : Type) [TopologicalSpace S] (m : ℕ) (W : ZMod (m + 2) → S → ℂ × ℂ) (act : ℂ → S → S) : Prop where
  hm : 3 ≤ m
  ex : ∀ p, ∃ t, W t p ∈ HH2
  uniq : ∀ s t p, W s p ∈ HH2 → W t p ∈ HH2 → s = t
  inj : ∀ t p p', W t p = W t p' → p = p'
  surj : ∀ t, ∀ u ∈ HH2, ∃ p, W t p = u
  ind : ∀ t, Topology.IsInducing (W t)
  flip : ∀ t p, W (t + 1) p = flc (cc m) (W t p)
  zero : ∀ p, act 0 p = p
  add : ∀ s t p, act (s + t) p = act s (act t p)
  cont : Continuous fun z : ℂ × S => act z.1 z.2
  quarter : ∀ t p, W t p ∈ HH2 → ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), W t (act ((θ : ℂ) * Complex.I) p) = Complex.exp ((θ : ℂ) * Complex.I) • W t p
  half : ∀ t p, W t (act ((Real.pi : ℂ) * Complex.I) p) = W (t + 2) p
  real : ∀ t p (ρ : ℝ), W t (act (ρ : ℂ) p) = Complex.exp (ρ : ℂ) • W t p

end Plane

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The label number `n`: level `n` is `R^(n/2)` of the label of level `n % 2`. -/
noncomputable def x (χ : Bicolouring cs) (w b : B) (n : ℕ) : B →₀ ℝ := (Rphi χ)^[n / 2] (if n % 2 = 0 then -simpleRoot w else simpleRoot b)

/-- the label number `t`, `t` modulo `h + 2` -/
noncomputable def X (χ : Bicolouring cs) (w b : B) (t : ZMod (χ.order + 2)) : B →₀ ℝ := x χ w b t.val

/-- the cluster `C_t = {x_t, x_(t+1)}` as a list: `x_t` at the white node and `x_(t+1)` at the black node -/
noncomputable def cl (χ : Bicolouring cs) (w b : B) (t : ZMod (χ.order + 2)) : B → B →₀ ℝ := fun i => if i = w then X χ w b t else X χ w b (t + 1)

/-- the chart of the cluster `C_t` as a pair of real coordinates at `x_t`, `x_(t+1)` -/
noncomputable def qt (χ : Bicolouring cs) (w b : B) (t : ZMod (χ.order + 2)) (φ : Lbl cs → ℝ) : ℝ × ℝ := (q χ (cl χ w b t) φ w, q χ (cl χ w b t) φ b)

end Defs

end CLRANK2

namespace CLRANK2

open CLCHART (Hhalf mem_Hhalf)

open Topology Filter

theorem eta_ne (m : ℕ) : eta m ≠ 0 := Complex.exp_ne_zero _

theorem eta_cc (m : ℕ) : (cc m : ℂ) = eta m + (eta m)⁻¹ := by
  unfold cc eta
  rw [← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast; rw [neg_mul]; ring

theorem le_one (u : ℂ × ℂ) : (1 : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) u = u := rfl

theorem Keq_apply (c : ℂ) (u : ℂ × ℂ) : Keq c u = (u.2 + c * u.1, -u.1) := rfl

theorem Keq_symm (c : ℂ) (u : ℂ × ℂ) : (Keq c)⁻¹ u = (-u.2, u.1 + c * u.2) := rfl

theorem Seq_apply (u : ℂ × ℂ) : Seq u = (-u.2, u.1) := rfl

theorem Seq_symm (u : ℂ × ℂ) : Seq⁻¹ u = (u.2, -u.1) := rfl

theorem mem_H {z : ℂ} : z ∈ Hhalf ↔ 0 < z.im ∨ z.im = 0 ∧ 0 < z.re := by
  have := mem_Hhalf z.re z.im
  rwa [Complex.re_add_im] at this

/-- `ρ e^(iα)` -/
noncomputable def pl (ρ α : ℝ) : ℂ := (ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)

theorem pl_re (ρ α : ℝ) : (pl ρ α).re = ρ * Real.cos α := by
  unfold pl; rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem pl_im (ρ α : ℝ) : (pl ρ α).im = ρ * Real.sin α := by
  unfold pl; rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem pl_rot (ρ α θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) * pl ρ α = pl ρ (α + θ) := by
  unfold pl; push_cast; rw [add_mul, Complex.exp_add]; ring

theorem pl_zero (ρ : ℝ) : pl ρ 0 = ρ := by unfold pl; simp

theorem pl_pi (ρ : ℝ) : pl ρ Real.pi = -ρ := by unfold pl; rw [Complex.exp_pi_mul_I]; ring

theorem pl_add_pi (ρ α : ℝ) : pl ρ (α + Real.pi) = -pl ρ α := by unfold pl; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem pl_mem {ρ α : ℝ} (hρ : 0 < ρ) (h0 : 0 ≤ α) (h1 : α < Real.pi) : pl ρ α ∈ Hhalf := by
  rw [mem_H, pl_re, pl_im]
  rcases h0.eq_or_lt with h | h
  · right; rw [← h]; simp [hρ]
  · left; exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi h h1)

theorem exists_pl {z : ℂ} (h : z ∈ Hhalf) : ∃ ρ α : ℝ, 0 < ρ ∧ 0 ≤ α ∧ α < Real.pi ∧ z = pl ρ α :=
  ⟨‖z‖, z.arg, norm_pos_iff.2 h.1, h.2.1, h.2.2, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem J_pl (ρ σ α β : ℝ) : J (pl ρ α, pl σ β) = ρ * σ * Real.sin (β - α) := by
  unfold J; dsimp only; rw [pl_re, pl_re, pl_im, pl_im, Real.sin_sub]; ring

theorem J_pos {ρ σ α β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (h1 : α < β) (h2 : β - α < Real.pi) : 0 < J (pl ρ α, pl σ β) := by
  rw [J_pl]; exact mul_pos (mul_pos hρ hσ) (Real.sin_pos_of_pos_of_lt_pi (by linarith) h2)

theorem J_neg {ρ σ α β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (h1 : β < α) (h2 : α - β < Real.pi) : J (pl ρ α, pl σ β) < 0 := by
  rw [J_pl, show β - α = -(α - β) by ring, Real.sin_neg]
  have := mul_pos (mul_pos hρ hσ) (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < α - β) h2)
  linarith

theorem J_eq (ρ σ α : ℝ) : J (pl ρ α, pl σ α) = 0 := by rw [J_pl, sub_self, Real.sin_zero, mul_zero]

theorem J_smul (θ : ℝ) (u : ℂ × ℂ) : J (Complex.exp ((θ : ℂ) * Complex.I) • u) = J u := by
  unfold J
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (u.2.im * u.1.re - u.2.re * u.1.im) * Real.cos_sq_add_sin_sq θ

theorem J_mS (m : ℕ) (j : ℝ) (u : ℂ × ℂ) : J (mS m j u) = J u := by
  unfold mS
  split_ifs
  · rw [Keq_apply]; unfold J; simp [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring
  · rw [Seq_apply]; unfold J; simp; ring
  · rw [LinearEquiv.neg_apply]; unfold J; simp

theorem J_zpow (m : ℕ) (j : ℝ) (k : ℤ) (u : ℂ × ℂ) : J ((mS m j ^ k) u) = J u := by
  induction k generalizing u with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, LinearEquiv.mul_apply, ih, J_mS]
  | pred n ih =>
    rw [zpow_sub_one, LinearEquiv.mul_apply, ih]
    have h := J_mS m j ((mS m j)⁻¹ u)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, le_one] at h
    exact h.symm

variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)

include H

/-- LEMMA 1 (a): the coordinates of one chart rotate until one of them reaches the negative real axis -/
theorem rot2 {t : ZMod (m + 2)} {p : S} {ρ σ α β θ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα' : α < Real.pi) (hβ' : β < Real.pi)
    (hp : W t p = (pl ρ α, pl σ β)) (hθ : 0 ≤ θ) (h1 : α + θ ≤ Real.pi) (h2 : β + θ ≤ Real.pi) :
    W t (act ((θ : ℂ) * Complex.I) p) = (pl ρ (α + θ), pl σ (β + θ)) := by
  have hpi := Real.pi_pos
  have h3 : θ / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h4 := H.quarter t p (by rw [hp]; exact ⟨pl_mem hρ hα hα', pl_mem hσ hβ hβ'⟩) _ h3
  have e4 : W t (act (((θ / 2 : ℝ) : ℂ) * Complex.I) p) = (pl ρ (α + θ / 2), pl σ (β + θ / 2)) := by
    rw [h4, hp]; exact Prod.ext (pl_rot _ _ _) (pl_rot _ _ _)
  have h5 := H.quarter t (act (((θ / 2 : ℝ) : ℂ) * Complex.I) p) (by rw [e4]; exact ⟨pl_mem hρ (by linarith) (by linarith), pl_mem hσ (by linarith) (by linarith)⟩) _ h3
  rw [← H.add, e4] at h5
  rw [show (θ : ℂ) * Complex.I = ((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, h5]
  refine Prod.ext ((pl_rot _ _ _).trans ?_) ((pl_rot _ _ _).trans ?_) <;> dsimp only <;> congr 1 <;> ring

/-- LEMMA 1 (c): the crossing for `Im u < 0` -/
theorem cross_c {t : ZMod (m + 2)} {p : S} {ρ σ α β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hβ : 0 ≤ β) (h : β < α) (hα' : α < Real.pi)
    (hp : W t p = (pl ρ α, pl σ β)) : W (t + 1) (act (((Real.pi - α : ℝ) : ℂ) * Complex.I) p) = Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) • Keq (cc m) (W t p) := by
  rw [H.flip, rot2 H hρ hσ (hβ.trans h.le) hβ hα' (h.trans hα') hp (by linarith) (by linarith) (by linarith), hp, Keq_apply]
  unfold flc
  have e1 : pl ρ (α + (Real.pi - α)) = ((-ρ : ℝ) : ℂ) := by rw [show α + (Real.pi - α) = Real.pi by ring, pl_pi]; push_cast; rfl
  have e2 : Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) * pl ρ α = ((-ρ : ℝ) : ℂ) := by rw [pl_rot, e1]
  have e3 : Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) * pl σ β = pl σ (β + (Real.pi - α)) := pl_rot _ _ _
  dsimp only
  rw [e1, Complex.ofReal_re, Complex.ofReal_im, min_eq_left (by linarith : -ρ ≤ 0), min_self]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_eq_mul]
    rw [← e3]; push_cast at e2 ⊢; linear_combination -(cc m : ℂ) * e2
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination e2

/-- LEMMA 1 (b): the crossing for `Im u > 0` -/
theorem cross_b {t : ZMod (m + 2)} {p : S} {ρ σ α β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hα : 0 ≤ α) (h : α < β) (hβ' : β < Real.pi)
    (hp : W t p = (pl ρ α, pl σ β)) : W (t - 1) (act (((Real.pi - β : ℝ) : ℂ) * Complex.I) p) = Complex.exp (((Real.pi - β : ℝ) : ℂ) * Complex.I) • Seq (W t p) := by
  have h1 := rot2 H hρ hσ hα (hα.trans h.le) (h.trans hβ') hβ' hp (θ := Real.pi - β) (by linarith) (by linarith) (by linarith)
  have h2 := H.flip (t - 1) (act (((Real.pi - β : ℝ) : ℂ) * Complex.I) p)
  rw [sub_add_cancel, h1] at h2
  set u := W (t - 1) (act (((Real.pi - β : ℝ) : ℂ) * Complex.I) p) with hu
  have e1 : pl σ (β + (Real.pi - β)) = ((-σ : ℝ) : ℂ) := by rw [show β + (Real.pi - β) = Real.pi by ring, pl_pi]; push_cast; rfl
  have e2 : Complex.exp (((Real.pi - β : ℝ) : ℂ) * Complex.I) * pl σ β = ((-σ : ℝ) : ℂ) := by rw [pl_rot, e1]
  have e3 : Complex.exp (((Real.pi - β : ℝ) : ℂ) * Complex.I) * pl ρ α = pl ρ (α + (Real.pi - β)) := pl_rot _ _ _
  have h3 : pl σ (β + (Real.pi - β)) = -u.1 := congrArg Prod.snd h2
  have h4 : pl ρ (α + (Real.pi - β)) = u.2 + ((cc m : ℝ) : ℂ) * (((min u.1.re 0 : ℝ) : ℂ) + ((min u.1.im 0 : ℝ) : ℂ) * Complex.I) := congrArg Prod.fst h2
  have h5 : u.1 = (σ : ℂ) := by rw [e1] at h3; push_cast at h3; linear_combination h3
  rw [h5, Complex.ofReal_re, Complex.ofReal_im, min_eq_right hσ.le, min_self] at h4
  rw [hp, Seq_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, smul_eq_mul]
    rw [h5]; push_cast at e2 ⊢; linear_combination e2
  · simp only [Prod.smul_snd, smul_eq_mul]
    rw [e3, h4]; push_cast; ring

/-- LEMMA 1 (d): the crossing for `u > 0` -/
theorem cross_d {t : ZMod (m + 2)} {p : S} {ρ σ α : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hα : 0 ≤ α) (hα' : α < Real.pi)
    (hp : W t p = (pl ρ α, pl σ α)) : W (t - 2) (act (((Real.pi - α : ℝ) : ℂ) * Complex.I) p) = -(Complex.exp (((Real.pi - α : ℝ) : ℂ) * Complex.I) • W t p) := by
  have hpi := Real.pi_pos
  obtain ⟨p0, h0⟩ := H.surj t (pl ρ 0, pl σ 0) ⟨pl_mem hρ le_rfl hpi, pl_mem hσ le_rfl hpi⟩
  have h1 := rot2 H hρ hσ le_rfl le_rfl hpi hpi h0 hα (by linarith) (by linarith)
  rw [zero_add] at h1
  have h2 : act ((α : ℂ) * Complex.I) p0 = p := H.inj t _ _ (h1.trans hp.symm)
  rw [← h2, ← H.add, show ((Real.pi - α : ℝ) : ℂ) * Complex.I + (α : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I by push_cast; ring, H.half, sub_add_cancel, h2, h0, hp]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_neg, Prod.smul_fst, smul_eq_mul]
    rw [pl_rot, show α + (Real.pi - α) = 0 + Real.pi by ring, pl_add_pi, neg_neg]
  · simp only [Prod.snd_neg, Prod.smul_snd, smul_eq_mul]
    rw [pl_rot, show α + (Real.pi - α) = 0 + Real.pi by ring, pl_add_pi, neg_neg]

theorem act_back {p q : S} {s : ℂ} (h : act s q = p) : act (-s) p = q := by rw [← h, ← H.add, neg_add_cancel, H.zero]

/-- near each time the orbit is described by one step at most -/
theorem loc_step (t : ZMod (m + 2)) (p : S) (hp : W t p ∈ HH2) : ∃ ε > 0, ∀ δ : ℝ, |δ| < ε → ∃ k : ℤ,
    W (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((δ : ℂ) * Complex.I) p) = Complex.exp ((δ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∧
      Complex.exp ((δ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∈ HH2 := by
  have hpi := Real.pi_pos
  obtain ⟨ρ, α, hρ, hα, hα', e1⟩ := exists_pl hp.1
  obtain ⟨σ, β, hσ, hβ, hβ', e2⟩ := exists_pl hp.2
  have e : W t p = (pl ρ α, pl σ β) := Prod.ext e1 e2
  have fw : ∀ δ : ℝ, 0 ≤ δ → δ < Real.pi - max α β → W (t + (((0 : ℤ) * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((δ : ℂ) * Complex.I) p) = Complex.exp ((δ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (0 : ℤ)) (W t p) ∧
      Complex.exp ((δ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (0 : ℤ)) (W t p) ∈ HH2 := fun δ h0 h1 => by
    have l1 := le_max_left α β
    have l2 := le_max_right α β
    have e3 : Complex.exp ((δ : ℂ) * Complex.I) • W t p = (pl ρ (α + δ), pl σ (β + δ)) := by rw [e]; exact Prod.ext (pl_rot _ _ _) (pl_rot _ _ _)
    rw [zero_mul, Int.cast_zero, add_zero, zpow_zero, le_one, e3]
    exact ⟨rot2 H hρ hσ hα hβ hα' hβ' e h0 (by linarith) (by linarith), pl_mem hρ (by linarith) (by linarith), pl_mem hσ (by linarith) (by linarith)⟩
  have hmax : 0 < Real.pi - max α β := by rw [sub_pos]; exact max_lt hα' hβ'
  suffices hb : ∃ ε > 0, ∀ η : ℝ, 0 < η → η < ε → ∃ k : ℤ, ∃ p', W (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) p' = Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∧
      Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∈ HH2 ∧ act ((η : ℂ) * Complex.I) p' = p by
    obtain ⟨ε, hε, hb⟩ := hb
    refine ⟨min ε (Real.pi - max α β), lt_min hε hmax, fun δ hδ => ?_⟩
    rcases le_or_gt 0 δ with h | h
    · exact ⟨0, fw δ h (by rw [abs_of_nonneg h] at hδ; exact hδ.trans_le (min_le_right _ _))⟩
    · rw [abs_of_neg h] at hδ
      obtain ⟨k, p', h1, h2, h3⟩ := hb (-δ) (by linarith) (hδ.trans_le (min_le_left _ _))
      rw [neg_neg] at h1 h2
      refine ⟨k, ?_, h2⟩
      have := act_back H h3
      rw [show -(((-δ : ℝ) : ℂ) * Complex.I) = (δ : ℂ) * Complex.I by push_cast; ring] at this
      rw [this, h1]
  rcases hα.eq_or_lt with h0 | h0 <;> rcases hβ.eq_or_lt with h1 | h1
  ·
    subst h0; subst h1
    have hJ : J (W t p) = 0 := by rw [e]; exact J_eq _ _ _
    have hd : dS (J (W t p)) = -2 := by rw [hJ]; simp [dS]
    have hM : mS m (J (W t p)) = LinearEquiv.neg ℂ := by rw [hJ]; simp [mS]
    refine ⟨Real.pi, hpi, fun η h2 h3 => ⟨-1, ?_⟩⟩
    have e3 : Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (-1 : ℤ)) (W t p) = (pl ρ (Real.pi - η), pl σ (Real.pi - η)) := by
      rw [hM, zpow_neg_one, e]
      have : ((LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))⁻¹) (pl ρ 0, pl σ 0) = -(pl ρ 0, pl σ 0) := rfl
      rw [this]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul, mul_neg] <;>
        rw [pl_rot, ← pl_add_pi] <;> congr 1 <;> ring
    have h4 : (pl ρ (Real.pi - η), pl σ (Real.pi - η)) ∈ HH2 := ⟨pl_mem hρ (by linarith) (by linarith), pl_mem hσ (by linarith) (by linarith)⟩
    obtain ⟨p', hp'⟩ := H.surj (t + ((-1 * dS (J (W t p)) : ℤ) : ZMod (m + 2))) _ h4
    rw [e3]
    refine ⟨p', hp', h4, ?_⟩
    have h5 := cross_d H hρ hσ (by linarith) (by linarith) hp'
    rw [hp', hd, show Real.pi - (Real.pi - η) = η by ring] at h5
    refine H.inj t _ _ ?_
    rw [show t + ((-1 * -2 : ℤ) : ZMod (m + 2)) - 2 = t by push_cast; ring] at h5
    rw [h5, e]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;>
      rw [pl_rot, show Real.pi - η + η = 0 + Real.pi by ring, pl_add_pi, neg_neg]
  ·
    subst h0
    have hJ : 0 < J (W t p) := by rw [e]; exact J_pos hρ hσ h1 (by linarith)
    have hd : dS (J (W t p)) = -1 := by unfold dS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]
    have hM : mS m (J (W t p)) = Seq := by unfold mS; rw [if_neg (not_lt.2 hJ.le), if_pos hJ]
    refine ⟨β, h1, fun η h2 h3 => ⟨-1, ?_⟩⟩
    have e3 : Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (-1 : ℤ)) (W t p) = (pl σ (β - η), pl ρ (Real.pi - η)) := by
      rw [hM, zpow_neg_one, e, Seq_symm]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg] <;> rw [pl_rot]
      · rfl
      · rw [← pl_add_pi]; congr 1; ring
    have h4 : (pl σ (β - η), pl ρ (Real.pi - η)) ∈ HH2 := ⟨pl_mem hσ (by linarith) (by linarith), pl_mem hρ (by linarith) (by linarith)⟩
    obtain ⟨p', hp'⟩ := H.surj (t + ((-1 * dS (J (W t p)) : ℤ) : ZMod (m + 2))) _ h4
    rw [e3]
    refine ⟨p', hp', h4, ?_⟩
    have h5 := cross_b H hσ hρ (by linarith) (by linarith) (by linarith) hp'
    rw [hp', hd, show Real.pi - (Real.pi - η) = η by ring, Seq_apply] at h5
    refine H.inj t _ _ ?_
    rw [show t + ((-1 * -1 : ℤ) : ZMod (m + 2)) - 1 = t by push_cast; ring] at h5
    rw [h5, e]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg] <;> rw [pl_rot]
    · rw [show Real.pi - η + η = 0 + Real.pi by ring, pl_add_pi, neg_neg]
    · congr 1; ring
  ·
    subst h1
    have hJ : J (W t p) < 0 := by rw [e]; exact J_neg hρ hσ h0 (by linarith)
    have hd : dS (J (W t p)) = 1 := by unfold dS; rw [if_pos hJ]
    have hM : mS m (J (W t p)) = Keq (cc m) := by unfold mS; rw [if_pos hJ]
    have him : 0 < (pl ρ α + (cc m : ℂ) * pl σ 0).im := by
      rw [pl_zero, ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero, pl_im]; exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi h0 hα')
    obtain ⟨τ, κ, hτ, hκ, hκ', e4⟩ := exists_pl (mem_H.2 (Or.inl him))
    have hκ0 : 0 < κ := by
      rcases hκ.eq_or_lt with h | h
      · rw [e4, ← h, pl_im, Real.sin_zero, mul_zero] at him; exact absurd him (lt_irrefl _)
      · exact h
    refine ⟨κ, hκ0, fun η h2 h3 => ⟨-1, ?_⟩⟩
    have e3 : Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (-1 : ℤ)) (W t p) = (pl σ (Real.pi - η), pl τ (κ - η)) := by
      rw [hM, zpow_neg_one, e, Keq_symm]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [mul_neg, pl_rot, ← pl_add_pi]; congr 1; ring
      · rw [e4, pl_rot]; rfl
    have h4 : (pl σ (Real.pi - η), pl τ (κ - η)) ∈ HH2 := ⟨pl_mem hσ (by linarith) (by linarith), pl_mem hτ (by linarith) (by linarith)⟩
    obtain ⟨p', hp'⟩ := H.surj (t + ((-1 * dS (J (W t p)) : ℤ) : ZMod (m + 2))) _ h4
    rw [e3]
    refine ⟨p', hp', h4, ?_⟩
    have h5 := cross_c H hσ hτ (by linarith) (by linarith) (by linarith) hp'
    rw [hp', hd, show Real.pi - (Real.pi - η) = η by ring, Keq_apply] at h5
    refine H.inj t _ _ ?_
    rw [show t + ((-1 * 1 : ℤ) : ZMod (m + 2)) + 1 = t by push_cast; ring] at h5
    rw [h5, e]
    have e5 : Complex.exp ((η : ℂ) * Complex.I) * pl σ (Real.pi - η) = -pl σ 0 := by
      rw [pl_rot, show Real.pi - η + η = 0 + Real.pi by ring, pl_add_pi]
    have e6 : Complex.exp ((η : ℂ) * Complex.I) * pl τ (κ - η) = pl ρ α + (cc m : ℂ) * pl σ 0 := by
      rw [pl_rot, show κ - η + η = κ by ring, e4]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination e6 + (cc m : ℂ) * e5
    · linear_combination -e5
  ·
    refine ⟨min α β, lt_min h0 h1, fun η h2 h3 => ⟨0, ?_⟩⟩
    have l1 := min_le_left α β
    have l2 := min_le_right α β
    have e3 : Complex.exp (((-η : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (0 : ℤ)) (W t p) = (pl ρ (α - η), pl σ (β - η)) := by
      rw [zpow_zero, le_one, e]; exact Prod.ext (pl_rot _ _ _) (pl_rot _ _ _)
    have h4 : (pl ρ (α - η), pl σ (β - η)) ∈ HH2 := ⟨pl_mem hρ (by linarith) (by linarith), pl_mem hσ (by linarith) (by linarith)⟩
    obtain ⟨p', hp'⟩ := H.surj (t + (((0 : ℤ) * dS (J (W t p)) : ℤ) : ZMod (m + 2))) _ h4
    rw [e3]
    refine ⟨p', hp', h4, H.inj t _ _ ?_⟩
    rw [zero_mul, Int.cast_zero, add_zero] at hp'
    rw [rot2 H hρ hσ (by linarith) (by linarith) (by linarith) (by linarith) hp' h2.le (by linarith) (by linarith), e]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 1 <;> ring

/-- LEMMA 2: the orbit of a point under the rotations: at each time the point is `[t + k d; e^(iθ) M^k w]` for an integer `k` -/
theorem orbit_all (t : ZMod (m + 2)) (p : S) (hp : W t p ∈ HH2) (θ : ℝ) : ∃ k : ℤ,
    W (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((θ : ℂ) * Complex.I) p) = Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∧
      Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∈ HH2 := by
  set A : Set ℝ := {θ | ∃ k : ℤ, W (t + ((k * dS (J (W t p)) : ℤ) : ZMod (m + 2))) (act ((θ : ℂ) * Complex.I) p) = Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∧
      Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) ∈ HH2} with hA
  have hadd : ∀ a b : ℝ, act (((b - a : ℝ) : ℂ) * Complex.I) (act ((a : ℂ) * Complex.I) p) = act ((b : ℂ) * Complex.I) p := fun a b => by
    rw [← H.add]; congr 1; push_cast; ring
  have hexp : ∀ a b : ℝ, Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) * Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := fun a b => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hopen : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro θ ⟨k, h1, h2⟩
    have h3 := loc_step H _ _ (by rw [h1]; exact h2)
    rw [h1, J_smul, J_zpow] at h3
    obtain ⟨ε, hε, h4⟩ := h3
    refine ⟨ε, hε, fun θ' hθ' => ?_⟩
    obtain ⟨k', h5, h6⟩ := h4 (θ' - θ) (by rw [← Real.dist_eq]; exact hθ')
    have e : Complex.exp (((θ' - θ : ℝ) : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k') (Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p)) =
        Complex.exp ((θ' : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (k' + k)) (W t p) := by
      rw [map_smul, smul_smul, hexp, zpow_add, LinearEquiv.mul_apply]
    rw [e] at h5 h6
    rw [hadd, add_assoc, ← Int.cast_add, ← add_mul, add_comm k k'] at h5
    exact ⟨k' + k, h5, h6⟩
  have hclosed : IsClosed A := by
    refine isClosed_of_closure_subset fun θ hθ => ?_
    obtain ⟨t', ht'⟩ := H.ex (act ((θ : ℂ) * Complex.I) p)
    obtain ⟨ε, hε, h4⟩ := loc_step H t' _ ht'
    obtain ⟨θ1, ⟨k, h1, h2⟩, hd⟩ := Metric.mem_closure_iff.1 hθ ε hε
    obtain ⟨k', h5, h6⟩ := h4 (θ1 - θ) (by rw [← Real.dist_eq, dist_comm]; exact hd)
    rw [hadd] at h5
    have h7 := H.uniq _ _ _ (by rw [h1]; exact h2) (by rw [h5]; exact h6)
    rw [h7, h5] at h1
    have h8 := congrArg J h1
    rw [J_smul, J_zpow, J_smul, J_zpow] at h8
    rw [h8] at h1 h7
    refine ⟨k - k', ?_⟩
    have h9 : (mS m (J (W t p)) ^ k') (W t' (act ((θ : ℂ) * Complex.I) p)) = Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ k) (W t p) := by
      have := congrArg (fun v => Complex.exp (((θ - θ1 : ℝ) : ℂ) * Complex.I) • v) h1
      simp only [smul_smul] at this
      rw [hexp θ1 θ] at this
      rw [← this, ← Complex.exp_add, show ((θ - θ1 : ℝ) : ℂ) * Complex.I + ((θ1 - θ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero, one_smul]
    have h10 : W t' (act ((θ : ℂ) * Complex.I) p) = Complex.exp ((θ : ℂ) * Complex.I) • (mS m (J (W t p)) ^ (k - k')) (W t p) := by
      rw [sub_eq_neg_add, zpow_add, LinearEquiv.mul_apply, ← map_smul, ← h9, ← LinearEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, le_one]
    have h11 : t + (((k - k') * dS (J (W t p)) : ℤ) : ZMod (m + 2)) = t' := by
      rw [sub_mul, Int.cast_sub]; linear_combination h7
    rw [h11, ← h10]
    exact ⟨rfl, ht'⟩
  have h0 : (0 : ℝ) ∈ A := ⟨0, by
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, H.zero, Int.cast_zero, add_zero, zpow_zero, le_one]
    exact ⟨trivial, hp⟩⟩
  have : A = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  have h1 : θ ∈ A := by rw [this]; trivial
  exact h1

end CLRANK2

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF

open HXT41 (levIdx)

open FANCHAR (Lists mem_ap)

section Rank

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The two nodes: `w` is white, `b` is black, and there is no other node. -/
structure R2 (χ : Bicolouring cs) (w b : B) : Prop where
  irr : IsIrreducible M
  hw : χ.colour w = false
  hb : χ.colour b = true
  all : ∀ i, i = w ∨ i = b

theorem x_add_two (χ : Bicolouring cs) (w b : B) (n : ℕ) : x χ w b (n + 2) = Rphi χ (x χ w b n) := by
  unfold x
  rw [show (n + 2) / 2 = n / 2 + 1 by omega, show (n + 2) % 2 = n % 2 by omega, Function.iterate_succ_apply']

theorem x_zero (χ : Bicolouring cs) (w b : B) : x χ w b 0 = -simpleRoot w := rfl

theorem x_one (χ : Bicolouring cs) (w b : B) : x χ w b 1 = simpleRoot b := rfl

variable {χ : Bicolouring cs} {w b : B} (r : R2 χ w b)

include r

theorem R2.ne : w ≠ b := fun h => by have := r.hw; rw [h, r.hb] at this; exact Bool.noConfusion this

theorem R2.w_of {j : B} (h : χ.colour j = false) : j = w := (r.all j).resolve_right fun e => by rw [e, r.hb] at h; exact Bool.noConfusion h

theorem R2.b_of {j : B} (h : χ.colour j = true) : j = b := (r.all j).resolve_left fun e => by rw [e, r.hw] at h; exact Bool.noConfusion h

theorem x_lev (n : ℕ) : x χ w b n ∈ lev χ n := by
  unfold x lev
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_pos h]; exact ⟨_, ⟨w, r.hw, rfl⟩, rfl⟩
  · rw [if_neg h, if_neg h]; exact ⟨_, ⟨b, r.hb, rfl⟩, rfl⟩

theorem levIdx_x {n : ℕ} (hn : n ≤ χ.order + 1) : levIdx χ (x χ w b n) = n := HXT41.levIdx_eq cs r.irr χ hn (x_lev r n)

theorem x_ap {n : ℕ} (hn : n ≤ χ.order + 1) : x χ w b n ∈ aPos cs := (F44.OptApi.levelsL1_at cs r.irr χ).1 n hn (x_lev r n)

theorem x_top : x χ w b χ.order = simpleRoot w ∧ x χ w b (χ.order + 1) = -simpleRoot b := by
  have h := F44.top_levels cs χ (F44.OptApi.levelsL1_at cs r.irr χ)
  constructor
  · have h1 := x_lev r χ.order; rw [h.1] at h1
    obtain ⟨j, hj, e⟩ := h1; rw [e, r.w_of hj]
  · have h1 := x_lev r (χ.order + 1); rw [h.2] at h1
    obtain ⟨j, hj, e⟩ := h1; rw [e, r.b_of hj]

theorem x_per : Function.Periodic (x χ w b) (χ.order + 2) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rw [zero_add, x_add_two, (x_top r).1, F44.Vert.rphi_white χ r.hw, x_zero]
  | one => rw [show 1 + (χ.order + 2) = (χ.order + 1) + 2 by ring, x_add_two, (x_top r).2, F44.Vert.rphi_black χ r.hb, x_one]
  | more n h1 h2 => rw [show n + 2 + (χ.order + 2) = (n + (χ.order + 2)) + 2 by ring, x_add_two, h1, x_add_two]

theorem prod_w : χ.prod false = cs.simple w := by
  refine (F16.RkModel.bic_prod_eq' χ false {w} (by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨r.w_of, fun h => h ▸ r.hw⟩) (by simp)).trans (Finset.noncommProd_singleton _ _)

theorem prod_b : χ.prod true = cs.simple b := by
  refine (F16.RkModel.bic_prod_eq' χ true {b} (by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨r.b_of, fun h => h ▸ r.hb⟩) (by simp)).trans (Finset.noncommProd_singleton _ _)

theorem order_eq : χ.order = M.M w b := by
  unfold Bicolouring.order
  rw [prod_w r, prod_b r, F16.Glue.orderOf_simple_mul_simple, M.symmetric]

theorem order_ge : 3 ≤ χ.order := by
  have h0 : 0 < χ.order := orderOf_pos _
  have h1 : χ.order ≠ 1 := by rw [order_eq r]; exact M.off_diagonal w b r.ne
  have h2 : χ.order ≠ 2 := by
    rw [order_eq r]
    intro h
    obtain ⟨p⟩ := r.irr.2.preconnected w b
    cases p with
    | nil => exact r.ne rfl
    | cons ha q =>
      rename_i v
      have hv : v = b := (r.all v).resolve_left fun e => ha.ne e.symm
      subst hv
      have := (SimpleGraph.fromRel_adj _ _ _).1 ha
      rcases this.2 with h3 | h3
      · exact h3 h
      · exact h3 (by rw [M.symmetric]; exact h)
  omega

theorem act_b_w : CoxeterSystem.geometricRepresentation cs (cs.simple b) (simpleRoot w) = simpleRoot w + cc χ.order • simpleRoot b := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, order_eq r, M.symmetric b w]
  unfold cc; module

theorem act_w_b : CoxeterSystem.geometricRepresentation cs (cs.simple w) (simpleRoot b) = simpleRoot b + cc χ.order • simpleRoot w := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, order_eq r]
  unfold cc; module

local notation "γ" => CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)

local notation "γ'" => CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹

theorem gam_w : γ (simpleRoot w) = -(simpleRoot w + cc χ.order • simpleRoot b) := by
  rw [prod_w r, prod_b r, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg, act_b_w r]

theorem gam_b : γ (simpleRoot b) = -simpleRoot b + cc χ.order • (simpleRoot w + cc χ.order • simpleRoot b) := by
  rw [prod_w r, prod_b r, F16.Glue.geometricRepresentation_mul_apply, act_w_b r, map_add, map_smul, act_b_w r, F16.Glue.geometricRepresentation_simple_simpleRoot]

theorem gami_b : γ' (simpleRoot b) = -(simpleRoot b + cc χ.order • simpleRoot w) := by
  rw [prod_w r, prod_b r, mul_inv_rev, cs.inv_simple, cs.inv_simple, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_simpleRoot, map_neg, act_w_b r]

theorem gami_w : γ' (simpleRoot w) = -simpleRoot w + cc χ.order • (simpleRoot b + cc χ.order • simpleRoot w) := by
  rw [prod_w r, prod_b r, mul_inv_rev, cs.inv_simple, cs.inv_simple, F16.Glue.geometricRepresentation_mul_apply, act_b_w r, map_add, map_smul, act_w_b r, F16.Glue.geometricRepresentation_simple_simpleRoot]

theorem x_gam {n : ℕ} (hn : n < χ.order) : x χ w b (n + 2) = γ (x χ w b n) := by
  rw [x_add_two]
  obtain ⟨_, ⟨_, _, h⟩ | ⟨h, _, _⟩⟩ := FANDET.lev_R cs χ r.irr (x_ap r (by omega : n ≤ χ.order + 1))
  · exact h
  · rw [levIdx_x r (by omega)] at h; omega

/-- the mesh relation below the top level -/
theorem mesh {n : ℕ} (hn : n + 1 ≤ χ.order) : x χ w b (n + 2) = -x χ w b n + cc χ.order • x χ w b (n + 1) := by
  have h3 := order_ge r
  induction n using Nat.twoStepInduction with
  | zero => rw [x_gam r (by omega), x_zero, x_one, map_neg, gam_w r]; module
  | one => rw [x_gam r (by omega), x_one, gam_b r, show 1 + 1 = 0 + 2 by rfl, x_gam r (by omega), x_zero, map_neg, gam_w r]; module
  | more n h1 h2 =>
    rw [x_gam r (by omega : n + 2 < χ.order), h1 (by omega), map_add, map_neg, map_smul, ← x_gam r (by omega), ← x_gam r (by omega : n + 1 < χ.order), ← h1 (by omega)]

theorem X_cast (n : ℕ) : X χ w b (n : ZMod (χ.order + 2)) = x χ w b n := by
  unfold X; rw [ZMod.val_natCast]; exact (x_per r).map_mod_nat n

theorem cast_surj (t : ZMod (χ.order + 2)) : ∃ n : ℕ, n ≤ χ.order + 1 ∧ (n : ZMod (χ.order + 2)) = t :=
  ⟨t.val, by have := ZMod.val_lt t; omega, ZMod.natCast_zmod_val t⟩

theorem X_add_two (t : ZMod (χ.order + 2)) : X χ w b (t + 2) = Rphi χ (X χ w b t) := by
  obtain ⟨n, -, rfl⟩ := cast_surj r t
  rw [show ((n : ZMod (χ.order + 2)) + 2) = ((n + 2 : ℕ) : ZMod (χ.order + 2)) by push_cast; rfl, X_cast r, X_cast r, x_add_two]

theorem X_ap (t : ZMod (χ.order + 2)) : X χ w b t ∈ aPos cs := x_ap r (by have := ZMod.val_lt t; omega)

theorem X_inj : Function.Injective (X χ w b) := fun s t h => by
  have h1 := congrArg (levIdx χ) h
  unfold X at h1
  rw [levIdx_x r (by have := ZMod.val_lt s; omega), levIdx_x r (by have := ZMod.val_lt t; omega)] at h1
  exact ZMod.val_injective _ h1

end Rank

end CLRANK2

namespace CLRANK2

open F1 F16 F74 CLSTAB CLCHART VIII10A CLHALF

open HXT41 (levIdx)

open FANCHAR (Lists mem_ap)

section Clus

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {w b : B} (r : R2 χ w b)

include r

local notation "L" => ZMod (χ.order + 2)

theorem compat_succ (n : ℕ) : Compat χ (x χ w b n) (x χ w b (n + 1)) := by
  have key : ∀ n, Compat χ (x χ w b n) (x χ w b (n + 1)) → Compat χ (x χ w b (n + 2)) (x χ w b (n + 1 + 2)) := fun n h => by
    have h1 : x χ w b n ∈ aPos cs := by rw [← X_cast r]; exact X_ap r _
    have h2 : x χ w b (n + 1) ∈ aPos cs := by rw [← X_cast r]; exact X_ap r _
    rw [x_add_two, x_add_two]
    by_cases e : x χ w b n = x χ w b (n + 1)
    · rw [← e] at h ⊢
      obtain ⟨k, i, h3, h4⟩ := h
      rw [h3] at h4; simp [simpleRoot] at h4
    · exact (F44.Bridge.compat_rphi cs r.irr χ h1 h2 e).2 h
  have h0 : Compat χ (x χ w b 0) (x χ w b 1) := ⟨0, w, rfl, by
    rw [Function.iterate_zero, id, x_one]; simp [simpleRoot, Finsupp.single_apply, r.ne.symm]⟩
  have h1 : Compat χ (x χ w b 1) (x χ w b 2) := by
    have h2 : Compat χ (x χ w b (χ.order + 1)) (x χ w b (χ.order + 1 + 1)) := ⟨0, b, (x_top r).2, by
      rw [Function.iterate_zero, id, show χ.order + 1 + 1 = 0 + (χ.order + 2) by ring, x_per r, x_zero]; simp [simpleRoot, Finsupp.single_apply, r.ne]⟩
    have h3 := key _ h2
    rwa [show χ.order + 1 + 2 = 1 + (χ.order + 2) by ring, show χ.order + 1 + 1 + 2 = 2 + (χ.order + 2) by ring, x_per r, x_per r] at h3
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n h _ => exact key n h

theorem compat_X (t : L) : Compat χ (X χ w b t) (X χ w b (t + 1)) := by
  obtain ⟨n, -, rfl⟩ := cast_surj r t
  rw [show ((n : L) + 1) = ((n + 1 : ℕ) : L) by push_cast; rfl, X_cast r, X_cast r]
  exact compat_succ r n

theorem cl_w (t : L) : cl χ w b t w = X χ w b t := if_pos rfl

theorem cl_b (t : L) : cl χ w b t b = X χ w b (t + 1) := if_neg r.ne.symm

theorem one_ne : (1 : L) ≠ 0 := by
  have h3 := order_ge r
  intro h
  have : ((1 : ℕ) : L) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd one_pos this; omega

theorem univ_eq : (Finset.univ : Finset B) = {w, b} := by
  ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact r.all i

theorem lists_cl (t : L) : Lists χ (cl χ w b t) := by
  have hne : X χ w b t ≠ X χ w b (t + 1) := fun h => one_ne r (by linear_combination -(X_inj r h))
  have hinj : Function.Injective (cl χ w b t) := fun i j h => by
    rcases r.all i with rfl | rfl <;> rcases r.all j with rfl | rfl
    · rfl
    · rw [cl_w r, cl_b r] at h; exact absurd h hne
    · rw [cl_w r, cl_b r] at h; exact absurd h.symm hne
    · rfl
  refine ⟨hinj, (F76.OneSheet.isCluster_iff cs χ _).2 ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩⟩
  rw [F44.Bridge.mem_gammaC_iff]
  constructor
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rcases r.all i with rfl | rfl
    · rw [cl_w r]; exact X_ap r _
    · rw [cl_b r]; exact X_ap r _
  · intro a ha a' ha' hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha'
    rcases r.all i with rfl | rfl <;> rcases r.all j with rfl | rfl
    · exact absurd rfl hn
    · rw [cl_w r, cl_b r]; exact compat_X r t
    · rw [cl_w r, cl_b r]; exact (F44.Bridge.compat_symm cs r.irr χ (X_ap r _) (X_ap r _) hne).1 (compat_X r t)
    · exact absurd rfl hn

theorem col_next (t : L) (i : B) : col cs χ (cl χ w b t) (X χ w b (t + 2)) i = if i = w then -1 else cc χ.order := by
  have h3 := order_ge r
  refine (congrFun (col_unique cs χ r.irr (lists_cl r t) (g := fun i => if i = w then -1 else cc χ.order) ?_) i).symm
  rw [univ_eq r, Finset.sum_pair r.ne, if_pos rfl, if_neg r.ne.symm, cl_w r, cl_b r]
  obtain ⟨n, hn, rfl⟩ := cast_surj r t
  rw [show ((n : L) + 2) = ((n + 2 : ℕ) : L) by push_cast; rfl, show ((n : L) + 1) = ((n + 1 : ℕ) : L) by push_cast; rfl, X_cast r, X_cast r, X_cast r]
  unfold F79.winLift
  rcases (by omega : n + 1 ≤ χ.order ∨ n = χ.order ∨ n = χ.order + 1) with h | h | h
  · by_cases h' : n + 1 = χ.order
    · rw [levIdx_x r (by omega : n + 2 ≤ χ.order + 1), levIdx_x r (by omega : n ≤ χ.order + 1), levIdx_x r (by omega : n + 1 ≤ χ.order + 1), if_pos (by omega), if_pos (by omega), mesh r h, neg_one_smul]
    · rw [levIdx_x r (by omega : n + 2 ≤ χ.order + 1), levIdx_x r (by omega : n ≤ χ.order + 1), levIdx_x r (by omega : n + 1 ≤ χ.order + 1), if_pos (by omega), if_pos (by omega), mesh r h, neg_one_smul]
  · subst h
    have e : x χ w b (χ.order + 2) = x χ w b 0 := by have := x_per r 0; rwa [zero_add] at this
    rw [e, levIdx_x r (by omega : 0 ≤ χ.order + 1), levIdx_x r (by omega : χ.order ≤ χ.order + 1), levIdx_x r le_rfl, if_neg (by omega), if_neg (by omega), (x_top r).1, (x_top r).2, x_zero, map_neg, gami_w r, gami_b r]
    module
  · subst h
    have e : x χ w b (χ.order + 1 + 2) = x χ w b 1 := by have := x_per r 1; rwa [show 1 + (χ.order + 2) = χ.order + 1 + 2 by ring] at this
    have e' : x χ w b (χ.order + 1 + 1) = x χ w b 0 := by have := x_per r 0; rwa [zero_add] at this
    rw [e, e', levIdx_x r (by omega : 1 ≤ χ.order + 1), levIdx_x r (by omega : 0 ≤ χ.order + 1), levIdx_x r le_rfl, if_neg (by omega), if_pos (by omega), (x_top r).2, x_zero, x_one, map_neg, gami_b r]
    module

theorem col_prev (t : L) (i : B) : col cs χ (cl χ w b (t + 1)) (X χ w b t) i = if i = b then -1 else 0 :=
  col_pre cs χ r.irr (lists_cl r _) (X_ap r t) (by rw [cl_b r, ← X_add_two r]; congr 1; ring) i

theorem mulVec_two (G : Matrix B B ℝ) (y : B → ℝ) (i : B) : G.mulVec y i = G i w * y w + G i b * y b := by
  rw [Matrix.mulVec, dotProduct, univ_eq r, Finset.sum_pair r.ne]

theorem flip_neg {t : L} {φ : TT χ} (h : q χ (cl χ w b t) φ.1 w ≤ 0) :
    q χ (cl χ w b (t + 1)) φ.1 w = q χ (cl χ w b t) φ.1 b + cc χ.order * q χ (cl χ w b t) φ.1 w ∧ q χ (cl χ w b (t + 1)) φ.1 b = -q χ (cl χ w b t) φ.1 w := by
  have hc : ∀ i j, Gm cs χ (cl χ w b t) (cl χ w b (t + 1)) i j = col cs χ (cl χ w b t) (cl χ w b (t + 1) j) i := fun i j => rfl
  have g1 : ∀ i, Gm cs χ (cl χ w b t) (cl χ w b (t + 1)) i w = if i = b then 1 else 0 := fun i => by
    rw [hc, cl_w r, ← cl_b r t, col_self cs χ r.irr (lists_cl r t)]
  have g2 : ∀ i, Gm cs χ (cl χ w b t) (cl χ w b (t + 1)) i b = if i = w then -1 else cc χ.order := fun i => by
    rw [hc, cl_b r, show t + 1 + 1 = t + 2 by ring, col_next r]
  set u := q χ (cl χ w b t) φ.1 with hu
  have h1 := lem4 cs χ r.irr (lists_cl r t) (lists_cl r (t + 1)) (φ := φ)
    (y := fun i => if i = w then max (u b + cc χ.order * u w) 0 else -u w) (v := fun i => if i = w then 0 else max (u b + cc χ.order * u w) 0 - (u b + cc χ.order * u w))
    (fun i => by split_ifs; exacts [le_max_right _ _, by linarith])
    (fun i => by split_ifs; exacts [le_rfl, by linarith [le_max_left (u b + cc χ.order * u w) 0]])
    (by
      funext i
      rw [Pi.sub_apply, mulVec_two r, g1, g2, if_pos rfl, if_neg r.ne.symm]
      rcases r.all i with rfl | rfl
      · rw [if_neg r.ne, if_pos rfl, if_pos rfl, ← hu]; ring
      · rw [if_pos rfl, if_neg r.ne.symm, if_neg r.ne.symm, ← hu]; ring)
  have hw := congrFun h1 w
  have hb := congrFun h1 b
  rw [mulVec_two r, g1, g2, if_neg r.ne, if_pos rfl, ← hu] at hw
  rw [mulVec_two r, g1, g2, if_pos rfl, if_neg r.ne.symm, ← hu] at hb
  constructor
  · linear_combination hb + cc χ.order * hw
  · linear_combination -hw

theorem flip_pos_aux {t : L} {φ : TT χ} (h : q χ (cl χ w b (t + 1)) φ.1 b ≤ 0) :
    q χ (cl χ w b (t + 1)) φ.1 w = q χ (cl χ w b t) φ.1 b ∧ q χ (cl χ w b (t + 1)) φ.1 b = -q χ (cl χ w b t) φ.1 w := by
  have hc : ∀ i j, Gm cs χ (cl χ w b (t + 1)) (cl χ w b t) i j = col cs χ (cl χ w b (t + 1)) (cl χ w b t j) i := fun i j => rfl
  have g1 : ∀ i, Gm cs χ (cl χ w b (t + 1)) (cl χ w b t) i w = if i = b then -1 else 0 := fun i => by
    rw [hc, cl_w r, col_prev r]
  have g2 : ∀ i, Gm cs χ (cl χ w b (t + 1)) (cl χ w b t) i b = if i = w then 1 else 0 := fun i => by
    rw [hc, cl_b r, ← cl_w r (t + 1), col_self cs χ r.irr (lists_cl r (t + 1))]
  set u := q χ (cl χ w b (t + 1)) φ.1 with hu
  have h1 := lem4 cs χ r.irr (lists_cl r (t + 1)) (lists_cl r t) (φ := φ)
    (y := fun i => if i = w then -u b else max (u w) 0) (v := fun i => if i = w then max (u w) 0 - u w else 0)
    (fun i => by split_ifs; exacts [by linarith, le_max_right _ _])
    (fun i => by split_ifs; exacts [by linarith [le_max_left (u w) 0], le_rfl])
    (by
      funext i
      rw [Pi.sub_apply, mulVec_two r, g1, g2, if_pos rfl, if_neg r.ne.symm]
      rcases r.all i with rfl | rfl
      · rw [if_neg r.ne, if_pos rfl, if_pos rfl, ← hu]; ring
      · rw [if_pos rfl, if_neg r.ne.symm, if_neg r.ne.symm, ← hu]; ring)
  have hw := congrFun h1 w
  have hb := congrFun h1 b
  rw [mulVec_two r, g1, g2, if_neg r.ne, if_pos rfl, ← hu] at hw
  rw [mulVec_two r, g1, g2, if_pos rfl, if_neg r.ne.symm, ← hu] at hb
  constructor
  · linear_combination -hw
  · linear_combination -hb

omit r in
/-- the flip rule at `x_t`: `(a, b) ↦ (b + c min(a, 0), -a)` -/
noncomputable def flp (c : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (u.2 + c * min u.1 0, -u.1)

theorem flip (t : L) (φ : TT χ) : qt χ w b (t + 1) φ.1 = flp (cc χ.order) (qt χ w b t φ.1) := by
  unfold qt flp
  dsimp only
  rcases le_total (q χ (cl χ w b t) φ.1 w) 0 with h | h
  · obtain ⟨h1, h2⟩ := flip_neg r h
    rw [min_eq_left h, h1, h2]
  · rw [min_eq_right h, mul_zero, add_zero]
    rcases le_or_gt (q χ (cl χ w b (t + 1)) φ.1 b) 0 with h1 | h1
    · obtain ⟨h2, h3⟩ := flip_pos_aux r h1
      rw [h2, h3]
    · exfalso
      obtain ⟨ψ, hψ⟩ := (hq cs χ r.irr (lists_cl r t)).surjective fun i =>
        if i = w then -q χ (cl χ w b (t + 1)) φ.1 b else q χ (cl χ w b (t + 1)) φ.1 w + cc χ.order * q χ (cl χ w b (t + 1)) φ.1 b
      rw [hq_apply] at hψ
      have hw := congrFun hψ w
      have hb := congrFun hψ b
      simp only [if_true] at hw
      simp only [if_neg r.ne.symm] at hb
      obtain ⟨h2, h3⟩ := flip_neg r (φ := ψ) (t := t) (by rw [hw]; linarith)
      have h4 : ψ = φ := q_inj cs χ r.irr (lists_cl r (t + 1)) (by
        funext i
        rcases r.all i with rfl | rfl
        · rw [h2, hw, hb]; ring
        · rw [h3, hw]; ring)
      rw [h4] at hw
      linarith

end Clus

end CLRANK2

namespace CLRANK2

open CLCHART (Hhalf mem_Hhalf)

open Topology Filter

variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)

include H

omit H in
theorem HH2_ne {u : ℂ × ℂ} (h : u ∈ HH2) : u.1 ≠ 0 ∧ u.2 ≠ 0 := ⟨h.1.1, h.2.1⟩

omit H in
theorem neg_zpow_apply (k : ℤ) (u : ℂ × ℂ) : ((LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) ^ k) u = u ∨ ((LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) ^ k) u = -u := by
  induction k generalizing u with
  | zero => left; rfl
  | succ n ih =>
    rw [zpow_add_one, LinearEquiv.mul_apply, LinearEquiv.neg_apply]
    rcases ih (-u) with h | h
    · right; exact h
    · left; rw [h, neg_neg]
  | pred n ih =>
    have e : ((LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))⁻¹) u = -u := rfl
    rw [zpow_sub_one, LinearEquiv.mul_apply, e]
    rcases ih (-u) with h | h
    · right; exact h
    · left; rw [h, neg_neg]

omit H in
theorem K_form {κ c : ℂ} (hκ : κ ≠ 0) (hc : c = κ + κ⁻¹) (k : ℤ) (u : ℂ × ℂ) : κ * ((Keq c ^ k) u).1 + ((Keq c ^ k) u).2 = κ ^ k * (κ * u.1 + u.2) := by
  have h1 : ∀ u : ℂ × ℂ, κ * (Keq c u).1 + (Keq c u).2 = κ * (κ * u.1 + u.2) := fun u => by
    rw [Keq_apply, hc]; dsimp only; field_simp; ring
  induction k generalizing u with
  | zero => rw [zpow_zero, zpow_zero, le_one, one_mul]
  | succ n ih => rw [zpow_add_one, LinearEquiv.mul_apply, ih, h1, zpow_add_one₀ hκ]; ring
  | pred n ih =>
    have h2 := h1 ((Keq c)⁻¹ u)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, le_one] at h2
    rw [zpow_sub_one, LinearEquiv.mul_apply, ih, h2, zpow_sub_one₀ hκ]; field_simp

omit H in
theorem S_form {κ : ℂ} (hκ : κ * κ = -1) (k : ℤ) (u : ℂ × ℂ) : ((Seq ^ k) u).1 + κ * ((Seq ^ k) u).2 = κ ^ k * (u.1 + κ * u.2) := by
  have h0 : κ ≠ 0 := fun h => by rw [h, mul_zero] at hκ; norm_num at hκ
  have h1 : ∀ u : ℂ × ℂ, (Seq u).1 + κ * (Seq u).2 = κ * (u.1 + κ * u.2) := fun u => by
    rw [Seq_apply]; dsimp only; linear_combination -u.2 * hκ
  induction k generalizing u with
  | zero => rw [zpow_zero, zpow_zero, le_one, one_mul]
  | succ n ih => rw [zpow_add_one, LinearEquiv.mul_apply, ih, h1, zpow_add_one₀ h0]; ring
  | pred n ih =>
    have h2 := h1 (Seq⁻¹ u)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, le_one] at h2
    rw [zpow_sub_one, LinearEquiv.mul_apply, ih, h2, zpow_sub_one₀ h0]; field_simp

omit H in
theorem eta_im {m : ℕ} (hm : 3 ≤ m) : 0 < (eta m).im := by
  unfold eta
  rw [Complex.exp_ofReal_mul_I_im]
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))

omit H in
theorem eta_inv_im {m : ℕ} (hm : 3 ≤ m) : ((eta m)⁻¹).im < 0 := by
  rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (neg_lt_zero.2 (eta_im hm)) (Complex.normSq_pos.2 (eta_ne m))

end CLRANK2

namespace CLRANK2

open CLCHART (Hhalf mem_Hhalf)

open Topology Filter

variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)

include H

omit H in
theorem K_ext {m : ℕ} (hm : 3 ≤ m) {u v : ℂ × ℂ} (h1 : eta m * u.1 + u.2 = eta m * v.1 + v.2) (h2 : (eta m)⁻¹ * u.1 + u.2 = (eta m)⁻¹ * v.1 + v.2) : u = v := by
  have h3 : eta m - (eta m)⁻¹ ≠ 0 := fun h => by
    have := congrArg Complex.im h
    rw [Complex.sub_im, Complex.zero_im] at this
    have a := eta_im hm; have b := eta_inv_im hm; linarith
  have h4 : u.1 = v.1 := mul_left_cancel₀ h3 (by linear_combination h1 - h2)
  exact Prod.ext h4 (by rw [h4] at h1; exact add_left_cancel h1)

omit H in
theorem S_ext {u v : ℂ × ℂ} (h1 : u.1 + Complex.I * u.2 = v.1 + Complex.I * v.2) (h2 : u.1 + -Complex.I * u.2 = v.1 + -Complex.I * v.2) : u = v := by
  have h4 : u.1 = v.1 := mul_left_cancel₀ (two_ne_zero (α := ℂ)) (by linear_combination h1 + h2)
  exact Prod.ext h4 (mul_left_cancel₀ Complex.I_ne_zero (by rw [h4] at h1; exact add_left_cancel h1))

theorem cont_W (t : ZMod (m + 2)) (s : ℂ) : Continuous fun p => W t (act s p) := (H.ind t).continuous.comp (H.cont.comp (continuous_const.prodMk continuous_id))

end CLRANK2

namespace CLRANK2

open CLCHART (Hhalf mem_Hhalf)

open Topology Filter

theorem K_pow_mem {m : ℕ} (hm : 3 ≤ m) (j : ℤ) (u : ℂ × ℂ) : ((Real.sin (Real.pi / m) : ℝ) : ℂ) • (Keq (cc m) ^ j) u =
    (((Real.sin ((j + 1) * (Real.pi / m)) : ℝ) : ℂ) * u.1 + ((Real.sin (j * (Real.pi / m)) : ℝ) : ℂ) * u.2,
      -(((Real.sin (j * (Real.pi / m)) : ℝ) : ℂ) * u.1) - ((Real.sin ((j - 1) * (Real.pi / m)) : ℝ) : ℂ) * u.2) := by
  set x := Real.pi / m with hx
  have rec1 : ∀ y : ℝ, Real.sin (y + x) + Real.sin (y - x) = cc m * Real.sin y := fun y => by
    unfold cc; rw [← hx, Real.sin_add, Real.sin_sub]; ring
  have rc : ∀ y : ℝ, ((Real.sin (y + x) : ℝ) : ℂ) + ((Real.sin (y - x) : ℝ) : ℂ) = (cc m : ℂ) * ((Real.sin y : ℝ) : ℂ) := fun y => by exact_mod_cast rec1 y
  induction j generalizing u with
  | zero =>
    rw [zpow_zero, le_one]
    refine Prod.ext ?_ ?_ <;> simp
  | succ n ih =>
    have h1 := rc (((n : ℤ) : ℝ) * x)
    have h2 := rc ((((n : ℤ) : ℝ) + 1) * x)
    rw [zpow_add_one, LinearEquiv.mul_apply, ih, Keq_apply]
    rw [show ((n : ℤ) : ℝ) * x + x = (((n : ℤ) : ℝ) + 1) * x by ring, show ((n : ℤ) : ℝ) * x - x = (((n : ℤ) : ℝ) - 1) * x by ring] at h1
    rw [show (((n : ℤ) : ℝ) + 1) * x + x = (((n : ℤ) : ℝ) + 1 + 1) * x by ring, show (((n : ℤ) : ℝ) + 1) * x - x = ((n : ℤ) : ℝ) * x by ring] at h2
    rw [show ((((n : ℤ) + 1 : ℤ) : ℝ) - 1) * x = ((n : ℤ) : ℝ) * x by push_cast; ring, Int.cast_add, Int.cast_one]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · linear_combination -u.1 * h2
    · linear_combination u.1 * h1
  | pred n ih =>
    have h1 := rc (((-(n : ℤ) : ℤ) : ℝ) * x)
    have h2 := rc ((((-(n : ℤ) : ℤ) : ℝ) - 1) * x)
    rw [zpow_sub_one, LinearEquiv.mul_apply, ih, Keq_symm]
    rw [show ((-(n : ℤ) : ℤ) : ℝ) * x + x = (((-(n : ℤ) : ℤ) : ℝ) + 1) * x by ring, show ((-(n : ℤ) : ℤ) : ℝ) * x - x = (((-(n : ℤ) : ℤ) : ℝ) - 1) * x by ring] at h1
    rw [show (((-(n : ℤ) : ℤ) : ℝ) - 1) * x + x = ((-(n : ℤ) : ℤ) : ℝ) * x by ring, show (((-(n : ℤ) : ℤ) : ℝ) - 1) * x - x = (((-(n : ℤ) : ℤ) : ℝ) - 1 - 1) * x by ring] at h2
    rw [show (((-(n : ℤ) - 1 : ℤ) : ℝ) + 1) * x = ((-(n : ℤ) : ℤ) : ℝ) * x by push_cast; ring, show ((-(n : ℤ) - 1 : ℤ) : ℝ) = ((-(n : ℤ) : ℤ) : ℝ) - 1 by push_cast; ring]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · linear_combination -u.2 * h1
    · linear_combination u.2 * h2

theorem sin_step {m : ℕ} (hm : 3 ≤ m) (j : ℤ) : 0 ≤ Real.sin (j * (Real.pi / m)) * Real.sin ((j + 1) * (Real.pi / m)) ∧ (Real.sin (j * (Real.pi / m)) = 0 → Real.sin ((j + 1) * (Real.pi / m)) ≠ 0) := by
  have hpi := Real.pi_pos
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < Real.pi / m := by positivity
  have hx' : Real.pi / m < Real.pi := div_lt_self hpi (by linarith)
  have hmx : (m : ℝ) * (Real.pi / m) = Real.pi := by field_simp
  constructor
  · set q := j / (m : ℤ) with hq
    set r := j % (m : ℤ) with hr
    have e : j = q * m + r := by rw [hq, hr]; have := Int.mul_ediv_add_emod j m; linarith
    have r0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have r1 : r < m := Int.emod_lt_of_pos _ (by omega)
    have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
    have r1' : (r : ℝ) + 1 ≤ m := by exact_mod_cast r1
    have e1 : (j : ℝ) * (Real.pi / m) = r * (Real.pi / m) + q * Real.pi := by rw [e]; push_cast; linear_combination (q : ℝ) * hmx
    have e2 : ((j : ℝ) + 1) * (Real.pi / m) = (r + 1) * (Real.pi / m) + q * Real.pi := by linear_combination e1
    rw [e1, e2, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi]
    have a1 : 0 ≤ Real.sin (r * (Real.pi / m)) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have a2 : 0 ≤ Real.sin ((r + 1) * (Real.pi / m)) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have a3 : ((-1 : ℝ) ^ q) * (-1) ^ q = 1 := by rw [← mul_zpow]; norm_num
    calc (0 : ℝ) ≤ Real.sin (r * (Real.pi / m)) * Real.sin ((r + 1) * (Real.pi / m)) := mul_nonneg a1 a2
      _ = _ := by linear_combination -(Real.sin (r * (Real.pi / m)) * Real.sin ((r + 1) * (Real.pi / m))) * a3
  · intro h h'
    rw [add_mul, one_mul, Real.sin_add, h, zero_mul, zero_add] at h'
    have h1 := Real.sin_pos_of_pos_of_lt_pi hx hx'
    have h2 : Real.cos (j * (Real.pi / m)) = 0 := (mul_eq_zero.1 h').resolve_right h1.ne'
    have h3 := Real.sin_sq_add_cos_sq (j * (Real.pi / m))
    rw [h, h2] at h3; norm_num at h3

theorem H_comb {a b : ℂ} (ha : a ∈ Hhalf) (hb : b ∈ Hhalf) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x = 0 → y ≠ 0) : (x : ℂ) * a + (y : ℂ) * b ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.zero_re] at h1
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.zero_im] at h2
  have ia : 0 ≤ a.im := (mem_H.1 ha).elim le_of_lt fun h => h.1.ge
  have ib : 0 ≤ b.im := (mem_H.1 hb).elim le_of_lt fun h => h.1.ge
  have pa := mul_nonneg hx ia
  have pb := mul_nonneg hy ib
  have za : x * a.im = 0 := by linarith
  have zb : y * b.im = 0 := by linarith
  have ka : 0 < x → 0 < x * a.re := fun h => mul_pos h (((mem_H.1 ha).resolve_left (by rw [(mul_eq_zero.1 za).resolve_left h.ne']; exact lt_irrefl _)).2)
  have kb : 0 < y → 0 < y * b.re := fun h => mul_pos h (((mem_H.1 hb).resolve_left (by rw [(mul_eq_zero.1 zb).resolve_left h.ne']; exact lt_irrefl _)).2)
  rcases hx.eq_or_lt with h3 | h3
  · have := kb (lt_of_le_of_ne hy (Ne.symm (h h3.symm))); rw [← h3] at h1; linarith
  · have h4 := ka h3
    rcases hy.eq_or_lt with h5 | h5
    · rw [← h5] at h1; linarith
    · have := kb h5; linarith

theorem Seq_pow (j : ℤ) (u : ℂ × ℂ) : ((Seq ^ j) u).1 = u.1 ∨ ((Seq ^ j) u).1 = -u.1 ∨ ((Seq ^ j) u).1 = u.2 ∨ ((Seq ^ j) u).1 = -u.2 := by
  induction j generalizing u with
  | zero => left; rfl
  | succ n ih => rw [zpow_add_one, LinearEquiv.mul_apply]; rcases ih (Seq u) with h | h | h | h <;> rw [h, Seq_apply] <;> simp
  | pred n ih => rw [zpow_sub_one, LinearEquiv.mul_apply]; rcases ih (Seq⁻¹ u) with h | h | h | h <;> rw [h, Seq_symm] <;> simp

theorem mS_ne {m : ℕ} (hm : 3 ≤ m) (j : ℝ) (k : ℤ) {u : ℂ × ℂ} (hu : u ∈ HH2) : ((mS m j ^ k) u).1 ≠ 0 := by
  obtain ⟨a1, a2⟩ := HH2_ne hu
  unfold mS
  split_ifs
  · intro h
    have h1 := congrArg Prod.fst (K_pow_mem hm k u)
    simp only [Prod.smul_fst, smul_eq_mul, h, mul_zero] at h1
    obtain ⟨h2, h3⟩ := sin_step hm k
    rcases le_or_gt 0 (Real.sin (k * (Real.pi / m))) with h4 | h4
    · rcases le_or_gt 0 (Real.sin ((k + 1) * (Real.pi / m))) with h5 | h5
      · exact H_comb hu.1 hu.2 h5 h4 (fun h6 h7 => h3 h7 h6) h1.symm
      · have h6 : Real.sin (k * (Real.pi / m)) = 0 := by nlinarith
        refine H_comb hu.1 hu.2 (x := -Real.sin ((k + 1) * (Real.pi / m))) (y := 0) (by linarith) le_rfl (fun h => absurd h (by linarith)) ?_
        rw [h6] at h1; push_cast at h1 ⊢; linear_combination h1
    · have h5 : Real.sin ((k + 1) * (Real.pi / m)) ≤ 0 := by nlinarith
      refine H_comb hu.1 hu.2 (x := -Real.sin ((k + 1) * (Real.pi / m))) (y := -Real.sin (k * (Real.pi / m))) (by linarith) (by linarith) (fun _ => by linarith) ?_
      push_cast at h1 ⊢; linear_combination h1
  · rcases Seq_pow k u with h | h | h | h <;> rw [h]
    · exact a1
    · exact neg_ne_zero.2 a1
    · exact a2
    · exact neg_ne_zero.2 a2
  · rcases neg_zpow_apply k u with h | h <;> rw [h]
    · exact a1
    · rw [Prod.fst_neg]; exact neg_ne_zero.2 a1

theorem eta_pow (m : ℕ) (hm : m ≠ 0) : eta m ^ (2 * m) = 1 := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  unfold eta; rw [← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]; congr 1; push_cast; field_simp

theorem mS_per {m : ℕ} (hm : 3 ≤ m) (j : ℝ) : mS m j ^ (4 * m) = 1 := by
  have h0 := eta_ne m
  have h1 := eta_pow m (by omega)
  unfold mS
  split_ifs
  · refine LinearEquiv.ext fun u => K_ext hm ?_ ?_
    · have := K_form h0 (eta_cc m) ((4 * m : ℕ) : ℤ) u
      rw [zpow_natCast, zpow_natCast, show 4 * m = 2 * m * 2 by ring, pow_mul (eta m), h1, one_pow, one_mul] at this
      rw [show 4 * m = 2 * m * 2 by ring]; exact this
    · have := K_form (inv_ne_zero h0) (c := (cc m : ℂ)) (by rw [eta_cc, inv_inv, add_comm]) ((4 * m : ℕ) : ℤ) u
      rw [zpow_natCast, zpow_natCast, show 4 * m = 2 * m * 2 by ring, pow_mul (eta m)⁻¹, inv_pow, h1, inv_one, one_pow, one_mul] at this
      rw [show 4 * m = 2 * m * 2 by ring]; exact this
  · refine LinearEquiv.ext fun u => S_ext ?_ ?_
    · have := S_form Complex.I_mul_I ((4 * m : ℕ) : ℤ) u
      rw [zpow_natCast, zpow_natCast, pow_mul Complex.I, Complex.I_pow_four, one_pow, one_mul] at this
      exact this
    · have := S_form (κ := -Complex.I) (by rw [neg_mul_neg, Complex.I_mul_I]) ((4 * m : ℕ) : ℤ) u
      rw [zpow_natCast, zpow_natCast, pow_mul (-Complex.I), Even.neg_pow (by decide), Complex.I_pow_four, one_pow, one_mul] at this
      exact this
  · refine LinearEquiv.ext fun u => ?_
    have e : (LinearEquiv.neg ℂ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) ^ 2 = 1 := LinearEquiv.ext fun u => by rw [pow_two, LinearEquiv.mul_apply, LinearEquiv.neg_apply, LinearEquiv.neg_apply, neg_neg, le_one]
    rw [show 4 * m = 2 * (2 * m) by ring, pow_mul, e, one_pow]

theorem mS_mod {m : ℕ} (hm : 3 ≤ m) (j : ℝ) (k : ℤ) {N : ℕ} (hN : 4 * m ∣ N) (hN0 : N ≠ 0) : mS m j ^ k = mS m j ^ (k % N).toNat := by
  obtain ⟨l, rfl⟩ := hN
  have h1 : ((k % ((4 * m * l : ℕ) : ℤ)).toNat : ℤ) = k % ((4 * m * l : ℕ) : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN0))
  rw [← zpow_natCast, h1]
  conv_lhs => rw [← Int.mul_ediv_add_emod k ((4 * m * l : ℕ) : ℤ)]
  rw [zpow_add, zpow_mul, zpow_natCast, pow_mul, mS_per hm, one_pow, one_zpow, one_mul]

/-- the coordinates of the images of the points near a point of `H × H` are bounded from below -/
theorem mS_low {m : ℕ} (hm : 3 ≤ m) {v : ℂ × ℂ} (hv : v ∈ HH2) : ∃ δ > 0, ∀ᶠ u in 𝓝 v, ∀ k : ℤ, δ ≤ ‖((mS m (J u) ^ k) u).1‖ := by
  have one : ∀ j : ℝ, ∃ δ > 0, ∀ᶠ u in 𝓝 v, ∀ k : ℤ, δ ≤ ‖((mS m j ^ k) u).1‖ := fun j => by
    have hc : ∀ n : ℕ, Continuous fun u : ℂ × ℂ => ‖((mS m j ^ n) u).1‖ := fun n =>
      (continuous_fst.comp ((mS m j ^ n : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)).continuous_of_finiteDimensional).norm
    have hpos : ∀ n : ℕ, 0 < ‖((mS m j ^ n) v).1‖ := fun n => norm_pos_iff.2 (by have := mS_ne hm j (n : ℤ) hv; rwa [zpow_natCast] at this)
    have hne : (Finset.range (4 * m)).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
    obtain ⟨n0, -, hn0⟩ := Finset.exists_min_image (Finset.range (4 * m)) (fun n => ‖((mS m j ^ n) v).1‖) hne
    refine ⟨‖((mS m j ^ n0) v).1‖ / 2, half_pos (hpos n0), ?_⟩
    have h1 : ∀ᶠ u in 𝓝 v, ∀ n ∈ Finset.range (4 * m), ‖((mS m j ^ n0) v).1‖ / 2 < ‖((mS m j ^ n) u).1‖ := by
      rw [Filter.eventually_all_finset]
      intro n hn
      exact (hc n).continuousAt.eventually_const_lt ((half_lt_self (hpos n0)).trans_le (hn0 n hn))
    filter_upwards [h1] with u hu k
    rw [mS_mod hm j k (N := 4 * m) dvd_rfl (by omega)]
    refine (hu _ (Finset.mem_range.2 ?_)).le
    have := Int.emod_lt_of_pos k (b := ((4 * m : ℕ) : ℤ)) (by omega)
    have h2 := Int.emod_nonneg k (b := ((4 * m : ℕ) : ℤ)) (by omega)
    omega
  obtain ⟨d1, h1, e1⟩ := one (-1)
  obtain ⟨d2, h2, e2⟩ := one 0
  obtain ⟨d3, h3, e3⟩ := one 1
  refine ⟨min d1 (min d2 d3), lt_min h1 (lt_min h2 h3), ?_⟩
  filter_upwards [e1, e2, e3] with u a1 a2 a3 k
  rcases lt_trichotomy (J u) 0 with h | h | h
  · have : mS m (J u) = mS m (-1) := by unfold mS; rw [if_pos h, if_pos (by norm_num)]
    rw [this]; exact (min_le_left _ _).trans (a1 k)
  · rw [h]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (a2 k))
  · have : mS m (J u) = mS m 1 := by unfold mS; rw [if_neg (not_lt.2 h.le), if_pos h, if_neg (by norm_num), if_pos (by norm_num)]
    rw [this]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (a3 k))

variable {S : Type} [TopologicalSpace S] {m : ℕ} {W : ZMod (m + 2) → S → ℂ × ℂ} {act : ℂ → S → S} (H : ChartRules S m W act)

include H

theorem quarterE {t : ZMod (m + 2)} {p : S} (hp : W t p ∈ HH2) {ρ σ α β : ℝ} (e : W t p = (pl ρ α, pl σ β)) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    W t (act ((θ : ℂ) * Complex.I) p) = (pl ρ (α + θ), pl σ (β + θ)) := by
  rw [H.quarter t p hp θ ⟨h0, h1⟩, e]; exact Prod.ext (pl_rot _ _ _) (pl_rot _ _ _)

/-- near each point of `S` the first coordinates in the charts are bounded from below -/
theorem low (p₀ : S) : ∃ δ > 0, ∀ᶠ p in 𝓝 p₀, ∀ t, W t p ∈ HH2 → δ ≤ ‖(W t p).1‖ := by
  have hpi := Real.pi_pos
  obtain ⟨t', ht⟩ := H.ex p₀
  obtain ⟨ρ, α, hρ, hα, hα', e1⟩ := exists_pl ht.1
  obtain ⟨σ, β, hσ, hβ, hβ', e2⟩ := exists_pl ht.2
  have e : W t' p₀ = (pl ρ α, pl σ β) := Prod.ext e1 e2
  set θ := (Real.pi - max α β) / 2 with hθ
  have l1 := le_max_left α β
  have l2 := le_max_right α β
  have l3 : max α β < Real.pi := max_lt hα' hβ'
  have hθ0 : 0 < θ := by linarith
  have e3 := quarterE H ht e hθ0.le (by linarith)
  have hin : 0 < (W t' (act ((θ : ℂ) * Complex.I) p₀)).1.im ∧ 0 < (W t' (act ((θ : ℂ) * Complex.I) p₀)).2.im := by
    rw [e3, pl_im, pl_im]
    exact ⟨mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)), mul_pos hσ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩
  have hv : W t' (act ((θ : ℂ) * Complex.I) p₀) ∈ HH2 := ⟨mem_H.2 (Or.inl hin.1), mem_H.2 (Or.inl hin.2)⟩
  obtain ⟨δ, hδ, h1⟩ := mS_low H.hm hv
  have cA := (cont_W H t' ((θ : ℂ) * Complex.I)).continuousAt (x := p₀)
  have h2 : {u : ℂ × ℂ | 0 < u.1.im ∧ 0 < u.2.im} ∈ 𝓝 (W t' (act ((θ : ℂ) * Complex.I) p₀)) :=
    ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))).mem_nhds hin
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [cA.eventually h1, cA h2] with p a1 a2 t hp
  obtain ⟨k, b1, b2⟩ := orbit_all H t p hp θ
  have b3 := H.uniq _ _ _ (by rw [b1]; exact b2) (show W t' _ ∈ HH2 from ⟨mem_H.2 (Or.inl a2.1), mem_H.2 (Or.inl a2.2)⟩)
  rw [b3] at b1
  have a3 := a1 (-k)
  rw [b1, J_smul, J_zpow, map_smul, ← LinearEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, le_one, Prod.smul_fst, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at a3
  exact a3

end CLRANK2
