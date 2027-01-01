/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SclCoeff

@[expose] public section

/-!
# Two normal forms with an `A₃` point

HAND PROOF. `IsA3At F x` says that near `x` the function is `z_j⁴ + ∑ z_i²` for `dim - 1` analytic functions `z_i` that are 0 at `x`, with independent differentials that are 0 on the line of `x`. (1) `a3_of`: the same with analytic factors that are not 0 at `x` is enough: take analytic square roots of the factors, and a fourth root for the term of order four, and put them into the `z_i`; at `x` the differentials only change by nonzero numbers. (2) `form1`: for `u₀² A + u₀ u₁² B + ∑ u_i² c_i` complete the square: with `w = u₀ + (B/2A) u₁²` the form is `A w² - (B²/4A) u₁⁴ + ∑ u_i² c_i`. The differential of `w` at `x`
is that of `u₀`, because `u₁(x) = 0` (`fd_corr`). So (1) applies. (3) `form2`: for `u₀u₂ A + u₀u₁² B + u₂u₁² D + ∑ u_i² c_i` take the half sum and the half difference of `u₀` and `u₂` as new coordinates, and complete two squares; the coefficient of `u₁⁴` is then `-BD/A`, which is not 0 at `x`. So (1) applies again.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Matrix Topology Filter

section def_

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- `F` has an `A₃` point at the line `ℂx`: near `x` it is `z_j ^ 4 + ∑_{i ≠ j} z_i ^ 2` for `dim V - 1` analytic functions `z_i`, 0 at `x`, whose differentials at `x` are linearly independent and vanish on the line `ℂx` -/
def IsA3At (F : V → ℂ) (x : V) : Prop :=
  ∃ (k : ℕ) (z : Fin k → V → ℂ) (j : Fin k), 2 ≤ k ∧ k + 1 = Module.finrank ℂ V ∧ (∀ i, AnalyticAt ℂ (z i) x ∧ z i x = 0 ∧ fderiv ℂ (z i) x x = 0) ∧
    LinearIndependent ℂ (fun i => fderiv ℂ (z i) x) ∧ ∀ᶠ y in 𝓝 x, F y = z j y ^ 4 + ∑ i ∈ Finset.univ.erase j, z i y ^ 2

/-- an analytic square root of a function that is not 0 at the point -/
theorem root_ex {a : V → ℂ} {x : V} (ha : AnalyticAt ℂ a x) (h0 : a x ≠ 0) : ∃ r : V → ℂ, AnalyticAt ℂ r x ∧ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y ^ 2 = a y := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a x) (n := 2) (by norm_num)
  have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by rw [← hc]; norm_num)
  have h1 : AnalyticAt ℂ (fun y => a y / a x) x := ha.div analyticAt_const h0
  have h2 : AnalyticAt ℂ (fun y => Complex.log (a y / a x)) x := h1.clog (by rw [div_self h0]; exact Complex.one_mem_slitPlane)
  refine ⟨fun y => c * Complex.exp (Complex.log (a y / a x) / 2), analyticAt_const.mul (h2.div analyticAt_const two_ne_zero).cexp, mul_ne_zero hc0 (Complex.exp_ne_zero _), ?_⟩
  filter_upwards [ha.continuousAt.eventually_ne h0] with y hy
  rw [mul_pow, ← Complex.exp_nat_mul, hc]
  have : ((2 : ℕ) : ℂ) * (Complex.log (a y / a x) / 2) = Complex.log (a y / a x) := by push_cast; ring
  rw [this, Complex.exp_log (div_ne_zero hy h0), mul_div_cancel₀ _ h0]

theorem a3_of {τ : Type} [Fintype τ] [DecidableEq τ] {F : V → ℂ} {x : V} (w c : τ → V → ℂ) (j : τ) (h2 : 2 ≤ Fintype.card τ) (hk : Fintype.card τ + 1 = Module.finrank ℂ V)
    (hw : ∀ i, AnalyticAt ℂ (w i) x) (hw0 : ∀ i, w i x = 0) (hwx : ∀ i, fderiv ℂ (w i) x x = 0) (hli : LinearIndependent ℂ fun i => fderiv ℂ (w i) x)
    (hc : ∀ i, AnalyticAt ℂ (c i) x) (hc0 : ∀ i, c i x ≠ 0) (hF : ∀ᶠ y in 𝓝 x, F y = c j y * w j y ^ 4 + ∑ i ∈ Finset.univ.erase j, c i y * w i y ^ 2) : IsA3At F x := by
  have hr : ∀ i, ∃ r : V → ℂ, AnalyticAt ℂ r x ∧ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (if i = j then r y ^ 4 else r y ^ 2) = c i y := by
    intro i
    obtain ⟨r, h1, h2, h3⟩ := root_ex (hc i) (hc0 i)
    by_cases hi : i = j
    · obtain ⟨r', h1', h2', h3'⟩ := root_ex h1 h2
      refine ⟨r', h1', h2', ?_⟩
      filter_upwards [h3, h3'] with y hy hy'
      rw [if_pos hi, ← hy, ← hy']; ring
    · refine ⟨r, h1, h2, ?_⟩
      filter_upwards [h3] with y hy
      rw [if_neg hi, hy]
  choose r hr1 hr2 hr3 using hr
  let e := Fintype.equivFin τ
  have hd : ∀ i, fderiv ℂ (fun y => r i y * w i y) x = r i x • fderiv ℂ (w i) x := by
    intro i
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_fun_mul (hr1 i).differentiableAt (hw i).differentiableAt]
    simp [hw0]
  refine ⟨Fintype.card τ, fun a y => r (e.symm a) y * w (e.symm a) y, e j, h2, hk, fun a => ⟨(hr1 _).mul (hw _), by simp [hw0], ?_⟩, ?_, ?_⟩
  · rw [hd]; simp [hwx]
  · have h1 : LinearIndependent ℂ fun i => fderiv ℂ (fun y => r i y * w i y) x := by
      have h3 : (fun i => fderiv ℂ (fun y => r i y * w i y) x) = (fun i => Units.mk0 (r i x) (hr2 i)) • fun i => fderiv ℂ (w i) x := by funext i; rw [hd]; rfl
      rw [h3]; exact hli.units_smul _
    exact h1.comp _ e.symm.injective
  · filter_upwards [hF, eventually_all.2 hr3] with y h1 h3
    rw [h1, Equiv.symm_apply_apply, mul_pow]
    have h4 := h3 j
    rw [if_pos rfl] at h4
    rw [h4]
    congr 1
    refine Finset.sum_nbij' e e.symm (by simp) (by simp [Equiv.symm_apply_eq]) (by simp) (by simp) fun i hi => ?_
    have h5 := h3 i
    rw [if_neg (Finset.ne_of_mem_erase hi)] at h5
    rw [Equiv.symm_apply_apply, mul_pow, h5]

end def_

variable {s : ℕ}

theorem ev_an (P : PS s) (x : Fin s → ℂ) : AnalyticAt ℂ (fun y => eval y P) x := AnalyticOnNhd.eval_mvPolynomial P x (Set.mem_univ x)

theorem ev_fd (P : PS s) (x v : Fin s → ℂ) : fderiv ℂ (fun y : Fin s → ℂ => eval y P) x v = gr P x ⬝ᵥ v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : gr (C a : PS s) x = 0 := by funext l; simp [gr]
    rw [this]; simp
  | add p q hp hq =>
    have : (fun y : Fin s → ℂ => eval y (p + q)) = fun y => eval y p + eval y q := by funext y; simp
    rw [this, fderiv_fun_add (ev_an p x).differentiableAt (ev_an q x).differentiableAt, ContinuousLinearMap.add_apply, hp, hq, gr_add, add_dotProduct]
  | mul_X p i hp =>
    have : (fun y : Fin s → ℂ => eval y (p * X i)) = fun y => eval y p * y i := by funext y; simp
    have h2 : fderiv ℂ (fun y : Fin s → ℂ => y i) x v = v i := by
      have : (fun y : Fin s → ℂ => y i) = (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s => ℂ) i) := rfl
      rw [this, ContinuousLinearMap.fderiv]; rfl
    rw [this, fderiv_fun_mul (ev_an p x).differentiableAt (by fun_prop), ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hp, h2, gr_mul,
      add_dotProduct, smul_dotProduct, smul_dotProduct]
    have h3 : gr (X i : PS s) x ⬝ᵥ v = v i := by
      have : gr (X i : PS s) x = Pi.single i 1 := by
        funext l
        by_cases h : l = i
        · subst h; simp [gr]
        · simp [gr, pderiv_X, Pi.single_apply, h, Ne.symm h]
      rw [this, single_dotProduct, one_mul]
    rw [h3, eval_X]

/-- the vector of the partial derivatives as a linear form -/
def toD : (Fin s → ℂ) →ₗ[ℂ] ((Fin s → ℂ) →L[ℂ] ℂ) where
  toFun a := LinearMap.toContinuousLinearMap (dotProductBilin ℂ ℂ a)
  map_add' a b := by ext; simp
  map_smul' a b := by ext; simp

theorem toD_apply (a v : Fin s → ℂ) : toD a v = a ⬝ᵥ v := rfl

theorem toD_inj : Function.Injective (toD (s := s)) := by
  intro a b h
  exact dotProduct_eq a b fun v => by rw [← toD_apply, ← toD_apply, h]

theorem ev_fd' (P : PS s) (x : Fin s → ℂ) : fderiv ℂ (fun y : Fin s → ℂ => eval y P) x = toD (gr P x) := ContinuousLinearMap.ext fun v => ev_fd P x v

section forms

variable {τ : Type} [Fintype τ] [DecidableEq τ] {x : Fin s → ℂ} (u : τ → PS s) (hk : Fintype.card τ + 1 = s) (hu0 : ∀ i, eval x (u i) = 0) (hux : ∀ i, gr (u i) x ⬝ᵥ x = 0) (hli : LinearIndependent ℂ fun i => gr (u i) x)

include hu0 in
theorem fd_corr {a : (Fin s → ℂ) → ℂ} (ha : AnalyticAt ℂ a x) (i : τ) : fderiv ℂ (fun y => a y * eval y (u i) ^ 2) x = 0 ∧ DifferentiableAt ℂ (fun y => a y * eval y (u i) ^ 2) x := by
  have h1 : DifferentiableAt ℂ (fun y => eval y (u i) ^ 2) x := ((ev_an (u i) x).pow 2).differentiableAt
  refine ⟨ContinuousLinearMap.ext fun v => ?_, ha.differentiableAt.mul h1⟩
  rw [fderiv_fun_mul ha.differentiableAt h1, fderiv_fun_pow 2 (ev_an (u i) x).differentiableAt]
  simp [hu0]

include hk hu0 hux hli in
/-- **Lemma 4.** `u₀²A + u₀u₁²B + ∑ u_i²c_i` has an `A₃` point at `x` -/
theorem form1 (i0 i1 : τ) (h01 : i0 ≠ i1) (A B : PS s) (c : τ → PS s) (hA : eval x A ≠ 0) (hB : eval x B ≠ 0) (hc : ∀ i, i ≠ i0 → i ≠ i1 → eval x (c i) ≠ 0) :
    IsA3At (fun y : Fin s → ℂ => eval y (u i0 ^ 2 * A + u i0 * u i1 ^ 2 * B + ∑ i ∈ (Finset.univ.erase i1).erase i0, u i ^ 2 * c i)) x := by
  have aA := ev_an A x
  have aB := ev_an B x
  let b : (Fin s → ℂ) → ℂ := fun y => eval y B / (2 * eval y A)
  have ab : AnalyticAt ℂ b x := aB.div (analyticAt_const.mul aA) (mul_ne_zero two_ne_zero hA)
  let w : τ → (Fin s → ℂ) → ℂ := fun i y => if i = i0 then eval y (u i0) + b y * eval y (u i1) ^ 2 else eval y (u i)
  let c' : τ → (Fin s → ℂ) → ℂ := fun i y => if i = i0 then eval y A else if i = i1 then -(eval y B ^ 2 / (4 * eval y A)) else eval y (c i)
  have hfd : ∀ i, fderiv ℂ (w i) x = toD (gr (u i) x) := by
    intro i
    by_cases hi : i = i0
    · subst hi
      have : w i = fun y => eval y (u i) + b y * eval y (u i1) ^ 2 := by funext y; simp [w]
      rw [this, fderiv_fun_add (ev_an _ x).differentiableAt (fd_corr u hu0 ab i1).2, (fd_corr u hu0 ab i1).1, add_zero, ev_fd']
    · have : w i = fun y => eval y (u i) := by funext y; simp [w, hi]
      rw [this, ev_fd']
  refine a3_of w c' i1 ?_ (by rw [hk, Module.finrank_fin_fun]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Fintype.one_lt_card_iff.2 ⟨i0, i1, h01⟩
  · intro i
    by_cases hi : i = i0
    · have : w i = fun y => eval y (u i0) + b y * eval y (u i1) ^ 2 := by funext y; simp [w, hi]
      rw [this]; exact (ev_an _ x).add (ab.mul ((ev_an _ x).pow 2))
    · have : w i = fun y => eval y (u i) := by funext y; simp [w, hi]
      rw [this]; exact ev_an _ x
  · intro i; by_cases hi : i = i0 <;> simp [w, hi, hu0]
  · intro i; rw [hfd, toD_apply, hux]
  · have : (fun i => fderiv ℂ (w i) x) = fun i => toD (gr (u i) x) := funext hfd
    rw [this]; exact hli.map' toD (LinearMap.ker_eq_bot.2 toD_inj)
  · intro i
    by_cases hi : i = i0
    · have : c' i = fun y => eval y A := by funext y; simp [c', hi]
      rw [this]; exact aA
    by_cases hi' : i = i1
    · have : c' i = fun y => -(eval y B ^ 2 / (4 * eval y A)) := by funext y; simp [c', hi', h01.symm]
      rw [this]; exact ((aB.pow 2).div (analyticAt_const.mul aA) (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hA)).neg
    · have : c' i = fun y => eval y (c i) := by funext y; simp [c', hi, hi']
      rw [this]; exact ev_an _ x
  · intro i
    by_cases hi : i = i0
    · simpa [c', hi] using hA
    by_cases hi' : i = i1
    · simp only [c', hi', h01.symm, if_true, if_false]
      exact neg_ne_zero.2 (div_ne_zero (pow_ne_zero 2 hB) (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hA))
    · simpa [c', hi, hi'] using hc i hi hi'
  · filter_upwards [aA.continuousAt.eventually_ne hA] with y hy
    rw [← Finset.add_sum_erase (Finset.univ.erase i1) _ (Finset.mem_erase.2 ⟨h01, Finset.mem_univ i0⟩)]
    have h1 : ∑ i ∈ (Finset.univ.erase i1).erase i0, c' i y * w i y ^ 2 = ∑ i ∈ (Finset.univ.erase i1).erase i0, eval y (u i) ^ 2 * eval y (c i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h2 := Finset.ne_of_mem_erase hi
      have h3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp only [c', w, h2, h3, if_false]; ring
    rw [h1, map_add, map_add, map_sum]
    simp only [map_mul, map_pow, c', w, b, h01.symm, if_true, if_false]
    field_simp
    ring

include hk hu0 hux hli in
/-- the form of 4.2 (iii): `u₀u₂A + u₀u₁²B + u₂u₁²C + ∑ u_i²c_i` has an `A₃` point at `x` -/
theorem form2 (i0 i1 i2 : τ) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (A B D : PS s) (c : τ → PS s) (hA : eval x A ≠ 0) (hB : eval x B ≠ 0) (hD : eval x D ≠ 0)
    (hc : ∀ i, i ≠ i0 → i ≠ i1 → i ≠ i2 → eval x (c i) ≠ 0) :
    IsA3At (fun y : Fin s → ℂ => eval y (u i0 * u i2 * A + u i0 * u i1 ^ 2 * B + u i2 * u i1 ^ 2 * D + ∑ i ∈ ((Finset.univ.erase i1).erase i0).erase i2, u i ^ 2 * c i)) x := by
  have aA := ev_an A x
  have aB := ev_an B x
  have aD := ev_an D x
  let b : (Fin s → ℂ) → ℂ := fun y => (eval y D + eval y B) / (2 * eval y A)
  let b' : (Fin s → ℂ) → ℂ := fun y => (eval y D - eval y B) / (2 * eval y A)
  have ab : AnalyticAt ℂ b x := (aD.add aB).div (analyticAt_const.mul aA) (mul_ne_zero two_ne_zero hA)
  have ab' : AnalyticAt ℂ b' x := (aD.sub aB).div (analyticAt_const.mul aA) (mul_ne_zero two_ne_zero hA)
  let v : τ → PS s := fun i => if i = i0 then C (1 / 2) * u i0 + C (1 / 2) * u i2 else if i = i2 then C (1 / 2) * u i0 - C (1 / 2) * u i2 else u i
  have hv0 : ∀ i, eval x (v i) = 0 := by
    intro i; simp only [v]; split_ifs <;> simp [hu0]
  have hvx : ∀ i, gr (v i) x ⬝ᵥ x = 0 := by
    intro i; simp only [v]; split_ifs <;> simp [gr_add, gr_sub, gr_Cmul, add_dotProduct, sub_dotProduct, hux]
  have hvl : LinearIndependent ℂ fun i => gr (v i) x := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    have h1 := hli (fun i => if i = i0 then (g i0 + g i2) / 2 else if i = i2 then (g i0 - g i2) / 2 else g i) (by
      rw [← hg, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), ← Finset.add_sum_erase (Finset.univ.erase i0) _ (Finset.mem_erase.2 ⟨h02.symm, Finset.mem_univ i2⟩),
        ← Finset.add_sum_erase Finset.univ (fun i => g i • gr (v i) x) (Finset.mem_univ i0), ← Finset.add_sum_erase (Finset.univ.erase i0) (fun i => g i • gr (v i) x) (Finset.mem_erase.2 ⟨h02.symm, Finset.mem_univ i2⟩), ← add_assoc, ← add_assoc]
      congr 1
      · simp only [v, if_true, h02.symm, if_false, gr_add, gr_sub, gr_Cmul]
        module
      · refine Finset.sum_congr rfl fun i hi => ?_
        have h2 := Finset.ne_of_mem_erase hi
        have h3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        simp only [v, h2, h3, if_false])
    have e0 := h1 i0
    have e2 := h1 i2
    simp only [if_true, h02.symm, if_false] at e0 e2
    intro i
    by_cases hi : i = i0
    · rw [hi]; linear_combination e0 + e2
    by_cases hi' : i = i2
    · rw [hi']; linear_combination e0 - e2
    · have := h1 i
      simpa [hi, hi'] using this
  let w : τ → (Fin s → ℂ) → ℂ := fun i y => if i = i0 then eval y (v i0) + b y * eval y (v i1) ^ 2 else if i = i2 then eval y (v i2) + b' y * eval y (v i1) ^ 2 else eval y (v i)
  let c' : τ → (Fin s → ℂ) → ℂ := fun i y => if i = i0 then eval y A else if i = i2 then - eval y A else if i = i1 then -(eval y B * eval y D / eval y A) else eval y (c i)
  have w0 : w i0 = fun y => eval y (v i0) + b y * eval y (v i1) ^ 2 := by funext y; simp [w]
  have w2 : w i2 = fun y => eval y (v i2) + b' y * eval y (v i1) ^ 2 := by funext y; simp [w, h02.symm]
  have w1 : ∀ i, i ≠ i0 → i ≠ i2 → w i = fun y => eval y (v i) := by intro i h h'; funext y; simp [w, h, h']
  have hfd : ∀ i, fderiv ℂ (w i) x = toD (gr (v i) x) := by
    intro i
    by_cases hi : i = i0
    · rw [hi, w0, fderiv_fun_add (ev_an _ x).differentiableAt (fd_corr v hv0 ab i1).2, (fd_corr v hv0 ab i1).1, add_zero, ev_fd']
    by_cases hi' : i = i2
    · rw [hi', w2, fderiv_fun_add (ev_an _ x).differentiableAt (fd_corr v hv0 ab' i1).2, (fd_corr v hv0 ab' i1).1, add_zero, ev_fd']
    · rw [w1 i hi hi', ev_fd']
  refine a3_of w c' i1 ?_ (by rw [hk, Module.finrank_fin_fun]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Fintype.one_lt_card_iff.2 ⟨i0, i1, h01⟩
  · intro i
    by_cases hi : i = i0
    · rw [hi, w0]; exact (ev_an _ x).add (ab.mul ((ev_an _ x).pow 2))
    by_cases hi' : i = i2
    · rw [hi', w2]; exact (ev_an _ x).add (ab'.mul ((ev_an _ x).pow 2))
    · rw [w1 i hi hi']; exact ev_an _ x
  · intro i
    by_cases hi : i = i0
    · rw [hi, w0]; simp [hv0]
    by_cases hi' : i = i2
    · rw [hi', w2]; simp [hv0]
    · rw [w1 i hi hi']; exact hv0 i
  · intro i; rw [hfd, toD_apply, hvx]
  · have : (fun i => fderiv ℂ (w i) x) = fun i => toD (gr (v i) x) := funext hfd
    rw [this]; exact hvl.map' toD (LinearMap.ker_eq_bot.2 toD_inj)
  · intro i
    by_cases hi : i = i0
    · have : c' i = fun y => eval y A := by funext y; simp [c', hi]
      rw [this]; exact aA
    by_cases hi2 : i = i2
    · have : c' i = fun y => - eval y A := by funext y; simp [c', hi2, h02.symm]
      rw [this]; exact aA.neg
    by_cases hi' : i = i1
    · have : c' i = fun y => -(eval y B * eval y D / eval y A) := by funext y; simp [c', hi', h01.symm, h12]
      rw [this]; exact ((aB.mul aD).div aA hA).neg
    · have : c' i = fun y => eval y (c i) := by funext y; simp [c', hi, hi', hi2]
      rw [this]; exact ev_an _ x
  · intro i
    by_cases hi : i = i0
    · simpa [c', hi] using hA
    by_cases hi2 : i = i2
    · simpa [c', hi2, h02.symm] using hA
    by_cases hi' : i = i1
    · simp only [c', hi', h01.symm, h12, if_true, if_false]
      exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero hB hD) hA)
    · simpa [c', hi, hi', hi2] using hc i hi hi' hi2
  · filter_upwards [aA.continuousAt.eventually_ne hA] with y hy
    rw [← Finset.add_sum_erase (Finset.univ.erase i1) _ (Finset.mem_erase.2 ⟨h01, Finset.mem_univ i0⟩),
      ← Finset.add_sum_erase ((Finset.univ.erase i1).erase i0) _ (Finset.mem_erase.2 ⟨h02.symm, Finset.mem_erase.2 ⟨h12.symm, Finset.mem_univ i2⟩⟩)]
    have h1 : ∑ i ∈ ((Finset.univ.erase i1).erase i0).erase i2, c' i y * w i y ^ 2 = ∑ i ∈ ((Finset.univ.erase i1).erase i0).erase i2, eval y (u i) ^ 2 * eval y (c i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h2 := Finset.ne_of_mem_erase hi
      have h3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have h4 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      simp only [c', w, v, h2, h3, h4, if_false]; ring
    rw [h1, map_add, map_add, map_add, map_sum, w0, w2, w1 i1 h01.symm h12]
    simp only [map_mul, map_pow, map_add, map_sub, c', v, b, b', h01.symm, h02.symm, h12, if_true, if_false, eval_C]
    field_simp
    ring

end forms

end PLUF

end
