/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HopfGeTwo

@[expose] public section

/-!
# Scalar separation on the cone of the doubled fan

PRINTED TEXT (Section 4.1, after (4.2)). "The relation (4.2) also holds for the cone $C_1\setminus\{0\}$ of the fan in the place of $\Kper$, and there it does not need $\Psi$. Indeed, let $z\ne0$ be in the cone of a facet $A$ in $C_1$. For $0<\beta\le\pi/D$ the point $e^{\ii\beta}z$ is $az+b\zeta z$ with $a\ge0$ and $b>0$, so its second part in the cone $\tau(A,A)$ is not $0$, and it is not in $C_1$. As $C_1$ is stable under $\mu_D$, (4.2) follows as before."
The relation (4.2) is: if `x` and `u x` are in the cone and `|u| = 1`, then `u^D = 1`. In the paper the period cone $\Kper$ is the image of `C_1` under the period homeomorphism `Psi`. The statement here is for `C_1` itself, for all `m >= 2`, with no use of `Psi`.

HAND PROOF

Let `alpha = pi/D`, `zeta = e^{i alpha}`. Let `rt` be the piecewise linear map that sends the point `sum psi_a rho_1(a) + sum phi_b rho_2(b)` of the fan (coefficients at least `0`) to `sum psi_a rho_1(a)`. It is well defined, because the fan is complete, and it is the identity on `C_1`.
1. For real `beta` we have `e^{i beta} z = (sin(alpha - beta)/sin alpha) z + (sin beta/sin alpha) zeta z`.
2. Let `x = sum lambda_a rho_1(a)` be in the cone of the facet `A` of the complex, `0 <= beta <= alpha`. Both coefficients in 1 are at least `0`, and `zeta rho_1(a) = rho_2(a)`. The pair `(A, A)` is a facet of the doubled complex. So `rt(e^{i beta} x) = (sin(alpha - beta)/sin alpha) x`.
3. If also `e^{i beta} x` is in `C_1`, then `rt` fixes it, so `e^{i beta} x` is a real multiple of `x`. As `x` is not `0`, `sin beta = 0` and `beta = 0`.
4. `C_1` is stable under `zeta^2`. For general `u = e^{i beta}` let `k` be the integer next to `beta/(2 alpha)` and `b = beta - 2 k alpha`, so `|b| <= alpha`. Then `e^{ib} x` is in `C_1`. By 3, for `x` or for `e^{ib} x` and the angle `-b`, we get `b = 0`. So `u = zeta^{2k}` and `u^D = 1`.

WHAT LEAN STATES

`C1 cs chi st m` is the set of the points of `C^B` that belong to the union of the cones spanned by the `rho_1(a)`, `a` in a facet of the complex of level `m`; `D = m * chi.order + 2`, where `chi.order` is the Coxeter number. For an irreducible finite Coxeter system with a bicolouring and `m >= 2`:
* `separation`: if `x` and `u x` are in `C1`, `x` is not `0` and `|u| = 1`, then `u ^ D = 1`;
* `fp_rot`: for `x` in `C1` and `0 <= beta <= pi/D` the first part `fp` of `e^{i beta} x` is `(sin(pi/D - beta)/sin(pi/D)) x`.

DIFFERENCES. The cone `C1` contains `0`, so `x` is assumed to be not `0`. `st` is the permutation of the simple roots that the longest element gives, as in the other files on the fan.

AI reader verdicts:
- `CONESEP.fp_rot`: WEAKER, Section 4.1, the text after (4.2): Missing: the two-term formula for e^{i beta} z itself, and that both coefficients are at least 0. Given in full: for z in C_1 and 0 <= beta <= pi/D the first part of e^{i beta} z is sin(pi/D-beta)/sin(pi/D) z.
- `CONESEP.separation`: SAME, Section 4.1, the text after (4.2), the relation for the cone C_1 without 0: x and ux in C_1, x not 0, |u|=1 give u^D=1, for all m >= 2 and both colourings; the index map i -> i* is given by its defining property.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

noncomputable section

namespace CONESEP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open MILROT

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- the cone `C_1` over the complex, in the fan itself (no period map), as a subset of `ℂ^B` -/
def C1 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Set (B → ℂ) := {x | toVC cs ((kap cs).symm x) ∈ SETCMP.Cone1 cs χ st m}

/-- the first part of a point of the fan, in the coordinates of `ℂ^B` -/
def fp (χ : Bicolouring cs) (st : B → B) (m : ℕ) (x : B → ℂ) : B → ℂ := kap cs (rt χ st m ((kap cs).symm x))

/-- the angle `π / D`, `D = m h + 2` -/
def al (χ : Bicolouring cs) (m : ℕ) : ℝ := Real.pi / ((m : ℝ) * χ.order + 2)

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem al_pos : 0 < al χ m := div_pos Real.pi_pos (by positivity)

theorem al_le : al χ m ≤ Real.pi / 2 := by
  unfold al
  gcongr
  have : (0 : ℝ) ≤ (m : ℝ) * χ.order := by positivity
  linarith

theorem sin_al : 0 < Real.sin (al χ m) := Real.sin_pos_of_pos_of_lt_pi (al_pos χ) (by linarith [al_le χ (m := m), Real.pi_pos])

/-- `e^{iβ} z` by `z` and `ζ z` -/
theorem rot_split (z : V × V) (β : ℝ) : ROTCM.rotL B β z = (Real.sin (al χ m - β) / Real.sin (al χ m)) • z + (Real.sin β / Real.sin (al χ m)) • ze χ m z := by
  have h0 := (sin_al χ (m := m)).ne'
  have e : ze χ m z = ROTCM.rotL B (al χ m) z := rfl
  have h1 : Real.cos β = Real.sin (al χ m - β) / Real.sin (al χ m) + Real.sin β / Real.sin (al χ m) * Real.cos (al χ m) := by
    rw [Real.sin_sub]; field_simp; ring
  have h2 : Real.sin β = Real.sin β / Real.sin (al χ m) * Real.sin (al χ m) := by field_simp
  rw [e, ROTCM.rotL_apply, ROTCM.rotL_apply]
  refine Prod.ext ?_ ?_ <;> ext i <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  · linear_combination (z.1 i) * h1 - (z.2 i) * h2
  · linear_combination (z.1 i) * h2 + (z.2 i) * h1

include hM hm2 hst in
/-- the first part of `e^{iβ} z` for `z` in the cone over the complex and `0 ≤ β ≤ π/D` -/
theorem first_part {z : V × V} (hz : toVC cs z ∈ SETCMP.Cone1 cs χ st m) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ al χ m) :
    rt χ st m (ROTCM.rotL B β z) = (Real.sin (al χ m - β) / Real.sin (al χ m)) • z := by
  obtain ⟨A, hA, lam, hl, h⟩ := hz
  obtain rfl := (toVC cs).injective h
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ (by omega) hst).2 hA
  have hs := sin_al χ (m := m)
  have hpi := al_le χ (m := m)
  have c1 : 0 ≤ Real.sin (al χ m - β) / Real.sin (al χ m) := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])) hs.le
  have c2 : 0 ≤ Real.sin β / Real.sin (al χ m) := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])) hs.le
  have h4 : ze χ m (∑ a ∈ A, lam a • VIII11M.rv χ m false a) = ∑ a ∈ A, lam a • VIII11M.rv χ m true a := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ze_1 χ (fcs_vtx χ hA ha)]
  rw [rot_split χ, h4, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul]
  exact rt_sum hM χ hm2 hst ((MP hM χ hm2 hst).self hAF : LK χ st m A A) _ _ (fun a _ => mul_nonneg c1 (hl a)) fun a _ => mul_nonneg c2 (hl a)

include hM hm2 hst in
theorem C1_zz {x : B → ℂ} (hx : x ∈ C1 cs χ st m) : Complex.exp (((2 * al χ m : ℝ) : ℂ) * Complex.I) • x ∈ C1 cs χ st m := by
  have h1 := rt_mem hM χ hm2 hst (ze χ m (ze χ m ((kap cs).symm x)))
  rw [rt_ze hM χ hm2 hst, rt_id hM χ hm2 hst hx] at h1
  have h2 : (kap cs).symm (Complex.exp (((2 * al χ m : ℝ) : ℂ) * Complex.I) • x) = ze χ m (ze χ m ((kap cs).symm x)) := by
    rw [← ks_ze, ← ks_ze, smul_smul, ← Complex.exp_add]
    congr 3
    unfold al; push_cast; ring
  change toVC cs ((kap cs).symm _) ∈ SETCMP.Cone1 cs χ st m
  rw [h2]; exact h1

include hM hm2 hst in
theorem C1_zz_int {x : B → ℂ} (hx : x ∈ C1 cs χ st m) (k : ℤ) : Complex.exp (((2 * k * al χ m : ℝ) : ℂ) * Complex.I) • x ∈ C1 cs χ st m := by
  have hnat : ∀ n : ℕ, Complex.exp (((2 * n * al χ m : ℝ) : ℂ) * Complex.I) • x ∈ C1 cs χ st m := fun n => by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have h := C1_zz hM χ hm2 hst ih
      rw [smul_smul, ← Complex.exp_add] at h
      convert h using 3
      push_cast; ring
  -- `D` steps are one full turn
  obtain ⟨n, j, hn⟩ : ∃ (n : ℕ) (j : ℤ), (n : ℤ) = k + j * (m * χ.order + 2) := by
    refine ⟨(k + |k| * (m * χ.order + 2)).toNat, |k|, Int.toNat_of_nonneg ?_⟩
    nlinarith [neg_abs_le k, abs_nonneg k, (by positivity : (0 : ℤ) ≤ m * χ.order), mul_nonneg (abs_nonneg k) (by positivity : (0 : ℤ) ≤ m * χ.order)]
  have h := hnat n
  convert h using 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-j, ?_⟩
  have hn' : (n : ℂ) = k + j * (m * χ.order + 2) := by exact_mod_cast hn
  have hD : ((m : ℂ) * χ.order + 2) ≠ 0 := by exact_mod_cast (by positivity : m * χ.order + 2 ≠ 0)
  unfold al; push_cast
  rw [hn']; field_simp; ring

include hM hm2 hst in
/-- the formula for the first part of `e^{iβ} x`, `x` in `C_1`, `0 ≤ β ≤ π/D` -/
theorem fp_rot {x : B → ℂ} (hx : x ∈ C1 cs χ st m) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ al χ m) :
    fp χ st m (Complex.exp ((β : ℂ) * Complex.I) • x) = ((Real.sin (al χ m - β) / Real.sin (al χ m) : ℝ) : ℂ) • x := by
  have h2 : (kap cs).symm (Complex.exp ((β : ℂ) * Complex.I) • x) = ROTCM.rotL B β ((kap cs).symm x) := by
    rw [LinearEquiv.symm_apply_eq, kap_rot, LinearEquiv.apply_symm_apply]
  unfold fp
  rw [h2, first_part hM χ hm2 hst hx h0 h1, map_smul, LinearEquiv.apply_symm_apply]
  exact (algebraMap_smul ℂ _ x).symm

include hM hm2 hst in
theorem sep0 {x : B → ℂ} (hx : x ∈ C1 cs χ st m) (hx0 : x ≠ 0) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ al χ m) (h : Complex.exp ((β : ℂ) * Complex.I) • x ∈ C1 cs χ st m) : β = 0 := by
  have h2 := fp_rot hM χ hm2 hst hx h0 h1
  have h3 : fp χ st m (Complex.exp ((β : ℂ) * Complex.I) • x) = Complex.exp ((β : ℂ) * Complex.I) • x := by
    unfold fp; rw [rt_id hM χ hm2 hst h, LinearEquiv.apply_symm_apply]
  rw [h3] at h2
  have h4 := smul_left_injective ℂ hx0 h2
  have h5 := congrArg Complex.im h4
  rw [Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at h5
  by_contra hne
  exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0 (Ne.symm hne)) (by linarith [al_le χ (m := m), Real.pi_pos])).ne' h5

include hM hm2 hst in
/-- **scalar separation on the cone of the fan**: if `x ≠ 0` and `u x` are in `C_1` and `|u| = 1`, then `u ^ D = 1` -/
theorem separation {x : B → ℂ} (hx : x ∈ C1 cs χ st m) (hx0 : x ≠ 0) {u : ℂ} (hu : ‖u‖ = 1) (h : u • x ∈ C1 cs χ st m) : u ^ (m * χ.order + 2) = 1 := by
  obtain ⟨β, rfl⟩ : ∃ β : ℝ, u = Complex.exp ((β : ℂ) * Complex.I) := ⟨u.arg, by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u, hu]
    simp⟩
  have ha := al_pos χ (m := m)
  set k : ℤ := round (β / (2 * al χ m)) with hk
  set b : ℝ := β - 2 * k * al χ m with hb
  have hb1 : |b| ≤ al χ m := by
    have h1 := abs_sub_round (β / (2 * al χ m))
    have h2 : b = (β / (2 * al χ m) - k) * (2 * al χ m) := by rw [hb]; field_simp
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * al χ m)]
    nlinarith
  have hy := C1_zz_int hM χ hm2 hst h (-k)
  rw [smul_smul, ← Complex.exp_add] at hy
  have e1 : ((2 * ((-k : ℤ) : ℝ) * al χ m : ℝ) : ℂ) * Complex.I + (β : ℂ) * Complex.I = (b : ℂ) * Complex.I := by rw [hb]; push_cast; ring
  rw [e1] at hy
  have hb0 : b = 0 := by
    rcases le_total 0 b with h0 | h0
    · exact sep0 hM χ hm2 hst hx hx0 h0 ((le_abs_self b).trans hb1) hy
    · have h2 : Complex.exp (((-b : ℝ) : ℂ) * Complex.I) • (Complex.exp ((b : ℂ) * Complex.I) • x) = x := by
        rw [smul_smul, ← Complex.exp_add]; push_cast
        rw [neg_mul, neg_add_cancel, Complex.exp_zero, one_smul]
      have h3 := sep0 hM χ hm2 hst hy (smul_ne_zero (Complex.exp_ne_zero _) hx0) (neg_nonneg.mpr h0) ((neg_le_abs b).trans hb1) (by rw [h2]; exact hx)
      linarith
  have hβ : β = 2 * k * al χ m := by rw [hb] at hb0; linarith
  rw [hβ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨k, ?_⟩
  have hD : ((m : ℂ) * χ.order + 2) ≠ 0 := by exact_mod_cast (by positivity : m * χ.order + 2 ≠ 0)
  unfold al; push_cast; field_simp

end CONESEP
end

