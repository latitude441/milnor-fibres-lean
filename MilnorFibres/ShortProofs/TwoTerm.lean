/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.ConeSeparation

/-!
# Section 4.1: a rotation arc of the cone of the fan in two terms

PRINTED TEXT (Section 4.1, after (4.2)). "The relation (4.2) also holds for the cone $C_1\setminus\{0\}$ of the fan in the place of $\Kper$, and there it does not need $\Psi$. Indeed, let $z\ne0$ be in the cone of a facet $A$ in $C_1$. For $0<\beta\le\pi/D$ the point $e^{\ii\beta}z$ is $az+b\zeta z$ with $a\ge0$ and $b>0$, so its second part in the cone $\tau(A,A)$ is not $0$, and it is not in $C_1$. As $C_1$ is stable under $\mu_D$, (4.2) follows as before."

HAND PROOF. Put `α = π/D`, `ζ = e^{iα}`, `0 < α ≤ π/2`. The identity `sin α e^{iβ} = sin(α - β) + sin β e^{iα}` holds because both sides have the real part `sin α cos β` and the imaginary part `sin α sin β`. So `a = sin(α - β)/sin α` and `b = sin β/sin α`, and for `0 ≤ β ≤ α` both are at least `0`, and `b > 0` for `β > 0`. The first part of `az + bζz`, `z` in the cone of `A`, is `az`, because `ζρ_1(v) = ρ_2(v)`. A point of `C_1` is equal to its first part. If `e^{iβ}z` were in `C_1`, then `bζz = 0`, so `z = 0`.

FIDELITY STATEMENT. `V_ℂ = B → ℂ` in the basis of the simple roots; `C1 cs χ st m` is the cone `C_1` with its point `0`; `al χ m = π/D`, `D = mh + 2`; `fp χ st m x` is the first part of `x` in the fan. `W` finite and irreducible, `m ≥ 2`; `st` is the map `i ↦ i*`, given by its defining property. For `x` in `C_1` and `0 ≤ β ≤ π/D`: the printed formula with the two coefficients, their signs, the first part `ax`, the second part `bζx` (the difference), which is not `0` if `β > 0` and `x ≠ 0`, and then `e^{iβ}x` is not in `C_1`. The last clause: `C_1` is stable under `μ_D`. The relation (4.2) for `C_1` is `CONESEP.separation`. No cited theorem.
Reader verdicts:
- `CONESEP.two_term`: SAME, Section 4.1, the two-term formula on C_1: The formula, a >= 0 and b > 0, the second part is not 0, e^(i beta) z is not in C_1, and C_1 is stable under mu_D; all m >= 2.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace CONESEP
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open MILROT

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

theorem exp_split {α : ℝ} (h : Real.sin α ≠ 0) (β : ℝ) :
    Complex.exp ((β : ℂ) * Complex.I) = ((Real.sin (α - β) / Real.sin α : ℝ) : ℂ) + ((Real.sin β / Real.sin α : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1 : Real.cos β = Real.sin (α - β) / Real.sin α + Real.sin β / Real.sin α * Real.cos α := by
    rw [Real.sin_sub]; field_simp; ring
  have h2 : Real.sin β = Real.sin β / Real.sin α * Real.sin α := by field_simp
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    linarith [h1]
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    linarith [h2]

/-- **the two-term formula and the second part** -/
theorem two_term (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {x : B → ℂ} (hx : x ∈ C1 cs χ st m) :
    (∀ β : ℝ, 0 ≤ β → β ≤ al χ m → ∃ a b : ℝ, a = Real.sin (al χ m - β) / Real.sin (al χ m) ∧ b = Real.sin β / Real.sin (al χ m) ∧ 0 ≤ a ∧ 0 ≤ b ∧ (0 < β → 0 < b) ∧
      Complex.exp ((β : ℂ) * Complex.I) • x = (a : ℂ) • x + (b : ℂ) • Complex.exp ((al χ m : ℂ) * Complex.I) • x ∧
      fp χ st m (Complex.exp ((β : ℂ) * Complex.I) • x) = (a : ℂ) • x ∧
      (0 < β → x ≠ 0 → (b : ℂ) • Complex.exp ((al χ m : ℂ) * Complex.I) • x ≠ 0 ∧ Complex.exp ((β : ℂ) * Complex.I) • x ∉ C1 cs χ st m)) ∧
    ∀ u : ℂ, u ^ (m * χ.order + 2) = 1 → u • x ∈ C1 cs χ st m := by
  have hs := sin_al χ (m := m)
  have hl := al_le χ (m := m)
  have hp := al_pos χ (m := m)
  refine ⟨fun β h0 h1 => ⟨_, _, rfl, rfl, ?_, ?_, fun hb => ?_, ?_, fp_rot hM χ hm2 hst hx h0 h1, fun hb hx0 => ⟨?_, fun h => ?_⟩⟩, fun u hu => ?_⟩
  · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])) hs.le
  · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])) hs.le
  · exact div_pos (Real.sin_pos_of_pos_of_lt_pi hb (by linarith [Real.pi_pos])) hs
  · rw [smul_smul, ← add_smul, ← exp_split hs.ne']
  · have h2 : 0 < Real.sin β / Real.sin (al χ m) := div_pos (Real.sin_pos_of_pos_of_lt_pi hb (by linarith [Real.pi_pos])) hs
    exact smul_ne_zero (Complex.ofReal_ne_zero.2 h2.ne') (smul_ne_zero (Complex.exp_ne_zero _) hx0)
  · exact hb.ne' (sep0 hM χ hm2 hst hx hx0 h0 h1 h)
  · obtain ⟨i, -, rfl⟩ := (Complex.isPrimitiveRoot_exp (m * χ.order + 2) (by omega)).eq_pow_of_pow_eq_one hu
    have h2 := C1_zz_int hM χ hm2 hst hx i
    convert h2 using 2
    rw [← Complex.exp_nat_mul]
    congr 1
    unfold al; push_cast; ring
end CONESEP
end
#print axioms CONESEP.rot_split
#print axioms CONESEP.two_term
