/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevels.LevelOneReduction

/-!
# Remark 9.3: the two steps of the proof for n = 2

PRINTED TEXT:
\begin{remark}
\emph{Level one.} Let $m=1$, so $D=h+2$. Good forms exist by Theorem 5.1, and Theorems 2.1 and 2.2 hold also for $m=1$  [the paper on the doubled cluster fan, Theorem B, Section 5.4 and Theorem 7.1]. Let $C_1$ be the union of the cones spanned by the $\rho_1(v)$, $v\in A$, for the facets $A$ of $\CPF^{(1)}(W)$. Suppose that $\Psi$ is a homeomorphism of $\VC$ that commutes with $W$ and $\zeta$ and maps rays from $0$ to rays, and that there is an invariant form of degree $h+2$ with positive real part on $\Kper=\Psi(C_1)\setminus\{0\}$. Then Theorem 1.1 holds for $W$ and $m=1$. Indeed, for the parts (1) and (2) of Proposition 3.7 and for Lemma 4.2 we need only these properties of $\Psi$, and then the proof of Theorem 4.1 (1) and (2) applies.

\emph{Theorem 1.1 holds for $m=1$ and $n\le2$.} For $n=1$ this is Example 2.3. Let $n=2$. We can take $\Psi=\id$ and the good form $f=z_1z_2(z_1^h+z_2^h)$ of Example 5.3~(3), where $z_1,z_2$ are the coordinates $u,v$ used there, with $z_2=\overline{z_1}$ on $V$. For $t\in\Z$ let $e_t\in V$ be the vector with $z_1(e_t)=e^{\pi\ii t/h}$. We choose the coordinates such that $\omega_i$ is a positive multiple of $e_0$ for $i\in I_0$ and of $e_1$ for $i\in I_1$. Then $l_x$ is a positive multiple of $e_t$ for the place $x$ of time $t$, and places of the times $t<t'\le t+h+1$ are lifts of compatible labels if and only if $t'-t$ is $1$ or $h+1$. So up to the action of $W$ each point of $C_1\setminus\{0\}$ has the form $x=a\zeta^te_t+b\zeta^{t'}e_{t'}$ with such $t,t'$ and with $a,b\ge0$ that are not both $0$. Put $\eta=e^{\pi\ii/h}$, $p=a+b\zeta\eta$ and $q=a+b\zeta\eta^{-1}$. As $\zeta^{h+2}=\eta^h=-1$, the number $f(x)$ is $p^{h+1}q+q^{h+1}p$ for $t'=t+1$ and its complex conjugate for $t'=t+h+1$. Hence
\[
\Re f(x)=\sum_{j=0}^{h+2}c_j\,a^{h+2-j}b^j,\qquad
c_j=2\cos\tfrac{\pi j}{h+2}\Bigl(\tbinom{h+1}{j}\cos\tfrac{\pi j}h+\tbinom{h+1}{j-1}\cos\tfrac{\pi(j-2)}h\Bigr) .
\]
Here $c_0=c_{h+2}=2$ and $c_j=c_{h+2-j}$. Let $1\le j\le(h+2)/2$. If $j\le h/2$, then no cosine is negative, and if $j=(h+2)/2$, then the first one is $0$. If $j=(h+1)/2$, put $\theta=\pi/(2h)\le\pi/6$. Then the bracket is $\binom{h+1}{j-1}\sin3\theta-\binom{h+1}j\sin\theta$. It is not negative, because $\sin3\theta\ge2\sin\theta$ and $\binom{h+1}j=\frac{j+1}j\binom{h+1}{j-1}\le2\binom{h+1}{j-1}$. So all $c_j\ge0$, and $\Re f(x)\ge2a^{h+2}+2b^{h+2}>0$.
\end{remark}

HAND PROOF.
1. Let `n = 2` and let `k, j` be the nodes of the two colours. `V` is a plane with an angle `π/h` between the fundamental weights. Let `L : V → ℂ` be the real linear map with `L(e_t) = exp(πit/h)`, where `e_0, e_1` are
the fundamental weights. Then `z_1` is the complex linear form that is `L` on `V`, and `z_2` is the one that is `L̄` on `V`. As `L` is one-to-one, `z_1, z_2` are coordinates of `V_ℂ`.
2. `f = z_1z_2(z_1^h + z_2^h)` is invariant: the reflections of `W` exchange `z_1, z_2` up to an `h`-th root of unity and its inverse. Its partial derivatives in `z_1, z_2` are `z_2((h+1)z_1^h + z_2^h)` and
`z_1(z_1^h + (h+1)z_2^h)`. If both are `0` and `z_1z_2 ≠ 0`, then `((h+1)²-1)z_2^h = 0`, a contradiction. If one coordinate is `0`, then the other one is `0` also.
3. The faces of `Δ` for `m = 1`, `n = 2` are, up to `W`, the empty face, the places `t`, and the pairs `t, t'` with `t'-t = 1` or `h+1` (the library model for the plane). The vector `ρ_1` of the place `t` is
`ζ^t e_t`. So a point of `C_1` that is not `0` is, up to `W`, `aζ^t e_t + bζ^{t'}e_{t'}` with `a, b ≥ 0` not both `0`; for a face with one vertex take `b = 0`.
4. The coordinates of `ζ^t e_t` are `ζ^tη^t` and `ζ^tη^{-t}`. As `ζ^{h+2} = η^h = -1`, we get `(ζ^tη^t)^{h+1}(ζ^tη^{-t}) = (-1)^t(-1)^t = 1`. For `t' = t+1` the coordinates of the point are `ζ^tη^t p` and `ζ^tη^{-t}q`, so
`f = p^{h+1}q + q^{h+1}p`. For `t' = t+h+1` we have `ζ^{h+1}η^{h+1} = ζ^{-1}η`, so `p` is replaced by `a + bζ^{-1}η = q̄` and `q` by `p̄`, and `f` is the complex conjugate.

FIDELITY STATEMENT
`rank_two_steps`: for each irreducible `W` of rank two with a colouring `χ` there are the nodes `k, j` of the two colours, the vectors `e_t`, and the forms `z_1, z_2` as printed; `h ≥ 3`; `f` is a good form of degree `h+2`;
each point of `C_1 \ {0}` (`LEVONE.Cone χ 1`) has the printed form up to `W`; and `f` has the two printed values. `eta χ 1` is `ζ = exp(πi/(h+2))`; `rv v` is a vector `v ∈ V` as a point of `V_ℂ`;
`LINEZ.gC cs w` is the action of `w` on `V_ℂ`. The values hold for all real `a, b`. The order of the form is written `1 * h + 2`.
The vectors `e_0, e_1` ARE the fundamental weights; the print has positive multiples of them. The next steps of the remark, the formula for `Re f` and the bound, are the theorem
`LevelOneRankTwo.level_one_positive`, and the conclusion is `LevelOneFree.level_one`. No cited hypothesis.

READER VERDICTS

* `rank_two_steps`: WEAKER than the printed statement 9.3: Gives the good form, e_t, the normal form up to W and both values of f. Missing: l_x is a positive multiple of e_t; compatible if and only if t'-t is 1 or h+1; the expansion of Re f with the c_j; c_j>=0; Re f>=2a^(h+2)+2b^(h+2)>0; the equivalence for n=2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.LevelOneSteps
open F1 F16 F18 F74 CLCHART
open MILROT hiding ex
open LEVONE (ex lf cjL dF eta Cone rcv)
open MvPolynomial (eval pderiv C X)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- a real vector in `V_ℂ` -/
def rv (v : B →₀ ℝ) : B → ℂ := fun i => ((v i : ℝ) : ℂ)
/-- the point `a ζ^t e_t + b ζ^{t'} e_{t'}` -/
def pt (ζ : ℂ) (e : ℤ → B →₀ ℝ) (t t' : ℤ) (a b : ℝ) : B → ℂ := (a : ℂ) • (ζ ^ t • rv (e t)) + (b : ℂ) • (ζ ^ t' • rv (e t'))

variable (cs) in
theorem kap_rv (v : B →₀ ℝ) : kap cs (v, 0) = rv v := by
  funext i
  have : kap cs (v, 0) i = (v i : ℂ) + ((0 : B →₀ ℝ) i : ℂ) * Complex.I := rfl
  rw [this]; simp [rv]
include cs in
theorem ev_lf (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) (v : B →₀ ℝ) : eval (rv v) (lf L) = L v := by
  rw [← kap_rv cs, LEVONE.lf_ev, map_zero, mul_zero, add_zero]
theorem lf_lin (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) (a b : ℂ) (x y : B → ℂ) : eval (a • x + b • y) (lf L) = a * eval x (lf L) + b * eval y (lf L) := by
  unfold lf
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem lf_smul (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) (a : ℂ) (x : B → ℂ) : eval (a • x) (lf L) = a * eval x (lf L) := by
  have := lf_lin L a 0 x 0
  simpa using this
theorem ex_zpow (θ : ℝ) (t : ℤ) : ex θ ^ t = ex (t * θ) := by
  unfold ex; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
theorem ex_ne (θ : ℝ) : ex θ ≠ 0 := Complex.exp_ne_zero _

/-- the values of the form on an edge -/
theorem values {h : ℕ} {ζ η : ℂ} (hζ : ζ ^ (h + 2) = -1) (hη : η ^ h = -1) (cζ : (starRingEnd ℂ) ζ = ζ⁻¹) (cη : (starRingEnd ℂ) η = η⁻¹) (t : ℤ) (a b : ℝ) :
    let p := (a : ℂ) + b * ζ * η
    let q := (a : ℂ) + b * ζ * η⁻¹
    let F := fun u v : ℂ => u * v * (u ^ h + v ^ h)
    F (a * (ζ ^ t * η ^ t) + b * (ζ ^ (t + 1) * η ^ (t + 1))) (a * (ζ ^ t * η⁻¹ ^ t) + b * (ζ ^ (t + 1) * η⁻¹ ^ (t + 1))) = p ^ (h + 1) * q + q ^ (h + 1) * p ∧
    F (a * (ζ ^ t * η ^ t) + b * (ζ ^ (t + h + 1) * η ^ (t + h + 1))) (a * (ζ ^ t * η⁻¹ ^ t) + b * (ζ ^ (t + h + 1) * η⁻¹ ^ (t + h + 1))) =
      (starRingEnd ℂ) (p ^ (h + 1) * q + q ^ (h + 1) * p) := by
  have z0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hζ; norm_num at hζ
  have e0 : η ≠ 0 := by
    rintro rfl
    have := cη; rw [map_zero, inv_zero] at this
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · rw [pow_zero] at hη; norm_num at hη
    · rw [zero_pow (by omega)] at hη; norm_num at hη
  have e1 : η⁻¹ ≠ 0 := inv_ne_zero e0
  have hη' : η⁻¹ ^ h = -1 := by rw [inv_pow, hη]; norm_num
  have one : ∀ x : ℂ, x ≠ 0 → x ^ h = -1 → (ζ ^ t * x ^ t) ^ (h + 1) * (ζ ^ t * x⁻¹ ^ t) = 1 := fun x x0 hx => by
    have : (ζ ^ t * x ^ t) ^ (h + 1) * (ζ ^ t * x⁻¹ ^ t) = (ζ ^ (h + 2)) ^ t * (x ^ h) ^ t := by
      rw [inv_zpow, ← zpow_natCast ζ (h + 2), ← zpow_natCast x h, ← zpow_mul, ← zpow_mul, mul_comm ((h + 2 : ℕ) : ℤ) t, mul_comm (h : ℤ) t, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      have := zpow_ne_zero t x0
      rw [mul_pow]
      field_simp
      try ring
    rw [this, hζ, hx, ← mul_zpow]; norm_num
  have k1 := one η e0 hη
  have k2 := one η⁻¹ e1 hη'
  rw [inv_inv] at k2
  have za : ζ ^ (h + 1) = -ζ⁻¹ := by
    have : ζ ^ (h + 1) * ζ = -1 := by rw [← pow_succ]; exact hζ
    field_simp; linear_combination this
  have f1 : ∀ x : ℂ, x ≠ 0 → (a : ℂ) * (ζ ^ t * x ^ t) + b * (ζ ^ (t + 1) * x ^ (t + 1)) = (ζ ^ t * x ^ t) * (a + b * ζ * x) := fun x x0 => by
    rw [zpow_add₀ z0, zpow_add₀ x0, zpow_one, zpow_one]; ring
  have f2 : ∀ x : ℂ, x ≠ 0 → x ^ h = -1 → (a : ℂ) * (ζ ^ t * x ^ t) + b * (ζ ^ (t + h + 1) * x ^ (t + h + 1)) = (ζ ^ t * x ^ t) * (a + b * ζ⁻¹ * x) := fun x x0 hx => by
    have g : ∀ y : ℂ, y ≠ 0 → y ^ (t + h + 1) = y ^ t * y ^ (h + 1) := fun y y0 => by
      rw [add_assoc, zpow_add₀ y0]
      first | done | (congr 1; done) | exact_mod_cast congrArg (y ^ t * ·) (zpow_natCast y (h + 1))
    rw [g ζ z0, g x x0, za, pow_succ x h, hx]; ring
  intro p q F
  refine ⟨?_, ?_⟩
  · show F _ _ = _
    rw [f1 η e0, f1 η⁻¹ e1]
    exact LEVONE.prod_form _ _ _ _ h k1 k2
  · rw [f2 η e0 hη, f2 η⁻¹ e1 hη']
    refine (LEVONE.prod_form _ _ _ _ h k1 k2).trans ?_
    simp only [p, q, map_add, map_mul, map_pow, map_inv₀, Complex.conj_ofReal, cζ, cη, inv_inv]; ring

/-- the only critical point of `z_1 z_2 (z_1^h + z_2^h)` is `0` -/
theorem crit_dF {h : ℕ} (hh : 3 ≤ h) {L : (B →₀ ℝ) →ₗ[ℝ] ℂ} {e0 e1 : B →₀ ℝ} (h0 : L e0 = 1) (h1 : (L e1).im ≠ 0) (hinj : Function.Injective L) (cs : CoxeterSystem M W) {z : B → ℂ}
    (hz : ∀ i, eval z (pderiv i (dF L h)) = 0) : z = 0 := by
  set u := eval z (lf L) with hu
  set v := eval z (lf (cjL L)) with hv
  have hp : ∀ (L' : (B →₀ ℝ) →ₗ[ℝ] ℂ) i, pderiv i (lf L') = C (L' (simpleRoot i)) := fun L' i => by
    unfold lf
    rw [map_sum, Finset.sum_eq_single i]
    · rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_self, mul_one]
    · intro j _ hj; rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X_of_ne hj, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  set A := v * (((n + 1 : ℕ) + 1 : ℂ) * u ^ (n + 1) + v ^ (n + 1)) with hA
  set D := u * (u ^ (n + 1) + ((n + 1 : ℕ) + 1 : ℂ) * v ^ (n + 1)) with hD
  have h2 : ∀ i, A * L (simpleRoot i) + D * cjL L (simpleRoot i) = 0 := fun i => by
    have := hz i
    unfold dF at this
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, hp, smul_eq_mul, map_mul, map_pow, MvPolynomial.eval_C, ← hu, ← hv, map_nsmul, nsmul_eq_mul, Nat.add_sub_cancel, map_natCast] at this
    rw [hA, hD]
    linear_combination this
  have sm : ∀ (L' : (B →₀ ℝ) →ₗ[ℝ] ℂ) (x : B →₀ ℝ), L' x = ∑ i, (x i : ℂ) * L' (simpleRoot i) := fun L' x => by
    conv_lhs => rw [← Finsupp.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Finsupp.single i (x i) = x i • simpleRoot i := by simp [simpleRoot]
    rw [this, map_smul]; exact (algebraMap_smul ℂ (x i) _).symm
  have h3 : ∀ x, A * L x + D * (starRingEnd ℂ) (L x) = 0 := fun x => by
    rw [← LEVONE.cjL_apply, sm L x, sm (cjL L) x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    linear_combination (x i : ℂ) * h2 i
  have a1 := h3 e0
  rw [h0, map_one, mul_one, mul_one] at a1
  have a2 := h3 e1
  have hAz : A = 0 := by
    have : A * (L e1 - (starRingEnd ℂ) (L e1)) = 0 := by linear_combination a2 - (starRingEnd ℂ) (L e1) * a1
    refine (mul_eq_zero.1 this).resolve_right fun hc => h1 ?_
    have := congrArg Complex.im hc
    simp at this; linarith
  have hDz : D = 0 := by linear_combination a1 - hAz
  have huv : u = 0 ∧ v = 0 := by
    have hn : ((n + 1 : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    by_cases v0 : v = 0
    · refine ⟨?_, v0⟩
      rw [hD, v0, zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero, ← pow_succ'] at hDz
      exact eq_zero_of_pow_eq_zero hDz
    · exfalso
      have b1 := (mul_eq_zero.1 hAz).resolve_left v0
      have vn := pow_ne_zero (n + 1) v0
      by_cases u0 : u = 0
      · rw [u0, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_add] at b1; exact vn b1
      · have b2 := (mul_eq_zero.1 hDz).resolve_left u0
        have b3 : (((n + 1 : ℕ) + 1 : ℂ) ^ 2 - 1) * v ^ (n + 1) = 0 := by linear_combination ((n + 1 : ℕ) + 1 : ℂ) * b2 - b1
        have b4 := (mul_eq_zero.1 b3).resolve_right vn
        have b5 : ((n + 1 : ℕ) + 1 : ℝ) ^ 2 - 1 = 0 := by exact_mod_cast b4
        have b6 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have b7 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hh
        nlinarith
  obtain ⟨⟨x, y⟩, rfl⟩ := (kap cs).surjective z
  have c1 := huv.1; have c2 := huv.2
  rw [hu, LEVONE.lf_ev] at c1; rw [hv, LEVONE.lf_ev, LEVONE.cjL_apply, LEVONE.cjL_apply] at c2
  have c3 := congrArg (starRingEnd ℂ) c2
  simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_I, map_zero] at c3
  have d1 : L x = 0 := by linear_combination (c1 + c3) / 2
  have d2 : L y = 0 := by
    have : Complex.I * L y = 0 := by linear_combination (c1 - c3) / 2
    exact (mul_eq_zero.1 this).resolve_left Complex.I_ne_zero
  rw [hinj (d1.trans (map_zero L).symm), hinj (d2.trans (map_zero L).symm)]
  exact map_zero (kap cs)

/-- **Remark 9.3, the two steps for `n = 2`.** Hand proof and fidelity: the head of the file. -/
theorem rank_two_steps (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (hB : Fintype.card B = 2) :
    ∃ (k j : B) (e : ℤ → B →₀ ℝ) (z₁ z₂ : MvPolynomial B ℂ), 3 ≤ χ.order ∧
      -- `e_0` and `e_1` are the fundamental weights of the nodes of the two colours
      (χ.colour k = false ∧ χ.colour j = true ∧ e 0 = TWM.fundW M k ∧ e 1 = TWM.fundW M j) ∧
      -- `z_1, z_2` are linear coordinates of `V_ℂ`, with `z_2` the conjugate of `z_1` on `V`, and `z_1(e_t) = exp(π i t/h)`
      (z₁.IsHomogeneous 1 ∧ z₂.IsHomogeneous 1 ∧ (∀ z : B → ℂ, eval z z₁ = 0 → eval z z₂ = 0 → z = 0) ∧ (∀ v : B →₀ ℝ, eval (rv v) z₂ = (starRingEnd ℂ) (eval (rv v) z₁)) ∧
        ∀ t : ℤ, eval (rv (e t)) z₁ = Complex.exp (Real.pi * Complex.I * t / χ.order)) ∧
      -- `f = z_1 z_2 (z_1^h + z_2^h)` is a good form of degree `h + 2`
      IsGood cs (1 * χ.order + 2) (z₁ * z₂ * (z₁ ^ χ.order + z₂ ^ χ.order)) ∧
      -- up to the action of `W` each point of `C_1` without `0` is `a ζ^t e_t + b ζ^{t'} e_{t'}`, `t' - t` is `1` or `h + 1`, `a, b ≥ 0`, not both `0`
      (∀ y ∈ Cone χ 1, y ≠ 0 → ∃ (w : W) (t t' : ℤ) (a b : ℝ), (t' = t + 1 ∨ t' = t + χ.order + 1) ∧ 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ LINEZ.gC cs w y = pt (eta χ 1) e t t' a b) ∧
      -- `f(x) = p^{h+1} q + q^{h+1} p` for `t' = t + 1`, and its complex conjugate for `t' = t + h + 1`; `η = exp(π i/h)`, `p = a + b ζ η`, `q = a + b ζ η⁻¹`
      ∀ (t : ℤ) (a b : ℝ),
        let η := Complex.exp (Real.pi * Complex.I / χ.order)
        let p := (a : ℂ) + b * eta χ 1 * η
        let q := (a : ℂ) + b * eta χ 1 * η⁻¹
        eval (pt (eta χ 1) e t (t + 1) a b) (z₁ * z₂ * (z₁ ^ χ.order + z₂ ^ χ.order)) = p ^ (χ.order + 1) * q + q ^ (χ.order + 1) * p ∧
        eval (pt (eta χ 1) e t (t + χ.order + 1) a b) (z₁ * z₂ * (z₁ ^ χ.order + z₂ ^ χ.order)) = (starRingEnd ℂ) (p ^ (χ.order + 1) * q + q ^ (χ.order + 1) * p) := by
  classical
  obtain ⟨k, j, ck, cj', hkj, hall, hMo, hh, p1, p2⟩ := FUSSI2.nodes cs hM hB χ
  obtain ⟨V, hV⟩ := FUSSI2.place_model cs hM χ (m := 1) le_rfl ck cj' hkj hall hB hMo.symm hh p1 p2
  obtain ⟨L, hL⟩ := LEVONE.L_ex (cs := cs) hkj hB hh
  have hI := LEVONE.dF_inv (cs := cs) hkj hall hB hMo.symm hh hL
  have hπ := Real.pi_pos
  have hr0 : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
  have hc0 : (χ.order : ℂ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
  have eζ : eta χ 1 = ex (Real.pi / (χ.order + 2)) := by unfold eta ex; simp
  have eη : Complex.exp (Real.pi * Complex.I / χ.order) = ex (Real.pi / χ.order) := by unfold ex; congr 1; push_cast; ring
  have hsin : 0 < Real.sin (Real.pi / χ.order) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [div_lt_iff₀ (by positivity)]; have : (3 : ℝ) ≤ χ.order := by exact_mod_cast hh
    nlinarith)
  have im : ∀ θ : ℝ, (ex θ).im = Real.sin θ := fun θ => by unfold ex; exact Complex.exp_ofReal_mul_I_im θ
  have L0 : L (FUSSI2.ev M k j χ.order 0) = 1 := by rw [hL]; simp [LEVONE.ex_zero]
  have L1 : L (FUSSI2.ev M k j χ.order 1) = ex (Real.pi / χ.order) := by rw [hL]; simp
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, b, rfl⟩ := LEVONE.span_ev (cs := cs) hkj hB hh x
    rw [map_add, map_smul, map_smul, L0, L1] at hx
    have i1 := congrArg Complex.im hx
    simp [im] at i1
    have b0 : b = 0 := i1.resolve_right hsin.ne'
    rw [b0] at hx ⊢
    have i2 := congrArg Complex.re hx
    simp at i2
    rw [i2]; simp
  have hray : ∀ t : ℤ, kap cs (ROTCM.rotL B (t * (Real.pi / (χ.order + 2))) (FUSSI2.ev M k j χ.order t, 0)) = eta χ 1 ^ t • rv (FUSSI2.ev M k j χ.order t) := fun t => by
    rw [kap_rot, kap_rv, eζ, ex_zpow]; rfl
  have hr : ∀ (t : ℤ) (g : W), rcv χ 1 ⟨false, V t (F16.CoxeterSystem.geometricRepresentation cs g (FUSSI2.ev M k j χ.order t))⟩ =
      LINEZ.gC cs g (eta χ 1 ^ t • rv (FUSSI2.ev M k j χ.order t)) := fun t g => by
    rw [← hray]
    change kap cs (FUSSRAY.ray χ 1 false _) = _
    rw [hV.ray, kap_rot, kap_rot, map_smul, ← kap_W]
    congr 3
    · simp
    · exact (map_zero (F16.CoxeterSystem.geometricRepresentation cs g)).symm
  have lin : ∀ (g : W) (a b : ℝ) (x y : B → ℂ), a • LINEZ.gC cs g x + b • LINEZ.gC cs g y = LINEZ.gC cs g ((a : ℂ) • x + (b : ℂ) • y) := fun g a b x y => by
    have h1 : ∀ (c : ℝ) (u : B → ℂ), c • u = (c : ℂ) • u := fun c u => (algebraMap_smul ℂ c u).symm
    rw [h1, h1, map_add, map_smul, map_smul]
  have e1 : ∀ x : B →₀ ℝ, eval (rv x) (lf (cjL L)) = (starRingEnd ℂ) (eval (rv x) (lf L)) := fun x => by rw [ev_lf (cs := cs), ev_lf (cs := cs), LEVONE.cjL_apply]
  have e2 : ∀ t : ℤ, eval (rv (FUSSI2.ev M k j χ.order t)) (lf L) = ex (Real.pi / χ.order) ^ t := fun t => by rw [ev_lf (cs := cs), hL, ex_zpow]
  have cx : ∀ θ : ℝ, (starRingEnd ℂ) (ex θ) = (ex θ)⁻¹ := fun θ => by
    rw [LEVONE.conj_ex]; exact eq_inv_of_mul_eq_one_left (by rw [← LEVONE.ex_add, neg_add_cancel, LEVONE.ex_zero])
  refine ⟨k, j, FUSSI2.ev M k j χ.order, lf L, lf (cjL L), hh, ⟨ck, cj', FUSSI2.ev_zero hh, FUSSI2.ev_one hh⟩, ⟨LEVONE.lf_hom L, LEVONE.lf_hom _, fun z h1 h2 => ?_, e1, fun t => ?_⟩, ⟨?_, hI.inv, fun z hz => ?_⟩, ?_, ?_⟩
  · refine crit_dF hh L0 (by rw [L1, im]; exact hsin.ne') hinj cs fun i => ?_
    unfold dF
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, smul_eq_mul, map_mul, map_pow, h1, h2, zero_mul, zero_pow (show χ.order ≠ 0 by omega), mul_zero, add_zero]
  · rw [e2, ex_zpow]; unfold ex; congr 1; push_cast; ring
  · rw [one_mul]; exact LEVONE.dF_hom L χ.order
  · exact crit_dF hh L0 (by rw [L1, im]; exact hsin.ne') hinj cs hz
  · rintro z ⟨s, hs, l, hl, rfl⟩ hz
    have back : ∀ (g : W) (x : B → ℂ), LINEZ.gC cs g⁻¹ (LINEZ.gC cs g x) = x := LINEZ.gC_inv cs
    rcases hV.face s hs with rfl | ⟨t, g, rfl⟩ | ⟨t, κ, g, κ0, κ1, rfl⟩
    · exact absurd rfl hz
    · rw [Finset.sum_singleton] at hz ⊢
      set v := V t (F16.CoxeterSystem.geometricRepresentation cs g (FUSSI2.ev M k j χ.order t)) with hv
      refine ⟨g⁻¹, t, t + 1, l v, 0, Or.inl rfl, hl _ (Finset.mem_singleton_self _), le_rfl, Or.inl fun h => hz (by rw [h, zero_smul]), ?_⟩
      have := lin g (l v) 0 (eta χ 1 ^ t • rv (FUSSI2.ev M k j χ.order t)) (eta χ 1 ^ (t + 1) • rv (FUSSI2.ev M k j χ.order (t + 1)))
      rw [zero_smul, add_zero, ← hr] at this
      rw [this, back]; rfl
    · have κ' : t + 1 + κ * χ.order = t + 1 ∨ t + 1 + κ * χ.order = t + χ.order + 1 := by
        have : κ = 0 ∨ κ = 1 := by push_cast at κ1; omega
        rcases this with rfl | rfl
        · left; ring
        · right; ring
      set v := V t (F16.CoxeterSystem.geometricRepresentation cs g (FUSSI2.ev M k j χ.order t)) with hv
      set v' := V (t + 1 + κ * χ.order) (F16.CoxeterSystem.geometricRepresentation cs g (FUSSI2.ev M k j χ.order (t + 1 + κ * χ.order))) with hv'
      have hP : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • rcv χ 1 ⟨false, v⟩ + b • rcv χ 1 ⟨false, v'⟩ ≠ 0 →
          ∃ (w : W) (t t' : ℤ) (a' b' : ℝ), (t' = t + 1 ∨ t' = t + χ.order + 1) ∧ 0 ≤ a' ∧ 0 ≤ b' ∧ (a' ≠ 0 ∨ b' ≠ 0) ∧
            LINEZ.gC cs w (a • rcv χ 1 ⟨false, v⟩ + b • rcv χ 1 ⟨false, v'⟩) = pt (eta χ 1) (FUSSI2.ev M k j χ.order) t t' a' b' := by
        intro a b ha hb hab
        refine ⟨g⁻¹, t, t + 1 + κ * χ.order, a, b, κ', ha, hb, ?_, ?_⟩
        · by_contra h; push Not at h; exact hab (by rw [h.1, h.2, zero_smul, zero_smul, add_zero])
        · rw [hv, hv', hr, hr, lin, back]; rfl
      by_cases e : v = v'
      · rw [← e] at hz ⊢
        simp only [Finset.pair_eq_singleton, Finset.sum_singleton] at hz ⊢
        have := hP (l v) 0 (hl v (by simp)) le_rfl (by rwa [zero_smul, add_zero])
        rwa [zero_smul, add_zero] at this
      · rw [Finset.sum_pair e] at hz ⊢
        exact hP _ _ (hl _ (by simp)) (hl _ (by simp)) hz
  · intro t a b
    have hζ : eta χ 1 ^ (χ.order + 2) = -1 := by have := LEVONE.eta_pow (cs := cs) χ (m := 1); rwa [one_mul] at this
    have hη : ex (Real.pi / χ.order) ^ χ.order = -1 := by
      rw [LEVONE.ex_pow, mul_div_cancel₀ _ hr0]; unfold ex; exact Complex.exp_pi_mul_I
    have hv := values hζ hη (by rw [eζ]; exact cx _) (cx _) t a b
    have hpt : ∀ t' : ℤ, eval (pt (eta χ 1) (FUSSI2.ev M k j χ.order) t t' a b) (lf L * lf (cjL L) * (lf L ^ χ.order + lf (cjL L) ^ χ.order)) =
        (fun u v : ℂ => u * v * (u ^ χ.order + v ^ χ.order)) (a * (eta χ 1 ^ t * ex (Real.pi / χ.order) ^ t) + b * (eta χ 1 ^ t' * ex (Real.pi / χ.order) ^ t'))
          (a * (eta χ 1 ^ t * (ex (Real.pi / χ.order))⁻¹ ^ t) + b * (eta χ 1 ^ t' * (ex (Real.pi / χ.order))⁻¹ ^ t')) := fun t' => by
      unfold pt
      simp only [map_mul, map_add, map_pow, lf_lin, lf_smul, e1, e2, map_zpow₀, cx]
    intro η p q
    rw [hpt, hpt]
    have hη' : η = ex (Real.pi / χ.order) := eη
    simp only [p, q, hη']
    exact hv
end MilnorFibres.LevelOneSteps
end
#print axioms MilnorFibres.LevelOneSteps.rank_two_steps
