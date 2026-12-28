/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Remark 9.3 (level one): the formula and the positive real part for n = 2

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
As printed. Put `α = π/(h+2)`, `β = π/h`, `e(x) = exp(ix)`. Then `ζ^t e_t` has the coordinates `e(tα) e(±tβ)`, and `e(tα)^(h+2) = e(tβ)^h = (-1)^t`. So the factor of the two coordinates cancels in `f`, and
`f(x) = p^(h+1) q + q^(h+1) p` with `p = a + b e(α+β)`, `q = a + b e(α-β)` for `t' = t+1`; for `t' = t+h+1` the numbers change to the conjugates. The binomial theorem gives the coefficient of
`a^(h+2-j) b^j`; the real part of a pair of terms is `2 cos(jα) cos(jβ)` or `2 cos(jα) cos((j-2)β)`. The symmetry `c_j = c_(h+2-j)` is `cos(π - x) = -cos x` three times. For `1 ≤ j ≤ (h+2)/2` the three
printed cases `j ≤ h/2`, `j = (h+1)/2`, `j = (h+2)/2` give `c_j ≥ 0`. So `Re f ≥ c_0 a^(h+2) + c_(h+2) b^(h+2)`.

FIDELITY STATEMENT
`level_one_positive`: for `h ≥ 3`, integers `t, t'` with `t' - t = 1` or `h + 1`, and `a, b ≥ 0`: the printed formula for `Re f(a ζ^t e_t + b ζ^t' e_t')`, `c_0 = c_(h+2) = 2`, `c_j = c_(h+2-j)`, `c_j ≥ 0`,
`Re f ≥ 2a^(h+2) + 2b^(h+2)`, and `Re f > 0` if `(a,b) ≠ (0,0)`. A point is given by its coordinates `(z₁, z₂)`; `ev h t` is `e_t`, `ze h` is `ζ`, `c h j` is `c_j` (the binomial number with `j - 1` is `0` for
`j = 0`). `h ≥ 3` holds for each irreducible group of rank two. The sentence that each point of `C_1` has this form up to `W` is not stated here; the theorem for rank two is `LevelOneFree.level_one`.

READER VERDICTS

* `level_one_positive`: SAME as the printed statement 9.3: the displayed formula for Re f(x), the c_j, their symmetry and sign, and the lower bound, for h >= 3 and t'-t = 1 or h+1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.LevelOneRankTwo
open Finset Real

/-- `e(x) = exp(ix)` -/
def e (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by unfold e; rw [← Complex.exp_neg]; congr 1; push_cast; ring
theorem e_zpow (x : ℝ) (t : ℤ) : e x ^ t = e (t * x) := by unfold e; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
theorem e_pow (x : ℝ) (t : ℕ) : e x ^ t = e (t * x) := by unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
theorem e_re (x : ℝ) : (e x).re = cos x := Complex.exp_ofReal_mul_I_re x
theorem e_conj (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by unfold e; rw [← Complex.exp_conj]; congr 1; simp
theorem e_pi : e π = -1 := by unfold e; exact Complex.exp_pi_mul_I
theorem e_ne (x : ℝ) : e x ≠ 0 := Complex.exp_ne_zero _

/-- the good form `z₁ z₂ (z₁^h + z₂^h)` of level one -/
def f (h : ℕ) (z : ℂ × ℂ) : ℂ := z.1 * z.2 * (z.1 ^ h + z.2 ^ h)
/-- the vector `e_t` of `V`: `z₁(e_t) = exp(πit/h)`, `z₂ = conj z₁` -/
def ev (h : ℕ) (t : ℤ) : ℂ × ℂ := (e (t * (π / h)), e (-(t * (π / h))))
/-- `ζ = exp(πi/(h+2))` -/
def ze (h : ℕ) : ℂ := e (π / ((h : ℝ) + 2))
/-- the coefficients `c_j`; the binomial number with `j - 1` is `0` for `j = 0` -/
def c (h j : ℕ) : ℝ := 2 * cos (π * j / (h + 2)) * ((h + 1).choose j * cos (π * j / h) + (if j = 0 then 0 else ((h + 1).choose (j - 1) : ℝ)) * cos (π * ((j : ℝ) - 2) / h))

theorem binom (n : ℕ) (a b w w' : ℂ) : (a + b * w) ^ n * (a + b * w') =
    ∑ j ∈ range (n + 2), a ^ (n + 1 - j) * b ^ j * ((n.choose j : ℂ) * w ^ j + (if j = 0 then 0 else (n.choose (j - 1) : ℂ)) * (w ^ (j - 1) * w')) := by
  have h1 : (a + b * w) ^ n = ∑ j ∈ range (n + 1), a ^ (n - j) * b ^ j * w ^ j * (n.choose j : ℂ) := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
  have h2 : ∑ j ∈ range (n + 2), a ^ (n + 1 - j) * b ^ j * ((n.choose j : ℂ) * w ^ j) = a * (a + b * w) ^ n := by
    rw [sum_range_succ, Nat.choose_succ_self, h1, mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : n + 1 - j = (n - j) + 1 := by have := mem_range.1 hj; omega
    rw [this, pow_succ]; ring
  have h3 : ∑ j ∈ range (n + 2), a ^ (n + 1 - j) * b ^ j * ((if j = 0 then 0 else (n.choose (j - 1) : ℂ)) * (w ^ (j - 1) * w')) = b * w' * (a + b * w) ^ n := by
    rw [sum_range_succ', h1, mul_sum]
    simp only [if_true, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel, show n + 1 - (j + 1) = n - j by omega, pow_succ]; ring
  simp only [mul_add (_ * _ : ℂ)]
  rw [sum_add_distrib, h2, h3]; ring

/-- the real part of `p^(h+1) q + q^(h+1) p` -/
theorem re_sum {h : ℕ} (hh : 0 < h) (a b : ℝ) :
    (((a : ℂ) + b * e (π / ((h : ℝ) + 2) + π / h)) ^ (h + 1) * (a + b * e (π / ((h : ℝ) + 2) - π / h)) +
      ((a : ℂ) + b * e (π / ((h : ℝ) + 2) - π / h)) ^ (h + 1) * (a + b * e (π / ((h : ℝ) + 2) + π / h))).re =
    ∑ j ∈ range (h + 3), c h j * a ^ (h + 2 - j) * b ^ j := by
  rw [binom, binom, ← sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  set α := π / ((h : ℝ) + 2) with hα
  set β := π / (h : ℝ) with hβ
  have hc : c h j = 2 * cos (j * α) * ((h + 1).choose j * cos (j * β) + (if j = 0 then 0 else ((h + 1).choose (j - 1) : ℝ)) * cos (((j : ℝ) - 2) * β)) := by
    unfold c; rw [hα, hβ, show π * j / ((h : ℝ) + 2) = j * (π / ((h : ℝ) + 2)) by ring, show π * j / (h : ℝ) = j * (π / h) by ring, show π * ((j : ℝ) - 2) / (h : ℝ) = ((j : ℝ) - 2) * (π / h) by ring]
  have key : ∀ (r u v : ℝ) (x y x' y' : ℂ), ((((r : ℝ) : ℂ) * ((u : ℂ) * x + (v : ℂ) * y)) + (((r : ℝ) : ℂ) * ((u : ℂ) * x' + (v : ℂ) * y'))).re = r * (u * (x.re + x'.re) + v * (y.re + y'.re)) := fun r u v x y x' y' => by
    simp only [Complex.add_re, Complex.re_ofReal_mul]; ring
  have e1 : ((a : ℂ) ^ (h + 1 + 1 - j) * (b : ℂ) ^ j) = ((a ^ (h + 2 - j) * b ^ j : ℝ) : ℂ) := by push_cast; rfl
  have e2 : ((h + 1).choose j : ℂ) = (((h + 1).choose j : ℝ) : ℂ) := by push_cast; rfl
  have e3 : (if j = 0 then 0 else ((h + 1).choose (j - 1) : ℂ)) = ((if j = 0 then 0 else ((h + 1).choose (j - 1) : ℝ) : ℝ) : ℂ) := by split_ifs <;> push_cast <;> rfl
  rw [e1, e2, e3, key, hc]
  have r1 : (e (α + β) ^ j).re + (e (α - β) ^ j).re = 2 * cos (j * α) * cos (j * β) := by
    rw [e_pow, e_pow, e_re, e_re, mul_add, mul_sub, cos_add, cos_sub]; ring
  rw [r1]
  by_cases hj : j = 0
  · rw [if_pos hj]; ring
  · have r2 : (e (α + β) ^ (j - 1) * e (α - β)).re + (e (α - β) ^ (j - 1) * e (α + β)).re = 2 * cos (j * α) * cos (((j : ℝ) - 2) * β) := by
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [e_pow, e_pow, ← e_add, ← e_add, e_re, e_re, hj1,
        show ((j : ℝ) - 1) * (α + β) + (α - β) = j * α + ((j : ℝ) - 2) * β by ring, show ((j : ℝ) - 1) * (α - β) + (α + β) = j * α - ((j : ℝ) - 2) * β by ring, cos_add, cos_sub]
      ring
    rw [r2]; ring

theorem c_zero {h : ℕ} : c h 0 = 2 := by simp [c]
/-- `c_j = c_(h+2-j)` -/
theorem c_symm {h j : ℕ} (hh : 0 < h) (hj : j ≤ h + 2) : c h (h + 2 - j) = c h j := by
  have hh0 : (h : ℝ) ≠ 0 := by positivity
  have hh2 : (h : ℝ) + 2 ≠ 0 := by positivity
  have hc : ((h + 2 - j : ℕ) : ℝ) = (h : ℝ) + 2 - j := by rw [Nat.cast_sub hj]; push_cast; ring
  have a1 : cos (π * ((h + 2 - j : ℕ) : ℝ) / (h + 2)) = -cos (π * j / (h + 2)) := by
    rw [hc, show π * ((h : ℝ) + 2 - j) / (h + 2) = π - π * j / (h + 2) by field_simp, cos_pi_sub]
  have a2 : cos (π * ((h + 2 - j : ℕ) : ℝ) / h) = -cos (π * ((j : ℝ) - 2) / h) := by
    rw [hc, show π * ((h : ℝ) + 2 - j) / h = π - π * ((j : ℝ) - 2) / h by field_simp; ring, cos_pi_sub]
  have a3 : cos (π * (((h + 2 - j : ℕ) : ℝ) - 2) / h) = -cos (π * j / h) := by
    rw [hc, show π * ((h : ℝ) + 2 - j - 2) / h = π - π * j / h by field_simp; ring, cos_pi_sub]
  have b1 : ((h + 1).choose (h + 2 - j) : ℝ) = if j = 0 then 0 else ((h + 1).choose (j - 1) : ℝ) := by
    split_ifs with h0
    · rw [h0]; simp [Nat.choose_eq_zero_of_lt]
    · rw [show h + 2 - j = h + 1 - (j - 1) by omega, Nat.choose_symm (by omega)]
  have b2 : (if h + 2 - j = 0 then 0 else ((h + 1).choose (h + 2 - j - 1) : ℝ)) = ((h + 1).choose j : ℝ) := by
    split_ifs with h0
    · rw [show j = h + 1 + 1 by omega, Nat.choose_succ_self]; simp
    · rw [show h + 2 - j - 1 = h + 1 - j by omega, Nat.choose_symm (by omega)]
  unfold c
  rw [a1, a2, a3, b1, b2]; ring

theorem c_half {h j : ℕ} (hh : 3 ≤ h) (hj : 2 * j ≤ h + 2) : 0 ≤ c h j := by
  have hr : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := by linarith
  have hjr : 2 * (j : ℝ) ≤ h + 2 := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have p0 := pi_pos
  have k1 : 0 ≤ cos (π * j / (h + 2)) := by
    refine cos_nonneg_of_neg_pi_div_two_le_of_le (by have : 0 ≤ π * j / (h + 2) := by positivity
                                                     linarith) ?_
    rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [c_zero]; norm_num
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hi : (if j = 0 then 0 else ((h + 1).choose (j - 1) : ℝ)) = ((h + 1).choose (j - 1) : ℝ) := if_neg (by omega)
  unfold c; rw [hi]
  rcases (show 2 * j ≤ h ∨ 2 * j = h + 1 ∨ 2 * j = h + 2 by omega) with h1 | h1 | h1
  · have h1r : 2 * (j : ℝ) ≤ h := by exact_mod_cast h1
    have k2 : 0 ≤ cos (π * j / h) := by
      refine cos_nonneg_of_neg_pi_div_two_le_of_le (by have : 0 ≤ π * j / h := by positivity
                                                       linarith) ?_
      rw [div_le_div_iff₀ hh0 two_pos]; nlinarith
    have k3 : 0 ≤ cos (π * ((j : ℝ) - 2) / h) := by
      refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
      · rw [neg_le_iff_add_nonneg, div_add_div _ _ hh0.ne' two_ne_zero]; exact div_nonneg (by nlinarith) (by linarith)
      · rw [div_le_div_iff₀ hh0 two_pos]; nlinarith
    positivity
  · have h1r : 2 * (j : ℝ) = h + 1 := by exact_mod_cast h1
    set θ := π / (2 * h) with hθ
    have t0 : 0 < θ := by positivity
    have t1 : θ ≤ π / 6 := by rw [hθ]; exact div_le_div_of_nonneg_left p0.le (by norm_num) (by linarith)
    have k2 : cos (π * j / h) = -sin θ := by
      rw [show π * j / h = θ + π / 2 by rw [hθ]; field_simp; linarith, cos_add_pi_div_two]
    have k3 : cos (π * ((j : ℝ) - 2) / h) = sin (3 * θ) := by
      rw [show π * ((j : ℝ) - 2) / h = π / 2 - 3 * θ by rw [hθ]; field_simp; linarith, cos_pi_div_two_sub]
    have s0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi t0 (by linarith)
    have s1 : sin θ ≤ 1 / 2 := by rw [← sin_pi_div_six]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) t1
    have s2 : 2 * sin θ ≤ sin (3 * θ) := by rw [sin_three_mul]; nlinarith [mul_pos s0 s0]
    have b0 : (h + 1).choose j * j = (h + 1).choose (j - 1) * (j + 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have := Nat.choose_succ_right_eq (h + 1) k
      rw [Nat.add_sub_cancel, this]; congr 1; omega
    have b1 : ((h + 1).choose j : ℝ) * j = ((h + 1).choose (j - 1) : ℝ) * (j + 1) := by exact_mod_cast b0
    have b2 : (0 : ℝ) ≤ ((h + 1).choose (j - 1) : ℝ) := Nat.cast_nonneg _
    have b3 : ((h + 1).choose j : ℝ) ≤ 2 * ((h + 1).choose (j - 1) : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < j)
      rw [b1]; nlinarith
    rw [k2, k3]
    refine mul_nonneg (by linarith) ?_
    nlinarith [mul_le_mul_of_nonneg_right b3 s0.le, mul_le_mul_of_nonneg_left s2 b2]
  · have h1r : 2 * (j : ℝ) = h + 2 := by exact_mod_cast h1
    rw [show π * j / ((h : ℝ) + 2) = π / 2 by rw [← h1r]; field_simp, cos_pi_div_two]; simp

theorem c_nonneg {h j : ℕ} (hh : 3 ≤ h) (hj : j ≤ h + 2) : 0 ≤ c h j := by
  rcases le_total (2 * j) (h + 2) with h1 | h1
  · exact c_half hh h1
  · rw [← c_symm (by omega) hj]; exact c_half hh (by omega)

/-- the value of the form at a point of a cone -/
theorem f_val {h : ℕ} (hh : 0 < h) (t t' : ℤ) (a b : ℝ) :
    (t' = t + 1 → f h ((a : ℂ) • (ze h ^ t • ev h t) + (b : ℂ) • (ze h ^ t' • ev h t')) =
      ((a : ℂ) + b * e (π / ((h : ℝ) + 2) + π / h)) ^ (h + 1) * (a + b * e (π / ((h : ℝ) + 2) - π / h)) + ((a : ℂ) + b * e (π / ((h : ℝ) + 2) - π / h)) ^ (h + 1) * (a + b * e (π / ((h : ℝ) + 2) + π / h))) ∧
    (t' = t + h + 1 → f h ((a : ℂ) • (ze h ^ t • ev h t) + (b : ℂ) • (ze h ^ t' • ev h t')) =
      (starRingEnd ℂ) (((a : ℂ) + b * e (π / ((h : ℝ) + 2) + π / h)) ^ (h + 1) * (a + b * e (π / ((h : ℝ) + 2) - π / h)) + ((a : ℂ) + b * e (π / ((h : ℝ) + 2) - π / h)) ^ (h + 1) * (a + b * e (π / ((h : ℝ) + 2) + π / h)))) := by
  have hh0 : (h : ℝ) ≠ 0 := by positivity
  have hh2 : (h : ℝ) + 2 ≠ 0 := by positivity
  set α := π / ((h : ℝ) + 2) with hα
  set β := π / (h : ℝ) with hβ
  have hα' : (h : ℝ) * α + 2 * α = π := by rw [hα]; field_simp
  have hβ' : (h : ℝ) * β = π := by rw [hβ]; field_simp
  set u := e (t * α) with hu
  set v := e (t * β) with hv
  have hz : ∀ s : ℤ, ze h ^ s = e (s * α) := fun s => e_zpow _ _
  have eps : ∃ ε : ℂ, ε * ε = 1 ∧ u ^ (h + 2) = ε ∧ v ^ h = ε ∧ v⁻¹ ^ h = ε := by
    refine ⟨e (t * π), ?_, ?_, ?_, ?_⟩
    · rw [← e_zpow, e_pi, ← mul_zpow]; norm_num
    · rw [hu, e_pow]; congr 1; push_cast; linear_combination (t : ℝ) * hα'
    · rw [hv, e_pow]; congr 1; linear_combination (t : ℝ) * hβ'
    · rw [hv, inv_pow, e_pow, show (h : ℝ) * (t * β) = t * π by linear_combination (t : ℝ) * hβ', ← e_zpow, e_pi, ← inv_zpow]; norm_num
  obtain ⟨ε, he, h1, h2, h3⟩ := eps
  have hv0 : v * v⁻¹ = 1 := mul_inv_cancel₀ (e_ne _)
  have main : ∀ p q : ℂ, f h (u * v * p, u * v⁻¹ * q) = p ^ (h + 1) * q + q ^ (h + 1) * p := fun p q => by
    show u * v * p * (u * v⁻¹ * q) * ((u * v * p) ^ h + (u * v⁻¹ * q) ^ h) = _
    calc _ = u ^ (h + 2) * (v * v⁻¹) * (p * q) * (v ^ h * p ^ h + v⁻¹ ^ h * q ^ h) := by rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
      _ = _ := by rw [h1, h2, h3, hv0]; linear_combination (p ^ (h + 1) * q + q ^ (h + 1) * p) * he
  constructor
  · rintro rfl
    rw [← main]; congr 1
    refine Prod.ext ?_ ?_
    · show (a : ℂ) * (ze h ^ t * e (t * β)) + b * (ze h ^ (t + 1) * e (((t + 1 : ℤ) : ℝ) * β)) = _
      rw [hz, hz, show ((t + 1 : ℤ) : ℝ) * α = t * α + α by push_cast; ring, show ((t + 1 : ℤ) : ℝ) * β = t * β + β by push_cast; ring, e_add, e_add, e_add]; ring
    · show (a : ℂ) * (ze h ^ t * e (-(t * β))) + b * (ze h ^ (t + 1) * e (-(((t + 1 : ℤ) : ℝ) * β))) = _
      rw [hz, hz, show ((t + 1 : ℤ) : ℝ) * α = t * α + α by push_cast; ring, show -(((t + 1 : ℤ) : ℝ) * β) = -(t * β) + -β by push_cast; ring, show α - β = α + -β from sub_eq_add_neg _ _, e_add, e_add, e_add, e_add, e_neg (t * β)]; ring
  · rintro rfl
    have hc : (starRingEnd ℂ) (((a : ℂ) + b * e (α + β)) ^ (h + 1) * (a + b * e (α - β)) + ((a : ℂ) + b * e (α - β)) ^ (h + 1) * (a + b * e (α + β))) =
        ((a : ℂ) + b * e (-(α - β))) ^ (h + 1) * (a + b * e (-(α + β))) + ((a : ℂ) + b * e (-(α + β))) ^ (h + 1) * (a + b * e (-(α - β))) := by
      simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, e_conj]; ring
    rw [hc, ← main]; congr 1
    have s1 : ((t + h + 1 : ℤ) : ℝ) * α = t * α + (π + -α) := by push_cast; linear_combination hα'
    refine Prod.ext ?_ ?_
    · show (a : ℂ) * (ze h ^ t * e (t * β)) + b * (ze h ^ (t + h + 1) * e (((t + h + 1 : ℤ) : ℝ) * β)) = _
      rw [hz, hz, s1, show ((t + h + 1 : ℤ) : ℝ) * β = t * β + (π + β) by push_cast; linear_combination hβ', show -(α - β) = -α + β by ring, e_add, e_add, e_add, e_add, e_add, e_pi]; ring
    · show (a : ℂ) * (ze h ^ t * e (-(t * β))) + b * (ze h ^ (t + h + 1) * e (-(((t + h + 1 : ℤ) : ℝ) * β))) = _
      rw [hz, hz, s1, show -(((t + h + 1 : ℤ) : ℝ) * β) = -(t * β) + (-π + -β) by push_cast; linear_combination -hβ', show -(α + β) = -α + -β by ring, e_add, e_add, e_add, e_add, e_add, e_pi, e_neg π, e_pi, e_neg (t * β)]
      norm_num; ring

/-- the positivity in Remark 9.3 for `n = 2` -/
theorem level_one_positive {h : ℕ} (hh : 3 ≤ h) {t t' : ℤ} (ht : t' - t = 1 ∨ t' - t = h + 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (f h ((a : ℂ) • (ze h ^ t • ev h t) + (b : ℂ) • (ze h ^ t' • ev h t'))).re = ∑ j ∈ range (h + 3), c h j * a ^ (h + 2 - j) * b ^ j ∧
    c h 0 = 2 ∧ c h (h + 2) = 2 ∧ (∀ j ≤ h + 2, c h j = c h (h + 2 - j)) ∧ (∀ j ≤ h + 2, 0 ≤ c h j) ∧
    2 * a ^ (h + 2) + 2 * b ^ (h + 2) ≤ (f h ((a : ℂ) • (ze h ^ t • ev h t) + (b : ℂ) • (ze h ^ t' • ev h t'))).re ∧
    (¬ (a = 0 ∧ b = 0) → 0 < (f h ((a : ℂ) • (ze h ^ t • ev h t) + (b : ℂ) • (ze h ^ t' • ev h t'))).re) := by
  have h0 : 0 < h := by omega
  have h1 : (f h ((a : ℂ) • (ze h ^ t • ev h t) + (b : ℂ) • (ze h ^ t' • ev h t'))).re = ∑ j ∈ range (h + 3), c h j * a ^ (h + 2 - j) * b ^ j := by
    rw [← re_sum h0]
    rcases ht with ht | ht
    · rw [(f_val h0 t t' a b).1 (by linarith)]
    · rw [(f_val h0 t t' a b).2 (by linarith), Complex.conj_re]
  have c2 : c h (h + 2) = 2 := by have := c_symm (h := h) (j := 0) h0 (by omega); rw [Nat.sub_zero, c_zero] at this; exact this
  have h2 : 2 * a ^ (h + 2) + 2 * b ^ (h + 2) ≤ ∑ j ∈ range (h + 3), c h j * a ^ (h + 2 - j) * b ^ j := by
    rw [sum_range_succ, sum_range_succ', c2, c_zero, Nat.sub_self, Nat.sub_zero, pow_zero, pow_zero]
    have : 0 ≤ ∑ k ∈ range (h + 1), c h (k + 1) * a ^ (h + 2 - (k + 1)) * b ^ (k + 1) := sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (c_nonneg hh (by have := mem_range.1 hj; omega)) (pow_nonneg ha _)) (pow_nonneg hb _)
    linarith
  refine ⟨h1, c_zero, c2, fun j hj => (c_symm h0 hj).symm, fun j hj => c_nonneg hh hj, h1 ▸ h2, fun hn => ?_⟩
  rw [h1]
  refine lt_of_lt_of_le ?_ h2
  rcases ha.lt_or_eq with h3 | h3
  · have := pow_pos h3 (h + 2); have := pow_nonneg hb (h + 2); linarith
  · have h4 : 0 < b := hb.lt_of_ne fun h4 => hn ⟨h3.symm, h4.symm⟩
    have := pow_pos h4 (h + 2); have := pow_nonneg ha (h + 2); linarith
end MilnorFibres.LevelOneRankTwo
end
#print axioms MilnorFibres.LevelOneRankTwo.level_one_positive
