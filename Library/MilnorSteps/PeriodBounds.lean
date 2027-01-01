/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RealOfHasHeight
public import Library.MilnorSteps.PointOfBaseE
public import Library.MilnorTools.InnerDvLast

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Lemma 8.6.

HAND PROOF

Lemma 8.6. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

(1) \emph{Step 1.} Let $C=\{x_1>\dots>x_{n-1}>|x_n|\}$, with the simple roots $\alpha_i=e_i-e_{i+1}$, $i<n$, and $\alpha_n=e_{n-1}+e_n$. Let $C_+=C\cap\{x_n>0\}$. For $x\in C_+$ and $i<n$ let $F_i(x)=\int_{x_{i+1}}^{x_i}g_x\,dp$. On this interval exactly $i$ of the factors $p^2-x_k^2$ are negative, so $F_i(x)\in\pm\ii^{im}\R_{>0}$. By Lemma 8.3 $F_i$ is a flat function, it continues to $C$, and it vanishes on the wall $x_i=x_{i+1}$. So $F_i=\pm\ii^{im}r_ip_i$ with $r_i>0$, by Lemma 3.2. The nodes $1,\dots,n-1$ form a chain, and $n$ is joined to $n-2$ only. So the odd $i\le n-1$ have one colour and the even ones the other colour, and $n$ has the colour of $n-1$. Let $c=1$ if $1\in I_1$, and $c=\ii$ if $1\in I_0$. As $m$ is odd, $\ii^m=\pm\ii$, and so $F_i\in c\,\cS_\R$ for all $i\le n-1$.

\emph{Step 2.} For $x\in C_+$ let $J(x)$ be the integral of $g_x$ over the upper half circle from $-x_n$ to $x_n$. For $0<|p|<x_n$ the function $g_x$ is an odd Laurent series $\sum a_kp^k$ in $p$, up to its sign. So its primitive without the term of $a_{-1}$ is even, and $J=-\pi\ii a_{-1}$. By Lemma 8.3 $J$ is flat, since $2J$ is a loop integral. The change of the sign of $x_n$ is a symmetry $\sigma$ of the root system and of $C$. It exchanges the walls $n-1$ and $n$ and preserves the others. So $p_i\circ\sigma=p_i$ for $i\le n-2$, since $\sigma^2=1$, and $p_{n-1}\circ\sigma=\lambda p_n$, $\lambda>0$. From (8.2) below, $a_{-1}$ is $\ii^{nm}$ times a real polynomial that is odd in $x_n$. So $J=\nu(p_{n-1}-\lambda p_n)$, and as the $p_i$ are real on $C$, $\nu\in\ii^{nm+1}\R$. By Step 1 $F_{n-1}\in\ii^{(n-1)m}\R\,p_{n-1}$ is in $c\,\cS_\R$, and $\ii^{nm+1-(n-1)m}=\ii^{m+1}=\pm1$. The nodes $n-1$ and $n$ have one colour. So $J\in c\,\cS_\R$.

\emph{Step 3.} Let $x\in C_+$. The set $\C\setminus\{0\}$ retracts by deformation onto the graph with the vertices $\pm x_k$ and the edges $[x_{i+1},x_i]$, $[-x_i,-x_{i+1}]$ and the two half circles between $\pm x_n$, such that the complement of the graph stays in itself until the end. So the integral of $g_x$ over a path between two zeros without a zero in its interior is a sum of terms $\pm\int$ over edges. By $p\mapsto-p$ the edges give $\pm F_i$ and $\pm J$. So all integrals between zeros are integral linear combinations of $F_1,\dots,F_{n-1},J$.

\emph{Step 4.} Let $x\in\Sig(W)$. Choose a path $x(u)$, $0\le u\le1$, with $x(0)=x$ and $x(1)\in C_+$ such that $x(u)$ is regular with all $x_k(u)\ne0$ for $u>0$ and that starts with a straight segment. The set $T$ of these regular points is the complement of finitely many complex hyperplanes. For $x'\in T$ a path between zeros of $\phi_{x'}$ without zeros in its interior moves with $x'$ along paths in $T$ by isotopies that fix $0$, and its integral is then a flat function that is continued along the path. Near a point of $C_+$ this flat function is a fixed integral combination of $F_1,\dots,F_{n-1},J$, because the graph of Step 3 moves in the same way. A linear relation between flat functions persists under continuation. So for all $u>0$ the integral over a path that moves with $x(u)$ is a fixed integral combination of the continuations of $F_1,\dots,F_{n-1},J$, and these are in $c\,\cS_\R$.

Let $\delta$ be a path between zeros $z,z'$ of $\phi_x$ without zeros in its interior. We may assume that $\delta$ avoids $0$ in its interior. Indeed, if $0$ is neither a zero nor a pole of $\phi_x$, a small detour around $0$ does not change the integral. Let $u>0$ be small. The zeros of $\phi_{x(u)}$ near $z$ have the form $z+uv_k$ with different $v_k$. Let $\delta_u$ start at the one with the largest $|v_k|$, go radially away from $z$ to the circle of radius $\eps$ around $z$, and then along the circle to $\delta$, and similarly at $z'$. The paths $\delta_u$ move with $x(u)$, and by the estimates in the proof of Lemma 8.5 the limit points of $\int_{\delta_u}g_{x(u)}dp$ for $u\to0$ differ from $\int_\delta g_xdp$, up to sign, by at most $c'\eps$. For $u\to0$ these functions have limits in $c\R$, by the definition of $\Sig(W)$. So the integrals over $\delta_u$ have a limit in $c\R$. As $\eps$ is arbitrary, $\int_\delta g_x\,dp\in c\R$. Choose $\tau$ with $\tau^\kappa=c^{-1}$ and use (8.1).

(2) The same proof works with $C=\{x_1>\dots>x_N\}$ and $F_i=\int_{x_{i+1}}^{x_i}P_x^{m/2}dt$. On this interval $i$ factors are negative, the odd and the even $i$ have different colours, and $\C$ retracts onto $[x_N,x_1]$, so there is no $J$.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `PLZ1.per` (Lemma 8.6). In `PLZ1S.per_sig` the constants `τ` and `c` are chosen before the point of `Σ(W)`. `m = 1` is allowed. `PLZ1.per` is the same for a larger set, with limits along a path in place of limits on a sector.
  AI reader verdict: DIFFERENT from the printed statement 8.6: the same conclusions for another set, the limits along one path from the chamber; its relation to the printed Sigma is not stated, and in part (2) c is chosen after m. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

namespace PLZ1

open Complex Set MeasureTheory Filter Topology Metric

/-- at the origin all integrals between zeros vanish -/
theorem val_zero_case {φ : ℂ → ℂ} {Pole : Set ℂ} (hP : IsClosed Pole) (hd : ∀ p, p ∉ Pole → DifferentiableAt ℂ φ p) {K : ℕ}
    (hφ : ∀ p, φ p = p ^ K) {δ g : ℝ → ℂ} {s t : ℝ} (P : IsPath φ Pole δ g s t) (h1 : δ s = 0) (h2 : δ t = 0) : val δ g s t = 0 := by
  obtain ⟨F, C, hF⟩ := P.pw
  have hK : ((K : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (K+1)
  have hS := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun τ => 2 / ((K:ℂ) + 2) * (δ τ * g τ)) (fun τ => g τ * deriv δ τ) P.le
    F.countable_toSet (continuousOn_const.mul (P.cont.mul P.gcont)) (fun τ hτ => by
      have hτ1 := hτ.1
      have hδ := (hF τ hτ1 (by simpa using hτ.2)).1.differentiableAt one_ne_zero |>.hasDerivAt
      have hgc : ContinuousAt g τ := P.gcont.continuousAt (Icc_mem_nhds hτ1.1 hτ1.2)
      have hfree := P.free τ hτ1
      have hg0 : g τ ≠ 0 := fun h0 => hfree (by rw [← P.root τ (Ioo_subset_Icc_self hτ1), h0]; ring)
      obtain ⟨r, hr, G, γ, hG⟩ := local_root hP hd (P.pole τ (Ioo_subset_Icc_self hτ1)) hfree
      obtain ⟨-, -, -, a4, a5⟩ := hG _ (mem_ball_self hr)
      obtain ⟨γ', b1, b2, b3⟩ : ∃ γ' : ℂ → ℂ, DifferentiableAt ℂ γ' (δ τ) ∧ (∀ p ∈ ball (δ τ) r, γ' p ^ 2 = φ p) ∧ γ' (δ τ) = g τ := by
        have hsq : γ (δ τ) ^ 2 = g τ ^ 2 := by rw [a4, P.root τ (Ioo_subset_Icc_self hτ1)]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h3 | h3
        · exact ⟨γ, a5, fun p hp => (hG p hp).2.2.2.1, h3⟩
        · exact ⟨fun p => -γ p, a5.neg, fun p hp => by rw [neg_sq]; exact (hG p hp).2.2.2.1, by simp only [h3, neg_neg]⟩
      have ev : g =ᶠ[𝓝 τ] fun σ => γ' (δ σ) := by
        have c1 : ContinuousAt (fun σ => γ' (δ σ) + g σ) τ := (b1.continuousAt.comp hδ.continuousAt).add hgc
        have e1 := c1.eventually_ne (y := 0) (by simp only [b3]; intro h6; exact hg0 (by linear_combination h6 / 2))
        filter_upwards [e1, hδ.continuousAt.eventually (ball_mem_nhds _ hr), Ioo_mem_nhds hτ1.1 hτ1.2] with σ x1 x2 x3
        have hsq : g σ ^ 2 = γ' (δ σ) ^ 2 := by rw [b2 _ x2, P.root σ (Ioo_subset_Icc_self x3)]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h3 | h3
        · exact h3
        · exact absurd (by rw [h3]; ring) x1
      have hg' : HasDerivAt g (deriv γ' (δ τ) * deriv δ τ) τ :=
        (b1.hasDerivAt.comp τ hδ).congr_of_eventuallyEq ev
      have hode : 2 * (g τ * (δ τ * deriv γ' (δ τ))) = K * g τ ^ 2 := by
        have x1 : HasDerivAt (fun p => γ' p ^ 2) (2 * γ' (δ τ) * deriv γ' (δ τ)) (δ τ) := by
          have := b1.hasDerivAt.mul b1.hasDerivAt
          refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)).congr_deriv (by ring)
          simp [pow_two]
        have x2 : HasDerivAt (fun p : ℂ => p ^ K) (K * δ τ ^ (K - 1)) (δ τ) := hasDerivAt_pow K _
        have x3 : (fun p => γ' p ^ 2) =ᶠ[𝓝 (δ τ)] fun p => p ^ K := by
          filter_upwards [ball_mem_nhds _ hr] with p hp; rw [b2 p hp, hφ]
        have x4 := (x1.congr_of_eventuallyEq x3.symm).unique x2
        rw [b3] at x4
        have x5 : (K:ℂ) * (δ τ ^ (K-1) * δ τ) = K * δ τ ^ K := by
          rcases Nat.eq_zero_or_pos K with h0 | h0
          · simp [h0]
          · rw [← pow_succ, Nat.sub_add_cancel h0]
        have x6 : g τ ^ 2 = δ τ ^ K := by rw [P.root τ (Ioo_subset_Icc_self hτ1), hφ]
        rw [x6]
        linear_combination δ τ * x4 + x5
      have hode' : δ τ * deriv γ' (δ τ) = K / 2 * g τ := by
        refine mul_left_cancel₀ hg0 ?_
        linear_combination hode / 2
      have := (hδ.mul hg').const_mul (2 / ((K:ℂ) + 2))
      refine this.congr_deriv ?_
      have h9 : deriv δ τ * g τ + δ τ * (deriv γ' (δ τ) * deriv δ τ) = (K + 2) / 2 * (g τ * deriv δ τ) := by
        linear_combination deriv δ τ * hode'
      rw [h9]; field_simp)
    P.integrable
  rw [val, hS, h1, h2]; simp

theorem zc_smul {n : ℕ} (x : Fin n → ℂ) {c : ℂ} (hc : c ≠ 0) : zc (fun k => c * x k) = zc x := by
  simp [zc, hc]

theorem pole_smul {n : ℕ} (x : Fin n → ℂ) {c : ℂ} (hc : c ≠ 0) (p : ℂ) : p ∈ pole (fun k => c * x k) ↔ p / c ∈ pole x := by
  simp [pole, zc_smul x hc, hc]

/-- (eq:scale) for the function `φ` -/
theorem phi_smul {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (x : Fin n → ℂ) {c : ℂ} (hc : c ≠ 0) (p : ℂ) :
    phi m (fun k => c * x k) p = (c ^ (m * (n - 1))) ^ 2 * phi m x (p / c) := by
  have hf : (Finset.univ.filter fun k => c * x k ≠ 0) = Finset.univ.filter fun k => x k ≠ 0 := by
    ext k; simp [hc]
  have hcard : zc x + (Finset.univ.filter fun k => x k ≠ 0).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun k => x k = 0)
    simpa [zc] using this
  unfold phi
  rw [zc_smul x hc, hf]
  have h1 : ∏ k ∈ Finset.univ.filter (fun k => x k ≠ 0), (p ^ 2 - (c * x k) ^ 2) ^ m
      = c ^ (2 * m * (Finset.univ.filter fun k => x k ≠ 0).card) * ∏ k ∈ Finset.univ.filter (fun k => x k ≠ 0), ((p / c) ^ 2 - x k ^ 2) ^ m := by
    rw [pow_mul, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [pow_mul, ← mul_pow]; congr 1; field_simp
  rw [h1, div_zpow]
  have h2 : c ^ (2 * (m:ℤ) * ((zc x : ℤ) - 1)) ≠ 0 := zpow_ne_zero _ hc
  have h3 : (c ^ (m * (n - 1))) ^ 2 = c ^ (2 * (m:ℤ) * ((zc x : ℤ) - 1)) * c ^ (2 * m * (Finset.univ.filter fun k => x k ≠ 0).card) := by
    rw [← zpow_natCast c (2 * m * _), ← zpow_add₀ hc, ← pow_mul, ← zpow_natCast]
    congr 1
    have hz : (zc x : ℤ) = n - (Finset.univ.filter fun k => x k ≠ 0).card := by have := congrArg (Nat.cast : ℕ → ℤ) hcard; push_cast at this; linarith
    rw [hz]; push_cast [Nat.cast_sub hn]; ring
  rw [h3]; field_simp

/-- if `c^κ · ∫ g_x dp` is real between zeros, then `c x ∈ Π_{n,m}` -/
theorem mem_of_scaled {n m : ℕ} (hn : 1 ≤ n) (x : Fin n → ℂ) {c : ℂ} (hc : c ≠ 0)
    (H : ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath (phi m x) (pole x) δ g s t → phi m x (δ s) = 0 → phi m x (δ t) = 0 →
      (c ^ (m * (n - 1) + 1) * val δ g s t).im = 0) : (fun k => c * x k) ∈ PiSet n m := by
  intro δ g s t P h1 h2
  have hN : c ^ (m * (n - 1)) ≠ 0 := pow_ne_zero _ hc
  have hz : ∀ p, phi m (fun k => c * x k) p = 0 ↔ phi m x (p / c) = 0 := fun p => by
    rw [phi_smul hn m x hc, mul_eq_zero, or_iff_right (pow_ne_zero _ hN)]
  have P' : IsPath (phi m x) (pole x) (fun τ => δ τ / c) (fun τ => g τ / c ^ (m * (n - 1))) s t := by
    refine ⟨P.le, P.cont.div_const _, ?_, P.gcont.div_const _, fun τ hτ => ?_, fun τ hτ h => P.pole τ hτ ((pole_smul x hc _).2 h),
      fun τ hτ h => P.free τ hτ ((hz _).2 h)⟩
    · obtain ⟨F, C, hF⟩ := P.pw
      refine ⟨F, C / ‖c‖, fun τ hτ hn => ⟨(hF τ hτ hn).1.div_const _, ?_⟩⟩
      rw [deriv_div_const, norm_div]
      exact div_le_div_of_nonneg_right (hF τ hτ hn).2 (norm_nonneg _)
    · rw [div_pow, P.root τ hτ, phi_smul hn m x hc]; field_simp
  have := H _ _ s t P' ((hz _).1 h1) ((hz _).1 h2)
  rw [← this]; congr 1
  unfold val
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [deriv_div_const]
  rw [pow_succ]; field_simp

theorem phi_at_zero {n m : ℕ} (hn : 1 ≤ n) (p : ℂ) : phi m (0 : Fin n → ℂ) p = p ^ (2 * m * (n - 1)) := by
  have : zc (0 : Fin n → ℂ) = n := by simp [zc]
  unfold phi
  rw [this]; simp only [Pi.zero_apply, ne_eq, not_true_eq_false, Finset.filter_false, Finset.prod_empty, mul_one]
  rw [← zpow_natCast]; congr 1; push_cast [Nat.cast_sub hn]; ring

def UNIT_PER : Prop :=
  (∀ (n : ℕ) [Fact (4 ≤ n)] (m : ℕ), Odd m → ∀ χ : Fin n → Bool, THMRED.IsCol (fun i j => (CartanMatrix.D n i j : ℝ)) χ →
    ∃ τ : ℂ, τ ≠ 0 ∧ ∀ z ∈ REDS.SIG1S (DNPOS.Phi n) (DNPOS.dv n) χ m (2 * n - 2), (fun k => τ * DNPOS.toC n z k) ∈ PiSet n m) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, Odd m → ∀ χ : Fin r → Bool, THMRED.IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ →
    ∃ c : ℂ, (c = 1 ∨ c = I) ∧ ∀ z ∈ REDS.SIG1S (ANPOS.PhA r) ANPOS.aA χ m (r + 1),
      ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath (fun t => ∏ l, (t - ANPOS.cA r z l) ^ m) ∅ δ g s t →
        (∃ k, δ s = ANPOS.cA r z k) → (∃ k, δ t = ANPOS.cA r z k) → (c⁻¹ * val δ g s t).im = 0)

theorem per : UNIT_PER := by
  constructor
  · intro n hn4 m hm χ hχ
    have hn : 1 ≤ n := by have := hn4.out; omega
    have hm1 := hm.pos
    obtain ⟨e, he, H⟩ := DNPOS.point_of_base n hm (DNPOS.baseReal (n := n) m hm χ hχ)
    obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq e (n := m * (n - 1) + 1) (Nat.succ_pos _)
    have hτ0 : τ ≠ 0 := by rintro rfl; rw [zero_pow (Nat.succ_ne_zero _)] at hτ; exact he hτ.symm
    refine ⟨τ, hτ0, fun z hz => mem_of_scaled hn _ hτ0 fun δ g s t P h1 h2 => ?_⟩
    rw [hτ]
    rcases H z hz with h0 | h0
    · rw [h0] at P h1 h2
      have hK : 2 * m * (n - 1) ≠ 0 := by have := hn4.out; exact mul_ne_zero (by omega) (by omega)
      rw [phi_at_zero hn] at h1 h2
      rw [val_zero_case (pole_isClosed _) (fun p hp => phi_differentiableAt m _ hp) (phi_at_zero hn) P ((pow_eq_zero_iff hK).1 h1) ((pow_eq_zero_iff hK).1 h2)]
      simp
    · exact real_of_hasHeight he h0 P h1 h2
  · intro r hr m hm χ hχ
    have hm1 := hm.pos
    obtain ⟨e, he, H⟩ := PLZ1A.periodsA hr hm χ hχ
    have key : ∀ z ∈ REDS.SIG1S (ANPOS.PhA r) ANPOS.aA χ m (r + 1),
      ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath (fun t => ∏ l, (t - ANPOS.cA r z l) ^ m) ∅ δ g s t →
        (∃ k, δ s = ANPOS.cA r z k) → (∃ k, δ t = ANPOS.cA r z k) → (e * val δ g s t).im = 0 := by
      intro z hz δ g s t P h1 h2
      have hdiff : ∀ p, p ∉ (∅ : Set ℂ) → DifferentiableAt ℂ (fun t => ∏ l, (t - ANPOS.cA r z l) ^ m) p := fun p _ => by fun_prop
      rcases H z hz with h0 | ⟨h, hh⟩
      · obtain ⟨k, hk⟩ := h1; obtain ⟨k', hk'⟩ := h2
        rw [h0] at hk hk'
        rw [val_zero_case (K := m * (r + 1)) isClosed_empty hdiff (fun p => by rw [h0]; simp [← pow_mul]) P hk hk']; simp
      · set κ : ℝ := m * (r + 1 : ℕ) / 2 + 1 with hκ
        have hκ0 : 0 < κ := by positivity
        have hkp : ANPOS.kpA (r + 1) m = (κ : ℂ) := by unfold ANPOS.kpA; rw [hκ]; push_cast; ring
        have he0 : e * ANPOS.kpA (r + 1) m ≠ 0 := by
          rw [hkp]; refine mul_ne_zero (by rcases he with rfl | rfl <;> simp) (by exact_mod_cast hκ0.ne')
        have P' : IsPath (fun t => (e * ANPOS.kpA (r + 1) m) ^ 2 * ∏ l, (t - ANPOS.cA r z l) ^ m) ∅ δ (fun τ => e * ANPOS.kpA (r + 1) m * g τ) s t :=
          ⟨P.le, P.cont, P.pw, continuousOn_const.mul P.gcont, fun τ hτ => by rw [← P.root τ hτ]; ring, P.pole, fun τ hτ => mul_ne_zero (pow_ne_zero _ he0) (P.free τ hτ)⟩
        have hzero : ∀ p, (∃ k, p = ANPOS.cA r z k) → (e * ANPOS.kpA (r + 1) m) ^ 2 * ∏ l, (p - ANPOS.cA r z l) ^ m = 0 := by
          rintro p ⟨k, rfl⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [sub_self, zero_pow (by omega)]), mul_zero]
        have h3 := real_of_height isClosed_empty (fun p hp => (hdiff p hp).continuousAt.const_mul _) (by rw [compl_empty]; exact hh) P' (hzero _ h1) (hzero _ h2)
        have h4 : val δ (fun τ => e * ANPOS.kpA (r + 1) m * g τ) s t = κ * (e * val δ g s t) := by
          unfold val
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          congr 1; ext τ; rw [hkp]; ring
        rw [h4, Complex.im_ofReal_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_left hκ0.ne'
    rcases he with rfl | rfl
    · exact ⟨1, Or.inl rfl, fun z hz δ g s t P h1 h2 => by simpa using key z hz δ g s t P h1 h2⟩
    · refine ⟨I, Or.inr rfl, fun z hz δ g s t P h1 h2 => ?_⟩
      have := key z hz δ g s t P h1 h2
      rw [Complex.inv_I, neg_mul, Complex.neg_im, this, neg_zero]

end PLZ1
