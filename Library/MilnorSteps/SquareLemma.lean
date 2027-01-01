/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.OrderStep

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Lemma 8.10.

HAND PROOF

Lemma 8.10. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

Let $x$ be such a point. By Proposition 8.9 $\phi_x=S^2$, so each zero of $\phi_x$ outside $0$ has even order. As $m$ is odd, each nonzero number occurs an even number of times among the $x_k^2$. So after a signed permutation $x=(y_1,y_1,\dots,y_q,y_q)$ with $n=2q$ or $x=(y_1,y_1,\dots,y_q,y_q,0)$ with $n=2q+1$. Let $Y_0$ be the space of these vectors, with the coordinates $y\in\C^q$. Put
\[
S_y=p^{-m}\prod_i(p^2-y_i^2)^m\ (n\text{ even}),\qquad S_y=\prod_i(p^2-y_i^2)^m\ (n\text{ odd}),
\]
write $S_y=\sum s_kp^k$ and $B_y=\sum_{k\ne-1}s_kp^{k+1}/(k+1)$. Then $B_y(y_i)$ is a polynomial in $y$, homogeneous of degree $\kappa$. This is clear for odd $n$. For even $n$ and $k=-m+2j<-1$ the coefficient $s_k$ is a combination of products $\prod_ly_l^{2(m-j_l)}$ with $\sum j_l=j$, so $s_ky_i^{k+1}$ has in $y_i$ an exponent of at least $2(m-j)-m+2j+1=m+1$. Let
\[
k(y)=\sum_{i<l}(B_y(y_i)-B_y(y_l))^2\ (n\text{ even}),\qquad k(y)=\sum_iB_y(y_i)^2\ (n\text{ odd}).
\]
For even $n$ the function $B_y$ is even in $p$, and for odd $n$ it is odd in $p$. It depends only on the $y_l^2$. So $k$ is a symmetric polynomial in the $y_i^2$, homogeneous of degree $2\kappa$. The power sums of the $x_k^2$ restrict on $Y_0$ to twice the power sums of the $y_i^2$. So there is a symmetric polynomial $A_1$ in the $x_k^2$ of degree $2\kappa$ in $x$ with $A_1|_{Y_0}=k$. We show that $k(y)>0$ for the given point.

We have $S=\pm S_y$, and $s_{-1}=\pm r_1=0$ for even $n$. So $B_y'=S_y$. Let $\pm\eta_1,\dots,\pm\eta_s$ be the different nonzero numbers $\pm y_i$, let $\eta_t$ or $-\eta_t$ occur $M_t$ times among the $y_i$, and let $M$ be the number of the $i$ with $y_i=0$. So $M+\sum M_t=q$.

\emph{$n$ even.} All $y_i$ are zeros of $\phi_x$, also if $y_i=0$, because then $a(x)\ge2$. So the differences $B_y(y_i)-B_y(y_l)$ are $\pm$ integrals of $g_x$ between zeros, and they are real. So $k(y)\ge0$. Suppose $k(y)=0$. Then all $B_y(y_i)$ are equal to one number $c$. If $M=0$, then $p^{m-1}(B_y(p)-c)$ is a nonzero polynomial of degree $m+N=mn$. As $S_y$ has a zero of order $mM_t$ at $\pm\eta_t$ and $B_y-c$ is even, it has zeros of order at least $mM_t+1$ at $\pm\eta_t$. So $mn\ge2\sum_t(mM_t+1)=mn+2s$. This is a contradiction. If $M\ge1$, then $c=B_y(0)=0$, and $B_y$ is a polynomial of degree $N+1=2mq-m+1$ with a zero of order $2mM-m+1$ at $0$ and zeros of order at least $mM_t+1$ at $\pm\eta_t$. So $2mq-m+1\ge2mM-m+1+2m(q-M)+2s$, so $s=0$ and $y=0$. This is excluded.

\emph{$n$ odd.} If $y_i\ne0$, then $\pm y_i$ are zeros of $\phi_x$, and $2B_y(y_i)=B_y(y_i)-B_y(-y_i)$ is real. If $y_i=0$, it is $0$. So $k(y)\ge0$. If $k(y)=0$, then $B_y$, of degree $N+1=2mq+1$, has a zero of order $2mM+1$ at $0$ and zeros of order at least $mM_t+1$ at $\pm\eta_t$. So $2mq+1\ge2mM+1+2m(q-M)+2s$, and again $s=0$ and $y=0$.

The Lean proof writes the polynomial directly, and not from its restriction to a subset as the print does.

FIDELITY STATEMENT

* `PLZ1.square` (Lemma 8.10). The theorem is for `n ≥ 2` and odd `m`.
  AI reader verdict: SAME, Lemma 8.10: n >= 2, m odd; symmetric in the x_k^2, degree 2N+2, the value is real and positive at all the printed points. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

namespace PLZ1

open Complex Set Filter Topology DNPOS Metric MeasureTheory

variable {n : ℕ}

theorem phi_zero_sub {m : ℕ} (hm : 1 ≤ m) (x : Fin n → ℂ) : {p : ℂ | p = 0 ∨ phi m x p = 0} ⊆ ({0} : Set ℂ) ∪ range x ∪ range (fun k => - x k) := by
  intro p hp
  by_cases h0 : p = 0
  · left; left; exact h0
  have h2 : phi m x p = 0 := hp.resolve_left h0
  obtain ⟨k, hk⟩ := (phi_eq_zero_iff (by omega) x h0).1 h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with h | h
  · left; right; exact ⟨k, h.symm⟩
  · right; exact ⟨k, h.symm⟩

/-- at a point with `φ_x = S²` the function `Im B` has one value at all `± x_i` -/
theorem im_const (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {x : Fin n → ℂ} (hx : x ∈ PiSet n m) (hx0 : x ≠ 0) (r1 : aa m x (-1) = 0) (hS : Sq m x) :
    ∃ γ : ℝ, ∀ i, ∀ s : ℂ, (s = 1 ∨ s = -1) → (Pr (MM n m) (scx m x) (s * x i)).im = γ := by
  have hP := pot_phi (by omega : m ≠ 0) hx hx0
  set u := upot (phi m x) (pole x) with hu
  have hsc1 : scx m x (-1) = 0 := by unfold scx; rw [if_neg (by norm_num), r1]
  have hoff : ∀ p, p ∉ pole x → p ≠ 0 ∨ ∀ k, scx m x k ≠ 0 → 0 ≤ k := by
    intro p hp
    by_cases h0 : p = 0
    · right
      intro k hk
      by_contra hc
      have hz : zc x ≠ 0 := fun h => hp ⟨h0, h⟩
      apply hk; unfold scx; rw [if_neg hc, aa_zero m x k ((zc_pos_iff x).1 hz)]
    · exact Or.inl h0
  have hB : ∀ p, p ∉ pole x → HasDerivAt (Pr (MM n m) (scx m x)) (De (MM n m) (scx m x) p) p := fun p hp => Pr_hasDerivAt _ hsc1 (hoff p hp)
  let Z : Set ℂ := {p : ℂ | p = 0 ∨ phi m x p = 0}
  have hZ : Z.Finite := (((finite_singleton _).union (finite_range _)).union (finite_range _)).subset (phi_zero_sub hm x)
  have hO : IsOpen Zᶜ := hZ.isClosed.isOpen_compl
  have hc : IsPathConnected Zᶜ := hZ.countable.isPathConnected_compl_of_one_lt_rank (by simp)
  obtain ⟨c, hc⟩ := const_global hP hO hc.isConnected.isPreconnected hc.nonempty
    (fun p hp => ⟨fun h => hp (Or.inl h.1), fun h => hp (Or.inr h)⟩)
    (H := Pr (MM n m) (scx m x)) (h := De (MM n m) (scx m x)) (fun p hp => ⟨hB p fun h => hp (Or.inl h.1), (hS p fun h => hp (Or.inl h.1)).symm⟩)
  have key : ∀ z, z ∉ pole x → phi m x z = 0 → (Pr (MM n m) (scx m x) z).im = - c.im := by
    intro z hz h0
    have h1 := hP.zero z hz h0
    have c1 : Tendsto u (𝓝[≠] z) (𝓝 0) := by have := h1.2.tendsto; rw [h1.1] at this; exact this.mono_left nhdsWithin_le_nhds
    have c2 : Tendsto (fun p => |(Pr (MM n m) (scx m x) p + c).im|) (𝓝[≠] z) (𝓝 |(Pr (MM n m) (scx m x) z + c).im|) := by
      have h3 : ContinuousAt (fun p => |(Pr (MM n m) (scx m x) p + c).im|) z :=
        (Complex.continuous_im.continuousAt.comp ((hB z hz).continuousAt.add continuousAt_const)).abs
      exact h3.tendsto.mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ p in 𝓝[≠] z, u p = |(Pr (MM n m) (scx m x) p + c).im| := by
      have h5 : IsOpen (Z \ {z})ᶜ := (hZ.subset diff_subset).isClosed.isOpen_compl
      have h6 : ∀ᶠ p in 𝓝[≠] z, p ∈ (Z \ {z})ᶜ := nhdsWithin_le_nhds (h5.mem_nhds fun h => h.2 rfl)
      filter_upwards [h6, self_mem_nhdsWithin] with p h7 h8
      exact hc p fun h9 => h7 ⟨h9, h8⟩
    have h5 := tendsto_nhds_unique (c1.congr' h4) c2
    have h6 := abs_eq_zero.1 h5.symm
    rw [Complex.add_im] at h6; linarith
  have hnz : ∀ i, ∀ s : ℂ, (s = 1 ∨ s = -1) → x i ≠ 0 → (Pr (MM n m) (scx m x) (s * x i)).im = - c.im := by
    intro i s hs hi
    have hsi : s * x i ≠ 0 := mul_ne_zero (by rcases hs with h | h <;> rw [h] <;> norm_num) hi
    refine key _ (fun h => hsi h.1) ((phi_eq_zero_iff (by omega) x hsi).2 ⟨i, ?_⟩)
    rcases hs with h | h <;> rw [h] <;> ring
  refine ⟨- c.im, fun i s hs => ?_⟩
  by_cases hi : x i = 0
  swap
  · exact hnz i s hs hi
  have hz : zc x ≠ 0 := (zc_pos_iff x).2 ⟨i, hi⟩
  have h0p : (0:ℂ) ∉ pole x := fun h => hz h.2
  rw [hi, mul_zero, Pr_zero]
  by_cases hφ : phi m x 0 = 0
  · have := key 0 h0p hφ; rwa [Pr_zero] at this
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra hc; push Not at hc; exact hx0 (funext hc)
  have hDe0 : De (MM n m) (scx m x) 0 = scx m x 0 := by
    unfold De
    rw [Finset.sum_eq_single (1:ℤ)]
    · simp
    · intro i _ hi; rw [zero_zpow _ (by omega), mul_zero]
    · intro h; exfalso; apply h; unfold MM; rw [Finset.mem_Icc]; omega
  have hN : Even (m * (n - 1)) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    apply hφ
    rw [hS 0 h0p, hDe0]
    unfold scx; rw [if_pos le_rfl, bb_uc m x 0 (m * (n - 1)) (by simp), uc_odd m hodd]; simp
  have hodd : Pr (MM n m) (scx m x) (-1 * x l) = - Pr (MM n m) (scx m x) (1 * x l) := by
    rw [Pr_range hn hm, Pr_range hn hm]
    have hz0 : ∀ q : ℂ, ∑ i₀ ∈ Finset.range (m - 1), aa m x ((i₀:ℤ) - m) / ((i₀:ℂ) - m + 1) * q ^ ((i₀:ℤ) - m + 1) = 0 := fun q =>
      Finset.sum_eq_zero fun i₀ _ => by rw [aa_zero m x _ ⟨i, hi⟩]; simp
    rw [hz0, hz0, zero_add, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < m * (n - 1) + 1 := Finset.mem_range.1 hk
    rw [bb_uc m x k (m * (n - 1) - k) (by omega)]
    rcases Nat.even_or_odd k with he | he
    · have : Odd (k + 1) := he.add_one
      rw [neg_one_mul, this.neg_pow, one_mul]; ring
    · rw [uc_odd m (Nat.Even.sub_odd (by omega) hN he)]; simp
  have e1 := hnz l 1 (Or.inl rfl) hl
  have e2 := hnz l (-1) (Or.inr rfl) hl
  rw [hodd, Complex.neg_im, e1] at e2
  rw [Complex.zero_im]; linarith

theorem square (hn : 2 ≤ n) {m : ℕ} (hm : Odd m) :
    ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (2 * (m * (n - 1)) + 2) ∧
      (∃ T : MvPolynomial (Fin n) ℂ, T.IsSymmetric ∧ ∀ x, MvPolynomial.eval x P = MvPolynomial.eval (fun k => x k ^ 2) T) ∧
      ∀ x ∈ PiSet n m, x ≠ 0 → aa m x (-1) = 0 → bb m x (-1) = 0 → (A0 m x).re = 0 →
        (MvPolynomial.eval x P).im = 0 ∧ 0 < (MvPolynomial.eval x P).re := by
  have hm1 : 1 ≤ m := hm.pos
  obtain ⟨P, hP1, hP2⟩ := isF_A1 (n := n) (by omega) hm1
  refine ⟨P, hP1, symm_sq P fun τ s hs x => ?_, fun x hx hx0 r1 r2 hA => ?_⟩
  · rw [← hP2, ← hP2]; exact A1_sact hm τ hs x
  rw [← hP2]
  obtain ⟨gi, g0, i1, i2, i3, i4⟩ := exists_branches hn hm1 x
  obtain ⟨ε, -, -, -, -, -, hE⟩ := area hn hm1 hx hx0 r1 r2 gi g0 i1 i2 i3 i4
  have hS : Sq m x := hE hA
  obtain ⟨γ, hγ⟩ := im_const hn hm1 hx hx0 r1 hS
  have hB : ∀ i, ∀ s : ℂ, (s = 1 ∨ s = -1) → Bq m i s x = ((Pr (MM n m) (scx m x) (s * x i)).re : ℂ) + γ * I := by
    intro i s hs
    rw [Bq_eq hn hm hS i hs]
    apply Complex.ext <;> simp [hγ i s hs]
  set ρ : Fin n → ℂ → ℝ := fun i s => (Pr (MM n m) (scx m x) (s * x i)).re with hρ
  have hval : A1 m x = ((∑ i, ∑ l, (((ρ i 1 - ρ l 1) ^ 2 + (ρ i 1 - ρ l (-1)) ^ 2) + ((ρ i (-1) - ρ l 1) ^ 2 + (ρ i (-1) - ρ l (-1)) ^ 2)) : ℝ) : ℂ) := by
    unfold A1
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hB i 1 (Or.inl rfl), hB i (-1) (Or.inr rfl), hB l 1 (Or.inl rfl), hB l (-1) (Or.inr rfl)]
    ring
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hnn : ∀ i l, 0 ≤ (((ρ i 1 - ρ l 1) ^ 2 + (ρ i 1 - ρ l (-1)) ^ 2) + ((ρ i (-1) - ρ l 1) ^ 2 + (ρ i (-1) - ρ l (-1)) ^ 2)) := fun i l => by positivity
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hnn i l) fun h0 => ?_
  let i₀ : Fin n := ⟨0, by omega⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun l _ => hnn i l).1 h0.symm i₀ (Finset.mem_univ _)
  refine not_const hn hm1 hS hx0 r1 (Pr (MM n m) (scx m x) (1 * x i₀)) fun l => ?_
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hnn i₀ l).1 h1 l (Finset.mem_univ _)
  have a1 : ρ i₀ 1 = ρ l 1 := by nlinarith [sq_nonneg (ρ i₀ 1 - ρ l 1), sq_nonneg (ρ i₀ 1 - ρ l (-1)), sq_nonneg (ρ i₀ (-1) - ρ l 1), sq_nonneg (ρ i₀ (-1) - ρ l (-1))]
  have a2 : ρ i₀ 1 = ρ l (-1) := by nlinarith [sq_nonneg (ρ i₀ 1 - ρ l 1), sq_nonneg (ρ i₀ 1 - ρ l (-1)), sq_nonneg (ρ i₀ (-1) - ρ l 1), sq_nonneg (ρ i₀ (-1) - ρ l (-1))]
  exact ⟨Complex.ext a1.symm ((hγ l 1 (Or.inl rfl)).trans (hγ i₀ 1 (Or.inl rfl)).symm),
    Complex.ext a2.symm ((hγ l (-1) (Or.inr rfl)).trans (hγ i₀ 1 (Or.inl rfl)).symm)⟩

end PLZ1
