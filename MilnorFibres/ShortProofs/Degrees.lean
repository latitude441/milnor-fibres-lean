/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.DegreesEight

@[expose] public section

/-!
# Proposition 7.13

HAND PROOF

The proof of the paper on parking complexes and Milnor fibres of reflection groups, complete, in the notation of the paper.
Macros of the text below: \ip{a}{b} = <a, b>, \bk{a}{b} = <a | b>, \VC = V_C, \Kper = the period cone, \cM = the fan space, \cS = the local system of the flat functions, \Sig = Sigma^(m), \ii = i, \eps = epsilon, \pr = orthogonal projection, \St = star, \sh = shift by D.

For $(u,t)\in H$ and $x\in E$ we have $ux=t^{-1}x$, hence $\ip{uy}x=t\ip yx$. If $e\le2$, the equations defining $E$ are real. Thus $e\ge3$. Choose $(w,z)\in H$ with $z$ of order $e$ and put $\mu=z^{-1}$. Then $E,\overline E$ lie in distinct eigenspaces of $w$, so $n\ge2s\ge6$. Homogeneity gives $e\mid d_i$ for $i\in\mathcal I$, hence $e\mid g\mid d_1$. By the monic orbit polynomial preceding the proposition each coordinate on $E$ is algebraic over $\C(p_i|_E:i\in\mathcal I)$, so $|\mathcal I|\ge s$ by transcendence degree. Any invariant form of positive degree nonzero on $E$ has degree at least $d_1$, by expansion in the $p_i$.

\emph{Invariants from small sets.} Let $Y$ be a finite $W$-stable spanning set of vectors of equal length. Suppose that distinct vectors have constant inner product, or that $Y=-Y$ and distinct nonopposite vectors are orthogonal. Put $b=e$ or $b=\operatorname{lcm}(2,e)$, respectively. We claim that
\begin{equation}
p_Y(x)=\sum_{y\in Y}\ip yx^b\ \text{ is not }0\text{ on }E .
\end{equation}
Choose $y_0\in Y$ whose character-weighted orbit sum
\[
x_0=\sum_{(u,t)\in H}t\,uy_0\in E
\]
is nonzero. This is possible since $Y$ spans $V$ and the sum of the operators $tu$ acts as $|H|$ on $E$. Put $c_1=\ip{y_0}{x_0}$. Then $\ip{uy_0}{x_0}=tc_1$, whence
$|H|c_1=\ip{\overline{x_0}}{x_0}>0$.
Outside this orbit, enlarged by its negatives in the second case, $\ip y{uy_0}$ is constant as $(u,t)$ varies, so $\sum_H t=0$ gives $\ip y{x_0}=0$. Thus every nonzero summand of $p_Y(x_0)$ equals $c_1^b$.

Apply this to Lemma 7.17 and cases (1), (2) of Lemma 7.16, taking $Y=\{\pm f_i\}$ in (2). Since $p_Y$ is invariant, $e\mid g\mid d_1\le b$. Thus $d_1=g$ unless we have the second kind of set, $g=e$ odd and $d_1=2g$. Then some $p_j$, $j\in\mathcal I$, has odd degree, excluding $-1\in W$ and leaving only (2). The reflections in $f_i\pm f_l$ preserve $Y$ and their product changes signs in coordinates $i,l$. Hence every monomial of $p_j$ has all exponents of the same parity, necessarily odd. Thus the invariant $\prod_i\ip{f_i}x^2$ is nonzero on $E$, giving $e\mid2n=h+2$. Since $e\mid D$, we get $e\mid m(h+2)-D=2(m-1)$, proving (1).

\emph{The remaining degrees.} Now all $m_{ij}\le3$ and (3) gives
$(n,h)=(6,12),(7,18),(8,30)$ or $(9,66)$.
The simple root lattice is $W$-stable, so all primitive $e$-th roots occur as eigenvalues of $w$ with multiplicity at least $s$. Thus $3\varphi(e)\le n\le9$, giving $e\in\{3,4,6\}$. Since $3\mid h$ and $e\mid mh+2$, we have $e=4$ and $h\ne12$.

The eigenvalues of $\gamma$ are $\exp(2\pi\ii(d_j-1)/h)$  [Springer1974, Section~4]. As $2\le d_j\le h$ and degree $2$ occurs by the invariant quadratic form, integrality forces every degree $1+l$ with $1\le l<h$ prime to $h$. This excludes $66$ since $\varphi(66)=20$. For $18$ we get $2,6,8,12,14,18$, and the remaining eigenvalue is real, hence $-1$, giving degree $10$. Only two degrees are divisible by $4$, contradicting $|\mathcal I|\ge3$. Thus $n=8$, $h=30$ and the degrees are $2,8,12,14,18,20,24,30$.

\emph{An invariant of degree $8$.} By  [Springer1974, Theorem~3.4] the $\mu$-eigenspace of $w$ lies in a $\mu$-eigenspace $M$ of some $w_1\in W$ of dimension four, the number of degrees divisible by four. Thus $\VC=M\oplus\overline M$, so $w_1^2=-1$ and $w_1^{-1}=-w_1$. For $b\in R$ put
\[
x_b=b-\mu w_1b\in M,\qquad p(x)=\sum_{c\in R}\ip cx^8 .
\]
Then $p(x_b)>0$. Indeed $b\perp w_1b$, so $\pm b,\pm w_1b$ contribute $256$ each. For every other root $c$ the integers $\beta_1=\ip cb$, $\beta_2=\ip c{w_1b}$ belong to $\{0,\pm1\}$, giving $(\beta_1-\mu\beta_2)^8\in\{0,1,16\}$.

It remains to find $x_b\in E$ when $s=3$. Some $(u,\mu^{-k})\in H$ has $u\ne w_1^k$, since otherwise $H$ fixes $M$. Thus $1\ne w_1^{-k}u$ fixes $E$ pointwise, so by  [Steinberg1964] some root $a$ is orthogonal to $E$. Being real, $a$ cannot annihilate $M$ without annihilating $\overline M$ as well. Hence $E=M\cap a^\perp$. By the quadratic identity in the proof of Lemma 7.16,
\[
\sum_{b\in R}\bigl(\ip ba^2+\ip b{w_1a}^2\bigr)=8h=240=|R|.
\]
These $240$ nonnegative integers include $4$ at $b=a$, so one is zero. For that root $b$ we have $\ip a{x_b}=\ip ab+\mu\ip{w_1a}b=0$.

Thus $p|_E\ne0$ and $d_1\le8$. At least three of $8,12,20,24$ occur on $E$, so $d_1=8$ and one of $12,20$ occurs, giving $g=4$. This proves (2).

The same proof step by step, with the names of the Lean lemmas:

On `E` each `(u, t) ∈ H` acts by `u x = t⁻¹ x`. If `e ≤ 2` the equations of `E` are real (`three_le`); so `e ≥ 3`, and `E`, `Ē` lie in different eigenspaces of one `w`, `n ≥ 2s ≥ 6` (`two_s`). Homogeneity: `e ∣ d_i` for `i ∈ I` (`deg_dvd`).
The coordinates of `E` are integral over the restrictions of the `p_i`, so `|I| ≥ s` by the transcendence degree (`card_I`). An invariant form of positive degree `b`, not 0 at a point of `E`, gives a `d_i ≤ b` with `i ∈ I` (`deg_min`, expansion in the `p_i` along a line).
SMALL SETS (`power`). `Y` finite, stable, spanning, with constant products (`b = e`), or `Y = -Y` with orthogonal lines (`b = lcm(2, e)`): with `x₀ = ∑_H t u y₀ ≠ 0`, `c₁ = ⟪y₀, x₀⟫ ≠ 0`, the numbers `⟪u y₀, x₀⟫ = t c₁`, and `⟪y, x₀⟫ = 0` outside the
orbit (and its negatives) as `∑_H t = 0`; so `∑_Y ⟪y, x₀⟫^b` is a positive multiple of `c₁^b`. Lemmas 7.17 and 7.16 give such a set, or case (3) of 7.16. So `d₁ ≤ b`: `d₁ = g`, or `e = g` odd and `d₁ = 2g`. Then some `p_j`, `j ∈ I`, has odd degree; so
`-1 ∉ W`, and the roots are `±f_i ± f_j`; by sign changes `p_j` is 0 where one `⟪f_i, x⟫` is (`odd_zero`), so `∏ ⟪f_i, x⟫²` is not 0 on `E`, `e ∣ 2n = h + 2`, `e ∣ m(h+2) - (mh+2) = 2(m-1)`: (1).
CASE (3) (`last`). `(n,h) = (6,12), (7,18), (8,30), (9,66)`. `w` is an integer matrix in the simple roots, so all primitive `e`-th roots of 1 are eigenvalues of multiplicity at least `s` and `3 φ(e) ≤ n ≤ 9` (`totient_le`); `3 ∣ h` gives `e = 4` and `h ≠ 12`. The eigenvalues of a
Coxeter element are `ζ^(1-d_j)` (`cox_char`), so each `1 + l`, `l` prime to `h`, is a degree, and `φ(h) ≤ n` (`degs`); this excludes 66. For 18 the degrees `2, 6, 14, 18` leave three with the sum 30, which are not all divisible by 4. For 30 the degrees are
`2, 8, 12, 14, 18, 20, 24, 30`. DEGREE 8 (`deg8`). The `μ`-eigenspace of `w` lies in one, `M`, of dimension 4, of some `w₁ ∈ W` (`springer`); `V_ℂ = M ⊕ M̄`, `w₁² = -1`. For a root `b`, `x_b = b - μ w₁ b ∈ M` and each `⟪c, x_b⟫^8` is 0, 1, 16 or 256, with 256 at `c = b`.
If `s = 3`, an element of `W` that is not 1 fixes `E`, so a root `a` is orthogonal to `E` (`root_ex`) and `E = M ∩ a^⊥`; `∑_b (⟪b, a⟫² + ⟪b, w₁ a⟫²) = 8h = 240 = |R|` with the term 4 at `b = a` gives a root `b` with `x_b ∈ E`. So `d₁ = 8`, 12 or 20 occurs, `g = 4`: (2).

FIDELITY STATEMENT

The statement of the paper:

Let $m\ge3$ be odd, let $H\le G$ with $s\ge3$, suppose that $E$ is not real, and let $e$ be the order of the image of $H$ in $\mu_D$. Then $e\ge3$, $\mathcal I$ has at least three elements, $e$ divides $g$, and $d_1$ is $g$ or $2g$. If $d_1=2g$, then
\begin{enumerate}
\item $g=e$ is odd and divides $m-1$, or
\item $n=8$, $h=30$ and $g=e=4$.
\end{enumerate}

The Lean statement:

`V = ℝ^n` (`EV n`), `V_ℂ = ℂ^n`, `R = Φ` with squared length 2, simple roots `a`, `W = reflGroup Φ` irreducible, `h = k` the Coxeter number, `D = mh + 2`, `G = W × μ_D` acting by `(w, z) x = z w x`; `H ≤ G` is `hH`. `FE H` is the fixed space `E`, `s` its complex dimension, `cj`
the complex conjugation (`E` not real: `hr`), `eo H` the order `e` of the image of `H` in the scalars. `p, d` are basic invariants and their degrees, any choice (`BasicInv`; they exist by `NCL.chevalleyThm`), `I = {i : p_i is not 0 on E}`, `g = I.gcd d`, `d₁` the least degree on `I`.
`cs` presents the same group with the Gram matrix of `a` (used for `|R| = nh` only). No cited theorem is a hypothesis: the places of the printed proof that cite Springer 1974 (Theorem 3.4 and Section 4) and Steinberg 1964 are proved here (`springer`, `cox_char`, `root_ex`).
DIFFERENCES from the printed proof: for `h = 18` the seventh degree is excluded by the sum of the degrees `n(h+2)/2` (library: `NCL.coxeterThm`) in place of the real eigenvalue `-1`; the sign-change step evaluates `p_j` at a point with `⟪f_i, x⟫ = 0` in place of the parity of the monomials.
-/
noncomputable section
namespace MilnorFibres.Degrees
open MvPolynomial Module Matrix NCL FOLDU SETCMP MilnorFibres.RootSets
open scoped RealInnerProductSpace
variable {n : ℕ}

theorem fin_H {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} [Finite W] {D : ℕ} (hD : 0 < D) {H : Subgroup ((EV n ≃ₗᵢ[ℝ] EV n) × ℂˣ)} (hH : ∀ q ∈ H, q.1 ∈ W ∧ q.2 ^ D = 1) : Finite H := by
  haveI : NeZero D := ⟨hD.ne'⟩
  refine Finite.of_injective (fun q : H => ((⟨q.1.1, (hH _ q.2).1⟩, ⟨q.1.2, (mem_rootsOfUnity _ _).2 (hH _ q.2).2⟩) : W × rootsOfUnity D ℂ)) fun q q' h => ?_
  have h1 := congrArg (fun t => (t.1.1, t.2.1)) h
  exact Subtype.ext h1

/-- the reflections in the roots `±f_i ± f_j` permute the vectors `±f_i` -/
theorem perm_f {Φ : Set (EV n)} {κ : Type} [Fintype κ] [DecidableEq κ] (f : OrthonormalBasis κ ℝ (EV n)) (hr : ∀ r ∈ Φ, ⟪r, r⟫ = 2)
    (hΦ : ∀ r, r ∈ Φ ↔ ∃ i j, i ≠ j ∧ (r = f i + f j ∨ r = f i - f j ∨ r = -f i + f j ∨ r = -f i - f j)) :
    ∀ g ∈ reflGroup Φ, ∀ i, ∃ j, g (f i) = f j ∨ g (f i) = -f j := by
  intro g hg
  suffices H : (∀ i, ∃ j, g (f i) = f j ∨ g (f i) = -f j) ∧ ∀ i, ∃ j, g⁻¹ (f i) = f j ∨ g⁻¹ (f i) = -f j from H.1
  have hmul : ∀ g g' : EV n ≃ₗᵢ[ℝ] EV n, (∀ i, ∃ j, g (f i) = f j ∨ g (f i) = -f j) → (∀ i, ∃ j, g' (f i) = f j ∨ g' (f i) = -f j) → ∀ i, ∃ j, (g * g') (f i) = f j ∨ (g * g') (f i) = -f j := by
    intro g g' h h' i
    obtain ⟨j, hj⟩ := h' i
    obtain ⟨t, ht⟩ := h j
    refine ⟨t, ?_⟩
    change g (g' (f i)) = _ ∨ g (g' (f i)) = _
    rcases hj with e | e <;> rw [e] <;> rcases ht with e' | e' <;> simp [e']
  have hrf : ∀ r ∈ Φ, ∀ t, ∃ j, FOLDU.refl r (f t) = f j ∨ FOLDU.refl r (f t) = -f j := by
    intro r hrΦ t
    have h2 := hr r hrΦ
    obtain ⟨i, j, hij, h3⟩ := (hΦ r).1 hrΦ
    rw [refl_apply2 h2]
    by_cases h4 : t = i
    · refine ⟨j, ?_⟩
      subst h4
      rcases h3 with rfl | rfl | rfl | rfl <;> simp [inner_add_left, inner_sub_left, orthonormal_iff_ite.1 f.orthonormal, hij, hij.symm]
    · by_cases h5 : t = j
      · refine ⟨i, ?_⟩
        subst h5
        rcases h3 with rfl | rfl | rfl | rfl <;> simp [inner_add_left, inner_sub_left, orthonormal_iff_ite.1 f.orthonormal, hij, hij.symm]
      · refine ⟨t, Or.inl ?_⟩
        rcases h3 with rfl | rfl | rfl | rfl <;> simp [inner_add_left, inner_sub_left, orthonormal_iff_ite.1 f.orthonormal, Ne.symm h4, Ne.symm h5]
  unfold reflGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg => obtain ⟨r, hr', rfl⟩ := hg; exact ⟨hrf r hr', by rw [refl_inv]; exact hrf r hr'⟩
  | one => exact ⟨fun i => ⟨i, Or.inl rfl⟩, fun i => ⟨i, Or.inl (by rw [inv_one]; rfl)⟩⟩
  | mul g g' _ _ e e' => exact ⟨hmul _ _ e.1 e'.1, by rw [_root_.mul_inv_rev]; exact hmul _ _ e'.2 e.2⟩
  | inv g _ e => exact ⟨e.2, by rw [inv_inv]; exact e.1⟩

/-- the degrees `l + 1`, `l` prime to `h`, all occur, and `φ(h) ≤ n` -/
theorem degs {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {Φ : Set (EV n)} {a : ι → EV n} (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ)) (Z : IRS Φ) {k : ℕ} (hk : IsCoxeterNumber a k) (hk1 : 1 < k)
    {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : NCL.BasicInv (reflGroup Φ) p d) :
    (∀ l, l < k → l.Coprime k → ∃ j, d j = l + 1) ∧ k.totient ≤ n ∧ 2 * ∑ j, d j = n * (k + 2) := by
  have hsp := THMRED.span_top h hs hI
  have := fin_refl h hs
  let _ := Fintype.ofFinite (reflGroup Φ)
  obtain ⟨c, hc, hck⟩ := cox_ex h hs hsp hk
  obtain ⟨D, hDc, hDρ, hDd⟩ := dat (irrW h hs hI) hc hp
  have hDh : D.h = k := by rw [← D.c_ord, hDc, hck]
  have hch := cox_char D hDρ
  rw [hDh, hDd] at hch
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k) with hζ
  have hζp : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k (by omega)
  have hζi : IsPrimitiveRoot ζ⁻¹ k := hζp.inv
  obtain ⟨A, hA⟩ := int_mat h hs (fun i j => Z.int _ (hs.mem i) _ (hs.mem j)) D.c.2
  let B := Basis.mk hs.indep hsp.ge
  have hB : ∀ j, B j = a j := fun j => Basis.mk_apply _ _ j
  have hr := char_rat B A fun j => by simp only [hB]; exact hA j
  rw [hch] at hr
  set P := (A.map (Int.castRingHom ℚ)).charpoly with hP
  have hP0 : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hroot : ∀ r : ℂ, (P.map (algebraMap ℚ ℂ)).IsRoot r ↔ ∃ j, r = ζ⁻¹ ^ (d j - 1) := fun r => by
    rw [← hr, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have hdle : ∀ j, d j ≤ k := fun j => by
    rw [← hDd, ← hDh]
    by_cases h1 : j = D.last
    · rw [h1, D.d_last]
    · exact (D.d_lt j h1).le
  have hdge : ∀ j, 2 ≤ d j := fun j => by rw [← hDd]; exact D.d_ge j
  have hcop : (k - 1).Coprime k := by
    have : (k - 1).Coprime (k - 1 + 1) := by simp
    rwa [Nat.sub_add_cancel hk1.le] at this
  have hcyc : Polynomial.cyclotomic k ℚ ^ 1 ∣ P := by
    refine cyc_dvd hP0 (by omega) (hζi.pow_of_coprime (k - 1) hcop) ?_
    refine (Polynomial.rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hP0)).2 ((hroot _).2 ⟨D.last, ?_⟩)
    rw [← hDd, D.d_last, hDh]
  rw [pow_one] at hcyc
  refine ⟨fun l hl hlk => ?_, ?_, ?_⟩
  · have h1 := hζi.pow_of_coprime l hlk
    have h2 : (P.map (algebraMap ℚ ℂ)).IsRoot (ζ⁻¹ ^ l) := by
      have h3 : (Polynomial.cyclotomic k ℂ).IsRoot (ζ⁻¹ ^ l) := h1.isRoot_cyclotomic (by omega)
      rw [← Polynomial.map_cyclotomic k (algebraMap ℚ ℂ)] at h3
      exact h3.dvd (Polynomial.map_dvd _ hcyc)
    obtain ⟨j, hj⟩ := (hroot _).1 h2
    have h4 := hζi.pow_inj hl (by have := hdle j; omega) hj
    exact ⟨j, by have := hdge j; omega⟩
  · have h1 := Polynomial.natDegree_le_of_dvd hcyc hP0
    rw [Polynomial.natDegree_cyclotomic] at h1
    have h4 : P.natDegree = n := by
      rw [hP, Matrix.charpoly_natDegree_eq_dim, ← Module.finrank_eq_card_basis B]; simp
    rwa [h4] at h1
  · have h1 := D.d_sum
    rw [hDd, hDh, Fintype.card_fin] at h1; exact h1

/-- the last part: only `(e, n, h) = (4, 8, 30)` remains -/
theorem last {ι W : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group W] [Finite W] {M : CoxeterMatrix ι} (cs : CoxeterSystem M W) {Φ : Set (EV n)} {a : ι → EV n} (hG : IsGram M a) (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ))
    (hn : 6 ≤ n) (h3 : ∀ i j, orderOf (FOLDU.refl (a i) * FOLDU.refl (a j)) ≤ 3) {k : ℕ} (hk : IsCoxeterNumber a k) (heq : (10 - n : ℝ) * k = 6 * (n + 2))
    {m : ℕ} (hmo : Odd m) {H : Subgroup ((EV n ≃ₗᵢ[ℝ] EV n) × ℂˣ)} [Finite H] (hH : ∀ q ∈ H, q.1 ∈ reflGroup Φ) (hs3 : 3 ≤ finrank ℂ (FE H)) (he : 3 ≤ eo H) (heD : eo H ∣ m * k + 2)
    {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : NCL.BasicInv (reflGroup Φ) p d) {I : Finset (Fin n)} (hI' : ∀ i, i ∈ I ↔ ∃ x ∈ FE H, eval x (p i) ≠ 0) (hI3 : 3 ≤ I.card) (hed : ∀ i ∈ I, eo H ∣ d i) :
    n = 8 ∧ k = 30 ∧ eo H = 4 ∧ I.gcd d = 4 ∧ (∃ i ∈ I, d i = 8) ∧ ∀ i ∈ I, 8 ≤ d i := by
  classical
  have Z := integral h hs hI h3
  have hsp := THMRED.span_top h hs hI
  have := fin_refl h hs
  -- the four pairs
  have h4 : (n = 6 ∧ k = 12) ∨ (n = 7 ∧ k = 18) ∨ (n = 8 ∧ k = 30) ∨ (n = 9 ∧ k = 66) := by
    have hz : (10 - (n : ℤ)) * k = 6 * (n + 2) := by exact_mod_cast heq
    have h5 : n < 10 := by
      by_contra h6
      push Not at h6
      have h7 : (10 - (n : ℤ)) * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    interval_cases n <;> omega
  obtain ⟨q, hq, hμ, hgen⟩ := gen_ex H
  set μ : ℂ := ((q.2⁻¹ : ℂˣ) : ℂ) with hμd
  have hEw : FE H ≤ Eg q.1 μ := fun x hx => mem_Eg.2 (FE_eig hx hq)
  have h5 : finrank ℂ (FE H) ≤ finrank ℂ (Eg q.1 μ) := Submodule.finrank_mono hEw
  obtain ⟨A, hA⟩ := int_mat h hs (fun i j => Z.int _ (hs.mem i) _ (hs.mem j)) (hH q hq)
  have h6 := totient_le (Basis.mk hs.indep hsp.ge) A (fun j => by simp only [Basis.mk_apply]; exact hA j) (by omega : 0 < eo H) hμ
  have h7 : 3 * (eo H).totient ≤ n := (Nat.mul_le_mul_right _ (hs3.trans h5)).trans h6
  have h8 : (eo H).totient ≤ 3 := by omega
  have h3k : 3 ∣ k := by omega
  have e4 : eo H = 4 := by
    have hp2 : ∀ r, r.Prime → r ∣ eo H → r = 2 := fun r hr hrd => by
      have h9 := Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) (Nat.totient_dvd_of_dvd hrd)
      rw [Nat.totient_prime hr] at h9
      have h10 := hr.two_le
      have : r ≤ 4 := by omega
      interval_cases r
      · rfl
      · exfalso
        have h11 := hrd.trans heD
        have h12 : 3 ∣ m * k := h3k.mul_left m
        omega
      · exact absurd hr (by norm_num)
    have h9 := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {r} hr hrd => hp2 r hr hrd)
    set t := (eo H).primeFactorsList.length
    have ht : t ≤ 2 := by
      by_contra h10
      have h11 : 2 ^ 3 ∣ eo H := by rw [h9]; exact pow_dvd_pow 2 (by omega)
      have h12 := Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) (Nat.totient_dvd_of_dvd h11)
      have : Nat.totient (2 ^ 3) = 4 := by decide
      omega
    interval_cases t <;> omega
  rw [e4] at hed heD hμ
  have h12 : k ≠ 12 := fun h9 => by
    obtain ⟨r, rfl⟩ := hmo
    rw [h9] at heD; omega
  obtain ⟨hdeg, htot, hsum⟩ := degs h hs hI Z hk (by omega) hp
  have hμ2 : μ ^ 2 = -1 := by
    have h9 : (μ ^ 2 - 1) * (μ ^ 2 + 1) = 0 := by linear_combination hμ.pow_eq_one
    rcases mul_eq_zero.1 h9 with h9 | h9
    · exact absurd (hμ.dvd_of_pow_eq_one 2 (sub_eq_zero.1 h9)) (by norm_num)
    · exact eq_neg_of_add_eq_zero_left h9
  rcases h4 with ⟨-, h9⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd h9 h12
  · -- `h = 18`
    exfalso
    obtain ⟨j2, e2⟩ := hdeg 1 (by norm_num) (by decide)
    obtain ⟨j6, e6⟩ := hdeg 5 (by norm_num) (by decide)
    obtain ⟨j14, e14⟩ := hdeg 13 (by norm_num) (by decide)
    obtain ⟨j18, e18⟩ := hdeg 17 (by norm_num) (by decide)
    have ne : ∀ {i j : Fin 7}, d i ≠ d j → i ≠ j := fun h9 h10 => h9 (by rw [h10])
    have n1 : j2 ≠ j6 := ne (by omega)
    have n2 : j2 ≠ j14 := ne (by omega)
    have n3 : j2 ≠ j18 := ne (by omega)
    have n4 : j6 ≠ j14 := ne (by omega)
    have n5 : j6 ≠ j18 := ne (by omega)
    have n6 : j14 ≠ j18 := ne (by omega)
    let T : Finset (Fin 7) := {j2, j6, j14, j18}
    have hT : T.card = 4 := by simp [T, n1, n2, n3, n4, n5, n6]
    have hTs : ∑ j ∈ T, d j = 40 := by simp [T, n1, n2, n3, n4, n5, n6, e2, e6, e14, e18]
    have hTI : T ⊆ Iᶜ := fun j hj => by
      rw [Finset.mem_compl]; intro hjI
      have h9 := hed j hjI
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> omega
    have hTe : T = Iᶜ := Finset.eq_of_subset_of_card_le hTI (by rw [Finset.card_compl, Fintype.card_fin, hT]; omega)
    have h9 := Finset.sum_add_sum_compl I d
    rw [← hTe, hTs] at h9
    have h10 : 4 ∣ ∑ j ∈ I, d j := Finset.dvd_sum hed
    omega
  · -- `h = 30`
    refine ⟨rfl, rfl, e4, ?_⟩
    obtain ⟨j2, e2⟩ := hdeg 1 (by norm_num) (by decide)
    obtain ⟨j8, e8⟩ := hdeg 7 (by norm_num) (by decide)
    obtain ⟨j12, e12⟩ := hdeg 11 (by norm_num) (by decide)
    obtain ⟨j14, e14⟩ := hdeg 13 (by norm_num) (by decide)
    obtain ⟨j18, e18⟩ := hdeg 17 (by norm_num) (by decide)
    obtain ⟨j20, e20⟩ := hdeg 19 (by norm_num) (by decide)
    obtain ⟨j24, e24⟩ := hdeg 23 (by norm_num) (by decide)
    obtain ⟨j30, e30⟩ := hdeg 29 (by norm_num) (by decide)
    have ne : ∀ {i j : Fin 8}, d i ≠ d j → i ≠ j := fun h9 h10 => h9 (by rw [h10])
    let T : Finset (Fin 8) := {j2, j8, j12, j14, j18, j20, j24, j30}
    have hT : T.card = 8 := by
      have h9 : (T.image d) = {2, 8, 12, 14, 18, 20, 24, 30} := by simp [T, Finset.image_insert, e2, e8, e12, e14, e18, e20, e24, e30]
      have h10 := Finset.card_image_le (s := T) (f := d)
      rw [h9] at h10
      have h11 : T.card ≤ 8 := by simpa using Finset.card_le_univ T
      have h12 : ({2, 8, 12, 14, 18, 20, 24, 30} : Finset ℕ).card = 8 := by decide
      omega
    have hTu : T = Finset.univ := Finset.eq_univ_of_card T (by rw [hT, Fintype.card_fin])
    have hIs : ∀ i ∈ I, i = j8 ∨ i = j12 ∨ i = j20 ∨ i = j24 := fun i hi => by
      have h9 : i ∈ T := by rw [hTu]; exact Finset.mem_univ i
      have h10 := hed i hi
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at h9
      rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp
    have hI8 : ∀ i ∈ I, 8 ≤ d i := fun i hi => by rcases hIs i hi with rfl | rfl | rfl | rfl <;> omega
    -- Springer
    obtain ⟨w1, hw1, hle, hcard⟩ := springer hp μ (hH q hq)
    have hfour : 4 ≤ (Finset.univ.filter fun i => μ ^ d i = 1).card := by
      have h9 : ({j8, j12, j20, j24} : Finset (Fin 8)).card = 4 := by
        have m1 : j8 ≠ j12 := ne (by omega)
        have m2 : j8 ≠ j20 := ne (by omega)
        have m3 : j8 ≠ j24 := ne (by omega)
        have m4 : j12 ≠ j20 := ne (by omega)
        have m5 : j12 ≠ j24 := ne (by omega)
        have m6 : j20 ≠ j24 := ne (by omega)
        simp [m1, m2, m3, m4, m5, m6]
      rw [← h9]
      refine Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hμ.pow_eq_one_iff_dvd]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> omega
    obtain ⟨x, hx, hx0⟩ := deg8 hs hsp Z (card_roots cs hG h hs hI hk) hH hs3 hμ2 hgen hw1 (hEw.trans hle) (hfour.trans hcard)
    obtain ⟨f, f1, f2, f3⟩ := psum (W := reflGroup Φ) Z.rs.finite (fun g hg b hb => group_stable Z.rs hg b hb) 8
    obtain ⟨i, hi, hi8⟩ := deg_min hp (by norm_num) f1 f2 (x := x) (by rw [f3]; exact hx0)
    have hiI : i ∈ I := (hI' i).2 ⟨x, hx, hi⟩
    have hd8 : d i = 8 := le_antisymm hi8 (hI8 i hiI)
    refine ⟨Nat.dvd_antisymm ?_ (Finset.dvd_gcd hed), ⟨i, hiI, hd8⟩, hI8⟩
    have g8 : I.gcd d ∣ 8 := by have h9 : I.gcd d ∣ d i := Finset.gcd_dvd hiI; rwa [hd8] at h9
    obtain ⟨t, htI, ht⟩ : ∃ t ∈ I, d t = 12 ∨ d t = 20 := by
      by_contra h9
      push Not at h9
      have h10 : I ⊆ {j8, j24} := fun j hj => by
        have := h9 j hj
        rcases hIs j hj with rfl | rfl | rfl | rfl <;> first | omega | simp
      have h11 := (Finset.card_le_card h10).trans Finset.card_le_two
      omega
    have g12 : I.gcd d ∣ d t := Finset.gcd_dvd htI
    rcases ht with ht | ht <;> rw [ht] at g12
    · exact Nat.dvd_gcd g8 g12
    · exact Nat.dvd_gcd g8 g12
  · -- `h = 66`
    exfalso
    have : Nat.totient 66 = 20 := by decide
    omega

/-- Proposition 7.13 -/
theorem degrees {ι W : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group W] [Finite W] {M : CoxeterMatrix ι} (cs : CoxeterSystem M W) {Φ : Set (EV n)} {a : ι → EV n} (hG : IsGram M a) (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a)
    (hI : Irred (reflGroup Φ)) {k : ℕ} (hk : IsCoxeterNumber a k) {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m)
    {H : Subgroup ((EV n ≃ₗᵢ[ℝ] EV n) × ℂˣ)} (hH : ∀ q ∈ H, q.1 ∈ reflGroup Φ ∧ q.2 ^ (m * k + 2) = 1) (hs3 : 3 ≤ finrank ℂ (FE H)) (hr : ¬ ∀ x ∈ FE H, cj x ∈ FE H)
    {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : NCL.BasicInv (reflGroup Φ) p d) {I : Finset (Fin n)} (hI' : ∀ i, i ∈ I ↔ ∃ x ∈ FE H, eval x (p i) ≠ 0) {d1 : ℕ} (hd1 : IsLeast (d '' (I : Set (Fin n))) d1) :
    3 ≤ eo H ∧ 3 ≤ I.card ∧ eo H ∣ I.gcd d ∧ (d1 = I.gcd d ∨ d1 = 2 * I.gcd d) ∧
      (d1 = 2 * I.gcd d → (I.gcd d = eo H ∧ Odd (I.gcd d) ∧ I.gcd d ∣ m - 1) ∨ (n = 8 ∧ k = 30 ∧ I.gcd d = 4 ∧ eo H = 4)) := by
  classical
  have := fin_refl h hs
  have := fin_H (by omega : 0 < m * k + 2) hH
  have hHW : ∀ q ∈ H, q.1 ∈ reflGroup Φ := fun q hq => (hH q hq).1
  have he := three_le hr
  have hn2 := two_s (H := H) he
  have hn6 : 6 ≤ n := by omega
  have hI3 : 3 ≤ I.card := hs3.trans (card_I hp (FE H) fun i hi x hx => by
    by_contra h0; exact hi ((hI' i).2 ⟨x, hx, h0⟩))
  have hed : ∀ i ∈ I, eo H ∣ d i := fun i hi => by
    obtain ⟨x, hx, h0⟩ := (hI' i).1 hi
    exact deg_dvd (hp.hom i) (fun q hq x => hp.inv q.1 (hHW q hq) x i) hx h0
  have heg : eo H ∣ I.gcd d := Finset.dvd_gcd hed
  obtain ⟨⟨i1, hi1, rfl⟩, hmin⟩ := hd1
  have hi1 : i1 ∈ I := hi1
  have hmin : ∀ i ∈ I, d i1 ≤ d i := fun i hi => hmin ⟨i, hi, rfl⟩
  have hgd : I.gcd d ∣ d i1 := Finset.gcd_dvd hi1
  have hd0 := hp.pos i1
  have hE0 : FE H ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hs3; omega
  have heD : eo H ∣ m * k + 2 := by
    obtain ⟨q, hq, hμ, -⟩ := gen_ex H
    refine hμ.dvd_of_pow_eq_one _ ?_
    have h1 := (hH q hq).2
    rw [← Units.val_pow_eq_pow_val, inv_pow, h1, inv_one, Units.val_one]
  have hf : Module.finrank ℝ (EV n) = n := by simp
  -- the bound from a small set
  have small : ∀ {Y : Set (EV n)} (hY : Y.Finite) (hsp : Submodule.span ℝ Y = ⊤) (hW : ∀ g ∈ reflGroup Φ, ∀ y ∈ Y, g y ∈ Y) {b : ℕ} (hb0 : 0 < b) (hb : eo H ∣ b)
      (hc : (∃ c : ℝ, ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ⟪y, y'⟫ = c) ∨ (Even b ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → y ≠ -y' → ⟪y, y'⟫ = 0))), d i1 ≤ b := by
    intro Y hY hsp hW b hb0 hb hc
    obtain ⟨f, f1, f2, x, hx, hx0⟩ := power hHW he hE0 hY hsp hW hb0 hb hc
    obtain ⟨i, hi, hib⟩ := deg_min hp hb0 f1 f2 hx0
    exact (hmin i ((hI' i).2 ⟨x, hx, hi⟩)).trans hib
  have done1 : d i1 ≤ eo H → d i1 = I.gcd d := fun h1 =>
    le_antisymm (h1.trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hgd hd0) heg)) (Nat.le_of_dvd hd0 hgd)
  refine ⟨he, hI3, heg, ?_⟩
  -- the second kind of set
  have second : ∀ (f : OrthonormalBasis (Fin (Module.finrank ℝ (EV n))) ℝ (EV n)), (∀ g ∈ reflGroup Φ, ∀ i, ∃ j, g (f i) = f j ∨ g (f i) = -f j) →
      ((∃ j ∈ I, Odd (d j)) → eo H ∣ 2 * (m - 1)) →
      (d i1 = I.gcd d ∨ d i1 = 2 * I.gcd d) ∧ (d i1 = 2 * I.gcd d → I.gcd d = eo H ∧ Odd (I.gcd d) ∧ I.gcd d ∣ m - 1) := by
    intro f hfW hodd
    let Y : Set (EV n) := Set.range f ∪ Set.range fun i => -f i
    have hY : Y.Finite := (Set.finite_range _).union (Set.finite_range _)
    have hsp : Submodule.span ℝ Y = ⊤ := by
      rw [eq_top_iff, ← f.toBasis.span_eq]
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩; exact Or.inl ⟨i, by simp⟩
    have hW : ∀ g ∈ reflGroup Φ, ∀ y ∈ Y, g y ∈ Y := by
      rintro g hg _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨j, hj | hj⟩ := hfW g hg i
        · exact Or.inl ⟨j, hj.symm⟩
        · exact Or.inr ⟨j, hj.symm⟩
      · obtain ⟨j, hj | hj⟩ := hfW g hg i
        · exact Or.inr ⟨j, by simp only [map_neg, hj]⟩
        · exact Or.inl ⟨j, by simp only [map_neg, hj, neg_neg]⟩
    have hc : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → y ≠ -y' → ⟪y, y'⟫ = 0 := by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ (⟨j, rfl⟩ | ⟨j, rfl⟩) h1 h2 <;>
      · have hij : i ≠ j := fun h3 => by subst h3; simp at h1 h2
        simp [orthonormal_iff_ite.1 f.orthonormal, hij]
    have h1 := small hY hsp hW (b := Nat.lcm 2 (eo H)) (Nat.lcm_pos two_pos (by omega)) (Nat.dvd_lcm_right _ _) (Or.inr ⟨even_iff_two_dvd.2 (Nat.dvd_lcm_left _ _), hc⟩)
    have hg0 : 0 < I.gcd d := Nat.pos_of_dvd_of_pos hgd hd0
    rcases Nat.even_or_odd (eo H) with h2 | h2
    · rw [Nat.lcm_eq_right (even_iff_two_dvd.1 h2)] at h1
      have h3 := done1 h1
      exact ⟨Or.inl h3, fun h4 => by omega⟩
    · rw [Nat.Coprime.lcm_eq_mul (Nat.coprime_two_left.2 h2)] at h1
      obtain ⟨u, hu⟩ := heg
      obtain ⟨v, hv⟩ := hgd
      have hu0 : 0 < u := Nat.pos_of_ne_zero fun h3 => by rw [h3] at hu; omega
      have hv0 : 0 < v := Nat.pos_of_ne_zero fun h3 => by rw [h3] at hv; omega
      have huv : u * v ≤ 2 := by
        rw [hv, hu, mul_assoc, mul_comm 2] at h1
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hv2 : v ≤ 2 := le_trans (Nat.le_mul_of_pos_left v hu0) huv
      refine ⟨?_, fun h4 => ?_⟩
      · interval_cases v
        · left; omega
        · right; omega
      · have hv' : v = 2 := by
          rw [hv, mul_comm 2] at h4; exact Nat.eq_of_mul_eq_mul_left hg0 h4
        have hu' : u = 1 := by rw [hv'] at huv; omega
        rw [hu', mul_one] at hu
        rw [hu]
        refine ⟨rfl, h2, ?_⟩
        have hodd' : ∃ j ∈ I, Odd (d j) := by
          by_contra h5
          push Not at h5
          have h6 : 2 ∣ I.gcd d := Finset.dvd_gcd fun j hj => even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 (h5 j hj))
          rw [hu] at h6
          exact (Nat.not_even_iff_odd.2 h2) (even_iff_two_dvd.2 h6)
        exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.2 h2) (hodd hodd'))
  rcases MilnorFibres.Diagrams.fourcases h hs hI (by rw [hf]; exact hn6) with h3 | ⟨f, f1, f2⟩
  · rcases rootset cs hG h hs hI (by rw [hf]; exact hn6) h3 hk with ⟨Y, hY, hsp, hW, -, hc⟩ | ⟨f, f1, f2⟩ | heq
    · have h4 := done1 (small hY hsp hW (by omega : 0 < eo H) dvd_rfl (Or.inl hc))
      have hg0 : 0 < I.gcd d := Nat.pos_of_dvd_of_pos hgd hd0
      exact ⟨Or.inl h4, fun h5 => by omega⟩
    · have hfW := perm_f f h.norm f1
      obtain ⟨h4, h5⟩ := second f hfW fun ⟨j, hj, hjo⟩ => by
        obtain ⟨x, hx, h0⟩ := (hI' j).1 hj
        obtain ⟨Q, Q1, Q2, Q3⟩ := prod_inv (W := reflGroup Φ) f hfW
        have h6 : eval x Q ≠ 0 := by
          rw [Q3]
          exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero 2 (odd_zero f (fun i j hij => ⟨(f1 _).2 ⟨i, j, hij, Or.inr (Or.inl rfl)⟩, (f1 _).2 ⟨i, j, hij, Or.inl rfl⟩⟩) (hp.hom j) hjo (fun g hg x => hp.inv g hg x j) h0 i)
        have h7 := deg_dvd Q1 (fun q hq x => Q2 q.1 (hHW q hq) x) hx h6
        rw [Fintype.card_fin, hf] at h7
        rw [hf] at f2
        have h8 : k + 2 = 2 * n := by omega
        rw [← h8] at h7
        have h9 : m * (k + 2) = (m * k + 2) + 2 * (m - 1) := by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        exact (Nat.dvd_add_right heD).1 (h9 ▸ h7.mul_left m)
      exact ⟨h4, fun h6 => Or.inl (h5 h6)⟩
    · rw [hf] at heq
      obtain ⟨r1, r2, r3, r4, ⟨i, hi, hi8⟩, r5⟩ := last cs hG h hs hI hn6 h3 hk heq hmo hHW hs3 he heD hp hI' hI3 hed
      have h4 : d i1 = 8 := le_antisymm (hi8 ▸ hmin i hi) (r5 i1 hi1)
      exact ⟨Or.inr (by rw [h4, r4]), fun _ => Or.inr ⟨r1, r2, r4, r3⟩⟩
  · obtain ⟨h4, h5⟩ := second f f1 fun ⟨j, hj, hjo⟩ => by
      exfalso
      obtain ⟨x, hx, h0⟩ := (hI' j).1 hj
      have h6 := hp.inv _ f2 x j
      have h7 : cmat (LinearIsometryEquiv.neg ℝ : EV n ≃ₗᵢ[ℝ] EV n) *ᵥ x = (-1 : ℂ) • x := br_ext f fun t => by
        have h8 := br_act (LinearIsometryEquiv.neg ℝ : EV n ≃ₗᵢ[ℝ] EV n) (-(f t)) x
        rw [LinearIsometryEquiv.coe_neg] at h8
        simp only [neg_neg] at h8
        rw [h8, br_neg, br_smul]; ring
      rw [h7, MILROT.ev_smul (hp.hom j), hjo.neg_one_pow] at h6
      exact h0 (by linear_combination (-1 / 2 : ℂ) * h6)
    exact ⟨h4, fun h6 => Or.inl (h5 h6)⟩

end MilnorFibres.Degrees
