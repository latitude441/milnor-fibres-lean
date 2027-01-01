/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.Diagrams

@[expose] public section

/-!
# Lemma 7.16

HAND PROOF

The proof of the paper on parking complexes and Milnor fibres of reflection groups, complete, in the notation of the paper.
Macros of the text below: \ip{a}{b} = <a, b>, \bk{a}{b} = <a | b>, \VC = V_C, \Kper = the period cone, \cM = the fan space, \cS = the local system of the flat functions, \Sig = Sigma^(m), \ii = i, \eps = epsilon, \pr = orthogonal projection, \St = star, \sh = shift by D.

The simple-root Gram matrix has off-diagonal entries $0,-1$. Thus $W$ acts integrally in the simple-root basis and all root products are integers. We sum over both signs of the roots, so $|R|=nh$.

Fix $a\in R$ and let $B=\{b\in R:\ip ab=1\}$. We have $a-B=B$ by reflection. The span of $\{a\}\cup B$ is $W$-stable, since reflections in roots perpendicular to $a$ permute $B$ and all other roots lie in this span. Thus $B$ is nonempty and itself spans $V$, as $a\in B+B$. Consequently
\[
R\cap a^\perp=\{b-c:b,c\in B,\ \ip bc=1\}.
\]
Indeed each root $r\perp a$ has product $\pm1$ with some $b\in B$, giving $b-s_rb=\pm r$, and the converse follows by reflection.

Consider the fourth moment at $a$ through the symmetric operator
\[
Ax=\sum_{b\in R}\ip ab^2\ip bx\,b .
\]
It commutes with $s_a$ and with $s_r$ for every root $r\perp a$, so $a$ and all such $r$ are eigenvectors.

\emph{Suppose that $A$ is not scalar on $a^\perp$.}
Split $a^\perp=P\oplus Q$ orthogonally into nonzero spectral subspaces with disjoint spectra. Each root perpendicular to $a$ lies in $P$ or $Q$. Write $b=\frac12a+b_P+b_Q$ for $b\in B$. If $b\notin\{c,a-c\}$ for $c\in B$, then $\ip bc,\ip b{a-c}$ are integers at most $1$ with sum $1$. Thus one of $b-c,b-(a-c)$ is a root perpendicular to $a$. Including the two trivial cases gives
\begin{equation}
b_P=\pm c_P\quad\text{or}\quad b_Q=\pm c_Q .
\end{equation}
If $b_P\ne\pm c_P$, every $d\in B$ must agree up to sign in its $Q$-projection with $b$ or $c$, hence with both. So after interchanging $P,Q$ if necessary, $b_P=\pm p$ throughout $B$ for a fixed $p$. Since $B$ spans $V$, $P=\R p\ne0$.

Put $B_+=\{b\in B:b_P=p\}$. Since $B=B_+\cup(a-B_+)$, our difference description gives $R\cap P\subset\{\pm2p\}$, while $R\cap Q$ consists exactly of the differences of length $\sqrt2$ in $B_+$, by equality of the $P$-projections.

\emph{If $P$ contains no root,} distinct $b,c\in B_+$ have product $1$, since $b-(a-c)$ has nonzero $P$-projection and cannot be a root. Thus for $Z=\{a\}\cup B_+$ the set $X=Z\cup\{0\}$ is equidistant, and its nonzero differences are exactly $R$ by the preceding description. Let $x_0$ be its mean. Then $Y=X-x_0$ spans $V$. Each perpendicular bisector of a pair in $X$ contains the other points and $x_0$, so after centring, the corresponding root reflection exchanges the pair and fixes the others. Thus $Y$ is $W$-stable with equal lengths and constant product between distinct vectors, giving (1).

\emph{Otherwise $r=2p$ is a root.}
Then $f=\frac12a+p$, $f'=\frac12a-p$ are orthonormal. The set $Y'=B_+-f$ consists of unit vectors in $Q$ and spans $Q$ by projection. Since $s_r$ exchanges $f,f'$ and fixes $Q$, we have $s_rB_+=a-B_+$, whence $Y'=-Y'$ and $B=\{f,f'\}+Y'$. Products in $Y'$ are integral, being products in $B_+$ minus $1$. Thus $Y=\{\pm f,\pm f'\}\cup Y'$ consists of both signs of an orthonormal basis $f_1,\dots,f_n$. Now $\pm a,\pm r,\pm B$ and the differences of length $\sqrt2$ in $Y'$ give exactly
\[
R=\{\pm f_i\pm f_j:i\ne j\}.
\]
Its reflections preserve $Y$, and $nh=2n(n-1)$, giving (2).

\emph{Suppose that $A$ is scalar $\kappa_1$ on $a^\perp$.}
By irreducibility and trace $2nh$,
\[
\sum_{b\in R}\ip bx\,b=2hx,\qquad
\sum_{b\in R}\ip bx^2=2h\ip xx .
\]
For any root $u$, cubing the coefficients in the first sum at $x=u$ changes only the terms $b=\pm u$. Hence
\[
\sum_{b\in R}\ip bu^3b=(2h+12)u=\lambda u,\qquad
F(u):=\sum_{b\in R}\ip bu^4=2\lambda=4h+24 .
\]
Thus $Aa=\lambda a$ and $\operatorname{tr}A=2\sum_{b\in R}\ip ab^2=8h$, so
\begin{equation}
(n-1)\kappa_1=8h-(2h+12)=6h-12 .
\end{equation}
For $c\in B$, polarizing the fourth moment at the root $c-a$ gives, by the cubic identity,
\[
2\lambda=F(c-a)=4\lambda-8\lambda+6\ip{Ac}c .
\]
Hence $\ip{Ac}c=\lambda$. Since the squared lengths of the components of $c$ along $a$ and in $a^\perp$ are $\frac12,\frac32$, respectively, we get $\lambda=\frac12\lambda+\frac32\kappa_1$. Substituting $\kappa_1=\frac23(h+6)$ in (7.7) yields $(10-n)h=6(n+2)$, giving (3).

The same proof step by step, with the names of the Lean lemmas:

Root products are integers, `|R| = nh` (`integral`, `card_roots`). Fix a root `e` and put `B = {b ∈ R : ⟪e, b⟫ = 1}`; `e - B = B`, `B` spans `V` (`span_BB`), and `R ∩ e^⊥ = {b - c : ⟪b, c⟫ = 1}` (`perp`). The symmetric
operator `A x = ∑ ⟪e, b⟫² ⟪b, x⟫ b` commutes with the reflections in `e` and in the roots perpendicular to `e`, so these roots are eigenvectors.
NOT SCALAR on `e^⊥` (`split`). `e^⊥ = P ⊕ Q`, nonzero, and each root perpendicular to `e` lies in `P` or `Q`. For `b, c ∈ B` one of `b - c`, `b - (e - c)` is such a root or zero, so `b_P = ±c_P` or `b_Q = ±c_Q`; hence, after an exchange, `b_P = ±p`
for all `b ∈ B`, `P = ℝ p`, and `R ∩ P ⊂ {±2p}`. If `P` has no root, `X = {0, e} ∪ B₊` is equidistant and its nonzero differences are the roots; the reflections permute `X`, and `X` minus its mean is the set of (1) (`no_root`, `centred`). If `2p` is a root,
`f = e/2 + p`, `f' = e/2 - p` and `B₊ - f` are, with signs, an orthonormal basis, and the roots are the sums of two perpendicular members (`with_root`, `signed_basis`); the second moment at `f_1` counts them, `h = 2(n-1)` (`count`): this is (2).
SCALAR (`scalar_case`). `∑ ⟪b, x⟫ b = 2h x` (`second`), `∑ ⟪b, u⟫³ b = (2h + 12) u` for a root `u` (`third`). The trace gives `(n-1) κ = 6h - 12`; the fourth moment at the root `c - e`, polarized, gives `κ = (2h + 12)/3`; so `(10-n) h = 6(n+2)`: this is (3).

FIDELITY STATEMENT

The statement of the paper:

Let $n\ge6$, and suppose that the orders $m_{ij}$ of the products $s_is_j$ are at most $3$. Let $R$ be the set of all roots, with $\ip bb=2$. Then one of the following holds.
\begin{enumerate}
\item $V$ is spanned by a finite $W$-stable set $Y$ of vectors of the same length such that $\ip y{y'}$ has the same value for all $y\ne y'$ in $Y$.
\item $V$ has an orthonormal basis $f_1,\dots,f_n$ such that $R=\{\pm f_i\pm f_j:i\ne j\}$, and $h=2(n-1)$.
\item $(10-n)h=6(n+2)$.
\end{enumerate}

The Lean statement:

`Φ` is the set `R` of all roots, of squared length 2, `a` the simple roots, `W = reflGroup Φ` irreducible on `V = E`, `n = finrank ℝ E ≥ 6`; `m_ij` is the order of `s_i s_j`, at most 3; `k` is the Coxeter number `h` (`IsCoxeterNumber`: each product of all simple
reflections, in any order, has the order `k`). `cs` presents the same group by the matrix `M` with the Gram matrix of `a`; it is used only for `|R| = nh`, through the root count `F26.coxnum` of the library. The three alternatives are the printed ones.
DIFFERENCES OF BOOKKEEPING: `h = 2(n-1)` is counted by the second moment at one basis vector and not by `|R| = 2n(n-1)`; the trace is taken in one orthonormal basis; `P` is one eigenspace of `A` on `e^⊥` and `Q` its complement.
-/
namespace MilnorFibres.RootSets
open FOLDU SETCMP
open scoped RealInnerProductSpace

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Φ : Set E} {a : ι → E}

/-- a root system whose products are integers -/
structure IRS (Φ : Set E) : Prop where
  rs : IsRootSystem Φ
  int : ∀ b ∈ Φ, ∀ c ∈ Φ, ∃ k : ℤ, ⟪b, c⟫ = k
  irr : Irred (reflGroup Φ)

section basic
omit [FiniteDimensional ℝ E]
variable (H : IRS Φ)
include H

theorem IRS.two {b : E} (hb : b ∈ Φ) : ⟪b, b⟫ = 2 := H.rs.norm b hb
theorem IRS.neg {b : E} (hb : b ∈ Φ) : -b ∈ Φ := H.rs.neg hb
theorem IRS.rf {b c : E} (hb : b ∈ Φ) : refl b c = c - ⟪b, c⟫ • b := refl_apply2 (H.two hb) c

/-- the five values of the product of two roots -/
theorem IRS.five {b c : E} (hb : b ∈ Φ) (hc : c ∈ Φ) : ⟪b, c⟫ = 0 ∨ ⟪b, c⟫ = 1 ∨ ⟪b, c⟫ = -1 ∨ b = c ∨ b = -c := by
  obtain ⟨k, hk⟩ := H.int b hb c hc
  have h1 : ⟪b - c, b - c⟫ = 4 - 2 * k := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm b c, H.two hb, H.two hc, hk]; ring
  have h2 : ⟪b + c, b + c⟫ = 4 + 2 * k := by
    simp only [inner_add_left, inner_add_right, real_inner_comm b c, H.two hb, H.two hc, hk]; ring
  have h3 : (k : ℝ) ≤ 2 := by have := real_inner_self_nonneg (x := b - c); linarith
  have h4 : (-2 : ℝ) ≤ k := by have := real_inner_self_nonneg (x := b + c); linarith
  have h3' : k ≤ 2 := by exact_mod_cast h3
  have h4' : -2 ≤ k := by exact_mod_cast h4
  obtain rfl | rfl | rfl | rfl | rfl : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · right; right; right; right
    have : b + c = 0 := by rw [← inner_self_eq_zero (𝕜 := ℝ), h2]; norm_num
    exact eq_neg_of_add_eq_zero_left this
  · right; right; left; rw [hk]; norm_num
  · left; rw [hk]; norm_num
  · right; left; rw [hk]; norm_num
  · right; right; right; left
    have : b - c = 0 := by rw [← inner_self_eq_zero (𝕜 := ℝ), h1]; norm_num
    exact sub_eq_zero.1 this

theorem IRS.sub {b c : E} (hb : b ∈ Φ) (hc : c ∈ Φ) (h : ⟪b, c⟫ = 1) : b - c ∈ Φ := by
  have := H.rs.stable c hc b hb
  rwa [H.rf hc, real_inner_comm, h, one_smul] at this

/-! the set `B` of the roots with the product `1` with the fixed root `e` -/
variable {e : E} (he : e ∈ Φ)
include he

omit H he in
/-- the roots with the product `1` with `e` -/
def BB (Φ : Set E) (e : E) : Set E := {b | b ∈ Φ ∧ ⟪e, b⟫ = 1}

theorem IRS.compl {b : E} (hb : b ∈ BB Φ e) : e - b ∈ BB Φ e :=
  ⟨H.sub he hb.1 hb.2, by rw [inner_sub_right, H.two he, hb.2]; norm_num⟩

omit he in
theorem IRS.perm {r b : E} (hr : r ∈ Φ) (h0 : ⟪e, r⟫ = 0) (hb : b ∈ BB Φ e) : refl r b ∈ BB Φ e :=
  ⟨H.rs.stable r hr b hb.1, by rw [H.rf hr, inner_sub_right, real_inner_smul_right, h0, hb.2]; norm_num⟩

/-- roots that are not perpendicular to `e` -/
theorem IRS.cases {c : E} (hc : c ∈ Φ) : ⟪e, c⟫ = 0 ∨ c = e ∨ c = -e ∨ c ∈ BB Φ e ∨ -c ∈ BB Φ e := by
  rcases H.five he hc with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨H.neg hc, by rw [inner_neg_right, h, neg_neg]⟩)))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl (by rw [h, neg_neg])))

end basic

section span
omit [FiniteDimensional ℝ E]
variable (H : IRS Φ)
include H

/-- a nonzero subspace that all reflections keep is everything -/
theorem IRS.stab {S : Submodule ℝ E} (h : ∀ r ∈ Φ, ∀ x ∈ S, refl r x ∈ S) (h0 : S ≠ ⊥) : S = ⊤ := by
  refine (H.irr.2 S fun g hg => ?_).resolve_left h0
  have key : ∀ x ∈ S, g x ∈ S ∧ g⁻¹ x ∈ S := by
    induction hg using Subgroup.closure_induction with
    | mem g hg => obtain ⟨r, hr, rfl⟩ := hg; rw [refl_inv]; exact fun x hx => ⟨h r hr x hx, h r hr x hx⟩
    | one => intro x hx; rw [inv_one]; exact ⟨hx, hx⟩
    | mul g g' _ _ h1 h2 => intro x hx; rw [mul_inv_rev]; exact ⟨(h1 _ (h2 x hx).1).1, (h2 _ (h1 x hx).2).2⟩
    | inv g hg h1 => intro x hx; rw [inv_inv]; exact (h1 x hx).symm
  exact fun x hx => (key x hx).1

variable {e : E} (he : e ∈ Φ)
include he

/-- `B` spans the space (rank at least 2) -/
theorem IRS.span_BB (hn : ∃ x : E, x ≠ 0 ∧ ⟪e, x⟫ = 0) : Submodule.span ℝ (BB Φ e) = ⊤ ∧ (BB Φ e).Nonempty := by
  have he0 := ne_zero_of_mem H.rs he
  have h1 : Submodule.span ℝ (insert e (BB Φ e)) = ⊤ := by
    refine H.stab (fun r hr x hx => ?_) fun h0 => he0 ?_
    · have hem : e ∈ Submodule.span ℝ (insert e (BB Φ e)) := Submodule.subset_span (Set.mem_insert _ _)
      have hB : ∀ b ∈ BB Φ e, b ∈ Submodule.span ℝ (insert e (BB Φ e)) := fun b hb => Submodule.subset_span (Set.mem_insert_of_mem _ hb)
      have hr' : ⟪e, r⟫ = 0 ∨ r ∈ Submodule.span ℝ (insert e (BB Φ e)) := by
        rcases H.cases he hr with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (h ▸ hem)
        · exact Or.inr (h ▸ Submodule.neg_mem _ hem)
        · exact Or.inr (hB r h)
        · have := Submodule.neg_mem _ (hB _ h); rw [neg_neg] at this; exact Or.inr this
      rcases hr' with h | h
      · induction hx using Submodule.span_induction with
        | mem x hx =>
          rcases hx with hx | hx
          · rw [hx, H.rf hr, real_inner_comm, h, zero_smul, sub_zero]; exact hem
          · exact hB _ (H.perm hr h hx)
        | zero => rw [map_zero]; exact zero_mem _
        | add x y _ _ h3 h4 => rw [map_add]; exact add_mem h3 h4
        | smul c x _ h3 => rw [map_smul]; exact Submodule.smul_mem _ _ h3
      · rw [H.rf hr]; exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ h)
    · have : e ∈ Submodule.span ℝ (insert e (BB Φ e)) := Submodule.subset_span (Set.mem_insert _ _)
      rwa [h0, Submodule.mem_bot] at this
  have h2 : (BB Φ e).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    obtain ⟨x, hx, hx2⟩ := hn
    have h3 : x ∈ Submodule.span ℝ (insert e (BB Φ e)) := h1 ▸ Submodule.mem_top
    rw [hc, insert_empty_eq, Submodule.mem_span_singleton] at h3
    obtain ⟨c, rfl⟩ := h3
    rw [real_inner_smul_right, H.two he] at hx2
    exact hx (by rw [show c = 0 by linarith, zero_smul])
  refine ⟨?_, h2⟩
  rw [← h1]
  refine le_antisymm (Submodule.span_mono (Set.subset_insert _ _)) (Submodule.span_le.2 ?_)
  rintro x (hx | hx)
  · obtain ⟨b, hb⟩ := h2
    have := Submodule.add_mem _ (Submodule.subset_span hb) (Submodule.subset_span (H.compl he hb) : e - b ∈ Submodule.span ℝ (BB Φ e))
    rw [hx]; simpa using this
  · exact Submodule.subset_span hx

/-- the roots perpendicular to `e` are differences of elements of `B` -/
theorem IRS.perp (hsp : Submodule.span ℝ (BB Φ e) = ⊤) {r : E} (hr : r ∈ Φ) (h0 : ⟪e, r⟫ = 0) : ∃ b ∈ BB Φ e, ∃ c ∈ BB Φ e, ⟪b, c⟫ = 1 ∧ r = b - c := by
  obtain ⟨b, hb, hrb⟩ : ∃ b ∈ BB Φ e, ⟪r, b⟫ ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : ∀ x : E, ⟪r, x⟫ = 0 := by
      intro x
      have hx : x ∈ Submodule.span ℝ (BB Φ e) := hsp ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem x hx => exact hc x hx
      | zero => exact inner_zero_right _
      | add x y _ _ h3 h4 => rw [inner_add_right, h3, h4, add_zero]
      | smul c x _ h3 => rw [real_inner_smul_right, h3, mul_zero]
    exact absurd (h1 r) (by rw [H.two hr]; norm_num)
  have hsb := H.perm hr h0 hb
  rw [H.rf hr] at hsb
  rcases H.five hr hb.1 with h | h | h | h | h
  · exact absurd h hrb
  · rw [h, one_smul] at hsb
    exact ⟨b, hb, b - r, hsb, by rw [inner_sub_right, H.two hb.1, real_inner_comm, h]; norm_num, by abel⟩
  · rw [h, neg_smul, one_smul, sub_neg_eq_add] at hsb
    exact ⟨b + r, hsb, b, hb, by rw [inner_add_left, H.two hb.1, h]; norm_num, by abel⟩
  · exact absurd hb.2 (by rw [← h, h0]; norm_num)
  · exact absurd hb.2 (by rw [show b = -r by rw [h, neg_neg], inner_neg_right, h0]; norm_num)
end span

/-! the moments -/
section moments
/-- `x ↦ ∑ w(b) ⟪b, x⟫ b` -/
noncomputable def Op (hf : Φ.Finite) (w : E → ℝ) : E →ₗ[ℝ] E := ∑ b ∈ hf.toFinset, w b • ((innerₛₗ ℝ b).smulRight b)

omit [FiniteDimensional ℝ E] in
theorem Op_apply (hf : Φ.Finite) (w : E → ℝ) (x : E) : Op hf w x = ∑ b ∈ hf.toFinset, (w b * ⟪b, x⟫) • b := by
  unfold Op
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul]; rfl
omit [FiniteDimensional ℝ E] in
theorem Op_inner (hf : Φ.Finite) (w : E → ℝ) (x y : E) : ⟪Op hf w x, y⟫ = ∑ b ∈ hf.toFinset, w b * ⟪b, x⟫ * ⟪b, y⟫ := by
  rw [Op_apply, sum_inner]
  exact Finset.sum_congr rfl fun b _ => by rw [real_inner_smul_left]
omit [FiniteDimensional ℝ E] in
theorem Op_symm (hf : Φ.Finite) (w : E → ℝ) : (Op hf w).IsSymmetric := by
  intro x y
  rw [Op_inner, real_inner_comm, Op_inner]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [FiniteDimensional ℝ E] in
theorem refl_refl (r x : E) : refl r (refl r x) = x := by
  have := congrArg (fun g : E ≃ₗᵢ[ℝ] E => g x) (refl_mul_self r); exact this
omit [FiniteDimensional ℝ E] in
theorem refl_adj (r x y : E) : ⟪refl r x, y⟫ = ⟪x, refl r y⟫ := by rw [inner_inv, refl_inv]

omit [FiniteDimensional ℝ E] in
theorem Op_comm (H : IRS Φ) (w : E → ℝ) {r : E} (hr : r ∈ Φ) (hw : ∀ b ∈ Φ, w (refl r b) = w b) (x : E) :
    Op H.rs.finite w (refl r x) = refl r (Op H.rs.finite w x) := by
  rw [Op_apply, Op_apply, map_sum]
  refine Finset.sum_nbij' (fun b => refl r b) (fun b => refl r b) (fun b hb => ?_) (fun b hb => ?_) (fun b _ => refl_refl r b) (fun b _ => refl_refl r b) fun b hb => ?_
  · rw [Set.Finite.mem_toFinset] at hb ⊢; exact H.rs.stable r hr b hb
  · rw [Set.Finite.mem_toFinset] at hb ⊢; exact H.rs.stable r hr b hb
  · rw [Set.Finite.mem_toFinset] at hb
    rw [map_smul, refl_refl, hw b hb, refl_adj]

/-- a symmetric map has an eigenvector -/
theorem eigen {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] {T : F →ₗ[ℝ] F} (hT : T.IsSymmetric) :
    ∃ μ : ℝ, ∃ v : F, v ≠ 0 ∧ T v = μ • v := by
  have hpos : 0 < Module.finrank ℝ F := Module.finrank_pos
  let i : Fin (Module.finrank ℝ F) := ⟨0, hpos⟩
  exact ⟨_, hT.eigenvectorBasis rfl i, (hT.eigenvectorBasis rfl).orthonormal.ne_zero i, hT.apply_eigenvectorBasis rfl i⟩

/-- the second moment -/
theorem second (H : IRS Φ) {k : ℕ} (hk : Φ.ncard = Module.finrank ℝ E * k) (x : E) : ∑ b ∈ H.rs.finite.toFinset, ⟪b, x⟫ • b = (2 * k : ℝ) • x := by
  have := H.irr.1
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨μ, v, hv, hvμ⟩ := eigen (Op_symm H.rs.finite fun _ => 1)
  have h1 : Module.End.eigenspace (Op H.rs.finite fun _ => 1) μ = ⊤ := by
    refine H.stab (fun r hr x hx => ?_) fun h0 => hv ?_
    · rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [Op_comm H _ hr (fun _ _ => rfl), hx, map_smul]
    · have : v ∈ Module.End.eigenspace (Op H.rs.finite fun _ => 1) μ := Module.End.mem_eigenspace_iff.2 hvμ
      rwa [h0, Submodule.mem_bot] at this
  have h2 : ∀ x, Op H.rs.finite (fun _ => 1) x = μ • x := fun x => Module.End.mem_eigenspace_iff.1 (h1 ▸ Submodule.mem_top)
  have h3 : μ = 2 * k := by
    let f := stdOrthonormalBasis ℝ E
    have h4 : ∑ i, ⟪Op H.rs.finite (fun _ => 1) (f i), f i⟫ = μ * Module.finrank ℝ E := by
      simp only [h2, real_inner_smul_left, real_inner_self_eq_norm_sq, f.orthonormal.1]; simp [mul_comm]
    simp only [Op_inner] at h4
    rw [Finset.sum_comm] at h4
    have h5 : ∀ b ∈ H.rs.finite.toFinset, ∑ i, 1 * ⟪b, f i⟫ * ⟪b, f i⟫ = 2 := by
      intro b hb
      rw [Set.Finite.mem_toFinset] at hb
      rw [← H.two hb, ← f.sum_inner_mul_inner b b]
      exact Finset.sum_congr rfl fun i _ => by rw [one_mul, real_inner_comm b (f i)]
    rw [Finset.sum_congr rfl h5, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card Φ H.rs.finite, hk] at h4
    push_cast at h4
    have : (Module.finrank ℝ E : ℝ) * μ = Module.finrank ℝ E * (2 * k) := by linarith
    exact mul_left_cancel₀ hn.ne' this
  have h6 := h2 x
  rw [Op_apply, h3] at h6
  simpa only [one_mul] using h6

/-- the third moment at a root -/
theorem third (H : IRS Φ) {k : ℕ} (hk : Φ.ncard = Module.finrank ℝ E * k) {u : E} (hu : u ∈ Φ) :
    ∑ b ∈ H.rs.finite.toFinset, ⟪b, u⟫ ^ 3 • b = (2 * k + 12 : ℝ) • u := by
  classical
  have hu0 := ne_zero_of_mem H.rs hu
  have hne : u ≠ -u := fun h => by
    have h1 := H.two hu
    have h2 : ⟪u, u⟫ = -⟪u, u⟫ := (congrArg (fun z => ⟪u, z⟫) h).trans (inner_neg_right u u)
    linarith
  have h1 : ∑ b ∈ H.rs.finite.toFinset, (⟪b, u⟫ ^ 3 - ⟪b, u⟫) • b = (12 : ℝ) • u := by
    rw [← Finset.sum_subset (s₁ := {u, -u}) (fun b hb => ?_) fun b hb hb' => ?_]
    · rw [Finset.sum_pair hne, inner_neg_left, H.two hu, smul_neg, ← sub_eq_add_neg, ← sub_smul]; norm_num
    · rw [Set.Finite.mem_toFinset]
      rw [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hu
      · exact H.neg hu
    · rw [Set.Finite.mem_toFinset] at hb
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb'
      rcases H.five hb hu with h | h | h | h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
      · rw [h]; norm_num
      · exact absurd h hb'.1
      · exact absurd h hb'.2
  have h2 := second H hk u
  have h3 : ∑ b ∈ H.rs.finite.toFinset, ⟪b, u⟫ ^ 3 • b = ∑ b ∈ H.rs.finite.toFinset, (⟪b, u⟫ ^ 3 - ⟪b, u⟫) • b + ∑ b ∈ H.rs.finite.toFinset, ⟪b, u⟫ • b := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [← add_smul, sub_add_cancel]
  rw [h3, h1, h2, ← add_smul]; congr 1; ring

/-- the case of a scalar fourth moment -/
theorem scalar_case (H : IRS Φ) {k : ℕ} (hk : Φ.ncard = Module.finrank ℝ E * k) {e : E} (he : e ∈ Φ) (hne : (BB Φ e).Nonempty) {κ : ℝ}
    (hκ : ∀ x, ⟪e, x⟫ = 0 → Op H.rs.finite (fun b => ⟪b, e⟫ ^ 2) x = κ • x) : (10 - Module.finrank ℝ E : ℝ) * k = 6 * (Module.finrank ℝ E + 2) := by
  set A := Op H.rs.finite (fun b => ⟪b, e⟫ ^ 2) with hA
  set lam : ℝ := 2 * k + 12 with hlam
  have hAe : A e = lam • e := by
    rw [hA, Op_apply, ← third H hk he]; exact Finset.sum_congr rfl fun b _ => by congr 1
  have hAx : ∀ x, A x = κ • x + ((lam - κ) * ⟪e, x⟫ / 2) • e := by
    intro x
    have h1 := hκ (x - (⟪e, x⟫ / 2) • e) (by rw [inner_sub_right, real_inner_smul_right, H.two he]; ring)
    rw [map_sub, map_smul, hAe, sub_eq_iff_eq_add] at h1
    rw [h1, smul_sub, smul_smul, smul_smul, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
    congr 2; ring
  -- the trace
  have h2 : ∀ u v : E, ⟪(2 * k : ℝ) • u, v⟫ = ∑ b ∈ H.rs.finite.toFinset, ⟪b, u⟫ * ⟪b, v⟫ := by
    intro u v
    rw [← second H hk u, sum_inner]; exact Finset.sum_congr rfl fun b _ => by rw [real_inner_smul_left]
  let f := stdOrthonormalBasis ℝ E
  have t1 : ∑ i, ⟪A (f i), f i⟫ = 8 * k := by
    simp only [hA, Op_inner]
    rw [Finset.sum_comm]
    have h5 : ∀ b ∈ H.rs.finite.toFinset, ∑ i, ⟪b, e⟫ ^ 2 * ⟪b, f i⟫ * ⟪b, f i⟫ = 2 * (⟪b, e⟫ * ⟪b, e⟫) := by
      intro b hb
      rw [Set.Finite.mem_toFinset] at hb
      have h6 := f.sum_inner_mul_inner b b
      rw [H.two hb] at h6
      calc ∑ i, ⟪b, e⟫ ^ 2 * ⟪b, f i⟫ * ⟪b, f i⟫ = ⟪b, e⟫ ^ 2 * ∑ i, ⟪b, f i⟫ * ⟪f i, b⟫ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm b (f i)]; ring
        _ = _ := by rw [h6]; ring
    rw [Finset.sum_congr rfl h5, ← Finset.mul_sum, ← h2, real_inner_smul_left, H.two he]; ring
  have t2 : ∑ i, ⟪A (f i), f i⟫ = κ * Module.finrank ℝ E + (lam - κ) := by
    have h5 : ∀ i, ⟪A (f i), f i⟫ = κ + (lam - κ) / 2 * (⟪e, f i⟫ * ⟪f i, e⟫) := by
      intro i
      rw [hAx, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, f.orthonormal.1, real_inner_comm e (f i)]; ring
    simp only [h5]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, f.sum_inner_mul_inner, H.two he]
    simp; ring
  -- polarization at `c - e`
  obtain ⟨c, hc⟩ := hne
  have hce : ⟪c, e⟫ = 1 := by rw [real_inner_comm]; exact hc.2
  have hr := H.sub hc.1 he hce
  have fourth : ∀ u ∈ Φ, ∀ v : E, ∑ b ∈ H.rs.finite.toFinset, ⟪b, u⟫ ^ 3 * ⟪b, v⟫ = lam * ⟪u, v⟫ := by
    intro u hu v
    rw [← real_inner_smul_left, hlam, ← third H hk hu, sum_inner]
    exact Finset.sum_congr rfl fun b _ => by rw [real_inner_smul_left]
  have p1 := fourth _ hr (c - e)
  have p2 := fourth _ hc.1 c
  have p3 := fourth _ he e
  have p4 := fourth _ hc.1 e
  have p5 := fourth _ he c
  have p6 : ⟪A c, c⟫ = ∑ b ∈ H.rs.finite.toFinset, ⟪b, e⟫ ^ 2 * ⟪b, c⟫ * ⟪b, c⟫ := by rw [hA, Op_inner]
  have p7 : ⟪A c, c⟫ = 2 * κ + (lam - κ) / 2 := by
    rw [hAx, inner_add_left, real_inner_smul_left, real_inner_smul_left, H.two hc.1, hc.2]; ring
  rw [H.two hr] at p1
  rw [H.two hc.1] at p2
  rw [H.two he] at p3
  rw [hce] at p4
  rw [hc.2] at p5
  have p8 : ∑ b ∈ H.rs.finite.toFinset, ⟪b, c - e⟫ ^ 3 * ⟪b, c - e⟫ = ∑ b ∈ H.rs.finite.toFinset, ⟪b, c⟫ ^ 3 * ⟪b, c⟫ + ∑ b ∈ H.rs.finite.toFinset, ⟪b, e⟫ ^ 3 * ⟪b, e⟫
      - 4 * ∑ b ∈ H.rs.finite.toFinset, ⟪b, c⟫ ^ 3 * ⟪b, e⟫ - 4 * ∑ b ∈ H.rs.finite.toFinset, ⟪b, e⟫ ^ 3 * ⟪b, c⟫ + 6 * ∑ b ∈ H.rs.finite.toFinset, ⟪b, e⟫ ^ 2 * ⟪b, c⟫ * ⟪b, c⟫ := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_sub_right]; ring
  rw [p1, p2, p3, p4, p5, ← p6, p7] at p8
  have hκ' : κ = lam / 3 := by linarith
  rw [t2, hκ', hlam] at t1
  linarith
end moments

/-! the case of a fourth moment that is not scalar -/
section split

/-- the outcome of the comparison of the two projections -/
def Line (Φ : Set E) (e : E) : Prop := ∃ p : E, p ≠ 0 ∧ ⟪e, p⟫ = 0 ∧ (∀ b ∈ BB Φ e, ⟪p, b⟫ = ⟪p, p⟫ ∨ ⟪p, b⟫ = -⟪p, p⟫) ∧
  ∀ r ∈ Φ, ⟪e, r⟫ = 0 → ⟪p, r⟫ = 0 ∨ ∃ t : ℝ, r = t • p

omit [FiniteDimensional ℝ E] in
/-- if the projections of `B` to `S` are `±p`, then `S = ℝ p` -/
theorem line_of {e : E} (hsp : Submodule.span ℝ (BB Φ e) = ⊤) {S : Submodule ℝ E} (π : E →ₗ[ℝ] E) (h1 : ∀ u ∈ S, π u = u)
    (h2 : ∀ u ∈ S, ∀ x, ⟪u, x⟫ = ⟪u, π x⟫) (h3 : ∀ u ∈ S, ⟪e, u⟫ = 0) (h4 : S ≠ ⊥) (h5 : ∀ r ∈ Φ, ⟪e, r⟫ = 0 → π r = 0 ∨ π r = r)
    {p : E} (hp : p ∈ S) (h6 : ∀ b ∈ BB Φ e, π b = p ∨ π b = -p) : Line Φ e := by
  have h7 : ∀ x, π x ∈ Submodule.span ℝ {p} := by
    intro x
    have hx : x ∈ Submodule.span ℝ (BB Φ e) := hsp ▸ Submodule.mem_top
    have hp' : p ∈ Submodule.span ℝ {p} := Submodule.mem_span_singleton_self p
    induction hx using Submodule.span_induction with
    | mem x hx => rcases h6 x hx with h | h <;> rw [h]; exacts [hp', Submodule.neg_mem _ hp']
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ h3 h4 => rw [map_add]; exact add_mem h3 h4
    | smul c x _ h3 => rw [map_smul]; exact Submodule.smul_mem _ _ h3
  refine ⟨p, ?_, h3 p hp, fun b hb => ?_, fun r hr h0 => ?_⟩
  · rintro rfl
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
    have := h7 u
    rw [h1 u hu, Submodule.span_zero_singleton, Submodule.mem_bot] at this
    exact hu0 this
  · rw [h2 p hp b]
    rcases h6 b hb with h | h <;> rw [h]
    · exact Or.inl rfl
    · right; rw [inner_neg_right]
  · rcases h5 r hr h0 with h | h
    · left; rw [h2 p hp r, h, inner_zero_right]
    · right
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (h7 r)
      exact ⟨t, by rw [ht, h]⟩

theorem split (H : IRS Φ) {e : E} (he : e ∈ Φ) (hsp : Submodule.span ℝ (BB Φ e) = ⊤) (hB : (BB Φ e).Nonempty) (hn : ∃ x : E, x ≠ 0 ∧ ⟪e, x⟫ = 0) :
    (∃ κ : ℝ, ∀ x, ⟪e, x⟫ = 0 → Op H.rs.finite (fun b => ⟪b, e⟫ ^ 2) x = κ • x) ∨ Line Φ e := by
  set A := Op H.rs.finite (fun b => ⟪b, e⟫ ^ 2) with hA
  have hAs : A.IsSymmetric := Op_symm _ _
  have hee := H.two he
  -- the roots `e` and `r ⟂ e` are eigenvectors
  have hroot : ∀ r ∈ Φ, (r = e ∨ ⟪e, r⟫ = 0) → ∃ ν : ℝ, A r = ν • r := by
    intro r hr h
    have h1 : A (refl r r) = refl r (A r) := by
      refine Op_comm H _ hr (fun b _ => ?_) r
      rcases h with h | h
      · subst h; rw [refl_adj, refl_self, inner_neg_right, neg_sq]
      · rw [refl_adj, H.rf hr, real_inner_comm, real_inner_comm e r] at *
        rw [h, zero_smul, sub_zero, real_inner_comm]
    rw [refl_self, map_neg, H.rf hr] at h1
    refine ⟨⟪r, A r⟫ / 2, ?_⟩
    have h2 : (2 : ℝ) • A r = ⟪r, A r⟫ • r := by rw [two_smul]; nth_rewrite 1 [← neg_neg (A r)]; rw [h1]; abel
    rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul]; norm_num
  obtain ⟨lam, hlam⟩ := hroot e he (Or.inl rfl)
  let F : Submodule ℝ E := (ℝ ∙ e)ᗮ
  have hF : ∀ x, x ∈ F ↔ ⟪e, x⟫ = 0 := fun x => Submodule.mem_orthogonal_singleton_iff_inner_right
  have hAF : ∀ x ∈ F, A x ∈ F := fun x hx => by
    rw [hF] at hx ⊢; rw [← hAs, hlam, real_inner_smul_left, hx, mul_zero]
  have : Nontrivial F := by
    obtain ⟨x, hx, hx0⟩ := hn
    exact ⟨⟨⟨x, (hF x).2 hx0⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  obtain ⟨κ, v, hv, hvκ⟩ := eigen (hAs.restrict_invariant hAF)
  have hv1 : A v = κ • (v : E) := congrArg Subtype.val hvκ
  let P : Submodule ℝ E := Module.End.eigenspace A κ ⊓ F
  have hP : ∀ x, x ∈ P ↔ A x = κ • x ∧ ⟪e, x⟫ = 0 := fun x => by rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff, hF]
  let Q : Submodule ℝ E := Pᗮ ⊓ F
  have hQ : ∀ x, x ∈ Q ↔ (∀ u ∈ P, ⟪u, x⟫ = 0) ∧ ⟪e, x⟫ = 0 := fun x => by rw [Submodule.mem_inf, Submodule.mem_orthogonal, hF]
  have hP0 : P ≠ ⊥ := fun h0 => hv (Subtype.ext (by
    have h1 : (v : E) ∈ P := (hP _).2 ⟨hv1, (hF _).1 v.2⟩
    rwa [h0, Submodule.mem_bot] at h1))
  let pP : E →ₗ[ℝ] E := P.starProjection.toLinearMap
  have hpP : ∀ x, pP x ∈ P := fun x => Submodule.starProjection_apply_mem _ _
  have hpP1 : ∀ u ∈ P, pP u = u := fun u hu => Submodule.starProjection_eq_self_iff.2 hu
  have hpP2 : ∀ u ∈ P, ∀ x, ⟪u, x⟫ = ⟪u, pP x⟫ := fun u hu x => by
    have h1 := Submodule.sub_starProjection_mem_orthogonal (K := P) x
    have h2 := (Submodule.mem_orthogonal _ _).1 h1 u hu
    rw [inner_sub_right] at h2; exact sub_eq_zero.1 h2
  let pQ : E →ₗ[ℝ] E := LinearMap.id - (innerₛₗ ℝ e).smulRight ((2⁻¹ : ℝ) • e) - pP
  have hpQx : ∀ x, pQ x = x - (⟪e, x⟫ / 2) • e - pP x := fun x => by
    change x - ⟪e, x⟫ • (2⁻¹ : ℝ) • e - pP x = _
    rw [smul_smul]; rfl
  have hpQ : ∀ x, pQ x ∈ Q := fun x => by
    rw [hQ, hpQx]
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_comm e u, ((hP u).1 hu).2, ← hpP2 u hu]; ring
    · rw [inner_sub_right, inner_sub_right, real_inner_smul_right, hee, ((hP _).1 (hpP x)).2]; ring
  have hpQ1 : ∀ u ∈ Q, pQ u = u := fun u hu => by
    have h1 := (hQ u).1 hu
    have h2 : pP u = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), ← hpP2 _ (hpP u)]; exact h1.1 _ (hpP u)
    rw [hpQx, h1.2, h2]; simp
  have hpQ2 : ∀ u ∈ Q, ∀ x, ⟪u, x⟫ = ⟪u, pQ x⟫ := fun u hu x => by
    have h1 := (hQ u).1 hu
    rw [hpQx, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_comm e u, h1.2, real_inner_comm (pP x) u, h1.1 _ (hpP x)]; ring
  by_cases hQ0 : Q = ⊥
  · left
    refine ⟨κ, fun x hx => ?_⟩
    have h1 := hpQ x
    rw [hQ0, Submodule.mem_bot, hpQx, hx, zero_div, zero_smul, sub_zero, sub_eq_zero] at h1
    rw [h1]; exact ((hP _).1 (hpP x)).1
  right
  -- each root perpendicular to `e` lies in `P` or in `Q`
  have hPQ : ∀ r ∈ Φ, ⟪e, r⟫ = 0 → (pP r = r ∧ pQ r = 0) ∨ (pP r = 0 ∧ pQ r = r) := by
    intro r hr h0
    obtain ⟨ν, hν⟩ := hroot r hr (Or.inr h0)
    by_cases hc : ν = κ
    · left
      have h1 := hpP1 r ((hP r).2 ⟨hc ▸ hν, h0⟩)
      exact ⟨h1, by rw [hpQx, h0, h1]; simp⟩
    · right
      have h1 : r ∈ Q := by
        refine (hQ r).2 ⟨fun u hu => ?_, h0⟩
        have h2 := hAs u r
        rw [((hP u).1 hu).1, hν, real_inner_smul_left, real_inner_smul_right] at h2
        have h3 : (κ - ν) * ⟪u, r⟫ = 0 := by linarith
        exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hc))
      have h2 := hpQ1 r h1
      refine ⟨?_, h2⟩
      rw [← inner_self_eq_zero (𝕜 := ℝ), ← hpP2 _ (hpP r)]; exact ((hQ r).1 h1).1 _ (hpP r)
  have hpPe : pP e = 0 := by rw [← inner_self_eq_zero (𝕜 := ℝ), ← hpP2 _ (hpP e), real_inner_comm]; exact ((hP _).1 (hpP e)).2
  have hpQe : pQ e = 0 := by rw [hpQx, hee, hpPe]; simp
  -- the two relations on `B`
  have rel : ∀ b ∈ BB Φ e, ∀ c ∈ BB Φ e, (pP b = pP c ∨ pP b = -pP c) ∨ (pQ b = pQ c ∨ pQ b = -pQ c) := by
    intro b hb c hc
    have key : ∀ d ∈ BB Φ e, ⟪b, d⟫ = 1 → pP b = pP d ∨ pQ b = pQ d := by
      intro d hd hbd
      have h1 := H.sub hb.1 hd.1 hbd
      rcases hPQ _ h1 (by rw [inner_sub_right, hb.2, hd.2, sub_self]) with h2 | h2
      · right; have := h2.2; rwa [map_sub, sub_eq_zero] at this
      · left; have := h2.1; rwa [map_sub, sub_eq_zero] at this
    rcases H.five hb.1 hc.1 with h | h | h | h | h
    · have h1 := key _ (H.compl he hc) (by rw [inner_sub_right, real_inner_comm, hb.2, h, sub_zero])
      rw [map_sub, map_sub, hpPe, hpQe, zero_sub, zero_sub] at h1
      exact h1.imp Or.inr Or.inr
    · exact (key c hc h).imp Or.inl Or.inl
    · have h1 : b + c - e = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm b c, real_inner_comm e b, real_inner_comm e c, H.two hb.1, H.two hc.1, hee, hb.2, hc.2, h]
        norm_num
      have h2 := congrArg pP h1
      rw [map_sub, map_add, hpPe, sub_zero, map_zero] at h2
      exact Or.inl (Or.inr (eq_neg_of_add_eq_zero_left h2))
    · subst h; exact Or.inl (Or.inl rfl)
    · subst h
      have := hb.2; rw [inner_neg_right, hc.2] at this; norm_num at this
  obtain ⟨b₀, hb₀⟩ := hB
  by_cases hall : ∀ b ∈ BB Φ e, pP b = pP b₀ ∨ pP b = -pP b₀
  · exact line_of hsp pP hpP1 hpP2 (fun u hu => ((hP u).1 hu).2) hP0 (fun r hr h0 => (hPQ r hr h0).symm.imp And.left And.left) (hpP b₀) hall
  · push Not at hall
    obtain ⟨c, hc, hc1, hc2⟩ := hall
    have hcQ := (rel c hc b₀ hb₀).resolve_left (not_or.2 ⟨hc1, hc2⟩)
    refine line_of hsp pQ hpQ1 hpQ2 (fun u hu => ((hQ u).1 hu).2) hQ0 (fun r hr h0 => (hPQ r hr h0).imp And.right And.right) (hpQ b₀) fun d hd => ?_
    rcases rel d hd b₀ hb₀ with h | h
    · have h1 : ¬ (pP d = pP c ∨ pP d = -pP c) := by
        rintro (h1 | h1) <;> rcases h with h | h
        · exact hc1 (h1.symm.trans h)
        · exact hc2 (h1.symm.trans h)
        · exact hc2 (by rw [← h, h1, neg_neg])
        · exact hc1 (neg_injective (h1.symm.trans h))
      rcases (rel d hd c hc).resolve_left h1 with h2 | h2 <;> rcases hcQ with h3 | h3
      · exact Or.inl (h2.trans h3)
      · exact Or.inr (h2.trans h3)
      · exact Or.inr (by rw [h2, h3])
      · exact Or.inl (by rw [h2, h3, neg_neg])
    · exact h
end split

/-! the equidistant set -/
section equi
/-- alternative (1) of the lemma -/
def Alt1 (Φ : Set E) : Prop := ∃ Y : Set E, Y.Finite ∧ Submodule.span ℝ Y = ⊤ ∧ (∀ g ∈ reflGroup Φ, ∀ y ∈ Y, g y ∈ Y) ∧ (∃ r : ℝ, ∀ y ∈ Y, ‖y‖ = r) ∧
  ∃ c : ℝ, ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ⟪y, y'⟫ = c

omit [FiniteDimensional ℝ E] in
/-- an equidistant set whose differences are the roots, centred at its mean -/
theorem centred (H : IRS Φ) {X : Finset E} (hd : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟪x - y, x - y⟫ = 2) (hΦ : ∀ r, r ∈ Φ ↔ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ r = x - y)
    (hspan : Submodule.span ℝ Φ = ⊤) (hX : 2 ≤ X.card) : Alt1 Φ := by
  classical
  have hN : (0 : ℝ) < X.card := by exact_mod_cast (by omega : 0 < X.card)
  set m : E := (X.card : ℝ)⁻¹ • ∑ x ∈ X, x with hm
  have hmean : ∀ u : E, (X.card : ℝ) * ⟪u, m⟫ = ∑ z ∈ X, ⟪u, z⟫ := by
    intro u; rw [hm, real_inner_smul_right, inner_sum, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  have hdd : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟪x, y⟫ = (⟪x, x⟫ + ⟪y, y⟫) / 2 - 1 := by
    intro x hx y hy hxy
    have h1 := hd x hx y hy hxy
    simp only [inner_sub_left, inner_sub_right, real_inner_comm x y] at h1; linarith
  -- the product of a difference with the points of the set
  have hz : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ z ∈ X, ⟪x - y, z⟫ = (⟪x, x⟫ - ⟪y, y⟫) / 2 + (if z = x then 1 else 0) - (if z = y then 1 else 0) := by
    intro x hx y hy hxy z hz
    rw [inner_sub_left]
    by_cases h1 : z = x
    · subst h1; rw [if_pos rfl, if_neg hxy, real_inner_comm z y, hdd z hx y hy hxy]; ring
    · by_cases h2 : z = y
      · subst h2; rw [if_pos rfl, if_neg h1, hdd x hx z hy hxy]; ring
      · rw [if_neg h1, if_neg h2, hdd x hx z hz (Ne.symm h1), hdd y hy z hz (Ne.symm h2)]; ring
  have hm2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟪x - y, m⟫ = (⟪x, x⟫ - ⟪y, y⟫) / 2 := by
    intro x hx y hy hxy
    have h1 := hmean (x - y)
    rw [Finset.sum_congr rfl (hz x hx y hy hxy), Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq' X x, Finset.sum_ite_eq' X y, if_pos hx, if_pos hy, nsmul_eq_mul] at h1
    have h2 : (X.card : ℝ) * ⟪x - y, m⟫ = X.card * ((⟪x, x⟫ - ⟪y, y⟫) / 2) := by linarith
    exact mul_left_cancel₀ hN.ne' h2
  -- the reflection exchanges two points and fixes the others
  have hrefl : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ z ∈ X, refl (x - y) (z - m) = (if z = x then y else if z = y then x else z) - m := by
    intro x hx y hy hxy z hzz
    rw [refl_apply2 (hd x hx y hy hxy), inner_sub_right, hz x hx y hy hxy z hzz, hm2 x hx y hy hxy]
    by_cases h1 : z = x
    · subst h1; rw [if_pos rfl, if_neg hxy, if_pos rfl]; rw [show (⟪z, z⟫ - ⟪y, y⟫) / 2 + 1 - 0 - (⟪z, z⟫ - ⟪y, y⟫) / 2 = 1 by ring, one_smul]; abel
    · by_cases h2 : z = y
      · subst h2; rw [if_neg h1, if_pos rfl, if_neg h1, if_pos rfl]; rw [show (⟪x, x⟫ - ⟪z, z⟫) / 2 + 0 - 1 - (⟪x, x⟫ - ⟪z, z⟫) / 2 = -1 by ring, neg_smul, one_smul]; abel
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; rw [show (⟪x, x⟫ - ⟪y, y⟫) / 2 + 0 - 0 - (⟪x, x⟫ - ⟪y, y⟫) / 2 = 0 by ring, zero_smul, sub_zero]
  have hsame : ∀ x ∈ X, ∀ y ∈ X, ‖x - m‖ = ‖y - m‖ := by
    intro x hx y hy
    by_cases hxy : x = y
    · rw [hxy]
    · have h1 := hrefl x hx y hy hxy x hx
      rw [if_pos rfl] at h1
      rw [← h1, LinearIsometryEquiv.norm_map]
  obtain ⟨x₁, hx₁⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨(fun x => x - m) '' X, X.finite_toSet.image _, ?_, ?_, ⟨‖x₁ - m‖, ?_⟩, ⟨‖x₁ - m‖ ^ 2 - 1, ?_⟩⟩
  · rw [← top_le_iff, ← hspan, Submodule.span_le]
    intro r hr
    obtain ⟨x, hx, y, hy, -, rfl⟩ := (hΦ r).1 hr
    have := Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩ : x - m ∈ Submodule.span ℝ ((fun x => x - m) '' (X : Set E))) (Submodule.subset_span ⟨y, hy, rfl⟩ : y - m ∈ Submodule.span ℝ ((fun x => x - m) '' (X : Set E)))
    rwa [sub_sub_sub_cancel_right] at this
  · intro g hg
    have key : (∀ y ∈ (fun x => x - m) '' (X : Set E), g y ∈ (fun x => x - m) '' (X : Set E)) ∧ ∀ y ∈ (fun x => x - m) '' (X : Set E), g⁻¹ y ∈ (fun x => x - m) '' (X : Set E) := by
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        obtain ⟨r, hr, rfl⟩ := hg
        rw [refl_inv, and_self]
        obtain ⟨x, hx, y, hy, hxy, rfl⟩ := (hΦ r).1 hr
        rintro _ ⟨z, hzz, rfl⟩
        refine ⟨if z = x then y else if z = y then x else z, ?_, (hrefl x hx y hy hxy z hzz).symm⟩
        split_ifs
        exacts [hy, hx, hzz]
      | one => rw [inv_one, and_self]; exact fun y hy => hy
      | mul g g' _ _ h1 h2 => rw [mul_inv_rev]; exact ⟨fun y hy => h1.1 _ (h2.1 y hy), fun y hy => h2.2 _ (h1.2 y hy)⟩
      | inv g _ h1 => rw [inv_inv]; exact h1.symm
    exact key.1
  · rintro _ ⟨x, hx, rfl⟩; exact hsame x hx x₁ hx₁
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hxy' : x ≠ y := fun h => hxy (by rw [h])
    have h1 := hd x hx y hy hxy'
    have h2 : ⟪(x - m) - (y - m), (x - m) - (y - m)⟫ = 2 := by rw [sub_sub_sub_cancel_right]; exact h1
    rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, hsame x hx x₁ hx₁, hsame y hy x₁ hx₁] at h2
    change ⟪x - m, y - m⟫ = _
    linarith

omit [FiniteDimensional ℝ E] in
/-- no root in `P` -/
theorem no_root (H : IRS Φ) {e : E} (he : e ∈ Φ) (hsp : Submodule.span ℝ (BB Φ e) = ⊤) (hne : (BB Φ e).Nonempty) {p : E} (hp : p ≠ 0) (hep : ⟪e, p⟫ = 0)
    (h1 : ∀ b ∈ BB Φ e, ⟪p, b⟫ = ⟪p, p⟫ ∨ ⟪p, b⟫ = -⟪p, p⟫) (h2 : ∀ r ∈ Φ, ⟪e, r⟫ = 0 → ⟪p, r⟫ = 0) : Alt1 Φ := by
  classical
  have hpp : 0 < ⟪p, p⟫ := real_inner_self_pos.2 hp
  have hpe : ⟪p, e⟫ = 0 := by rw [real_inner_comm]; exact hep
  have hfin : {b | b ∈ BB Φ e ∧ ⟪p, b⟫ = ⟪p, p⟫}.Finite := H.rs.finite.subset fun b hb => hb.1.1
  let Bp := hfin.toFinset
  have hBp : ∀ b, b ∈ Bp ↔ b ∈ BB Φ e ∧ ⟪p, b⟫ = ⟪p, p⟫ := fun b => Set.Finite.mem_toFinset _
  have hminus : ∀ b ∈ BB Φ e, ⟪p, b⟫ = -⟪p, p⟫ → e - b ∈ Bp := fun b hb h => (hBp _).2 ⟨H.compl he hb, by rw [inner_sub_right, hpe, h]; ring⟩
  have hBpne : ∃ b, b ∈ Bp := by
    obtain ⟨b, hb⟩ := hne
    rcases h1 b hb with h | h
    · exact ⟨b, (hBp b).2 ⟨hb, h⟩⟩
    · exact ⟨_, hminus b hb h⟩
  have hone : ∀ b ∈ Bp, ∀ c ∈ Bp, b ≠ c → ⟪b, c⟫ = 1 := by
    intro b hb c hc hbc
    rw [hBp] at hb hc
    rcases H.five hb.1.1 hc.1.1 with h | h | h | h | h
    · exfalso
      have h3 := H.sub hb.1.1 (H.compl he hc.1).1 (by rw [inner_sub_right, real_inner_comm, hb.1.2, h, sub_zero])
      have h4 := h2 _ h3 (by rw [inner_sub_right, inner_sub_right, hb.1.2, hc.1.2, H.two he]; norm_num)
      rw [inner_sub_right, inner_sub_right, hpe, hb.2, hc.2] at h4; linarith
    · exact h
    · exfalso
      have h3 : b + c - e = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm b c, real_inner_comm e b, real_inner_comm e c, H.two hb.1.1, H.two hc.1.1, H.two he, hb.1.2, hc.1.2, h]
        norm_num
      have h4 := congrArg (fun x => ⟪p, x⟫) h3
      simp only [inner_sub_right, inner_add_right, hb.2, hc.2, hpe, inner_zero_right] at h4; linarith
    · exact absurd h hbc
    · exfalso; have := hb.1.2; rw [h, inner_neg_right, hc.1.2] at this; norm_num at this
  have hZ2 : ∀ x ∈ insert e Bp, ⟪x, x⟫ = 2 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact H.two he
    · exact H.two ((hBp x).1 hx).1.1
  have hZ1 : ∀ x ∈ insert e Bp, ∀ y ∈ insert e Bp, x ≠ y → ⟪x, y⟫ = 1 := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hxy
    · exact ((hBp y).1 hy).1.2
    · rw [real_inner_comm]; exact ((hBp x).1 hx).1.2
    · exact hone x hx y hy hxy
  have hZΦ : ∀ x ∈ insert e Bp, x ∈ Φ := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact he
    · exact ((hBp x).1 hx).1.1
  have h0Z : (0 : E) ∉ insert e Bp := fun h => by have := hZ2 0 h; rw [inner_zero_left] at this; norm_num at this
  have hspan : Submodule.span ℝ Φ = ⊤ := by
    rw [← top_le_iff, ← hsp]; exact Submodule.span_mono fun b hb => hb.1
  have mem0 : (0 : E) ∈ insert (0 : E) (insert e Bp) := Finset.mem_insert_self _ _
  have memZ : ∀ {x : E}, x ∈ insert e Bp → x ∈ insert (0 : E) (insert e Bp) := fun h => Finset.mem_insert_of_mem h
  have meme : e ∈ insert e Bp := Finset.mem_insert_self _ _
  have memB : ∀ {x : E}, x ∈ Bp → x ∈ insert e Bp := fun h => Finset.mem_insert_of_mem h
  refine centred H (X := insert 0 (insert e Bp)) ?_ ?_ hspan ?_
  · intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hxy
    · rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg]; exact hZ2 y hy
    · rw [sub_zero]; exact hZ2 x hx
    · rw [inner_sub_left, inner_sub_right, inner_sub_right, hZ2 x hx, hZ2 y hy, hZ1 x hx y hy hxy, hZ1 y hy x hx hxy.symm]; norm_num
  · intro r
    constructor
    · intro hr
      have ne0 : ∀ {x : E}, x ∈ insert e Bp → x ≠ 0 := fun hx h => h0Z (h ▸ hx)
      have case1 : ∀ c ∈ BB Φ e, ∃ x ∈ insert (0 : E) (insert e Bp), ∃ y ∈ insert (0 : E) (insert e Bp), x ≠ y ∧ c = x - y := by
        intro c hc
        rcases h1 c hc with h | h
        · have := memB ((hBp c).2 ⟨hc, h⟩)
          exact ⟨c, memZ this, 0, mem0, ne0 this, (sub_zero c).symm⟩
        · have := hminus c hc h
          refine ⟨e, memZ meme, e - c, memZ (memB this), fun h3 => ?_, by abel⟩
          have h4 := ((hBp _).1 this).1.2
          rw [← h3, H.two he] at h4; norm_num at h4
      rcases H.cases he hr with h | h | h | h | h
      · obtain ⟨b, hb, c, hc, hbc, rfl⟩ := H.perp he hsp hr h
        have h3 := h2 _ hr h
        rw [inner_sub_right] at h3
        have hbc' : b ≠ c := fun h4 => by rw [h4, H.two hc.1] at hbc; norm_num at hbc
        rcases h1 b hb with h4 | h4 <;> rcases h1 c hc with h5 | h5
        · exact ⟨b, memZ (memB ((hBp b).2 ⟨hb, h4⟩)), c, memZ (memB ((hBp c).2 ⟨hc, h5⟩)), hbc', rfl⟩
        · rw [h4, h5] at h3; linarith
        · rw [h4, h5] at h3; linarith
        · exact ⟨e - c, memZ (memB (hminus c hc h5)), e - b, memZ (memB (hminus b hb h4)), fun h6 => hbc' (sub_right_injective h6).symm, by abel⟩
      · subst h; exact ⟨r, memZ meme, 0, mem0, ne0 meme, (sub_zero r).symm⟩
      · subst h; exact ⟨0, mem0, e, memZ meme, (ne0 meme).symm, (zero_sub e).symm⟩
      · exact case1 r h
      · obtain ⟨x, hx, y, hy, hxy, h3⟩ := case1 _ h
        exact ⟨y, hy, x, hx, hxy.symm, by rw [← neg_sub x y, ← h3, neg_neg]⟩
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
      · exact absurd rfl hxy
      · rw [zero_sub]; exact H.neg (hZΦ y hy)
      · rw [sub_zero]; exact hZΦ x hx
      · exact H.sub (hZΦ x hx) (hZΦ y hy) (hZ1 x hx y hy hxy)
  · rw [Finset.card_insert_of_notMem h0Z]
    have : 1 ≤ (insert e Bp).card := Finset.card_pos.2 ⟨e, meme⟩
    omega
end equi

/-! the case with a root in `P` -/
section frame
/-- alternative (2) of the lemma, with `k` for the Coxeter number -/
def Alt2 (Φ : Set E) (k : ℕ) : Prop := ∃ f : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
  (∀ r, r ∈ Φ ↔ ∃ i j, i ≠ j ∧ (r = f i + f j ∨ r = f i - f j ∨ r = -f i + f j ∨ r = -f i - f j)) ∧ (k : ℤ) = 2 * ((Module.finrank ℝ E : ℤ) - 1)

/-- a finite symmetric set of unit vectors with the products `0`, `±1` is an orthonormal basis with both signs -/
theorem signed_basis {Y : Set E} (hf : Y.Finite) (hsp : Submodule.span ℝ Y = ⊤) (h1 : ∀ y ∈ Y, ⟪y, y⟫ = 1) (hneg : ∀ y ∈ Y, -y ∈ Y)
    (h2 : ∀ y ∈ Y, ∀ z ∈ Y, ⟪y, z⟫ = 0 ∨ y = z ∨ y = -z) :
    ∃ f : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, ∀ y, y ∈ Y ↔ ∃ i, y = f i ∨ y = -f i := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (hf.toFinset.powerset.filter fun T => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ⟪x, y⟫ = 0) Finset.card
    ⟨∅, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  have hTY : ∀ x ∈ T, x ∈ Y := fun x hx => (Set.Finite.mem_toFinset hf).1 (hT.1 hx)
  have hon : Orthonormal ℝ (fun x : T => (x : E)) := by
    refine ⟨fun x => ?_, fun x y hxy => hT.2 _ x.2 _ y.2 fun h => hxy (Subtype.ext h)⟩
    have h3 := h1 _ (hTY _ x.2)
    rw [real_inner_self_eq_norm_sq] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  have hall : ∀ y ∈ Y, y ∈ T ∨ -y ∈ T := by
    intro y hy
    by_contra hc
    rw [not_or] at hc
    have h3 : ∀ x ∈ T, ⟪x, y⟫ = 0 := by
      intro x hx
      rcases h2 x (hTY x hx) y hy with h | h | h
      · exact h
      · exact absurd (h ▸ hx) hc.1
      · exact absurd (h ▸ hx) hc.2
    have h4 := hmax (insert y T) (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset ((Set.Finite.mem_toFinset hf).2 hy) hT.1, fun x hx z hz hxz => ?_⟩
      rcases Finset.mem_insert.1 hx with hx' | hx' <;> rcases Finset.mem_insert.1 hz with hz' | hz'
      · exact absurd (hx'.trans hz'.symm) hxz
      · rw [hx', real_inner_comm]; exact h3 z hz'
      · rw [hz']; exact h3 x hx'
      · exact hT.2 x hx' z hz' hxz)
    rw [Finset.card_insert_of_notMem hc.1] at h4; omega
  have hesp : ⊤ ≤ Submodule.span ℝ (Set.range fun x : T => (x : E)) := by
    rw [← hsp, Submodule.span_le]
    intro y hy
    rcases hall y hy with h | h
    · exact Submodule.subset_span ⟨⟨y, h⟩, rfl⟩
    · have h6 : -y ∈ Submodule.span ℝ (Set.range fun x : T => (x : E)) := Submodule.subset_span ⟨⟨-y, h⟩, rfl⟩
      have := Submodule.neg_mem _ h6; rwa [neg_neg] at this
  let f₀ := OrthonormalBasis.mk hon hesp
  have hf₀ : ∀ v : T, f₀ v = (v : E) := fun v => by simp [f₀]
  let φ : T ≃ Fin (Module.finrank ℝ E) := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis f₀.toBasis).symm
  refine ⟨f₀.reindex φ, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · simp only [OrthonormalBasis.reindex_apply, hf₀]
    rcases hall y hy with h | h
    · exact ⟨φ ⟨y, h⟩, Or.inl (by rw [Equiv.symm_apply_apply])⟩
    · exact ⟨φ ⟨-y, h⟩, Or.inr (by rw [Equiv.symm_apply_apply, neg_neg])⟩
  · simp only [OrthonormalBasis.reindex_apply, hf₀]
    rintro ⟨i, rfl | rfl⟩
    · exact hTY _ (φ.symm i).2
    · exact hneg _ (hTY _ (φ.symm i).2)

/-- the number of the roots `±f_i ± f_j` -/
theorem count (H : IRS Φ) {k : ℕ} (hk : Φ.ncard = Module.finrank ℝ E * k) (f : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (hΦ : ∀ r, r ∈ Φ ↔ ∃ i j, i ≠ j ∧ (r = f i + f j ∨ r = f i - f j ∨ r = -f i + f j ∨ r = -f i - f j)) :
    (k : ℤ) = 2 * ((Module.finrank ℝ E : ℤ) - 1) := by
  classical
  have := H.irr.1
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hn⟩
  have ff : ∀ i j, ⟪f i, f j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite.1 f.orthonormal
  have h1 := second H hk (f i₀)
  have h2 := congrArg (fun x => ⟪x, f i₀⟫) h1
  simp only [sum_inner, real_inner_smul_left, ff, if_true, mul_one] at h2
  -- the roots with the product 1
  let N := H.rs.finite.toFinset.filter fun b => ⟪b, f i₀⟫ = 1
  let g : Fin (Module.finrank ℝ E) × Bool → E := fun p => f i₀ + (if p.2 then (1 : ℝ) else -1) • f p.1
  have hN : N = ((Finset.univ.erase i₀) ×ˢ (Finset.univ : Finset Bool)).image g := by
    ext b
    simp only [N, Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, hΦ]
    constructor
    · rintro ⟨⟨i, j, hij, hb⟩, hb1⟩
      have hor : i = i₀ ∨ j = i₀ := by
        by_contra hc
        rw [not_or] at hc
        rcases hb with rfl | rfl | rfl | rfl <;> simp [inner_add_left, inner_sub_left, inner_neg_left, ff, hc.1, hc.2] at hb1
      rcases hor with rfl | rfl
      · rcases hb with rfl | rfl | rfl | rfl
        · exact ⟨(j, true), hij.symm, by simp [g]⟩
        · exact ⟨(j, false), hij.symm, by simp [g, sub_eq_add_neg]⟩
        · simp [inner_add_left, inner_neg_left, ff, hij.symm] at hb1; norm_num at hb1
        · simp [inner_sub_left, inner_neg_left, ff, hij.symm] at hb1; norm_num at hb1
      · rcases hb with rfl | rfl | rfl | rfl
        · exact ⟨(i, true), hij, by simp [g, add_comm]⟩
        · simp [inner_sub_left, ff, hij] at hb1; norm_num at hb1
        · exact ⟨(i, false), hij, by simp [g, add_comm]⟩
        · simp [inner_sub_left, inner_neg_left, ff, hij] at hb1; norm_num at hb1
    · rintro ⟨⟨j, s⟩, hj, rfl⟩
      have hj' : j ≠ i₀ := hj
      refine ⟨⟨i₀, j, hj'.symm, ?_⟩, ?_⟩
      · cases s
        · right; left; simp [g, sub_eq_add_neg]
        · left; simp [g]
      · cases s <;> simp [g, inner_add_left, inner_neg_left, ff, hj']
  have hcard : N.card = 2 * (Module.finrank ℝ E - 1) := by
    rw [hN, Finset.card_image_of_injOn, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, mul_comm]
    rintro ⟨j, s⟩ hj ⟨j', s'⟩ hj' h
    have h3 := congrArg (fun x => ⟪x, f j⟫) (add_left_cancel h)
    simp only [real_inner_smul_left, ff, if_true, mul_one] at h3
    by_cases hjj : j' = j
    · subst hjj
      simp only [if_true, mul_one] at h3
      cases s <;> cases s' <;> simp at h3 ⊢ <;> norm_num at h3
    · rw [if_neg hjj, mul_zero] at h3
      cases s <;> simp at h3
  have h4 : ∑ b ∈ H.rs.finite.toFinset, ⟪b, f i₀⟫ * ⟪b, f i₀⟫ = ∑ b ∈ H.rs.finite.toFinset, ((if ⟪b, f i₀⟫ = 1 then (1:ℝ) else 0) + if ⟪-b, f i₀⟫ = 1 then (1:ℝ) else 0) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Set.Finite.mem_toFinset, hΦ] at hb
    obtain ⟨i, j, hij, hb⟩ := hb
    by_cases hi : i = i₀
    · subst hi
      rcases hb with rfl | rfl | rfl | rfl <;> simp [inner_add_left, inner_sub_left, inner_neg_left, ff, hij.symm] <;> norm_num
    · by_cases hj : j = i₀
      · subst hj
        rcases hb with rfl | rfl | rfl | rfl <;> simp [inner_add_left, inner_sub_left, inner_neg_left, ff, hij] <;> norm_num
      · rcases hb with rfl | rfl | rfl | rfl <;> simp [inner_add_left, inner_sub_left, inner_neg_left, ff, hi, hj]
  have h5 : ∑ b ∈ H.rs.finite.toFinset, (if ⟪-b, f i₀⟫ = 1 then (1:ℝ) else 0) = ∑ b ∈ H.rs.finite.toFinset, (if ⟪b, f i₀⟫ = 1 then (1:ℝ) else 0) := by
    refine Finset.sum_nbij' (fun b => -b) (fun b => -b) (fun b hb => ?_) (fun b hb => ?_) (fun b _ => neg_neg b) (fun b _ => neg_neg b) fun b _ => rfl
    · rw [Set.Finite.mem_toFinset] at hb ⊢; exact H.neg hb
    · rw [Set.Finite.mem_toFinset] at hb ⊢; exact H.neg hb
  rw [h4, Finset.sum_add_distrib, h5, Finset.sum_boole] at h2
  change ((N.card : ℝ) + N.card = _) at h2
  rw [hcard] at h2
  have h6 : (2 * (Module.finrank ℝ E - 1) + 2 * (Module.finrank ℝ E - 1) : ℕ) = 2 * k := by exact_mod_cast h2
  omega

/-- a root in `P` -/
theorem with_root (H : IRS Φ) {k : ℕ} (hk : Φ.ncard = Module.finrank ℝ E * k) {e : E} (he : e ∈ Φ) (hsp : Submodule.span ℝ (BB Φ e) = ⊤) {p : E} (hr : (2 : ℝ) • p ∈ Φ)
    (hep : ⟪e, p⟫ = 0) (h1 : ∀ b ∈ BB Φ e, ⟪p, b⟫ = ⟪p, p⟫ ∨ ⟪p, b⟫ = -⟪p, p⟫) (h2 : ∀ r ∈ Φ, ⟪e, r⟫ = 0 → ⟪p, r⟫ = 0 ∨ r = (2 : ℝ) • p ∨ r = -((2 : ℝ) • p)) : Alt2 Φ k := by
  have hee := H.two he
  have hpe : ⟪p, e⟫ = 0 := by rw [real_inner_comm]; exact hep
  have hpp : ⟪p, p⟫ = 1 / 2 := by
    have := H.two hr; rw [real_inner_smul_left, real_inner_smul_right] at this; linarith
  obtain ⟨f, hf⟩ : ∃ f : E, f = (2⁻¹ : ℝ) • e + p := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : E, f' = (2⁻¹ : ℝ) • e - p := ⟨_, rfl⟩
  have e1 : f + f' = e := by rw [hf, hf', add_add_sub_cancel, ← add_smul]; norm_num
  have e2 : f - f' = (2 : ℝ) • p := by rw [hf, hf', two_smul]; abel
  have ff : ⟪f, f⟫ = 1 := by simp only [hf, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hee, hpp, hep, hpe]; norm_num
  have ff' : ⟪f, f'⟫ = 0 := by simp only [hf, hf', inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hee, hpp, hep, hpe]; norm_num
  have f'f' : ⟪f', f'⟫ = 1 := by simp only [hf', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hee, hpp, hep, hpe]; norm_num
  -- `B₊`
  let Bp : Set E := {b | b ∈ BB Φ e ∧ ⟪p, b⟫ = 1 / 2}
  have hfB : ∀ b ∈ Bp, ⟪f, b⟫ = 1 ∧ ⟪f', b⟫ = 0 := by
    intro b hb
    simp only [hf, hf', inner_add_left, inner_sub_left, real_inner_smul_left, hb.1.2, hb.2]; norm_num
  have hBsign : ∀ b ∈ BB Φ e, b ∈ Bp ∨ e - b ∈ Bp := by
    intro b hb
    rcases h1 b hb with h | h
    · exact Or.inl ⟨hb, by rw [h, hpp]⟩
    · exact Or.inr ⟨H.compl he hb, by rw [inner_sub_right, hpe, h, hpp]; norm_num⟩
  -- the reflection in the root `2p`
  have hBneg : ∀ b ∈ Bp, (2 : ℝ) • f - b ∈ Bp := by
    intro b hb
    have h3 := H.perm hr (by rw [real_inner_smul_right, hep, mul_zero]) (H.compl he hb.1)
    have h4 : refl ((2 : ℝ) • p) (e - b) = (2 : ℝ) • f - b := by
      rw [H.rf hr, real_inner_smul_left, inner_sub_right, hpe, hb.2, hf]; module
    rw [h4] at h3
    exact ⟨h3, by rw [inner_sub_right, hb.2, real_inner_smul_right, hf, inner_add_right, real_inner_smul_right, hpe, hpp]; norm_num⟩
  let Y : Set E := {y | y = f ∨ y = -f ∨ y = f' ∨ y = -f' ∨ y + f ∈ Bp}
  have C : ∀ P : E → Prop, P f → P (-f) → P f' → P (-f') → (∀ y, y + f ∈ Bp → P y) → ∀ y ∈ Y, P y := by
    intro P p1 p2 p3 p4 p5 y hy
    rcases hy with h | h | h | h | h
    · rw [h]; exact p1
    · rw [h]; exact p2
    · rw [h]; exact p3
    · rw [h]; exact p4
    · exact p5 y h
  have hYneg : ∀ y ∈ Y, -y ∈ Y := by
    rintro y (rfl | rfl | rfl | rfl | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg _)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl (neg_neg _)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      have := hBneg _ h
      rwa [show (2 : ℝ) • f - (y + f) = -y + f by rw [two_smul]; abel] at this
  have hYf : ∀ y, y + f ∈ Bp → ⟪f, y⟫ = 0 ∧ ⟪f', y⟫ = 0 ∧ ⟪y, y⟫ = 1 := by
    intro y hy
    have h3 := hfB _ hy
    rw [inner_add_right, inner_add_right, ff, real_inner_comm f f', ff'] at h3
    have h4 := H.two hy.1.1
    simp only [inner_add_left, inner_add_right, real_inner_comm f y, ff] at h4
    exact ⟨by linarith, by linarith, by linarith⟩
  have hYY : ∀ y z, y + f ∈ Bp → z + f ∈ Bp → ⟪y, z⟫ = 0 ∨ y = z ∨ y = -z := by
    intro y z hy hz
    have h3 := hYf y hy; have h4 := hYf z hz
    have h5 : ⟪y + f, z + f⟫ = ⟪y, z⟫ + 1 := by
      simp only [inner_add_left, inner_add_right, real_inner_comm f y, ff, h3.1, h4.1]; ring
    rcases H.five hy.1.1 hz.1.1 with h | h | h | h | h
    · right; right
      have : y + z = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        simp only [inner_add_left, inner_add_right, real_inner_comm y z, h3.2.2, h4.2.2]; linarith
      exact eq_neg_of_add_eq_zero_left this
    · left; linarith
    · exfalso
      have h6 : ⟪y + z, y + z⟫ = -2 := by
        simp only [inner_add_left, inner_add_right, real_inner_comm y z, h3.2.2, h4.2.2]; linarith
      have := real_inner_self_nonneg (x := y + z); linarith
    · right; left; exact add_right_cancel h
    · exfalso
      have h6 := hz.1.2
      have h7 := hy.1.2
      rw [h, inner_neg_right, h6] at h7; norm_num at h7
  have f0 : ∀ y, y + f ∈ Bp → ⟪y, f⟫ = 0 ∧ ⟪y, f'⟫ = 0 := fun y hy => ⟨by rw [real_inner_comm]; exact (hYf y hy).1, by rw [real_inner_comm]; exact (hYf y hy).2.1⟩
  have f'f : ⟪f', f⟫ = 0 := by rw [real_inner_comm]; exact ff'
  have hYfin : Y.Finite := by
    have h3 : Y ⊆ {f, -f, f', -f'} ∪ (fun b => b - f) '' Φ := by
      rintro y (h | h | h | h | h)
      · left; simp [h]
      · left; simp [h]
      · left; simp [h]
      · left; simp [h]
      · right; exact ⟨y + f, h.1.1, add_sub_cancel_right y f⟩
    exact ((Set.toFinite _).union (H.rs.finite.image _)).subset h3
  have mf : f ∈ Y := Or.inl rfl
  have mf' : f' ∈ Y := Or.inr (Or.inr (Or.inl rfl))
  have mB : ∀ b ∈ Bp, b - f ∈ Y := fun b hb => Or.inr (Or.inr (Or.inr (Or.inr (by rwa [sub_add_cancel]))))
  -- the roots are the sums of two perpendicular vectors of `Y`
  have key1 : ∀ x ∈ BB Φ e, ∃ y ∈ Y, ∃ z ∈ Y, ⟪y, z⟫ = 0 ∧ x = y + z := by
    intro x hx
    rcases hBsign x hx with h | h
    · exact ⟨f, mf, x - f, mB x h, by rw [inner_sub_right, (hfB x h).1, ff, sub_self], by abel⟩
    · refine ⟨f', mf', -(e - x - f), hYneg _ (mB _ h), by rw [inner_neg_right, inner_sub_right, (hfB _ h).2, f'f]; norm_num, ?_⟩
      rw [← e1]; abel
  have key2 : ∀ x ∈ Φ, ∃ y ∈ Y, ∃ z ∈ Y, ⟪y, z⟫ = 0 ∧ x = y + z := by
    intro x hx
    rcases H.cases he hx with h | h | h | h | h
    · have diff : ∀ b ∈ Bp, ∀ c ∈ Bp, ⟪b, c⟫ = 1 → ∃ y ∈ Y, ∃ z ∈ Y, ⟪y, z⟫ = 0 ∧ b - c = y + z := by
        intro b hb c hc hbc
        refine ⟨b - f, mB b hb, -(c - f), hYneg _ (mB c hc), ?_, by abel⟩
        rw [inner_neg_right, inner_sub_left, inner_sub_right, inner_sub_right, hbc, (hfB c hc).1, ff, real_inner_comm f b, (hfB b hb).1]; norm_num
      rcases h2 x hx h with h3 | h3 | h3
      · obtain ⟨b, hb, c, hc, hbc, rfl⟩ := H.perp he hsp hx h
        rw [inner_sub_right] at h3
        rcases hBsign b hb with h4 | h4 <;> rcases hBsign c hc with h5 | h5
        · exact diff b h4 c h5 hbc
        · exfalso; have h6 := h5.2; rw [inner_sub_right, hpe] at h6; have := h4.2; linarith
        · exfalso; have h6 := h4.2; rw [inner_sub_right, hpe] at h6; have := h5.2; linarith
        · have := diff _ h5 _ h4 (by rw [inner_sub_left, inner_sub_right, inner_sub_right, hee, hb.2, real_inner_comm e c, hc.2, real_inner_comm b c, hbc]; norm_num)
          rwa [show e - c - (e - b) = b - c by abel] at this
      · exact ⟨f, mf, -f', hYneg _ mf', by rw [inner_neg_right, ff', neg_zero], by rw [h3, ← e2]; abel⟩
      · exact ⟨f', mf', -f, hYneg _ mf, by rw [inner_neg_right, f'f, neg_zero], by rw [h3, ← e2]; abel⟩
    · exact ⟨f, mf, f', mf', ff', by rw [h, e1]⟩
    · exact ⟨-f, hYneg _ mf, -f', hYneg _ mf', by rw [inner_neg_left, inner_neg_right, ff']; norm_num, by rw [h, ← e1]; abel⟩
    · exact key1 x h
    · obtain ⟨y, hy, z, hz, hyz, h3⟩ := key1 _ h
      exact ⟨-y, hYneg y hy, -z, hYneg z hz, by rw [inner_neg_left, inner_neg_right, hyz]; norm_num, by rw [← neg_neg x, h3]; abel⟩
  have key3 : ∀ y ∈ Y, ∀ z ∈ Y, ⟪y, z⟫ = 0 → y + z ∈ Φ := by
    have a1 : f + f' ∈ Φ := e1 ▸ he
    have a2 : f - f' ∈ Φ := e2 ▸ hr
    have a3 : ∀ y, y + f ∈ Bp → y + f ∈ Φ := fun y hy => hy.1.1
    have a4 : ∀ y, y + f ∈ Bp → y + f' ∈ Φ := fun y hy => by
      have h3 : ⟪y + f, f - f'⟫ = 1 := by rw [inner_add_left, inner_sub_right, inner_sub_right, (f0 y hy).1, (f0 y hy).2, ff, ff']; norm_num
      have := H.sub hy.1.1 a2 h3
      rwa [show y + f - (f - f') = y + f' by abel] at this
    have a5 : ∀ y, y + f ∈ Bp → -y + f ∈ Bp := fun y hy => by
      have := hBneg _ hy
      rwa [show (2 : ℝ) • f - (y + f) = -y + f by rw [two_smul]; abel] at this
    have sf : ¬ ⟪f, f⟫ = 0 := by rw [ff]; norm_num
    have sf' : ¬ ⟪f', f'⟫ = 0 := by rw [f'f']; norm_num
    refine C _ ?_ ?_ ?_ ?_ (fun y hy => ?_) <;> refine C _ ?_ ?_ ?_ ?_ (fun z hz => ?_) <;> beta_reduce <;> intro hyz
    · exact absurd hyz sf
    · rw [inner_neg_right, neg_eq_zero] at hyz; exact absurd hyz sf
    · exact a1
    · rw [← sub_eq_add_neg]; exact a2
    · rw [add_comm]; exact a3 z hz
    · rw [inner_neg_left, neg_eq_zero] at hyz; exact absurd hyz sf
    · rw [inner_neg_left, inner_neg_right, neg_neg] at hyz; exact absurd hyz sf
    · have := H.neg a2; rwa [show -(f - f') = -f + f' by abel] at this
    · have := H.neg a1; rwa [show -(f + f') = -f + -f' by abel] at this
    · have := H.neg (a3 _ (a5 z hz)); rwa [show -(-z + f) = -f + z by abel] at this
    · rw [add_comm]; exact a1
    · have := H.neg a2; rwa [show -(f - f') = f' + -f by abel] at this
    · exact absurd hyz sf'
    · rw [inner_neg_right, neg_eq_zero] at hyz; exact absurd hyz sf'
    · rw [add_comm]; exact a4 z hz
    · rwa [show -f' + f = f - f' by abel]
    · have := H.neg a1; rwa [show -(f + f') = -f' + -f by abel] at this
    · rw [inner_neg_left, neg_eq_zero] at hyz; exact absurd hyz sf'
    · rw [inner_neg_left, inner_neg_right, neg_neg] at hyz; exact absurd hyz sf'
    · have := H.neg (a4 _ (a5 z hz)); rwa [show -(-z + f') = -f' + z by abel] at this
    · exact a3 y hy
    · have := H.neg (a3 _ (a5 y hy)); rwa [show -(-y + f) = y + -f by abel] at this
    · exact a4 y hy
    · have := H.neg (a4 _ (a5 y hy)); rwa [show -(-y + f') = y + -f' by abel] at this
    · have h3 : ⟪y + f, -z + f⟫ = 1 := by
        rw [inner_add_left, inner_add_right, inner_add_right, inner_neg_right, inner_neg_right, hyz, (f0 y hy).1, (hYf z hz).1, ff]; norm_num
      have := H.sub hy.1.1 (a5 z hz).1.1 h3
      rwa [show y + f - (-z + f) = y + z by abel] at this
  have hYsp : Submodule.span ℝ Y = ⊤ := by
    rw [← top_le_iff, ← hsp, Submodule.span_le]
    intro x hx
    obtain ⟨y, hy, z, hz, -, rfl⟩ := key1 x hx
    exact Submodule.add_mem _ (Submodule.subset_span hy) (Submodule.subset_span hz)
  obtain ⟨F, hF⟩ := signed_basis hYfin hYsp (by
      refine C _ ?_ ?_ ?_ ?_ (fun y hy => ?_) <;> beta_reduce
      · exact ff
      · rw [inner_neg_left, inner_neg_right, neg_neg, ff]
      · exact f'f'
      · rw [inner_neg_left, inner_neg_right, neg_neg, f'f']
      · exact (hYf y hy).2.2) hYneg (by
      refine C _ ?_ ?_ ?_ ?_ (fun y hy => ?_) <;> refine C _ ?_ ?_ ?_ ?_ (fun z hz => ?_) <;> beta_reduce <;>
        first
        | exact hYY _ _ hy hz
        | (left; simp [inner_neg_left, inner_neg_right, f0 _ hy]; done)
        | (left; simp [inner_neg_left, inner_neg_right, hYf _ hz]; done)
        | (left; simp [inner_neg_left, inner_neg_right, ff', f'f]; done)
        | (right; simp; done))
  have FF : ∀ i j, ⟪F i, F j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite.1 F.orthonormal
  have hΦ : ∀ r, r ∈ Φ ↔ ∃ i j, i ≠ j ∧ (r = F i + F j ∨ r = F i - F j ∨ r = -F i + F j ∨ r = -F i - F j) := by
    intro r
    constructor
    · intro hr
      obtain ⟨y, hy, z, hz, hyz, rfl⟩ := key2 r hr
      obtain ⟨i, hi⟩ := (hF y).1 hy
      obtain ⟨j, hj⟩ := (hF z).1 hz
      refine ⟨i, j, ?_, ?_⟩
      · rintro rfl
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [inner_neg_left, inner_neg_right, FF] at hyz
      · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (sub_eq_add_neg _ _).symm)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (sub_eq_add_neg _ _).symm))
    · rintro ⟨i, j, hij, h⟩
      have m1 : ∀ i, F i ∈ Y := fun i => (hF _).2 ⟨i, Or.inl rfl⟩
      have m2 : ∀ i, -F i ∈ Y := fun i => (hF _).2 ⟨i, Or.inr rfl⟩
      rcases h with rfl | rfl | rfl | rfl
      · exact key3 _ (m1 i) _ (m1 j) (by rw [FF, if_neg hij])
      · rw [sub_eq_add_neg]; exact key3 _ (m1 i) _ (m2 j) (by rw [inner_neg_right, FF, if_neg hij, neg_zero])
      · exact key3 _ (m2 i) _ (m1 j) (by rw [inner_neg_left, FF, if_neg hij, neg_zero])
      · rw [sub_eq_add_neg]; exact key3 _ (m2 i) _ (m2 j) (by rw [inner_neg_left, inner_neg_right, FF, if_neg hij]; norm_num)
  exact ⟨F, hΦ, count H hk F hΦ⟩
end frame

omit [FiniteDimensional ℝ E] in
theorem nonempty_of (hI : Irred (reflGroup Φ)) (hn : 2 ≤ Module.finrank ℝ E) : Φ.Nonempty := by
  have := hI.1
  by_contra hc
  rw [Set.not_nonempty_iff_eq_empty] at hc
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h1 := hI.2 (ℝ ∙ x) (fun g hg y hy => by
    have : g = 1 := by
      rw [hc, reflGroup, Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hg; exact hg
    rw [this]; exact hy)
  rcases h1 with h1 | h1
  · exact hx (Submodule.span_singleton_eq_bot.1 h1)
  · have h2 := finrank_span_singleton (K := ℝ) hx
    rw [h1, finrank_top] at h2; omega

/-- the trichotomy for a root system with integral products -/
theorem equilateral (H : IRS Φ) {k : ℕ} (hk : Φ.ncard = Module.finrank ℝ E * k) (hn : 2 ≤ Module.finrank ℝ E) :
    Alt1 Φ ∨ Alt2 Φ k ∨ (10 - Module.finrank ℝ E : ℝ) * k = 6 * (Module.finrank ℝ E + 2) := by
  obtain ⟨e, he⟩ := nonempty_of H.irr hn
  have he0 := ne_zero_of_mem H.rs he
  have hperp : ∃ x : E, x ≠ 0 ∧ ⟪e, x⟫ = 0 := by
    by_contra hc
    push Not at hc
    have h1 : (ℝ ∙ e) = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact hc x hx0 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hx)
    have h2 := finrank_span_singleton (K := ℝ) he0
    rw [h1, finrank_top] at h2; omega
  obtain ⟨hsp, hB⟩ := H.span_BB he hperp
  rcases split H he hsp hB hperp with ⟨κ, hκ⟩ | ⟨p, hp0, hep, h1, h2⟩
  · exact Or.inr (Or.inr (scalar_case H hk he hB hκ))
  · have hpp : 0 < ⟪p, p⟫ := real_inner_self_pos.2 hp0
    have h3 : ∀ r ∈ Φ, ⟪e, r⟫ = 0 → ⟪p, r⟫ = 0 ∨ r = (2 : ℝ) • p ∨ r = -((2 : ℝ) • p) := by
      intro r hr h0
      rcases h2 r hr h0 with h | ⟨t, ht⟩
      · exact Or.inl h
      · obtain ⟨b, hb, c, hc, -, hrb⟩ := H.perp he hsp hr h0
        have h4 : ⟪p, r⟫ = t * ⟪p, p⟫ := by rw [ht, real_inner_smul_right]
        have h5 : ⟪p, r⟫ = ⟪p, b⟫ - ⟪p, c⟫ := by rw [hrb, inner_sub_right]
        rcases h1 b hb with h6 | h6 <;> rcases h1 c hc with h7 | h7
        · left; rw [h5, h6, h7, sub_self]
        · right; left
          have : t = 2 := mul_right_cancel₀ hpp.ne' (by linarith)
          rw [ht, this]
        · right; right
          have : t = -2 := mul_right_cancel₀ hpp.ne' (by linarith)
          rw [ht, this, neg_smul]
        · left; rw [h5, h6, h7, sub_self]
    by_cases h4 : (2 : ℝ) • p ∈ Φ
    · exact Or.inr (Or.inl (with_root H hk he hsp h4 hep h1 h3))
    · refine Or.inl (no_root H he hsp hB hp0 hep h1 fun r hr h0 => ?_)
      rcases h3 r hr h0 with h | h | h
      · exact h
      · exact absurd (h ▸ hr) h4
      · exact absurd (by have := H.neg hr; rwa [h, neg_neg] at this) h4

section final
/-- products of roots are integers when the orders of the products of two simple reflections are at most 3 -/
theorem integral [Nonempty ι] {a : ι → E} (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ))
    (h3 : ∀ i j, orderOf (refl (a i) * refl (a j)) ≤ 3) : IRS Φ := by
  have hsp := THMRED.span_top h hs hI
  have hg : ∀ i j, ∃ k : ℤ, ⟪a i, a j⟫ = k := by
    intro i j
    by_cases hij : i = j
    · exact ⟨2, by rw [hij, h.norm _ (hs.mem j)]; norm_num⟩
    · rcases (MilnorFibres.Diagrams.weight_order h hs hsp hij).1 (h3 i j) with h4 | h4
      · exact ⟨0, by rw [h4]; norm_num⟩
      · exact ⟨-1, by rw [h4]; norm_num⟩
  let Λ := AddSubgroup.closure (Set.range a)
  have e1 : ∀ i, ∀ v ∈ Λ, ∃ k : ℤ, ⟪a i, v⟫ = k := by
    intro i v hv
    induction hv using AddSubgroup.closure_induction with
    | mem v hv => obtain ⟨j, rfl⟩ := hv; exact hg i j
    | zero => exact ⟨0, by simp⟩
    | add v v' _ _ h3 h4 => obtain ⟨k, hk⟩ := h3; obtain ⟨k', hk'⟩ := h4; exact ⟨k + k', by rw [inner_add_right, hk, hk']; push_cast; ring⟩
    | neg v _ h3 => obtain ⟨k, hk⟩ := h3; exact ⟨-k, by rw [inner_neg_right, hk]; push_cast; ring⟩
  have e2 : ∀ u ∈ Λ, ∀ v ∈ Λ, ∃ k : ℤ, ⟪u, v⟫ = k := by
    intro u hu v hv
    induction hu using AddSubgroup.closure_induction with
    | mem u hu => obtain ⟨j, rfl⟩ := hu; exact e1 j v hv
    | zero => exact ⟨0, by simp⟩
    | add v v' _ _ h3 h4 => obtain ⟨k, hk⟩ := h3; obtain ⟨k', hk'⟩ := h4; exact ⟨k + k', by rw [inner_add_left, hk, hk']; push_cast; ring⟩
    | neg v _ h3 => obtain ⟨k, hk⟩ := h3; exact ⟨-k, by rw [inner_neg_left, hk]; push_cast; ring⟩
  have e3 : ∀ i, a i ∈ Λ := fun i => AddSubgroup.subset_closure (Set.mem_range_self i)
  have e4 : ∀ b ∈ Φ, b ∈ Λ := by
    intro b hb
    obtain ⟨g, hg, i, rfl⟩ := exists_simple h hs hb
    obtain ⟨l, rfl⟩ := exists_word hg
    clear hg hb
    induction l with
    | nil => simpa [coxElt] using e3 i
    | cons x l ih =>
      rw [coxElt_cons]
      change refl (a x) (coxElt a l (a i)) ∈ Λ
      obtain ⟨k, hk⟩ := e1 x _ ih
      rw [refl_apply2 (h.norm _ (hs.mem x)), hk, Int.cast_smul_eq_zsmul ℝ]
      exact sub_mem ih (AddSubgroup.zsmul_mem _ (e3 x) k)
  exact ⟨h, fun b hb c hc => e2 b (e4 b hb) c (e4 c hc), hI⟩

variable {W : Type} [Group W] [Finite W] {M : CoxeterMatrix ι}

omit [FiniteDimensional ℝ E] in
theorem irreducible_of [Nonempty ι] {a : ι → E} (hG : IsGram M a) (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ)) : F16.IsIrreducible M := by
  refine ⟨inferInstance, ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 := connected_of_irred h hs hI (s := {j | (F16.coxeterGraph M).Reachable i₀ j}) (fun i hi j hj => by
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [hG, (F73.RootApi.form_simpleRoot_eq_zero_iff (M := M) i j hij).2, mul_zero]
    by_contra hc
    exact hj (SimpleGraph.Reachable.trans hi (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl hc⟩))))
  have h2 : ∀ j, (F16.coxeterGraph M).Reachable i₀ j := by
    rcases h1 with h1 | h1
    · exact absurd (show i₀ ∈ {j | (F16.coxeterGraph M).Reachable i₀ j} from SimpleGraph.Reachable.refl _) (by rw [h1]; exact fun h => h)
    · intro j; have : j ∈ {j | (F16.coxeterGraph M).Reachable i₀ j} := by rw [h1]; trivial
      exact this
  haveI : Nonempty ι := ⟨i₀⟩
  exact ⟨fun i j => (h2 i).symm.trans (h2 j)⟩

/-- `|R| = n h` -/
theorem card_roots [Nonempty ι] (cs : CoxeterSystem M W) {a : ι → E} (hG : IsGram M a) (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ))
    {k : ℕ} (hk : IsCoxeterNumber a k) : Φ.ncard = Module.finrank ℝ E * k := by
  have hsp := THMRED.span_top h hs hI
  have hcard : Module.finrank ℝ E = Fintype.card ι := Module.finrank_eq_card_basis (Module.Basis.mk hs.indep hsp.ge)
  obtain ⟨χ⟩ := VIII10C.colouring cs
  obtain ⟨l, hl, hl2⟩ := order_ex hG h hs hsp χ
  have h1 := F26.coxnum cs (irreducible_of hG h hs hI) ⟨χ.colour, χ.comm⟩
  have h2 : Φ = (fun u : ι →₀ ℝ => Tr a ⇑u) '' F16.roots cs := by
    ext b
    constructor
    · intro hb; obtain ⟨u, hu, rfl⟩ := root_ex (cs := cs) hG h hs hb; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact root_mem (cs := cs) hG h hs hu
  rw [h2, Set.ncard_image_of_injective _ (f := fun u : ι →₀ ℝ => Tr a ⇑u) ((Tr_inj hs).comp DFunLike.coe_injective), hcard, ← hk l hl, hl2]
  exact h1

/-- Lemma 7.16 -/
theorem rootset (cs : CoxeterSystem M W) {a : ι → E} (hG : IsGram M a) (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ))
    (hn : 6 ≤ Module.finrank ℝ E) (h3 : ∀ i j, orderOf (refl (a i) * refl (a j)) ≤ 3) {k : ℕ} (hk : IsCoxeterNumber a k) :
    (∃ Y : Set E, Y.Finite ∧ Submodule.span ℝ Y = ⊤ ∧ (∀ g ∈ reflGroup Φ, ∀ y ∈ Y, g y ∈ Y) ∧ (∃ r : ℝ, ∀ y ∈ Y, ‖y‖ = r) ∧
      ∃ c : ℝ, ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ⟪y, y'⟫ = c) ∨
    (∃ f : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
      (∀ r, r ∈ Φ ↔ ∃ i j, i ≠ j ∧ (r = f i + f j ∨ r = f i - f j ∨ r = -f i + f j ∨ r = -f i - f j)) ∧ (k : ℤ) = 2 * ((Module.finrank ℝ E : ℤ) - 1)) ∨
    (10 - Module.finrank ℝ E : ℝ) * k = 6 * (Module.finrank ℝ E + 2) := by
  have : Nonempty ι := by
    obtain ⟨b, hb⟩ := nonempty_of hI (by omega)
    obtain ⟨-, -, i, -⟩ := exists_simple h hs hb
    exact ⟨i⟩
  exact equilateral (integral h hs hI h3) (card_roots cs hG h hs hI hk) (by omega)
end final

end MilnorFibres.RootSets
