/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.OrdWord
public import Library.MilnorSteps.OddPositive
public import Library.MilnorSteps.PeriodBounds

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Theorem 8.1, Lemma 8.6.

HAND PROOF

Theorem 8.1. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

For the type $D_n$ let $P_0(x)=P_{n,m}(\tau x)$ with $\tau$ from Lemma 8.6(1). As $h=2n-2$, the degree is $mh+2$.

Let $W=\mathfrak S_N$ be of type $A_{N-1}$, $x\in\Sig(W)$, $x\ne0$, and $1\le j\le N$. Let $n'=mN+2$, and let $y^{(j)}\in\C^{n'}$ be the vector whose coordinates are the $\sqrt{x_l-x_j}$, $1\le l\le N$, each of them $m$ times, and two zeros. With $t=p^2+x_j$ we have $dt=2p\,dp$ and
\begin{equation}
P_x(t)^{m/2}\,dt=2p\prod_l\bigl(p^2-(x_l-x_j)\bigr)^{m/2}dp=2\,\Bigl(p^{-2}\prod_{k=1}^{n'}(p^2-(y^{(j)}_k)^2)\Bigr)^{1/2}dp .
\end{equation}
The right side is $2g_{y^{(j)}}dp$ for $n'$ coordinates and level $1$. The zeros of $\phi_{y^{(j)}}$ go to the points $x_l$ under $p\mapsto t$. So by Lemma 8.6(2) and (8.1) there is $\tau\in\C^*$, independent of $x$ and $j$, with $\tau y^{(j)}\in\Pi_{n',1}$. By Proposition 8.11 $P_{n',1}(y)=T(y_1^2,\dots,y_{n'}^2)$ with a symmetric homogeneous polynomial $T$ of degree $n'=mN+2$. Let
\[
P_0(x)=\sum_{j=1}^NT\bigl(\tau^2(x_l-x_j)\ (1\le l\le N,\ m\text{ times each}),0,0\bigr).
\]
This is a symmetric form of degree $mN+2=mh+2$ in $x$. As $x\ne0$ and $\sum x_l=0$, all $y^{(j)}$ are nonzero. So $\Re P_0(x)=\sum_j\Re P_{n',1}(\tau y^{(j)})>0$.

We apply Proposition 8.12 and give the blocks and the numbers $d_i$. In each case the blocks have one colour, both colourings of $W$ are induced, and (8.9) is checked directly.

\emph{$B_n$, $n\geq3$, from $D_{n+1}$.} The blocks are $\{1\},\dots,\{n-1\},\{n,n+1\}$, where $n$ and $n+1$ are the two end nodes joined to $n-1$, and all $d_i=1$. The products $M_{JL}M_{LJ}$ are $1$ for neighbours $\{i\},\{i+1\}$ and $2$ for $\{n-1\},\{n,n+1\}$.

\emph{$I_2(k)$, $k\ge3$, from $A_{k-1}$.} The blocks are the odd and the even nodes, and $d_i=\sin(\pi i/k)$. From $d_{i-1}+d_{i+1}=2\cos(\pi/k)d_i$ with $d_0=d_k=0$ we get $M_{JL}=M_{LJ}=2\cos(\pi/k)$. For $k=3$ this is $A_2$ itself, and $B_2=I_2(4)$.

\emph{$H_3$ from $D_6$.} Let $D_6$ have the chain $1,2,3,4$ and the nodes $5$ and $6$ joined to $4$. Let $\theta=(1+\sqrt5)/2$, so $\theta^2=\theta+1$. The blocks are $\{1,5\}$, $\{2,4\}$, $\{3,6\}$, with
\[
d_1=d_2=1,\quad d_5=d_4=\theta,\quad d_3=\theta,\quad d_6=1 .
\]
The sums over the neighbours are, for the nodes $1$ and $5$: $d_2=1\cdot d_1$ and $d_4=1\cdot d_5$. For the nodes $2$ and $4$: $d_1=1\cdot d_2$ and $d_5=1\cdot d_4$ in the first block, $d_3=\theta d_2$ and $d_3+d_6=\theta+1=\theta d_4$ in the third block. For the nodes $3$ and $6$: $d_2+d_4=1+\theta=\theta d_3$ and $d_4=\theta d_6$. So the products are $1$ and $\theta^2=4\cos^2(\pi/5)$, and the diagram is that of $H_3$.

The Lean proof was not compared with this proof step by step.

Lemma 8.6. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

(1) \emph{Step 1.} Let $C=\{x_1>\dots>x_{n-1}>|x_n|\}$, with the simple roots $\alpha_i=e_i-e_{i+1}$, $i<n$, and $\alpha_n=e_{n-1}+e_n$. Let $C_+=C\cap\{x_n>0\}$. For $x\in C_+$ and $i<n$ let $F_i(x)=\int_{x_{i+1}}^{x_i}g_x\,dp$. On this interval exactly $i$ of the factors $p^2-x_k^2$ are negative, so $F_i(x)\in\pm\ii^{im}\R_{>0}$. By Lemma 8.3 $F_i$ is a flat function, it continues to $C$, and it vanishes on the wall $x_i=x_{i+1}$. So $F_i=\pm\ii^{im}r_ip_i$ with $r_i>0$, by Lemma 3.2. The nodes $1,\dots,n-1$ form a chain, and $n$ is joined to $n-2$ only. So the odd $i\le n-1$ have one colour and the even ones the other colour, and $n$ has the colour of $n-1$. Let $c=1$ if $1\in I_1$, and $c=\ii$ if $1\in I_0$. As $m$ is odd, $\ii^m=\pm\ii$, and so $F_i\in c\,\cS_\R$ for all $i\le n-1$.

\emph{Step 2.} For $x\in C_+$ let $J(x)$ be the integral of $g_x$ over the upper half circle from $-x_n$ to $x_n$. For $0<|p|<x_n$ the function $g_x$ is an odd Laurent series $\sum a_kp^k$ in $p$, up to its sign. So its primitive without the term of $a_{-1}$ is even, and $J=-\pi\ii a_{-1}$. By Lemma 8.3 $J$ is flat, since $2J$ is a loop integral. The change of the sign of $x_n$ is a symmetry $\sigma$ of the root system and of $C$. It exchanges the walls $n-1$ and $n$ and preserves the others. So $p_i\circ\sigma=p_i$ for $i\le n-2$, since $\sigma^2=1$, and $p_{n-1}\circ\sigma=\lambda p_n$, $\lambda>0$. From (8.2) below, $a_{-1}$ is $\ii^{nm}$ times a real polynomial that is odd in $x_n$. So $J=\nu(p_{n-1}-\lambda p_n)$, and as the $p_i$ are real on $C$, $\nu\in\ii^{nm+1}\R$. By Step 1 $F_{n-1}\in\ii^{(n-1)m}\R\,p_{n-1}$ is in $c\,\cS_\R$, and $\ii^{nm+1-(n-1)m}=\ii^{m+1}=\pm1$. The nodes $n-1$ and $n$ have one colour. So $J\in c\,\cS_\R$.

\emph{Step 3.} Let $x\in C_+$. The set $\C\setminus\{0\}$ retracts by deformation onto the graph with the vertices $\pm x_k$ and the edges $[x_{i+1},x_i]$, $[-x_i,-x_{i+1}]$ and the two half circles between $\pm x_n$, such that the complement of the graph stays in itself until the end. So the integral of $g_x$ over a path between two zeros without a zero in its interior is a sum of terms $\pm\int$ over edges. By $p\mapsto-p$ the edges give $\pm F_i$ and $\pm J$. So all integrals between zeros are integral linear combinations of $F_1,\dots,F_{n-1},J$.

\emph{Step 4.} Let $x\in\Sig(W)$. Choose a path $x(u)$, $0\le u\le1$, with $x(0)=x$ and $x(1)\in C_+$ such that $x(u)$ is regular with all $x_k(u)\ne0$ for $u>0$ and that starts with a straight segment. The set $T$ of these regular points is the complement of finitely many complex hyperplanes. For $x'\in T$ a path between zeros of $\phi_{x'}$ without zeros in its interior moves with $x'$ along paths in $T$ by isotopies that fix $0$, and its integral is then a flat function that is continued along the path. Near a point of $C_+$ this flat function is a fixed integral combination of $F_1,\dots,F_{n-1},J$, because the graph of Step 3 moves in the same way. A linear relation between flat functions persists under continuation. So for all $u>0$ the integral over a path that moves with $x(u)$ is a fixed integral combination of the continuations of $F_1,\dots,F_{n-1},J$, and these are in $c\,\cS_\R$.

Let $\delta$ be a path between zeros $z,z'$ of $\phi_x$ without zeros in its interior. We may assume that $\delta$ avoids $0$ in its interior. Indeed, if $0$ is neither a zero nor a pole of $\phi_x$, a small detour around $0$ does not change the integral. Let $u>0$ be small. The zeros of $\phi_{x(u)}$ near $z$ have the form $z+uv_k$ with different $v_k$. Let $\delta_u$ start at the one with the largest $|v_k|$, go radially away from $z$ to the circle of radius $\eps$ around $z$, and then along the circle to $\delta$, and similarly at $z'$. The paths $\delta_u$ move with $x(u)$, and by the estimates in the proof of Lemma 8.5 the limit points of $\int_{\delta_u}g_{x(u)}dp$ for $u\to0$ differ from $\int_\delta g_xdp$, up to sign, by at most $c'\eps$. For $u\to0$ these functions have limits in $c\R$, by the definition of $\Sig(W)$. So the integrals over $\delta_u$ have a limit in $c\R$. As $\eps$ is arbitrary, $\int_\delta g_x\,dp\in c\R$. Choose $\tau$ with $\tau^\kappa=c^{-1}$ and use (8.1).

(2) The same proof works with $C=\{x_1>\dots>x_N\}$ and $F_i=\int_{x_{i+1}}^{x_i}P_x^{m/2}dt$. On this interval $i$ factors are negative, the odd and the even $i$ have different colours, and $\C$ retracts onto $[x_N,x_1]$, so there is no $J$.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `PLZ1S.oddpos_sig` (Theorem 8.1). The types are given by their Gram matrices, with the nodes numbered in the standard way. `m = 1` is allowed. `Σ(W)` is the set of Definition 3.3, with limits on a sector.
  AI reader verdict: STRONGER than the printed statement 8.1: all printed types and all two-colourings, and also m = 1. Sigma is taken for each R with `IsRl`; that such an R exists is Lemma 3.2 (`real_form`) and is not a clause of this theorem. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
* `PLZ1S.per_sig` (Lemma 8.6). In `PLZ1S.per_sig` the constants `τ` and `c` are chosen before the point of `Σ(W)`. `m = 1` is allowed. `PLZ1.per` is the same for a larger set, with limits along a path in place of limits on a sector.
  AI reader verdict: WEAKER than the printed statement 8.6: part (1) is there in full, also for m = 1. Missing in part (2): that c depends only on the colouring; here c is chosen after m. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

namespace PLZ1S

open FOLDU SETCMP REDS THMRED

open F16 F18

open Z3Flat (Sig IsRl)

open scoped RealInnerProductSpace

open Module

section Col

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {a : B → E}

/-- nodes of one colour are orthogonal -/
theorem col_of (χ : Bicolouring cs) (hG : IsGram M a) (hΦ : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) : IsCol (fun i j => ⟪a i, a j⟫) χ.colour := by
  intro i j hij h0 hc
  refine h0 ?_
  have h1 := χ.comm i j hc
  have h2 : refl (a i) (refl (a j) (a j)) = refl (a j) (refl (a i) (a j)) := by
    have h3 := coxElt_Tr (cs := cs) hG hΦ hs [i, j] (simpleRoot j)
    have h4 := coxElt_Tr (cs := cs) hG hΦ hs [j, i] (simpleRoot j)
    have h5 : ([i, j].map cs.simple).prod = ([j, i].map cs.simple).prod := by simpa using h1.eq
    rw [h5, ← h4, Tr_simple] at h3
    simpa [coxElt] using h3
  have ni := hΦ.norm _ (hs.mem i)
  have nj := hΦ.norm _ (hs.mem j)
  rw [refl_apply2 nj, refl_apply2 ni (a j), refl_apply2 nj, refl_apply2 ni, nj] at h2
  simp only [inner_sub_right, inner_smul_right, nj, real_inner_comm (a i) (a j)] at h2
  set c := ⟪a i, a j⟫ with hc'
  have h6 : (2 * c) • a i + (-(c * c)) • a j = 0 := by
    rw [← sub_eq_zero] at h2
    rw [← h2]; module
  have h8 : LinearIndependent ℝ ![a i, a j] := by
    have h9 := hs.indep.comp ![i, j] (by
      intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h hij | exact absurd h.symm hij)
    have h10 : a ∘ ![i, j] = ![a i, a j] := by ext x; fin_cases x <;> rfl
    rwa [h10] at h9
  have h7 := (LinearIndependent.pair_iff.1 h8) _ _ h6
  linarith [h7.1]

end Col

/-- positivity on `REDS.SIG1S` is positivity on the set `Σ(W)` of the print -/
theorem pos_sig {B W : Type} [Fintype B] [DecidableEq B] [Nonempty B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} (hm : 1 ≤ m)
    {R : _} (hR : IsRl cs χ m R)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : Set E} {a : B → E} (hG : IsGram M a) (hΦ : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ))
    (h : POSODDS.{0} (fun i j => ⟪a i, a j⟫) m) :
    ∃ P : E × E → ℂ, IsForm ⊤ (m * χ.order + 2) P ∧ (∀ g ∈ reflGroup Φ, ∀ z : E × E, P (g z.1, g z.2) = P z) ∧
      ∀ x ∈ Sig cs χ m R, x ≠ 0 → 0 < (P (TC a x)).re := by
  have hsp := THMRED.span_top hΦ hs hI
  obtain ⟨l, hl, hl'⟩ := order_ex hG hΦ hs hsp χ
  obtain ⟨P, h1, h2, h3⟩ := h χ.colour (col_of χ hG hΦ hs) E Φ a ⟨hΦ, hs, hI, fun _ _ => rfl⟩ l hl
  rw [hl'] at h1 h3
  obtain ⟨Q, hQ1, -⟩ := Q_ex hs hsp
  exact ⟨P, h1, h2, fun x hx hx0 => h3 _ ((sig_eq hM hm hR hG hΦ hs hsp x).1 hx) fun h0 => hx0 (by rw [← hQ1 x, h0, map_zero])⟩

/-- the Gram matrices of the types in thm:oddpos -/
inductive OddType : ∀ (B : Type), (B → B → ℝ) → Prop
  | A (n : ℕ) (h : 1 ≤ n) : OddType (Fin n) (gramOf (CoxeterMatrix.A n))
  | B (n : ℕ) (h : 2 ≤ n) : OddType (Fin n) (gramOf (CoxeterMatrix.B n))
  | D (n : ℕ) (h : 4 ≤ n) : OddType (Fin n) (fun i j => (CartanMatrix.D n i j : ℝ))
  | H3 : OddType (Fin 3) (gramOf CoxeterMatrix.H₃)
  | I2 (s : ℕ) (h : 1 ≤ s) : OddType (Fin 2) (gramOf (CoxeterMatrix.I s))

/-- the statement of thm:oddpos with the set of the print -/
def UNIT_ODDSIG : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Nonempty B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), Odd m → ∀ R, IsRl cs χ m R →
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Φ : Set E) (a : B → E), IsGram M a → IsRootSystem Φ → IsSimpleSystem Φ a → Irred (reflGroup Φ) →
    OddType B (fun i j => ⟪a i, a j⟫) →
    ∃ P : E × E → ℂ, IsForm ⊤ (m * χ.order + 2) P ∧ (∀ g ∈ reflGroup Φ, ∀ z : E × E, P (g z.1, g z.2) = P z) ∧
      ∀ x ∈ Sig cs χ m R, x ≠ 0 → 0 < (P (TC a x)).re

theorem oddpos_sig : UNIT_ODDSIG := by
  intro B W _ _ _ M _ _ cs hM χ m hm R hR E _ _ _ Φ a hG hΦ hs hI hT
  refine pos_sig hM hm.pos hR hG hΦ hs hI ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := PLZ1M.oddpos.{0} m hm
  have key : ∀ (B : Type) (G : B → B → ℝ), OddType B G → ∀ i : Fintype B, @POSODDS.{0} B i G m := by
    intro B G h i
    cases h with
    | A n h => rw [Subsingleton.elim i (Fin.fintype n)]; exact h1 n h
    | B n h => rw [Subsingleton.elim i (Fin.fintype n)]; exact h2 n h
    | D n h => rw [Subsingleton.elim i (Fin.fintype n)]; exact h3 n h
    | H3 => rw [Subsingleton.elim i (Fin.fintype 3)]; exact h4
    | I2 s h => rw [Subsingleton.elim i (Fin.fintype 2)]; exact h5 s h
  exact key _ _ hT _

/-- lem:per on the set of the print. `τ` and `c` are chosen before the group, the real structure and the point. -/
def UNIT_PERSIG : Prop :=
  (∀ (n : ℕ) [Fact (4 ≤ n)] (m : ℕ), Odd m → ∀ χ₀ : Fin n → Bool, THMRED.IsCol (fun i j => (CartanMatrix.D n i j : ℝ)) χ₀ →
    ∃ τ : ℂ, τ ≠ 0 ∧ ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W), IsIrreducible M → IsGram M (DNPOS.dv n) →
      ∀ χ : Bicolouring cs, χ.colour = χ₀ → ∀ R, IsRl cs χ m R →
      ∀ x ∈ Sig cs χ m R, (fun k => τ * DNPOS.toC n (TC (DNPOS.dv n) x) k) ∈ PLZ1.PiSet n m) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, Odd m → ∀ χ₀ : Fin r → Bool, THMRED.IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ₀ →
    ∃ c : ℂ, (c = 1 ∨ c = Complex.I) ∧ ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin r)) (cs : CoxeterSystem M W), IsIrreducible M → IsGram M (ANPOS.aA (r := r)) →
      ∀ χ : Bicolouring cs, χ.colour = χ₀ → ∀ R, IsRl cs χ m R →
      ∀ x ∈ Sig cs χ m R, ∀ (δ g : ℝ → ℂ) (s t : ℝ), PLZ1.IsPath (fun t => ∏ l, (t - ANPOS.cA r (TC ANPOS.aA x) l) ^ m) ∅ δ g s t →
        (∃ k, δ s = ANPOS.cA r (TC ANPOS.aA x) k) → (∃ k, δ t = ANPOS.cA r (TC ANPOS.aA x) k) → (c⁻¹ * PLZ1.val δ g s t).im = 0)

theorem per_sig : UNIT_PERSIG := by
  constructor
  · intro n hn m hm χ₀ hχ
    obtain ⟨τ, h0, h⟩ := PLZ1.per.1 n m hm χ₀ hχ
    refine ⟨τ, h0, fun W _ _ M cs hM hG χ hc R hR x hx => h _ ?_⟩
    have hr := DNPOS.realizes_D (n := n)
    haveI : Nonempty (Fin n) := ⟨⟨0, by have := hn.out; omega⟩⟩
    have hsp := THMRED.span_top hr.root hr.simple hr.irred
    obtain ⟨l, hl, hl'⟩ := order_ex hG hr.root hr.simple hsp χ
    rw [← hc, show 2 * n - 2 = χ.order from (DNPOS.order_D n l hl).symm.trans hl']
    exact (sig_eq hM hm.pos hR hG hr.root hr.simple hsp x).1 hx
  · intro r hr0 m hm χ₀ hχ
    obtain ⟨c, h0, h⟩ := PLZ1.per.2 r hr0 m hm χ₀ hχ
    refine ⟨c, h0, fun W _ _ M cs hM hG χ hc R hR x hx => h _ ?_⟩
    have hr := ANPOS.realizes_A hr0
    haveI : Nonempty (Fin r) := ⟨⟨0, hr0⟩⟩
    have hsp := THMRED.span_top hr.root hr.simple hr.irred
    obtain ⟨l, hl, hl'⟩ := order_ex hG hr.root hr.simple hsp χ
    have ho : χ.order = r + 1 := hl'.symm.trans (ANPOS.order_A hr0 l hl)
    have h1 := (sig_eq hM hm.pos hR hG hr.root hr.simple hsp x).1 hx
    rwa [hc, ho] at h1

end PLZ1S
