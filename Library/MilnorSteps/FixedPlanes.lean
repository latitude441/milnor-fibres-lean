/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DiffConst
public import Library.MilnorTools.PeriodOdd
public import Library.MilnorSteps.StageLemma

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Lemma 7.3, Lemma 7.4, Proposition 7.5, Lemma 7.6.

HAND PROOF

Lemma 7.3. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

Let $\chi$ be the map from the closed unit disc to $\overline F$, with the orientation of $F$, and let $\sigma(p)$, $|p|\le1$, be a unit vector in the line $\chi(p)$ that depends continuously on $p$. Let $b\colon[0,1]\to\Kper\cap E$ be a lift of $\partial F$ by unit vectors, $b(t)=u(t)\sigma(e^{2\pi\ii t})$ with $|u(t)|=1$. Then $b(1)=e^{2\pi\ii k/D}b(0)$ for an integer $k$, by (4.2). For a function $l$ without zero on the lift let $\operatorname{w}_F(l)$ be the increment of $\arg l/2\pi$ along $b$. For $l=l_z$ with $z\notin\mathcal X$ it does not depend on the lift.

Let $E_F$ be the set of the nonzero vectors in the lines of $F$. It is homeomorphic to $F\times\C^*$. For $0<r<1$ let $b'(t)=u(t)\sigma(re^{2\pi\ii t})$, a path in $E_F$ with $b'(1)=e^{2\pi\ii k/D}b'(0)$ that tends to $b$ for $r\to1$. The loop that consists of $b'$ and the arc $e^{-2\pi\ii tk/D}b'(1)$, $0\le t\le1$, has a class $c\in\Z=\pi_1(E_F)$, where the circle $e^{2\pi\ii t}x$, $0\le t\le1$, has the class $1$. It does not depend on $r$. We put $e_F=-(Dc+k)$. If $z\notin F$, then $l_z$ has no zero on $E_F$, and its winding number on the loop is $c$. If $z\in F$ and $r$ is close to $1$, then it is $c+1$, because $l_z(\sigma(p))$ has one simple zero in the disc $|p|<r$. The arc contributes $-k/D$. So
\begin{equation}
\operatorname{w}_F(l_z)=-\frac{e_F}D+\begin{cases}1,&z\in F,\\0,&z\notin F.\end{cases}
\end{equation}

\emph{We have $e_F=\pm1$.} Let $z\in F$, and let $\varrho$ be the retraction of Lemma 4.2. It maps $E$ to $E$. It has no zero on $E_F$, because the lines through the points of $\zeta\Kper$ are in $\mathcal X$. So $l=l_z\circ\varrho$ has no zero on $E_F$. Let $J$ be its winding number on the circles $e^{2\pi\ii t}x$. As $\varrho(e^{2\pi\ii/D}x)=e^{2\pi\ii/D}\varrho(x)$, the increments of $\arg l/2\pi$ over the $D$ arcs of length $2\pi/D$ are all equal to $J/D$, and $J\equiv1$ modulo $D$. On the loop above the winding number of $l$ is $cJ$, and the arc contributes $-kJ/D$. For $r\to1$ the function $l$ on $b'$ tends to $l_z$ on $b$, since $\varrho$ is the identity on $\Kper$. So $\operatorname{w}_F(l_z)=J(c+k/D)=-Je_F/D$. With (7.1) we get $e_F(1-J)=D$. As $D$ divides $1-J$, $e_F=\pm1$.

\emph{The sum.} Each edge of $\mathcal X$ occurs twice in the walks $\partial F$, with opposite orientations. So $\sum_F\operatorname{w}_F(l_z)=0$ for $z\notin\mathcal X$, and by (7.1) $\sum_Fe_F=D$. There are $D$ faces. So all $e_F=1$.

By (7.1) $\operatorname{w}_F(g)=D\cdot(-1/D)+1=0$ for each $F$. As $g$ is invariant under $\mu_D$, $g/|g|$ is the pullback of a map $\mathcal X\to S^1$, and its degree on each walk $\partial F$ is $0$. These walks generate $H_1(\mathcal X;\Z)$. So the map has a continuous logarithm.

The Lean proof was not compared with this proof step by step.

Lemma 7.4. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

Let $\nu\in\Gamma$ keep $y$ and act on $E$ not as a scalar, $\nu x=\lambda x$. If $\lambda^D=1$, then $\lambda^{-1}\nu\in\Gamma$ fixes $x$ and is not $1$ on $E$. So $\C x=E_{H'}$ for a closed $H'$, $y\in\mathcal X$ by Theorem 2.2, and $f(x)\ne0$ by Lemma 2.5. If $\lambda^D\ne1$, then every $\nu$-invariant form of degree $D$ is zero at $x$, and $y\notin\mathcal X$ by (4.2), because $|\lambda|=1$.

The Lean proof was not compared with this proof step by step.

Proposition 7.5. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

\emph{The faces and the zeros of $f$.} Call the special lines outside $\mathcal X$ \emph{centres}, and let $c$ be their number. Let $F$ be a face with a nontrivial stabiliser $\overline\Gamma_F$. By the Riemann mapping theorem $F$ is biholomorphic to the unit disc. A finite group of automorphisms of the disc is cyclic, and its nontrivial elements have exactly one fixed point, the same for all. So $F$ contains exactly one centre. A centre lies in a face, and its stabiliser keeps this face. So $D=c+|\overline\Gamma|k_1$, where $k_1$ is the number of the $\overline\Gamma$-orbits of faces with a trivial stabiliser. The form $f|_E$ is good, so it has $D$ simple zeros in $\PP(E)$. By Lemma 7.4 all centres are zeros, and the other zeros are not special. So $D=c+|\overline\Gamma|k_2$, where $k_2$ is the number of the free orbits of zeros, and $k_1=k_2$.

\emph{An invariant form with one zero in each face.} The space of $k_2$ different unordered free orbits is the space of $k_2$ different unordered points of a connected surface, so it is connected. So we can move the free orbits of zeros of $f|_E$, all the time different and free, until there is one zero in each face without a centre. Let $g_t=\prod l_{z(t)}$ be the product over the centres and the moved zeros at the time $t$, with linear forms that depend continuously on $t$ and $g_0=f|_E$. For $\nu\in\Gamma$ we have $g_t\circ\nu=\chi_t(\nu)g_t$ with a character $\chi_t$ of the finite group $\Gamma$ that depends continuously on $t$. So $\chi_t=\chi_0=1$. Hence $g=g_1$ is a $\Gamma$-invariant form of degree $D$ with $D$ simple zeros, one in each face.

\emph{The map.} Let $\theta$ be as in Lemma 7.3. As $\Kper\cap E$ is connected, $\theta\circ\nu-\theta$ is a constant in $2\pi\Z$ for $\nu\in\Gamma$, and it is $0$ because $\nu$ has finite order. So
\[
\Phi\colon X_E\to\{g=1\},\qquad\Phi(x)=|g(x)|^{-1/D}e^{-\ii\theta(x)/D}\,x
\]
is a $\Gamma$-map. It keeps each line. The space $X_E$ is a $\mu_D$-covering of $\mathcal X$, $\{g=1\}$ is a $\mu_D$-covering of $\PP(E)$ minus the zeros of $g$, and $\Phi$ covers the inclusion of $\mathcal X$. Since there is one zero in each face, this inclusion is a homotopy equivalence. So $\Phi$ is a homotopy equivalence. Let $L\le\Gamma$ be a nontrivial subgroup. If the fixed space of $L$ in $E$ is $0$, both fixed sets are empty. Otherwise it is a line, this line is in $\mathcal X$ by Lemma 7.4, $X_E^L$ and $\{g=1\}^L$ are free transitive $\mu_D$-sets, and $\Phi$ is a bijection between them. So $\Phi$ is a $\Gamma$-homotopy equivalence. Finally $\{g=1\}$ and $\{f|_E=1\}$ are $\Gamma$-diffeomorphic by Lemma 2.6.

The Lean proof was not compared with this proof step by step.

Lemma 7.6. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

Let $\Phi\colon X_E\to Y_E$ be a $\Gamma$-homotopy equivalence as in Proposition 7.5. For a special line $y\in\mathcal X$ the maps $\varphi'$ and $\Phi$ are bijective $\mu_D$-maps from $X_E\cap y$ to $Y_E\cap y$. So $\varphi'=z_y\Phi$ there with $z_y\in\mu_D$, and $z_y$ depends only on the $\overline\Gamma$-orbit of $y$, because $\mu_D$ is central. If there is no such line, $\Phi$ is the required extension. If there is only one orbit, $z_y\Phi$ extends $\varphi'$. In the other case let $p$ be a zero of $f|_E$ that is not special. It is enough to find for each special line $\C x_0\in\mathcal X$ a $\Gamma$-homotopy equivalence $Y_E\to Y_E$ that is the multiplication by $e^{2\pi\ii/D}$ on the lines of the orbit of $\C x_0$ and the identity on the other special lines in $\mathcal X$.

Let $\omega$ be a nonzero alternating bilinear form on $E$. For $q\in E$ let $\Pi_q(x)=\prod_\nu\omega(x,\nu q)$, where $\nu$ runs over fixed representatives of $\overline\Gamma$ in $\Gamma$. From $\omega(\nu'x,\nu q)=\det(\nu')\,\omega(x,\nu'^{-1}\nu q)$ we see that $\Pi_q\circ\nu'=\chi(\nu')\Pi_q$ with a character $\chi$ that does not depend on $q$. Let $q$ span $p$. The lines $\nu p$ are different simple zeros of $f|_E$. So $f|_E=P\,\Pi_q$ with a form $P$, and $k=P\,\Pi_{x_0}$ is a $\Gamma$-invariant form of degree $D$ on $E$. It is $0$ on the orbit of $\C x_0$, and it is not $0$ on the other special lines in $\mathcal X$, because $f$ is not $0$ there.

Let $F_z=f|_E+z(k-f|_E)$. As $F_0=f|_E$ is good, the proof of Lemma 2.6 shows that the only critical point of $F_z$ is $0$ for all but finitely many $z$. Let $z(u)$ go from $0$ to $1+r$, then along $1+re^{-2\pi\ii u'}$, $0\le u'\le1$, and back to $0$ on the first path, with small $r>0$, and avoid the excluded values. The flow in the proof of Lemma 2.6 along this path gives a $\Gamma$-diffeomorphism of $Y_E$. The flow preserves the fixed sets of the subgroups of $\Gamma$. So a point on a special line $\C x$ in $\mathcal X$ moves as $c(u)x$ with $c(u)^DF_{z(u)}(x)=1$. The two passages of the first path cancel. On the circle $F_z(x_0)=(1-z)f(x_0)=-re^{-2\pi\ii u'}f(x_0)$, so $c$ is multiplied by $e^{2\pi\ii/D}$. For the other special lines in $\mathcal X$ the number $F_z(x)$ is close to $k(x)\ne0$ on the circle, and $c$ returns to its first value.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `Z3Planes.lem_onezero` (Lemma 7.3). The number `D` of the faces is a part of the conclusion. A face is a component of the set of the nonzero vectors on the lines that do not meet the period cone. `H` need not be closed.
  AI reader verdict: SAME as the printed statement 7.3: One zero in each face gives a form of degree D with a continuous argument, constant on rays; it also states that there are D faces. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
* `Z3Planes.lem_special` (Lemma 7.4). `SpL H x` says that `ℂx` is special, `InX x` that this line meets the period cone.
  AI reader verdict: SAME as the printed statement 7.4: Both parts. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
* `Z3Planes.prop_plane` (Proposition 7.5). `H` need not be closed, and each good form is allowed.
  AI reader verdict: STRONGER than the printed statement 7.5: The same equivalence for s = 2; H need not be closed. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
* `Z3Planes.lem_planestage` (Lemma 7.6). The conclusion is `Z3Stage.StP`, the condition of Lemma 7.2 in the form of the theorem there. `FreeZero f H` says that the form has on `E` a zero that is not special.
  AI reader verdict: SAME as the printed statement 7.6: Alternative (i) is a zero that is not special, (ii) is at most one orbit of special lines, conclusion the condition of 7.2. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

set_option autoImplicit false


noncomputable section

namespace Z3Planes

section faces

open N3RATL Fr1Pl Topology Filter Set

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- the faces of `K`: the components of the set of the nonzero vectors whose line does not meet `K` -/
def Face (K : Set V) : Type := {C : Set V // ∃ x ∈ Uc K, C = connectedComponentIn (Uc K) x}

set_option maxHeartbeats 1000000 in
/-- **one zero in each face, any choice** -/
theorem onezero {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ} (h : PC D K ρ η) (h2 : Module.finrank ℂ V = 2) (hF : AtMost D K) (z : Face K → V) (hz : ∀ F, z F ∈ F.1)
    (l : Face K → V →ₗ[ℂ] ℂ) (hker : ∀ F, LinearMap.ker (l F) = Submodule.span ℂ {z F}) :
    ∃ _ : Fintype (Face K), Fintype.card (Face K) = D ∧ PolF D (fun x => ∏ F, l F x) ∧
      ∃ θ : V → ℝ, ContinuousOn θ K ∧ (∀ x ∈ K, ∏ F, l F x ≠ 0 ∧ ∏ F, l F x = (‖∏ F, l F x‖ : ℂ) * Complex.exp ((θ x : ℂ) * Complex.I)) ∧
        ∀ r : ℝ, 0 < r → ∀ x ∈ K, θ ((r : ℂ) • x) = θ x := by
  classical
  have oU := Uc_open h
  let ι := Face K
  have pt : ∀ i : ι, ∃ x, x ∈ Uc K ∧ i.1 = connectedComponentIn (Uc K) x := fun i => i.2
  choose p p1 p2 using pt
  have pin : ∀ i, p i ∈ i.1 := fun i => by
    have := mem_connectedComponentIn (p1 i); rwa [← p2 i] at this
  have pinj : ∀ i j, p j ∈ i.1 → i = j := fun i j hj => Subtype.ext (by
    rw [p2 i] at hj; rw [p2 i, p2 j]; exact connectedComponentIn_eq hj)
  have bd : ∀ t : Finset ι, t.card ≤ D := fun t => by
    rw [← Finset.card_image_of_injective t (f := p) fun i j hij => pinj i j (by rw [← hij]; exact pin i)]
    refine hF _ (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact p1 i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      rw [← p2 i] at hxy; rw [pinj i j hxy]
  haveI : Finite ι := by
    by_contra hi
    haveI : Infinite ι := not_finite_iff_infinite.1 hi
    obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq ι (D + 1)
    have := bd t; omega
  letI : Fintype ι := Fintype.ofFinite ι
  let C : ι → Set V := fun i => i.1
  have Co : ∀ i, IsOpen (C i) := fun i => by change IsOpen i.1; rw [p2 i]; exact oU.connectedComponentIn
  have Cc : ∀ i, ∀ c : ℂ, c ≠ 0 → ∀ x ∈ C i, c • x ∈ C i := fun i c hc x hx => by
    change _ ∈ i.1; change _ ∈ i.1 at hx; rw [p2 i] at hx ⊢; exact comp_c hx hc
  have C0 : ∀ i, ∀ x ∈ C i, x ≠ 0 ∧ x ∉ CK K := fun i x hx => by
    change _ ∈ i.1 at hx; rw [p2 i] at hx; exact connectedComponentIn_subset _ _ hx
  have Cd : ∀ i j x, x ∈ C i → x ∈ C j → i = j := fun i j x hi hj => Subtype.ext (by
    change _ ∈ i.1 at hi; change _ ∈ j.1 at hj
    rw [p2 i] at hi ⊢; rw [p2 j] at hj ⊢; rw [connectedComponentIn_eq hi, connectedComponentIn_eq hj])
  have cov : ∀ x : V, x ≠ 0 → x ∈ CK K ∨ ∃ i, x ∈ C i := fun x hx => by
    by_cases h1 : x ∈ CK K
    · exact Or.inl h1
    · exact Or.inr ⟨⟨_, x, ⟨hx, h1⟩, rfl⟩, mem_connectedComponentIn ⟨hx, h1⟩⟩
  have Cp : ∀ i, IsPreconnected (C i) := fun i => by change IsPreconnected i.1; rw [p2 i]; exact isPreconnected_connectedComponentIn
  have hl : ∀ i x, x ≠ 0 → x ∉ C i → l i x ≠ 0 := fun i x hx hxC h0 => by
    have h1 : x ∈ LinearMap.ker (l i) := h0
    rw [hker i] at h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h1
    have b0 : b ≠ 0 := fun h => hx (by rw [← hb, h, zero_smul])
    exact hxC (by rw [← hb]; exact Cc i b b0 _ (hz i))
  have Kk : ∀ x ∈ K, x ∈ CK K := fun x hx => ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩
  have hlK : ∀ i, ∀ x ∈ K, l i x ≠ 0 := fun i x hx => hl i x (h.K0 x hx) fun h' => (C0 i x h').2 (Kk x hx)
  have η0 : η ≠ 0 := fun h0 => by have := h.nη; rw [h0, norm_zero] at this; exact zero_ne_one this
  have reg : ∀ i, ∀ x ∈ C i, x ≠ 0 ∧ ∀ τ, rr' ρ x τ ≠ 0 := fun i x hx => ⟨(C0 i x hx).1, fun τ h0 => by
    have hx0 := (C0 i x hx).1
    obtain ⟨y, hy, e1⟩ := h.ρ0 _ (smul_ne_zero (e_ne _) (nm_ne hx0)) h0
    refine (C0 i x hx).2 ⟨η⁻¹ * e τ * ((‖x‖⁻¹ : ℝ) : ℂ), mul_ne_zero (mul_ne_zero (inv_ne_zero η0) (e_ne _)) (Complex.ofReal_ne_zero.2 (inv_pos.2 (norm_pos_iff.2 hx0)).ne'), ?_⟩
    rw [mul_smul, ← nm_c, mul_smul, e1, inv_smul_smul₀ η0]; exact hy⟩
  have Q : ∀ i, ∃ q : ℤ, Ex K (C i) (1 + D * q) (l i) := fun i => by
    obtain ⟨q, hq⟩ := br_U h (hlK i) (Cp i) (reg i)
    exact ⟨q, ex_of h (hlK i) fun x hx => ⟨(C0 i x hx).1, (hq x hx).1, (hq x hx).2⟩⟩
  choose q hq using Q
  obtain ⟨cd, -, H, cH, hH⟩ := count h2 h.D0 h.Kr h.K0 Co Cc C0 Cd cov l hl q hq (exD h) (bd Finset.univ)
  let g : V → ℂ := fun x => ∏ i, l i x
  have hg : PolF D g := by
    let L : V ≃ₗ[ℂ] (Fin 2 → ℂ) := (Module.finBasisOfFinrankEq ℂ V h2).equivFun
    let p : MvPolynomial (Fin 2) ℂ := ∏ i, (MvPolynomial.C (l i (L.symm (Pi.single 0 1))) * MvPolynomial.X 0 + MvPolynomial.C (l i (L.symm (Pi.single 1 1))) * MvPolynomial.X 1)
    have hp : p.IsHomogeneous D := by
      have := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset ι) (fun i => MvPolynomial.C (l i (L.symm (Pi.single 0 1))) * MvPolynomial.X 0 + MvPolynomial.C (l i (L.symm (Pi.single 1 1))) * MvPolynomial.X (1 : Fin 2)) (fun _ => 1) fun i _ => by
        have a := (MvPolynomial.isHomogeneous_C (Fin 2) (l i (L.symm (Pi.single 0 1)))).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2))
        have b := (MvPolynomial.isHomogeneous_C (Fin 2) (l i (L.symm (Pi.single 1 1)))).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))
        rw [zero_add] at a b
        exact a.add b
      rwa [Finset.sum_const, Finset.card_univ, cd, smul_eq_mul, mul_one] at this
    have := PolF.mk' (E := V) hp L.toLinearMap
    convert this using 2 with x
    simp only [p, map_prod, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, g]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e1 : x = L x 0 • L.symm (Pi.single 0 1) + L x 1 • L.symm (Pi.single 1 1) := L.injective (by
      rw [map_add, map_smul, map_smul, L.apply_symm_apply, L.apply_symm_apply]
      funext j; fin_cases j <;> simp)
    conv_lhs => rw [e1]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (L x 1)]; rfl
  have g0 : ∀ x ∈ K, g x ≠ 0 := fun x hx => Finset.prod_ne_zero_iff.2 fun i _ => hlK i x hx
  let th : V → ℝ := fun x => (H (nm x)).im
  have cth : ContinuousOn th K := Complex.continuous_im.comp_continuousOn (cH.comp (fun x hx => ((nm_cont (A := {x : V // x ≠ 0}) continuous_subtype_val fun z => z.2) |> continuousOn_iff_continuous_domRestrict.2 : ContinuousOn nm {x : V | x ≠ 0}).mono (fun x hx => h.K0 x hx) x hx) fun x hx => nm_ne (h.K0 x hx))
  have ath : ∀ x ∈ K, g x = (‖g x‖ : ℂ) * Complex.exp (((th x : ℝ) : ℂ) * Complex.I) := fun x hx => by
    have x0 := h.K0 x hx
    have a := hH _ (K_nm h hx) (nm_norm x0)
    change g (nm x) = _ at a
    have b : g x = ((‖x‖ ^ D : ℝ) : ℂ) * g (nm x) := by
      conv_lhs => rw [show x = (‖x‖ : ℂ) • nm x by rw [nm_c, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 x0), Complex.ofReal_one, one_smul]]
      rw [hg.isF.hom]; push_cast; rfl
    have c : ‖g x‖ = ‖x‖ ^ D * Real.exp (H (nm x)).re := by rw [b, norm_mul, a, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [c, b, a, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, Complex.re_add_im]
  refine ⟨inferInstance, cd, hg, th, cth, fun x hx => ⟨g0 x hx, ath x hx⟩, fun r hr x hx => ?_⟩
  change (H (nm ((r : ℂ) • x))).im = (H (nm x)).im
  have e1 : nm ((r : ℂ) • x) = nm x := by
    rw [nm_c, nm_c, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, smul_smul, ← Complex.ofReal_mul]
    congr 2
    rw [mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  rw [e1]

end faces

section inst

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Filter Fr1M Fr1Pl Fr1Pr

open Topology.RelCWComplex

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem period_ex (hI : F16.IsIrreducible M) (χ : Bicolouring cs) (hm : 2 ≤ m) : ∃ (st : B → B) (Φ' : VC cs ≃ₜ VC cs),
    (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧ EXTENDM.IsHolForm cs χ st m Φ' := by
  letI : Quiver.{0} B := ⟨fun _ _ => Empty⟩
  haveI : (i j : B) → Fintype (i ⟶ j) := fun _ _ => (inferInstance : Fintype Empty)
  obtain ⟨st, hst⟩ := ENDN.st_ex (cs := cs) hI χ
  obtain ⟨Φ', hH⟩ := EXTENDM.hol_iff.1 (MPO.period B W M cs hI χ m hm st hst)
  exact ⟨st, Φ', hst, hH⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E}

set_option maxHeartbeats 1000000 in
theorem rank_all (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) (H : Subgroup (GD χ m)) (hd : ds H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ') : RankLt (m * χ.order + 2) (Kp cs χ st m Φ' L H) := by
  classical
  obtain ⟨A, hA⟩ := exists_act cs χ m hI (show 1 ≤ m by omega)
  haveI : GInv (GD χ m) (KA A) := ginv A hA hI (by omega)
  have hdm : dm E H = 2 := (dm_eq hL H).trans hd
  obtain ⟨-, -, -, ρ, hP⟩ := pc_inst hI hm hst hH hL H A hA hdm.ge
  have R := cpf_recD hL A hA hI hm
  obtain ⟨f, f', ef, -, -, h2⟩ := X_KH hL hI hm hst hH H A hA
  obtain ⟨w⟩ := R.wed H (by omega)
  rw [hdm] at w
  have pc : PathConnectedSpace (Fx H (Xc A)) := preconn_of_wedge le_rfl ⟨w⟩
  have dX : ∀ n ≥ 2, IsEmpty (@cell (Fx H (Xc A)) _ (univ : Set (Fx H (Xc A))) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF (rlN (GD χ m) (KA A)) H)) n) := fun n hn => ⟨fun e => by have := R.dim H n (upc _ H e).1 (upc _ H e).2; omega⟩
  let _ : CWComplex (univ : Set (Fx H (Xc A))) := cwF (rlN (GD χ m) (KA A)) H
  have fA : RelCWComplex.Finite (univ : Set (Fx H (Xc A))) := finF (rlN (GD χ m) (KA A)) H
  let cA : N3LAT.NCW (Nq H) (Fx H (Xc A)) := ncwF (rlN (GD χ m) (KA A)) H
  have chi := chi_w dX w
  have cC : Nat.card (Multiplicative (ZMod (dg χ m))) = m * χ.order + 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have pr := Complex.isPrimitiveRoot_exp (m * χ.order + 2) (by omega)
  refine rank_of hP.Kpc hP.D0 hP.Kmu (Z := Fx H (Xc A)) f f' h2.hom fun u cu u0 ui => ?_
  refine glog (C := Multiplicative (ZMod (dg χ m))) dX (fun k z => qh H k • z) (fun n k c => (cA.act n).smul (qh H k) c) (fun n c => ?_) (fun n g g' c => ?_) (fun n k c hc => ?_)
    (fun n k e y hy => cA.map_act n (qh H k) e y hy) ?_ (fun i z => u i (f z).1) (fun i => (cu i).comp_continuous (continuous_subtype_val.comp f.continuous) fun z => (f z).2) (fun i z => u0 i _ (f z).2) fun i k z => ?_
  · simp only [map_one]; exact (cA.act n).one_smul c
  · simp only [map_mul]; exact (cA.act n).mul_smul _ _ c
  · have h3 : qh H k • (map n c 0 : Fx H (Xc A)) = map n c 0 := by
      rw [← cA.map_act n (qh H k) c 0 (Metric.mem_closedBall_self zero_le_one)]
      exact congrArg (fun e => map n e (0 : Fin n → ℝ)) hc
    have h4 : qh H k • (f (map n c 0)).1 = (f (map n c 0)).1 := by
      have := ef (qh H k) (map n c 0); rw [h3] at this; exact (congrArg Subtype.val this).symm
    rw [qh_smul hL] at h4
    have h5 : (f (map n c 0)).1 ≠ 0 := hP.K0 _ (f _).2
    have h6 : (Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ = 1 := by
      by_contra h7
      have h8 : ((Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ - 1) • (f (map n c 0)).1 = 0 := by rw [sub_smul, one_smul, h4, sub_self]
      exact (smul_eq_zero.1 h8).elim (fun h => h7 (sub_eq_zero.1 h)) h5
    rw [inv_eq_one, sc_eq, pr.pow_eq_one_iff_dvd] at h6
    have h7 : (Multiplicative.toAdd k).val = 0 := Nat.eq_zero_of_dvd_of_lt h6 (ZMod.val_lt _)
    exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).1 h7)
  · rw [cC]
    nlinarith [chi]
  · change u i (f (qh H k • z)).1 = _
    rw [ef]
    change u i (qh H k • (f z).1) = _
    rw [qh_smul hL]
    exact ui i _ (by rw [inv_pow, sc_eq, pow_right_comm, pr.pow_eq_one, one_pow, inv_one]) _ (f z).2

/-- the plane with the period cone: the facts that the lemmas on faces use -/
theorem inst_all (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) (H : Subgroup (GD χ m)) (hd : ds H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ') :
    Module.finrank ℂ (EH E H) = 2 ∧ (Kp cs χ st m Φ' L H).Nonempty ∧ IsPathConnected (Kp cs χ st m Φ' L H) ∧ (∀ (q : Nq H), ∀ x ∈ Kp cs χ st m Φ' L H, q • x ∈ Kp cs χ st m Φ' L H) ∧
      AtMost (m * χ.order + 2) (Kp cs χ st m Φ' L H) ∧ ∃ ρ : EH E H → EH E H, PC (m * χ.order + 2) (Kp cs χ st m Φ' L H) ρ (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨A, hA⟩ := exists_act cs χ m hI (show 1 ≤ m by omega)
  haveI : GInv (GD χ m) (KA A) := ginv A hA hI (by omega)
  have hdm : dm E H = 2 := (dm_eq hL H).trans hd
  obtain ⟨ne, Kpc, KN, ρ, hP⟩ := pc_inst hI hm hst hH hL H A hA hdm.ge
  exact ⟨hdm, ne, Kpc, KN, atMost_of_rank hP hdm (rank_all hI hm hL H hd hst hH), ρ, hP⟩

/-- **lem:onezero** (paper Z, oddexc1.tex, 34-36), every finite irreducible `W`, every `m ≥ 2`. `z F` is any point of the face `F`, `l F` any linear form with the kernel `ℂ z F`. There are `D = mh + 2` faces, the product of the `l F` is a form of degree
`D`, and on the period cone in `E` it is `|g| exp(iθ)` with `θ` continuous and constant on the rays. Hand proof and fidelity: head of the file, (1). -/
theorem lem_onezero (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) (H : Subgroup (GD χ m)) (hd : ds H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ')
    (z : Face (Kp cs χ st m Φ' L H) → EH E H) (hz : ∀ F, z F ∈ F.1) (l : Face (Kp cs χ st m Φ' L H) → EH E H →ₗ[ℂ] ℂ) (hker : ∀ F, LinearMap.ker (l F) = Submodule.span ℂ {z F}) :
    ∃ _ : Fintype (Face (Kp cs χ st m Φ' L H)), Fintype.card (Face (Kp cs χ st m Φ' L H)) = m * χ.order + 2 ∧ PolF (m * χ.order + 2) (fun x => ∏ F, l F x) ∧
      ∃ θ : EH E H → ℝ, ContinuousOn θ (Kp cs χ st m Φ' L H) ∧
        (∀ x ∈ Kp cs χ st m Φ' L H, ∏ F, l F x ≠ 0 ∧ ∏ F, l F x = (‖∏ F, l F x‖ : ℂ) * Complex.exp ((θ x : ℂ) * Complex.I)) ∧
        ∀ r : ℝ, 0 < r → ∀ x ∈ Kp cs χ st m Φ' L H, θ ((r : ℂ) • x) = θ x := by
  obtain ⟨h2, -, -, -, hF, ρ, hP⟩ := inst_all hI hm hL H hd hst hH
  exact onezero hP h2 hF z hz l hker

/-- an invariant form with an angle function on the period cone, at each fixed plane, each `m ≥ 2` -/
theorem ang_all (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) (H : Subgroup (GD χ m)) (hd : ds H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ') :
    ∃ (g : EH E H → ℂ) (_ : Iv (Nq H) g) (th : EH E H → ℝ), PolF (m * χ.order + 2) g ∧ ContinuousOn th {x | co cs L x.1 ∈ SETCMP.KC cs χ st m Φ'} ∧
      ∀ x : EH E H, co cs L x.1 ∈ SETCMP.KC cs χ st m Φ' → g x ≠ 0 ∧ g x = (‖g x‖ : ℂ) * Complex.exp ((th x : ℂ) * Complex.I) := by
  obtain ⟨h2, ne, Kpc, KN, hF, ρ, hP⟩ := inst_all hI hm hL H hd hst hH
  obtain ⟨g, th, ig, hg, cth, hth⟩ := form2 hP h2 KN ne hF (lineFix hP h2 hF KN Kpc)
  exact ⟨g, ig, th, hg, cth, hth⟩

end inst

section defs

open N3RATL N3REC Fr1G3

/-- `x` spans a special line of `E = E_H`: an element of the normalizer keeps the line of `x` and is not a scalar on `E` -/
def SpL {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] [UA G E] (H : Subgroup G) (x : E) : Prop :=
  x ∈ EH E H ∧ x ≠ 0 ∧ ∃ g ∈ Subgroup.normalizer (H : Set G), KeepL g x ∧ ¬ ScalarOn (E := E) H g

end defs

section main

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Fr1M Fr1Q Z3Stage

open scoped ContinuousMap TensorProduct

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E}

/-- the line of `x` meets the period cone -/
def InX (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) (L : ROTHOM.VC B ≃ₗ[ℂ] E) (x : E) : Prop := ∃ c : ℂ, c ≠ 0 ∧ co cs L (c • x) ∈ SETCMP.KC cs χ st m Φ'

/-- a line that is a fixed space of a subgroup meets the period cone -/
theorem inX_of (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ')
    {J : Subgroup (GD χ m)} {x : E} (x0 : x ≠ 0) (hJ : EH E J = Submodule.span ℂ {x}) : InX cs χ st m Φ' L x := by
  obtain ⟨A, hA⟩ := exists_act cs χ m hI (show 1 ≤ m by omega)
  haveI : GInv (GD χ m) (KA A) := ginv A hA hI (by omega)
  have h1 : dm E J = 1 := by change Module.finrank ℂ (EH E J) = 1; rw [hJ, finrank_span_singleton x0]
  have R := cpf_recD hL A hA hI hm
  obtain ⟨p⟩ := ne_of_wedge (R.wed J (by omega))
  obtain ⟨f, -⟩ := X_KH hL hI hm hst hH J A hA
  have h3 : co cs L (f p).1.1 ∈ SETCMP.KC cs χ st m Φ' := (f p).2
  have h4 : (f p).1.1 ∈ EH E J := (f p).1.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hJ.le h4)
  refine ⟨c, fun h0 => ?_, by rw [hc]; exact h3⟩
  refine ((mem_KC χ hH _).1 h3).1 ?_
  rw [← hc, h0, zero_smul]; exact map_zero _

/-- a special line of a plane whose multiplier `a` has `a ^ D = 1` is the fixed space of a closed larger group: the stabilizer of `x` -/
theorem line_fix (hL : IsVC (χ := χ) (m := m) L) {H : Subgroup (GD χ m)} (hcl : Closed E H) (hd : dm E H = 2) {x : E} (hx : x ∈ EH E H) (x0 : x ≠ 0)
    {g : GD χ m} (hg : g ∈ Subgroup.normalizer (H : Set (GD χ m))) {a : ℂ} (hgx : g • x = a • x) (hns : ¬ ScalarOn (E := E) H g) (ha : a ^ (m * χ.order + 2) = 1) :
    ∃ J : Subgroup (GD χ m), H < J ∧ Closed E J ∧ EH E J = Submodule.span ℂ {x} := by
  have a0 : a ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at ha; exact zero_ne_one ha
  obtain ⟨z, hz, hzc⟩ := mu_ex hL (u := a⁻¹) (by rw [inv_pow, ha, inv_one])
  let J : Subgroup (GD χ m) := MulAction.stabilizer (GD χ m) x
  have hkx : (z * g) • x = x := by rw [mul_smul, hgx, hz, inv_smul_smul₀ a0]
  have hHJ : H < J := by
    refine lt_of_le_of_ne (fun k hk => hx k hk) fun e => hns ⟨a, fun y hy => ?_⟩
    have h1 : z * g ∈ H := by rw [e]; exact hkx
    have h2 := hy _ h1
    rw [mul_smul, hz, inv_smul_eq_iff₀ a0] at h2; exact h2
  have hxJ : x ∈ EH E J := fun k hk => hk
  have h1 : dm E J = 1 := by
    have h2 := hcl J hHJ
    have h3 : 0 < dm E J := Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, hxJ⟩, fun h => x0 (congrArg Subtype.val h)⟩
    omega
  refine ⟨J, hHJ, (closed_iff J).2 fun k hk => hk x hxJ, ?_⟩
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hxJ) ?_
  rw [finrank_span_singleton x0]; exact h1.symm

/-- the multiplier of an element of `G` on a line of the period cone is a `D`-th root of 1 -/
theorem mult_KC (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ')
    {x : E} (x0 : x ≠ 0) (hX : InX cs χ st m Φ' L x) {g : GD χ m} {a : ℂ} (hgx : g • x = a • x) : a ^ (m * χ.order + 2) = 1 := by
  obtain ⟨c, c0, hc⟩ := hX
  have na : ‖a‖ = 1 := by
    have h1 := congrArg norm hgx
    rw [UA.nrm, norm_smul] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 x0) (by rw [one_mul]; exact h1.symm)
  have h2 : a • co cs L (c • x) ∈ SETCMP.KC cs χ st m Φ' := by
    have h3 : co cs L (g • c • x) ∈ SETCMP.KC cs χ st m Φ' := (KE hL hI hm hst hH).smul_mem g (show c • x ∈ KE hL hI hm hst hH from hc)
    rw [UA.comm, hgx, smul_comm c a, co_unit L na] at h3
    exact h3
  exact circ hI χ hm hst hH hc na h2

/-- **lem:special** (paper Z, oddexc1.tex, 54-60), every finite irreducible `W`, every `m ≥ 2`. `H` is closed, `dim E_H = 2`, `ℂ x` is a special line of `E`. (1) If the line meets the period cone, each good form is nonzero at `x`, and the line is `E_J` for a closed `J > H`.
(2) If it does not, each `N(H)/H`-invariant form of degree `D` on `E` is zero at `x`. Hand proof and fidelity: head of the file, (2). -/
theorem lem_special (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {H : Subgroup (GD χ m)} (hcl : Closed E H) (hd : dm E H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ') {x : E} (hs : SpL H x) :
    (InX cs χ st m Φ' L x → (∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ y, y ≠ 0 → fderiv ℂ f y ≠ 0) → f x ≠ 0) ∧
      ∃ J : Subgroup (GD χ m), H < J ∧ Closed E J ∧ EH E J = Submodule.span ℂ {x}) ∧
    (¬ InX cs χ st m Φ' L x → ∀ (g : EH E H → ℂ) [Iv (Nq H) g], PolF (m * χ.order + 2) g → g ⟨x, hs.1⟩ = 0) := by
  obtain ⟨hx, x0, g, hg, ⟨a, hgx⟩, hns⟩ := hs
  refine ⟨fun hX => ?_, fun hX k _ hk => ?_⟩
  · obtain ⟨J, h1, h2, h3⟩ := line_fix hL hcl hd hx x0 hg hgx hns (mult_KC hI hm hL hst hH x0 hX hgx)
    refine ⟨fun f _ hf nd h0 => ?_, J, h1, h2, h3⟩
    have hF := hf.isF
    have hxJ : x ∈ EH E J := h3 ▸ Submodule.mem_span_singleton_self x
    refine rs_nd J hF nd ⟨x, hxJ⟩ (fun h => x0 (congrArg Subtype.val h)) ?_
    have : rs J f = fun _ => 0 := funext fun v => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h3.le v.2)
      change f v.1 = 0
      rw [← hc, hF.hom, h0, mul_zero]
    rw [this]; simp
  · by_contra h0
    refine hX ?_
    have h1 : (QuotientGroup.mk ⟨g, hg⟩ : Nq H) • (⟨x, hx⟩ : EH E H) = a • ⟨x, hx⟩ := Subtype.ext hgx
    have h2 : k (a • ⟨x, hx⟩) = k ⟨x, hx⟩ := by rw [← h1]; exact iv_eq k _ _
    rw [hk.isF.hom] at h2
    have h3 : a ^ (m * χ.order + 2) = 1 := mul_right_cancel₀ h0 (h2.trans (one_mul _).symm)
    obtain ⟨J, -, -, h4⟩ := line_fix hL hcl hd hx x0 hg hgx hns h3
    exact inX_of hI hm hL hst hH x0 h4

theorem special_iff (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {H : Subgroup (GD χ m)} (hcl : Closed E H) (hd : dm E H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ') (x : E) :
    Special H x ↔ SpL H x ∧ InX cs χ st m Φ' L x := by
  constructor
  · rintro ⟨h1, h2, ⟨J, hJ⟩, h3⟩
    exact ⟨⟨h1, h2, h3⟩, inX_of hI hm hL hst hH h2 hJ⟩
  · rintro ⟨hs, hX⟩
    obtain ⟨-, J, -, -, hJ⟩ := (lem_special hI hm hL hcl hd hst hH hs).1 hX
    exact ⟨hs.1, hs.2.1, ⟨J, hJ⟩, hs.2.2⟩

variable (A : GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : IsFull A) [GInv (GD χ m) (KA A)]

include hA in
/-- **prop:plane** (paper Z, oddexc1b.tex, 1-3), every finite irreducible `W`, every `m ≥ 2`, each good form `f`: at each fixed plane `X_E = |CPF^(m)(W)|^H` and `Y_E = {f = 1} ∩ E` are `N(H)/H`-homotopy equivalent. Hand proof and fidelity: head of the file, (3). -/
theorem prop_plane (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (H : Subgroup (GD χ m)) (hd : ds H = 2) : GEquiv (Nq H) (Fx H (Xc A)) (Fx H (Lv f)) := by
  obtain ⟨st, Φ', hst, hH⟩ := period_ex hI χ hm
  obtain ⟨g0, _, th0, hg0, thc0, hth0⟩ := ang_all hI hm hL H hd hst hH
  have pf : PolF (m * χ.order + 2) (rs H f) := rs_pol H hf
  have ndf := rs_nd H hf.isF nd
  have cl : IsClosed (insert 0 {x : EH E H | co cs L x.1 ∈ SETCMP.KC cs χ st m Φ'}) := by
    have e : insert 0 {x : EH E H | co cs L x.1 ∈ SETCMP.KC cs χ st m Φ'} = (fun x : EH E H => co cs L x.1) ⁻¹' insert 0 (SETCMP.KC cs χ st m Φ') := by
      ext x; constructor
      · rintro (rfl | h)
        · exact Or.inl (map_zero _)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Subtype.ext ((map_eq_zero_iff _ (co cs L).injective).1 h))
        · exact Or.inr h
    rw [e]; exact (KC_closed hI χ hm hst hH).preimage ((co_c L).comp continuous_subtype_val)
  obtain ⟨g, _, hg, ndg, th, thc, hth⟩ := near (N := Nq H) (t := m * χ.order) pf ndf hg0 cl (fun r hr z hz => by
      have e1 : co cs L ((r : ℂ) • z.1) = (r : ℂ) • co cs L z.1 := by
        rw [Complex.coe_smul, map_smul, ← Complex.coe_smul]
      change co cs L ((r : ℂ) • z.1) ∈ SETCMP.KC cs χ st m Φ'
      rw [e1]; exact KC_real hI χ hm hst hH hr hz)
    (fun z hz h => ((mem_KC χ hH _).1 hz).1 (by rw [h]; exact map_zero _)) thc0 hth0
  have e1 := plane_red hL hI hm hst hH H A hA (by rw [dm_eq hL]; exact hd.ge) hg ndg th thc hth
  have e2 : GEquiv (Nq H) (Lv g) (Lv (rs H f)) := (lv_om hg.isF (by omega)).trans ((om_same hg pf ndg ndf).trans (lv_om pf.isF (by omega)).symm)
  have e3 : GEquiv (Nq H) (Fx H (Lv f)) (Lv (rs H f)) := GEq.of_homeo (lvH H) fun q x => by
    induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (Subtype.ext rfl)
  exact e1.trans (e2.trans e3.symm)

end main

section pst

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap Fr1G3 Fr1Q Z3Stage

open scoped unitInterval ContinuousMap

variable {G : Type} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]
  {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]

set_option maxHeartbeats 1000000 in
theorem plane_stp {c : NCW G X} {b : ℕ → ℕ} (R : RecD c (dm E) b) {H : Subgroup G} (hcl : Closed E H) (h2 : dm E H = 2) {t : ℕ} {f : E → ℂ} [Iv G f] (hf : PolF (t + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (z : G) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (t + 2)) (hz : ∀ x : E, z • x = ζ • x) (hzc : ∀ g : G, z * g = g * z) (EE : GEquiv (Nq H) (Fx H X) (Fx H (Lv f)))
    (hO : (∀ s : Fx H (Lv f), Mk (N := Nq H) s → TwistAt f H ζ s) ∨ ∀ x y : E, Special H x → Special H y → SameO H x y) : StP E X (Lv f) H := by
  classical
  have hF := hf.isF
  have f0 : f 0 ≠ 1 := by rw [hF.zero (by omega)]; exact zero_ne_one
  have T2 : T2Space (Lv f) := inferInstanceAs (T2Space {x : E // f x = 1})
  have hJ1 : ∀ J, H < J → dm E J ≤ 1 := fun J hJ => by have := hcl J hJ; omega
  have zne : ∀ n : Nq H, n ≠ 1 → Subgroup.zpowers n ≠ ⊥ := fun n hn h => hn (Subgroup.zpowers_eq_bot.1 h)
  have fX : ∀ n : Nq H, n ≠ 1 → (Fx (Subgroup.zpowers n) (Fx H X)).Finite := fun n hn => by
    have := R.finP (hJ1 _ (ovr_lt H (zne n hn)))
    exact Finite.of_injective _ (fxq H X (zne n hn)).injective
  have fY : ∀ n : Nq H, n ≠ 1 → (Fx (Subgroup.zpowers n) (Fx H (Lv f))).Finite := fun n hn => by
    rcases (Fx (Subgroup.zpowers n) (Fx H (Lv f))).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h]; exact Set.finite_empty
    · have h1 := (special_pt hcl h2 n hn y f0 (hy n (Subgroup.mem_zpowers n))).2.1
      have h3 := lv_fin (ovr H (Subgroup.zpowers n)) hf nd h1
      have h4 : _root_.Finite (Fx (ovr H (Subgroup.zpowers n)) (Lv f)) := Finite.of_injective _ (lvH (f := f) (ovr H (Subgroup.zpowers n))).injective
      exact Finite.of_injective _ (fxq H (Lv f) (zne n hn)).injective
  obtain ⟨φ, φ', p1, p2, p3, p4⟩ := EE
  have r1 : ∀ x, Mk (N := Nq H) x → φ' (φ x) = x := fun x ⟨n, hn, h⟩ => still p3 n (fX n hn) x h
  have r2 : ∀ y, Mk (N := Nq H) y → φ (φ' y) = y := fun y ⟨n, hn, h⟩ => still p4 n (fY n hn) y h
  let qz : Nq H := QuotientGroup.mk ⟨z, by
    rw [Subgroup.mem_normalizer_iff]; intro h; rw [hzc, mul_inv_cancel_right]⟩
  have qc : ∀ n : Nq H, qz * n = n * qz := fun n => by
    induction n using QuotientGroup.induction_on with
    | _ n => exact congrArg QuotientGroup.mk (Subtype.ext (hzc n.1))
  have qck : ∀ (k : ℕ) (n : Nq H), qz ^ k * n = n * qz ^ k := fun k n => (Commute.pow_left (qc n) k)
  have qv : ∀ (k : ℕ) (y : Fx H (Lv f)), (qz ^ k • y).1.1 = ζ ^ k • y.1.1 := fun k => by
    induction k with
    | zero => intro y; rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ k ih =>
      intro y
      rw [pow_succ, mul_smul, ih, pow_succ, mul_smul]
      exact congrArg (ζ ^ k • ·) (hz y.1.1)
  have eqp : ∀ (y w : Fx H (Lv f)) (a : ℂ), w.1.1 = a • y.1.1 → ∃ k : ℕ, w = qz ^ k • y := fun y w a h => by
    have h1 : a ^ (t + 2) = 1 := by
      have h3 : f w.1.1 = 1 := w.1.2
      have h4 : f y.1.1 = 1 := y.1.2
      rw [h, hF.hom, h4, mul_one] at h3; exact h3
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨k, Subtype.ext (Subtype.ext (by rw [qv, hk, h]))⟩
  have spec : ∀ y : Fx H (Lv f), Mk (N := Nq H) y → Special H y.1.1 := fun y ⟨n, hn, h⟩ => (special_pt hcl h2 n hn y f0 h).2.2.2
  have pB : PathConnectedSpace (Fx H (Lv f)) := by
    have h := lv_wed H hf nd (by change 0 < dm E H; omega)
    rw [show Module.finrank ℂ (EH E H) = 2 from h2] at h
    exact preconn_of_wedge le_rfl h
  intro g cg hgE _
  have mk' : ∀ y : Fx H (Lv f), Mk (N := Nq H) y → Mk (N := Nq H) (φ' y) := fun y ⟨n, hn, h⟩ => ⟨n, hn, by rw [← p2, h]⟩
  let β : Fx H (Lv f) → Fx H (Lv f) := fun y => g (φ' y)
  have be : ∀ (n : Nq H) y, Mk (N := Nq H) y → β (n • y) = n • β y := fun n y h => by
    change g (φ' (n • y)) = n • g (φ' y)
    rw [p2, hgE n _ (mk' y h)]
  have bk : ∀ y, Mk (N := Nq H) y → ∃ k : ℕ, β y = qz ^ k • y := fun y h => by
    obtain ⟨n, hn, h1⟩ := id h
    have h3 : n • β y = β y := by rw [← be n y h, h1]
    obtain ⟨-, -, h4, -⟩ := special_pt hcl h2 n hn y f0 h1
    have h5 : (β y).1.1 ∈ EH E (ovr H (Subgroup.zpowers n)) := by
      have h6 : (β y).1 ∈ Fx (ovr H (Subgroup.zpowers n)) (Lv f) := (mem_ovr H (zne n hn) _).2 ⟨(β y).2, mem_Fx.2 ((Subgroup.zpowers_le).2 h3)⟩
      exact fun g hg => congrArg Subtype.val (h6 g hg)
    rw [h4] at h5
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h5
    exact eqp y _ a ha.symm
  have orb : ∀ (s y : Fx H (Lv f)) (k : ℕ), Mk (N := Nq H) s → Mk (N := Nq H) y → SameO H s.1.1 y.1.1 → β s = qz ^ k • s → β y = qz ^ k • y := fun s y k hs hy ⟨g0, hg0, a, ha, h⟩ hk => by
    let m : Nq H := QuotientGroup.mk ⟨g0, hg0⟩
    obtain ⟨j, hj⟩ := eqp y (m • s) a h
    have h3 : β (m • s) = qz ^ k • m • s := by rw [be m s hs, hk, ← mul_smul, ← mul_smul, qck]
    rw [hj, be _ y hy] at h3
    have h4 : qz ^ k • qz ^ j • y = qz ^ j • qz ^ k • y := by rw [← mul_smul, ← mul_smul, qck]
    exact smul_left_cancel _ (h3.trans h4)
  have key : ∃ T : C(Fx H (Lv f), Fx H (Lv f)), Eqv (Nq H) T ∧ (∃ e : Fx H (Lv f) ≃ₕ Fx H (Lv f), e.toFun = T) ∧ ∀ y, Mk (N := Nq H) y → T y = β y := by
    rcases hO with hO | hO
    ·
      have pw : ∀ s : Fx H (Lv f), Mk (N := Nq H) s → ∀ k : ℕ, ∃ T : C(Fx H (Lv f), Fx H (Lv f)), Eqv (Nq H) T ∧ (∃ e : Fx H (Lv f) ≃ₕ Fx H (Lv f), e.toFun = T) ∧
          ∀ y, Mk (N := Nq H) y → (SameO H s.1.1 y.1.1 → T y = qz ^ k • y) ∧ (¬ SameO H s.1.1 y.1.1 → T y = y) := fun s hs k => by
        obtain ⟨T, t1, ⟨e, t2⟩, t3⟩ := hO s hs
        induction k with
        | zero => exact ⟨ContinuousMap.id _, fun _ _ => rfl, ⟨ContinuousMap.HomotopyEquiv.refl _, rfl⟩, fun y _ => ⟨fun _ => by rw [pow_zero, one_smul]; rfl, fun _ => rfl⟩⟩
        | succ k ih =>
          obtain ⟨T', u1, ⟨e', u2⟩, u3⟩ := ih
          have tq : ∀ y, Mk (N := Nq H) y → SameO H s.1.1 y.1.1 → T y = qz ^ 1 • y := fun y hy h => Subtype.ext (Subtype.ext (by rw [qv, pow_one]; exact (t3 y hy).1 h))
          refine ⟨T.comp T', fun n y => ?_, ⟨e'.trans e, by rw [← t2, ← u2]; rfl⟩, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
          · change T (T' (n • y)) = n • T (T' y); rw [u1, t1]
          · change T (T' y) = _
            rw [(u3 y hy).1 h, t1, tq y hy h, ← mul_smul, ← pow_add]
          · change T (T' y) = _
            rw [(u3 y hy).2 h]; exact (t3 y hy).2 h
      have fin : {y : Fx H (Lv f) | Mk (N := Nq H) y}.Finite := by
        refine (Set.finite_iUnion (fun n : {n : Nq H // n ≠ 1} => fY n.1 n.2)).subset fun y ⟨n, hn, h⟩ => mem_iUnion.2 ⟨⟨n, hn⟩, mem_Fx.2 ((Subgroup.zpowers_le).2 h)⟩
      have ind : ∀ S : Finset (Fx H (Lv f)), (∀ s ∈ S, Mk (N := Nq H) s) → ∃ T : C(Fx H (Lv f), Fx H (Lv f)), Eqv (Nq H) T ∧ (∃ e : Fx H (Lv f) ≃ₕ Fx H (Lv f), e.toFun = T) ∧
          ∀ y, Mk (N := Nq H) y → ((∃ s ∈ S, SameO H s.1.1 y.1.1) → T y = β y) ∧ ((∀ s ∈ S, ¬ SameO H s.1.1 y.1.1) → T y = y) := fun S => by
        induction S using Finset.induction_on with
        | empty => exact fun _ => ⟨ContinuousMap.id _, fun _ _ => rfl, ⟨ContinuousMap.HomotopyEquiv.refl _, rfl⟩, fun y _ => ⟨fun ⟨s, hs, _⟩ => absurd hs (Finset.notMem_empty _), fun _ => rfl⟩⟩
        | insert s S hs ih =>
          intro hS
          obtain ⟨T, t1, ⟨e, t2⟩, t3⟩ := ih fun s' h => hS s' (Finset.mem_insert_of_mem h)
          have ms := hS s (Finset.mem_insert_self _ _)
          by_cases hin : ∃ s' ∈ S, SameO H s'.1.1 s.1.1
          · refine ⟨T, t1, ⟨e, t2⟩, fun y hy => ⟨fun ⟨s0, h0, h1⟩ => (t3 y hy).1 ?_, fun h => (t3 y hy).2 fun s' h' => h s' (Finset.mem_insert_of_mem h')⟩⟩
            rcases Finset.mem_insert.1 h0 with rfl | h0
            · obtain ⟨s', h3, h4⟩ := hin; exact ⟨s', h3, h4.trans h1⟩
            · exact ⟨s0, h0, h1⟩
          · obtain ⟨k, hk⟩ := bk s ms
            obtain ⟨T', u1, ⟨e', u2⟩, u3⟩ := pw s ms k
            refine ⟨T'.comp T, fun n y => ?_, ⟨e.trans e', by rw [← t2, ← u2]; rfl⟩, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
            · change T' (T (n • y)) = n • T' (T y); rw [t1, u1]
            · change T' (T y) = _
              by_cases h1 : SameO H s.1.1 y.1.1
              · rw [(t3 y hy).2 fun s' h' h3 => hin ⟨s', h', h3.trans h1.symm⟩, (u3 y hy).1 h1, orb s y k ms hy h1 hk]
              · obtain ⟨s0, h0, h3⟩ := h
                have h4 : s0 ∈ S := (Finset.mem_insert.1 h0).resolve_left fun h => h1 (h ▸ h3)
                obtain ⟨j, hj⟩ := bk y hy
                rw [(t3 y hy).1 ⟨s0, h4, h3⟩, hj, u1, (u3 y hy).2 h1]
            · change T' (T y) = _
              rw [(t3 y hy).2 fun s' h' => h s' (Finset.mem_insert_of_mem h')]
              exact (u3 y hy).2 (h s (Finset.mem_insert_self _ _))
      obtain ⟨T, t1, t2, t3⟩ := ind fin.toFinset fun s hs => fin.mem_toFinset.1 hs
      exact ⟨T, t1, t2, fun y hy => (t3 y hy).1 ⟨y, fin.mem_toFinset.2 hy, SameO.rfl' _⟩⟩
    ·
      by_cases h : ∃ y0 : Fx H (Lv f), Mk (N := Nq H) y0
      · obtain ⟨y0, h0⟩ := h
        obtain ⟨k, hk⟩ := bk y0 h0
        let e := Homeomorph.smul (α := Fx H (Lv f)) (qz ^ k)
        refine ⟨⟨fun y => qz ^ k • y, e.continuous⟩, fun n y => ?_, ⟨e.toHomotopyEquiv, rfl⟩, fun y hy => ?_⟩
        · change qz ^ k • n • y = n • qz ^ k • y
          rw [← mul_smul, ← mul_smul, qck]
        · exact (orb y0 y k h0 hy (hO _ _ (spec y0 h0) (spec y hy)) hk).symm
      · exact ⟨ContinuousMap.id _, fun _ _ => rfl, ⟨ContinuousMap.HomotopyEquiv.refl _, rfl⟩, fun y hy => absurd ⟨y, hy⟩ h⟩
  obtain ⟨T, t1, ⟨e, t2⟩, t3⟩ := key
  let eΦ : Fx H X ≃ₕ Fx H (Lv f) := ⟨φ, φ', p3.hom, p4.hom⟩
  refine ⟨T.comp φ, fun n x => ?_, fun x hm => ?_, eΦ.trans e, by rw [← t2]; rfl⟩
  · change T (φ (n • x)) = n • T (φ x); rw [p1, t1]
  · have hm' : Mk (N := Nq H) (φ x) := by obtain ⟨n, hn, h⟩ := hm; exact ⟨n, hn, by rw [← p1, h]⟩
    change T (φ x) = g x
    rw [t3 _ hm']; change g (φ' (φ x)) = g x; rw [r1 x hm]

end pst

section last

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Fr1M Fr1Q Z3Stage

open scoped ContinuousMap TensorProduct

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E} (A : GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : IsFull A) [GInv (GD χ m) (KA A)]

include hA in
/-- **lem:planestage** (paper Z, oddexc1b.tex, 18-20), every finite irreducible `W`, every `m ≥ 2`, each good form `f`. `H` is closed with `dim E_H = 2`. If `f|_E` has a zero whose line is not special, or the special lines that meet the period cone form at most one orbit,
then the condition of lem:stages holds at `H`. Hand proof and fidelity: head of the file, (4). -/
theorem lem_planestage (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    {H : Subgroup (GD χ m)} (cl : Closed E H) (hd' : dm E H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ')
    (hO : (∃ x ∈ EH E H, x ≠ 0 ∧ f x = 0 ∧ ¬ SpL H x) ∨
      ∀ x y : E, SpL H x → InX cs χ st m Φ' L x → SpL H y → InX cs χ st m Φ' L y → ∃ g ∈ Subgroup.normalizer (H : Set (GD χ m)), ∃ c : ℂ, c ≠ 0 ∧ g • x = c • y) :
    StP E (Xc A) (Lv f) H := by
  classical
  have hO' : O1 f H := by
    rcases hO with ⟨x, h1, h2, h3, h4⟩ | h
    · refine Or.inl ⟨x, h1, h2, h3, fun g hg hk => ?_⟩
      by_contra h5
      exact h4 ⟨h1, h2, g, hg, hk, h5⟩
    · refine Or.inr fun x y hx hy => ?_
      have h1 := (special_iff hI hm hL cl hd' hst hH x).1 hx
      have h2 := (special_iff hI hm hL cl hd' hst hH y).1 hy
      exact h x y h1.1 h1.2 h2.1 h2.2
  have ez : (Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ))) = Fr1G3.sc χ m 1 := by
    unfold Fr1G3.sc; congr 1; push_cast; ring
  have h1' : (1 : ℕ) < dg χ m := by unfold dg; omega
  have v1 : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod (dg χ m)))).val = 1 := by
    change (1 : ZMod (dg χ m)).val = 1
    have : Fact (1 < dg χ m) := ⟨h1'⟩
    exact ZMod.val_one _
  let z : GD χ m := (1, (Multiplicative.ofAdd (1 : ZMod (dg χ m)))⁻¹)
  have hz : ∀ x : E, z • x = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) • x := fun x => by
    rw [ez]
    have h3 : z = ((1, Multiplicative.ofAdd (1 : ZMod (dg χ m))) : GD χ m)⁻¹ := by ext <;> simp [z]
    rw [h3, inv_smul_eq_iff, UA.comm, hL.z, v1, smul_inv_smul₀ (sc_ne _)]
  have hzc : ∀ g : GD χ m, z * g = g * z := fun g => Prod.ext (by change 1 * g.1 = g.1 * 1; rw [one_mul, mul_one]) (mul_comm _ _)
  exact plane_stp (cpf_recD hL A hA hI hm) cl hd' hf nd z (Complex.isPrimitiveRoot_exp (m * χ.order + 2) (by omega)) hz hzc (prop_plane A hA hI hm hL hf nd H ((dm_eq hL H).symm.trans hd'))
    (hO'.imp (fun h => twist_plane hf nd cl hd' h z hz hzc) id)

end last

end Z3Planes

end
