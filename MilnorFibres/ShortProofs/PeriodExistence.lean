/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.EvenPeriodRetraction
public import Library.MilnorSteps.ConjugationActions
public import Library.MilnorSteps.FixedPlanes
public import Library.MilnorTools.PlanQmap
public import MilnorFibres.ShortProofs.IntegralPhase

@[expose] public section

/-!
# The period map and the real form exist

The Lean statements of 6.2, 6.6, 7.3, 7.4 and 7.6 speak of every map `Φ'` with the properties `IsHolForm` (6.2: `IsPR`), and those of 8.1 and 8.6 of every family `R` with the property `IsRl`. This file proves that such objects exist in the generality of these statements, and it states each of the seven results for objects that exist.

HAND PROOF

`star_unique`. The element `w₀` sends the simple system to its negative, so there is `st` with `w₀ α_i = -α_{st i}`. The simple roots are linearly independent, so `α_{st i}` determines `st i`.

`period_map`. This is Theorem 3.5 (`Z3Per.thm_period`, proved for all `m ≥ 2`, all finite irreducible `W` and all two-colourings). The theorem gives one map `st`; by `star_unique` it is the given one. Its map `Ψ` has the inverse `Φ' = Ψ⁻¹`, and `IsPR` contains `IsHolForm` and `IsRl`.

`real_form`. The existence is a part of Theorem 3.5. Two families with `IsRl` are equal: the fundamental weights `ω_i` are unique, and the functions `p_j` of Lemma 3.2 with `p_j(ω_i) = δ_ij` are determined by these values, so the real spans agree on the chamber, and they agree near each regular point by continuation (`Z3Flat.real_uniq`).

`even_exists`, `conj_exists`, `onezero_exists`, `special_exists`, `planestage_exists`: apply the library theorems `Z3EvPer.even_period`, `PLDIH.dihall`, `Z3Planes.lem_onezero`, `Z3Planes.lem_special` and `Z3Planes.lem_planestage` to the map of `period_map`. For 6.2 the polynomial map `q` exists by Proposition 6.1 (`EV6Q.unitProof_QMAP`), and its coordinates are polynomials (`EVMIL.q_ex`).

`oddpos_exists`, `phases_exist`: apply `PLZ1S.oddpos_sig` and `MilnorFibres.IntegralPhase.integral_phases` to the family of `real_form`.

FIDELITY STATEMENT

Printed text:

Lemma 3.2: "For each $j$ the flat functions on $C$ that vanish on the wall $\alpha_j=0$ of $C$ form a line, and this line contains a function $p_j$ that is real and positive on $C$. Near the open wall $p_j$ is $\alpha_j^{m+1}$ times a holomorphic function without zeros. It is zero at $\omega_l$ for $l\neq j$ and positive at $\omega_j$. The $p_j$ form a basis of the flat functions on $C$. One can scale the $p_j$ by positive numbers so that the functions \[ q_i=p_i\ (i\in I_0),\qquad q_k=\ii^mp_k\ (k\in I_1) \] satisfy, for the half turn $T_j$ around the wall of $\alpha_j$ followed by $s_j$, for $i\in I_0$ and $k\in I_1$, \begin{equation} \begin{gathered} T_kq_i=q_i+\Gamma_{ik}q_k,\qquad T_iq_k=q_k+(-1)^m\Gamma_{ik}q_i,\\ T_jq_j=(-1)^{m+1}q_j,\qquad T_jq_l=q_l\ \text{ for all other }j,l . \end{gathered} \end{equation}"

Theorem 3.5: "Let $W$ be a finite irreducible reflection group of rank $n\ge1$ with a two-colouring, and let $m\ge2$. There is a homeomorphism $\Psi\colon\VC\to\VC$ with the following properties. \begin{enumerate} \item $\Psi(0)=0$, $\Psi(C)=C$, and $\Psi$ commutes with $W$, with complex conjugation and with multiplication by $\zeta=e^{\pi\ii/D}$. For $r>0$ we have $\Psi(r^\kappa z)=r\Psi(z)$. \item For each facet $A$ the set $\Psi(C_1(A)^\circ)$ consists of regular points, and near it there is a basis $u_a$, $a\in A$, of the real flat functions with \[ u_a\Bigl(\Psi\bigl(\textstyle\sum_{a'\in A}\psi_{a'}\rho_1(a')\bigr)\Bigr)=\psi_a . \] \item If a regular point $x$ has the property that all real flat functions are real at $x$, then $x\in\Psi(C_1)$. \end{enumerate}"

Theorem 6.2: "Let $m\ge2$ be even, let $q$ be as in Proposition 6.1, and let $P(x)=\ip{q(x)}{q(x)}$. \begin{enumerate} \item $P$ is a good form with real coefficients, and $P(x)$ is real and positive for $x\in\Kper$. \item $x\mapsto P(x)^{-1/D}x$ is a $G$-homotopy equivalence $\Kper\to\{P=1\}$. \item The set $Z=\Kper\cap\{P=1\}=\{x:q(x)\in V,\ |q(x)|=1\}$ is a strong deformation retract of $\{P=1\}$ by a homotopy $h_t$ that commutes with $G$ and with complex conjugation. For $q(x)=a+\ii b$ with $a,b\in V$ the vector $q(h_t(x))$ is a positive multiple of $a+\ii(1-t)b$, and $(h_t)$ is the only continuous homotopy with $h_0=\id$ and this property. \end{enumerate}"

Proposition 6.6: "Let $m\ge2$, and let $W\times\Dih$ act on $\Delta$ as in Section 2.2. \begin{enumerate} \item The period cone $\Kper$ is stable under $W\times\Dih$. \item If there is a homogeneous $W$-invariant polynomial $P_0$ of degree $D$ with $\Re P_0>0$ on $\Kper$, then there is a good form $P$ with real coefficients and $\Re P>0$ on $\Kper$. \item For each good form $P$ with real coefficients and $\Re P>0$ on $\Kper$ there is a $W\times\Dih$-map $|\Delta|\to\{P=1\}$ that is a $W\times\mu_D$-homotopy equivalence. \end{enumerate}"

Lemma 7.3: "For each face $F$ let $z_F\in F$, and let $g=\prod_Fl_{z_F}$. This is a form of degree $D$, and there is a continuous function $\theta\colon\Kper\cap E\to\R$ with $g=|g|e^{\ii\theta}$ and $\theta(rx)=\theta(x)$ for $r>0$."

Lemma 7.4: "Let $y=\C x$ be special. \begin{enumerate} \item If $y\in\mathcal X$, then every good form is nonzero at $x$, and $y=E_{H'}$ for a closed group $H'\supsetneq H$. \item If $y\notin\mathcal X$, then every $\Gamma$-invariant form of degree $D$ on $E$ is zero at $x$. \end{enumerate}"

Lemma 7.6: "Let $s=2$, and suppose that $f|_E$ has a zero in $\PP(E)$ that is not special, or that the special lines in $\mathcal X$ form at most one $\overline\Gamma$-orbit. Then the condition of Lemma 7.2 holds for $H$."

Theorem 8.1: "Let $m\ge3$ be odd, and let $W$ be of type $A_n$ $(n\geq1)$, $B_n$ $(n\ge2)$, $D_n$ $(n\ge4)$, $H_3$ or $I_2(k)$ $(k\ge3)$, with any two-colouring. There is a homogeneous $W$-invariant polynomial $P_0$ of degree $mh+2$ with $\Re P_0(x)>0$ for all $x\in\Sig(W)\setminus\{0\}$."

Lemma 8.6: "Let $m\ge3$ be odd. \begin{enumerate} \item For $W$ of type $D_n$, $n\ge4$, there is $\tau\in\C^*$, which depends only on $n$, $m$ and the colouring, with $\tau\,\Sig(W)\subset\Pi_{n,m}$. \item For $W$ of type $A_{N-1}$, $N\ge2$, there is $c\in\{1,\ii\}$, which depends only on the colouring, such that for $x\in\Sig(W)$ the number $c^{-1}\int_\delta P_x(t)^{m/2}dt$ is real for all paths $\delta$ between two of the $x_k$, equal or not, that have none of the $x_k$ in their interior. \end{enumerate}"

What Lean states:

* `period_map`: for each finite irreducible Coxeter system, each two-colouring `χ` and each `m ≥ 2` there are `R` with `IsRl` and a homeomorphism `Ψ` with the clauses (1), (2), (3) of Theorem 3.5, and `Φ' = Ψ⁻¹` has `IsHolForm` and `IsPR`. `IsHolForm` has in addition the flat coordinates near every point of an open star, and not only over the open cones. `st` is the permutation `i ↦ i*`; it exists and is unique (`star_unique`).
* `real_form`: for the same `W`, `χ` and `m` there is exactly one `R` with `IsRl`. `IsRl` says that `R` is, near each regular point, a real span of a basis of flat functions, stable under continuation in `V^reg/W`, and equal on the chamber to the real span of the functions `q_j` of Lemma 3.2 (with the scaling `p_j(ω_j) = 1`; a positive scaling does not change the real span). It does not restate all clauses of Lemma 3.2; these are in the library theorem `Z3Wall.lem_wall`.
* `even_exists` (6.2), `conj_exists` (6.6), `onezero_exists` (7.3), `special_exists` (7.4), `planestage_exists` (7.6): there is a map `Φ'` with `IsHolForm` (6.2: with `R` and `IsPR`) such that the conclusion of the library theorem holds for it, with the same quantifiers over all other data. In 7.3, 7.4 and 7.6 one map serves for all models `E`, all `f` and all `H`. The models `E` with `IsVC` and the actions `A` with `IsFull` are still hypotheses there. Their existence is in the library lemmas `model_ex` and `exists_act`.
* `oddpos_exists` (8.1), `phases_exist` (8.6): `m ≥ 3` is odd, as printed, and the statement is for the one family `R` with `IsRl`. In 8.6 (2) the constant `c` is chosen before `m`.
* The sign conventions and the models of the complex are those of the library theorems.

READER VERDICTS

* `star_unique`: SAME as the printed statement 3.5: Helper: i* exists and is unique, with the alternating product of length h in place of w_0 (Section 2.2, d_{x[1]} = -d_x). Not a numbered statement. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `period_map`: SAME as the printed statement 3.5: All clauses of (1), (2), (3) for one homeomorphism, m >= 2, any irreducible W and two-colouring. (3) is printed in one direction only, as in Lean. Extra: the same map has IsHolForm and IsPR. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `real_form`: WEAKER than the printed statement 3.2: It gives only the text after the lemma (the real span of p_i, i^m p_k continues to one real form). Missing from Lemma 3.2: the functions that vanish on a wall form a line; p_j > 0 on C; p_j = alpha_j^(m+1) times a function without zeros; the p_j form a basis (not a clause); the half-turn formulas (3.3). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `even_exists`: SAME as the printed statement 6.2: (1), (2), (3) with uniqueness of the homotopy, equivariance under G and conjugation, and Z = {q real, |q| = 1}. The map has IsPR, so its cone is tied to the real form; q exists and the result holds for each such q. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `conj_exists`: WEAKER than the printed statement 6.6: All of (1), (2), (3), both signs of the rotation. Missing: that the map (IsHolForm only) is the period map of Theorem 3.5, so KC is not stated to be the printed period cone. The action on the complex is a hypothesis; its existence is not stated. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `onezero_exists`: WEAKER than the printed statement 7.3: Degree D and the continuous argument theta agree, also the count of D faces, and H need not be closed. Missing: that the map (IsHolForm only) is the period map of Theorem 3.5. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `special_exists`: WEAKER than the printed statement 7.4: Both parts agree. Missing: that the map (IsHolForm only) is the period map of Theorem 3.5, so 'the line meets the period cone' is stated for the cone of an unnamed map. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `planestage_exists`: WEAKER than the printed statement 7.6: The hypothesis, the extension property of Lemma 7.2 and dim E = 2 agree. Missing: that the map (IsHolForm only) is the period map of Theorem 3.5. One sign of the rotation only. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `oddpos_exists`: SAME as the printed statement 8.1: All types A, B, D, H3, I2 of the paper, m >= 3 odd, any two-colouring, degree mh+2, W-invariant, Re P0 > 0 on Sig(W) minus 0. Types are given on the standard numbering (a relabelling only). Extra: the real form exists and is unique. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `phases_exist`: SAME as the printed statement 8.6: Both parts. tau depends on n, m and the colouring; c in {1, i} is chosen from the colouring before m, as printed. Extra: the real form exists and is unique. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false


noncomputable section

namespace MilnorFibres.PeriodExistence

section flat

open Topology Filter Set F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ORTHM (IsFramem)

open MvPolynomial (eval)

open Z3Flat Z3Per

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {m : ℕ}

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

/-- the permutation `i ↦ i*` with `w₀ α_i = -α_{i*}` exists and is unique -/
theorem star_unique (hM : IsIrreducible M) (χ : Bicolouring cs) : ∃! st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) := by
  letI : Quiver.{0} B := ⟨fun _ _ => Empty⟩
  haveI : (i j : B) → Fintype (i ⟶ j) := fun _ _ => (inferInstance : Fintype Empty)
  obtain ⟨st, h⟩ := ENDN.st_ex (cs := cs) hM χ
  refine ⟨st, h, fun st' h' => funext fun i => ?_⟩
  have h1 : (simpleRoot (st' i) : B →₀ ℝ) = simpleRoot (st i) := neg_injective ((h' i).symm.trans (h i))
  by_contra hne
  have h2 := DFunLike.congr_fun h1 (st i)
  simp [simpleRoot, Finsupp.single_apply, hne] at h2

/-- **The period map exists**, for each finite irreducible `W`, each two-colouring and each `m ≥ 2`: a real form `R` (`IsRl`) and a homeomorphism `Ψ` with the three properties of Theorem 3.5, whose inverse has the properties `IsHolForm` and `IsPR` that the later statements assume. -/
theorem period_map (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 2 ≤ m) {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsRl cs χ m R ∧ EXTENDM.IsHolForm cs χ st m Ψ.symm ∧ IsPR cs χ st m R Ψ.symm ∧
      (Ψ (toVC cs 0) = toVC cs 0 ∧ Ψ '' Ch cs = Ch cs ∧ (∀ (w : W) z, Ψ (w • z) = w • Ψ z) ∧ (∀ z, Ψ (cj cs z) = cj cs (Ψ z)) ∧
        (∀ z, Ψ (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) z) = zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (Ψ z)) ∧
        ∀ r : ℝ, 0 < r → ∀ z, Ψ ((r ^ (((m : ℝ) * χ.order + 2) / 2)) • z) = r • Ψ z) ∧
      (∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → (∀ z ∈ C1o cs χ m A, Ψ z ∈ Reg cs) ∧
        ∃ (a : B ≃ A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ), IsOpen O ∧ (∀ z ∈ C1o cs χ m A, vc cs (Ψ z) ∈ O) ∧ (∀ z ∈ O, ∃ e : Reg cs, vc cs e.1 = z) ∧
          (∀ e : Reg cs, vc cs e.1 ∈ O → IsFramem cs χ m u e ∧ (∀ i, (fun z => u z i) ∈ R e) ∧ ∀ f ∈ R e, ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * u z i) ∧
          ∀ ψ : Cl → ℝ, (∀ a ∈ A, 0 < ψ a) → ∀ i, u (vc cs (Ψ (toVC cs (∑ a ∈ A, ψ a • rv χ m false a)))) i = ψ (a i).1) ∧
      ∀ e : Reg cs, (∀ f ∈ R e, (f (vc cs e.1)).im = 0) → e.1 ∈ Ψ '' SETCMP.Cone1 cs χ st m := by
  obtain ⟨st', hst', R, Ψ, h1, h2, h3⟩ := thm_period (m := m) hM χ hm2
  obtain rfl := (star_unique hM χ).unique hst' hst
  exact ⟨R, Ψ, h1, h2.hol, h2, h3⟩

/-- **The real form exists and is unique**, for each finite irreducible `W`, each two-colouring and each `m ≥ 2`: there is one family `R` of the real flat functions near the regular points with `IsRl`. -/
theorem real_form (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 2 ≤ m) : ∃! R : Reg cs → Set ((B → ℂ) → ℂ), IsRl cs χ m R := by
  obtain ⟨st, -, R, Φ', hP⟩ := per_ex (m := m) hM χ hm2
  exact ⟨R, hP.real, fun R' h => real_uniq hM (by omega) h hP.real⟩

/-- **Theorem 6.2 without the hypothesis of a period map**: the objects exist, and the theorem holds for them. -/
theorem even_exists (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 2 ≤ m) (he : Even m) {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Φ' : VC cs ≃ₜ VC cs) (hP : IsPR cs χ st m R Φ'), (∃ q : B → MvPolynomial B ℂ, EVEN.IsQ cs χ m fun z i => eval z (q i)) ∧
      ∀ q : B → MvPolynomial B ℂ, (EVEN.IsQ cs χ m fun z i => eval z (q i)) → Z3EvPer.EvenConcl χ hM hm2 hst hP.hol q := by
  obtain ⟨R, Ψ, -, -, hP, -⟩ := period_map hM χ hm2 hst
  refine ⟨R, Ψ.symm, hP, ?_, fun q hQ => Z3EvPer.even_period χ hM hm2 hst he hP hQ⟩
  obtain ⟨Q, hQ⟩ := EV6Q.unitProof_QMAP B W M cs hM χ m (by omega) he
  obtain ⟨q, -, rfl⟩ := EVMIL.q_ex hQ
  exact ⟨q, hQ⟩

end flat

section conj

open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL

open MILROT N3REC HXP3T95HT PLDIH

open MvPolynomial (eval pderiv)

open Topology Function

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

set_option maxHeartbeats 1000000 in
/-- **Proposition 6.6 without the hypothesis of a period map** -/
theorem conj_exists {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : ∃ Φ' : VC cs ≃ₜ VC cs, EXTENDM.IsHolForm cs χ st m Φ' ∧ ∀
    (AC : MulAction (DG cs (m * χ.order + 2)) (B → ℂ)), IsCj cs (m * χ.order + 2) AC →
    (∀ g, ∀ z ∈ SETCMP.KC cs χ st m Φ', AC.smul g z ∈ SETCMP.KC cs χ st m Φ') ∧
    (∀ P₀ : MvPolynomial B ℂ, P₀.IsHomogeneous (m * χ.order + 2) → (∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀) → (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P₀).re) →
      ∃ P : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) P ∧ (∀ z, eval (MILROT.cjv z) P = (starRingEnd ℂ) (eval z P)) ∧ ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) ∧
    ∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P), (∀ z, eval (MILROT.cjv z) P = (starRingEnd ℂ) (eval z P)) → (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) →
      ∀ (s : Bool) (a : MulAction (DG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : IsDih χ m s a),
        letI := a; haveI : N3REC.GInv (DG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
        ∃ f : C(HXP3T95HT.R (MILROT.Kx χ m), hP.Lev), (∀ (g : DG cs (m * χ.order + 2)) t, (f (g • t)).1 = AC.smul g (f t).1) ∧
          ∃ f' : C(hP.Lev, HXP3T95HT.R (MILROT.Kx χ m)), (∀ w i (x y : hP.Lev), y.1 = AC.smul (w, DihedralGroup.r i) x.1 → f' y = ((w, DihedralGroup.r i) : DG cs (m * χ.order + 2)) • f' x) ∧
            (∃ H : C(unitInterval × HXP3T95HT.R (MILROT.Kx χ m), HXP3T95HT.R (MILROT.Kx χ m)), (∀ t, H (0, t) = f' (f t)) ∧ (∀ t, H (1, t) = t) ∧
              ∀ u w i t, H (u, ((w, DihedralGroup.r i) : DG cs (m * χ.order + 2)) • t) = ((w, DihedralGroup.r i) : DG cs (m * χ.order + 2)) • H (u, t)) ∧
            ∃ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = f (f' x)) ∧ (∀ x, H (1, x) = x) ∧
              ∀ u w i (x y : hP.Lev), y.1 = AC.smul (w, DihedralGroup.r i) x.1 → (H (u, y)).1 = AC.smul (w, DihedralGroup.r i) (H (u, x)).1 := by
  obtain ⟨R, Ψ, -, hH, -⟩ := period_map hM χ hm2 hst
  exact ⟨Ψ.symm, hH, fun AC hAC => dihall B W M cs hM χ m hm2 st hst Ψ.symm hH AC hAC⟩

end conj

section planes

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Fr1M Fr1Pl Fr1Q Z3Stage Z3Planes

open scoped ContinuousMap TensorProduct

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {m : ℕ}

section one

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- **Lemma 7.3 without the hypothesis of a period map** -/
theorem onezero_exists (hI : F16.IsIrreducible M) (χ : Bicolouring cs) (hm : 2 ≤ m) {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∃ Φ' : VC cs ≃ₜ VC cs, EXTENDM.IsHolForm cs χ st m Φ' ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ (H : Subgroup (GD χ m)), ds H = 2 → ∀
    (z : Face (Kp cs χ st m Φ' L H) → EH E H) (hz : ∀ F, z F ∈ F.1) (l : Face (Kp cs χ st m Φ' L H) → EH E H →ₗ[ℂ] ℂ) (hker : ∀ F, LinearMap.ker (l F) = Submodule.span ℂ {z F}) ,
    ∃ _ : Fintype (Face (Kp cs χ st m Φ' L H)), Fintype.card (Face (Kp cs χ st m Φ' L H)) = m * χ.order + 2 ∧ PolF (m * χ.order + 2) (fun x => ∏ F, l F x) ∧
      ∃ θ : EH E H → ℝ, ContinuousOn θ (Kp cs χ st m Φ' L H) ∧
        (∀ x ∈ Kp cs χ st m Φ' L H, ∏ F, l F x ≠ 0 ∧ ∏ F, l F x = (‖∏ F, l F x‖ : ℂ) * Complex.exp ((θ x : ℂ) * Complex.I)) ∧
        ∀ r : ℝ, 0 < r → ∀ x ∈ Kp cs χ st m Φ' L H, θ ((r : ℂ) • x) = θ x := by
  obtain ⟨R, Ψ, -, hH, -⟩ := period_map hI χ hm hst
  exact ⟨Ψ.symm, hH, fun E _ _ _ _ _ L hL H hd z hz l hker => lem_onezero hI hm hL H hd hst hH z hz l hker⟩

end one

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- **Lemma 7.4 without the hypothesis of a period map** -/
theorem special_exists (hI : F16.IsIrreducible M) (χ : Bicolouring cs) (hm : 2 ≤ m) {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∃ Φ' : VC cs ≃ₜ VC cs, EXTENDM.IsHolForm cs χ st m Φ' ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ H : Subgroup (GD χ m), Closed E H → dm E H = 2 → ∀ (x : E) (hs : SpL H x),
    (InX cs χ st m Φ' L x → (∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ y, y ≠ 0 → fderiv ℂ f y ≠ 0) → f x ≠ 0) ∧
      ∃ J : Subgroup (GD χ m), H < J ∧ Closed E J ∧ EH E J = Submodule.span ℂ {x}) ∧
    (¬ InX cs χ st m Φ' L x → ∀ (g : EH E H → ℂ) [Iv (Nq H) g], PolF (m * χ.order + 2) g → g ⟨x, hs.1⟩ = 0) := by
  obtain ⟨R, Ψ, -, hH, -⟩ := period_map hI χ hm hst
  exact ⟨Ψ.symm, hH, fun E _ _ _ _ _ L hL H hcl hd x hs => lem_special hI hm hL hcl hd hst hH hs⟩

/-- **Lemma 7.6 without the hypothesis of a period map** -/
theorem planestage_exists (hI : F16.IsIrreducible M) (χ : Bicolouring cs) (hm : 2 ≤ m) {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∃ Φ' : VC cs ≃ₜ VC cs, EXTENDM.IsHolForm cs χ st m Φ' ∧ ∀ (A : GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (_ : IsFull A) [GInv (GD χ m) (KA A)]
      (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ (f : E → ℂ) [Iv (GD χ m) f], PolF (m * χ.order + 2) f → (∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) →
      ∀ H : Subgroup (GD χ m), Closed E H → dm E H = 2 → ∀
    (hO : (∃ x ∈ EH E H, x ≠ 0 ∧ f x = 0 ∧ ¬ SpL H x) ∨
      ∀ x y : E, SpL H x → InX cs χ st m Φ' L x → SpL H y → InX cs χ st m Φ' L y → ∃ g ∈ Subgroup.normalizer (H : Set (GD χ m)), ∃ c : ℂ, c ≠ 0 ∧ g • x = c • y) ,
    StP E (Xc A) (Lv f) H := by
  obtain ⟨R, Ψ, -, hH, -⟩ := period_map hI χ hm hst
  exact ⟨Ψ.symm, hH, fun A hA _ E _ _ _ _ _ L hL f _ hf nd H cl hd hO => lem_planestage A hA hI hm hL hf nd cl hd hst hH hO⟩

end planes

section positive

open FOLDU SETCMP REDS THMRED F16 F18 PLZ1S

open Z3Flat (Sig IsRl)

open scoped RealInnerProductSpace

/-- **Theorem 8.1 without the hypothesis of a real form** (`m ≥ 3` odd, as printed) -/
theorem oddpos_exists {B W : Type} [Fintype B] [DecidableEq B] [Nonempty B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm3 : 3 ≤ m) (hm : Odd m) :
    ∃ R, IsRl cs χ m R ∧ (∀ R', IsRl cs χ m R' → R' = R) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Φ : Set E) (a : B → E), IsGram M a → IsRootSystem Φ → IsSimpleSystem Φ a → Irred (reflGroup Φ) →
      OddType B (fun i j => ⟪a i, a j⟫) →
      ∃ P : E × E → ℂ, IsForm ⊤ (m * χ.order + 2) P ∧ (∀ g ∈ reflGroup Φ, ∀ z : E × E, P (g z.1, g z.2) = P z) ∧
        ∀ x ∈ Sig cs χ m R, x ≠ 0 → 0 < (P (TC a x)).re := by
  obtain ⟨R, hR, hu⟩ := real_form (m := m) hM χ (by omega)
  exact ⟨R, hR, hu, fun E _ _ _ Φ a h1 h2 h3 h4 h5 => oddpos_sig B W M cs hM χ m hm R hR E Φ a h1 h2 h3 h4 h5⟩

/-- **Lemma 8.6 without the hypothesis of a real form** (`m ≥ 3` odd, as printed), with `c` a function of the colouring alone -/
theorem phases_exist :
    (∀ (n : ℕ) [Fact (4 ≤ n)] (m : ℕ), 3 ≤ m → Odd m → ∀ χ₀ : Fin n → Bool, THMRED.IsCol (fun i j => (CartanMatrix.D n i j : ℝ)) χ₀ →
      ∃ τ : ℂ, τ ≠ 0 ∧ ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W), IsIrreducible M → IsGram M (DNPOS.dv n) →
        ∀ χ : Bicolouring cs, χ.colour = χ₀ → ∃ R, IsRl cs χ m R ∧ (∀ R', IsRl cs χ m R' → R' = R) ∧
        ∀ x ∈ Sig cs χ m R, (fun k => τ * DNPOS.toC n (TC (DNPOS.dv n) x) k) ∈ PLZ1.PiSet n m) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ χ₀ : Fin r → Bool, THMRED.IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ₀ →
      ∃ c : ℂ, (c = 1 ∨ c = Complex.I) ∧ ∀ m : ℕ, 3 ≤ m → Odd m →
        ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin r)) (cs : CoxeterSystem M W), IsIrreducible M → IsGram M (ANPOS.aA (r := r)) →
        ∀ χ : Bicolouring cs, χ.colour = χ₀ → ∃ R, IsRl cs χ m R ∧ (∀ R', IsRl cs χ m R' → R' = R) ∧
        ∀ x ∈ Sig cs χ m R, ∀ (δ g : ℝ → ℂ) (s t : ℝ), PLZ1.IsPath (fun t => ∏ l, (t - ANPOS.cA r (TC ANPOS.aA x) l) ^ m) ∅ δ g s t →
          (∃ k, δ s = ANPOS.cA r (TC ANPOS.aA x) k) → (∃ k, δ t = ANPOS.cA r (TC ANPOS.aA x) k) → (c⁻¹ * PLZ1.val δ g s t).im = 0) := by
  obtain ⟨h1, h2⟩ := IntegralPhase.integral_phases
  refine ⟨fun n _ m hm3 hm χ₀ hχ => ?_, fun r hr χ₀ hχ => ?_⟩
  · obtain ⟨τ, h0, h⟩ := h1 n m hm χ₀ hχ
    refine ⟨τ, h0, fun W _ _ M cs hM hG χ hc => ?_⟩
    obtain ⟨R, hR, hu⟩ := real_form (m := m) hM χ (by omega)
    exact ⟨R, hR, hu, h W M cs hM hG χ hc R hR⟩
  · obtain ⟨c, h0, h⟩ := h2 r hr χ₀ hχ
    refine ⟨c, h0, fun m hm3 hm W _ _ M cs hM hG χ hc => ?_⟩
    obtain ⟨R, hR, hu⟩ := real_form (m := m) hM χ (by omega)
    exact ⟨R, hR, hu, h m hm W M cs hM hG χ hc R hR⟩

end positive

end MilnorFibres.PeriodExistence

end
