/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RootSign
public import MilnorFibres.ShortProofs.EvenConstruction
public import MilnorFibres.ShortProofs.EvenPeriodCone
public import Library.MilnorTools.LocClosed
public import Library.MilnorTools.ExistsPreMem

@[expose] public section

/-!
# Proposition 6.1

HAND PROOF

The proof of the paper on parking complexes and Milnor fibres of reflection groups, complete, in the notation of the paper.
Macros of the text below: \ip{a}{b} = <a, b>, \bk{a}{b} = <a | b>, \VC = V_C, \Kper = the period cone, \cM = the fan space, \cS = the local system of the flat functions, \Sig = Sigma^(m), \ii = i, \eps = epsilon, \pr = orthogonal projection, \St = star, \sh = shift by D.

For even $m$, (3.3) identifies the braid generators $T_i$ with $s_i$ under $\alpha_j\mapsto q_j$. Thus monodromy factors through $W$, so $q=\sum_jq_j\omega_j$ is single-valued on $\Vreg$, with $q\circ s_i=T_iq=s_iq$. The finitely many sector closures give local boundedness by Lemma 3.1, hence holomorphic extension to $\VC$. By (3.2) only degree $\kappa$ occurs in the Taylor series at zero. Its coefficients are real since the basis $q_j$ of $\cS_\R$ is real-valued on $C$.

Lemma 3.2 on open walls and equivariance give $b^{m+1}\mid b\circ q$. The rows of $dq$ are independent on $\Vreg$ by (3.2) and uniqueness for (3.1).

For $x\in\VC$ put $Y_x=\bigcap_{b(x)=0}\ker b$. For constant $v\in Y_x$ let $\delta_j$ be the determinant of $dq$ with column $j$ replaced by $v$. Taking $b$ as first target coordinate gives a row $d(b\circ q)$ divisible by $b^m$, even after replacement if $b(x)=0$, since $b(v)=0$. Thus by coprimality and degree $n(\kappa-1)=mnh/2$,
\[
\det(dq)=c\prod_b b^m\quad(c\ne0),\qquad
\prod_{b(x)=0}b^m\mid\delta_j .
\]
In Cramer's formula $(dq)^{-1}v=(\delta_j)_j/\det(dq)$ all incident mirror factors therefore cancel \emph{before evaluation at $x$}. The resulting holomorphic field gives a preimage of $v$ at $x$. Averaging over $\langle s_b\mid b(x)=0\rangle$ projects onto $Y_x$ and commutes with $dq_x$ by equivariance. Hence
\begin{equation}
dq_x\ \text{ maps $Y_x$ bijectively onto $Y_x$.}
\end{equation}
Since $x\in Y_x$ and $dq_x(x)=\kappa q(x)$, only $0$ maps to $0$. Homogeneity and the positive minimum of $|q|$ on the unit sphere give properness.

Finally use the charts of Appendix A.5. On the connected regular interior of each $\St(A)$, $q\circ\Psi=L_AQ^A$ for a constant real invertible matrix $L_A$, since both coordinate systems are real flat bases by the proof of Theorem 3.5. This equality extends by continuity to $\St(A)$, which $Q^A$ maps homeomorphically onto $(\R_{\ge0}+\ii\R)^A$, taking $\overline{C_1(A)^\circ}$ onto $\R_{\ge0}^A$. These finitely many stars cover $\cM$, giving finite fibres and $q^{-1}(V)=\Psi(C_1)$, as required.

The same proof step by step, with the names of the Lean lemmas:

(a) For even `m` the half turns act on the `q_j` as the simple reflections on the `α_j`; so `q = ∑ q_j ω_j` is single-valued on the regular set, equivariant, and extends to a polynomial map with real coefficients, homogeneous of degree `κ`. (b) `b^{m+1}` divides `b ∘ q` (`EvenConstruction.dvd_wall`). Step (a) is `EvenConstruction.q_construct`.
(c) Fix `x`, let `Y_x` be the intersection of the mirrors through `x`, `v ∈ Y_x`, and let `δ_j` be the determinant of `dq` with column `j` replaced by `v`. The row `d(b ∘ q)` is divisible by `b^m` (`row_dvd`), and after the replacement also, if `b(x) = 0`, because `b(v) = 0` (`det_dvd'`). By coprimality and the
degree `n(κ-1) = mnh/2`, `det(dq) = c ∏ b^m`, `c ≠ 0` (`det_eq`), and `∏_{b(x)=0} b^m | δ_j`. (d) In Cramer's formula the mirror factors through `x` cancel before the evaluation at `x`, so `v` has a preimage under `dq_x` (`cramer`). The mean over the group of the reflections in the mirrors through `x` is in `Y_x` and commutes with
`dq_x`. So `dq_x` maps `Y_x` bijectively onto `Y_x` (`Yx_bij`). (e) `x ∈ Y_x` and `dq_x(x) = κ q(x)`; so `q(x) = 0` only for `x = 0` (`zero_only`). (f) `K = {x ≠ 0 : q(x) ∈ V}` by the charts of the fan: on each star `q ∘ Ψ = L_A Q^A` with a real invertible matrix `L_A` (`EvenPeriodCone.star_linear`, `cone_new`).

FIDELITY STATEMENT

The statement of the paper:

Let $m\ge2$ be even, $\kappa=mh/2+1$. There is a $W$-equivariant polynomial map $q\colon\VC\to\VC$, homogeneous of degree $\kappa$ and real on $V$, such that the real flat functions of level $m$ are the functions $\ip a{q(x)}$, $a\in V$. For each root $b$ the polynomial $b^{m+1}$ divides $b\circ q$, and $\det(dq)$ is a nonzero constant times $\prod_bb^m$. Moreover
\[
\Kper=\{x\in\VC\setminus\{0\}:q(x)\in V\},\qquad q(x)=0\ \text{ only for }x=0 .
\]

The Lean statement:

Notation: coordinates of `V_ℂ` are those in the simple roots, `q = (q_i)`, `pr M u z` is `⟨u, z⟩`; `IsSolm` is a flat germ; "real" is: real on `V` near a real regular point; the product is over the positive roots, one for each mirror; roots have length 1. `K` is the period cone of
the period map `Φ'` that the theorem gives.
WHAT IS USED. Step (a) and step (b) are proved in the file EvenConstruction from Lemma 3.2 with its half turns (3.3), step (f) in the module EvenPeriodCone from the charts of Appendix A.5 and Theorem 3.5, and (c), (d), (e) here. From the library come: Lemma 3.2 and Theorem 3.5 in their proved forms,
the polynomial continuation of the flat functions of an even level, and general lemmas. The passage from complex to real flat functions (`real_solutions`, with `form_onto`, `flat_real`) is proved here. Not in the Lean statement: the sentence of the proof on finite fibres and properness, which the proposition does not state.
-/
noncomputable section
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open MvPolynomial (eval pderiv X C)
open SOLM (IsSolm)
open Topology Module
open scoped ComplexConjugate RealInnerProductSpace Matrix
attribute [local instance] FLATFORM.fin_refl
namespace MilnorFibres.EvenMap

section A
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the matrix of `dq` -/
def Jm (q : B → MvPolynomial B ℂ) : Matrix B B (MvPolynomial B ℂ) := Matrix.of fun i j => pderiv j (q i)

/-- a power that divides one combination of the rows, with constant coefficients not all zero, divides the determinant -/
theorem dvd_det {R : Type} [CommRing R] [Algebra ℂ R] (N : Matrix B B R) (c : B → ℂ) {i₀ : B} (hc : c i₀ ≠ 0) (p : R) (h : ∀ j, p ∣ ∑ i, algebraMap ℂ R (c i) * N i j) : p ∣ N.det := by
  choose r hr using h
  have h1 : (N.updateRow i₀ (∑ i, algebraMap ℂ R (c i) • N i)).det = algebraMap ℂ R (c i₀) * N.det := by
    rw [Matrix.det_updateRow_sum]; rfl
  have h2 : (∑ i, algebraMap ℂ R (c i) • N i) = p • r := by
    funext j; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]; exact hr j
  rw [h2, Matrix.det_updateRow_smul] at h1
  have h3 : N.det = p * (algebraMap ℂ R (c i₀)⁻¹ * (N.updateRow i₀ r).det) := by
    rw [mul_left_comm, h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  exact h3 ▸ dvd_mul_right _ _

theorem pr_ne (cs : CoxeterSystem M W) {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs) : pr M u ≠ 0 := fun h => by
  have h1 := CLHREAL.pr_cv (M := M) u u
  rw [NFORM.one_PR cs hu, h] at h1; simp at h1

theorem pr_exp (u : B →₀ ℝ) (z : B → ℂ) : pr M u z = ∑ i, pr M u (Pi.single i 1) * z i := by
  conv_lhs => rw [show z = ∑ i, z i • (Pi.single i 1 : B → ℂ) by funext k; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- the row `d(b ∘ q)` is divisible by `b^m` -/
theorem row_dvd {q : B → MvPolynomial B ℂ} {u : B →₀ ℝ} (h : NFEXP.lf (pr M u) ^ (m + 1) ∣ ∑ i, C (pr M u (Pi.single i 1)) * q i) (j : B) :
    NFEXP.lf (pr M u) ^ m ∣ ∑ i, algebraMap ℂ (MvPolynomial B ℂ) (pr M u (Pi.single i 1)) * pderiv j (q i) := by
  obtain ⟨r, hr⟩ := h
  have h1 := congrArg (pderiv j) hr
  rw [map_sum, Derivation.leibniz, Derivation.leibniz_pow] at h1
  simp only [MvPolynomial.pderiv_C_mul] at h1
  rw [MvPolynomial.algebraMap_eq, h1]
  refine dvd_add ?_ ?_
  · rw [smul_eq_mul, pow_succ, mul_assoc]; exact dvd_mul_right _ _
  · rw [Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul]
    exact ⟨r * (((m + 1 : ℕ) : MvPolynomial B ℂ) * pderiv j (NFEXP.lf (pr M u))), by ring⟩

theorem det_dvd {u : B →₀ ℝ} {q : B → MvPolynomial B ℂ} (hu : u ∈ CLHREAL.PR cs) (h : NFEXP.lf (pr M u) ^ (m + 1) ∣ ∑ i, C (pr M u (Pi.single i 1)) * q i) :
    NFEXP.lf (pr M u) ^ m ∣ (Jm q).det := by
  obtain ⟨i₀, hi⟩ := NFEXP.lf_ne (pr_ne cs hu)
  exact dvd_det (Jm q) (fun i => pr M u (Pi.single i 1)) hi _ (row_dvd h)

/-- after the replacement of a column by a constant vector `v` with `b(v) = 0` the row stays divisible -/
theorem det_dvd' {u : B →₀ ℝ} {q : B → MvPolynomial B ℂ} (hu : u ∈ CLHREAL.PR cs) (h : NFEXP.lf (pr M u) ^ (m + 1) ∣ ∑ i, C (pr M u (Pi.single i 1)) * q i) {v : B → ℂ} (hv : pr M u v = 0) (j₀ : B) :
    NFEXP.lf (pr M u) ^ m ∣ ((Jm q).updateCol j₀ fun i => C (v i)).det := by
  obtain ⟨i₀, hi⟩ := NFEXP.lf_ne (pr_ne cs hu)
  refine dvd_det _ (fun i => pr M u (Pi.single i 1)) hi _ fun j => ?_
  by_cases hj : j = j₀
  · subst hj
    simp only [Matrix.updateCol_self]
    have : ∑ i, algebraMap ℂ (MvPolynomial B ℂ) (pr M u (Pi.single i 1)) * C (v i) = 0 := by
      simp only [MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul, ← map_sum]
      rw [← pr_exp, hv, map_zero]
    rw [this]; exact dvd_zero _
  · simp only [Matrix.updateCol_ne hj]
    exact row_dvd h j

theorem rel_prime (cs : CoxeterSystem M W) (m : ℕ) : ((CLHREAL.PR cs : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)).Pairwise (Function.onFun IsRelPrime fun u => NFEXP.lf (pr M u) ^ m) := by
  intro u hu u' hu' hne
  refine IsRelPrime.pow ?_
  refine ((NFEXP.lf_irr (pr_ne cs hu)).isRelPrime_iff_not_dvd).2 fun hd => ?_
  obtain ⟨r, hr⟩ := hd
  obtain ⟨x, h1, h2⟩ := NFORM.prop_PR cs hu hu' hne
  have := congrArg (eval x) hr
  rw [map_mul, NFEXP.eval_lf, NFEXP.eval_lf, h1, zero_mul] at this
  exact h2 this

/-- the number of the positive roots is `nh/2` -/
theorem card_PR (hM : F16.IsIrreducible M) (χ : Bicolouring cs) : 2 * (CLHREAL.PR cs).card = Fintype.card B * χ.order := by
  classical
  have h1 := F26.coxnum cs hM ⟨χ.colour, χ.comm⟩
  have h2 : F26.roots cs = ((CLHREAL.PR cs ∪ (CLHREAL.PR cs).image fun u => -u : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) := by
    have neg_root : ∀ u ∈ roots cs, -u ∈ roots cs := by
      rintro _ ⟨w, i, rfl⟩
      refine ⟨w * cs.simple i, i, ?_⟩
      rw [map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self, ← map_neg]
      congr 1; module
    ext u
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hu
      have hu' : u ∈ roots cs := hu
      rcases EVFREE.root_sign hu' with h | h
      · exact Or.inl ((CLHREAL.mem_PR cs).2 ⟨hu', h⟩)
      · exact Or.inr ⟨-u, (CLHREAL.mem_PR cs).2 ⟨neg_root u hu', h⟩, neg_neg u⟩
    · rintro (h | ⟨v, hv, rfl⟩)
      · exact ((CLHREAL.mem_PR cs).1 h).1
      · exact neg_root v ((CLHREAL.mem_PR cs).1 hv).1
  rw [h2, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ neg_injective] at h1
  · rw [two_mul]; exact h1
  · rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu'
    have h3 := ((CLHREAL.mem_PR cs).1 hu).2
    have h4 := ((CLHREAL.mem_PR cs).1 hv).2
    have h5 : v = 0 := by
      ext i
      have e1 := h3 i; have e2 := h4 i
      rw [Finsupp.neg_apply] at e1
      exact le_antisymm (by simpa using e1) e2
    have h6 := NFORM.one_PR cs hv
    rw [h5, map_zero] at h6
    exact zero_ne_one h6

theorem fd (q : B → MvPolynomial B ℂ) (z v : B → ℂ) (i : B) : fderiv ℂ (fun z i => eval z (q i)) z v i = ∑ k, eval z (pderiv k (q i)) * v k := by
  have h1 : HasFDerivAt (fun z i => eval z (q i)) (ContinuousLinearMap.pi fun i => ∑ k, eval z (pderiv k (q i)) • (ContinuousLinearMap.proj k : (B → ℂ) →L[ℂ] ℂ)) z :=
    hasFDerivAt_pi.2 fun i => NFEXP.hasFD (q i) z
  rw [h1.fderiv]
  simp [_root_.sum_apply]

theorem apos_roots {u : B →₀ ℝ} (h : u ∈ aPos cs) : u ∈ roots cs := by
  rcases (F16.mem_aPos cs u).1 h with h | h
  · exact h.1
  · obtain ⟨i, rfl⟩ := h
    exact (CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs (CLSOL.simple_RR cs i))

theorem lf_hom (l : (B → ℂ) →L[ℂ] ℂ) : (NFEXP.lf l).IsHomogeneous 1 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have := (MvPolynomial.isHomogeneous_C B (l (Pi.single i 1))).mul (MvPolynomial.isHomogeneous_X ℂ i)
  rwa [zero_add] at this

theorem lf_ne0 (cs : CoxeterSystem M W) {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs) : NFEXP.lf (pr M u) ≠ 0 := (NFEXP.lf_irr (pr_ne cs hu)).ne_zero

/-- the determinant of `dq`, by divisibility and degree -/
theorem det_eq (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) :
    ∃ c : ℂ, c ≠ 0 ∧ (Jm q).det = C c * ∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u) ^ m := by
  have h1 : ∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u) ^ m ∣ (Jm q).det :=
    Finset.prod_dvd_of_isRelPrime (rel_prime cs m) fun u hu => det_dvd hu (EvenConstruction.dvd_wall hM hm he hQ ((CLHREAL.mem_PR cs).1 hu).1)
  obtain ⟨r, hr⟩ := h1
  have hdet : (Jm q).det.IsHomogeneous (Fintype.card B * (m / 2 * χ.order)) := by
    rw [Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
    have h2 : (∏ i, Jm q (σ i) i).IsHomogeneous (∑ _i : B, m / 2 * χ.order) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => (hq (σ i)).pderiv
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · rwa [one_smul]
    · rw [Units.neg_smul, one_smul]; exact h2.neg
  have hprod : (∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u) ^ m).IsHomogeneous (Fintype.card B * (m / 2 * χ.order)) := by
    have h2 : (∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u) ^ m).IsHomogeneous (∑ _u ∈ CLHREAL.PR cs, 1 * m) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun u _ => (lf_hom _).pow m
    rw [Finset.sum_const, smul_eq_mul, one_mul] at h2
    obtain ⟨k, rfl⟩ := he
    have h3 := card_PR (cs := cs) hM χ
    have h4 : (k + k) / 2 = k := by omega
    rw [h4]
    have h5 : (CLHREAL.PR cs).card * (k + k) = Fintype.card B * (k * χ.order) := by nlinarith
    rwa [h5] at h2
  -- the quotient is a constant
  have hd0 : (Jm q).det ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ : ∃ z, z ∈ EVEN.Rg cs := by
      by_contra hc
      push Not at hc
      have h2 : ∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u) = 0 := by
        refine NCL.pext fun z => ?_
        have h3 := hc z
        simp only [EVEN.Rg, Set.mem_setOf_eq, not_forall, not_not] at h3
        obtain ⟨u, hu, h4⟩ := h3
        rw [map_prod, map_zero]
        refine Finset.prod_eq_zero (i := u.1) ((CLHREAL.mem_PR cs).2 ⟨?_, hu⟩) (by rw [NFEXP.eval_lf, h4])
        exact apos_roots u.2
      obtain ⟨u, hu, h3⟩ := Finset.prod_eq_zero_iff.1 h2
      exact lf_ne0 cs hu h3
    obtain ⟨e, he⟩ := (hQ.inv z).2 hz
    have h2 : (Matrix.of fun i k => eval z (pderiv k (q i)) : Matrix B B ℂ).det = 0 := by
      have h3 := congrArg (eval z) h0
      rw [map_zero, RingHom.map_det] at h3; exact h3
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h2
    refine hv (e.injective ?_)
    rw [map_zero]
    have h4 : (e : (B → ℂ) →L[ℂ] (B → ℂ)) v = 0 := by rw [he]; funext i; rw [fd]; exact congrFun hv0 i
    exact h4
  have hP0 : ∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u) ^ m ≠ 0 := fun h => hd0 (by rw [hr, h, zero_mul])
  have hr0 : r ≠ 0 := fun h => hd0 (by rw [hr, h, mul_zero])
  have hrh : r.totalDegree = 0 := by
    have h2 := MvPolynomial.totalDegree_mul_of_isDomain hP0 hr0
    rw [← hr, hdet.totalDegree hd0, hprod.totalDegree hP0] at h2
    omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hrh
  refine ⟨r.coeff 0, fun h => hr0 (by rw [hrh, h, map_zero]), ?_⟩
  rw [hr, mul_comm]; congr 1

/-- `Y_x`, the intersection of the mirrors through `x` -/
def Yx (cs : CoxeterSystem M W) (x : B → ℂ) : Set (B → ℂ) := {v | ∀ u ∈ CLHREAL.PR cs, pr M u x = 0 → pr M u v = 0}

/-- Proposition 6.1 -/
theorem cramerP (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i))
    (x : B → ℂ) : ∃ E : MvPolynomial B ℂ, eval x E ≠ 0 ∧ ∀ v ∈ Yx cs x, ∃ ε : B → MvPolynomial B ℂ, ∀ z, fderiv ℂ (fun z i => eval z (q i)) z (fun j => eval z (ε j)) = eval z E • v := by
  classical
  obtain ⟨c, hc, hdet⟩ := det_eq hM hm he hq hQ
  let S := (CLHREAL.PR cs).filter fun u => pr M u x = 0
  let S' := (CLHREAL.PR cs).filter fun u => ¬ pr M u x = 0
  let A : MvPolynomial B ℂ := ∏ u ∈ S, NFEXP.lf (pr M u) ^ m
  let E : MvPolynomial B ℂ := ∏ u ∈ S', NFEXP.lf (pr M u) ^ m
  have hAE : (Jm q).det = A * (C c * E) := by
    rw [hdet, ← Finset.prod_filter_mul_prod_filter_not (CLHREAL.PR cs) fun u => pr M u x = 0]; ring
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (lf_ne0 cs (Finset.mem_filter.1 hu).1)
  have hE : c * eval x E ≠ 0 := by
    refine mul_ne_zero hc ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun u hu => ?_
    rw [map_pow, NFEXP.eval_lf]; exact pow_ne_zero _ (Finset.mem_filter.1 hu).2
  refine ⟨C c * E, by rw [map_mul, MvPolynomial.eval_C]; exact hE, fun v hv => ?_⟩
  have h1 : ∀ j, A ∣ ((Jm q).updateCol j fun i => C (v i)).det := fun j =>
    Finset.prod_dvd_of_isRelPrime ((rel_prime cs m).mono fun u hu => (Finset.mem_filter.1 hu).1) fun u hu => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hu
      exact det_dvd' h2 (EvenConstruction.dvd_wall hM hm he hQ ((CLHREAL.mem_PR cs).1 h2).1) (hv u h2 h3) j
  choose ε hε using h1
  have h2 : ∀ i, ∑ j, pderiv j (q i) * ε j = C c * E * C (v i) := by
    intro i
    have h3 := congrFun (Matrix.mulVec_cramer (Jm q) fun i => C (v i)) i
    rw [Pi.smul_apply, smul_eq_mul, hAE] at h3
    have h4 : (Jm q *ᵥ (Jm q).cramer fun i => C (v i)) i = A * ∑ j, pderiv j (q i) * ε j := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.cramer_apply, hε j]; change pderiv j (q i) * _ = _; ring
    rw [h4, mul_assoc] at h3
    exact mul_left_cancel₀ hA0 h3
  refine ⟨ε, fun z => ?_⟩
  funext i
  rw [Pi.smul_apply, fd]
  have h3 := congrArg (eval z) (h2 i)
  simp only [map_sum, map_mul, MvPolynomial.eval_C] at h3
  rw [h3, smul_eq_mul, map_mul, MvPolynomial.eval_C]

theorem cramer (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i))
    {x v : B → ℂ} (hv : v ∈ Yx cs x) : ∃ w : B → ℂ, fderiv ℂ (fun z i => eval z (q i)) x w = v := by
  obtain ⟨E, hE, h⟩ := cramerP hM hm he hq hQ x
  obtain ⟨ε, h1⟩ := h v hv
  exact ⟨(eval x E)⁻¹ • fun j => eval x (ε j), by rw [map_smul, h1, smul_smul, inv_mul_cancel₀ hE, one_smul]⟩

theorem ew (g : W) (z : B → ℂ) : CLHREAL.wC cs g z = EVEN.wC cs g z := by simp [EVEN.wC, CLHREAL.wC]

theorem dq_equi {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) {g : W} {x : B → ℂ} (hg : CLHREAL.wC cs g x = x) (v : B → ℂ) :
    fderiv ℂ (fun z i => eval z (q i)) x (CLHREAL.wC cs g v) = CLHREAL.wC cs g (fderiv ℂ (fun z i => eval z (q i)) x v) := by
  set Q : (B → ℂ) → B → ℂ := fun z i => eval z (q i) with hQd
  have hd : ∀ y, HasFDerivAt Q (fderiv ℂ Q y) y := fun y => (hQ.ana y).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun z => Q (CLHREAL.wC cs g z)) ((fderiv ℂ Q x).comp (CLHREAL.wC cs g)) x := by
    have h2 := hd (CLHREAL.wC cs g x)
    rw [hg] at h2
    have h3 : HasFDerivAt Q (fderiv ℂ Q x) (CLHREAL.wC cs g x) := by rw [hg]; exact h2
    exact h3.comp x (CLHREAL.wC cs g).hasFDerivAt
  have h2 : HasFDerivAt (fun z => CLHREAL.wC cs g (Q z)) ((CLHREAL.wC cs g).comp (fderiv ℂ Q x)) x := (CLHREAL.wC cs g).hasFDerivAt.comp x (hd x)
  have h3 : (fun z => Q (CLHREAL.wC cs g z)) = fun z => CLHREAL.wC cs g (Q z) := funext fun z => by rw [ew, ew]; exact hQ.equi g z
  rw [h3] at h1
  exact congrArg (fun T : (B → ℂ) →L[ℂ] (B → ℂ) => T v) (h1.unique h2)

/-- a vector fixed by the reflection in `u` lies in its mirror -/
theorem mir_of_fix {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs) {v : B → ℂ} (h : CLHREAL.wC cs (rootRefl cs u) v = v) : pr M u v = 0 := by
  rw [NFORM.wC_refl cs hu, sub_eq_self] at h
  have h1 := congrArg (pr M u) h
  rw [map_smul, CLHREAL.pr_cv, NFORM.one_PR cs hu, map_zero, smul_eq_mul, Complex.ofReal_one, mul_one] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

theorem fix_of_mir {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs) {v : B → ℂ} (h : pr M u v = 0) : CLHREAL.wC cs (rootRefl cs u) v = v := by
  rw [NFORM.wC_refl cs hu, h, mul_zero, zero_smul, sub_zero]

/-- Proposition 6.1 -/
theorem Yx_bij (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i))
    (x : B → ℂ) : Set.BijOn (fderiv ℂ (fun z i => eval z (q i)) x) (Yx cs x) (Yx cs x) := by
  classical
  have := Fintype.ofFinite W
  set A := fderiv ℂ (fun z i => eval z (q i)) x with hA
  have hx : x ∈ Yx cs x := fun u _ h => h
  have hmaps : Set.MapsTo A (Yx cs x) (Yx cs x) := fun v hv u hu h => by
    refine mir_of_fix hu ?_
    rw [hA, ← dq_equi hQ (fix_of_mir hu h), fix_of_mir hu (hv u hu h)]
  have hsurj : Set.SurjOn A (Yx cs x) (Yx cs x) := by
    intro v hv
    obtain ⟨w, hw⟩ := cramer hM hm he hq hQ hv
    let H : Subgroup W := Subgroup.closure {g | ∃ u ∈ CLHREAL.PR cs, pr M u x = 0 ∧ g = rootRefl cs u}
    have hH : ∀ g ∈ H, ∀ y ∈ Yx cs x, CLHREAL.wC cs g y = y := by
      intro g hg y hy
      induction hg using Subgroup.closure_induction with
      | mem g hg => obtain ⟨u, hu, h, rfl⟩ := hg; exact fix_of_mir hu (hy u hu h)
      | one => exact CLHREAL.wC_one cs y
      | mul g g' _ _ h1 h2 => rw [CLHREAL.wC_mul cs, h2, h1]
      | inv g _ h1 => conv_lhs => rw [← h1]
                      rw [← CLHREAL.wC_mul cs, inv_mul_cancel]; exact CLHREAL.wC_one cs y
    have hN : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    let w' : B → ℂ := (Fintype.card H : ℂ)⁻¹ • ∑ g : H, CLHREAL.wC cs g.1 w
    refine ⟨w', fun u hu h => mir_of_fix hu ?_, ?_⟩
    · let g₀ : H := ⟨rootRefl cs u, Subgroup.subset_closure ⟨u, hu, h, rfl⟩⟩
      change CLHREAL.wC cs g₀.1 w' = w'
      rw [map_smul, map_sum]
      congr 1
      rw [← Equiv.sum_comp (Equiv.mulLeft g₀) fun g : H => CLHREAL.wC cs g.1 w]
      exact Finset.sum_congr rfl fun g _ => (CLHREAL.wC_mul cs g₀.1 g.1 w).symm
    · rw [map_smul, map_sum]
      have h1 : ∀ g : H, A (CLHREAL.wC cs g.1 w) = v := fun g => by
        rw [hA, dq_equi hQ (hH g.1 g.2 x hx), ← hA, hw, hH g.1 g.2 v hv]
      simp only [h1, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN, one_smul]
  refine ⟨hmaps, ?_, hsurj⟩
  let Y : Submodule ℂ (B → ℂ) :=
    { carrier := Yx cs x
      add_mem' := fun ha hb u hu h => by rw [map_add, ha u hu h, hb u hu h, add_zero]
      zero_mem' := fun u _ _ => map_zero _
      smul_mem' := fun c a ha u hu h => by rw [map_smul, ha u hu h, smul_zero] }
  let T : Y →ₗ[ℂ] Y := A.toLinearMap.restrict hmaps
  have hT : Function.Surjective T := fun ⟨v, hv⟩ => by
    obtain ⟨w, hw, h⟩ := hsurj hv
    exact ⟨⟨w, hw⟩, Subtype.ext h⟩
  have hTi := LinearMap.injective_iff_surjective.2 hT
  intro a ha b hb hab
  exact congrArg Subtype.val (hTi (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Subtype.ext hab))

/-- `q(x) = 0` only for `x = 0` -/
theorem zero_only (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i))
    {x : B → ℂ} (h : ∀ i, eval x (q i) = 0) : x = 0 := by
  have h1 : fderiv ℂ (fun z i => eval z (q i)) x x = 0 := by
    funext i
    rw [fd]
    have h2 := congrArg (eval x) (hq i).sum_X_mul_pderiv
    rw [map_sum, map_nsmul, h i, smul_zero] at h2
    rw [Pi.zero_apply, ← h2]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, MvPolynomial.eval_X, mul_comm]
  exact (Yx_bij hM hm he hq hQ x).injOn (fun u _ h => h) (fun u _ _ => map_zero _) (by rw [h1, map_zero])
end A

section Real
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- each real linear form on `V` is `x ↦ ⟨u, x⟩` for one vector `u` -/
theorem form_onto (cs : CoxeterSystem M W) (c : B → ℝ) : ∃ u : B →₀ ℝ, ∀ z : B → ℂ, pr M u z = ∑ i, (c i : ℂ) * z i := by
  let L : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => (F16.CoxeterMatrix.geometricForm M).flip (simpleRoot i)
  have hL : ∀ u i, L u i = F16.CoxeterMatrix.geometricForm M u (simpleRoot i) := fun u i => rfl
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
    by_contra h0
    have h1 := F16.Glue.geometricForm_pos cs u h0
    have h2 : u = ∑ b, u b • (simpleRoot b : B →₀ ℝ) := by
      conv_lhs => rw [← Finsupp.univ_sum_single u]
      exact Finset.sum_congr rfl fun b _ => by simp [simpleRoot]
    have h3 : F16.CoxeterMatrix.geometricForm M u u = 0 := by
      conv_lhs => arg 2; rw [h2]
      rw [map_sum]
      exact Finset.sum_eq_zero fun b _ => by rw [map_smul, ← hL, hu]; simp
    exact h1.ne' h3
  have hs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hi
  obtain ⟨u, hu⟩ := hs c
  refine ⟨u, fun z => ?_⟩
  simp only [pr, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [← hL, hu]

/-- the values of the flat map at real points are real -/
theorem flat_real {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) (v : B → ℝ) (i : B) : (eval (EVEN.rc v) (q i)).im = 0 := by
  have h1 := congrFun (hQ.real (EVEN.rc v)) i
  have h2 : (fun i => (starRingEnd ℂ) (EVEN.rc v i)) = EVEN.rc v := funext fun i => Complex.conj_ofReal _
  rw [h2] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

theorem real_solutions {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) (v₀ : B → ℝ) (h0 : EVEN.rc v₀ ∈ EVEN.Rg cs) (f : (B → ℂ) → ℂ) :
    (IsSolm cs χ m f (EVEN.rc v₀) ∧ ∀ᶠ v in 𝓝 v₀, (f (EVEN.rc v)).im = 0) ↔ ∃ u : B →₀ ℝ, ∀ᶠ z in 𝓝 (EVEN.rc v₀), f z = pr M u fun i => eval z (q i) := by
  have hrc : Continuous (EVEN.rc : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc⟩ := (hQ.sol _ h0 f).1 h1
    have h3 : ∀ᶠ v in 𝓝 v₀, ∑ i, ((c i).im : ℂ) * eval (EVEN.rc v) (q i) = 0 := by
      filter_upwards [h2, hrc.continuousAt.eventually hc] with v h4 h5
      rw [h5, Complex.im_sum] at h4
      have h6 : ∀ i, eval (EVEN.rc v) (q i) = ((eval (EVEN.rc v) (q i)).re : ℂ) := fun i => Complex.ext rfl (by rw [flat_real hQ]; exact (Complex.ofReal_im _).symm)
      have h7 : ∑ i, (c i).im * (eval (EVEN.rc v) (q i)).re = 0 := by
        rw [← h4]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.mul_im, flat_real hQ]; ring
      rw [← Complex.ofReal_zero, ← h7, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_mul, ← h6]
    -- the derivative of the combination with the imaginary parts is 0
    let Q : (B → ℂ) → B → ℂ := fun z i => eval z (q i)
    have hd : HasFDerivAt Q (fderiv ℂ Q (EVEN.rc v₀)) (EVEN.rc v₀) := (hQ.ana _).differentiableAt.hasFDerivAt
    let l : (B → ℂ) →L[ℂ] ℂ := ∑ i, ((c i).im : ℂ) • ContinuousLinearMap.proj i
    have hl : ∀ z, l z = ∑ i, ((c i).im : ℂ) * z i := fun z => by simp [l, ContinuousLinearMap.sum_apply]
    have hg : HasFDerivAt (fun z => l (Q z)) (l.comp (fderiv ℂ Q (EVEN.rc v₀))) (EVEN.rc v₀) := l.hasFDerivAt.comp _ hd
    have h8 : ∀ j, l (fderiv ℂ Q (EVEN.rc v₀) (Pi.single j 1)) = 0 := fun j => by
      have a1 : HasDerivAt (fun t : ℝ => EVEN.rc v₀ + (t : ℂ) • (Pi.single j 1 : B → ℂ)) (Pi.single j 1) 0 := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const (Pi.single j 1 : B → ℂ)).const_add (EVEN.rc v₀)
        simpa using this
      have a2 : HasDerivAt (fun t : ℝ => l (Q (EVEN.rc v₀ + (t : ℂ) • (Pi.single j 1 : B → ℂ)))) (l (fderiv ℂ Q (EVEN.rc v₀) (Pi.single j 1))) 0 := by
        have hg' : HasFDerivAt (fun z => l (Q z)) ((l.comp (fderiv ℂ Q (EVEN.rc v₀))).restrictScalars ℝ) (EVEN.rc v₀ + ((0 : ℝ) : ℂ) • (Pi.single j 1 : B → ℂ)) := by
          rw [Complex.ofReal_zero, zero_smul, add_zero]; exact hg.restrictScalars ℝ
        exact hg'.comp_hasDerivAt 0 a1
      have a3 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), l (Q (EVEN.rc v₀ + (t : ℂ) • (Pi.single j 1 : B → ℂ))) = 0 := by
        have b1 : ContinuousAt (fun t : ℝ => v₀ + t • (Pi.single j 1 : B → ℝ)) 0 := by fun_prop
        have b2 := b1.eventually (p := fun v => ∑ i, ((c i).im : ℂ) * eval (EVEN.rc v) (q i) = 0) (by simpa using h3)
        filter_upwards [b2] with t ht
        rw [hl, ← ht]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        have : (EVEN.rc v₀ + (t : ℂ) • (Pi.single j 1 : B → ℂ)) = EVEN.rc (v₀ + t • (Pi.single j 1 : B → ℝ)) := by
          funext k
          by_cases h : k = j
          · subst h; simp [EVEN.rc]
          · simp [EVEN.rc, h]
        rw [← this]
      exact (a2.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ)) (by filter_upwards [a3] with t ht; exact ht.symm)).unique (hasDerivAt_const _ _)
    have h9 : ∀ y, l (fderiv ℂ Q (EVEN.rc v₀) y) = 0 := fun y => by
      have : y = ∑ j, y j • (Pi.single j 1 : B → ℂ) := by funext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [this, map_sum, map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_smul, map_smul, h8, smul_zero]
    have hI : (fderiv ℂ Q (EVEN.rc v₀)).IsInvertible := (hQ.inv _).2 h0
    obtain ⟨e, he⟩ := hI
    have hc0 : ∀ i, (c i).im = 0 := fun i => by
      have h10 := h9 (e.symm (Pi.single i 1))
      rw [← he] at h10
      have h11 : (e : (B → ℂ) →L[ℂ] (B → ℂ)) (e.symm (Pi.single i 1)) = Pi.single i 1 := e.apply_symm_apply _
      rw [h11, hl] at h10
      simpa [Pi.single_apply] using h10
    obtain ⟨u, hu⟩ := form_onto (M := M) cs fun i => (c i).re
    refine ⟨u, ?_⟩
    filter_upwards [hc] with z hz
    rw [hz, hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Complex.ext rfl (by rw [hc0]; exact (Complex.ofReal_im _).symm)
  · rintro ⟨u, hu⟩
    have hp : ∀ z : B → ℂ, pr M u z = ∑ i, ((F16.CoxeterMatrix.geometricForm M u (simpleRoot i) : ℝ) : ℂ) * z i := fun z => by
      simp only [pr, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine ⟨(hQ.sol _ h0 f).2 ⟨fun i => ((F16.CoxeterMatrix.geometricForm M u (simpleRoot i) : ℝ) : ℂ), ?_⟩, ?_⟩
    · filter_upwards [hu] with z hz; rw [hz, hp]
    · filter_upwards [hrc.continuousAt.eventually hu] with v hv
      rw [hv, hp, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [Complex.im_ofReal_mul, flat_real hQ, mul_zero]

/-- divisibility along each root -/
theorem dvd_all_roots (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) {u : B →₀ ℝ} (hu : u ∈ roots cs) :
    NFEXP.lf (pr M u) ^ (m + 1) ∣ ∑ i, C (pr M u (Pi.single i 1)) * q i := EvenConstruction.dvd_wall hM hm he hQ hu
end Real

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm2 hst in
/-- Proposition 6.1 -/
theorem qmap_new (he : Even m) : ∃ (Φ' : VC cs ≃ₜ VC cs) (q : B → MvPolynomial B ℂ), EXTENDM.IsHolForm cs χ st m Φ' ∧
    (∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) ∧
    (∀ (w : W) z, (fun i => eval (LINEZ.gC cs w z) (q i)) = LINEZ.gC cs w fun i => eval z (q i)) ∧
    (∀ (v : B → ℝ) i, (eval (fun j => (v j : ℂ)) (q i)).im = 0) ∧
    (∀ z₀ ∈ EVEN.Rg cs, ∀ f, IsSolm cs χ m f z₀ ↔ ∃ c : B → ℂ, ∀ᶠ z in 𝓝 z₀, f z = ∑ i, c i * eval z (q i)) ∧
    (∀ v₀ : B → ℝ, EVEN.rc v₀ ∈ EVEN.Rg cs → ∀ f, (IsSolm cs χ m f (EVEN.rc v₀) ∧ ∀ᶠ v in 𝓝 v₀, (f (EVEN.rc v)).im = 0) ↔ ∃ u : B →₀ ℝ, ∀ᶠ z in 𝓝 (EVEN.rc v₀), f z = pr M u fun i => eval z (q i)) ∧
    (∀ z ∈ EVEN.Cham M, ∀ j, 0 < EVEN.ep χ m j * (pr M (simpleRoot j) fun i => eval z (q i)).re) ∧
    (∀ u ∈ roots cs, NFEXP.lf (pr M u) ^ (m + 1) ∣ ∑ i, C (pr M u (Pi.single i 1)) * q i) ∧
    (∃ c : ℂ, c ≠ 0 ∧ (Matrix.of fun i j => pderiv j (q i)).det = C c * ∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u) ^ m) ∧
    (∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (eval z (q i)).im = 0) ∧
    (∀ z : B → ℂ, (∀ i, eval z (q i) = 0) ↔ z = 0) ∧ EVEN.IsQ cs χ m fun z i => eval z (q i) := by
  obtain ⟨Q, hQ⟩ := EvenConstruction.q_construct M cs hM χ m (by omega) he
  obtain ⟨q, hq, rfl⟩ := EVMIL.q_ex hQ
  obtain ⟨R, Φ', hP⟩ := Z3Per.per_even (m := m) hM χ hm2 he hst
  have hH := hP.hol
  have hK : ∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (eval z (q i)).im = 0 := fun z => EvenPeriodCone.cone_new χ hM hm2 hst he hP hQ z
  refine ⟨Φ', q, hH, hq, fun w z => ?_, fun v i => flat_real hQ v i, hQ.sol, fun v h f => real_solutions hQ v h f, hQ.chm, fun u hu => dvd_all_roots hM (by omega) he hQ hu,
    det_eq hM (by omega) he hq hQ, hK, fun z => ⟨fun h => zero_only hM (by omega) he hq hQ h, ?_⟩, hQ⟩
  · have := hQ.equi w z
    rwa [EVMIL.wC_gC, EVMIL.wC_gC] at this
  · rintro rfl i
    have := congrFun (hQ.hom 0 0) i
    rwa [zero_smul, zero_pow (by unfold EVEN.deg; omega), zero_smul] at this

/-- the bilinear form of the coordinates -/
theorem sq_eval (q : B → MvPolynomial B ℂ) (z : B → ℂ) : eval z (EVMIL.sqQ M q) = ∑ i, ∑ j, ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) * eval z (q i) * eval z (q j) := by
  simp only [EVMIL.sqQ, map_sum, map_mul, MvPolynomial.eval_C]

include hM hm2 in
/-- the form `P = ⟨q, q⟩` is good: `dP_x(L) = 2|q(x)|²` for the preimage `L` of the conjugate of `q(x)` -/
theorem good_new (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) :
    ∀ x : B → ℂ, (∀ i, eval x (pderiv i (EVMIL.sqQ M q)) = 0) → x = 0 := by
  intro x hx
  let G : B → B → ℝ := fun i j => F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)
  let y : B → ℂ := fun i => eval x (q i)
  have hyY : y ∈ Yx cs x := fun u hu h => by
    refine mir_of_fix hu ?_
    have h1 := hQ.equi (rootRefl cs u) x
    rw [← ew, ← ew, fix_of_mir hu h] at h1
    exact h1.symm
  have hcY : (fun i => conj (y i)) ∈ Yx cs x := fun u hu h => by
    have h1 := hyY u hu h
    rw [CLFOLDOPP.pr_apply] at h1 ⊢
    have h2 := congrArg conj h1
    rw [map_sum, map_zero] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_ofReal]
  obtain ⟨w, -, hw⟩ := (Yx_bij hM (by omega) he hq hQ x).surjOn hcY
  -- the derivative of `P` along `w`
  have h1 : ∑ k, eval x (pderiv k (EVMIL.sqQ M q)) * w k = 0 := Finset.sum_eq_zero fun k _ => by rw [hx, zero_mul]
  have h2 : ∀ i, ∑ k, eval x (pderiv k (q i)) * w k = conj (y i) := fun i => by rw [← fd]; exact congrFun hw i
  have h3 : ∑ k, eval x (pderiv k (EVMIL.sqQ M q)) * w k = ∑ i, ∑ j, ((G i j : ℂ) * (conj (y i) * y j) + (G i j : ℂ) * (y i * conj (y j))) := by
    simp only [EVMIL.sqQ, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_C, map_zero, mul_zero, add_zero]
    simp only [← h2]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [G, y]; ring
  rw [h3] at h1
  -- the value is twice the squared length
  have h4 : ∀ v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M v v = ∑ i, ∑ j, G i j * (v i * v j) := by
    intro v
    have e : v = ∑ b, v b • (simpleRoot b : B →₀ ℝ) := by
      conv_lhs => rw [← Finsupp.univ_sum_single v]
      exact Finset.sum_congr rfl fun b _ => by simp [simpleRoot]
    conv_lhs => rw [e]
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_sum, LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply]; simp only [smul_eq_mul, G]; ring
  let a : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => (y i).re
  let b : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => (y i).im
  have h5 : F16.CoxeterMatrix.geometricForm M a a + F16.CoxeterMatrix.geometricForm M b b = 0 := by
    have h6 := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.add_re, Complex.re_ofReal_mul] at h6
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.zero_re] at h6
    rw [h4, h4, ← Finset.sum_add_distrib]
    have h7 : (2 : ℝ) * ∑ i, (∑ j, G i j * (a i * a j) + ∑ j, G i j * (b i * b j)) = 0 := by
      rw [← h6, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [a, b, Finsupp.equivFunOnFinite_symm_apply_apply]; ring
    linarith
  have hnn : ∀ v : B →₀ ℝ, 0 ≤ F16.CoxeterMatrix.geometricForm M v v := fun v => by
    by_cases h : v = 0
    · rw [h, map_zero]
    · exact (F16.Glue.geometricForm_pos cs v h).le
  have hz : ∀ v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M v v = 0 → v = 0 := fun v h => by
    by_contra h0; exact (F16.Glue.geometricForm_pos cs v h0).ne' h
  have ha := hz a (by linarith [hnn a, hnn b])
  have hb := hz b (by linarith [hnn a, hnn b])
  refine zero_only hM (by omega) he hq hQ fun i => Complex.ext ?_ ?_
  · exact DFunLike.congr_fun ha i
  · exact DFunLike.congr_fun hb i
end Main

end MilnorFibres.EvenMap
