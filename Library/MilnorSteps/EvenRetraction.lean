/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RootSign

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Theorem 6.2.

HAND PROOF

Theorem 6.2. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

(1) $P$ is $W$-invariant of degree $2\kappa=D$. On $\Kper$ the vector $q(x)$ is real and not $0$, so $P(x)>0$. Let $dP_x=0$ and $u=q(x)$. For $b(x)=0$ we have $s_bu=q(s_bx)=u$, so $u\in Y_x$, and also $\overline u\in Y_x$. By (6.1) there is $y\in Y_x$ with $dq_x(y)=\overline u$. So $0=dP_x(y)=2\ip u{\overline u}=2|u|^2$, $q(x)=0$, and $x=0$. Part (2) is Theorem 4.1(1).

(3) For $0\le t\le1$ let $\sigma_t(a+\ii b)=a+\ii(1-t)b$. This map is linear over $\R$ and commutes with $W$ and complex conjugation. For $t<1$ it is injective and maps $\Vreg$ into itself, because a reflection that fixes $\sigma_t(y)$ fixes $y$. The map $q$ is proper, and it is a local homeomorphism at the points of $q^{-1}(\Vreg)\subset\Vreg$. So it is a finite covering over $\Vreg$. By the homotopy lifting property there is exactly one continuous map $S\colon[0,1)\times q^{-1}(\Vreg)\to q^{-1}(\Vreg)$ with $S(0,x)=x$ and $q(S(t,x))=\sigma_t(q(x))$.

\emph{$S$ extends continuously to $[0,1]\times\VC$.} The complement of $q^{-1}(\Vreg)$ is the zero set of the polynomial $\prod_bb\circ q\ne0$. Let $(t_0,x_0)\in[0,1]\times\VC$. For a small ball $B'$ at $x_0$ and an interval $J$ at $t_0$ the set $(J\cap[0,1))\times(B'\cap q^{-1}(\Vreg))$ is connected. Let $L$ be the finite set $q^{-1}(\sigma_{t_0}(q(x_0)))$, and choose disjoint small neighbourhoods of its points. As $q$ is proper, for small $J$ and $B'$ the values of $S$ on this set are in the union of these neighbourhoods, and by connectedness in only one of them. So $S$ has a limit at $(t_0,x_0)$. These limits define the continuous extension, and $q(S(t,x))=\sigma_t(q(x))$ holds for all $t$ and $x$. If $q(x)\in V$, then $S(t,x)$ stays in the finite set $q^{-1}(q(x))$, so $S(t,x)=x$. By the uniqueness of lifts and density $S$ commutes with $G$ and with complex conjugation, since $q(zwx)=z^\kappa wq(x)$ with $z^\kappa=\pm1$ for $z^D=1$.

Let $P(x)=1$ and $q(x)=a+\ii b$. Then $|a|^2-|b|^2=1$ and $\ip ab=0$, so $\nu=P(S(t,x))=|a|^2-(1-t)^2|b|^2$ is real and at least $1$. Put $h_t(x)=\nu^{-1/D}S(t,x)$. Then $P(h_t(x))=1$, $h_0=\id$, $h_t(x)=x$ for $x\in Z$, and $q(h_1(x))$ is a real multiple of $a\ne0$, so $h_1(x)\in Z$. If $h'_t$ is another homotopy with the stated property, then $\nu^{1/D}h'_t(x)$ is a lift of $\sigma_t(q(x))$ that starts at $x$. So $h'_t=h_t$ on the dense set $\{P=1\}\cap q^{-1}(\Vreg)$ and hence everywhere.

The proof of `Z3EvPer.even_period` shows that the points with `q(x)` real are in the period cone by the density of the regular points in the cone, and not by the openness of the finite map `q`.

FIDELITY STATEMENT

* `Z2EVEN.even` (Theorem 6.2). `Z2EVEN.even` is for each period map `Φ'` (a homeomorphism with the property `EXTENDM.IsHolForm`) and each polynomial map `q` with the properties of Proposition 6.1, with the equation of the period cone by `q` as one of them; `MilnorFibres.EvenMap.qmap_new` gives such a pair. `Z3EvPer.even_period` has the same conclusion for each period map with the clauses of Theorem 3.5 (`Z3Per.IsPR`) and each flat map `q`; there the equation of the cone is proved and not supposed. The roots have length 1 in Lean and length √2 in the paper. So `⟨q, q⟩` of Lean is one half of the printed form for the same `q`. The theorem holds for each such `q`, so also for `q` times √2; this step is by hand.
  AI reader verdict: SAME as the printed statement 6.2: All three parts, with the uniqueness of the homotopy; the map q of Proposition 6.1 and the formula for the period cone enter as hypotheses. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

noncomputable section

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open MvPolynomial (eval pderiv X C)

open SOLM (IsSolm)

open Topology Module

open scoped ComplexConjugate RealInnerProductSpace Matrix

attribute [local instance] FLATFORM.fin_refl

namespace Z2EVEN

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the values of the flat map at real points are real -/
theorem q_real {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) (v : B → ℝ) (i : B) : (eval (EVEN.rc v) (q i)).im = 0 := by
  have h1 := congrFun (hQ.real (EVEN.rc v)) i
  have h2 : (fun i => (starRingEnd ℂ) (EVEN.rc v i)) = EVEN.rc v := funext fun i => Complex.conj_ofReal _
  rw [h2] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

/-- the polynomial has real coefficients if it commutes with the conjugation -/
theorem real_of_cj {R : MvPolynomial B ℂ} (h : MILROT.cjP R = R) : ∃ Q : MvPolynomial B ℝ, MvPolynomial.map (algebraMap ℝ ℂ) Q = R := by
  have hc : ∀ d, conj (R.coeff d) = R.coeff d := fun d => by
    have e1 : (MILROT.cjP R).coeff d = conj (R.coeff d) := MvPolynomial.coeff_map _ _ _
    rw [← e1, h]
  refine ⟨∑ d ∈ R.support, MvPolynomial.monomial d (R.coeff d).re, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← R.support_sum_monomial_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial]
  congr 1
  exact Complex.conj_eq_iff_re.1 (hc d)

theorem sq_real {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) : ∃ Q : MvPolynomial B ℝ, MvPolynomial.map (algebraMap ℝ ℂ) Q = EVMIL.sqQ M q := by
  refine real_of_cj (NCL.pext fun z => ?_)
  have h1 : ∀ i, eval (MILROT.cjv z) (q i) = conj (eval z (q i)) := fun i => congrFun (hQ.real z) i
  rw [MILROT.cjP_ev]
  simp only [EVMIL.sqQ, map_sum, map_mul, MvPolynomial.eval_C, h1, Complex.conj_conj, Complex.conj_ofReal]

end A

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

open EVMIL in
/-- the condition on the rays in the two systems of coordinates -/
theorem ray_iff (R : C86.Rlz cs (Fintype.card B)) (y y' : B → ℂ) (ν s : ℝ) :
    (∀ i, y' i = (ν : ℂ) * (((y i).re : ℂ) + ((s * (y i).im : ℝ) : ℂ) * Complex.I)) ↔ ∀ k, T R y' k = (ν : ℂ) * (((T R y k).re : ℂ) + ((s * (T R y k).im : ℝ) : ℂ) * Complex.I) := by
  let σ : (B → ℂ) → B → ℂ := fun y i => (ν : ℂ) * (((y i).re : ℂ) + ((s * (y i).im : ℝ) : ℂ) * Complex.I)
  have h1 : ∀ k, T R (σ y) k = (ν : ℂ) * (((T R y k).re : ℂ) + ((s * (T R y k).im : ℝ) : ℂ) * Complex.I) := fun k => by
    simp only [T, Complex.re_sum, Complex.im_sum, σ]
    have e : ∀ x : B, (y x * (((R.φ (simpleRoot x)).ofLp k : ℝ) : ℂ)).re = (y x).re * (R.φ (simpleRoot x)).ofLp k := fun x => Complex.re_mul_ofReal _ _
    have e' : ∀ x : B, (y x * (((R.φ (simpleRoot x)).ofLp k : ℝ) : ℂ)).im = (y x).im * (R.φ (simpleRoot x)).ofLp k := fun x => Complex.im_mul_ofReal _ _
    simp only [e, e']
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  constructor
  · intro h k
    rw [← h1, show y' = σ y from funext h]
  · intro h i
    have h2 : T R y' = T R (σ y) := funext fun k => by rw [h, h1]
    exact congrFun (EVFREE.T_inj R h2) i

/-- the property of the homotopy -/
def IsRay {q : B → MvPolynomial B ℂ} {D : ℕ} {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) (H : C(unitInterval × hP.Lev, hP.Lev)) : Prop :=
  ∀ (t : unitInterval) (x : hP.Lev), ∃ ν : ℝ, 0 < ν ∧ ∀ i, eval (H (t, x)).1 (q i) = (ν : ℂ) * (((eval x.1 (q i)).re : ℂ) + (((1 - (t : ℝ)) * (eval x.1 (q i)).im : ℝ) : ℂ) * Complex.I)

include hM hm2 in
open EVMIL in
theorem retraction (he : Even m) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) (hP : MILROT.IsGood cs (m * χ.order + 2) (sqQ M q)) :
    (∃! H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = x) ∧ IsRay (q := q) hP H) ∧
    ∀ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = x) → IsRay (q := q) hP H →
      (∀ x i, (eval (H (1, x)).1 (q i)).im = 0) ∧ (∀ t (x : hP.Lev), (∀ i, (eval x.1 (q i)).im = 0) → H (t, x) = x) ∧
      (∀ (g : MILROT.GG cs (m * χ.order + 2)) t x, H (t, g • x) = g • H (t, x)) ∧
      ∀ x : hP.Lev, ∃ h : MILROT.cjv x.1 ∈ hP.Lev, ∀ t, (H (t, ⟨MILROT.cjv x.1, h⟩)).1 = MILROT.cjv (H (t, x)).1 := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨R⟩ := C86.exists_real cs
  obtain ⟨f, hf, hd, hr, h⟩ := EVFREE.flat_ex hM χ R (by omega) hQ
  have ho : orderOf (R.e (χ.prod true * χ.prod false)) = χ.order := MulEquiv.orderOf_eq R.e _
  obtain ⟨⟨H₀, hH₀, hu⟩, hall⟩ := EVRETRACT.unitProof_EVRETRACT.2.1 _ R.G _ (R.irr hM) (R.cox rfl χ) k f (by rw [ho]; exact hf) hd hr
  have hs := EVFREE.sq_f (M := M) (χ := χ) R h
  have m1 : ∀ x : hP.Lev, T R x.1 ∈ N3LAST.Lev (FLATFORM.sqF f) := fun x => (hs x.1).symm.trans x.2
  have m2 : ∀ y : N3LAST.Lev (FLATFORM.sqF f), EVFREE.S R y.1 ∈ hP.Lev := fun y => by
    show eval (EVFREE.S R y.1) (sqQ M q) = 1
    rw [hs, EVFREE.T_S]; exact y.2
  let Θ : hP.Lev ≃ₜ N3LAST.Lev (FLATFORM.sqF f) :=
    { toFun := fun x => ⟨T R x.1, m1 x⟩
      invFun := fun y => ⟨EVFREE.S R y.1, m2 y⟩
      left_inv := fun x => Subtype.ext (EVFREE.S_T R _)
      right_inv := fun y => Subtype.ext (EVFREE.T_S R _)
      continuous_toFun := ((EVFREE.T_cont R).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((EVFREE.S_cont R).comp continuous_subtype_val).subtype_mk _ }
  let tw : C(unitInterval × hP.Lev, hP.Lev) → C(unitInterval × N3LAST.Lev (FLATFORM.sqF f), N3LAST.Lev (FLATFORM.sqF f)) := fun H =>
    ⟨fun p => Θ (H (p.1, Θ.symm p.2)), Θ.continuous.comp (H.continuous.comp (continuous_fst.prodMk (Θ.symm.continuous.comp continuous_snd)))⟩
  let fr : C(unitInterval × N3LAST.Lev (FLATFORM.sqF f), N3LAST.Lev (FLATFORM.sqF f)) → C(unitInterval × hP.Lev, hP.Lev) := fun H =>
    ⟨fun p => Θ.symm (H (p.1, Θ p.2)), Θ.symm.continuous.comp (H.continuous.comp (continuous_fst.prodMk (Θ.continuous.comp continuous_snd)))⟩
  have twfr : ∀ H, tw (fr H) = H := fun H => ContinuousMap.ext fun p => by
    show Θ (Θ.symm (H (p.1, Θ (Θ.symm p.2)))) = H p
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  have frtw : ∀ H, fr (tw H) = H := fun H => ContinuousMap.ext fun p => by
    show Θ.symm (Θ (H (p.1, Θ.symm (Θ p.2)))) = H p
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  have hval : ∀ z k, eval (T R z) (f k) = T R (fun i => eval z (q i)) k := fun z k => (congrFun (h z) k).symm
  have hret : ∀ H, ((∀ x, H (0, x) = x) ∧ IsRay (q := q) hP H) ↔ EVRETRACT.IsRetr f (tw H) := fun H => by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun y => ?_, fun t y => ?_⟩
      · show Θ (H (0, Θ.symm y)) = y
        rw [h1, Homeomorph.apply_symm_apply]
      · obtain ⟨ν, hν, h3⟩ := h2 t (Θ.symm y)
        refine ⟨ν, hν, fun i => ?_⟩
        have h4 := (ray_iff R (fun i => eval (Θ.symm y).1 (q i)) (fun i => eval (H (t, Θ.symm y)).1 (q i)) ν _).1 h3 i
        have e1 : T R (Θ.symm y).1 = y.1 := congrArg Subtype.val (Θ.apply_symm_apply y)
        rw [← hval, ← hval, e1] at h4
        exact h4
    · rintro ⟨h1, h2⟩
      refine ⟨fun x => ?_, fun t x => ?_⟩
      · have h3 : Θ (H (0, Θ.symm (Θ x))) = Θ x := h1 (Θ x)
        rw [Homeomorph.symm_apply_apply] at h3
        exact Θ.injective h3
      · obtain ⟨ν, hν, h3⟩ := h2 t (Θ x)
        refine ⟨ν, hν, (ray_iff R (fun i => eval x.1 (q i)) (fun i => eval (H (t, x)).1 (q i)) ν _).2 fun i => ?_⟩
        have h4 := h3 i
        have e1 : (tw H (t, Θ x)).1 = T R (H (t, x)).1 := by
          show T R (H (t, Θ.symm (Θ x))).1 = _
          rw [Homeomorph.symm_apply_apply]
        rw [e1, show (Θ x).1 = T R x.1 from rfl, hval, hval] at h4
        exact h4
  refine ⟨⟨fr H₀, (hret _).2 (by rw [twfr]; exact hH₀), fun H hH => ?_⟩, fun H h1 h2 => ?_⟩
  · rw [← hu _ ((hret H).1 hH), frtw]
  obtain ⟨⟨-, -, -, h3, h4⟩, h5, h6⟩ := hall _ ((hret H).1 ⟨h1, h2⟩)
  have htoH : ∀ t x, (tw H (t, Θ x)).1 = T R (H (t, x)).1 := fun t x => by
    show T R (H (t, Θ.symm (Θ x))).1 = _
    rw [Homeomorph.symm_apply_apply]
  refine ⟨fun x => EVFREE.real_S R fun i => ?_, fun t x hx => ?_, fun g t x => ?_, fun x => ?_⟩
  · have h7 := h3 (Θ x) (Set.mem_univ _) i
    rwa [htoH, hval] at h7
  · have h7 : Θ x ∈ EVRETRACT.RealPts f := fun i => by
      show (eval (T R x.1) (f i)).im = 0
      rw [hval]
      simp only [T, Complex.im_sum, Complex.im_mul_ofReal, hx, zero_mul, Finset.sum_const_zero]
    have h8 := congrArg Subtype.val (h4 t _ h7)
    rw [htoH] at h8
    exact Subtype.ext (EVFREE.T_inj R h8)
  · have hw : (g.2 : ℂˣ) ∈ rootsOfUnity (2 * k * orderOf (R.e (χ.prod true * χ.prod false)) + 1 + 1) ℂ := by
      rw [ho, show 2 * k * χ.order + 1 + 1 = (k + k) * χ.order + 2 by ring]; exact g.2.2
    obtain ⟨h7, h8⟩ := h5 (R.e g.1, ⟨g.2, hw⟩) (Θ x)
    have e1 : ∀ y, T R (((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 y) = N3LAST.actM (NCL.matH R.G) (R.e g.1, (⟨g.2, hw⟩ : rootsOfUnity _ ℂ)) *ᵥ T R y := fun y => by
      rw [T_smul, T_gC, EVRETRACT.actM_eq, Matrix.smul_mulVec]; rfl
    refine Subtype.ext (EVFREE.T_inj R ?_)
    rw [← htoH]
    refine Eq.trans (congrArg (fun y => (tw H (t, y)).1) (Subtype.ext (e1 x.1))) ((h8 t).trans ?_)
    show _ *ᵥ (tw H (t, Θ x)).1 = T R (g • (H (t, x)).1)
    rw [htoH, MILROT.gg_smul, e1]
  · obtain ⟨h7, h8⟩ := h6 (Θ x)
    have e1 : ∀ y, T R (MILROT.cjv y) = star (T R y) := fun y => funext fun k => by
      simp [T, MILROT.cjv]
    have h9 : MILROT.cjv x.1 ∈ hP.Lev := by
      show eval (MILROT.cjv x.1) (sqQ M q) = 1
      rw [hs, e1]; exact h7
    refine ⟨h9, fun t => EVFREE.T_inj R ?_⟩
    rw [← htoH, e1, ← htoH]
    exact (congrArg (fun y => (tw H (t, y)).1) (Subtype.ext (e1 x.1))).trans (h8 t)

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hm2 hst hH in
theorem even (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i))
    (hK : ∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (eval z (q i)).im = 0) :
    ∃ hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q),
      (∃ Q : MvPolynomial B ℝ, MvPolynomial.map (algebraMap ℝ ℂ) Q = EVMIL.sqQ M q) ∧
      (∀ z ∈ SETCMP.KC cs χ st m Φ', (eval z (EVMIL.sqQ M q)).im = 0 ∧ 0 < (eval z (EVMIL.sqQ M q)).re) ∧
      (∃ f : C(MILROT.KK hM χ hm2 hst hH, hP.Lev), (∀ x, (f x : B → ℂ) = (eval (x : B → ℂ) (EVMIL.sqQ M q)) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • (x : B → ℂ)) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) f) ∧
      (∀ x : hP.Lev, x.1 ∈ SETCMP.KC cs χ st m Φ' ↔ ∀ i, (eval x.1 (q i)).im = 0) ∧
      (∃! H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = x) ∧ IsRay (q := q) hP H) ∧
      ∀ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = x) → IsRay (q := q) hP H →
        (∀ x, (H (1, x)).1 ∈ SETCMP.KC cs χ st m Φ') ∧ (∀ t (x : hP.Lev), x.1 ∈ SETCMP.KC cs χ st m Φ' → H (t, x) = x) ∧
        (∀ (g : MILROT.GG cs (m * χ.order + 2)) t x, H (t, g • x) = g • H (t, x)) ∧
        ∀ x : hP.Lev, ∃ h : MILROT.cjv x.1 ∈ hP.Lev, ∀ t, (H (t, ⟨MILROT.cjv x.1, h⟩)).1 = MILROT.cjv (H (t, x)).1 := by
  have hP := EVFREE.sq_good hM χ hm2 he hq hQ
  have hZ : ∀ x : hP.Lev, x.1 ∈ SETCMP.KC cs χ st m Φ' ↔ ∀ i, (eval x.1 (q i)).im = 0 := fun x => by
    rw [hK]
    refine ⟨fun h => h.2, fun h => ⟨fun h0 => ?_, h⟩⟩
    have h1 : eval x.1 (EVMIL.sqQ M q) = 1 := x.2
    have h2 := SETCMP.eval_smul hP.hom (0 : ℂ) x.1
    rw [zero_smul, ← h0, h1, zero_pow (by omega), zero_mul] at h2
    exact one_ne_zero h2
  obtain ⟨h1, h2⟩ := retraction hM χ hm2 he hQ hP
  refine ⟨hP, sq_real hQ, fun z hz => ?_, ?_, hZ, h1, fun H a b => ?_⟩
  · have := (hK z).1 hz
    exact EVMIL.sq_pos hQ this.1 this.2
  · obtain ⟨f, h3, h4⟩ := EVFREE.cone_he hM χ hm2 hst hH he hQ hP hK
    exact ⟨f, h3, h4⟩
  · obtain ⟨c1, c2, c3, c4⟩ := h2 H a b
    exact ⟨fun x => (hZ _).2 (c1 x), fun t x hx => c2 t x ((hZ x).1 hx), c3, c4⟩

end Main

end Z2EVEN

end
