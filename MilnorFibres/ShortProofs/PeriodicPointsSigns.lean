/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.PeriodicPoints

/-!
# The periodic points of every map `q` of Proposition 6.1, with either sign (Theorem 6.8)

PRINTED TEXT (Section 6.3). "Let $m=2k$ with $k\ge1$, let $q$ be a map as in Proposition 6.1, and let $q^r$ be the $r$-fold composition of $q$." (Theorem 6.8) "Let $r\ge1$ and $l=(\kappa^r-1)/h$. (1) All fixed points of $q^r$ are simple. (2) For each Coxeter element $c$ there is a bijection from $\{x\in\VC:q^r(x)=x\}$ to $\mathrm{Park}_c(l)$ that commutes with $W$ and carries the multiplication by $e^{2\pi\ii/(lh)}$ to the generator of the cyclic group of order $lh$."

The first sentence of Proposition 6.1 determines `q` only up to a real factor that is not `0`. The hypothesis `EVEN.IsQ` of `periodic_points` has one clause more (`chm`): it fixes the signs of the coordinates of `q` on the chamber. So it holds for at most one of `q` and `-q` (`not_both_signs`). The theorem of this file has no such clause.

HAND PROOF

Let `q_0` be a map with all properties `EVEN.IsQ` (it exists by `periodic_points`), and let `q` be a map as printed (`IsPrintedMap`).
(a) `real_multiple`: `q = c q_0` with a real number `c ≠ 0`. Near a regular point `z_0` the components of `q` are flat functions, so they are linear combinations of the components of `q_0`: `q = A q_0` near `z_0` with a constant matrix `A`. Both sides are polynomials, so this holds everywhere. For a simple reflection `s` we have `A s q_0 = A q_0 s = q s = s q = s A q_0`. The differential of `q_0` at `z_0` is invertible, so `A s = s A`. The Coxeter graph is connected, so by the lemma of Schur `A` is a scalar `c`. At a real point `e ≠ 0` the vectors `q(e) = c q_0(e)` and `q_0(e) ≠ 0` are real, so `c` is real. If `c = 0`, then `q = 0`, and all flat functions near `z_0` are `0`; but `q_0(z_0) ≠ 0`.
(b) `flat_printed`: in orthonormal coordinates `q_0` is a polynomial map `f_0` that is homogeneous of degree `kappa`, commutes with `W`, has the divisibility `b^(m+1) | (b, f_0)`, and has the Jacobian determinant `const ∏ b^m`. A factor `c ≠ 0` keeps all these properties. So `f = c f_0` has them, and `f` is `q` in the same coordinates.
(c) The proof of `periodic_points` uses `q` only by the properties in (b). So all its steps hold for `f`: `iterate_simple` gives (1), and with (1) the Lean form of Theorem 1.1 of the paper on the Strong Parking Conjecture gives (2).

Another proof for the sign, without (c): with `u^(kh) = -1` we have `-q(z) = u⁻¹ q(u z)`, so `z ↦ u z` maps the fixed points of `(-q)^r` onto those of `q^r`.

WHAT LEAN STATES

`cs` is a Coxeter system of a finite group `W` with irreducible matrix `M`; `χ.order` is the order `h` of the Coxeter element; `k = j + 1`, so `m = 2k` and `kappa = (j+1) h + 1`; `pmap q` is the polynomial map with the components `q i`. `IsPrintedMap cs χ k q` is the first sentence of Proposition 6.1: `q` is homogeneous of degree `kh + 1`, commutes with `W`, commutes with the complex conjugation (that is, it is real on `V`), and near each regular point the flat functions of level `2k` are exactly the linear combinations of its components.
* `printed_of_isQ`, `printed_neg`: each map with `EVEN.IsQ` is such a map, and with `q` also `-q` is one. `not_both_signs`: `EVEN.IsQ` does not hold for both.
* `real_multiple`: each such map is a real multiple, not `0`, of each map with `EVEN.IsQ`.
* `periodic_points_printed`: there is a `q` such that `q` and `-q` are such maps; and for each such map `q` and each `r >= 1` the conclusion is word for word the one of `periodic_points`.

FIDELITY. The hypothesis is the first sentence of Proposition 6.1. The other sentences of the proposition (divisibility, determinant, period cone, the only zero) are not hypotheses, so the theorem is for each map as in Proposition 6.1, with each sign and each real factor. The print speaks of the real flat functions `(a, q)`, `a ∈ V`; Lean of all flat functions and complex coefficients. The real form is in the clause `real`. As in `periodic_points`, the parameter `(kappa^r-1)/h` of the print is `l + 1` in Lean, and there is a statement for each choice `R` of orthonormal coordinates. No theorem is assumed.
-/

open MvPolynomial Module Matrix Set Filter Topology FLATMAP FLATFORM NCCount

open EVRETRACT (val val_equ)

set_option linter.unusedSectionVars false

noncomputable section

namespace MilnorFibres.PeriodicPoints

theorem pmap_analytic {ι : Type} [Fintype ι] (f : ι → MvPolynomial ι ℂ) (z : ι → ℂ) : AnalyticAt ℂ (pmap f) z := analyticAt_pi_iff.2 fun i => by
  show AnalyticAt ℂ (fun x : ι → ℂ => eval x (f i)) z
  induction f i using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => exact (hp.add hq).congr (Filter.Eventually.of_forall fun x => by simp)
  | mul_X p j hp => exact (hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt z)).congr (Filter.Eventually.of_forall fun x => by simp)

section Coxeter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open EVMIL (T T_smul T_inj0)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- **A map `q` as in the first sentence of Proposition 6.1**, level `m = 2k`: a polynomial map, homogeneous of degree `kappa = kh + 1`, that commutes with `W`, is real on `V`, and whose components span the flat functions of level `2k` near each regular point. No clause fixes the sign of `q`. -/
structure IsPrintedMap (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (q : B → MvPolynomial B ℂ) : Prop where
  hom : ∀ i, (q i).IsHomogeneous (k * χ.order + 1)
  equi : ∀ (g : W) z, pmap q (EVEN.wC cs g z) = EVEN.wC cs g (pmap q z)
  real : ∀ z, pmap q (fun i => (starRingEnd ℂ) (z i)) = fun i => (starRingEnd ℂ) (pmap q z i)
  flat : ∀ z₀ ∈ EVEN.Rg cs, ∀ f, SOLM.IsSolm cs χ (k + k) f z₀ ↔ ∃ c : B → ℂ, ∀ᶠ z in 𝓝 z₀, f z = ∑ i, c i * pmap q z i

theorem pmap_neg (q : B → MvPolynomial B ℂ) (z : B → ℂ) : pmap (fun i => -q i) z = -pmap q z := funext fun i => by simp [pmap]

/-- a map with the properties `EVEN.IsQ` is a printed map -/
theorem printed_of_isQ {χ : Bicolouring cs} {k : ℕ} {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ (k + k) (pmap q)) : IsPrintedMap cs χ k q where
  hom i := NCL.hom_of_eval fun x => by
    have h := congrFun (hQ.hom 2 x) i
    rw [EVEN.deg, show (k + k) / 2 = k by omega] at h
    exact h
  equi := hQ.equi
  real := hQ.real
  flat := hQ.sol

/-- **the other sign**: with `q` also `-q` is a printed map -/
theorem printed_neg {χ : Bicolouring cs} {k : ℕ} {q : B → MvPolynomial B ℂ} (hq : IsPrintedMap cs χ k q) : IsPrintedMap cs χ k fun i => -q i where
  hom i := (hq.hom i).neg
  equi g z := by
    rw [pmap_neg, pmap_neg, hq.equi]
    simp only [EVEN.wC, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  real z := by
    rw [pmap_neg, hq.real]
    funext i
    simp [pmap_neg]
  flat z₀ h0 f := by
    rw [hq.flat z₀ h0 f]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨-c, hc.mono fun z hz => by rw [hz, pmap_neg]; simp⟩
    · rintro ⟨c, hc⟩
      exact ⟨-c, hc.mono fun z hz => by rw [hz, pmap_neg]; simp⟩

theorem refl_equi {Q : (B → ℂ) → B → ℂ} (h : ∀ (g : W) z, Q (EVEN.wC cs g z) = EVEN.wC cs g (Q z)) (i : B) (z : B → ℂ) :
    Q (z - (2 * pr M (simpleRoot i) z) • cv (simpleRoot i)) = Q z - (2 * pr M (simpleRoot i) (Q z)) • cv (simpleRoot i) := by
  have ew : ∀ (g : W) z, CLHREAL.wC cs g z = EVEN.wC cs g z := fun g z => by simp [EVEN.wC, CLHREAL.wC]
  have h1 := h (rootRefl cs (simpleRoot i)) z
  rwa [← ew, ← ew, NFORM.wC_refl cs (CLHREAL.simple_PR cs i), NFORM.wC_refl cs (CLHREAL.simple_PR cs i)] at h1

/-- **a printed map is a real multiple, not `0`, of the map with the fixed sign** -/
theorem real_multiple (hM : F16.IsIrreducible M) {χ : Bicolouring cs} {k : ℕ} {q q₀ : B → MvPolynomial B ℂ} (hq : IsPrintedMap cs χ k q) (hQ : EVEN.IsQ cs χ (k + k) (pmap q₀)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, q i = C (c : ℂ) * q₀ i := by
  classical
  obtain ⟨v0, hv0⟩ := NFORM.reg_ex cs
  have hv0' : v0 ∈ EVEN.Rg cs := hv0
  obtain ⟨b⟩ := hM.1
  have hv1 : v0 ≠ 0 := fun h => (POLYM.Rg_iff cs).1 hv0 (simpleRoot b) (CLHREAL.simple_PR cs b) (by rw [h, map_zero])
  have hsing : ∀ (p : B → MvPolynomial B ℂ) (i : B), ∃ c : B → ℂ, ∀ᶠ z in 𝓝 v0, pmap p z i = ∑ l, c l * pmap p z l := fun p i =>
    ⟨Pi.single i 1, Filter.Eventually.of_forall fun z => by simp [Pi.single_apply]⟩
  choose c hc using fun i => (hQ.sol v0 hv0' (fun z => pmap q z i)).1 ((hq.flat v0 hv0' _).2 (hsing q i))
  let A : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.pi fun i => ∑ l, c i l • ContinuousLinearMap.proj l
  have hA : ∀ v, pmap q v = A (pmap q₀ v) := fun v =>
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Set.univ) (fun v _ => pmap_analytic q v) (fun v _ => (A.analyticAt _).comp (pmap_analytic q₀ v)) isPreconnected_univ (Set.mem_univ v0)
      (by
        filter_upwards [eventually_all.2 hc] with v hv
        funext i
        refine (hv i).trans ?_
        show _ = A (pmap q₀ v) i
        simp [A]) (Set.mem_univ v)
  have hcomm : ∀ i x, A (x - (2 * pr M (simpleRoot i) x) • cv (simpleRoot i)) = A x - (2 * pr M (simpleRoot i) (A x)) • cv (simpleRoot i) := by
    intro i
    let s : (B → ℂ) →L[ℂ] (B → ℂ) := NFEXP.sr (fun x => pr M x) cv (simpleRoot i)
    have hs : ∀ x, s x = x - (2 * pr M (simpleRoot i) x) • cv (simpleRoot i) := fun x => NFEXP.sr_apply _ _
    have h1 : ∀ v, pmap q₀ (s v) = s (pmap q₀ v) := fun v => by rw [hs, hs]; exact refl_equi hQ.equi i v
    have h2 : ∀ v, pmap q (s v) = s (pmap q v) := fun v => by rw [hs, hs]; exact refl_equi hq.equi i v
    let L : (B → ℂ) →L[ℂ] (B → ℂ) := A.comp s - s.comp A
    have h4 : ∀ v, L (pmap q₀ v) = 0 := fun v => by
      show A (s (pmap q₀ v)) - s (A (pmap q₀ v)) = 0
      rw [← h1, ← hA, ← hA, h2, sub_self]
    obtain ⟨e, he'⟩ := (hQ.inv v0).2 hv0'
    have h5 : ∀ x, L x = 0 := fun x => by
      have h6 := L.hasFDerivAt.comp v0 (hQ.ana v0).differentiableAt.hasFDerivAt
      rw [show (L ∘ pmap q₀) = fun _ => 0 from funext h4] at h6
      have h7 := congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L (e.symm x)) (h6.unique (hasFDerivAt_const 0 v0))
      rw [← he'] at h7
      simpa using h7
    intro x
    rw [← hs, ← hs]; exact sub_eq_zero.1 (h5 x)
  obtain ⟨t, ht⟩ := NFORM.schur (cs := cs) hM A hcomm
  have hm : ∀ z, pmap q z = t • pmap q₀ z := fun z => by rw [hA, ht]
  have ht0 : t ≠ 0 := fun h0 => hv1 (GLU.Q_zero hQ (funext fun i => by
    obtain ⟨a, ha⟩ := (hq.flat v0 hv0' _).1 ((hQ.sol v0 hv0' (fun z => pmap q₀ z i)).2 (hsing q₀ i))
    have h1 := ha.self_of_nhds
    rw [hm, h0, zero_smul] at h1
    simpa using h1))
  have hre : (fun i => (starRingEnd ℂ) ((Pi.single b 1 : B → ℂ) i)) = Pi.single b 1 := by
    funext i; by_cases h : i = b
    · subst h; simp
    · simp [h]
  have hne : pmap q₀ (Pi.single b 1 : B → ℂ) ≠ 0 := fun h => by
    have := GLU.Q_zero hQ h; simpa using congrFun this b
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have r0 := congrFun (hQ.real (Pi.single b 1)) i
  have r1 := congrFun (hq.real (Pi.single b 1)) i
  rw [hre] at r0 r1
  rw [hm, Pi.smul_apply, smul_eq_mul, map_mul, ← r0] at r1
  have tr : (starRingEnd ℂ) t = t := (mul_right_cancel₀ hi r1).symm
  have te : t = (t.re : ℂ) := (Complex.conj_eq_iff_re.1 tr).symm
  refine ⟨t.re, fun h => ht0 (by rw [te, h, Complex.ofReal_zero]), fun i => MvPolynomial.funext fun z => ?_⟩
  rw [← te, map_mul, eval_C]
  exact congrFun (hm z) i

/-- the clause `chm` of `EVEN.IsQ` fixes the sign: it does not hold for `q` and `-q` -/
theorem not_both_signs (hM : F16.IsIrreducible M) {χ : Bicolouring cs} {m : ℕ} {q : B → MvPolynomial B ℂ} (h1 : EVEN.IsQ cs χ m (pmap q)) : ¬ EVEN.IsQ cs χ m (pmap fun i => -q i) := fun h2 => by
  obtain ⟨x₀, -, -, -, -, h0⟩ := CLBOUND.reg_ex (cs := cs) (χ := χ) hM
  have hz : cv x₀ ∈ EVEN.Cham M := ⟨⇑x₀, rfl, fun j => by
    show 0 < (pr M (simpleRoot j) (cv x₀)).re
    rw [CLHREAL.pr_cv, h0]; simp⟩
  obtain ⟨b⟩ := hM.1
  have e1 := h1.chm _ hz b
  have e2 := h2.chm _ hz b
  rw [pmap_neg, map_neg, Complex.neg_re, mul_neg] at e2
  linarith

/-- a printed map in orthonormal coordinates -/
theorem flat_printed (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (j : ℕ) (R : C86.Rlz cs (Fintype.card B)) {q : B → MvPolynomial B ℂ} (hq : IsPrintedMap cs χ (j + 1) q) :
    ∃ f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ, Flat R.G χ.order (j + 1) f ∧ DetF R.G (j + 1) f ∧ ∀ z, T R (pmap q z) = val f (T R z) := by
  obtain ⟨q₀, -, hQ⟩ := (periodic_points hM χ j).1
  obtain ⟨c, hc, h⟩ := real_multiple hM hq hQ
  obtain ⟨f, hf, hd, -, h0⟩ := EVFREE.flat_ex hM χ R (by omega : 1 ≤ j + 1) hQ
  refine ⟨_, flat_smul hf (c : ℂ), detF_smul hd (by exact_mod_cast hc : (c : ℂ) ≠ 0), fun z => ?_⟩
  have e : pmap q z = (c : ℂ) • pmap q₀ z := funext fun i => by
    show eval z (q i) = (c : ℂ) * eval z (q₀ i)
    rw [h i, map_mul, eval_C]
  have h1 : T R (pmap q₀ z) = fun i => eval (T R z) (f i) := h0 z
  rw [e, T_smul, h1]
  funext i
  show (c : ℂ) * eval (T R z) (f i) = eval (T R z) (C (c : ℂ) * f i)
  rw [map_mul, eval_C]

/-- **Each solution of `q^r(z) = z` is simple**, for each printed map `q` -/
theorem printed_iterate_simple (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (j : ℕ) {q : B → MvPolynomial B ℂ} (hq : IsPrintedMap cs χ (j + 1) q) {r : ℕ} (hr : 1 ≤ r)
    {z : B → ℂ} (hz : (pmap q)^[r] z = z) {v : B → ℂ} (hv : fderiv ℂ (pmap q)^[r] z v = v) : v = 0 := by
  obtain ⟨R⟩ := C86.exists_real cs
  obtain ⟨f, hf, hd, h⟩ := flat_printed hM χ j R hq
  have : Finite R.G := (R.irr hM).fin
  have hh : 1 ≤ χ.order := show 0 < χ.order from orderOf_pos _
  have h1 : HasFDerivAt (fun z => T R ((pmap q)^[r] z)) ((TL R).comp (fderiv ℂ (pmap q)^[r] z)) z := by
    have h2 : ContDiff ℂ 2 (pmap q)^[r] := by
      have : (pmap q)^[r] = pmap (iter q r) := funext fun x => (pmap_iter q r x).symm
      rw [this]; exact pmap_smooth _
    exact (TL R).hasFDerivAt.comp z ((h2.differentiable (by norm_num)) z).hasFDerivAt
  have h2 : HasFDerivAt (fun z => val (iter f r) (T R z)) ((LinearMap.toContinuousLinearMap (evJ (iter f r) (T R z)).mulVecLin).comp (TL R)) z :=
    HasFDerivAt.comp z (EVRETRACT.val_deriv (iter f r) (T R z)).hasFDerivAt (TL R).hasFDerivAt
  have e : (fun z => T R ((pmap q)^[r] z)) = fun z => val (iter f r) (T R z) := funext fun z => by rw [val_iter]; exact T_iter h r z
  rw [e] at h1
  have h3 : T R (fderiv ℂ (pmap q)^[r] z v) = evJ (iter f r) (T R z) *ᵥ T R v := congrArg (fun A : (B → ℂ) →L[ℂ] (Fin (Fintype.card B) → ℂ) => A v) (h1.unique h2)
  rw [hv] at h3
  exact T_inj0 R (iterate_simple hf hd (by omega) hh hr (by rw [← T_iter h, hz]) h3.symm)

/-- **The periodic points of each map `q` of Proposition 6.1, with either sign, and the noncrossing parking functions.** The conclusion is the one of `periodic_points`. -/
theorem periodic_points_printed (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (j : ℕ) :
    (∃ q : B → MvPolynomial B ℂ, IsPrintedMap cs χ (j + 1) q ∧ IsPrintedMap cs χ (j + 1) fun i => -q i) ∧
    ∀ q : B → MvPolynomial B ℂ, IsPrintedMap cs χ (j + 1) q → ∀ r : ℕ, 1 ≤ r →
      (∀ z, (pmap q)^[r] z = z → ∀ v, fderiv ℂ (pmap q)^[r] z v = v → v = 0) ∧
      Nonempty (C86.Rlz cs (Fintype.card B)) ∧ ∀ R : C86.Rlz cs (Fintype.card B), NCCount.IsFinIrrRefl R.G ∧ (∃ c : R.G, NCCount.IsCoxeterElt R.G c) ∧
        ∃ f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ, (∀ z, T R (pmap q z) = val f (T R z)) ∧ (∀ x, val (iter f r) x = (val f)^[r] x) ∧
          ∀ c : R.G, NCCount.IsCoxeterElt R.G c → orderOf c = χ.order ∧ ∃ l : ℕ, (l + 1) * orderOf c + 1 = ((j + 1) * χ.order + 1) ^ r ∧
            PaperP.IsSys R.G ((l + 1) * orderOf c + 1) (iter f r) ∧ PaperP.Reduced (iter f r) ∧ PaperP.IsoR c l (iter f r) := by
  refine ⟨?_, fun q hq r hr => ⟨fun z hz v hv => printed_iterate_simple hM χ j hq hr hz hv, C86.exists_real cs, fun R => ?_⟩⟩
  · obtain ⟨q, -, hQ⟩ := (periodic_points hM χ j).1
    exact ⟨q, printed_of_isQ hQ, printed_neg (printed_of_isQ hQ)⟩
  obtain ⟨f, hf, hd, h⟩ := flat_printed hM χ j R hq
  have hW := R.irr hM
  have : Finite R.G := hW.fin
  have hc0 := R.cox rfl χ
  refine ⟨hW, ⟨_, hc0⟩, f, h, val_iter f r, fun c hc => ?_⟩
  have ho : orderOf c = χ.order := (VI97.order_eq hW hc hc0).trans (MulEquiv.orderOf_eq R.e _)
  have hh : 1 ≤ χ.order := by rw [← ho]; exact orderOf_pos _
  let κ := (j + 1) * χ.order + 1
  have h1 : 1 ≤ (j + 1) * χ.order := Nat.mul_pos (by omega) hh
  have hκ : κ ≤ κ ^ r := le_self_pow₀ (by omega) (by omega)
  obtain ⟨m, hm⟩ : (j + 1) * χ.order ∣ κ ^ r - 1 := by
    have := Nat.sub_dvd_pow_sub_pow κ 1 r
    rwa [one_pow] at this
  have hm0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; omega
  have hl : ((j + 1) * m - 1 + 1) * orderOf c + 1 = κ ^ r := by
    have : 1 ≤ (j + 1) * m := Nat.mul_pos (by omega) (by omega)
    rw [Nat.sub_add_cancel this, ho, show (j + 1) * m * χ.order = (j + 1) * χ.order * m by ring, ← hm]; omega
  have hsys : PaperP.IsSys R.G (((j + 1) * m - 1 + 1) * orderOf c + 1) (iter f r) := by
    rw [hl]
    refine ⟨⟨iter_hom hf.hom r, fun w x i => ?_⟩, iter_zero (zero_of hf hd) r⟩
    have h2 : ∀ s : ℕ, (val f)^[s] (NCL.cmat w.1 *ᵥ x) = NCL.cmat w.1 *ᵥ (val f)^[s] x := fun s => by
      induction s with
      | zero => rfl
      | succ s ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, val_equ hf w.2]
    have h3 := congrFun (h2 r) i
    rw [← val_iter, ← val_iter] at h3
    rw [C86.cM_eq]; exact h3
  have hred : PaperP.Reduced (iter f r) := fun x hx u hu => by
    refine iterate_simple hf hd (by omega) hh hr (p := x) ?_ hu
    rw [← val_iter]
    funext i
    exact hx i
  exact ⟨ho, _, hl, hsys, hred, (QLINK.iso_iff_reduced hW hc _ hsys).mpr hred⟩

end Coxeter

end MilnorFibres.PeriodicPoints

end

#print axioms MilnorFibres.PeriodicPoints.real_multiple

#print axioms MilnorFibres.PeriodicPoints.not_both_signs

#print axioms MilnorFibres.PeriodicPoints.periodic_points_printed
