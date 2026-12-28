/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.TurnCongr

/-!
# Proposition 6.1, steps (a) and (b): the equivariant polynomial flat map of an even level

HAND PROOF. Let `m` be even, `C` the open chamber, `p_j` the flat functions of Lemma 3.2 and `q_j = p_j` or `i^m p_j` by the colour of `j`.
(a) `turn_poly`, `numbers`, `q_construct`. The continuation of the flat functions of an even level is single-valued on the regular set, bounded near the mirrors by Lemma 3.1, and homogeneous of degree `κ`; so there are polynomials `P_j` with `P_j = p_j / p_j(ω_j)` on the tube `C + iV`.
The half turn of `q_k` across the wall `α_j = 0` is a continuation to a convex set without mirror points; so it is the value of the polynomial at the reflected point (`turn_poly`). By (3.3) the half turns act on the `q_k` as the simple reflections act on the `α_k`:
`q_j ∘ s_j = -q_j` and `q_k ∘ s_j = q_k + Γ_jk q_j` (`numbers`; an open set of points is enough, and `P_j` is not the zero polynomial). So the map `q` with `α_j ∘ q = q_j` satisfies `q ∘ s_j = s_j q`, and then `q ∘ w = w q` for each `w`. It is real on `V`, because the `q_j` are real on `C`.
The components of `q` span the flat functions near each regular point, and `dq` is invertible exactly there.
(b) `pow_dvd`, `dvd_wall`. The function `α_j ∘ q` is flat and zero on the wall of `α_j`, because `q` commutes with `s_j`. By Lemma 3.2 it is `c p_j`, and `p_j = α_j^(m+1) e` near a point of the open wall, `e` holomorphic. A polynomial that is `l^k` times a continuous function near a point of the hyperplane `l = 0`
is divisible by `l^k`: it is zero on the hyperplane near the point, so on the whole hyperplane; divide by `l` and go on (`pow_dvd`). So `α_j^(m+1)` divides `α_j ∘ q`. A root is `b = w α_j`, and `b ∘ q = (α_j ∘ q) ∘ w^(-1)`; so `b^(m+1)` divides `b ∘ q`.

FIDELITY STATEMENT. A support file of Proposition 6.1. `EVEN.IsQ` collects the clauses on `q`: entire, homogeneous of degree `κ = (m/2)h + 1`, growth from below, equivariant, real, `dq` invertible exactly at the regular points, the components span the flat germs, and the signs on `C`. `NFEXP.lf (pr M u)` is the linear form of the root `u`.
Lemma 3.2 enters as the theorem `lem_wall`. The single-valued polynomial continuation is a theorem of the library (`PD.ex`). No published theorem is a hypothesis.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.EvenConstruction
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open SOLM (IsSolm)
open BOUNDM (BVm)
open ORTHM (IsEdgeBasism)
open HREALM (IsTurnm)
open CLHREAL (Dj wa wa_eq wC wC_mul wC_one PR)
open OBEDGE (tube re2c cCh oCh prR)
open ODDPLAN (uS)
open TUBEM (PD Fm Fm_act Fm_smul Fm_an)
open CLBOUND (CJ CJ_apply)
open EV6Q (ent_ext pr_s wC_eq Fm_conj Tl_ex pr_Tl pr_ext)
open MvPolynomial (eval)
local notation "gf" => F16.CoxeterMatrix.geometricForm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem uS_ep (he : Even m) (j : B) : uS χ m j = (EVEN.ep χ m j : ℂ) := by
  obtain ⟨k, rfl⟩ := he
  unfold ODDPLAN.uS EVEN.ep
  split_ifs
  · rw [show (k + k) / 2 = k by omega, ← two_mul, pow_mul, Complex.I_sq]; push_cast; rfl
  · simp

theorem ep_sq (j : B) : EVEN.ep χ m j * EVEN.ep χ m j = 1 := by
  unfold EVEN.ep; split_ifs
  · rw [← mul_pow]; norm_num
  · norm_num

/-- a real point of the open chamber -/
theorem pt_ex (cs : CoxeterSystem M W) : ∃ x : B →₀ ℝ, ∀ j, gf M (simpleRoot j) x = 1 := by
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  refine ⟨∑ i, ω i, fun j => ?_⟩
  have h : ∀ i, gf M (simpleRoot j) (ω i) = if j = i then 1 else 0 := fun i => hω i j
  rw [map_sum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]

/-- the half turn of a flat function that is the restriction of a polynomial is the polynomial at the reflected point -/
theorem turn_poly {j : B} {f g : (B → ℂ) → ℂ} {P : MvPolynomial B ℂ} (hP : ∀ z ∈ tube M, eval z P = f z) (h : IsTurnm cs χ m 1 j f g) :
    ∀ z ∈ tube M, z ∈ Dj cs (-1) j → g z = eval (wC cs (cs.simple j) z) P := by
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨x, hx⟩ := pt_ex cs
  have hp : ∀ i, pr M (simpleRoot i) ((1 + Complex.I) • cv x) = 1 + Complex.I := fun i => by rw [map_smul, CLSOL.pr_cv, hx]; simp
  have ht : (1 + Complex.I) • cv x ∈ tube M := fun i => by rw [hp]; simp
  have hd : (1 + Complex.I) • cv x ∈ Dj cs 1 j := (CLHREAL.mem_Dj (cs := cs)).2 ⟨fun b hb _ => CLHREAL.re_pos cs hb ht, by rw [hp]; simp⟩
  have key : EqOn F (fun z => eval z P) (Dj cs 1 j) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (h1 z hz).1) (fun z _ => POLYM.eval_an P z) (CLHREAL.convex_Dj cs 1 j).isPreconnected hd (by
      filter_upwards [OBEDGE.isOpen_tube.mem_nhds ht, (CLHREAL.isOpen_Dj cs 1 j).mem_nhds hd] with z a1 a2
      rw [h2 z a1 a2, hP z a1])
  intro z hz hz'
  have h4 : wC cs (cs.simple j) z ∈ Dj cs 1 j := HREALM.Dj_flip cs hz'
  rw [h3 z hz (by rw [wa_eq]; exact h4), wa_eq]; exact key h4

/-- **the numbers of the simple reflections**, from the half turns (3.3): `s_j` acts on the `q_k` as on the `α_k` -/
theorem numbers (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) :
    ∃ (p : B → (B → ℂ) → ℂ) (P : B → MvPolynomial B ℂ) (a : B → B → ℝ) (c : B → ℝ), IsEdgeBasism cs χ m ω p ∧ PD cs χ m p P a ∧ (∀ j, ∀ x ∈ oCh M, 0 < (p j (re2c x)).re) ∧
      (∀ k, 0 < EVEN.ep χ m k * c k) ∧ ∀ j k, c k * a j k = -2 * gf M (simpleRoot j) (simpleRoot k) * c j := by
  obtain ⟨p, b1, b2, -, b4, b5, -, -, -, ht⟩ := Z3Wall.lem_wall (cs := cs) hM χ hm hω
  let r : B → ℝ := fun j => (p j (cv (ω j))).re
  have hr : ∀ j, 0 < r j := fun j => (b5 j).2
  have hr0 : ∀ j, (r j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hr j).ne'
  have hrp : ∀ j, p j (cv (ω j)) = (r j : ℂ) := fun j => Complex.ext rfl (by simp [(b5 j).1])
  let p0 : B → (B → ℂ) → ℂ := fun j z => (r j : ℂ)⁻¹ * p j z
  have hp0 : IsEdgeBasism cs χ m ω p0 := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · have := BOUNDM.BVm.lin cs χ m (b1 j) (b1 j) (r j : ℂ)⁻¹ 0
      simpa using this
    · show (r j : ℂ)⁻¹ * p j (cv (ω i)) = _
      split_ifs with h
      · subst h; rw [hrp, inv_mul_cancel₀ (hr0 _)]
      · rw [b4 j i h, mul_zero]
  obtain ⟨P, a, D⟩ := PD.ex cs hm he hM hω hp0
  have hPp : ∀ k, ∀ z ∈ tube M, (r k : ℂ) * eval z (P k) = p k z := fun k z hz => by
    rw [D.cl k z (subset_closure hz)]; show (r k : ℂ) * ((r k : ℂ)⁻¹ * p k z) = _
    rw [mul_inv_cancel_left₀ (hr0 k)]
  refine ⟨p0, P, a, fun k => EVEN.ep χ m k * r k, hp0, D, fun j x hx => ?_, fun k => ?_, fun j k => ?_⟩
  · show 0 < ((r j : ℂ)⁻¹ * p j (re2c x)).re
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]; exact mul_pos (inv_pos.2 (hr j)) (b2 j x hx).2
  · rw [← mul_assoc, ep_sq, one_mul]; exact hr k
  · by_cases hkj : k = j
    · subst hkj; rw [D.neg, F16.Glue.geometricForm_simpleRoot_self]; ring
    -- the half turn of `q_k`, on an open set
    have h1 := turn_poly (P := MvPolynomial.C (uS χ m k * (r k : ℂ)) * P k) (fun z hz => by rw [map_mul, MvPolynomial.eval_C, mul_assoc, hPp k z hz]) (ht j k)
    have hpow : ((-1 : ℂ)) ^ m = 1 := he.neg_one_pow
    have h2 : ∀ z ∈ tube M ∩ Dj cs (-1) j, ((uS χ m k * r k * a j k - (Z3Wall.Gam M j k : ℂ) * (uS χ m j * r j)) : ℂ) * eval z (P j) = 0 := fun z hz => by
      have h3 := h1 z hz.1 hz.2
      rw [map_mul, MvPolynomial.eval_C, D.act] at h3
      unfold Z3Wall.Tq at h3
      dsimp only at h3
      rw [ite_eq_right hkj, ← hPp k z hz.1, ← hPp j z hz.1, hpow, ite_self] at h3
      linear_combination -h3
    have h4 : (uS χ m k * r k * a j k - (Z3Wall.Gam M j k : ℂ) * (uS χ m j * r j) : ℂ) = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := pt_ex cs
      have hp : ∀ i, pr M (simpleRoot i) ((1 - Complex.I) • cv x) = 1 - Complex.I := fun i => by rw [map_smul, CLSOL.pr_cv, hx]; simp
      have ht' : (1 - Complex.I) • cv x ∈ tube M := fun i => by rw [hp]; simp
      have hd : (1 - Complex.I) • cv x ∈ Dj cs (-1) j := (CLHREAL.mem_Dj (cs := cs)).2 ⟨fun b hb _ => CLHREAL.re_pos cs hb ht', by rw [hp]; simp⟩
      have h5 := ent_ext (fun z => POLYM.eval_an (P j) z) (fun z => (analyticAt_const : AnalyticAt ℂ (fun _ => (0 : ℂ)) z)) (OBEDGE.isOpen_tube.inter (CLHREAL.isOpen_Dj cs (-1) j)) ⟨_, ht', hd⟩
        (fun z hz => (mul_eq_zero.1 (h2 z hz)).resolve_left hne) (cv (ω j))
      have h6 : eval (cv (ω j)) (P j) = 1 := by
        rw [D.cl j _ (by rw [CLBOUND.cv_re2c]; exact CLBOUND.re2c_cl cs χ hM (CLBOUND.wt_cl hω j)), hp0.2, ite_eq_left rfl]
      rw [h6] at h5; exact one_ne_zero h5
    rw [uS_ep he, uS_ep he] at h4
    have h5 : EVEN.ep χ m k * r k * a j k - Z3Wall.Gam M j k * (EVEN.ep χ m j * r j) = 0 := by exact_mod_cast h4
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    unfold Z3Wall.Gam at h5
    linear_combination h5

/-- **step (a)**: the equivariant polynomial flat map `q = ∑ q_j ω_j` -/
theorem q_construct {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (he : Even m) :
    ∃ Q, EVEN.IsQ cs χ m Q := by
  classical
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨p, P, a, c, hp, D, hpos, hc, hca⟩ := numbers (cs := cs) (χ := χ) hM hm he hω
  have hc0 : ∀ k, c k ≠ 0 := fun k h => by have := hc k; rw [h, mul_zero] at this; exact lt_irrefl _ this
  obtain ⟨T, hT⟩ := Tl_ex (M := M) hc0 hω
  have hTp : ∀ y j, pr M (simpleRoot j) (T y) = c j * y j := fun y j => by rw [hT]; exact pr_Tl hω y j
  have hTi : ∀ y i, T y i = ∑ k, ((c k : ℂ) * y k) * ((ω k i : ℝ) : ℂ) := fun y i => by
    rw [hT]; show (∑ k, ((c k : ℂ) * y k) • cv (ω k)) i = _
    rw [Finset.sum_apply]; rfl
  -- a combination of the coordinates of `Q` is one of the polynomials, and back
  have hsimple : ∀ (j : B) z, T (Fm P (wC cs (cs.simple j) z)) = wC cs (cs.simple j) (T (Fm P z)) := fun j z => by
    refine pr_ext hc0 hω fun k => ?_
    rw [pr_s, hTp, hTp, hTp, Fm_act cs D]
    have h1 : ((c k * a j k : ℝ) : ℂ) = ((-2 * gf M (simpleRoot j) (simpleRoot k) * c j : ℝ) : ℂ) := by rw [hca]
    push_cast at h1
    linear_combination Fm P z j * h1
  refine ⟨fun z => T (Fm P z), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z => (T.toContinuousLinearMap.analyticAt _).comp (Fm_an P z)
  · intro t z
    show T (Fm P (t • z)) = _
    rw [Fm_smul cs D, map_smul]; rfl
  · obtain ⟨δ, h0, h1⟩ := TUBEM.lower cs D hm hM hω hp
    refine ⟨δ / (‖(T.symm : (B → ℂ) →L[ℂ] (B → ℂ))‖ + 1), by positivity, fun z => ?_⟩
    have h2 := (T.symm : (B → ℂ) →L[ℂ] (B → ℂ)).le_opNorm (T (Fm P z))
    have h3 : (T.symm : (B → ℂ) →L[ℂ] (B → ℂ)) (T (Fm P z)) = Fm P z := T.symm_apply_apply _
    rw [h3] at h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h4 : δ * ‖z‖ ^ EVEN.deg χ m ≤ ‖Fm P z‖ := h1 z
    nlinarith [norm_nonneg (T (Fm P z))]
  · intro g
    refine cs.simple_induction_left (p := fun g => ∀ z, T (Fm P (EVEN.wC cs g z)) = EVEN.wC cs g (T (Fm P z))) g (fun z => ?_) fun g j ih z => ?_
    · rw [wC_eq, wC_eq, wC_one, wC_one]
    · simp only [wC_eq] at ih ⊢
      rw [wC_mul, hsimple, ih, wC_mul]
  · intro z
    have h1 : (fun i => (starRingEnd ℂ) (z i)) = CJ B z := by funext i; rw [CJ_apply]
    funext i
    show T (Fm P _) i = (starRingEnd ℂ) (T (Fm P z) i)
    rw [h1, hTi, hTi, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fm_conj hm hM hω hp D, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  · intro z
    have h1 : fderiv ℂ (fun z => T (Fm P z)) z = (T : (B → ℂ) →L[ℂ] (B → ℂ)).comp (fderiv ℂ (Fm P) z) :=
      (T.toContinuousLinearMap.hasFDerivAt.comp z (Fm_an P z).differentiableAt.hasFDerivAt).fderiv
    rw [h1, ContinuousLinearMap.isInvertible_equiv_comp]
    refine ⟨fun h => ?_, fun h => TUBEM.Fm_inv cs D hm h⟩
    refine TUBEM.jac_reg cs D hm fun h2 => ?_
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h2
    refine hv (h.injective ?_)
    rw [map_zero]
    funext i
    rw [TUBEM.Fm_fd cs D hm]
    have := congrFun hv' i
    rw [Matrix.mulVec, dotProduct] at this
    rw [← this]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro z₀ hz₀ f
    constructor
    · intro hf
      have h1 : (CLSOL.Jm (fun i z => MvPolynomial.eval z (P i)) z₀).det ≠ 0 := by
        obtain ⟨c, hc, h1⟩ := D.jac
        rw [h1]; exact mul_ne_zero hc (pow_ne_zero m (CLSOL.prodF_ne cs hz₀))
      obtain ⟨b, hb, -⟩ := POLYM.span_uniq cs hz₀ (fun j => D.sol j z₀ hz₀) h1 hf
      -- the polynomials in the coordinates of `Q`
      let L : (B → ℂ) →ₗ[ℂ] ℂ := ∑ j, (b j) • (LinearMap.proj j ∘ₗ (T.symm : (B → ℂ) →L[ℂ] (B → ℂ)).toLinearMap)
      have hL : ∀ z, L (T (Fm P z)) = ∑ j, b j * MvPolynomial.eval z (P j) := fun z => by
        simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (T.symm : (B → ℂ) →L[ℂ] (B → ℂ)) (T (Fm P z)) = Fm P z := T.symm_apply_apply _
        exact congrArg (fun u => b j * u) (congrFun this j)
      refine ⟨fun i => L (Pi.single i 1), hb.mono fun z hz => ?_⟩
      rw [hz, ← hL, LinearMap.pi_apply_eq_sum_univ L]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, mul_comm]; congr 2; funext k; simp [Pi.single_apply, eq_comm]
    · rintro ⟨b, hb⟩
      have h1 := HREALM.sol_sum cs χ m Finset.univ (fun j => D.sol j z₀ hz₀) fun k => ∑ i, b i * ((c k : ℂ) * ((ω k i : ℝ) : ℂ))
      refine SOLM.isSol_congr cs χ m (hb.mono fun z hz => ?_) h1
      rw [hz]
      simp only [hTi, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [show Fm P z i = MvPolynomial.eval z (P i) from rfl]; ring
  · rintro z ⟨v, rfl, hv⟩ j
    have h1 : ∀ i, 0 < prR M (simpleRoot i) v := fun i => by
      have := hv i
      rwa [show EVEN.rc v = re2c v from rfl, OBEDGE.pr_re2c, Complex.ofReal_re] at this
    have h2 : v ∈ cCh M := fun i => (h1 i).le
    have h3 : Fm P (EVEN.rc v) j = p j (re2c v) := D.cl j _ (CLBOUND.re2c_cl cs χ hM h2)
    show 0 < EVEN.ep χ m j * (pr M (simpleRoot j) (T (Fm P (EVEN.rc v)))).re
    rw [hTp, h3, Complex.re_ofReal_mul, ← mul_assoc]
    exact mul_pos (hc j) (hpos j v h1)

/-- a polynomial that is `l^k` times a continuous function near a point of the hyperplane `l = 0` is divisible by `l^k` -/
theorem pow_dvd {l : (B → ℂ) →L[ℂ] ℂ} (hl : l ≠ 0) {x₀ : B → ℂ} (h0 : l x₀ = 0) {e : (B → ℂ) → ℂ} (he : ∀ᶠ z in 𝓝 x₀, ContinuousAt e z) :
    ∀ (k : ℕ) (P : MvPolynomial B ℂ), (∀ᶠ z in 𝓝 x₀, eval z P = l z ^ k * e z) → NFEXP.lf l ^ k ∣ P := by
  obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by by_contra h; push Not at h; exact hl (ContinuousLinearMap.ext h)
  intro k
  induction k with
  | zero => intro P _; rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    intro P hP
    -- `P` is zero on the hyperplane
    have h1 : NFEXP.lf l ∣ P := by
      refine NFEXP.dvd_of_vanish hl fun x hx => ?_
      have h2 : ∀ᶠ t : ℂ in 𝓝 0, eval (x₀ + t • (x - x₀)) P = 0 := by
        have h3 : Tendsto (fun t : ℂ => x₀ + t • (x - x₀)) (𝓝 0) (𝓝 x₀) := by
          have : Continuous fun t : ℂ => x₀ + t • (x - x₀) := by fun_prop
          simpa using this.tendsto 0
        filter_upwards [h3.eventually hP] with t ht
        rw [ht, map_add, map_smul, map_sub, hx, h0]; simp
      have h4 : AnalyticOnNhd ℂ (fun t : ℂ => eval (x₀ + t • (x - x₀)) P) univ := fun t _ =>
        (POLYM.eval_an P _).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      have h5 := AnalyticOnNhd.eq_of_eventuallyEq h4 (fun t _ => analyticAt_const) (z₀ := 0) h2
      have h6 := congrFun h5 1
      simpa using h6
    obtain ⟨Q, rfl⟩ := h1
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih Q ?_)
    have h7 : ∀ᶠ z in 𝓝 x₀, l z ≠ 0 → eval z Q = l z ^ k * e z := by
      filter_upwards [hP] with z hz hne
      rw [map_mul, NFEXP.eval_lf] at hz
      refine mul_left_cancel₀ hne ?_
      rw [hz]; ring
    filter_upwards [h7.eventually_nhds, he] with z hz hze
    -- the points off the hyperplane are dense
    have h8 : Tendsto (fun t : ℂ => z + t • v) (𝓝 0) (𝓝 z) := by
      have : Continuous fun t : ℂ => z + t • v := by fun_prop
      simpa using this.tendsto 0
    have h9 : ∀ᶠ t : ℂ in 𝓝[≠] 0, l (z + t • v) ≠ 0 := by
      by_cases hz0 : l z = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [map_add, map_smul, hz0, zero_add]; exact mul_ne_zero ht hv
      · exact ((l.continuous.continuousAt.tendsto.comp h8).eventually_ne hz0).filter_mono nhdsWithin_le_nhds
    have h10 : Tendsto (fun t : ℂ => eval (z + t • v) Q) (𝓝[≠] 0) (𝓝 (eval z Q)) := ((POLYM.eval_an Q z).continuousAt.tendsto.comp h8).mono_left nhdsWithin_le_nhds
    have h11 : Tendsto (fun t : ℂ => l (z + t • v) ^ k * e (z + t • v)) (𝓝[≠] 0) (𝓝 (l z ^ k * e z)) := (((l.continuous.continuousAt.tendsto.pow k).mul hze.tendsto).comp h8).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h10.congr' ?_) h11
    filter_upwards [h9, (h8.mono_left nhdsWithin_le_nhds).eventually hz] with t a1 a2 using a2 a1

/-- **step (b)**: Lemma 3.2 on the open walls and equivariance -/
theorem dvd_wall (hM : IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) {u : B →₀ ℝ} (hu : u ∈ roots cs) :
    NFEXP.lf (pr M u) ^ (m + 1) ∣ ∑ i, MvPolynomial.C (pr M u (Pi.single i 1)) * q i := by
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨p, b1, b2, b3, b4, b5, b6, b7, -, -⟩ := Z3Wall.lem_wall (cs := cs) hM χ hm hω
  have hev : ∀ (u : B →₀ ℝ) z, eval z (∑ i, MvPolynomial.C (pr M u (Pi.single i 1)) * q i) = pr M u fun i => eval z (q i) := fun u z => by
    rw [map_sum, NFEXP.clm_sum (pr M u) fun i => eval z (q i)]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, MvPolynomial.eval_C]
  have hne : ∀ j, (pr M (simpleRoot j)) ≠ 0 := fun j h => by
    obtain ⟨x, hx⟩ := pt_ex cs
    have := congrArg (fun l : (B → ℂ) →L[ℂ] ℂ => l (cv x)) h
    simp only [CLSOL.pr_cv, hx] at this
    simp at this
  -- the simple roots
  have hs : ∀ j, NFEXP.lf (pr M (simpleRoot j)) ^ (m + 1) ∣ ∑ i, MvPolynomial.C (pr M (simpleRoot j) (Pi.single i 1)) * q i := fun j => by
    let f : (B → ℂ) → ℂ := fun z => pr M (simpleRoot j) fun i => eval z (q i)
    have hf : ∀ z ∈ tube M, IsSolm cs χ m f z := fun z hz =>
      (hQ.sol z (fun u hu => Z3Flat.nm_iff.1 (OBEDGE.noMirror_tube cs) z hz _ (LINEZ.pos_root cs hu)) _).2 ⟨fun i => ((gf M (simpleRoot j) (simpleRoot i) : ℝ) : ℂ), Eventually.of_forall fun y => CLFOLDOPP.pr_apply _ _⟩
    have hfc : Continuous f := (pr M (simpleRoot j)).continuous.comp (continuous_pi fun i => MvPolynomial.continuous_eval (q i))
    have hw : ∀ x : B → ℝ, prR M (simpleRoot j) x = 0 → f (re2c x) = 0 := fun x h0 => by
      have h2 : pr M (simpleRoot j) (re2c x) = 0 := by rw [OBEDGE.pr_re2c, h0, Complex.ofReal_zero]
      have h1 : wC cs (cs.simple j) (re2c x) = re2c x := funext fun i => by rw [EV6Q.wC_co, h2]; simp
      have h3 : f (wC cs (cs.simple j) (re2c x)) = -f (re2c x) := by
        have h4 := hQ.equi (cs.simple j) (re2c x)
        rw [wC_eq, wC_eq] at h4
        show pr M _ (fun i => eval _ (q i)) = _
        rw [h4, CLHREAL.pr_sj_self]
      rw [h1] at h3; exact self_eq_neg.1 h3
    obtain ⟨c, hc⟩ := (b7 j f hf).1 fun x _ h0 => by rw [← hw x h0]; exact (hfc.tendsto _).mono_left nhdsWithin_le_nhds
    obtain ⟨N, e, n1, n2, n3, -, n5⟩ := b6 j
    -- a point of the open wall
    obtain ⟨x, hx1, hx2⟩ : ∃ x : B → ℝ, prR M (simpleRoot j) x = 0 ∧ ∀ k, k ≠ j → 0 < prR M (simpleRoot k) x := by
      have hg : ∀ k, prR M (simpleRoot k) (fun i => (∑ l ∈ Finset.univ.erase j, ω l) i) = if k = j then 0 else 1 := fun k => by
        rw [OBEDGE.prR_coe, map_sum]
        have h : ∀ i, gf M (simpleRoot k) (ω i) = if k = i then 1 else 0 := fun i => hω i k
        rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq]
        by_cases hk : k = j <;> simp [hk]
      exact ⟨_, by rw [hg, ite_eq_left rfl], fun k hk => by rw [hg, ite_eq_right hk]; exact one_pos⟩
    have hxN := n2 x hx1 hx2
    have hxc : re2c x ∈ closure (tube M) := CLBOUND.re2c_cl cs χ hM fun k => by
      by_cases hk : k = j
      · rw [hk, hx1]
      · exact (hx2 k hk).le
    refine pow_dvd (hne j) (x₀ := re2c x) (by rw [OBEDGE.pr_re2c, hx1, Complex.ofReal_zero]) (e := fun z => c * e z) ?_ _ _ ?_
    · filter_upwards [n1.mem_nhds hxN] with z hz using continuousAt_const.mul (n3 z hz).continuousAt
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 n1 _ hxN
      obtain ⟨y, hy, hyb⟩ := Metric.mem_closure_iff.1 hxc ε hε
      have hyb' : y ∈ Metric.ball (re2c x) ε := by rw [Metric.mem_ball, dist_comm]; exact hyb
      have key : EqOn f (fun z => pr M (simpleRoot j) z ^ (m + 1) * (c * e z)) (Metric.ball (re2c x) ε) :=
        AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => ((pr M (simpleRoot j)).analyticAt _).comp (AnalyticAt.pi fun i => POLYM.eval_an (q i) z))
          (fun z hz => (((pr M (simpleRoot j)).analyticAt z).pow _).mul (analyticAt_const.mul (n3 z (hb hz)))) (convex_ball _ _).isPreconnected hyb' (by
            filter_upwards [OBEDGE.isOpen_tube.mem_nhds hy, Metric.isOpen_ball.mem_nhds hyb'] with z a1 a2
            rw [hc z a1, n5 z ⟨hb a2, a1⟩]; ring)
      filter_upwards [Metric.ball_mem_nhds _ hε] with z hz
      rw [hev]; exact key hz
  -- the other roots
  obtain ⟨w, j, rfl⟩ := hu
  obtain ⟨r, hr⟩ := hs j
  let σ : B → MvPolynomial B ℂ := fun i => NFEXP.lf ((ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).comp (wC cs w⁻¹))
  have hσ : ∀ (P : MvPolynomial B ℂ) z, eval z (MvPolynomial.bind₁ σ P) = eval (wC cs w⁻¹ z) P := fun P z => by
    rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
    congr 2
    funext i; exact NFEXP.eval_lf _ _
  refine ⟨MvPolynomial.bind₁ σ r, MvPolynomial.funext fun z => ?_⟩
  have h1 := congrArg (eval (wC cs w⁻¹ z)) hr
  have h2 := hQ.equi w⁻¹ z
  rw [wC_eq, wC_eq] at h2
  rw [hev, map_mul, map_pow, NFEXP.eval_lf, h2, CLHREAL.pr_wC, CLHREAL.pr_wC, inv_inv] at h1
  rw [hev, map_mul, map_pow, NFEXP.eval_lf, hσ]
  exact h1
end MilnorFibres.EvenConstruction
#print axioms MilnorFibres.EvenConstruction.q_construct
#print axioms MilnorFibres.EvenConstruction.dvd_wall
