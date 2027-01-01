/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LocClosed
public import Library.MilnorTools.DetNeReg
public import Library.MilnorTools.HopfGeTwo

@[expose] public section

/-!
# The Milnor fibre at even levels

HAND PROOF. `m ≥ 2` is even, `D = mh + 2`, and `q` is the `W`-equivariant polynomial map of degree `mh/2 + 1` whose components are flat functions of level `m`.
1. (`dvd_q`) The component `(u, q)` along a root `u` is divisible by `(u, ·)^(m+1)`. It vanishes on the mirror of `u`, and the flat equation gives the order.
2. (`flat_fq`, `flat_mul`, `flat_ex`) In orthonormal coordinates `q` has the properties of the flat map of level `m`, and such a map is unique up to a factor. So `q` is a real multiple of it. In particular its Jacobian determinant is a constant times the product of the powers `(u, ·)^m`.
3. (`sq_good`) So `P = ⟨q, q⟩` is `W`-invariant and homogeneous of degree `D`, and its partial derivatives vanish together only at `0`. So `P` is a good form.
4. (`retr_ex`) The level `{P = 1}` retracts, with the symmetries, to its points where `q` is real.
5. (`cone_he`) On the cone of the points where `q` is real, `P > 0` off `0`. So `z ↦ P(z)^(-1/D) z` maps the cone without `0` to `{P = 1}`, and with step 4 it is an equivariant homotopy equivalence.
6. (`unitProof_EVENFREE`) For even `m` the complex of level `m` is equivariantly homotopy equivalent to this cone (`unitProof_EVENCONE`). The Milnor fibres of all good forms of degree `D` are equivariantly equivalent. So the complex is equivalent to each of them, for the action of `W` and of the `D`-th roots of unity.

FIDELITY. This is a support file. `UNIT_EVENFREE` is the form for the library: each finite irreducible Coxeter system, each even `m ≥ 2`, no hypothesis from the literature. The printed theorem on the even levels has its own Lean statement in the folder `MilnorFibres/`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

set_option linter.deprecated false

noncomputable section

namespace EVFREE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open EVMIL

open MvPolynomial (eval pderiv X C aeval)

open NCCount (IsReflIn)

open scoped RealInnerProductSpace Matrix

section Dv

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the component of the flat map along a positive root `u` is divisible by `u^(m+1)` -/
theorem dvd_q (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs) :
    NFEXP.lf (pr M u) ^ (m + 1) ∣ ∑ i, C (pr M u (Pi.single i 1)) * q i := by
  have ew : ∀ (g : W) z, CLHREAL.wC cs g z = EVEN.wC cs g z := fun g z => by simp [EVEN.wC, CLHREAL.wC]
  have hN : NFORM.IsQ cs χ m (NFEXP.Qm q) := ⟨hQ.ana, hQ.hom, hQ.grow, fun g z => by rw [ew, ew]; exact hQ.equi g z, hQ.real, hQ.inv, hQ.sol, fun z hz => hQ.chm z (by obtain ⟨v, rfl, h⟩ := hz; exact ⟨v, rfl, h⟩)⟩
  obtain ⟨c, hS⟩ := hN.toSys
  have hG : NFEXP.Good q (CLHREAL.PR cs) (fun b => pr M b) cv m 0 (r := 1) (fun _ => CLHREAL.PR cs) (fun _ => ContinuousLinearMap.id ℂ _) (fun _ => m / 2 * χ.order) := by
    refine ⟨fun _ => ⟨fun x => rfl, Finset.Subset.refl _, fun b _ => map_zero _, fun b hb => ?_, fun b _ => rfl, fun b _ x => rfl, fun b hb _ hn => absurd hb hn, fun b hb z => ?_, fun x hx => ?_, fun x => ?_⟩, fun i j h => absurd (Subsingleton.elim i j) h, fun b hb _ => ⟨0, hb⟩, fun _ => ?_⟩
    · rw [CLHREAL.pr_cv, NFORM.one_PR cs hb]; simp
    · have h1 := hN.equi (rootRefl cs b) z
      rwa [NFORM.wC_refl cs hb, NFORM.wC_refl cs hb] at h1
    · exact NFORM.nondeg cs fun i => hx _ (CLHREAL.simple_PR cs i)
    · exact NFORM.cas_pos hM χ he x
    · have h1 := NFORM.order_ne hM χ
      have h2 : m / 2 ≠ 0 := by obtain ⟨k, rfl⟩ := he; omega
      exact Nat.mul_ne_zero h2 h1
  exact hG.dvd_comp hS (by omega) (fun b hb b' hb' h => NFORM.prop_PR cs hb hb' h) (j := 0) hu

theorem root_sign {x : B →₀ ℝ} (hx : x ∈ roots cs) : IsNonneg x ∨ IsNonneg (-x) := by
  refine (F73.Bridge.root_nonneg_or_nonpos cs hx).1.imp id fun h i => ?_
  have := h i
  simpa using this

end Dv

section Tr

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} (R : C86.Rlz cs n)

/-- the inverse of the coordinate change `T` -/
def S (y : Fin n → ℂ) : B → ℂ := ∑ k, y k • cv (R.φ.symm (EuclideanSpace.single k (1 : ℝ)))

theorem T_S (y : Fin n → ℂ) : T R (S R y) = y := by
  funext j
  rw [S, T_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [T_smul, T_cv, LinearEquiv.apply_symm_apply]; simp [NCL.cr]
  · intro k _ hk; rw [T_smul, T_cv, LinearEquiv.apply_symm_apply]; simp [NCL.cr, hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem T_inj {y z : B → ℂ} (h : T R y = T R z) : y = z := by
  have h1 : T R (y + (-1 : ℂ) • z) = 0 := by rw [T_add, T_smul, h]; simp
  have h2 := T_inj0 R h1
  rw [neg_one_smul, ← sub_eq_add_neg] at h2
  exact sub_eq_zero.1 h2

theorem S_T (z : B → ℂ) : S R (T R z) = z := T_inj R (T_S R _)

theorem T_cont : Continuous (T R) := by unfold T; fun_prop

theorem S_cont : Continuous (S R) := by unfold S; fun_prop

/-- the inverse substitution -/
def sbi (p : MvPolynomial B ℂ) : MvPolynomial (Fin n) ℂ := aeval (fun b => ∑ k, C (((R.φ.symm (EuclideanSpace.single k (1 : ℝ))) b : ℝ) : ℂ) * X k) p

theorem sbi_eval (p : MvPolynomial B ℂ) (y : Fin n → ℂ) : eval y (sbi R p) = eval (S R y) p := by
  have h1 : (eval y).comp (aeval (fun b => ∑ k, C (((R.φ.symm (EuclideanSpace.single k (1 : ℝ))) b : ℝ) : ℂ) * X k) : MvPolynomial B ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom = eval (S R y) := by
    ext s
    · simp
    · simp [S, cv, mul_comm]
  exact congrArg (fun φ : MvPolynomial B ℂ →+* ℂ => φ p) h1

/-- the polynomial map `q` in the orthonormal coordinates -/
def fq (q : B → MvPolynomial B ℂ) (i : Fin n) : MvPolynomial (Fin n) ℂ := ∑ b, C (((R.φ (simpleRoot b)).ofLp i : ℝ) : ℂ) * sbi R (q b)

theorem fq_eval (q : B → MvPolynomial B ℂ) (y : Fin n → ℂ) : (fun i => eval y (fq R q i)) = T R fun b => eval (S R y) (q b) := by
  funext i; simp [fq, T, sbi_eval, mul_comm]

/-- the Coxeter form in the orthonormal coordinates -/
theorem pr_T (u : B →₀ ℝ) (z : B → ℂ) : pr M u z = NCL.cr (R.φ u).ofLp ⬝ᵥ T R z := by
  obtain ⟨x, y, rfl⟩ := CLHREAL.ptt_surj z
  have h1 : CLHREAL.ptt x y = cv x + Complex.I • cv y := by funext b; simp [CLHREAL.ptt, cv]
  have h2 : ∀ v : B →₀ ℝ, pr M u (cv v) = NCL.cr (R.φ u).ofLp ⬝ᵥ T R (cv v) := fun v => by
    rw [CLHREAL.pr_cv, T_cv, ← R.inner, NCL.inner_dot]; simp [dotProduct, NCL.cr]
  rw [h1, map_add, map_smul, T_add, T_smul, dotProduct_add, dotProduct_smul, h2, h2]

variable {χ : Bicolouring cs} {m : ℕ}

theorem dvd_fq (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) {u : B →₀ ℝ} (hu : u ∈ roots cs) :
    FLATMAP.lf (R.φ u) ^ (m + 1) ∣ FLATMAP.pair (R.φ u) (fq R q) := by
  have key : ∀ v ∈ CLHREAL.PR cs, FLATMAP.lf (R.φ v) ^ (m + 1) ∣ FLATMAP.pair (R.φ v) (fq R q) := fun v hv => by
    obtain ⟨r, hr⟩ := dvd_q hM hm he hQ hv
    refine ⟨sbi R r, NCL.pext fun y => ?_⟩
    have h1 := congrArg (eval (S R y)) hr
    rw [map_mul, map_pow, NFEXP.eval_lf] at h1
    rw [FLATMAP.eval_pair, fq_eval, ← pr_T, map_mul, map_pow, FLATMAP.eval_lf, sbi_eval]
    rw [show NCL.cr (R.φ v).ofLp ⬝ᵥ y = pr M v (S R y) by rw [pr_T R, T_S], ← h1, map_sum]
    conv_lhs => rw [show (fun b => eval (S R y) (q b)) = ∑ i, eval (S R y) (q i) • (Pi.single i 1 : B → ℂ) by funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_mul, MvPolynomial.eval_C, smul_eq_mul, mul_comm]
  rcases root_sign hu with h | h
  · exact key u ((CLHREAL.mem_PR cs).2 ⟨hu, h⟩)
  · have h1 := key (-u) ((CLHREAL.mem_PR cs).2 ⟨by
      obtain ⟨w, i, rfl⟩ := hu
      refine ⟨w * cs.simple i, i, ?_⟩
      rw [map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self, ← map_neg]
      congr 1; module, h⟩)
    have e1 : FLATMAP.lf (R.φ (-u)) = -FLATMAP.lf (R.φ u) := by simp [FLATMAP.lf]
    have e2 : FLATMAP.pair (R.φ (-u)) (fq R q) = -FLATMAP.pair (R.φ u) (fq R q) := by simp [FLATMAP.pair]
    rw [e1, e2, dvd_neg] at h1
    refine dvd_trans ?_ h1
    rw [neg_pow]; exact Dvd.intro_left _ rfl

/-- the normal vectors of a reflection are the multiples of a root -/
theorem root_of {b : NCL.EV n} {w : W} (h : IsReflIn b (R.f w)) : ∃ u ∈ roots cs, ∃ r : ℝ, r ≠ 0 ∧ R.φ u = r • b := by
  obtain ⟨v, i, rfl⟩ := (R.refl_iff w).1 ⟨b, h⟩
  refine ⟨_, ⟨v, i, rfl⟩, ?_⟩
  set u := F16.CoxeterSystem.geometricRepresentation cs v (simpleRoot i) with hu
  have h1 : F16.CoxeterSystem.geometricRepresentation cs (v * cs.simple i * v⁻¹) u = -u := by
    rw [hu, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self, ← map_neg]
    congr 1; module
  have h2 := h.2 (R.φ u)
  rw [R.apply, h1, map_neg] at h2
  have h3 : R.φ u = (⟪b, R.φ u⟫ / ⟪b, b⟫) • b := by
    have h4 : (2 : ℝ) • R.φ u = (2 * ⟪b, R.φ u⟫ / ⟪b, b⟫) • b := by
      rw [two_smul]; nth_rw 1 [← neg_neg (R.φ u)]; rw [h2]; abel
    rw [mul_div_assoc, mul_smul] at h4
    exact smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) h4
  refine ⟨_, fun h0 => ?_, h3⟩
  rw [h0, zero_smul] at h3
  have h5 : u = 0 := R.φ.injective (by rw [h3, map_zero])
  rw [h5, neg_zero] at h1
  have h6 : (F16.CoxeterSystem.geometricRepresentation cs v⁻¹) u = simpleRoot i := by
    rw [hu, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [h5, map_zero] at h6
  exact F16.Glue.simpleRoot_ne_zero (B := B) i h6.symm

theorem flat_fq (hM : F16.IsIrreducible M) {k : ℕ} (hk : 1 ≤ k) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ (k + k) fun z i => eval z (q i)) : FLATMAP.Flat R.G χ.order k (fq R q) := by
  have S_smul : ∀ (c : ℂ) y, S R (c • y) = c • S R y := fun c y => T_inj R (by rw [T_smul, T_S, T_S])
  refine ⟨fun i => NCL.hom_of_eval fun y => ?_, ?_, ?_⟩
  · have h1 := congrFun (fq_eval R q ((2 : ℂ) • y)) i
    have h2 := congrFun (fq_eval R q y) i
    rw [h1, h2, S_smul, hQ.hom 2 (S R y), T_smul, Pi.smul_apply, smul_eq_mul, EVEN.deg, show (k + k) / 2 = k by omega]
  · rintro g ⟨w, rfl⟩ y
    have h1 : S R (NCL.cmat (R.f w) *ᵥ y) = LINEZ.gC cs w (S R y) := T_inj R (by rw [T_S, T_gC, T_S])
    have h2 := hQ.equi w (S R y)
    rw [wC_gC, wC_gC] at h2
    rw [fq_eval, fq_eval, h1, h2, T_gC]
  · rintro b g ⟨w, rfl⟩ hb
    obtain ⟨u, hu, r, hr, e⟩ := root_of R hb
    have h1 := dvd_fq R hM (by omega : 1 ≤ k + k) ⟨k, rfl⟩ hQ hu
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    have e1 : FLATMAP.lf (R.φ u) = C (r : ℂ) * FLATMAP.lf b := by rw [e]; simp [FLATMAP.lf, Finset.mul_sum, mul_assoc]
    have e2 : FLATMAP.pair (R.φ u) (fq R q) = C (r : ℂ) * FLATMAP.pair b (fq R q) := by rw [e]; simp [FLATMAP.pair, Finset.mul_sum, mul_assoc]
    rw [e1, e2] at h1
    have hU : IsUnit (C (r : ℂ) : MvPolynomial (Fin n) ℂ) := (isUnit_iff_ne_zero.2 hrc).map C
    rw [hU.dvd_mul_left, mul_pow] at h1
    rw [two_mul]
    exact dvd_trans (Dvd.intro_left _ rfl) h1

end Tr

/-- the map `q` is a real multiple of the flat map -/
theorem flat_mul {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (R : C86.Rlz cs (Fintype.card B))
    {k : ℕ} (hk : 1 ≤ k) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ (k + k) fun z i => eval z (q i)) :
    ∃ f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ, FLATMAP.Flat R.G χ.order k f ∧ FLATMAP.DetF R.G k f ∧ FLATMAP.RealOn f ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ z, T R (fun i => eval z (q i)) = (c : ℂ) • fun i => eval (T R z) (f i) := by
  have ho : orderOf (R.e (χ.prod true * χ.prod false)) = χ.order := MulEquiv.orderOf_eq R.e _
  obtain ⟨f, hf, hd, hr, hu⟩ := FLATMAP.unitProof_FLATGEN2 _ R.G _ (R.irr hM) (R.cox rfl χ) k
  rw [ho] at hf hu
  obtain ⟨t, ht⟩ := hu _ (flat_fq R hM hk hQ)
  have h1 : ∀ z, T R (fun i => eval z (q i)) = t • fun i => eval (T R z) (f i) := fun z => by
    have h2 := fq_eval R q (T R z)
    rw [S_T] at h2
    rw [← h2]; funext i; rw [ht i, map_mul, MvPolynomial.eval_C]; rfl
  obtain ⟨b⟩ := hM.1
  have hre : (fun i => (starRingEnd ℂ) ((Pi.single b 1 : B → ℂ) i)) = Pi.single b 1 := by
    funext j; by_cases h : j = b
    · subst h; simp
    · simp [h]
  have h3 := hQ.real (Pi.single b 1)
  rw [hre] at h3
  have h0 : (fun i => eval (Pi.single b 1 : B → ℂ) (q i)) ≠ 0 := fun h => by
    have := GLU.Q_zero hQ h; simpa using congrFun this b
  have h4 : T R (fun i => eval (Pi.single b 1 : B → ℂ) (q i)) ≠ 0 := fun h => h0 (T_inj0 R h)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h4
  have h5 := congrFun (h1 (Pi.single b 1)) i
  have h6 : (T R (fun i => eval (Pi.single b 1 : B → ℂ) (q i)) i).im = 0 := by
    refine Complex.conj_eq_iff_im.1 ?_
    simp only [T, map_sum, map_mul, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun j _ => by rw [← congrFun h3 j]
  have h7 : (eval (T R (Pi.single b 1)) (f i)).im = 0 := by
    have h8 : T R (Pi.single b 1) = fun j => (((R.φ (simpleRoot b)).ofLp j : ℝ) : ℂ) := by funext j; simp [T, Pi.single_apply]
    rw [h8]; exact hr _ i
  rw [Pi.smul_apply, smul_eq_mul] at h5
  set A := T R (fun i => eval (Pi.single b 1 : B → ℂ) (q i)) i
  set F := eval (T R (Pi.single b 1)) (f i)
  have hA : A ≠ 0 := hi
  have hF : F ≠ 0 := fun h => hA (by rw [h5, h, mul_zero])
  have eA : A = (A.re : ℂ) := Complex.ext rfl (by rw [h6]; exact (Complex.ofReal_im _).symm)
  have eF : F = (F.re : ℂ) := Complex.ext rfl (by rw [h7]; exact (Complex.ofReal_im _).symm)
  have et : t = ((A.re / F.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← eA, ← eF, h5, mul_div_cancel_right₀ _ hF]
  refine ⟨f, hf, hd, hr, A.re / F.re, fun h => hA ?_, fun z => by rw [h1, ← et]⟩
  rw [h5, et, h, Complex.ofReal_zero, zero_mul]

theorem flat_ex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (R : C86.Rlz cs (Fintype.card B))
    {k : ℕ} (hk : 1 ≤ k) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ (k + k) fun z i => eval z (q i)) :
    ∃ f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ, FLATMAP.Flat R.G χ.order k f ∧ FLATMAP.DetF R.G k f ∧ FLATMAP.RealOn f ∧
      ∀ z, T R (fun i => eval z (q i)) = fun i => eval (T R z) (f i) := by
  obtain ⟨f, hf, hd, hr, c, hc, h⟩ := flat_mul hM χ R hk hQ
  refine ⟨_, FLATMAP.flat_smul hf (c : ℂ), FLATMAP.detF_smul hd (by exact_mod_cast hc : (c : ℂ) ≠ 0), fun x i => ?_, fun z => ?_⟩
  · rw [map_mul, MvPolynomial.eval_C, Complex.im_ofReal_mul, hr x i, mul_zero]
  · rw [h]; funext i; rw [map_mul, MvPolynomial.eval_C]; rfl

section He

open N3REC (Eqv GHo GEquiv)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem sq_f {χ : Bicolouring cs} (R : C86.Rlz cs (Fintype.card B)) {q : B → MvPolynomial B ℂ} {f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ}
    (h : ∀ z, T R (fun i => eval z (q i)) = fun i => eval (T R z) (f i)) (z : B → ℂ) : eval z (sqQ M q) = eval (T R z) (FLATFORM.sqF f) := by
  rw [sqQ_eval R, h, FLATFORM.sqF, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_pow, pow_two]

/-- the form of the flat map is good -/
theorem sq_good (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1))
    (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) : MILROT.IsGood cs (m * χ.order + 2) (sqQ M q) := by
  refine ⟨sq_hom he hq, sq_inv hQ, fun z hz => ?_⟩
  obtain ⟨k, rfl⟩ := he
  obtain ⟨R⟩ := C86.exists_real cs
  haveI : Finite R.G := (R.irr hM).fin
  obtain ⟨f, hf, hd, -, h⟩ := flat_ex hM χ R (by omega) hQ
  have e : sqQ M q = sb R (FLATFORM.sqF f) := NCL.pext fun z => by rw [sb_eval, sq_f (χ := χ) R h]
  rw [e] at hz
  refine T_inj0 R (FLATFORM.crit_of hf hd _ fun i => ?_)
  refine congrFun (T_ker R (u := fun k => eval (T R z) (pderiv k (FLATFORM.sqF f))) fun b => ?_) i
  rw [← sb_pd]; exact hz b

/-- a vector with real coordinates in the orthonormal basis has real coordinates -/
theorem real_S {n : ℕ} (R : C86.Rlz cs n) {u : B → ℂ} (h : ∀ i, (T R u i).im = 0) (b : B) : (u b).im = 0 := by
  rw [← S_T R u]
  simp only [S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cv, Complex.im_sum, Complex.im_mul_ofReal, h, zero_mul, Finset.sum_const_zero]

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hm2 in
/-- the retraction of the level `{⟨q, q⟩ = 1}` to its points with `q` real, in the coordinates of the simple roots -/
theorem retr_ex (he : Even m) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) (hP : MILROT.IsGood cs (m * χ.order + 2) (sqQ M q)) :
    ∃ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = x) ∧ (∀ x i, (eval (H (1, x)).1 (q i)).im = 0) ∧ (∀ t (x : hP.Lev), (∀ i, (eval x.1 (q i)).im = 0) → H (t, x) = x) ∧
      ∀ (g : MILROT.GG cs (m * χ.order + 2)) t x, H (t, g • x) = g • H (t, x) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨R⟩ := C86.exists_real cs
  obtain ⟨f, hf, hd, hr, h⟩ := flat_ex hM χ R (by omega) hQ
  have ho : orderOf (R.e (χ.prod true * χ.prod false)) = χ.order := MulEquiv.orderOf_eq R.e _
  have hLR := EVRETRACT.unitProof_EVRETRACT.2.1 _ R.G _ (R.irr hM) (R.cox rfl χ) k f (by rw [ho]; exact hf) hd hr
  obtain ⟨⟨H, hH, -⟩, hall⟩ := hLR
  obtain ⟨⟨-, -, h0, h1, h2⟩, h3, -⟩ := hall H hH
  have hs := sq_f (M := M) (χ := χ) R h
  have m1 : ∀ x : hP.Lev, T R x.1 ∈ N3LAST.Lev (FLATFORM.sqF f) := fun x => (hs x.1).symm.trans x.2
  have m2 : ∀ y : N3LAST.Lev (FLATFORM.sqF f), S R y.1 ∈ hP.Lev := fun y => by
    show eval (S R y.1) (sqQ M q) = 1
    rw [hs, T_S]; exact y.2
  have c1 : Continuous fun x : hP.Lev => (⟨T R x.1, m1 x⟩ : N3LAST.Lev (FLATFORM.sqF f)) := ((T_cont R).comp continuous_subtype_val).subtype_mk _
  have c2 : Continuous fun y : N3LAST.Lev (FLATFORM.sqF f) => (⟨S R y.1, m2 y⟩ : hP.Lev) := ((S_cont R).comp continuous_subtype_val).subtype_mk _
  have hre : ∀ x : hP.Lev, (∀ i, (eval x.1 (q i)).im = 0) → (⟨T R x.1, m1 x⟩ : N3LAST.Lev (FLATFORM.sqF f)) ∈ EVRETRACT.RealPts f := fun x hx i => by
    show (eval (T R x.1) (f i)).im = 0
    rw [← congrFun (h x.1) i]
    simp only [T, Complex.im_sum, Complex.im_mul_ofReal, hx, zero_mul, Finset.sum_const_zero]
  refine ⟨⟨fun p => ⟨S R (H (p.1, ⟨T R p.2.1, m1 p.2⟩)).1, m2 _⟩, c2.comp (H.continuous.comp (continuous_fst.prodMk (c1.comp continuous_snd)))⟩, fun x => ?_, fun x => ?_, fun t x hx => ?_, fun g t x => ?_⟩
  · refine Subtype.ext ?_
    show S R (H (0, ⟨T R x.1, m1 x⟩)).1 = x.1
    rw [h0 _ (Set.mem_univ _), S_T]
  · show ∀ i, (eval (S R (H (1, ⟨T R x.1, m1 x⟩)).1) (q i)).im = 0
    refine real_S R fun i => ?_
    rw [h, T_S]; exact h1 ⟨T R x.1, m1 x⟩ (Set.mem_univ _) i
  · refine Subtype.ext ?_
    show S R (H (t, ⟨T R x.1, m1 x⟩)).1 = x.1
    rw [h2 t _ (hre x hx), S_T]
  · have hw : (g.2 : ℂˣ) ∈ rootsOfUnity (2 * k * orderOf (R.e (χ.prod true * χ.prod false)) + 1 + 1) ℂ := by
      rw [ho, show 2 * k * χ.order + 1 + 1 = (k + k) * χ.order + 2 by ring]; exact g.2.2
    obtain ⟨h4, h5⟩ := h3 (R.e g.1, ⟨g.2, hw⟩) ⟨T R x.1, m1 x⟩
    have e1 : ∀ y, T R (((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 y) = N3LAST.actM (NCL.matH R.G) (R.e g.1, (⟨g.2, hw⟩ : rootsOfUnity _ ℂ)) *ᵥ T R y := fun y => by
      rw [T_smul, T_gC, EVRETRACT.actM_eq, Matrix.smul_mulVec]; rfl
    refine Subtype.ext (T_inj R ?_)
    show T R (S R (H (t, ⟨T R (g • x.1), _⟩)).1) = T R (g • S R (H (t, ⟨T R x.1, m1 x⟩)).1)
    rw [T_S]
    refine Eq.trans (congrArg (fun y => (H (t, y)).1) (Subtype.ext (e1 x.1))) ((h5 t).trans ?_)
    rw [MILROT.gg_smul, e1, T_S]

/-- **the map `z ↦ P(z)^(-1/D) z` from the cone to the level of `P = ⟨q, q⟩` is an equivariant homotopy equivalence**; no cited theorem -/
theorem cone_he (he : Even m) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) (hP : MILROT.IsGood cs (m * χ.order + 2) (sqQ M q))
    (hK : ∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (eval z (q i)).im = 0) :
    ∃ Ph : C(MILROT.KK hM χ hm2 hst hH, hP.Lev), (∀ x : MILROT.KK hM χ hm2 hst hH, (Ph x).1 = SETCMP.rho (sqQ M q) (m * χ.order + 2) x.1) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) Ph := by
  obtain ⟨H, H0, H1, H2, H3⟩ := retr_ex hM χ hm2 he hQ hP
  set D := m * χ.order + 2 with hD
  have hD0 : (D : ℝ) ≠ 0 := by rw [hD]; positivity
  let N : (B → ℂ) → ℝ := fun z => (eval z (sqQ M q)).re
  have Nc : Continuous N := Complex.continuous_re.comp (MvPolynomial.continuous_eval _)
  have hN : ∀ x : MILROT.KK hM χ hm2 hst hH, 0 < N x.1 ∧ eval x.1 (sqQ M q) = (N x.1 : ℂ) := fun x => by
    have h1 := (hK x.1).1 x.2
    obtain ⟨h2, h3⟩ := sq_pos hQ h1.1 h1.2
    exact ⟨h3, Complex.ext rfl (by rw [h2]; exact (Complex.ofReal_im _).symm)⟩
  let r : (B → ℂ) → ℝ := fun z => N z ^ (-(1 / (D : ℝ)))
  have hr : ∀ x : MILROT.KK hM χ hm2 hst hH, 0 < r x.1 := fun x => Real.rpow_pos_of_pos (hN x).1 _
  have rc : Continuous fun x : MILROT.KK hM χ hm2 hst hH => r x.1 := (Nc.comp continuous_subtype_val).rpow_const fun x => Or.inl (hN x).1.ne'
  have hrho : ∀ x : MILROT.KK hM χ hm2 hst hH, SETCMP.rho (sqQ M q) D x.1 = (r x.1 : ℂ) • x.1 := fun x => by
    unfold SETCMP.rho
    rw [(hN x).2, Complex.ofReal_cpow (hN x).1.le]; push_cast; rfl
  have hl : ∀ x : MILROT.KK hM χ hm2 hst hH, (r x.1 : ℂ) • x.1 ∈ hP.Lev := fun x => by
    show eval ((r x.1 : ℂ) • x.1) (sqQ M q) = 1
    rw [SETCMP.eval_smul hP.hom, (hN x).2, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have h1 : r x.1 ^ D * N x.1 = 1 := by
      show (N x.1 ^ (-(1 / (D : ℝ)))) ^ D * N x.1 = 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hN x).1.le, neg_mul, one_div, inv_mul_cancel₀ hD0, Real.rpow_neg_one, inv_mul_cancel₀ (hN x).1.ne']
    rw [h1, Complex.ofReal_one]
  have rG : ∀ (g : MILROT.GG cs D) z, r (g • z) = r z := fun g z => by
    show (eval (g • z) (sqQ M q)).re ^ _ = _; rw [hP.inv' g z]
  have hLK : ∀ x : hP.Lev, (∀ i, (eval x.1 (q i)).im = 0) → x.1 ∈ MILROT.KK hM χ hm2 hst hH := fun x hx => (hK x.1).2 ⟨fun h0 => by
    have h1 : eval x.1 (sqQ M q) = 1 := x.2
    have h2 := SETCMP.eval_smul hP.hom (0 : ℂ) x.1
    rw [zero_smul, ← h0, h1, zero_pow (by omega), zero_mul] at h2
    exact one_ne_zero h2, hx⟩
  let a : C(MILROT.KK hM χ hm2 hst hH, hP.Lev) := ⟨fun x => ⟨(r x.1 : ℂ) • x.1, hl x⟩, ((Complex.continuous_ofReal.comp rc).smul continuous_subtype_val).subtype_mk _⟩
  let b : C(hP.Lev, MILROT.KK hM χ hm2 hst hH) := ⟨fun x => ⟨(H (1, x)).1, hLK _ (H1 x)⟩, (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hra : ∀ x i, (eval (a x).1 (q i)).im = 0 := fun x i => (loc_scale hQ (hr x) ((hK x.1).1 x.2)).2 i
  have hba : ∀ x, (b (a x)).1 = (r x.1 : ℂ) • x.1 := fun x => by show (H (1, a x)).1 = _; rw [H2 1 (a x) (hra x)]; rfl
  have hab : ∀ x, a (b x) = H (1, x) := fun x => by
    have h1 : N (H (1, x)).1 = 1 := by show (eval (H (1, x)).1 (sqQ M q)).re = 1; rw [show eval (H (1, x)).1 (sqQ M q) = 1 from (H (1, x)).2]; rfl
    refine Subtype.ext ?_
    show ((N (H (1, x)).1 ^ (-(1 / (D : ℝ))) : ℝ) : ℂ) • (H (1, x)).1 = _
    rw [h1, Real.one_rpow, Complex.ofReal_one, one_smul]
  have hs : ∀ (p : unitInterval × MILROT.KK hM χ hm2 hst hH), 0 < (1 - (p.1 : ℝ)) * r p.2.1 + p.1 := fun p => by
    have h1 := hr p.2; have h2 := p.1.2.1; have h3 := p.1.2.2
    rcases h2.eq_or_lt with h | h
    · rw [← h]; simpa using h1
    · have := mul_nonneg (sub_nonneg.2 h3) h1.le; linarith
  refine ⟨a, fun x => (hrho x).symm, fun g x => ?_, b, fun g x => ?_, ?_, ?_⟩
  · refine Subtype.ext ?_
    show (r (g • x.1) : ℂ) • g • x.1 = g • (r x.1 : ℂ) • x.1
    rw [rG]; exact (smul_comm g _ _).symm
  · refine Subtype.ext ?_
    show (H (1, g • x)).1 = g • (H (1, x)).1
    rw [H3]; rfl
  · refine ⟨⟨⟨fun p => ⟨(((1 - (p.1 : ℝ)) * r p.2.1 + p.1 : ℝ) : ℂ) • p.2.1, (hK _).2 (loc_scale hQ (hs p) ((hK _).1 p.2.2))⟩, ?_⟩, fun x => ?_, fun x => ?_⟩, fun g t x => ?_⟩
    · refine Continuous.subtype_mk ?_ _
      refine (Complex.continuous_ofReal.comp ?_).smul (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (rc.comp continuous_snd)).add (continuous_subtype_val.comp continuous_fst)
    · refine Subtype.ext ?_
      show (((1 - ((0 : unitInterval) : ℝ)) * r x.1 + ((0 : unitInterval) : ℝ) : ℝ) : ℂ) • x.1 = (b (a x)).1
      rw [hba]; simp
    · refine Subtype.ext ?_
      show (((1 - ((1 : unitInterval) : ℝ)) * r x.1 + ((1 : unitInterval) : ℝ) : ℝ) : ℂ) • x.1 = x.1
      simp
    · refine Subtype.ext ?_
      show (((1 - (t : ℝ)) * r (g • x.1) + t : ℝ) : ℂ) • g • x.1 = g • (((1 - (t : ℝ)) * r x.1 + t : ℝ) : ℂ) • x.1
      rw [rG]; exact (smul_comm g _ _).symm
  · refine GHo.symm ⟨⟨H, fun x => H0 x, fun x => (hab x).symm⟩, fun g t x => H3 g t x⟩

end He

end EVFREE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open MvPolynomial (eval)

/-- **EVENFREE**: each finite irreducible `W`, each even `m ≥ 2`, no hypothesis from the literature: the complex `CPF^(m)(W)` with the rotation is `W × μ_D`-homotopy equivalent to the Milnor fibre of each good form of degree `D = mh + 2`. -/
def UNIT_EVENFREE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), Even m → 2 ≤ m →
    (∃ P : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) P) ∧
    (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q), ∀ s : Bool, ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev) ∧
    ∀ (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) (st : B → B) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)),
      ∃ (Φ' : VC cs ≃ₜ VC cs) (hH : EXTENDM.IsHolForm cs χ st m Φ') (q : B → MvPolynomial B ℂ), (∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) ∧ EVEN.IsQ cs χ m (fun z i => eval z (q i)) ∧
        (∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (eval z (q i)).im = 0) ∧ (SETCMP.KC cs χ st m Φ').Nonempty ∧
        (∀ z ∈ SETCMP.KC cs χ st m Φ', (eval z (EVMIL.sqQ M q)).im = 0 ∧ 0 < (eval z (EVMIL.sqQ M q)).re) ∧
        ∃ hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q),
          ∃ Ph : C(MILROT.KK hM χ hm2 hst hH, hP.Lev), (∀ x : MILROT.KK hM χ hm2 hst hH, (Ph x).1 = SETCMP.rho (EVMIL.sqQ M q) (m * χ.order + 2) x.1) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) Ph

theorem unitProof_EVENFREE : UNIT_EVENFREE := by
  intro B W _ _ M _ _ cs hM χ m he hm2
  obtain ⟨hG, hU⟩ := unitProof_EVENCONE B W M cs hM χ m he hm2
  have key : ∀ (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) (st : B → B) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)),
      ∃ (Φ' : VC cs ≃ₜ VC cs) (hH : EXTENDM.IsHolForm cs χ st m Φ') (q : B → MvPolynomial B ℂ), (∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) ∧ EVEN.IsQ cs χ m (fun z i => eval z (q i)) ∧
        (∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (eval z (q i)).im = 0) ∧ (SETCMP.KC cs χ st m Φ').Nonempty ∧
        (∀ z ∈ SETCMP.KC cs χ st m Φ', (eval z (EVMIL.sqQ M q)).im = 0 ∧ 0 < (eval z (EVMIL.sqQ M q)).re) ∧
        ∃ hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q),
          ∃ Ph : C(MILROT.KK hM χ hm2 hst hH, hP.Lev), (∀ x : MILROT.KK hM χ hm2 hst hH, (Ph x).1 = SETCMP.rho (EVMIL.sqQ M q) (m * χ.order + 2) x.1) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) Ph := by
    intro hM hm2 st hst
    obtain ⟨Φ', q, hH, hq, hQ, hK, hne, -, -, h3⟩ := hU st hst
    have hP := EVFREE.sq_good hM χ hm2 he hq hQ
    exact ⟨Φ', hH, q, hq, hQ, hK, hne, h3, hP, EVFREE.cone_he hM χ hm2 hst hH he hQ hP hK⟩
  refine ⟨hG, fun Q hQ => ?_, key⟩
  obtain ⟨st, hst, -⟩ := VIII11M.st_ex hM χ
  obtain ⟨Φ', hH, q, -, -, -, -, -, hP, Ph, -, hPh⟩ := key hM hm2 st hst
  have hE : ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q), MILROT.CpfEquiv χ m (MILROT.vtA hM χ hm2) (MILROT.vtA_rot hM χ hm2).inv hQ.Lev := fun Q hQ =>
    letI := MILROT.vtA hM χ hm2
    haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨(MILROT.vtA_rot hM χ hm2).inv⟩
    (MILROT.cpf_cone hM χ hm2 hst hH).trans (hPh.gequiv.trans (MILROT.lev_same (by omega) hP hQ))
  intro s
  cases s with
  | false => exact ⟨_, MILROT.vtA_rot hM χ hm2, hE Q hQ⟩
  | true => exact ⟨_, MILROT.vtB_rot hM χ hm2, MILROT.sign_two hM χ hm2 hQ (hE _ hQ.cj)⟩

end
