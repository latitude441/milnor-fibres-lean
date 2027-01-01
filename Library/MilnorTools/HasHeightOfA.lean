/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.InnerDvLast

@[expose] public section

/-!
# A positive invariant form at the odd levels, for the types `A_r` and `I_2(k)`

HAND PROOF. Let `φ = ∏ (p - z_k)^m` with `m` odd. A height for a quadratic differential `f dp²` is a continuous function `h ≥ 0`, zero at the zeros of `f`, that is locally `|Im w|` with `(w')² = f`. It says that all periods of `√f dp` are real.
1. `core_A`: there is one homogeneous polynomial of degree `mN + 2`, invariant under permutations and translations, with positive real part at each configuration `x` of `N` points, not all equal, for which `e² ∏ (t - x_l)^m` has a height. The substitution `t = p² + x_j` turns `x` into a configuration of `mN + 2` points and their negatives (`hasHeight_of_A`). The general theorem `core` gives a form for these, which depends only on the squares (`even_form`), and `core_A` sums over `j`.
2. A functional `l` on the period vectors gives the differential `√φ ∑ l_k v_k dp`, with `v_k` the logarithmic derivative of `√φ` in `z_k`. If `l` moves by the dual flat connection, this differential changes by an exact term (`exact_id`, `NA_deriv`). So the height can be corrected (`corr`), and the property that the periods are real is carried along (`transport`, `HV_local`, `HV_convex`, `St.reach`).
3. `drift`: on a straight segment to an end point `x`, the real combination of the functionals tends to `x`, by an estimate for the linear differential equation (`drift_est`). Then the heights have a limit, and `x` has a height (`endA_height`). The limit is taken along an ultrafilter; local bounds propagate over the connected complement of the special points, and an estimate along a ray gives the value 0 at these points.
4. At a real point of the chamber the root of `φ` is explicit on the upper half plane. If the boundary values of the imaginary part of the primitive are equal on all intervals where the sign of `φ` is the good one, reflection gives a height (`glueA`, `HVA_of_C`).
5. The period of a gap between two neighbours `z_j`, `z_(j+1)` is a flat field (`gapA_field`). Its flat function is an integral over the gap (`flatA_int`); it tends to 0 at its own wall (`gapA_wall`) and not at its own ray (`gapA_ray`). So these are the wall flat fields; they are independent (`WFA.indep`), and the dual basis has real periods by step 4 (`dualA_HV`).
6. `baseRealA`, `point_of_baseA`: step 5 is the statement at one real point, and steps 2 and 3 carry it along each path to the end points in the set `SIG_1`. With step 1, `anpos` gives the invariant form for type `A_r`, for each `r ≥ 1` and each odd `m`.
7. `folding_I`, `levelone_I`: the diagram `A_r` folds onto `I_2(r + 1)`, with the weights `sin(π(i + 1)/(r + 1))`, by the addition theorem for the sine. The property passes to the fold by restriction.

FIDELITY. This is a support file and states no printed result. The set `SIG1S` has only the end points of paths that are straight near their end. The form has complex coefficients, and the statement is that its real part is positive on the nonzero points of the set.
-/

section partCA

set_option linter.unusedSectionVars false

open Metric Set Filter Topology Finset

namespace ANPOS

open DNPOS

theorem HeightOn.scale {f : ℂ → ℂ} {h : ℂ → ℝ} (H : HeightOn univ f h) {c : ℝ} (hc : 0 < c) : HeightOn univ (fun p => ((c ^ 2 : ℝ) : ℂ) * f p) (fun p => c * h p) where
  cont := continuousOn_const.mul H.cont
  nonneg := fun p hp => mul_nonneg hc.le (H.nonneg p hp)
  zero := fun p hp h0 => by
    have h1 : ((c ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hc 2).ne'
    rw [H.zero p hp ((mul_eq_zero.1 h0).resolve_left h1), mul_zero]
  loc := fun p hp h0 => by
    obtain ⟨w, hw, hl⟩ := H.loc p hp (right_ne_zero_of_mul h0)
    refine ⟨fun q => (c : ℂ) * w q, analyticAt_const.mul hw, ?_⟩
    filter_upwards [hl, hw.eventually_analyticAt] with q hq hq'
    refine ⟨?_, ?_⟩
    · rw [hq.1, Complex.im_ofReal_mul, abs_mul, abs_of_pos hc]
    · rw [deriv_const_mul _ hq'.differentiableAt, mul_pow, hq.2]; push_cast; ring

/-- pull-back of a height function under an entire map; at a zero of the derivative the height must be zero -/
theorem HeightOn.pull {f : ℂ → ℂ} {h : ℂ → ℝ} (H : HeightOn univ f h) {σ σ' : ℂ → ℂ} (hσ : ∀ p, AnalyticAt ℂ σ p) (hd : ∀ p, HasDerivAt σ (σ' p) p)
    (h0 : ∀ p, σ' p = 0 → h (σ p) = 0) : HeightOn univ (fun p => f (σ p) * σ' p ^ 2) (fun p => h (σ p)) where
  cont := continuousOn_univ.2 ((continuousOn_univ.1 H.cont).comp (continuous_iff_continuousAt.2 fun p => (hσ p).continuousAt))
  nonneg := fun p _ => H.nonneg _ (mem_univ _)
  zero := fun p _ e => by
    rcases mul_eq_zero.1 e with e | e
    · exact H.zero _ (mem_univ _) e
    · exact h0 p (pow_eq_zero_iff (two_ne_zero) |>.1 e)
  loc := fun p _ hp => by
    obtain ⟨w, hw, hl⟩ := H.loc (σ p) (mem_univ _) (left_ne_zero_of_mul hp)
    refine ⟨fun q => w (σ q), ana_comp hw (hσ p), ?_⟩
    filter_upwards [(hσ p).continuousAt.eventually hl, (hσ p).continuousAt.eventually hw.eventually_analyticAt] with q hq hq'
    refine ⟨hq.1, ?_⟩
    have := (hq'.differentiableAt.hasDerivAt.comp q (hd q)).deriv
    rw [show deriv (fun q => w (σ q)) q = deriv w (σ q) * σ' q from this, mul_pow, hq.2]

theorem coeff_scale {n : ℕ} (s : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) (d : Fin n →₀ ℕ) :
    (MvPolynomial.bind₁ (fun i => MvPolynomial.C (s i) * MvPolynomial.X i) P).coeff d = (∏ i, s i ^ d i) * P.coeff d := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have : MvPolynomial.bind₁ (fun i => MvPolynomial.C (s i) * MvPolynomial.X i) (MvPolynomial.monomial u a) = MvPolynomial.monomial u ((∏ i, s i ^ u i) * a) := by
      rw [MvPolynomial.bind₁_monomial, Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, pow_zero]]
      simp only [mul_pow, Finset.prod_mul_distrib]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => by simp)]
      simp only [map_mul, map_prod, map_pow]; ring
    rw [this, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]

theorem even_form {n D : ℕ} {g : (Fin n → ℂ) → ℂ} (hg : IsF (2 * D) g) (hs : ∀ s : Fin n → ℂ, (∀ k, s k = 1 ∨ s k = -1) → ∀ x, g (fun k => s k * x k) = g x) :
    ∃ G : (Fin n → ℂ) → ℂ, IsF D G ∧ ∀ y, g y = G fun k => y k ^ 2 := by
  classical
  obtain ⟨P, hP, hgP⟩ := hg
  have key : ∀ d, P.coeff d ≠ 0 → ∀ i, Even (d i) := by
    intro d hd i
    let s : Fin n → ℂ := Function.update (fun _ => 1) i (-1)
    have h1 : MvPolynomial.bind₁ (fun i => MvPolynomial.C (s i) * MvPolynomial.X i) P = P := by
      apply MvPolynomial.funext
      intro x
      have h2 := hs s (fun k => by by_cases h : k = i <;> simp [s, Function.update, h]) x
      rw [hgP, hgP] at h2
      rw [← h2]
      change MvPolynomial.eval₂Hom _ _ _ = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ _ _ _
      congr 1
      funext k; simp
    have h3 := coeff_scale s P d
    rw [h1] at h3
    have h4 : ∏ k, s k ^ d k = (-1) ^ d i := by
      rw [Finset.prod_eq_single i]
      · simp [s]
      · intro k _ hk; simp [s, Function.update_of_ne hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h4] at h3
    have h5 : ((-1 : ℂ)) ^ d i = 1 := by
      have : ((-1 : ℂ) ^ d i - 1) * P.coeff d = 0 := by rw [sub_mul, ← h3, one_mul, sub_self]
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd)
    by_contra ho
    rw [Nat.not_even_iff_odd] at ho
    rw [ho.neg_one_pow] at h5; norm_num at h5
  let hf : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun d => d.mapRange (fun k => k / 2) rfl
  let Q : MvPolynomial (Fin n) ℂ := ∑ d ∈ P.support, MvPolynomial.monomial (hf d) (P.coeff d)
  refine ⟨fun x => MvPolynomial.eval x Q, ⟨Q, ?_, fun x => rfl⟩, fun y => ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => MvPolynomial.isHomogeneous_monomial _ ?_
    have h1 : d.degree = 2 * D := by
      have := hP (MvPolynomial.mem_support_iff.1 hd)
      rw [Finsupp.degree_eq_weight_one]; exact this
    have h2 : 2 * (hf d).degree = d.degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨k, hk⟩ := key d (MvPolynomial.mem_support_iff.1 hd) i
      change 2 * (d i / 2) = d i
      omega
    omega
  · rw [hgP]
    simp only [Q, map_sum]
    conv_lhs => rw [P.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => by simp), Finsupp.prod_fintype _ _ (fun i => by simp)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨k, hk⟩ := key d (MvPolynomial.mem_support_iff.1 hd) i
    change _ = (y i ^ 2) ^ (d i / 2)
    rw [← pow_mul]; congr 1; omega

variable {N : ℕ}

/-- **all periods of `e √(P^m) dt`, `P = ∏ (t - x_l)`, are real**, in the form of a height function -/
def HasA (m : ℕ) (e : ℂ) (x : Fin N → ℂ) : Prop := ∃ h : ℂ → ℝ, HeightOn univ (fun t => e ^ 2 * ∏ l, (t - x l) ^ m) h

/-- the numbering of the `m N + 2` coordinates -/
noncomputable def ix (m N : ℕ) : Fin (m * N + 2) ≃ (Fin m × Fin N) ⊕ Fin 2 := finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))

/-- the squares of the coordinates: `x_l - x_j`, each `m` times, and `0` twice -/
noncomputable def sq (m : ℕ) (x : Fin N → ℂ) (j : Fin N) (k : Fin (m * N + 2)) : ℂ := Sum.elim (fun q => x q.2 - x j) (fun _ => 0) (ix m N k)

theorem prod_sq (m : ℕ) (x : Fin N → ℂ) (j : Fin N) (p : ℂ) : ∏ k, (p ^ 2 - sq m x j k) = p ^ 4 * ∏ l, (p ^ 2 + x j - x l) ^ m := by
  unfold sq
  rw [(ix m N).prod_comp (fun q => p ^ 2 - Sum.elim (fun q : Fin m × Fin N => x q.2 - x j) (fun _ => 0) q), Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.prod_pow, ← pow_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun l _ => by congr 1; ring

theorem hasHeight_of_A {m : ℕ} {e : ℂ} (he : e ≠ 0) {x : Fin N → ℂ} (H : HasA m e x) (j : Fin N) (hm : 1 ≤ m) {y : Fin (m * N + 2) → ℂ} (hy : ∀ k, y k ^ 2 = sq m x j k) :
    HasHeight 1 (2 * e) y := by
  obtain ⟨h, H⟩ := H
  have h0 : ∃ k, y k = 0 := by
    refine ⟨(ix m N).symm (Sum.inr 0), ?_⟩
    have := hy ((ix m N).symm (Sum.inr 0))
    unfold sq at this
    rw [Equiv.apply_symm_apply] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hdom : dom y = univ := eq_univ_of_forall fun p => Or.inr h0
  refine hasHeight_of_ht (by omega) le_rfl (mul_ne_zero two_ne_zero he) ?_
  rw [hdom]
  have hz : h (x j) = 0 := H.zero _ (mem_univ _) (by
    change e ^ 2 * _ = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [sub_self]; exact zero_pow (by omega)), mul_zero])
  have H' := HeightOn.pull H (σ := fun p => p ^ 2 + x j) (σ' := fun p => 2 * p) (fun p => by fun_prop) (fun p => by simpa using (hasDerivAt_pow 2 p).add_const (x j))
    (fun p hp => by
      have : p = 0 := by simpa using hp
      subst this; simpa using hz)
  refine ⟨_, _, ?_, fun p hp => ?_, H'⟩
  · fun_prop
  · simp only [hy, pow_one, mul_one]
    rw [prod_sq]; ring

/-- **one invariant form for all configurations with real periods**, type `A` -/
theorem core_A (hN : 1 ≤ N) {m : ℕ} (hm : 1 ≤ m) {e : ℂ} (he : e ≠ 0) :
    ∃ f : (Fin N → ℂ) → ℂ, IsF (m * N + 2) f ∧ (∀ (τ : Equiv.Perm (Fin N)) (x : Fin N → ℂ), f (fun l => x (τ l)) = f x) ∧ (∀ (c : ℂ) (x : Fin N → ℂ), f (fun l => x l + c) = f x) ∧
      ∀ x : Fin N → ℂ, HasA m e x → (∃ l l', x l ≠ x l') → 0 < (f x).re := by
  classical
  have h2e : 2 * e ≠ 0 := mul_ne_zero two_ne_zero he
  let k₁ : Fin (m * N + 2) := (ix m N).symm (Sum.inr 0)
  let S : Set (Fin (m * N + 2) → ℂ) := {y | y = 0 ∨ HasHeight 1 (2 * e) y} ∩ {y | y k₁ = 0}
  have hS : IsClosed S := (hasHeight_closed (by omega) le_rfl).inter (isClosed_eq (continuous_apply _) continuous_const)
  have hcone : ∀ y ∈ S, ∀ t : ℝ, 0 < t → t • y ∈ S := by
    rintro y ⟨h1, h2⟩ t ht
    have h2' : (t • y) k₁ = 0 := by rw [Pi.smul_apply, show y k₁ = 0 from h2, smul_zero]
    refine ⟨?_, h2'⟩
    rcases h1 with rfl | h1
    · left; exact smul_zero t
    right
    obtain ⟨F, h, hFc, hF, H⟩ := h1.ht
    have hdom : dom y = univ := eq_univ_of_forall fun p => Or.inr ⟨k₁, h2⟩
    have hdom' : dom (t • y) = univ := eq_univ_of_forall fun p => Or.inr ⟨k₁, h2'⟩
    rw [hdom] at hFc H
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have H1 := HeightOn.pull H (σ := fun p => (t : ℂ)⁻¹ * p) (σ' := fun _ => (t : ℂ)⁻¹) (fun p => by fun_prop) (fun p => by simpa using (hasDerivAt_id p).const_mul (t : ℂ)⁻¹)
      (fun p hp => (inv_ne_zero htc hp).elim)
    have H2 := HeightOn.scale H1 (pow_pos ht (m * N + 2))
    refine hasHeight_of_ht (by omega) le_rfl h2e ⟨_, _, ?_, fun p hp => ?_, by rw [hdom']; exact H2⟩
    · rw [hdom']
      refine continuousOn_const.mul ((hFc.comp (by fun_prop) fun _ _ => mem_univ _).mul continuousOn_const)
    · have h3 := hF ((t : ℂ)⁻¹ * p) (mul_ne_zero (inv_ne_zero htc) hp)
      have h4 : ∏ k, (p ^ 2 - (t • y) k ^ 2) ^ 1 = (t : ℂ) ^ (2 * (m * N + 2)) * ∏ k, (((t : ℂ)⁻¹ * p) ^ 2 - y k ^ 2) ^ 1 := by
        rw [show (t : ℂ) ^ (2 * (m * N + 2)) = ∏ _k : Fin (m * N + 2), (t : ℂ) ^ 2 by simp [← pow_mul], ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Pi.smul_apply, Complex.real_smul, pow_one, pow_one]; field_simp
      rw [h4]
      have h5 : (2 * e) ^ 2 * ((t : ℂ) ^ (2 * (m * N + 2)) * ∏ k, (((t : ℂ)⁻¹ * p) ^ 2 - y k ^ 2) ^ 1) = (t : ℂ) ^ (2 * (m * N + 2)) * (F ((t : ℂ)⁻¹ * p) * ((t : ℂ)⁻¹ * p) ^ (2 * 1)) := by
        rw [h3]; ring
      rw [h5]; push_cast; ring
  obtain ⟨g, hg, hinv, hpos⟩ := core (n := m * N + 2) (by omega) le_rfl h2e S hS hcone (fun y hy h0 => hy.1.resolve_left h0)
  have hkap : kap (m * N + 2) 1 = m * N + 2 := by unfold kap; omega
  rw [hkap] at hg
  obtain ⟨G, hG, hgG⟩ := even_form hg fun s hs x => hinv (Equiv.refl _) s hs x
  have rt : ∀ s : Fin (m * N + 2) → ℂ, ∃ y : Fin (m * N + 2) → ℂ, ∀ k, y k ^ 2 = s k := fun s => by
    choose y hy using fun k => IsAlgClosed.exists_pow_nat_eq (s k) two_pos
    exact ⟨y, hy⟩
  have hGp : ∀ (τ : Equiv.Perm (Fin (m * N + 2))) (s : Fin (m * N + 2) → ℂ), G (fun k => s (τ k)) = G s := fun τ s => by
    obtain ⟨y, hy⟩ := rt s
    have h1 := hinv τ (fun _ => 1) (fun _ => Or.inl rfl) y
    rw [hgG, hgG] at h1
    simpa [sact, hy] using h1
  refine ⟨fun x => ∑ j, G (sq m x j), ?_, fun τ x => ?_, fun c x => ?_, fun x hx hne => ?_⟩
  · refine IsF.sum _ _ fun j _ => ?_
    obtain ⟨Q, hQ, hGQ⟩ := hG
    let v : Fin (m * N + 2) → MvPolynomial (Fin N) ℂ := fun k => Sum.elim (fun q => MvPolynomial.X q.2 - MvPolynomial.X j) (fun _ => 0) (ix m N k)
    have hv : ∀ k, (v k).IsHomogeneous 1 := fun k => by
      change (Sum.elim (fun q : Fin m × Fin N => MvPolynomial.X q.2 - MvPolynomial.X j) (fun _ => 0) (ix m N k) : MvPolynomial (Fin N) ℂ).IsHomogeneous 1
      rcases ix m N k with q | q
      · exact (MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_X _ _)
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    refine ⟨MvPolynomial.aeval v Q, by simpa using hQ.aeval v hv, fun x => ?_⟩
    change G (sq m x j) = _
    rw [hGQ]
    change _ = MvPolynomial.eval₂Hom _ _ (MvPolynomial.bind₁ v Q)
    rw [MvPolynomial.eval₂Hom_bind₁]
    change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ _ _ _
    congr 1
    funext k
    change Sum.elim _ _ (ix m N k) = MvPolynomial.eval₂Hom _ _ (Sum.elim _ _ (ix m N k))
    rcases ix m N k with q | q <;> simp
  · change ∑ j, G (sq m (fun l => x (τ l)) j) = ∑ j, G (sq m x j)
    rw [← Equiv.sum_comp τ (fun j => G (sq m x j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    let ρ : Equiv.Perm (Fin (m * N + 2)) := (ix m N).trans ((Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) τ) (Equiv.refl _)).trans (ix m N).symm)
    rw [← hGp ρ (sq m x (τ j))]
    congr 1
    funext k
    unfold sq
    simp only [ρ, Equiv.trans_apply, Equiv.apply_symm_apply]
    rcases ix m N k with q | q <;> simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext k
    unfold sq
    rcases ix m N k with q | q <;> simp
  · rw [Complex.re_sum]
    refine Finset.sum_pos (fun j _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨y, hy⟩ := rt (sq m x j)
    have h1 : G (sq m x j) = g y := by rw [hgG]; congr 1; funext k; rw [hy]
    rw [h1]
    refine hpos y ⟨Or.inr (hasHeight_of_A he hx j hm hy), ?_⟩ fun h0 => ?_
    · have := hy k₁
      unfold sq at this
      rw [show ix m N k₁ = Sum.inr 0 from Equiv.apply_symm_apply _ _] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    · have all : ∀ l, x l = x j := fun l => by
        have h3 := hy ((ix m N).symm (Sum.inl (⟨0, by omega⟩, l)))
        unfold sq at h3
        rw [Equiv.apply_symm_apply, h0] at h3
        simp only [Pi.zero_apply, Sum.elim_inl] at h3
        exact (sub_eq_zero.1 (h3.symm.trans (by norm_num))).symm ▸ rfl
      obtain ⟨l, l', h4⟩ := hne
      exact h4 ((all l).trans (all l').symm)

end ANPOS

end partCA

section partA1

set_option linter.unusedSectionVars false

open Metric Set Filter Topology

namespace ANPOS

open DNPOS (sum_sym prod_log pow_log half_log param_deriv)

variable {n : ℕ}

/-- `v_k = ∂_{z_k} log g`, `g = ∏ (p - z_k)^(m/2)`. -/
noncomputable def va (m : ℕ) (z : Fin n → ℂ) (p : ℂ) (k : Fin n) : ℂ := -(m / 2) / (p - z k)

noncomputable def ka (m : ℕ) (z l : Fin n → ℂ) (p : ℂ) : ℂ := ∑ k, l k * va m z p k

noncomputable def La (m : ℕ) (z : Fin n → ℂ) (p : ℂ) : ℂ := ∑ k, (m / 2) / (p - z k)

noncomputable def Ea (m : ℕ) (z ξ l : Fin n → ℂ) (p : ℂ) : ℂ := ∑ k, ξ k * l k * ((m / 2) / (p - z k))

noncomputable def Ea' (m : ℕ) (z ξ l : Fin n → ℂ) (p : ℂ) : ℂ := ∑ k, ξ k * l k * (-(m / 2) / (p - z k) ^ 2)

/-- The connection form of type `A` in coordinates. -/
noncomputable def OmA (m : ℕ) (z ξ W : Fin n → ℂ) (k : Fin n) : ℂ := ∑ j, if j = k then 0 else (m / 2 : ℂ) * ((ξ k - ξ j) / (z k - z j) * (W k - W j))

theorem exact_id (m : ℕ) {z ξ l : Fin n → ℂ} {p : ℂ} (h0 : ∀ k, p - z k ≠ 0) (h1 : ∀ j k, j ≠ k → z k - z j ≠ 0) :
    (∑ j, ξ j * va m z p j) * ka m z l p + ∑ k, l k * (ξ k * (-(m / 2) / (p - z k) ^ 2)) - ∑ k, OmA m z ξ l k * va m z p k
      = Ea' m z ξ l p + La m z p * Ea m z ξ l p := by
  have hT : ∑ k, OmA m z ξ l k * va m z p k = ∑ k, ∑ j, ((m / 2 : ℂ) ^ 2 * (ξ k * l j) / ((p - z k) * (p - z j)) - (m / 2 : ℂ) ^ 2 * (ξ k * l k) / ((p - z k) * (p - z j))) := by
    simp only [OmA, Finset.sum_mul]
    refine sum_sym fun i j => ?_
    by_cases hij : j = i
    · subst hij; simp
    have hji : i ≠ j := fun h => hij h.symm
    simp only [hij, hji, ite_false]
    have h2 := h1 j i hij
    have h2' : z j - z i ≠ 0 := fun h => h2 (by linear_combination -h)
    have h4 := h0 i; have h5 := h0 j
    simp only [va]
    rw [show z j - z i = -(z i - z j) by ring]
    have ha : z i - z j = (p - z j) - (p - z i) := by ring
    rw [ha] at h2 ⊢
    generalize p - z i = c at *
    generalize p - z j = d at *
    field_simp
    ring
  have h2 : (∑ j, ξ j * va m z p j) * ka m z l p = ∑ k, ∑ j, (m / 2 : ℂ) ^ 2 * (ξ k * l j) / ((p - z k) * (p - z j)) := by
    simp only [ka, Finset.sum_mul_sum, va]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have h4 := h0 k; have h5 := h0 j
    field_simp
  have h3 : La m z p * Ea m z ξ l p = ∑ k, ∑ j, (m / 2 : ℂ) ^ 2 * (ξ k * l k) / ((p - z k) * (p - z j)) := by
    simp only [La, Ea, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    have h4 := h0 k; have h5 := h0 j
    field_simp
  have h6 : ∑ k, l k * (ξ k * (-(m / 2) / (p - z k) ^ 2)) = Ea' m z ξ l p := Finset.sum_congr rfl fun k _ => by ring
  rw [hT, h2, h3, h6]
  simp only [Finset.sum_sub_distrib]
  ring

noncomputable def ra (m : ℕ) (z z' : Fin n → ℂ) (p : ℂ) : ℂ := ∏ k, (((p - z' k) / (p - z k)) ^ (1 / 2 : ℂ)) ^ m

theorem ra_self (m : ℕ) {z : Fin n → ℂ} {p : ℂ} (h0 : ∀ k, p - z k ≠ 0) : ra m z z p = 1 := by
  unfold ra; refine Finset.prod_eq_one fun k _ => ?_
  rw [div_self (h0 k)]; simp

theorem ra_sq (m : ℕ) (z z' : Fin n → ℂ) (p : ℂ) : ra m z z' p ^ 2 = ∏ k, ((p - z' k) / (p - z k)) ^ m := by
  unfold ra
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_mul, mul_comm m 2, pow_mul, ← Complex.cpow_mul_nat]; norm_num

def GoodA (z z' : Fin n → ℂ) (p : ℂ) : Prop := ∀ k, ‖z' k - z k‖ < ‖p - z k‖

theorem GoodA.ne {z z' : Fin n → ℂ} {p : ℂ} (h : GoodA z z' p) (k : Fin n) : p - z k ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (h k))

theorem GoodA.ne' {z z' : Fin n → ℂ} {p : ℂ} (h : GoodA z z' p) (k : Fin n) : p - z' k ≠ 0 := fun h0 => by
  have h1 := h k
  rw [show z' k = p by linear_combination -h0] at h1; exact lt_irrefl _ h1

theorem GoodA.slit {z z' : Fin n → ℂ} {p : ℂ} (h : GoodA z z' p) (k : Fin n) : (p - z' k) / (p - z k) ∈ Complex.slitPlane := by
  refine Complex.ball_one_subset_slitPlane ?_
  have h1 := h.ne k
  rw [mem_ball, dist_eq_norm, show (p - z' k) / (p - z k) - 1 = -(z' k - z k) / (p - z k) by field_simp; ring, norm_div, norm_neg,
    div_lt_one (norm_pos_iff.2 h1)]
  exact h k

theorem ra_dp (m : ℕ) {z z' : Fin n → ℂ} {p : ℂ} (h : GoodA z z' p) : HasDerivAt (ra m z z') (ra m z z' p * (La m z' p - La m z p)) p := by
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), HasDerivAt (fun p => (((p - z' k) / (p - z k)) ^ (1 / 2 : ℂ)) ^ m)
      ((((p - z' k) / (p - z k)) ^ (1 / 2 : ℂ)) ^ m * ((m / 2) / (p - z' k) - (m / 2) / (p - z k))) p := by
    intro k _
    have h2 := h.ne k; have h3 := h.ne' k
    have h4 : ∀ a : ℂ, HasDerivAt (fun p : ℂ => p - a) 1 p := fun a => (hasDerivAt_id p).sub_const a
    have h5 : HasDerivAt (fun p : ℂ => (p - z' k) / (p - z k)) ((p - z' k) / (p - z k) * (1 / (p - z' k) - 1 / (p - z k))) p := by
      refine ((h4 _).div (h4 _) h2).congr_deriv ?_
      generalize p - z k = c at *
      generalize p - z' k = d at *
      field_simp
    refine (pow_log (half_log h5 (h.slit k)) m).congr_deriv ?_
    ring
  refine (prod_log _ h1).congr_deriv ?_
  simp only [ra, La, Finset.sum_sub_distrib]

theorem ra_dt (m : ℕ) {z : Fin n → ℂ} {ζ : ℝ → Fin n → ℂ} {ξ : Fin n → ℂ} {t : ℝ} {p : ℂ} (hζ : ∀ k, HasDerivAt (fun t => ζ t k) (ξ k) t) (h : GoodA z (ζ t) p) :
    HasDerivAt (fun t => ra m z (ζ t) p) (ra m z (ζ t) p * ∑ k, ξ k * va m (ζ t) p k) t := by
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), HasDerivAt (fun t => (((p - ζ t k) / (p - z k)) ^ (1 / 2 : ℂ)) ^ m)
      ((((p - ζ t k) / (p - z k)) ^ (1 / 2 : ℂ)) ^ m * (ξ k * va m (ζ t) p k)) t := by
    intro k _
    have h2 := h.ne k; have h3 := h.ne' k
    have h5 : HasDerivAt (fun t => (p - ζ t k) / (p - z k)) ((p - ζ t k) / (p - z k) * (-(ξ k) / (p - ζ t k))) t := by
      refine (((hζ k).const_sub p).div_const _).congr_deriv ?_
      field_simp
    refine (pow_log (half_log h5 (h.slit k)) m).congr_deriv ?_
    simp only [va]; ring
  exact prod_log _ h1

theorem va_dt (m : ℕ) {ζ : ℝ → Fin n → ℂ} {ξ : Fin n → ℂ} {t : ℝ} {p : ℂ} {k : Fin n} (hζ : HasDerivAt (fun t => ζ t k) (ξ k) t) (h : p - ζ t k ≠ 0) :
    HasDerivAt (fun t => va m (ζ t) p k) (ξ k * (-(m / 2) / (p - ζ t k) ^ 2)) t := by
  unfold va
  refine ((hasDerivAt_const t (-(m / 2 : ℂ))).div (hζ.const_sub p) h).congr_deriv ?_
  field_simp
  ring

theorem form_dt (m : ℕ) {z : Fin n → ℂ} {ζ l : ℝ → Fin n → ℂ} {ξ : Fin n → ℂ} {t : ℝ} {p : ℂ} (hζ : ∀ k, HasDerivAt (fun t => ζ t k) (ξ k) t)
    (hl : ∀ k, HasDerivAt (fun t => l t k) (-OmA m (ζ t) ξ (l t) k) t) (h : GoodA z (ζ t) p) (h1 : ∀ j k, j ≠ k → ζ t k - ζ t j ≠ 0) :
    HasDerivAt (fun t => ra m z (ζ t) p * ka m (ζ t) (l t) p) (ra m z (ζ t) p * (Ea' m (ζ t) ξ (l t) p + La m (ζ t) p * Ea m (ζ t) ξ (l t) p)) t := by
  have h2 : HasDerivAt (fun t => ka m (ζ t) (l t) p) (∑ k, l t k * (ξ k * (-(m / 2) / (p - ζ t k) ^ 2)) - ∑ k, OmA m (ζ t) ξ (l t) k * va m (ζ t) p k) t := by
    unfold ka
    refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hl k).mul (va_dt m (hζ k) (h.ne' k))).congr_deriv ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ((ra_dt m hζ h).mul h2).congr_deriv ?_
  rw [← exact_id m h.ne' h1]; ring

theorem Ea_dp (m : ℕ) {z ξ l : Fin n → ℂ} {p : ℂ} (h : ∀ k, p - z k ≠ 0) : HasDerivAt (Ea m z ξ l) (Ea' m z ξ l p) p := by
  unfold Ea Ea'
  refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
  refine ((hasDerivAt_const p (m / 2 : ℂ)).div ((hasDerivAt_id p).sub_const (z k)) (h k)).congr_deriv ?_
  simp

/-- The data of a flat dual field on a segment. -/
structure SegA (m : ℕ) (ζ l : ℝ → Fin n → ℂ) (ξ : Fin n → ℂ) : Prop where
  dz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivAt (fun t => ζ t k) (ξ k) t
  dl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, HasDerivAt (fun t => l t k) (-OmA m (ζ t) ξ (l t) k) t
  reg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j k, j ≠ k → ζ t k - ζ t j ≠ 0

noncomputable def NA (m : ℕ) (ζ l : ℝ → Fin n → ℂ) (ξ : Fin n → ℂ) (p : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, ra m (ζ 0) (ζ t) p * Ea m (ζ t) ξ (l t) p

theorem NA_deriv {m : ℕ} {ζ l : ℝ → Fin n → ℂ} {ξ : Fin n → ℂ} (H : SegA m ζ l ξ) {K : Set ℂ} (hK : IsOpen K) (hG : ∀ p ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, GoodA (ζ 0) (ζ t) p)
    {p : ℂ} (hp : p ∈ K) :
    HasDerivAt (NA m ζ l ξ) (ra m (ζ 0) (ζ 1) p * ka m (ζ 1) (l 1) p - ka m (ζ 0) (l 0) p - La m (ζ 0) p * NA m ζ l ξ p) p := by
  let Φ : ℝ → ℂ → ℂ := fun t p => ra m (ζ 0) (ζ t) p * Ea m (ζ t) ξ (l t) p
  let Φ' : ℝ → ℂ → ℂ := fun t p => ra m (ζ 0) (ζ t) p * (La m (ζ t) p - La m (ζ 0) p) * Ea m (ζ t) ξ (l t) p + ra m (ζ 0) (ζ t) p * Ea' m (ζ t) ξ (l t) p
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hzc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ContinuousAt (fun t => ζ t k) t := fun t ht k => (H.dz t ht k).continuousAt
  have hlc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ContinuousAt (fun t => l t k) t := fun t ht k => (H.dl t ht k).continuousAt
  have J : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ContinuousAt (fun q : ℝ × ℂ => ra m (ζ 0) (ζ q.1) q.2) (t, p) ∧ ContinuousAt (fun q : ℝ × ℂ => La m (ζ q.1) q.2) (t, p) ∧
      ContinuousAt (fun q : ℝ × ℂ => La m (ζ 0) q.2) (t, p) ∧ ContinuousAt (fun q : ℝ × ℂ => Ea m (ζ q.1) ξ (l q.1) q.2) (t, p) ∧
      ContinuousAt (fun q : ℝ × ℂ => Ea' m (ζ q.1) ξ (l q.1) q.2) (t, p) := by
    intro t ht p hp
    have hg := hG p hp t ht
    have h1 : ∀ k, ContinuousAt (fun q : ℝ × ℂ => ζ q.1 k) (t, p) := fun k => ContinuousAt.comp (f := fun q : ℝ × ℂ => q.1) (g := fun t => ζ t k) (hzc t ht k) continuousAt_fst
    have h2 : ∀ k, ContinuousAt (fun q : ℝ × ℂ => l q.1 k) (t, p) := fun k => ContinuousAt.comp (f := fun q : ℝ × ℂ => q.1) (g := fun t => l t k) (hlc t ht k) continuousAt_fst
    have h3 : ContinuousAt (fun q : ℝ × ℂ => q.2) (t, p) := continuousAt_snd
    have h4 : ∀ k, ContinuousAt (fun q : ℝ × ℂ => q.2 - ζ q.1 k) (t, p) := fun k => h3.sub (h1 k)
    have h5 : ∀ k, ContinuousAt (fun q : ℝ × ℂ => q.2 - ζ 0 k) (t, p) := fun k => h3.sub continuousAt_const
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold ra
      exact tendsto_finsetProd _ fun k _ => (((h4 k).div (h5 k) (hg.ne k)).cpow continuousAt_const (hg.slit k)).pow m
    · unfold La
      exact tendsto_finsetSum _ fun k _ => continuousAt_const.div (h4 k) (hg.ne' k)
    · unfold La
      exact tendsto_finsetSum _ fun k _ => continuousAt_const.div (h5 k) (hg.ne k)
    · unfold Ea
      exact tendsto_finsetSum _ fun k _ => (continuousAt_const.mul (h2 k)).mul (continuousAt_const.div (h4 k) (hg.ne' k))
    · unfold Ea'
      exact tendsto_finsetSum _ fun k _ => (continuousAt_const.mul (h2 k)).mul (continuousAt_const.div ((h4 k).pow 2) (pow_ne_zero 2 (hg.ne' k)))
  have hcΦ' : ContinuousOn (fun q : ℝ × ℂ => Φ' q.1 q.2) (Icc 0 1 ×ˢ K) := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := J t ht p hp
    exact (((h1.mul (h2.sub h3)).mul h4).add (h1.mul h5)).continuousWithinAt
  have hcΦ : ContinuousOn (fun q : ℝ × ℂ => Φ q.1 q.2) (Icc 0 1 ×ˢ K) := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := J t ht p hp
    exact (h1.mul h4).continuousWithinAt
  have hs : ∀ {Ψ : ℝ → ℂ → ℂ}, ContinuousOn (fun q : ℝ × ℂ => Ψ q.1 q.2) (Icc 0 1 ×ˢ K) → ∀ p ∈ K, ContinuousOn (fun t => Ψ t p) (Icc 0 1) := fun h p hp =>
    h.comp (f := fun t : ℝ => (t, p)) (by fun_prop) fun t ht => ⟨ht, hp⟩
  have hD := param_deriv hK hcΦ' (fun p hp => hs hcΦ p hp) (fun t ht q hq => by
    have hg := hG q hq t ht
    refine ((ra_dp m hg).mul (Ea_dp m (ξ := ξ) (l := l t) hg.ne')).congr_deriv ?_
    rfl) hp
  refine hD.congr_deriv ?_
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hi1 : IntervalIntegrable (fun t => Φ' t p) MeasureTheory.volume 0 1 := (by rw [hu]; exact hs hcΦ' p hp : ContinuousOn (fun t => Φ' t p) (uIcc 0 1)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => Φ t p) MeasureTheory.volume 0 1 := (by rw [hu]; exact hs hcΦ p hp : ContinuousOn (fun t => Φ t p) (uIcc 0 1)).intervalIntegrable
  have h1 : ∫ t in (0 : ℝ)..1, (Φ' t p + La m (ζ 0) p * Φ t p) = ra m (ζ 0) (ζ 1) p * ka m (ζ 1) (l 1) p - ra m (ζ 0) (ζ 0) p * ka m (ζ 0) (l 0) p := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ra m (ζ 0) (ζ t) p * ka m (ζ t) (l t) p) (fun t ht => ?_) (hi1.add (hi2.const_mul _))
    rw [hu] at ht
    refine (form_dt m (H.dz t ht) (H.dl t ht) (hG p hp t ht) (H.reg t ht)).congr_deriv ?_
    simp only [Φ, Φ']; ring
  rw [intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul, ra_self m (hG p hp 0 h0).ne, one_mul] at h1
  have h2 : NA m ζ l ξ p = ∫ t in (0 : ℝ)..1, Φ t p := rfl
  rw [h2, ← h1]; ring

end ANPOS

end partA1

section partA2

set_option linter.unusedSectionVars false

open Metric Set Filter Topology

namespace ANPOS

open DNPOS (Loc Loc.cont Loc.congr Mod exists_mod hl hl_loc hl_cont hl_zero fill Pr Pr.nhds exists_pr Pr.indep Pr.rel sq_dich prod_log pow_log)

variable {n : ℕ}

noncomputable def phA (m : ℕ) (z : Fin n → ℂ) (p : ℂ) : ℂ := ∏ k, (p - z k) ^ m

/-- a height for the functional `l` at the point `z`: the periods of `l(g v dp)` are real -/
structure HVAh (m : ℕ) (z l : Fin n → ℂ) (h : ℂ → ℝ) : Prop where
  cont : ∀ p, ContinuousAt h p
  nonneg : ∀ p, 0 ≤ h p
  zero : ∀ p k, p = z k → h p = 0
  loc : ∀ p, (∀ k, p ≠ z k) → Loc (fun p => phA m z p * ka m z l p ^ 2) h p

def HVA (m : ℕ) (z l : Fin n → ℂ) : Prop := ∃ h, HVAh m z l h

/-- the special points are separated by `3 R` -/
def SpA (R : ℝ) (z : Fin n → ℂ) : Prop := ∀ j k, j ≠ k → 3 * R ≤ ‖z k - z j‖

theorem SpA.reg {R : ℝ} (hR : 0 < R) {z : Fin n → ℂ} (H : SpA R z) (j k : Fin n) (h : j ≠ k) : z k - z j ≠ 0 := norm_pos_iff.1 (by have := H j k h; linarith)

theorem SpA.disc {R : ℝ} (hR : 0 < R) {z : Fin n → ℂ} (H : SpA R z) (k : Fin n) {p : ℂ} (hp : ‖p - z k‖ < R) : ∀ j, j ≠ k → p - z j ≠ 0 := by
  intro j hj h0
  have h1 := H j k hj
  rw [show z k - z j = -(p - z k) by linear_combination h0, norm_neg] at h1
  linarith

theorem zero_mod {m : ℕ} (hm : Odd m) {R r : ℝ} (hr : 0 < r) (hR : R = r ^ 2) {z : Fin n → ℂ} (H : SpA R z) (l : Fin n → ℂ) (k : Fin n) :
    ∃ Ω, Mod (fun p => phA m z p * ka m z l p ^ 2) (z k) r Ω := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have hD : ∀ p ∈ ball (z k) (r ^ 2), ‖p - z k‖ < R := fun p hp => by rw [hR]; rwa [mem_ball, dist_eq_norm] at hp
  refine exists_mod (A := fun p => ∏ j ∈ Finset.univ.erase k, (p - z j) ^ m)
    (a := fun p => l k * (-(m / 2)) + (p - z k) * ∑ j ∈ Finset.univ.erase k, l j * va m z p j) hr ?_ ?_ ?_ hm ?_
  · intro p hp
    refine DifferentiableAt.differentiableWithinAt ?_
    fun_prop
  · intro p hp
    exact Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (H.disc hR0 k (hD p hp) j (Finset.ne_of_mem_erase hj))
  · intro p hp
    have h3 := H.disc hR0 k (hD p hp)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (differentiableAt_const _).fun_add ((by fun_prop : DifferentiableAt ℂ (fun p => p - z k) p).fun_mul ?_)
    refine DifferentiableAt.fun_sum fun j hj => (differentiableAt_const _).mul ?_
    unfold va
    have h3' := h3 j (Finset.ne_of_mem_erase hj)
    fun_prop (disch := assumption)
  · intro p hp hpζ
    have h4 : p - z k ≠ 0 := sub_ne_zero.2 hpζ
    have h6 : ka m z l p = (l k * (-(m / 2)) + (p - z k) * ∑ j ∈ Finset.univ.erase k, l j * va m z p j) / (p - z k) := by
      unfold ka
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have h7 : va m z p k = -(m / 2) / (p - z k) := rfl
      rw [h7]
      field_simp
    have h8 : phA m z p = (p - z k) ^ m * ∏ j ∈ Finset.univ.erase k, (p - z j) ^ m := by
      unfold phA
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    rw [h6, h8]

theorem ka_poly {m : ℕ} {z l : Fin n → ℂ} {q : ℂ} (h : ∀ k, q - z k ≠ 0) :
    ka m z l q * ∏ j, (q - z j) = ∑ k, -(l k * (m / 2)) * ∏ j ∈ Finset.univ.erase k, (q - z j) := by
  unfold ka va
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have := h k
  field_simp

theorem nondeg {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z l : Fin n → ℂ} (H : SpA R z) (hl : l ≠ 0) (p : ℂ) :
    ¬ ∀ᶠ q in 𝓝 p, phA m z q * ka m z l q ^ 2 = 0 := by
  intro hev
  open Polynomial in
  let Q : ℂ[X] := ∑ k, C (-(l k * (m / 2))) * ∏ j ∈ Finset.univ.erase k, (X - C (z j))
  open Polynomial in
  let P : ℂ[X] := (∏ j, (X - C (z j))) * Q
  have hQe : ∀ q, Q.eval q = ∑ k, -(l k * (m / 2)) * ∏ j ∈ Finset.univ.erase k, (q - z j) := by
    intro q; simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  have h1 : ∀ᶠ q in 𝓝 p, P.IsRoot q := by
    filter_upwards [hev] with q hq
    show P.eval q = 0
    simp only [P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C]
    by_cases h2 : ∃ j, q - z j = 0
    · obtain ⟨j, hj⟩ := h2
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]; simp
    push Not at h2
    have h3 : phA m z q ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h2 j)
    have h4 : ka m z l q = 0 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hq).resolve_left h3)
    rw [hQe, ← ka_poly h2, h4]; simp
  have h2 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (infinite_of_mem_nhds p h1)
  have h4 : Q = 0 := (mul_eq_zero.1 h2).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => Polynomial.X_sub_C_ne_zero _)
  apply hl
  funext k
  have h5 := hQe (z k)
  rw [h4, Polynomial.eval_zero, Finset.sum_eq_single k] at h5
  · have h6 : ∏ j ∈ Finset.univ.erase k, (z k - z j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => H.reg hR j k (Finset.ne_of_mem_erase hj)
    have h7 := (mul_eq_zero.1 h5.symm).resolve_right h6
    have h8 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    simpa [h8] using h7
  · intro j _ hj
    rw [Finset.prod_eq_zero (i := k) (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ k⟩) (sub_self _), mul_zero]
  · intro h; exact (h (Finset.mem_univ k)).elim

theorem phi_an {m : ℕ} {z : Fin n → ℂ} {p : ℂ} : AnalyticAt ℂ (phA m z) p := by
  unfold phA
  exact Finset.analyticAt_fun_prod _ fun k _ => (analyticAt_id.sub analyticAt_const).pow m

theorem phi_ne {m : ℕ} {z : Fin n → ℂ} {p : ℂ} (h : ∀ k, p ≠ z k) : phA m z p ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (sub_ne_zero.2 (h k))

theorem ka_an {m : ℕ} {z l : Fin n → ℂ} {p : ℂ} (h : ∀ k, p ≠ z k) : AnalyticAt ℂ (ka m z l) p := by
  unfold ka va
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (AnalyticAt.div analyticAt_const (analyticAt_id.sub analyticAt_const) (sub_ne_zero.2 (h k)))

theorem HVAh.pr {m : ℕ} {z l : Fin n → ℂ} {h : ℂ → ℝ} (H : HVAh m z l h) {p : ℂ} (h0 : ∀ k, p ≠ z k) :
    ∃ w g, Pr (phA m z) (ka m z l) h p w g := exists_pr (phi_an) (phi_ne h0) (ka_an h0) (H.loc p h0)

theorem ka_add (m : ℕ) (z l l' : Fin n → ℂ) (a b : ℂ) (p : ℂ) : ka m z (a • l + b • l') p = a * ka m z l p + b * ka m z l' p := by
  unfold ka; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem HVA.zero (m : ℕ) (z : Fin n → ℂ) : HVA m z 0 :=
  ⟨fun _ => 0, fun _ => continuousAt_const, fun _ => le_refl _, fun _ _ _ => rfl, fun p _ => ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun q => by simp [ka]⟩⟩

/-- **Real combinations.** -/
theorem HVA.comb {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z l l' : Fin n → ℂ} (hz : SpA R z) (H : HVA m z l) (H' : HVA m z l') (hl : l ≠ 0) (hl' : l' ≠ 0) (a b : ℝ) :
    HVA m z ((a : ℂ) • l + (b : ℂ) • l') := by
  classical
  obtain ⟨h, H⟩ := H
  obtain ⟨h', H'⟩ := H'
  have key : ∀ p, (∀ k, p ≠ z k) → ∃ w g w' : ℂ → ℂ, Pr (phA m z) (ka m z l) h p w g ∧ Pr (phA m z) (ka m z l') h' p w' g := by
    intro p h0
    obtain ⟨w, g, h1⟩ := H.pr h0
    obtain ⟨w', g', h2⟩ := H'.pr h0
    obtain ⟨e, he, h3⟩ := sq_dich h1.hg h2.hg (by filter_upwards [h1.ev, h2.ev] with q h4 h5; rw [h4.2.2, h5.2.2])
    refine ⟨w, g, fun q => e * w' q, h1, analyticAt_const.mul h2.hw, h1.hg, ?_⟩
    filter_upwards [h2.ev, h3, h1.ev, h2.hw.eventually_analyticAt] with q h4 h5 h6 h7
    refine ⟨?_, ?_, h6.2.2⟩
    · rw [h4.1]; rcases he with rfl | rfl <;> simp
    · rw [deriv_const_mul _ h7.differentiableAt, h4.2.1, h5]; ring
  choose! w g w' h1 h2 using key
  let h'' : ℂ → ℝ := fun p => if ∀ k, p ≠ z k then |(a * w p p + b * w' p p).im| else 0
  have loc : ∀ p, (∀ k, p ≠ z k) → ∀ᶠ q in 𝓝 p, h'' q = |(a * w p q + b * w' p q).im| := by
    intro p h0
    have ho : ∀ᶠ q in 𝓝 p, ∀ k, q ≠ z k := by
      exact eventually_all.2 fun k => isOpen_ne.eventually_mem (h0 k)
    filter_upwards [ho, (h1 p h0).nhds, (h2 p h0).nhds] with q h3 h4 h5
    simp only [h'']; rw [ite_eq_left h3]
    have h6 := h1 q h3
    have h7 := h2 q h3
    have hg0 : ∃ᶠ x in 𝓝 q, g p x ≠ 0 := (Eventually.frequently (by
      filter_upwards [h4.ev, (phi_an (m := m) (z := z)).continuousAt.eventually_ne (phi_ne h3)] with x h8 h9 h10
      rw [← h8.2.2, h10] at h9; simp at h9))
    obtain ⟨e, he, h8⟩ := sq_dich h6.hg h4.hg (by filter_upwards [h4.ev, h6.ev] with x h9 h10; rw [h9.2.2, h10.2.2])
    obtain ⟨c, hc, h9⟩ := h4.rel h6 (nondeg hm hR hz hl q) hg0 he h8
    obtain ⟨c', hc', h10⟩ := h5.rel h7 (nondeg hm hR hz hl' q) hg0 he h8
    rw [h9.self_of_nhds, h10.self_of_nhds]
    rcases he with rfl | rfl
    · congr 1; simp [hc, hc']
    · rw [← abs_neg]; congr 1; simp [hc, hc']; ring
  have hbd : ∀ p, h'' p ≤ |a| * h p + |b| * h' p := by
    intro p
    by_cases h3 : ∀ k, p ≠ z k
    · simp only [h'', ite_eq_left h3]
      rw [(h1 p h3).ev.self_of_nhds.1, (h2 p h3).ev.self_of_nhds.1, ← abs_mul, ← abs_mul]
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; simp
    · simp only [h'', ite_eq_right h3]
      have := H.nonneg p; have := H'.nonneg p; positivity
  have hnn : ∀ p, 0 ≤ h'' p := fun p => by
    simp only [h'']; split_ifs
    · exact abs_nonneg _
    · exact le_refl _
  have hz0 : ∀ p k, p = z k → h'' p = 0 := fun p k hk => by
    simp only [h'']; rw [ite_eq_right]; exact fun h3 => h3 k hk
  have hloc : ∀ p, (∀ k, p ≠ z k) → Loc (fun p => phA m z p * ka m z ((a : ℂ) • l + (b : ℂ) • l') p ^ 2) h'' p := by
    intro p h0
    refine ⟨fun q => a * w p q + b * w' p q, (analyticAt_const.mul (h1 p h0).hw).add (analyticAt_const.mul (h2 p h0).hw), ?_⟩
    filter_upwards [loc p h0, (h1 p h0).ev, (h2 p h0).ev, (h1 p h0).hw.eventually_analyticAt, (h2 p h0).hw.eventually_analyticAt] with q h3 h4 h5 h6 h7
    refine ⟨h3, ?_⟩
    have h8 := ((h6.differentiableAt.hasDerivAt.const_mul (a : ℂ)).add (h7.differentiableAt.hasDerivAt.const_mul (b : ℂ))).deriv
    have h9 : deriv (fun q => a * w p q + b * w' p q) q = a * deriv (w p) q + b * deriv (w' p) q := h8
    rw [h9, h4.2.1, h5.2.1, ka_add, ← h4.2.2]; ring
  refine ⟨h'', fun p => ?_, hnn, hz0, hloc⟩
  by_cases h0 : ∀ k, p ≠ z k
  · exact (hloc p h0).cont
  · push Not at h0
    obtain ⟨k, hk⟩ := h0
    unfold ContinuousAt
    rw [hz0 p k hk]
    refine squeeze_zero hnn hbd ?_
    have h3 := ((H.cont p).tendsto.const_mul |a|).add ((H'.cont p).tendsto.const_mul |b|)
    rw [H.zero p k hk, H'.zero p k hk] at h3
    simpa using h3

theorem HVA.smul {m : ℕ} {z l : Fin n → ℂ} (H : HVA m z l) (a : ℝ) : HVA m z ((a : ℂ) • l) := by
  obtain ⟨h, H⟩ := H
  refine ⟨fun p => |a| * h p, fun p => continuousAt_const.mul (H.cont p), fun p => mul_nonneg (abs_nonneg _) (H.nonneg p), fun p k hk => by rw [H.zero p k hk, mul_zero], fun p h0 => ?_⟩
  obtain ⟨w, hw, hq⟩ := H.loc p h0
  refine ⟨fun q => a * w q, analyticAt_const.mul hw, ?_⟩
  filter_upwards [hq, hw.eventually_analyticAt] with q h1 h2
  refine ⟨by rw [h1.1, Complex.im_ofReal_mul, abs_mul], ?_⟩
  have h3 : ka m z ((a : ℂ) • l) q = a * ka m z l q := by
    have := ka_add m z l 0 a 0 q; simpa using this
  rw [deriv_const_mul _ h2.differentiableAt, mul_pow, h1.2, h3]; ring

theorem HVA.add' {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z l l' : Fin n → ℂ} (hz : SpA R z) (H : HVA m z l) (H' : HVA m z l') : HVA m z (l + l') := by
  by_cases h1 : l = 0
  · rwa [h1, zero_add]
  by_cases h2 : l' = 0
  · rwa [h2, add_zero]
  have := HVA.comb hm hR hz H H' h1 h2 1 1
  simpa using this

theorem HVA.sum {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z : Fin n → ℂ} (hz : SpA R z) {ι : Type*} (s : Finset ι) {l : ι → Fin n → ℂ} (H : ∀ i, HVA m z (l i)) (a : ι → ℝ) :
    HVA m z (∑ i ∈ s, (a i : ℂ) • l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HVA.zero m z
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact HVA.add' hm hR hz ((H i).smul _) ih

theorem phi_dp (m : ℕ) {z : Fin n → ℂ} {p : ℂ} (h : ∀ k, p ≠ z k) : HasDerivAt (phA m z) (phA m z p * (2 * La m z p)) p := by
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), HasDerivAt (fun p : ℂ => (p - z k) ^ m) ((p - z k) ^ m * (m * (1 / (p - z k)))) p := by
    intro k _
    have h2 := sub_ne_zero.2 (h k)
    refine pow_log (f := fun p : ℂ => p - z k) ?_ m
    refine ((hasDerivAt_id p).sub_const (z k)).congr_deriv ?_
    field_simp
  refine (prod_log _ h1).congr_deriv ?_
  have h2 : 2 * La m z p = ∑ k, (m : ℂ) * (1 / (p - z k)) := by
    unfold La; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2]; rfl

theorem phi_rr (m : ℕ) {z z' : Fin n → ℂ} {p : ℂ} (h : ∀ k, p - z k ≠ 0) : phA m z' p = phA m z p * ra m z z' p ^ 2 := by
  rw [ra_sq]; unfold phA
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← mul_pow, mul_div_cancel₀ _ (h k)]

theorem dgA {m : ℕ} {z : Fin n → ℂ} {k : ℂ → ℂ} {h : ℂ → ℝ} {p : ℂ} {w g : ℂ → ℂ} (H : Pr (phA m z) k h p w g) (h0 : ∀ k, p ≠ z k) :
    HasDerivAt g (g p * La m z p) p := by
  have h1 := H.hg.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun q => g q ^ 2) (2 * g p * deriv g p) p := by simpa using h1.fun_pow 2
  have h3 : (fun q => g q ^ 2) =ᶠ[𝓝 p] phA m z := H.ev.mono fun q hq => hq.2.2
  have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (phi_dp m h0)
  have h5 : g p ^ 2 = phA m z p := H.ev.self_of_nhds.2.2
  have h6 : g p ≠ 0 := fun h => phi_ne (m := m) h0 (by rw [← h5, h]; simp)
  refine h1.congr_deriv ?_
  rw [← h5] at h4
  have h7 : 2 * g p * (deriv g p - g p * La m z p) = 0 := by linear_combination h4
  exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (mul_ne_zero two_ne_zero h6))

/-- **Correcting a height by an exact term.** `Q` is a function on `K` with `Q' = ρ κ₁ - κ₀ - L Q`; then `|Im (w + g Q)|` is a height for `(f ρ²) κ₁²`. -/
theorem corr {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z l : Fin n → ℂ} (hz : SpA R z) (hl : l ≠ 0) {h : ℂ → ℝ} (H : HVAh m z l h) {K : Set ℂ} (hK : IsOpen K)
    (hK0 : ∀ p ∈ K, ∀ k, p ≠ z k) {Q ρ κ : ℂ → ℂ} (hQ : ∀ p ∈ K, HasDerivAt Q (ρ p * κ p - ka m z l p - La m z p * Q p) p) :
    ∃ h' : ℂ → ℝ, (∀ p, 0 ≤ h' p) ∧ (∀ p ∈ K, Loc (fun p => phA m z p * ρ p ^ 2 * κ p ^ 2) h' p) ∧
      ∀ p ∈ K, ∃ w g, Pr (phA m z) (ka m z l) h p w g ∧ ∀ᶠ q in 𝓝 p, h' q = |(w q + g q * Q q).im| := by
  have key : ∀ p ∈ K, ∃ w g, Pr (phA m z) (ka m z l) h p w g := fun p hp => H.pr (hK0 p hp)
  choose! w g hwg using key
  have loc : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, |(w q q + g q q * Q q).im| = |(w p q + g p q * Q q).im| := by
    intro p hp
    filter_upwards [hK.mem_nhds hp, (hwg p hp).nhds] with q h1 h2
    exact ((hwg q h1).indep h2 (nondeg hm hR hz hl q) Q).self_of_nhds
  refine ⟨fun p => |(w p p + g p p * Q p).im|, fun p => abs_nonneg _, fun p hp => ?_, fun p hp => ⟨w p, g p, hwg p hp, loc p hp⟩⟩
  have hQa : AnalyticAt ℂ Q p := DifferentiableOn.analyticAt (s := K) (fun q hq => (hQ q hq).differentiableAt.differentiableWithinAt) (hK.mem_nhds hp)
  refine ⟨fun q => w p q + g p q * Q q, (hwg p hp).hw.add ((hwg p hp).hg.mul hQa), ?_⟩
  filter_upwards [loc p hp, hK.mem_nhds hp, (hwg p hp).nhds] with q h1 h2 h3
  refine ⟨h1, ?_⟩
  have h4 := (h3.hw.differentiableAt.hasDerivAt.add ((dgA h3 (hK0 q h2)).mul (hQ q h2))).deriv
  have h5 : deriv (fun q => w p q + g p q * Q q) q = deriv (w p) q + (g p q * La m z q * Q q + g p q * (ρ q * κ q - ka m z l q - La m z q * Q q)) := h4
  rw [h5, h3.ev.self_of_nhds.2.1, ← h3.ev.self_of_nhds.2.2]; ring

/-- **Transport of real periods along a flat dual field.** -/
theorem transport {m : ℕ} (hm : Odd m) {r R : ℝ} (hr : 0 < r) (hR : R = r ^ 2) {ζ l : ℝ → Fin n → ℂ} {ξ : Fin n → ℂ} (H : SegA m ζ l ξ)
    (hs0 : SpA R (ζ 0)) (hs1 : SpA R (ζ 1)) {K : Set ℂ} (hK : IsOpen K) (hG : ∀ p ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, GoodA (ζ 0) (ζ t) p)
    (hA : ∀ k, ∀ p, R / 2 < ‖p - ζ 1 k‖ → ‖p - ζ 1 k‖ < R → p ∈ K) (hC : ∀ p, p ∉ K → ∃ k, ‖p - ζ 1 k‖ ≤ R / 2)
    (hl0 : l 0 ≠ 0) (hl1 : l 1 ≠ 0) (h0 : HVA m (ζ 0) (l 0)) : HVA m (ζ 1) (l 1) := by
  classical
  have hR0 : 0 < R := by rw [hR]; positivity
  have hm1 : 1 ≤ m := hm.pos
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  obtain ⟨h, hh⟩ := h0
  obtain ⟨h', hn', hloc', -⟩ := corr hm1 hR0 hs0 hl0 hh hK (fun p hp => fun k => sub_ne_zero.1 ((hG p hp 0 i0).ne k))
    (Q := NA m ζ l ξ) (ρ := ra m (ζ 0) (ζ 1)) (κ := ka m (ζ 1) (l 1)) (fun p hp => NA_deriv H hK hG hp)
  let F : ℂ → ℂ := fun p => phA m (ζ 1) p * ka m (ζ 1) (l 1) p ^ 2
  have hlocF : ∀ p ∈ K, Loc F h' p := fun p hp => (hloc' p hp).congr (by
    filter_upwards [hK.mem_nhds hp] with q hq
    simp only [F]; rw [phi_rr m (z := ζ 0) (z' := ζ 1) (hG q hq 0 i0).ne]) (Eventually.of_forall fun _ => rfl)
  choose Ω hΩ using fun k => zero_mod hm hr hR hs1 (l 1) k
  let near : ℂ → Fin n → Prop := fun p k => ‖p - ζ 1 k‖ ≤ R / 2
  let h1 : ℂ → ℝ := fun p => if hp : ∃ a, near p a then hl (ζ 1 hp.choose) (Ω hp.choose) p else h' p
  have hD : ∀ a, ∀ p, ‖p - ζ 1 a‖ < R → h1 p = hl (ζ 1 a) (Ω a) p := by
    intro a p hp
    by_cases hp1 : ∃ b, near p b
    · have h2 := hp1.choose_spec
      have h3 : hp1.choose = a := by
        by_contra h3
        have h5 := hs1 a hp1.choose (Ne.symm h3)
        have h4 : ‖ζ 1 hp1.choose - ζ 1 a‖ ≤ ‖p - ζ 1 hp1.choose‖ + ‖p - ζ 1 a‖ := by
          rw [show ζ 1 hp1.choose - ζ 1 a = (p - ζ 1 a) - (p - ζ 1 hp1.choose) by ring]
          linarith [norm_sub_le (p - ζ 1 a) (p - ζ 1 hp1.choose)]
        have h6 : ‖p - ζ 1 hp1.choose‖ ≤ R / 2 := h2
        linarith
      simp only [h1, hp1, dite_true]
      rw [h3]
    · simp only [h1, hp1, dite_false]
      have h2 : R / 2 < ‖p - ζ 1 a‖ := by by_contra h3; exact hp1 ⟨a, not_lt.1 h3⟩
      have hρ : Real.sqrt (R / 2) ^ 2 = R / 2 := Real.sq_sqrt (by positivity)
      refine fill (Real.sqrt_nonneg (R / 2)) ?_ (hΩ a) (h := h') (fun q h3 h4 => hlocF q ?_) (fun q h3 h4 => nondeg hm1 hR0 hs1 hl1 q) p (by rw [hρ]; exact h2) (by rw [← hR]; exact hp)
      · rw [Real.sqrt_lt' hr, ← hR]; linarith
      · exact hA a q (by rwa [hρ] at h3) (by rwa [← hR] at h4)
  have hO : ∀ p, (∀ a, R ≤ ‖p - ζ 1 a‖) → p ∈ K ∧ ∀ᶠ q in 𝓝 p, h1 q = h' q := by
    intro p h2
    constructor
    · by_contra h3
      obtain ⟨a, h5⟩ := hC p h3
      linarith [h2 a]
    · filter_upwards [ball_mem_nhds p (by positivity : 0 < R / 2)] with q hq
      rw [mem_ball, dist_eq_norm] at hq
      have h3 : ¬ ∃ a, near q a := by
        rintro ⟨a, h5⟩
        have h5' : ‖q - ζ 1 a‖ ≤ R / 2 := h5
        have h6 := h2 a
        have h7 : ‖p - ζ 1 a‖ ≤ ‖q - ζ 1 a‖ + ‖q - p‖ := by
          rw [show p - ζ 1 a = (q - ζ 1 a) - (q - p) by ring]; exact norm_sub_le _ _
        linarith
      simp only [h1, h3, dite_false]
  have hloc1 : ∀ p, (∀ k, p ≠ ζ 1 k) → Loc F h1 p := by
    intro p h2
    by_cases h3 : ∀ a, R ≤ ‖p - ζ 1 a‖
    · obtain ⟨h4, h5⟩ := hO p h3
      exact (hlocF p h4).congr (Eventually.of_forall fun _ => rfl) h5
    · push Not at h3
      obtain ⟨a, h4⟩ := h3
      refine (hl_loc hr (hΩ a) (by rw [mem_ball, dist_eq_norm, ← hR]; exact h4) (h2 a)).congr (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; exact h4 : p ∈ ball (ζ 1 a) R)] with q hq
      exact hD a q (by rwa [mem_ball, dist_eq_norm] at hq)
  refine ⟨h1, fun p => ?_, fun p => ?_, fun p k hk => ?_, hloc1⟩
  · by_cases h2 : ∀ k, p ≠ ζ 1 k
    · exact (hloc1 p h2).cont
    · push Not at h2
      obtain ⟨k, rfl⟩ := h2
      refine (hl_cont hr (hΩ k)).congr ?_
      filter_upwards [ball_mem_nhds (ζ 1 k) hR0] with q hq
      exact (hD k q (by rwa [mem_ball, dist_eq_norm] at hq)).symm
  · simp only [h1]; split_ifs
    · exact abs_nonneg _
    · exact hn' p
  · rw [hk, hD k (ζ 1 k) (by simpa using hR0)]; exact hl_zero hr (hΩ k)

end ANPOS

end partA2

section partA3

set_option linter.unusedSectionVars false

open Metric Set Filter Topology

namespace ANPOS

open DNPOS (sum_sym slope_bound)

variable {n : ℕ}

theorem OmA_lin (m : ℕ) (z ξ W W' : Fin n → ℂ) (a b : ℂ) (k : Fin n) : OmA m z ξ (fun i => a * W i + b * W' i) k = a * OmA m z ξ W k + b * OmA m z ξ W' k := by
  unfold OmA; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem OmA_sum (m : ℕ) (z ξ : Fin n → ℂ) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (W : ι → Fin n → ℂ) (k : Fin n) :
    OmA m z ξ (fun i => ∑ j ∈ s, c j * W j i) k = ∑ j ∈ s, c j * OmA m z ξ (W j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [OmA]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have := OmA_lin m z ξ (W i) (fun k => ∑ j ∈ s, c j * W j k) (c i) 1 k
    simp only [one_mul] at this
    rw [this, ih]

theorem OmA_self (m : ℕ) {z : Fin n → ℂ} (h : ∀ j k, j ≠ k → z k - z j ≠ 0) {ξ : Fin n → ℂ} (hξ : ∑ k, ξ k = 0) (k : Fin n) : OmA m z ξ z k = m * n / 2 * ξ k := by
  unfold OmA
  have h1 : ∀ j, (if j = k then (0 : ℂ) else (m / 2 : ℂ) * ((ξ k - ξ j) / (z k - z j) * (z k - z j))) = (m / 2 : ℂ) * (ξ k - ξ j) := by
    intro j
    split_ifs with hj
    · rw [hj]; ring
    · rw [div_mul_cancel₀ _ (h j k hj)]
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hξ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- the quadratic form of the connection -/
theorem OmA_quad (m : ℕ) (z ξ y : Fin n → ℂ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ j k, j ≠ k → -C ≤ ((ξ k - ξ j) / (z k - z j)).re) :
    -(2 * m * n * C) * ∑ k, ‖y k‖ ^ 2 ≤ (∑ k, OmA m z ξ y k * (starRingEnd ℂ) (y k)).re := by
  have h1 : ∑ k, OmA m z ξ y k * (starRingEnd ℂ) (y k) = ∑ k, ∑ j, if j = k then (0 : ℂ) else
      (m / 4 : ℂ) * ((ξ k - ξ j) / (z k - z j) * ((‖y k - y j‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [OmA, Finset.sum_mul]
    refine sum_sym fun i j => ?_
    by_cases hij : j = i
    · subst hij; simp
    have hji : i ≠ j := fun h => hij h.symm
    simp only [hij, hji, ite_false]
    have e1 : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := fun w => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : ‖y j - y i‖ = ‖y i - y j‖ := norm_sub_rev _ _
    have e4 : (ξ j - ξ i) / (z j - z i) = (ξ i - ξ j) / (z i - z j) := by rw [← neg_sub (ξ i), ← neg_sub (z i), neg_div_neg_eq]
    rw [e2, e4, e1, map_sub]
    ring
  rw [h1, Complex.re_sum]
  have h2 : ∀ k, (∑ j, if j = k then (0 : ℂ) else (m / 4 : ℂ) * ((ξ k - ξ j) / (z k - z j) * ((‖y k - y j‖ ^ 2 : ℝ) : ℂ))).re ≥ ∑ j, -(m * C) * (‖y k‖ ^ 2 + ‖y j‖ ^ 2) := by
    intro k
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h9 : 0 ≤ (m : ℝ) * C * (‖y k‖ ^ 2 + ‖y j‖ ^ 2) := by positivity
    split_ifs with hj
    · rw [Complex.zero_re]; linarith
    · have h3 := h j k hj
      rw [show (m / 4 : ℂ) = ((m / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
      have h5 : ‖y k - y j‖ ^ 2 ≤ 2 * (‖y k‖ ^ 2 + ‖y j‖ ^ 2) := by
        have := norm_sub_le (y k) (y j)
        have h0 := norm_nonneg (y k - y j)
        nlinarith [sq_nonneg (‖y k‖ - ‖y j‖), norm_nonneg (y k), norm_nonneg (y j)]
      have h6 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖y k - y j‖)
      have h7 := mul_le_mul_of_nonneg_left h5 hC
      have h8 : (m : ℝ) / 4 * (-C * (2 * (‖y k‖ ^ 2 + ‖y j‖ ^ 2))) ≤ m / 4 * (((ξ k - ξ j) / (z k - z j)).re * ‖y k - y j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k _ => h2 k)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The drift estimate**: `y' = - Om(v) y - κ v`, `y(a) = 0` gives `|y|² ≤ const (s - a)`. -/
theorem drift_est {m : ℕ} {z : ℝ → Fin n → ℂ} {v : Fin n → ℂ} {C a b : ℝ} (hC : 0 ≤ C) (hab : a ≤ b) (hb1 : b - a ≤ 1) (h : ∀ s ∈ Icc a b, ∀ j k, j ≠ k →
      -C ≤ ((v k - v j) / (z s k - z s j)).re)
    {y : ℝ → Fin n → ℂ} {κ : ℝ} (hy : ∀ s ∈ Icc a b, ∀ k, HasDerivAt (fun s => y s k) (-OmA m (z s) v (y s) k - κ * v k) s) (hya : ∀ k, y a k = 0) :
    ∑ k, ‖y b k‖ ^ 2 ≤ (κ ^ 2 * ∑ k, ‖v k‖ ^ 2) * Real.exp (4 * m * n * C + 1) * (b - a) := by
  set A := 4 * m * n * C + 1 with hA
  set B := κ ^ 2 * ∑ k, ‖v k‖ ^ 2 with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 ≤ B := by positivity
  let u : ℝ → ℝ := fun s => ∑ k, ‖y s k‖ ^ 2
  have hu : ∀ s ∈ Icc a b, HasDerivAt u (∑ k, 2 * ((-OmA m (z s) v (y s) k - κ * v k) * (starRingEnd ℂ) (y s k)).re) s := by
    intro s hs
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 := (hy s hs k).norm_sq
    refine h1.congr_deriv ?_
    rw [Complex.inner]
  have hbd : ∀ s ∈ Icc a b, ∑ k, 2 * ((-OmA m (z s) v (y s) k - κ * v k) * (starRingEnd ℂ) (y s k)).re ≤ A * u s + B := by
    intro s hs
    have h1 := OmA_quad m (z s) v (y s) hC (h s hs)
    have h2 : ∑ k, 2 * ((-OmA m (z s) v (y s) k - κ * v k) * (starRingEnd ℂ) (y s k)).re =
        -2 * (∑ k, OmA m (z s) v (y s) k * (starRingEnd ℂ) (y s k)).re + ∑ k, -2 * κ * (v k * (starRingEnd ℂ) (y s k)).re := by
      rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_mul, neg_mul, Complex.sub_re, Complex.neg_re, mul_assoc, Complex.re_ofReal_mul]; ring
    have h3 : ∑ k, -2 * κ * (v k * (starRingEnd ℂ) (y s k)).re ≤ ∑ k, (κ ^ 2 * ‖v k‖ ^ 2 + ‖y s k‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h4 : |(v k * (starRingEnd ℂ) (y s k)).re| ≤ ‖v k‖ * ‖y s k‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
      have h5 : -2 * κ * (v k * (starRingEnd ℂ) (y s k)).re ≤ 2 * |κ| * (‖v k‖ * ‖y s k‖) := by
        calc _ ≤ |-2 * κ * (v k * (starRingEnd ℂ) (y s k)).re| := le_abs_self _
          _ = 2 * |κ| * |(v k * (starRingEnd ℂ) (y s k)).re| := by rw [abs_mul, abs_mul]; norm_num
          _ ≤ _ := by gcongr
      have h6 := sq_nonneg (|κ| * ‖v k‖ - ‖y s k‖)
      have h7 : |κ| ^ 2 = κ ^ 2 := sq_abs κ
      nlinarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum (f := fun k => ‖v k‖ ^ 2)] at h3
    rw [h2]
    simp only [u, hA, hB]
    nlinarith
  have hE : ∀ s ∈ Icc a b, HasDerivAt (fun s => Real.exp (-(A * (s - a))) * u s - B * (s - a)) (-A * Real.exp (-(A * (s - a))) * u s + Real.exp (-(A * (s - a))) * (∑ k, 2 * ((-OmA m (z s) v (y s) k - κ * v k) * (starRingEnd ℂ) (y s k)).re) - B) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => -(A * (s - a))) (-A) s := by simpa using (((hasDerivAt_id s).sub_const a).const_mul A).fun_neg
    have h2 := (h1.exp.mul (hu s hs)).sub (((hasDerivAt_id s).sub_const a).const_mul B)
    refine h2.congr_deriv ?_
    ring
  have hmono : AntitoneOn (fun s => Real.exp (-(A * (s - a))) * u s - B * (s - a)) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun s hs => (hE s hs).continuousAt.continuousWithinAt) (fun s hs => (hE s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs' := interior_subset hs
    rw [(hE s hs').deriv]
    have h1 := hbd s hs'
    have h2 : 0 < Real.exp (-(A * (s - a))) := Real.exp_pos _
    have h3 : Real.exp (-(A * (s - a))) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hA0.le (sub_nonneg.2 hs'.1); linarith)
    have h4 := mul_le_mul_of_nonneg_left h1 h2.le
    nlinarith
  have h1 := hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hua : u a = 0 := by simp [u, hya]
  simp only [hua, sub_self, mul_zero] at h1
  have h2 : Real.exp (-(A * (b - a))) * u b ≤ B * (b - a) := by linarith
  have h3 : u b ≤ B * (b - a) * Real.exp (A * (b - a)) := by
    have h4 : u b = Real.exp (-(A * (b - a))) * u b * Real.exp (A * (b - a)) := by
      rw [mul_right_comm, ← Real.exp_add]; simp
    rw [h4]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have h4 : Real.exp (A * (b - a)) ≤ Real.exp A := Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ _ := h3
    _ ≤ B * (b - a) * Real.exp A := mul_le_mul_of_nonneg_left h4 (mul_nonneg hB0 (sub_nonneg.2 hab))
    _ = _ := by ring

/-- **The real functional tends to the point.** -/
theorem drift {m : ℕ} {x v : Fin n → ℂ} {δ : ℝ} (hδ : 0 < δ) {z : ℝ → Fin n → ℂ} (hz : ∀ s k, z s k = x k + s * v k)
    (hreg : ∀ s ∈ Ioc 0 δ, ∀ j k, j ≠ k → z s k - z s j ≠ 0) (hv : ∑ k, v k = 0) {ι : Type*} [Fintype ι] {l : ι → ℝ → Fin n → ℂ}
    (hl : ∀ j, ∀ s ∈ Ioc 0 δ, ∀ k, HasDerivAt (fun s => l j s k) (-OmA m (z s) v (l j s) k) s) {φ : ι → ℝ → ℂ}
    (hφ : ∀ s ∈ Ioc 0 δ, ∀ k, z s k = ∑ j, φ j s * l j s k) {c : ι → ℂ} (hc : ∀ j, Tendsto (φ j) (𝓝[>] 0) (𝓝 (c j))) :
    Tendsto (fun s k => ∑ j, c j * l j s k) (𝓝[>] 0) (𝓝 x) := by
  classical
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 δ := Ioc_mem_nhdsGT hδ
  obtain ⟨C, hC, hCb⟩ : ∃ C ≥ 0, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k → -C ≤ ((v k - v j) / (z s k - z s j)).re := by
    have h1 : ∀ q : Fin n × Fin n, ∃ C ≥ 0, ∀ᶠ s : ℝ in 𝓝[>] 0, q.1 ≠ q.2 → -C ≤ ((v q.2 - v q.1) / (z s q.2 - z s q.1)).re := by
      rintro ⟨j, k⟩
      by_cases hjk : j = k
      · exact ⟨0, le_refl _, Eventually.of_forall fun s h => (h hjk).elim⟩
      obtain ⟨C1, h1, h2⟩ := slope_bound (a := x k - x j) (b := v k - v j) (by
        filter_upwards [hpos] with s hs h0
        apply (hreg s hs j k hjk); rw [hz, hz]; linear_combination h0)
      refine ⟨C1, h1, ?_⟩
      filter_upwards [h2] with s h5 _
      have e1 : z s k - z s j = x k - x j + s * (v k - v j) := by rw [hz, hz]; ring
      show -C1 ≤ ((v k - v j) / (z s k - z s j)).re
      rw [e1]; exact h5
    choose C h2 h3 using h1
    refine ⟨∑ q, C q, Finset.sum_nonneg fun q _ => h2 q, ?_⟩
    filter_upwards [eventually_all.2 h3] with s h4 j k hjk
    have h5 : C (j, k) ≤ ∑ q, C q := Finset.single_le_sum (fun q _ => h2 q) (Finset.mem_univ (j, k))
    exact (neg_le_neg h5).trans (h4 (j, k) hjk)
  obtain ⟨δ', hδ', hall⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 (hCb.and (hpos.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))))
  have hδ0 : (0 : ℝ) < δ' := hδ'
  set κ : ℝ := m * n / 2 + 1 with hκ
  set D := (κ ^ 2 * ∑ k, ‖v k‖ ^ 2) * Real.exp (4 * m * n * C + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  have key : ∀ s ∈ Ioc 0 δ', ∀ a ∈ Ioc 0 s, ∑ k, ‖∑ j, φ j a * l j s k - z s k‖ ^ 2 ≤ D * s := by
    intro s hs a ha
    have hI : ∀ t ∈ Icc a s, t ∈ Ioc 0 δ' := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans hs.2⟩
    have h1 := drift_est (m := m) (z := z) (v := v) (y := fun t k => ∑ j, φ j a * l j t k - z t k) (κ := κ) hC ha.2
      (by have := (hall hs).2.2.2; linarith [ha.1]) (fun t ht => (hall (hI t ht)).1) (fun t ht k => ?_) (fun k => by
        have h2 := hφ a (hall (hI a (left_mem_Icc.2 ha.2))).2.1 k
        show ∑ j, φ j a * l j a k - z a k = 0
        rw [← h2, sub_self])
    · refine h1.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [ha.1]) hD0
    · have ht' := (hall (hI t ht)).2.1
      have h2 : HasDerivAt (fun t => ∑ j, φ j a * l j t k) (∑ j, φ j a * -OmA m (z t) v (l j t) k) t := HasDerivAt.fun_sum fun j _ => (hl j t ht' k).const_mul _
      have h3 : HasDerivAt (fun t => z t k) (v k) t := by
        have h4 : HasDerivAt (fun t : ℝ => x k + (t : ℂ) * v k) (v k) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (v k)).const_add (x k)
        have h5 : (fun t => z t k) = fun t : ℝ => x k + (t : ℂ) * v k := funext fun t => hz t k
        rw [h5]; exact h4
      refine (h2.sub h3).congr_deriv ?_
      have h4 : OmA m (z t) v (fun k => ∑ j, φ j a * l j t k - z t k) k = ∑ j, φ j a * OmA m (z t) v (l j t) k - m * n / 2 * v k := by
        have h5 := OmA_lin m (z t) v (fun k => ∑ j, φ j a * l j t k) (z t) 1 (-1) k
        rw [OmA_sum, OmA_self m (hreg t ht') hv] at h5
        simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h5
        exact h5
      rw [h4]
      simp only [mul_neg, Finset.sum_neg_distrib, hκ]
      push_cast; ring
  have key2 : ∀ s ∈ Ioc 0 δ', ∑ k, ‖∑ j, c j * l j s k - z s k‖ ^ 2 ≤ D * s := by
    intro s hs
    have h1 : Tendsto (fun a => ∑ k, ‖∑ j, φ j a * l j s k - z s k‖ ^ 2) (𝓝[>] 0) (𝓝 (∑ k, ‖∑ j, c j * l j s k - z s k‖ ^ 2)) :=
      tendsto_finsetSum _ fun k _ => (((tendsto_finsetSum _ fun j _ => (hc j).mul_const _).sub_const _).norm).pow 2
    exact le_of_tendsto h1 (by filter_upwards [Ioc_mem_nhdsGT hs.1] with a ha using key s hs a ha)
  rw [tendsto_pi_nhds]
  intro k
  have h1 : Tendsto (fun s : ℝ => ∑ j, c j * l j s k - z s k) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun s : ℝ => Real.sqrt (D * s)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => Real.sqrt (D * s) := by fun_prop
      have h3 := this.tendsto 0
      simp only [mul_zero, Real.sqrt_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [Ioc_mem_nhdsGT hδ0] with s hs
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (key2 s hs))
    exact Finset.single_le_sum (f := fun k => ‖∑ j, c j * l j s k - z s k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 : Tendsto (fun s => z s k) (𝓝[>] 0) (𝓝 (x k)) := by
    have h3 : (fun s => z s k) = fun s : ℝ => x k + (s : ℂ) * v k := funext fun t => hz t k
    rw [h3]
    have : Continuous fun s : ℝ => x k + (s : ℂ) * v k := by fun_prop
    have h4 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h3 := h1.add h2
  simpa using h3

end ANPOS

end partA3

section partA4

set_option linter.unusedSectionVars false

open Metric Set Filter Topology

namespace ANPOS

open DNPOS (sum_sym CV bp hasDerivAt_line line_mem small_ex ne_right)

variable {n : ℕ}

/-- index of a root `e_a - e_b` -/
abbrev Ro (n : ℕ) := {q : Fin n × Fin n // q.1 ≠ q.2}

noncomputable def ro (i : Ro n) : CV n →L[ℂ] ℂ := (ContinuousLinearMap.proj i.1.1 : CV n →L[ℂ] ℂ) - ContinuousLinearMap.proj i.1.2

noncomputable def rw' (i : Ro n) : CV n := (1 / 2 : ℂ) • (Pi.single i.1.1 1 - Pi.single i.1.2 1)

theorem ro_apply (i : Ro n) (x : CV n) : ro i x = x i.1.1 - x i.1.2 := rfl

theorem rw'_apply (i : Ro n) (k : Fin n) : rw' i k = (1 / 2 : ℂ) * ((if k = i.1.1 then 1 else 0) - (if k = i.1.2 then 1 else 0)) := by
  simp [rw', Pi.single_apply]

def rsA (i j : Ro n) : Ro n := ⟨(Equiv.swap i.1.1 i.1.2 j.1.1, Equiv.swap i.1.1 i.1.2 j.1.2), fun h => j.2 ((Equiv.swap _ _).injective h)⟩

theorem rsA_invol (i j : Ro n) : rsA i (rsA i j) = j := by
  apply Subtype.ext; simp [rsA]

theorem ro_self (i : Ro n) : ro i (rw' i) = 1 := by
  rw [ro_apply, rw'_apply, rw'_apply]
  have h := i.2
  simp [h, Ne.symm h]; norm_num

theorem ro_symm (i j : Ro n) : ro i (rw' j) = ro j (rw' i) := by
  simp only [ro_apply, rw'_apply]
  simp only [eq_comm (a := i.1.1), eq_comm (a := i.1.2)]
  ring

theorem swap_coord (i : Ro n) (c : Fin n) (x : CV n) : x (Equiv.swap i.1.1 i.1.2 c) = x c - 2 * rw' i c * ro i x := by
  rw [rw'_apply, ro_apply]
  have h := i.2
  by_cases h1 : c = i.1.1
  · subst h1; simp [h]
  by_cases h2 : c = i.1.2
  · subst h2; simp [Ne.symm h]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]

theorem ro_rs (i j : Ro n) (x : CV n) : ro (rsA i j) x = ro j x - 2 * ro j (rw' i) * ro i x := by
  rw [ro_apply]; simp only [rsA]
  rw [swap_coord i j.1.1 x, swap_coord i j.1.2 x, ro_apply j x, ro_apply j (rw' i)]; ring

theorem rw'_rs (i j : Ro n) : rw' (rsA i j) = rw' j - (2 * ro j (rw' i)) • rw' i := by
  funext k
  have key : ∀ (i' : Ro n), rw' i' k = (1 / 2 : ℂ) * ro i' (Pi.single k 1) := fun i' => by
    rw [rw'_apply, ro_apply]; simp only [Pi.single_apply, eq_comm (a := k)]
  rw [key, ro_rs, Pi.sub_apply, Pi.smul_apply, key j, key i, smul_eq_mul]; ring

/-- a field with `dΦ = σ OmA Φ` on `U` -/
def IsFlA (σ : ℂ) (m : ℕ) (Φ : CV n → CV n) (U : Set (CV n)) : Prop :=
  ∀ z ∈ U, ∀ k, ∃ D : CV n →L[ℂ] ℂ, HasFDerivAt (fun z => Φ z k) D z ∧ ∀ ξ, D ξ = σ * OmA m z ξ (Φ z) k

def RegA (n : ℕ) : Set (CV n) := {z | ∀ j k, j ≠ k → z k - z j ≠ 0}

theorem ro_ne {z : CV n} (hz : z ∈ RegA n) (i : Ro n) : ro i z ≠ 0 := by
  rw [ro_apply]; exact hz _ _ (Ne.symm i.2)

theorem root_sum (m : ℕ) (z ξ W : CV n) (k : Fin n) :
    (m : ℂ) * ((1 / 2 : ℂ) * ∑ i : Ro n, ro i ξ * ro i (Pi.single k 1) / ro i z * ((1 / 2 : ℂ) * (W i.1.1 - W i.1.2))) = OmA m z ξ W k := by
  classical
  let T : Fin n → Fin n → ℂ := fun a b => (ξ a - ξ b) / (z a - z b) * (W a - W b)
  let δ : Fin n → ℂ := fun a => if a = k then 1 else 0
  let G : Fin n × Fin n → ℂ := fun q => (1 / 2 : ℂ) * ((δ q.1 - δ q.2) * T q.1 q.2)
  have h1 : ∑ i : Ro n, ro i ξ * ro i (Pi.single k 1) / ro i z * ((1 / 2 : ℂ) * (W i.1.1 - W i.1.2)) = ∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, G q.1 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [ro_apply, Pi.single_apply, G, T, δ]; ring
  have h2 : ∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, G q.1 = ∑ a, ∑ b, if a = b then 0 else G (a, b) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2) (by simp) G, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a = b <;> simp [h]
  have hT : ∀ a b, T b a = -T a b := fun a b => by
    have : (ξ a - ξ b) / (z a - z b) = (ξ b - ξ a) / (z b - z a) := by rw [← neg_sub (ξ b), ← neg_sub (z b), neg_div_neg_eq]
    simp only [T]; rw [this]; ring
  have h3 : ∑ a, ∑ b, (if a = b then 0 else G (a, b)) = ∑ a, ∑ b, (δ a * (if b = a then 0 else T a b)) := by
    refine sum_sym fun a b => ?_
    by_cases h : a = b
    · subst h; simp
    · simp only [G, ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [hT a b]; ring
  rw [h1, h2, h3]
  have h4 : ∀ a, ∑ b, (δ a * (if b = a then 0 else T a b)) = if a = k then ∑ b, (if b = k then 0 else T k b) else 0 := fun a => by
    by_cases h : a = k
    · subst h; simp only [δ, ite_true, one_mul]
    · simp [δ, h]
  simp only [h4]
  rw [Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k)]
  unfold OmA
  rw [show (m : ℂ) * (1 / 2 * ∑ b, if b = k then 0 else T k b) = (m / 2) * ∑ b, if b = k then 0 else T k b by ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b = k
  · simp [h]
  · simp only [ite_eq_right h, T]

/-- **Existence of flat fields** on a convex open set of regular points. -/
theorem fl_exists (σ : ℂ) (m : ℕ) {U : Set (CV n)} (hU : IsOpen U) (hc : Convex ℝ U) (hr : U ⊆ RegA n) {z₀ : CV n} (h0 : z₀ ∈ U) (w₀ : CV n) :
    ∃ Φ : CV n → CV n, Φ z₀ = w₀ ∧ IsFlA σ m Φ U := by
  classical
  let P : Ro n → (CV n →L[ℂ] ℂ) →L[ℂ] (CV n →L[ℂ] ℂ) := fun i => (σ * (m : ℂ)) • CLSOL.Po ro rw' i
  have hP : ∀ z ξ φ, CLSOL.Ac ro P z ξ φ = (σ * (m : ℂ)) • CLSOL.Ac ro (CLSOL.Po ro rw') z ξ φ := fun z ξ φ => by
    rw [CLSOL.Ac_ap, CLSOL.Ac_ap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P, ContinuousLinearMap.smul_apply]
    rw [smul_comm]
  let φ₀ : CV n →L[ℂ] ℂ := ∑ k, w₀ k • ContinuousLinearMap.proj k
  obtain ⟨Φ, h1, h2⟩ := CLSOL.grad_ex (ro (n := n)) P hU hc (fun z hz i => ro_ne (hr hz) i) (fun z hz x y φ => by
    rw [hP, hP, hP, hP, map_smul, map_smul, CLSOL.Ac_comm ro rw' rsA ro_self ro_symm rsA_invol ro_rs rw'_rs (fun i => ro_ne (hr hz) i)]) h0 φ₀
  refine ⟨fun z k => Φ z (Pi.single k 1), ?_, fun z hz k => ?_⟩
  · funext k; show Φ z₀ (Pi.single k 1) = _; rw [h1]; simp [φ₀, Pi.single_apply]
  · let ev : (CV n →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)
    refine ⟨ev.comp ((CLSOL.Ac ro P z).flip (Φ z)), ev.hasFDerivAt.comp z (h2 z hz), fun ξ => ?_⟩
    show CLSOL.Ac ro P z ξ (Φ z) (Pi.single k 1) = _
    rw [hP, ContinuousLinearMap.smul_apply, CLSOL.Ac_apply, ← root_sum, smul_eq_mul, mul_assoc]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [rw', map_smul, map_sub, smul_eq_mul]

/-- `OmA` is symmetric for the pairing -/
theorem OmA_symm (m : ℕ) (z ξ l w : CV n) : bp (OmA m z ξ l) w = bp l (OmA m z ξ w) := by
  unfold bp OmA
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine sum_sym fun i j => ?_
  by_cases h : i = j
  · subst h; simp
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
    have h1 : (ξ j - ξ i) / (z j - z i) = (ξ i - ξ j) / (z i - z j) := by rw [← neg_sub (ξ i), ← neg_sub (z i), neg_div_neg_eq]
    rw [h1]; ring

theorem IsFlA.mono {σ : ℂ} {m : ℕ} {Φ : CV n → CV n} {U V : Set (CV n)} (H : IsFlA σ m Φ U) (h : V ⊆ U) : IsFlA σ m Φ V := fun z hz => H z (h hz)

theorem IsFlA.cont {σ : ℂ} {m : ℕ} {Φ : CV n → CV n} {U : Set (CV n)} (H : IsFlA σ m Φ U) {z : CV n} (hz : z ∈ U) : ContinuousAt Φ z :=
  continuousAt_pi.2 fun k => by obtain ⟨D, h, _⟩ := H z hz k; exact h.continuousAt

/-- derivative along a curve -/
theorem IsFlA.along {σ : ℂ} {m : ℕ} {Φ : CV n → CV n} {U : Set (CV n)} (H : IsFlA σ m Φ U) {γ : ℝ → CV n} {t : ℝ} {ξ : CV n} (hz : γ t ∈ U) (hγ : HasDerivAt γ ξ t) (k : Fin n) :
    HasDerivAt (fun t => Φ (γ t) k) (σ * OmA m (γ t) ξ (Φ (γ t)) k) t := by
  obtain ⟨D, h, h1⟩ := H (γ t) hz k
  have := (h.restrictScalars ℝ).comp_hasDerivAt t hγ
  rw [← h1 ξ]; exact this

/-- **The pairing of a dual flat field and a flat field is constant.** -/
theorem pair_const {σ : ℂ} {m : ℕ} {L Φ : CV n → CV n} {U : Set (CV n)} (hc : Convex ℝ U) (hL : IsFlA (-σ) m L U) (hΦ : IsFlA σ m Φ U) {z z' : CV n} (hz : z ∈ U) (hz' : z' ∈ U) :
    bp (L z') (Φ z') = bp (L z) (Φ z) := by
  let γ : ℝ → CV n := fun t => z + (t : ℂ) • (z' - z)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht => line_mem hc hz hz' ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => bp (L (γ t)) (Φ (γ t))) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun t => bp (L (γ t)) (Φ (γ t))) (∑ k, ((-σ * OmA m (γ t) (z' - z) (L (γ t)) k) * Φ (γ t) k + L (γ t) k * (σ * OmA m (γ t) (z' - z) (Φ (γ t)) k))) t :=
      HasDerivAt.fun_sum fun k _ => (hL.along (hγ t ht) (hasDerivAt_line z z' t) k).mul (hΦ.along (hγ t ht) (hasDerivAt_line z z' t) k)
    convert h1 using 1
    have h2 := OmA_symm m (γ t) (z' - z) (L (γ t)) (Φ (γ t))
    unfold bp at h2
    rw [Finset.sum_add_distrib]
    have e1 : ∑ k, -σ * OmA m (γ t) (z' - z) (L (γ t)) k * Φ (γ t) k = -σ * ∑ k, OmA m (γ t) (z' - z) (L (γ t)) k * Φ (γ t) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, L (γ t) k * (σ * OmA m (γ t) (z' - z) (Φ (γ t)) k) = σ * ∑ k, L (γ t) k * OmA m (γ t) (z' - z) (Φ (γ t)) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, h2]; ring
  have h3 := constant_of_has_deriv_right_zero (f := fun t => bp (L (γ t)) (Φ (γ t))) (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simpa [γ] using h3

/-- **Uniqueness.** -/
theorem fl_const (σ : ℂ) (m : ℕ) (U : Set (CV n)) : IsFlA σ m (fun _ _ => 1) U := fun z _ k => ⟨0, hasFDerivAt_const _ _, fun ξ => by simp [OmA]⟩

theorem fl_sum {m : ℕ} {L : CV n → CV n} {U : Set (CV n)} (hc : Convex ℝ U) (hL : IsFlA (-1) m L U) {z z' : CV n} (hz : z ∈ U) (hz' : z' ∈ U) :
    ∑ k, L z' k = ∑ k, L z k := by
  have := pair_const hc hL (fl_const 1 m U) hz hz'
  simpa [bp] using this

theorem fl_unique {σ : ℂ} {m : ℕ} {Φ Ψ : CV n → CV n} {U : Set (CV n)} (hU : IsOpen U) (hc : Convex ℝ U) (hr : U ⊆ RegA n) (h1 : IsFlA σ m Φ U) (h2 : IsFlA σ m Ψ U)
    {z₀ : CV n} (h0 : z₀ ∈ U) (h : Φ z₀ = Ψ z₀) {z : CV n} (hz : z ∈ U) : Φ z = Ψ z := by
  classical
  funext k
  obtain ⟨L, h3, h4⟩ := fl_exists (-σ) m hU hc hr hz (Pi.single k 1)
  have h5 := pair_const hc h4 h1 h0 hz
  have h6 := pair_const hc h4 h2 h0 hz
  rw [h, ← h6, h3] at h5
  simpa [bp, Pi.single_apply] using h5

theorem SpA_ex {z : CV n} (hz : z ∈ RegA n) (c : ℝ) (hc : 0 < c) : ∃ R > 0, ∀ j k, j ≠ k → c * R ≤ ‖z k - z j‖ := by
  classical
  obtain ⟨e2, h3, h4⟩ := small_ex (f := fun q : Fin n × Fin n => if q.1 = q.2 then 1 else ‖z q.2 - z q.1‖) (fun q => by
    split_ifs with h; exacts [one_pos, norm_pos_iff.2 (hz _ _ h)])
  refine ⟨e2 / c, by positivity, fun j k hjk => ?_⟩
  rw [mul_div_cancel₀ _ hc.ne']; have := h4 (j, k); simp only [ite_eq_right hjk] at this
  exact this

theorem fl_zero (σ : ℂ) (m : ℕ) (U : Set (CV n)) : IsFlA σ m (fun _ => 0) U := fun z _ k => ⟨0, hasFDerivAt_const _ _, fun ξ => by simp [OmA]⟩

theorem fl_ne {σ : ℂ} {m : ℕ} {Φ : CV n → CV n} {U : Set (CV n)} (hU : IsOpen U) (hc : Convex ℝ U) (hr : U ⊆ RegA n) (h1 : IsFlA σ m Φ U)
    {z₀ : CV n} (h0 : z₀ ∈ U) (h : Φ z₀ ≠ 0) {z : CV n} (hz : z ∈ U) : Φ z ≠ 0 := fun h2 =>
  h (fl_unique hU hc hr h1 (fl_zero σ m U) hz h2 h0)

/-- **Real periods are carried along near a point.** -/
theorem HV_local {m : ℕ} (hm : Odd m) {z₀ : CV n} (hz : z₀ ∈ RegA n) : ∃ η₁ > 0, ∀ η > 0, η ≤ η₁ → ∀ L : CV n → CV n, IsFlA (-1) m L (ball z₀ η) →
    ∀ z ∈ ball z₀ η, ∀ z' ∈ ball z₀ η, L z ≠ 0 → L z' ≠ 0 → HVA m z (L z) → HVA m z' (L z') := by
  obtain ⟨R, hR, hb⟩ := SpA_ex hz 6 (by norm_num)
  refine ⟨R / 16, by positivity, fun η hη0 hη => ?_⟩
  have co : ∀ z ∈ ball z₀ η, ∀ k, ‖z k - z₀ k‖ < η := fun z hz k => by
    rw [mem_ball, dist_eq_norm] at hz; exact (norm_le_pi_norm (z - z₀) k).trans_lt hz
  have hSp : ∀ z ∈ ball z₀ η, SpA R z := fun z hz j k hjk => by
    have h1 := co z hz
    have h2 := norm_sub_norm_le (z₀ k - z₀ j) ((z₀ k - z k) - (z₀ j - z j))
    rw [show z₀ k - z₀ j - (z₀ k - z k - (z₀ j - z j)) = z k - z j by ring] at h2
    have h3 := norm_sub_le (z₀ k - z k) (z₀ j - z j)
    rw [norm_sub_rev (z₀ k), norm_sub_rev (z₀ j)] at h3
    linarith [h1 k, h1 j, hb j k hjk]
  have dd : ∀ z ∈ ball z₀ η, ∀ z' ∈ ball z₀ η, ∀ k, ‖z k - z' k‖ ≤ R / 8 := fun z hz z' hz' k => by
    have := norm_sub_le (z k - z₀ k) (z' k - z₀ k)
    rw [sub_sub_sub_cancel_right] at this; linarith [co z hz k, co z' hz' k]
  intro L hL z hzb z' hzb' hl0 hl1 hH
  let ζ : ℝ → CV n := fun t => z + (t : ℂ) • (z' - z)
  have hζ : ∀ t ∈ Icc (0 : ℝ) 1, ζ t ∈ ball z₀ η := fun t ht => line_mem (convex_ball _ _) hzb hzb' ht
  have ζ0 : ζ 0 = z := by simp [ζ]
  have ζ1 : ζ 1 = z' := by simp [ζ]
  have hpos : ∀ w ∈ ball z₀ η, w ∈ RegA n := fun w hw => (hSp w hw).reg hR
  have Hs : SegA m ζ (fun t => L (ζ t)) (z' - z) := by
    refine ⟨fun t _ k => (hasDerivAt_pi.1 (hasDerivAt_line z z' t)) k, fun t ht k => ?_, fun t ht => hpos _ (hζ t ht)⟩
    have := hL.along (hζ t ht) (hasDerivAt_line z z' t) k
    rwa [neg_one_mul] at this
  let K : Set ℂ := {p | ∀ k, R / 2 < ‖p - z' k‖}
  have hK : IsOpen K := by
    have : K = ⋂ k, {p | R / 2 < ‖p - z' k‖} := by ext; simp [K]
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)
  have S1 := hSp z' hzb'
  have key := transport hm (Real.sqrt_pos.2 hR) (Real.sq_sqrt hR.le).symm Hs (by rw [ζ0]; exact hSp z hzb) (by rw [ζ1]; exact S1) hK (fun p hp t ht => ?_)
    (fun k p h1 h2 => ?_) (fun p hpK => ?_) (by simp only [ζ0]; exact hl0) (by simp only [ζ1]; exact hl1) (by simp only [ζ0]; exact hH)
  · simpa only [ζ1] using key
  · intro k
    have h1 := dd _ (hζ t ht) z hzb k
    have h2 := dd z hzb z' hzb' k
    have h3 : R / 2 < ‖p - z' k‖ := hp k
    have h4 := norm_sub_norm_le (p - z' k) (z k - z' k)
    rw [show p - z' k - (z k - z' k) = p - z k by ring] at h4
    rw [ζ0]
    linarith
  · rw [ζ1] at h1 h2
    intro j
    by_cases h : j = k
    · rw [h]; exact h1
    · have h3 := norm_sub_norm_le (z' k - z' j) (z' k - p)
      rw [sub_sub_sub_cancel_left, norm_sub_rev (z' k) p] at h3
      linarith [S1 j k h]
  · rw [ζ1]
    have h1 : ¬ ∀ k, R / 2 < ‖p - z' k‖ := hpK
    push Not at h1; exact h1

theorem isOpen_RegA : IsOpen (RegA n) := by
  have : RegA n = ⋂ j, ⋂ k, {z : CV n | j ≠ k → z k - z j ≠ 0} := by ext; simp [RegA]
  rw [this]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k => ?_
  by_cases h : j = k
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact isOpen_ne_fun (by fun_prop) continuous_const

/-- **Propagation of real periods on a convex set.** -/
theorem HV_convex {m : ℕ} (hm : Odd m) {U : Set (CV n)} (hU : IsOpen U) (hc : Convex ℝ U) (hr : U ⊆ RegA n) {L : CV n → CV n} (hL : IsFlA (-1) m L U)
    (hL0 : ∀ z ∈ U, L z ≠ 0) {z₀ : CV n} (h0 : z₀ ∈ U) (H : HVA m z₀ (L z₀)) : ∀ z ∈ U, HVA m z (L z) := by
  intro z hz
  let γ : ℝ → CV n := fun t => z₀ + (t : ℂ) • (z - z₀)
  have hγs : Continuous γ := by fun_prop
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht => line_mem hc h0 hz ht
  have key := isPreconnected_Icc.induction₂' (s := Icc (0 : ℝ) 1) (fun t t' => HVA m (γ t) (L (γ t)) → HVA m (γ t') (L (γ t'))) (fun t ht => ?_)
    (fun a b c _ _ _ h5 h6 h7 => h6 (h5 h7)) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · have e0 : γ 0 = z₀ := by simp [γ]
    have e1 : γ 1 = z := by simp [γ]
    simp only [e0, e1] at key
    exact key H
  · obtain ⟨η, hη, h4⟩ := HV_local hm (hr (h2 t ht))
    obtain ⟨η', hη', h5⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (h2 t ht))
    set η₂ := min η η' with hη₂d
    have hη₂ : 0 < η₂ := lt_min hη hη'
    have hsub : ball (γ t) η₂ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans h5
    have hloc : ∀ a ∈ ball (γ t) η₂, ∀ b ∈ ball (γ t) η₂, HVA m a (L a) → HVA m b (L b) := fun a ha b hb hH =>
      h4 η₂ hη₂ (min_le_left _ _) L (hL.mono hsub) a ha b hb (hL0 _ (hsub ha)) (hL0 _ (hsub hb)) hH
    have h7 : ∀ᶠ t' in 𝓝[Icc 0 1] t, γ t' ∈ ball (γ t) η₂ := (hγs.continuousAt.eventually_mem (ball_mem_nhds _ hη₂)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h7] with t' h8
    exact ⟨hloc _ (mem_ball_self hη₂) _ h8, hloc _ h8 _ (mem_ball_self hη₂)⟩

/-- The state of the continuation along the path `c`: fields on `U`, where `c` stays for the times in `[T, S)`. -/
structure St {ι : Type} (m : ℕ) (c : ℝ → CV n) (W0 : ι → CV n) (P : ι → ι → ℂ) (T S : ℝ) (U : Set (CV n)) (Φ L : ι → CV n → CV n) (W : ι → ℝ → CV n) : Prop where
  T0 : 0 ≤ T
  TS : T < S
  S1 : S ≤ 1
  op : IsOpen U
  cv : Convex ℝ U
  rg : U ⊆ RegA n
  inU : ∀ t ∈ Ico T S, c t ∈ U
  fl : ∀ j, IsFlA 1 m (Φ j) U
  dl : ∀ j, IsFlA (-1) m (L j) U
  ne : ∀ j, ∀ z ∈ U, L j z ≠ 0
  hv : ∀ j, ∀ z ∈ U, HVA m z (L j z)
  lz : ∀ j, ∀ z ∈ U, ∑ k, L j z k = 0
  bpc : ∀ i j, ∀ z ∈ U, bp (L i z) (Φ j z) = P i j
  w0 : ∀ j, W j 0 = W0 j
  wc : ∀ j, ContinuousOn (W j) (Ico 0 S)
  wd : ∀ j, ∀ t ∈ Ioo 0 S, HasDerivAt (W j) (OmA m (c t) (deriv c t) (W j t)) t
  wΦ : ∀ j, ∀ t ∈ Ico T S, W j t = Φ j (c t)

theorem fl_curve {m : ℕ} {Φ : CV n → CV n} {U : Set (CV n)} (H : IsFlA 1 m Φ U) {c : ℝ → CV n} {t : ℝ} (hz : c t ∈ U) (hc : DifferentiableAt ℝ c t) :
    HasDerivAt (fun t => Φ (c t)) (OmA m (c t) (deriv c t) (Φ (c t))) t := by
  rw [hasDerivAt_pi]; intro k
  have := H.along hz hc.hasDerivAt k
  rwa [one_mul] at this

theorem St.step {ι : Type} {m : ℕ} (hm : Odd m) {c : ℝ → CV n} (hcont : ContinuousOn c (Icc 0 1)) (hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ c t)
    {W0 : ι → CV n} {P : ι → ι → ℂ} {T S : ℝ} {U : Set (CV n)} {Φ L : ι → CV n → CV n} {W : ι → ℝ → CV n} (H : St m c W0 P T S U Φ L W)
    {T' S' : ℝ} {U' : Set (CV n)} (hT' : T' ∈ Ioo T S) (hS' : T' < S') (hS1 : S' ≤ 1) (hU' : IsOpen U') (hc' : Convex ℝ U') (hr' : U' ⊆ RegA n) (hin : ∀ t ∈ Ico T' S', c t ∈ U') :
    ∃ Φ' L' W', St m c W0 P T' S' U' Φ' L' W' := by
  classical
  have hTU : c T' ∈ U := H.inU T' ⟨hT'.1.le, hT'.2⟩
  have hTU' : c T' ∈ U' := hin T' ⟨le_refl _, hS'⟩
  choose Φ' h1 h2 using fun j => fl_exists 1 m hU' hc' hr' hTU' (Φ j (c T'))
  choose L' h3 h4 using fun j => fl_exists (-1) m hU' hc' hr' hTU' (L j (c T'))
  have hVo := H.op.inter hU'
  have hVc := H.cv.inter hc'
  have hVr : U ∩ U' ⊆ RegA n := inter_subset_left.trans H.rg
  have eΦ : ∀ j, ∀ z ∈ U ∩ U', Φ' j z = Φ j z := fun j z hz => fl_unique hVo hVc hVr ((h2 j).mono inter_subset_right) ((H.fl j).mono inter_subset_left) ⟨hTU, hTU'⟩ (h1 j) hz
  have eL : ∀ j, ∀ z ∈ U ∩ U', L' j z = L j z := fun j z hz => fl_unique hVo hVc hVr ((h4 j).mono inter_subset_right) ((H.dl j).mono inter_subset_left) ⟨hTU, hTU'⟩ (h3 j) hz
  have hT0 : 0 < T' := H.T0.trans_lt hT'.1
  have hne : ∀ j, ∀ z ∈ U', L' j z ≠ 0 := fun j z hz => fl_ne hU' hc' hr' (h4 j) hTU' (by rw [h3]; exact H.ne j _ hTU) hz
  let W' : ι → ℝ → CV n := fun j t => if t < T' then W j t else Φ' j (c t)
  obtain ⟨ε, hε, hnear⟩ : ∃ ε > 0, ∀ j, ∀ t ∈ Ioo (T' - ε) T', W j t = Φ' j (c t) := by
    have h5 : ∀ᶠ t in 𝓝 T', c t ∈ U ∩ U' := (hdiff T' ⟨hT0, hS'.trans_le hS1⟩).continuousAt.eventually_mem (hVo.mem_nhds ⟨hTU, hTU'⟩)
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
    refine ⟨min ε (T' - T), lt_min hε (sub_pos.2 hT'.1), fun j t ht => ?_⟩
    have h7 : T' - ε < t := by have := min_le_left ε (T' - T); linarith [ht.1]
    have h8 : T < t := by have := min_le_right ε (T' - T); linarith [ht.1]
    rw [H.wΦ j t ⟨h8.le, ht.2.trans hT'.2⟩, eΦ j]
    exact h6 t (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
  have hd1 : ∀ j, ∀ t ∈ Ioo 0 S', HasDerivAt (W' j) (OmA m (c t) (deriv c t) (W' j t)) t := by
    intro j t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hS1⟩
    by_cases h5 : t < T'
    · have h6 : W' j t = W j t := by simp only [W', ite_eq_left h5]
      rw [h6]
      refine (H.wd j t ⟨ht.1, h5.trans hT'.2⟩).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h5] with s hs; simp only [W', ite_eq_left hs]
    · have h6 : W' j t = Φ' j (c t) := by simp only [W', ite_eq_right h5]
      rw [h6]
      refine (fl_curve (h2 j) (hin t ⟨not_lt.1 h5, ht.2⟩) (hdiff t ht1)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (by linarith [not_lt.1 h5] : T' - ε < t)] with s hs
      by_cases h7 : s < T'
      · simp only [W', ite_eq_left h7]; exact hnear j s ⟨hs, h7⟩
      · simp only [W', ite_eq_right h7]
  refine ⟨Φ', L', W', ⟨hT0.le, hS', hS1, hU', hc', hr', hin, h2, h4, hne, fun j => ?_, fun j z hz => by rw [fl_sum hc' (h4 j) hTU' hz, h3]; exact H.lz j _ hTU, fun i j z hz => ?_, fun j => ?_, fun j t ht => ?_, hd1, fun j t ht => ?_⟩⟩
  · refine HV_convex hm hU' hc' hr' (h4 j) (hne j) hTU' ?_
    rw [h3]; exact H.hv j _ hTU
  · rw [pair_const hc' (h4 i) (h2 j) hTU' hz, h1, h3]; exact H.bpc i j _ hTU
  · simp only [W', ite_eq_left hT0]; exact H.w0 j
  · rcases ht.1.eq_or_lt with h5 | h5
    · subst h5
      have h6 := H.wc j 0 ⟨le_refl _, hT0.trans hT'.2⟩
      have h7 : W' j =ᶠ[𝓝 0] W j := by filter_upwards [gt_mem_nhds hT0] with s hs; simp only [W', ite_eq_left hs]
      have h8 : ContinuousWithinAt (W j) (Ico 0 S') 0 := by
        refine h6.mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin]
        exact ⟨Iio S, isOpen_Iio, hT0.trans hT'.2, fun s hs => ⟨hs.2.1, hs.1⟩⟩
      exact h8.congr_of_eventuallyEq (h7.filter_mono nhdsWithin_le_nhds) h7.self_of_nhds
    · exact (hd1 j t ⟨h5, ht.2⟩).continuousAt.continuousWithinAt
  · simp only [W', ite_eq_right (not_lt.2 ht.1)]

/-- **The continuation reaches the last stretch of the path.** -/
theorem St.reach {ι : Type} {m : ℕ} (hm : Odd m) {c : ℝ → CV n} (hcont : ContinuousOn c (Icc 0 1)) (hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ c t)
    (hreg : ∀ t ∈ Ico (0 : ℝ) 1, c t ∈ RegA n) {W0 : ι → CV n} {P : ι → ι → ℂ} {S : ℝ} {U : Set (CV n)} {Φ L : ι → CV n → CV n} {W : ι → ℝ → CV n} (H : St m c W0 P 0 S U Φ L W)
    {τ : ℝ} (hτ : τ < 1) {V : Set (CV n)} (hV : IsOpen V) (hVc : Convex ℝ V) (hVr : V ⊆ RegA n) (hVin : ∀ t ∈ Ico τ 1, c t ∈ V) :
    ∃ T Φ' L' W', τ ≤ T ∧ St m c W0 P T 1 V Φ' L' W' := by
  let A : Set ℝ := {t | t ∈ Ico (0 : ℝ) 1 ∧ ∃ T S U Φ L W, t ∈ Ico T S ∧ St m c W0 P T S U Φ L W}
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_refl _, zero_lt_one⟩, 0, S, U, Φ, L, W, ⟨le_refl _, H.TS⟩, H⟩
  have hAll : ∀ t ∈ Ico (0 : ℝ) 1, t ∈ A := by
    intro t ht
    by_contra hcon
    let B : Set ℝ := A ∩ Iic t
    have hB0 : (0 : ℝ) ∈ B := ⟨hA0, ht.1⟩
    have hBb : BddAbove B := ⟨t, fun s hs => hs.2⟩
    set s := sSup B with hs
    have hs0 : 0 ≤ s := le_csSup hBb hB0
    have hst : s ≤ t := csSup_le ⟨0, hB0⟩ fun x hx => hx.2
    have hs1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs0, hst.trans_lt ht.2⟩
    have hsA : s ∈ A := by
      rcases hs0.eq_or_lt with h | h
      · rw [← h]; exact hA0
      · obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 isOpen_RegA (c s) (hreg s hs1)
        have h2 := (hdiff s ⟨h, hs1.2⟩).continuousAt.eventually_mem (ball_mem_nhds (c s) hr)
        obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
        obtain ⟨x, hx, hx1⟩ := exists_lt_of_lt_csSup ⟨0, hB0⟩ (show max (s - ε) 0 < s from max_lt (by linarith) h)
        have hxs : x ≤ s := le_csSup hBb hx
        rcases hxs.eq_or_lt with h4 | h4
        · rw [← h4]; exact hx.1
        obtain ⟨T, S₂, U₂, Φ₂, L₂, W₂, h5, h6⟩ := hx.1.2
        have hx2 : s - ε < x := (le_max_left _ _).trans_lt hx1
        obtain ⟨T', h7, h8⟩ := exists_between (lt_min h5.2 h4)
        obtain ⟨Φ₃, L₃, W₃, h9⟩ := h6.step hm hcont hdiff (T' := T') (S' := min (s + ε) 1) (U' := ball (c s) r) ⟨h5.1.trans_lt h7, h8.trans_le (min_le_left _ _)⟩
          (lt_min (by linarith [h8.trans_le (min_le_right S₂ s)]) ((h8.trans_le (min_le_right _ _)).trans hs1.2)) (min_le_right _ _) isOpen_ball (convex_ball _ _) h1
          (fun q hq => h3 q (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> [linarith [hq.1]; linarith [hq.2.trans_le (min_le_left (s + ε) 1)]]))
        exact ⟨hs1, _, _, _, _, _, _, ⟨(h8.trans_le (min_le_right _ _)).le, lt_min (by linarith) hs1.2⟩, h9⟩
    obtain ⟨_, T, S₂, U₂, Φ₂, L₂, W₂, h5, h6⟩ := hsA
    have hst' : s < t := lt_of_le_of_ne hst fun h => hcon (h ▸ ⟨hs1, T, S₂, U₂, Φ₂, L₂, W₂, h5, h6⟩)
    obtain ⟨q, h7, h8⟩ := exists_between (lt_min h5.2 hst')
    have hq : q ∈ B := ⟨⟨⟨hs0.trans h7.le, (h8.trans_le (min_le_right _ _)).trans ht.2⟩, T, S₂, U₂, Φ₂, L₂, W₂, ⟨h5.1.trans h7.le, h8.trans_le (min_le_left _ _)⟩, h6⟩, (h8.trans_le (min_le_right _ _)).le⟩
    exact absurd (le_csSup hBb hq) (not_le.2 h7)
  obtain ⟨_, T, S₂, U₂, Φ₂, L₂, W₂, h5, h6⟩ := hAll (max τ 0) ⟨le_max_right _ _, max_lt hτ zero_lt_one⟩
  obtain ⟨T', h7, h8⟩ := exists_between h5.2
  obtain ⟨Φ₃, L₃, W₃, h9⟩ := h6.step hm hcont hdiff (T' := T') (S' := 1) (U' := V) ⟨h5.1.trans_lt h7, h8⟩ (h8.trans_le h6.S1) le_rfl hV hVc hVr
    (fun q hq => hVin q ⟨((le_max_left _ _).trans h7.le).trans hq.1, hq.2⟩)
  exact ⟨T', Φ₃, L₃, W₃, (le_max_left _ _).trans h7.le, h9⟩

/-- A convex open set of regular points around the last stretch of a straight ray. -/
theorem ray_convex {x v : CV n} {δ : ℝ} (hδ : 0 < δ) (h : ∀ s ∈ Ioc 0 δ, x + (s : ℂ) • v ∈ RegA n) :
    ∃ V : Set (CV n), IsOpen V ∧ Convex ℝ V ∧ V ⊆ RegA n ∧ ∃ ε > 0, ε ≤ δ ∧ ∀ s ∈ Ioc 0 ε, x + (s : ℂ) • v ∈ V := by
  classical
  have one : ∀ g : CV n →L[ℂ] ℂ, (∀ s ∈ Ioc 0 δ, g (x + (s : ℂ) • v) ≠ 0) → ∃ a : ℂ, ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioc 0 ε, 0 < (a * g (x + (s : ℂ) • v)).re := by
    intro g hg
    have hgs : ∀ s : ℝ, g (x + (s : ℂ) • v) = g x + s * g v := fun s => by simp
    by_cases h0 : g x = 0
    · have hv0 : g v ≠ 0 := fun h1 => hg δ ⟨hδ, le_refl _⟩ (by rw [hgs, h0, h1]; ring)
      refine ⟨(g v)⁻¹, 1, one_pos, fun s hs => ?_⟩
      rw [hgs, h0, zero_add, mul_comm (s : ℂ), ← mul_assoc, inv_mul_cancel₀ hv0, one_mul]; simpa using hs.1
    · have hc : ContinuousAt (fun s : ℝ => ((g x)⁻¹ * g (x + (s : ℂ) • v)).re) 0 := by
        simp only [hgs]; fun_prop
      have h1 : ∀ᶠ s : ℝ in 𝓝 0, 0 < ((g x)⁻¹ * g (x + (s : ℂ) • v)).re := hc.eventually (lt_mem_nhds (by simp [hgs, inv_mul_cancel₀ h0]))
      obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
      exact ⟨(g x)⁻¹, ε / 2, by positivity, fun s hs => h2 s (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2])⟩
  choose! a e h1 h2 using fun i : Ro n => one (ro i) (fun s hs => ro_ne (h s hs) i)
  obtain ⟨ε, hε, h3⟩ := small_ex h1
  refine ⟨{z | ∀ i, 0 < (a i * ro i z).re}, ?_, ?_, ?_, min ε δ, lt_min hε hδ, min_le_right _ _, fun s hs i => h2 i s ⟨hs.1, hs.2.trans ((min_le_left _ _).trans (h3 i))⟩⟩
  · rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  · intro z hz w hw p q hp hq hpq i
    have : (a i * ro i (p • z + q • w)).re = p * (a i * ro i z).re + q * (a i * ro i w).re := by
      have e : ro i (p • z + q • w) = (p : ℂ) * ro i z + (q : ℂ) * ro i w := by
        rw [map_add, show p • z = (p : ℂ) • z by funext k; simp, show q • w = (q : ℂ) • w by funext k; simp, map_smul, map_smul]; rfl
      rw [e, mul_add, Complex.add_re, mul_left_comm, mul_left_comm (a i), Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [this]
    rcases hp.eq_or_lt with h4 | h4
    · subst h4
      have : q = 1 := by linarith
      subst this; simpa using hw i
    · have := mul_pos h4 (hz i); have := mul_nonneg hq (hw i).le; linarith
  · intro z hz j k hjk
    have h4 := hz ⟨(k, j), Ne.symm hjk⟩
    rw [ro_apply] at h4
    intro h6
    have h7 : z k - z j = 0 := h6
    simp [h7] at h4

end ANPOS

end partA4

section partA5

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Metric Set Filter Topology

namespace ANPOS

open DNPOS

variable {n : ℕ}

/-- the scalar number `κ = m n / 2 + 1` -/
noncomputable def kpA (n m : ℕ) : ℂ := m * n / 2 + 1

theorem ka_self (m : ℕ) {z : Fin n → ℂ} {p : ℂ} (h : ∀ k, p - z k ≠ 0) : ka m z z p + 1 + p * La m z p = kpA n m := by
  have h1 : ka m z z p + p * La m z p = m * n / 2 := by
    unfold ka va La
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)), z k * (-(m / 2) / (p - z k)) + p * ((m / 2) / (p - z k)) = (m / 2 : ℂ) := by
      intro k _
      have := h k
      field_simp
      ring
    rw [Finset.sum_congr rfl h2]; simp; ring
  unfold kpA; linear_combination h1

/-- Scalar form of a height: the functional is `e z + y` with a small `y`. -/
structure HSA (m : ℕ) (e : ℂ) (z y : Fin n → ℂ) (h : ℂ → ℝ) : Prop where
  cont : ∀ p, ContinuousAt h p
  nonneg : ∀ p, 0 ≤ h p
  zero : ∀ p k, p = z k → h p = 0
  loc : ∀ p, (∀ k, p ≠ z k) → Loc (fun p => phA m z p * (e * kpA n m + ka m z y p) ^ 2) h p

theorem HVA.scalar {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) {z l : Fin n → ℂ} (hz : SpA R z) (hl : l ≠ 0) (H : HVA m z l) (e : ℂ) :
    ∃ h, HSA m e z (fun k => l k - e * z k) h := by
  classical
  obtain ⟨h, H⟩ := H
  let K : Set ℂ := {p | ∀ k, p ≠ z k}
  have hK : IsOpen K := by
    have : K = ⋂ k, {p | p ≠ z k} := by ext; simp [K]
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_ne
  obtain ⟨h', h1, h2, h3⟩ := corr hm hR hz hl H hK (fun p hp => hp) (Q := fun p => e * p) (ρ := fun _ => 1) (κ := fun p => e * kpA n m + ka m z (fun k => l k - e * z k) p) (by
    intro p hp
    have h4 := ka_self m (z := z) (p := p) (fun k => sub_ne_zero.2 (hp k))
    have h5 : ka m z (fun k => l k - e * z k) p = ka m z l p - e * ka m z z p := by
      have := ka_add m z l z 1 (-e) p
      rw [one_mul, one_smul, neg_mul, ← sub_eq_add_neg] at this
      rw [← this]; congr 1; funext k; simp [sub_eq_add_neg]
    refine ((hasDerivAt_id p).const_mul e).congr_deriv ?_
    rw [h5]; linear_combination e * h4)
  let h'' : ℂ → ℝ := fun p => if p ∈ K then h' p else 0
  have hbd : ∀ p, h'' p ≤ h p + ‖e‖ * ‖p‖ * Real.sqrt ‖phA m z p‖ := by
    intro p
    by_cases hp : p ∈ K
    · simp only [h'', ite_eq_left hp]
      obtain ⟨w, g, h4, h5⟩ := h3 p hp
      rw [h5.self_of_nhds, h4.ev.self_of_nhds.1]
      have h6 : ‖g p‖ = Real.sqrt ‖phA m z p‖ := by
        rw [← h4.ev.self_of_nhds.2.2, norm_pow, Real.sqrt_sq (norm_nonneg _)]
      rw [Complex.add_im]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, h6]; ring
    · simp only [h'', ite_eq_right hp]
      have := H.nonneg p; positivity
  have hnn : ∀ p, 0 ≤ h'' p := fun p => by simp only [h'']; split_ifs; exacts [h1 p, le_refl _]
  have hz0 : ∀ p k, p = z k → h'' p = 0 := fun p k hk => by simp only [h'']; rw [ite_eq_right]; exact fun h => h k hk
  have hloc : ∀ p, (∀ k, p ≠ z k) → Loc (fun p => phA m z p * (e * kpA n m + ka m z (fun k => l k - e * z k) p) ^ 2) h'' p := fun p h0 =>
    (h2 p h0).congr (Eventually.of_forall fun q => by simp) (by filter_upwards [hK.mem_nhds (h0 : p ∈ K)] with q hq; simp only [h'', ite_eq_left hq])
  refine ⟨h'', fun p => ?_, hnn, hz0, hloc⟩
  by_cases h0 : ∀ k, p ≠ z k
  · exact (hloc p h0).cont
  · push Not at h0
    obtain ⟨k, hk⟩ := h0
    unfold ContinuousAt
    rw [hz0 p k hk]
    refine squeeze_zero hnn hbd ?_
    have h4 : phA m z p = 0 := by
      unfold phA; rw [Finset.prod_eq_zero (Finset.mem_univ k)]
      rw [hk, sub_self, zero_pow (by omega)]
    have h5 := (H.cont p).tendsto.add (((continuous_const.mul continuous_norm).tendsto p : Tendsto (fun p : ℂ => ‖e‖ * ‖p‖) (𝓝 p) _).mul
      ((phi_an (m := m) (z := z) (p := p)).continuousAt.norm.sqrt).tendsto)
    rw [H.zero p k hk, h4] at h5
    simpa using h5

/-- the bound of the slope -/
theorem slope_star {m : ℕ} {e : ℂ} {z y : Fin n → ℂ} {q : ℂ} {σ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hD : 0 ≤ D) (h1 : ‖phA m z q‖ ≤ D * σ)
    (h2 : ∀ k, 1 / ‖q - z k‖ ≤ D / σ) (h3 : ∀ k, ‖y k‖ ≤ D) :
    ‖phA m z q * (e * kpA n m + ka m z y q) ^ 2‖ ≤ (Real.sqrt D * (‖e * kpA n m‖ + n * m * D ^ 2)) ^ 2 / σ := by
  have h4 : ‖ka m z y q‖ ≤ n * m * D ^ 2 / σ := by
    unfold ka va
    refine (norm_sum_le _ _).trans ?_
    have h5 : ∀ k ∈ (Finset.univ : Finset (Fin n)), ‖y k * (-(m / 2) / (q - z k))‖ ≤ m * D ^ 2 / σ := by
      intro k _
      have e1 : ‖(m / 2 : ℂ)‖ = m / 2 := by simp
      rw [norm_mul, norm_div, norm_neg, e1, div_eq_mul_one_div]
      calc _ ≤ D * (m / 2 * (D / σ)) := mul_le_mul (h3 k) (mul_le_mul_of_nonneg_left (h2 k) (by positivity)) (by positivity) hD
        _ = (m * D ^ 2 / σ) / 2 := by ring
        _ ≤ _ := half_le_self (by positivity)
    refine (Finset.sum_le_sum h5).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h5 : ‖e * kpA n m + ka m z y q‖ ≤ (‖e * kpA n m‖ + n * m * D ^ 2) / σ := by
    refine (norm_add_le _ _).trans ?_
    rw [add_div]
    refine add_le_add ?_ h4
    rw [le_div_iff₀ hσ]
    nlinarith [norm_nonneg (e * kpA n m)]
  rw [norm_mul, norm_pow, mul_pow, Real.sq_sqrt hD]
  calc _ ≤ D * σ * ((‖e * kpA n m‖ + n * m * D ^ 2) / σ) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- The bounds along the extremal ray at the point `ζ`. -/
def ExtA (m : ℕ) (z : ℝ → Fin n → ℂ) (ζ : ℂ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ b ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧ ∃ D ≥ (0 : ℝ), ∀ᶠ s : ℝ in 𝓝[>] 0, (∃ k, ζ + (s * b : ℝ) * u = z s k) ∧
    ∀ t : ℝ, s * b < t → t ≤ ρ → (∀ k, ζ + t * u ≠ z s k) ∧ ‖phA m (z s) (ζ + t * u)‖ ≤ D * (t - s * b) ∧
      ∀ k, 1 / ‖ζ + t * u - z s k‖ ≤ D / (t - s * b)

theorem ray_lim (x v : Fin n → ℂ) : Tendsto (fun (s : ℝ) k => x k + (s : ℂ) * v k) (𝓝[>] 0) (𝓝 x) := by
  have : Continuous fun (s : ℝ) k => x k + (s : ℂ) * v k := by fun_prop
  have h4 := this.tendsto 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
  exact h4.mono_left nhdsWithin_le_nhds

theorem extA_ne {m : ℕ} (hm : 1 ≤ m) (x v : Fin n → ℂ) {ζ : ℂ} (hx : ∃ k, ζ = x k) : ExtA m (fun s k => x k + (s : ℂ) * v k) ζ := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun k => ζ = x k
  have hI : I.Nonempty := by obtain ⟨k, hk⟩ := hx; exact ⟨k, by simp [I, hk]⟩
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image (fun k => ‖v k‖) hI
  have hiI : ζ = x i := by simpa [I] using hi
  obtain ⟨u, hu, hbu⟩ := dir_of (v i)
  set b := ‖v i‖ with hb
  obtain ⟨ε, hε, hεk⟩ := small_ex (f := fun k => if ζ = x k then 1 else ‖ζ - x k‖) (fun k => by
    split_ifs with h; exacts [one_pos, norm_pos_iff.2 (sub_ne_zero.2 h)])
  set M : ℝ := ‖ζ‖ + ‖x‖ + 2 with hM
  have hM1 : 1 ≤ M := by have := norm_nonneg ζ; have := norm_nonneg x; linarith
  set ρ := min 1 (ε / 4) with hρ
  have hρ0 : 0 < ρ := by positivity
  have r1 : ρ ≤ 1 := min_le_left _ _
  have r2 : ρ ≤ ε / 4 := min_le_right _ _
  have hlim := ray_lim x v
  rw [tendsto_pi_nhds] at hlim
  have hclose : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, ‖x k + (s : ℂ) * v k - x k‖ < ρ := eventually_all.2 fun k => by
    have := (hlim k).eventually (ball_mem_nhds _ hρ0)
    exact this.mono fun s hs => by rw [← dist_eq_norm]; exact hs
  refine ⟨u, hu, b, norm_nonneg _, ρ, hρ0, r1, M ^ (m * n) + 1 + 2 / ε, by positivity, ?_⟩
  filter_upwards [hclose, self_mem_nhdsWithin] with s h2 h4
  have hs0 : (0 : ℝ) < s := h4
  have hsb0 : 0 ≤ s * b := by positivity
  have hzi : ζ + ((s * b : ℝ) : ℂ) * u = x i + s * v i := by
    rw [← hiI]; push_cast; rw [mul_assoc]; conv_rhs => rw [hbu]
  refine ⟨⟨i, hzi⟩, fun t ht1 ht2 => ?_⟩
  have ht0 : 0 ≤ t := hsb0.trans ht1.le
  set σ := t - s * b with hσ
  have hσ0 : 0 < σ := sub_pos.2 ht1
  have hσ1 : σ ≤ 1 := by linarith
  have hq : ‖(t : ℂ) * u‖ = t := by rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
  have mem : ∀ k, ζ = x k → σ ≤ ‖ζ + t * u - (x k + s * v k)‖ := fun k hk => by
    have e3 : ζ + t * u - (x k + s * v k) = t * u - s * v k := by rw [← hk]; ring
    rw [e3]
    have e5 : ‖(s : ℂ) * v k‖ ≤ s * b := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact mul_le_mul_of_nonneg_left (hmax k (by simp [I, hk])) hs0.le
    have := norm_sub_norm_le ((t : ℂ) * u) ((s : ℂ) * v k)
    rw [hq] at this; linarith
  have non : ∀ k, ζ ≠ x k → ε / 2 ≤ ‖ζ + t * u - (x k + s * v k)‖ := fun k hk => by
    have h5 := hεk k; rw [ite_eq_right hk] at h5
    have h6 := h2 k; rw [add_sub_cancel_left] at h6
    have h7 := norm_sub_norm_le (ζ - x k) (-(t * u - s * v k))
    rw [show ζ - x k - -(t * u - s * v k) = ζ + t * u - (x k + s * v k) by ring, norm_neg] at h7
    have h8 := norm_sub_le ((t : ℂ) * u) (s * v k)
    rw [hq] at h8; linarith
  have low : ∀ k, 0 < ‖ζ + t * u - (x k + s * v k)‖ := fun k => by
    by_cases hk : ζ = x k
    · exact hσ0.trans_le (mem k hk)
    · exact lt_of_lt_of_le (by positivity) (non k hk)
  refine ⟨fun k => sub_ne_zero.1 (norm_pos_iff.1 (low k)), ?_, fun k => ?_⟩
  · have hAi : ‖ζ + t * u - (x i + s * v i)‖ ≤ M * σ := by
      have e2 : ζ + t * u - (x i + s * v i) = (σ : ℂ) * u := by rw [← hzi, hσ]; push_cast; ring
      rw [e2, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      exact le_mul_of_one_le_left hσ0.le hM1
    have up : ∀ k, ‖ζ + t * u - (x k + s * v k)‖ ≤ M := fun k => by
      have h6 := h2 k; rw [add_sub_cancel_left] at h6
      have h7 := norm_sub_le (ζ + t * u) (x k + s * v k)
      have h8 := norm_add_le ζ (t * u); have h9 := norm_add_le (x k) (s * v k)
      have h10 := norm_le_pi_norm x k
      rw [hq] at h8; linarith
    have h5 := prod_two hm hM1 hσ0.le hσ1 (A := fun k => ‖ζ + t * u - (x k + s * v k)‖) (fun k => norm_nonneg _) up hAi
    unfold phA; rw [norm_prod]; simp only [norm_pow]
    refine h5.trans ?_
    have : 0 ≤ 2 / ε := by positivity
    gcongr; linarith
  · by_cases hk : ζ = x k
    · refine (one_div_le_one_div_of_le hσ0 (mem k hk)).trans ?_
      gcongr
      have : 0 ≤ M ^ (m * n) + 2 / ε := by positivity
      linarith
    · refine (one_div_le_one_div_of_le (by positivity) (non k hk)).trans ?_
      rw [one_div_div, le_div_iff₀ hσ0]
      have h5 : 0 ≤ M ^ (m * n) + 1 := by positivity
      have h6 : 0 < 2 / ε := by positivity
      nlinarith

/-- The family of the scalar forms is continuous and holomorphic in `p`. -/
theorem famA_cont (m : ℕ) (e₀ : ℂ) {x y : Fin n → ℂ} {p : ℂ} (h : ∀ k, p ≠ x k) :
    ContinuousAt (fun w : ((Fin n → ℂ) × (Fin n → ℂ)) × ℂ => phA m w.1.1 w.2 * (e₀ + ka m w.1.1 w.1.2 w.2) ^ 2) ((x, y), p) ∧
      DifferentiableAt ℂ (fun p => phA m x p * (e₀ + ka m x y p) ^ 2) p := by
  constructor
  · unfold phA ka va
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.pow (continuousAt_const.add ?_) 2)
    refine tendsto_finsetSum _ fun k _ => ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 (h k)))
  · exact (phi_an.mul ((analyticAt_const.add (ka_an h)).pow 2)).differentiableAt

/-- `φ_x` near a special point `a`. -/
theorem phA_near {m : ℕ} (hm : 1 ≤ m) {x : Fin n → ℂ} {a : ℂ} (ha : ∃ k, a = x k) : ∃ (N : ℕ) (A : ℂ → ℂ) (r : ℝ), N ≠ 0 ∧ 0 < r ∧ DifferentiableOn ℂ A (ball a (r ^ 2)) ∧
    (∀ p ∈ ball a (r ^ 2), A p ≠ 0) ∧ (∀ p, phA m x p = (p - a) ^ N * A p) ∧ (∀ p ∈ ball a (r ^ 2), p ≠ a → (∀ k, p ≠ x k)) := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun k => a = x k
  have hmem : ∀ k, k ∈ I ↔ a = x k := fun k => by simp [I]
  have hev : ∀ᶠ p in 𝓝 a, ∀ k ∈ Iᶜ, p - x k ≠ 0 := by
    refine (Finset.eventually_all _).2 fun k hk => ?_
    have h1 : a - x k ≠ 0 := sub_ne_zero.2 fun h => (Finset.mem_compl.1 hk) ((hmem k).2 h)
    exact (by fun_prop : ContinuousAt (fun p : ℂ => p - x k) a).eventually_ne h1
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hr : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hc1 : I.card ≠ 0 := by obtain ⟨k, hk⟩ := ha; exact Finset.card_ne_zero_of_mem ((hmem k).2 hk)
  refine ⟨m * I.card, fun p => ∏ k ∈ Iᶜ, (p - x k) ^ m, Real.sqrt ε, mul_ne_zero (by omega) hc1, Real.sqrt_pos.2 hε, by fun_prop, ?_, fun p => ?_, ?_⟩
  · rw [hr]; exact fun p hp => Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (h1 p hp k hk)
  · unfold phA
    rw [← Finset.prod_mul_prod_compl I]
    congr 1
    rw [Finset.prod_congr rfl fun k hk => by rw [← (hmem k).1 hk], Finset.prod_const, ← pow_mul]
  · rw [hr]; intro p hp hpa k hk
    by_cases hkI : k ∈ I
    · exact hpa (by rw [hk, ← (hmem k).1 hkI])
    · exact h1 p hp k (Finset.mem_compl.2 hkI) (sub_eq_zero.2 hk)

set_option maxHeartbeats 1600000 in
/-- **The limit of the heights at the end point of the path.** -/
theorem endA_height (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) {e : ℂ} (he : e * kpA n m ≠ 0) {x v : Fin n → ℂ} {y : ℝ → Fin n → ℂ}
    (hy : Tendsto y (𝓝[>] 0) (𝓝 0)) {h : ℝ → ℂ → ℝ} (hh : ∀ᶠ s : ℝ in 𝓝[>] 0, HSA m e (fun k => x k + (s : ℂ) * v k) (y s) (h s)) :
    HasA m (e * kpA n m) x := by
  classical
  let z : ℝ → Fin n → ℂ := fun s k => x k + (s : ℂ) * v k
  set e₀ := e * kpA n m with he₀
  let Z : Set ℂ := {p | ∃ k, p = x k}
  have hZf : Z.Finite := by
    have : Z ⊆ Set.range x := by rintro p ⟨k, hk⟩; exact ⟨k, hk.symm⟩
    exact (Set.finite_range x).subset this
  let V : Set ℂ := Zᶜ
  have hVo : IsOpen V := hZf.isClosed.isOpen_compl
  have hVc : IsPreconnected V := (hZf.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hV : ∀ p, p ∈ V ↔ ∀ k, p ≠ x k := fun p => by
    simp only [V, Z, mem_compl_iff, mem_ofPred_eq, not_exists, ne_eq]
  let 𝒰 : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] 0)
  have hU : (𝒰 : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  let f : (Fin n → ℂ) × (Fin n → ℂ) → ℂ → ℂ := fun w p => phA m w.1 p * (e₀ + ka m w.1 w.2 p) ^ 2
  have hlim : Tendsto (fun s => (z s, y s)) 𝒰 (𝓝 (x, (0 : Fin n → ℂ))) := ((ray_lim x v).prodMk_nhds hy).mono_left hU
  let F : ℂ → ℂ := fun p => phA m x p * e₀ ^ 2
  have hf0 : ∀ p, f (x, 0) p = F p := fun p => by simp [f, F, ka]
  have hfne : ∀ p ∈ V, F p ≠ 0 := fun p hp => mul_ne_zero (phi_ne ((hV p).1 hp)) (pow_ne_zero 2 he)
  have hh' : ∀ᶠ s in (𝒰 : Filter ℝ), HSA m e (z s) (y s) (h s) := hU hh
  have step : ∀ p₀ ∈ V, ∃ ρ > 0, ball p₀ ρ ⊆ V ∧ ∀ q ∈ ball p₀ ρ, (∃ M, ∀ᶠ s in (𝒰 : Filter ℝ), |h s q| ≤ M) →
      ∃ (W : ℂ → ℂ) (c : ℝ), DifferentiableOn ℂ W (ball p₀ ρ) ∧ (∀ p ∈ ball p₀ ρ, deriv W p ^ 2 = f (x, 0) p) ∧
        ∀ p ∈ ball p₀ ρ, Tendsto (fun s => h s p) 𝒰 (𝓝 |(W p).im + c|) := by
    intro p₀ hp₀
    have h1 : ∀ᶠ w : ((Fin n → ℂ) × (Fin n → ℂ)) × ℂ in 𝓝 ((x, 0), p₀), ∀ k, w.2 ≠ w.1.1 k := by
      refine eventually_all.2 fun k => ?_
      have h2 : ContinuousAt (fun w : ((Fin n → ℂ) × (Fin n → ℂ)) × ℂ => w.2 - w.1.1 k) ((x, 0), p₀) := by fun_prop
      exact (h2.eventually_ne (sub_ne_zero.2 ((hV p₀).1 hp₀ k))).mono fun w hw => sub_ne_zero.1 hw
    obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine limit_step (f := f) (x := (x, (0 : Fin n → ℂ))) (h1.mono fun w hw => ?_) (by rw [hf0]; exact hfne p₀ hp₀) 𝒰 (g := fun s => (z s, y s)) hlim (h := h) (Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial)
      (N := ball p₀ ρ ∩ V) (inter_mem (ball_mem_nhds _ hρ) (hVo.mem_nhds hp₀)) ?_ |> fun ⟨ρ', h3, h4, h5⟩ => ⟨ρ', h3, h4.trans inter_subset_right, h5⟩
    · obtain ⟨⟨a, b⟩, p⟩ := w
      exact famA_cont m e₀ hw
    · filter_upwards [hh', hlim.eventually (ball_mem_nhds _ hρ)] with s h3 h4 p hp _
      exact h3.loc p (h2 ((z s, y s), p) (by rw [← ball_prod_same]; exact ⟨h4, hp.1⟩))
  let Bd : ℂ → Prop := fun p => ∃ M, ∀ᶠ s in (𝒰 : Filter ℝ), |h s p| ≤ M
  have hBstep : ∀ p₀ ∈ V, ∃ ρ > 0, ball p₀ ρ ⊆ V ∧ ∀ q ∈ ball p₀ ρ, Bd q → ∀ p ∈ ball p₀ ρ, Bd p := by
    intro p₀ hp₀
    obtain ⟨ρ, hρ, h1, h2⟩ := step p₀ hp₀
    refine ⟨ρ, hρ, h1, fun q hq hB p hp => ?_⟩
    obtain ⟨W, c, _, _, h3⟩ := h2 q hq hB
    exact ⟨_, ((h3 p hp).abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun s hs => hs.le⟩
  have hext : ∀ a, (∃ k, a = x k) → ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ C ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ t ∈ Ioc 0 ρ, ∀ᶠ s in (𝒰 : Filter ℝ), h s (a + t * u) ≤ C * Real.sqrt t := by
    intro a ha
    obtain ⟨u, hu, b, hb, ρ, hρ, hρ1, D, hD, h1⟩ := extA_ne hm x v ha
    set D' := D + 1 with hD'
    set C := Real.sqrt D' * (‖e₀‖ + n * m * D' ^ 2) with hC
    have hC0 : 0 ≤ C := by positivity
    refine ⟨u, hu, 2 * C, by positivity, ρ, hρ, fun t ht => ?_⟩
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s * b < t := by
      have h3 : Tendsto (fun s : ℝ => s * b) (𝓝[>] 0) (𝓝 0) := by
        have := (continuous_mul_const b).tendsto 0
        rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
      exact h3.eventually (gt_mem_nhds ht.1)
    have hy1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ k, ‖y s k‖ ≤ D' := by
      rw [tendsto_pi_nhds] at hy
      refine eventually_all.2 fun k => ((hy k).norm.eventually (gt_mem_nhds (?_ : ‖(0 : Fin n → ℂ) k‖ < D'))).mono fun s hs => hs.le
      simp only [Pi.zero_apply, norm_zero]; positivity
    filter_upwards [hU h1, hh', hU h2, hU hy1, hU self_mem_nhdsWithin] with s h3 h4 h5 h6 h7
    obtain ⟨⟨k, hk⟩, h9⟩ := h3
    have hs0 : 0 ≤ s * b := mul_nonneg (le_of_lt h7) hb
    have h10 := ray_est (f := fun p => phA m (z s) p * (e * kpA n m + ka m (z s) (y s) p) ^ 2) (h := h s) (ζ := a) hu h5 hC0 (fun r hr => h4.cont _) (h4.zero _ k hk) (fun r hr => ?_) (fun r hr => ?_)
    · refine h10.trans ?_
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
    · exact h4.loc _ (h9 r hr.1 (hr.2.trans ht.2)).1
    · obtain ⟨_, g3, g4⟩ := h9 r hr.1 (hr.2.trans ht.2)
      have hσ : 0 < r - s * b := sub_pos.2 hr.1
      refine slope_star hσ (by linarith [hr.2, ht.2]) (by positivity) (g3.trans (by gcongr; linarith)) (fun k => (g4 k).trans (by gcongr; linarith)) h6
  have hB1 : ∃ p ∈ V, Bd p := by
    let k : Fin n := ⟨0, hn⟩
    obtain ⟨u, hu, C, hC, ρ, hρ, h1⟩ := hext (x k) ⟨k, rfl⟩
    obtain ⟨N, A, r, _, hr, _, _, _, h2⟩ := phA_near hm (x := x) (a := x k) ⟨k, rfl⟩
    set t := min ρ (r ^ 2 / 2) with ht
    have ht0 : 0 < t := by positivity
    have hn : ‖x k + (t : ℂ) * u - x k‖ = t := by rw [add_sub_cancel_left, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have h3 := h2 (x k + t * u) (by rw [mem_ball, dist_eq_norm, hn]; exact (min_le_right _ _).trans_lt (by linarith [pow_pos hr 2]))
      (fun h => by rw [h, sub_self, norm_zero] at hn; exact ht0.ne hn)
    refine ⟨_, (hV _).2 h3, C * Real.sqrt t, ?_⟩
    filter_upwards [h1 t ⟨ht0, min_le_left _ _⟩, hh'] with s h5 h6
    rw [abs_of_nonneg (h6.nonneg _)]; exact h5
  have hBall : ∀ p ∈ V, Bd p := by
    obtain ⟨p₁, hp₁, hB⟩ := hB1
    have h1 : V ⊆ {p | ∃ ρ > 0, ball p ρ ⊆ V ∧ ∀ q ∈ ball p ρ, Bd q} := by
      refine hVc.subset_of_closure_inter_subset ?_ ⟨p₁, hp₁, ?_⟩ ?_
      · rw [Metric.isOpen_iff]
        rintro p ⟨ρ, hρ, h2, h3⟩
        refine ⟨ρ / 2, by positivity, fun q hq => ⟨ρ / 2, by positivity, ?_, ?_⟩⟩
        all_goals
          have h4 : ball q (ρ / 2) ⊆ ball p ρ := ball_subset_ball' (by rw [mem_ball] at hq; linarith)
        · exact h4.trans h2
        · exact fun r hr => h3 r (h4 hr)
      · obtain ⟨ρ, hρ, h2, h3⟩ := hBstep p₁ hp₁
        exact ⟨ρ, hρ, h2, h3 p₁ (mem_ball_self hρ) hB⟩
      · rintro p ⟨h2, h3⟩
        obtain ⟨ρ, hρ, h4, h5⟩ := hBstep p h3
        obtain ⟨q, hq, ρ', hρ', _, h6⟩ := (Metric.mem_closure_iff.1 h2 ρ hρ) |> fun ⟨q, h7, h8⟩ => (⟨q, by rw [mem_ball, dist_comm]; exact h8, h7⟩ : ∃ q ∈ ball p ρ, _)
        exact ⟨ρ, hρ, h4, h5 q hq (h6 q (mem_ball_self hρ'))⟩
    intro p hp
    obtain ⟨ρ, hρ, _, h2⟩ := h1 hp
    exact h2 p (mem_ball_self hρ)
  let HL : ℂ → ℝ := fun p => limUnder (𝒰 : Filter ℝ) fun s => h s p
  have hstep2 : ∀ p₀ ∈ V, Loc F HL p₀ ∧ Tendsto (fun s => h s p₀) 𝒰 (𝓝 (HL p₀)) := by
    intro p₀ hp₀
    obtain ⟨ρ, hρ, h1, h2⟩ := step p₀ hp₀
    obtain ⟨W, c, h3, h4, h5⟩ := h2 p₀ (mem_ball_self hρ) (hBall p₀ hp₀)
    have h6 : ∀ p ∈ ball p₀ ρ, HL p = |(W p).im + c| := fun p hp => (h5 p hp).limUnder_eq
    refine ⟨⟨fun q => W q + c * Complex.I, (h3.analyticAt (ball_mem_nhds p₀ hρ)).add analyticAt_const, ?_⟩, by rw [h6 p₀ (mem_ball_self hρ)]; exact h5 p₀ (mem_ball_self hρ)⟩
    filter_upwards [ball_mem_nhds p₀ hρ] with q hq
    refine ⟨by rw [h6 q hq]; simp, ?_⟩
    rw [deriv_add_const, h4 q hq, hf0]
  have hHL0 : ∀ p ∈ V, 0 ≤ HL p := fun p hp => ge_of_tendsto (hstep2 p hp).2 (hh'.mono fun s hs => hs.nonneg p)
  have hray : ∀ a, (∃ k, a = x k) → ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ C ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ t ∈ Ioc 0 ρ, a + t * u ∈ V → HL (a + t * u) ≤ C * Real.sqrt t := by
    intro a ha
    obtain ⟨u, hu, C, hC, ρ, hρ, h1⟩ := hext a ha
    exact ⟨u, hu, C, hC, ρ, hρ, fun t ht hV' => le_of_tendsto (hstep2 _ hV').2 (h1 t ht)⟩
  have hsp : ∀ a, (∃ k, a = x k) → ∃ c ≥ (0 : ℝ), ContinuousAt (Function.update HL a c) a ∧ c = 0 := by
    intro a hak
    obtain ⟨N, A, r, hN0, hr, hA, hA0, h2, h2'⟩ := phA_near hm (x := x) hak
    have hr2 : 0 < r ^ 2 := by positivity
    have hinV : ∀ p ∈ ball a (r ^ 2), p ≠ a → p ∈ V := fun p hp hpa => (hV p).2 (h2' p hp hpa)
    have hFn : ∀ p, F p = (p - a) ^ N * (A p * e₀ ^ 2) := fun p => by simp only [F]; rw [h2]; ring
    have hlocp : ∀ p ∈ ball a (r ^ 2), p ≠ a → Loc F HL p := fun p hp hpa => (hstep2 p (hinV p hp hpa)).1
    have hFne : ∀ p ∈ ball a (r ^ 2), p ≠ a → F p ≠ 0 := fun p hp hpa => hfne p (hinV p hp hpa)
    have hAd : DifferentiableOn ℂ (fun p => A p * e₀ ^ 2) (ball a (r ^ 2)) := hA.mul_const _
    have hAn : ∀ p ∈ ball a (r ^ 2), A p * e₀ ^ 2 ≠ 0 := fun p hp => mul_ne_zero (hA0 p hp) (pow_ne_zero 2 he)
    rcases Nat.even_or_odd N with hN | hN
    · obtain ⟨q, hq⟩ := hN
      obtain ⟨B, hB, hB2⟩ := exists_sqrt_ball hAd hAn
      obtain ⟨W, hW0, hW⟩ := ((by fun_prop : DifferentiableOn ℂ (fun p : ℂ => (p - a) ^ q) (ball a (r ^ 2))).mul hB).isExactOn_ball.with_val_at a 0
      have hWd : DifferentiableOn ℂ W (ball a (r ^ 2)) := fun p hp => (hW p hp).differentiableAt.differentiableWithinAt
      have hW2 : ∀ p ∈ ball a (r ^ 2), deriv W p ^ 2 = F p := fun p hp => by
        rw [(hW p hp).deriv, hFn p, ← hB2 p hp, hq, Pi.mul_apply]; ring
      have hpre : IsPreconnected (ball a (r ^ 2) \ {a}) := by
        have h4 := (punctured_preconnected (r ^ 2)).image (fun p => p + a) (by fun_prop)
        have h5 : (fun p => p + a) '' (ball (0 : ℂ) (r ^ 2) \ {0}) = ball a (r ^ 2) \ {a} := by
          ext p; constructor
          · rintro ⟨q, ⟨h6, h7⟩, rfl⟩
            exact ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; simpa using h6, fun h8 => h7 (by simpa using h8)⟩
          · rintro ⟨h6, h7⟩
            exact ⟨p - a, ⟨by rw [mem_ball, dist_eq_norm] at h6; simpa using h6, fun h8 => h7 (sub_eq_zero.1 h8)⟩, by ring⟩
        rwa [h5] at h4
      have hmid : a + ((r ^ 2 / 2 : ℝ) : ℂ) ∈ ball a (r ^ 2) \ {a} := by
        refine ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith, fun h4 => ?_⟩
        have h5 : ((r ^ 2 / 2 : ℝ) : ℂ) = 0 := by simpa using h4
        have : r ^ 2 / 2 = 0 := by exact_mod_cast h5
        linarith
      obtain ⟨c, hc⟩ := height_const (f := F) (h := HL) (S := W) (isOpen_ball.sdiff isClosed_singleton) hpre ⟨_, hmid⟩ (fun p hp => hlocp p hp.1 hp.2)
        (hWd.mono sdiff_subset) (fun p hp => hW2 p hp.1) (fun p hp => hFne p hp.1 hp.2)
      have hWa : AnalyticAt ℂ W a := hWd.analyticAt (ball_mem_nhds _ hr2)
      have hupd : ∀ᶠ p in 𝓝 a, Function.update HL a |c| p = |(W p).im + c| := by
        filter_upwards [ball_mem_nhds a hr2] with p hp
        by_cases hpa : p = a
        · rw [hpa, Function.update_self, hW0]; simp
        · rw [Function.update_of_ne hpa]; exact hc p ⟨hp, hpa⟩
      have hct : ContinuousAt (Function.update HL a |c|) a :=
        (((Complex.continuous_im.continuousAt.comp hWa.continuousAt).add continuousAt_const).abs).congr (hupd.mono fun q hq => hq.symm)
      refine ⟨|c|, abs_nonneg _, hct, ?_⟩
      obtain ⟨u, hu, C, hC, ρ, hρ, h4⟩ := hray a hak
      have hγ : Tendsto (fun t : ℝ => a + (t : ℂ) * u) (𝓝[>] 0) (𝓝 a) := by
        have : Continuous fun t : ℝ => a + (t : ℂ) * u := by fun_prop
        have h5 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      have h5 := hct.tendsto.comp hγ
      rw [Function.update_self] at h5
      have h6 : Tendsto (fun t : ℝ => C * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun t : ℝ => C * Real.sqrt t := by fun_prop
        have h7 := this.tendsto 0
        simp only [Real.sqrt_zero, mul_zero] at h7
        exact h7.mono_left nhdsWithin_le_nhds
      refine le_antisymm (le_of_tendsto_of_tendsto h5 h6 ?_) (abs_nonneg _)
      filter_upwards [hγ.eventually (ball_mem_nhds a hr2), Ioc_mem_nhdsGT hρ] with t h7 h8
      have h9 : a + (t : ℂ) * u ≠ a := fun h => by
        have h10 : (t : ℂ) * u = 0 := by simpa using h
        rcases mul_eq_zero.1 h10 with h11 | h11
        · exact h8.1.ne' (by exact_mod_cast h11)
        · rw [h11, norm_zero] at hu; exact zero_ne_one hu
      show Function.update HL a |c| (a + t * u) ≤ _
      rw [Function.update_of_ne h9]
      exact h4 t h8 (hinV _ h7 h9)
    · obtain ⟨Ω, hΩ⟩ := exists_mod (F := F) (A := fun p => A p * e₀ ^ 2) (a := fun p => p - a) hr hAd hAn (by fun_prop) hN (fun p hp hpa => by
        rw [hFn p, div_self (sub_ne_zero.2 hpa)]; ring)
      have hfill := fill (ρ := 0) le_rfl hr hΩ (h := HL) (fun p h4 h5 => hlocp p (by rw [mem_ball, dist_eq_norm]; exact h5) (fun h6 => by rw [h6] at h4; simp at h4))
        (fun p h4 h5 h6 => hFne p (by rw [mem_ball, dist_eq_norm]; exact h5) (fun h7 => by rw [h7] at h4; simp at h4) h6.self_of_nhds)
      have hupd : ∀ᶠ p in 𝓝 a, hl a Ω p = Function.update HL a 0 p := by
        filter_upwards [ball_mem_nhds a hr2] with p hp
        by_cases hpa : p = a
        · rw [hpa, Function.update_self]; exact hl_zero hr hΩ
        · rw [Function.update_of_ne hpa]
          refine (hfill p ?_ (by rw [← dist_eq_norm]; exact hp)).symm
          rw [zero_pow two_ne_zero]; exact norm_pos_iff.2 (sub_ne_zero.2 hpa)
      exact ⟨0, le_refl _, (hl_cont hr hΩ).congr hupd, rfl⟩
  have hsp' : ∀ a, (∃ k, a = x k) → ContinuousAt (Function.update HL a 0) a := fun a ha => by
    obtain ⟨c, _, h1, h2⟩ := hsp a ha; rwa [h2] at h1
  let g : ℂ → ℝ := fun p => if ∃ k, p = x k then 0 else HL p
  have hgV : ∀ p ∈ V, ∀ᶠ q in 𝓝 p, g q = HL q := fun p hp => by
    filter_upwards [hVo.mem_nhds hp] with q hq
    simp only [g]; rw [ite_eq_right]; rintro ⟨k, hk⟩; exact (hV q).1 hq k hk
  have hgZ : ∀ a, (∃ k, a = x k) → ∀ᶠ q in 𝓝 a, Function.update HL a 0 q = g q := fun a ha => by
    obtain ⟨N, A, r, _, hr, _, _, _, h2⟩ := phA_near hm (x := x) ha
    filter_upwards [ball_mem_nhds a (by positivity : 0 < r ^ 2)] with q hq
    by_cases hqa : q = a
    · subst hqa; simp only [Function.update_self, g, ite_eq_left ha]
    · rw [Function.update_of_ne hqa]; simp only [g]; rw [ite_eq_right]
      rintro ⟨k, hk⟩; exact h2 q hq hqa k hk
  have hdomV : ∀ p, (¬ ∃ k, p = x k) → p ∈ V := fun p h1 => (hV p).2 fun k hk => h1 ⟨k, hk⟩
  have hFe : (fun t => e₀ ^ 2 * ∏ l, (t - x l) ^ m) = F := by funext t; simp only [F, phA]; ring
  unfold HasA
  rw [hFe]
  refine ⟨g, fun p _ => ?_, fun p _ => ?_, fun p _ h0 => ?_, fun p _ h0 => ?_⟩
  · by_cases h1 : ∃ k, p = x k
    · exact ((hsp' p h1).congr (hgZ p h1)).continuousWithinAt
    · have h2 := hdomV p h1
      exact ((hstep2 p h2).1.cont.congr ((hgV p h2).mono fun _ h => h.symm)).continuousWithinAt
  · by_cases h1 : ∃ k, p = x k
    · simp only [g, ite_eq_left h1]; exact le_refl _
    · simp only [g, ite_eq_right h1]; exact hHL0 p (hdomV p h1)
  · by_cases h1 : ∃ k, p = x k
    · simp only [g, ite_eq_left h1]
    · exact (hfne p (hdomV p h1) h0).elim
  · have h2 : p ∈ V := hdomV p fun ⟨k, hk⟩ => h0 (by
      simp only [F]; unfold phA; rw [Finset.prod_eq_zero (Finset.mem_univ k), zero_mul]; rw [hk, sub_self, zero_pow (by omega)])
    exact (hstep2 p h2).1.congr (Eventually.of_forall fun _ => rfl) (hgV p h2)

end ANPOS

end partA5

section partA6

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Metric Set Filter Topology ComplexConjugate

namespace ANPOS

open DNPOS

variable {n : ℕ}

/-- the root of `φ` that is explicit on the closed upper half plane -/
noncomputable def gA (m : ℕ) (z : Fin n → ℝ) (p : ℂ) : ℂ := (∏ k, (p - z k) ^ (1 / 2 : ℂ)) ^ m

theorem gA_sq (m : ℕ) (z : Fin n → ℝ) (p : ℂ) : gA m z p ^ 2 = phA m (Zc z) p := by
  unfold gA phA
  rw [← pow_mul, mul_comm m 2, pow_mul, ← Finset.prod_pow, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun k _ => by rw [half_sq]; rfl

theorem UH_regA {p : ℂ} (hp : p ∈ UH) (z : Fin n → ℝ) (k : Fin n) : p ≠ Zc z k := fun h => by
  have : 0 < p.im := hp
  rw [h] at this; simp [Zc] at this

theorem gA_diff (m : ℕ) (z : Fin n → ℝ) : DifferentiableOn ℂ (gA m z) UH := by
  intro p hp
  have h1 : ∀ k, DifferentiableAt ℂ (fun p : ℂ => (p - z k) ^ (1 / 2 : ℂ)) p := fun k => by
    have h3 := UH_slit hp (-(z k))
    rw [Complex.ofReal_neg, ← sub_eq_add_neg] at h3
    exact (by fun_prop : DifferentiableAt ℂ (fun p : ℂ => p - z k) p).cpow (differentiableAt_const _) h3
  exact ((DifferentiableAt.fun_finsetProd fun k _ => h1 k).pow m).differentiableWithinAt

theorem phA_conj (m : ℕ) (z : Fin n → ℝ) (p : ℂ) : phA m (Zc z) (conj p) = conj (phA m (Zc z) p) := by
  unfold phA; simp [Zc, map_prod]

theorem kA_conj (m : ℕ) (z l : Fin n → ℝ) (p : ℂ) : ka m (Zc z) (Zc l) (conj p) = conj (ka m (Zc z) (Zc l) p) := by
  unfold ka va; simp [Zc, map_sum, map_ofNat]

theorem ka_smul (m : ℕ) (z l : Fin n → ℂ) (c : ℂ) (p : ℂ) : ka m z (c • l) p = c * ka m z l p := by
  have := ka_add m z l 0 c 0 p
  simpa using this

/-- regular neighbourhood -/
theorem regA_nhd (z : Fin n → ℝ) {t : ℝ} (h : ∀ k, (t : ℂ) ≠ Zc z k) : ∃ ρ > 0, ∀ p ∈ ball (t : ℂ) ρ, ∀ k, p ≠ Zc z k := by
  have h1 : ∀ᶠ p : ℂ in 𝓝 (t : ℂ), ∀ k, p ≠ Zc z k := eventually_all.2 fun k => isOpen_ne.eventually_mem (h k)
  exact Metric.eventually_nhds_iff_ball.1 h1

/-- the type of the period data at a real point -/
structure PDA (m : ℕ) (z l : Fin n → ℝ) (θ : ℂ) (ς : ℝ) (U : ℂ → ℂ) : Prop where
  θs : θ ^ 2 = (ς : ℂ)
  ς1 : ς = 1 ∨ ς = -1
  dU : ∀ p ∈ UH, HasDerivAt U (θ * gA m z p * ka m (Zc z) (Zc l) p) p

theorem PDA.local {m : ℕ} {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PDA m z l θ ς U) {t : ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hreg : ∀ p ∈ ball (t : ℂ) ρ, ∀ k, p ≠ Zc z k) :
    ∃ W γ : ℂ → ℂ, DifferentiableOn ℂ W (ball (t : ℂ) ρ) ∧ ContinuousOn γ (ball (t : ℂ) ρ) ∧ (∀ p ∈ ball (t : ℂ) ρ, HasDerivAt W (γ p * ka m (Zc z) (Zc l) p) p ∧ γ p ^ 2 = ς * phA m (Zc z) p) ∧
      (∀ p ∈ ball (t : ℂ) ρ ∩ UH, W p = U p ∧ γ p = θ * gA m z p) ∧
      (0 < (ς * phA m (Zc z) t).re → (∀ p ∈ ball (t : ℂ) ρ, W (conj p) = conj (W p) + 2 * (W t).im * Complex.I) ∧ ∀ p ∈ ball (t : ℂ) ρ, γ (conj p) = conj (γ p)) ∧
      ((ς * phA m (Zc z) t).re < 0 → (∀ p ∈ ball (t : ℂ) ρ, W (conj p) = -conj (W p) + 2 * (W t).re) ∧ ∀ p ∈ ball (t : ℂ) ρ, γ (conj p) = -conj (γ p)) := by
  have hς0 : (ς : ℂ) ≠ 0 := by rcases H.ς1 with h | h <;> rw [h] <;> simp
  exact reg_ext (A := fun p => ς * phA m (Zc z) p) (a := ka m (Zc z) (Zc l)) (γ₀ := fun p => θ * gA m z p) hρ
    (fun p hp => (phi_an.differentiableAt.const_mul _).differentiableWithinAt)
    (fun p hp => mul_ne_zero hς0 (phi_ne (hreg p hp))) (fun p hp => (ka_an (hreg p hp)).differentiableAt.differentiableWithinAt)
    (fun q => by rw [phA_conj, map_mul, Complex.conj_ofReal]) (kA_conj m z l) (continuousOn_const.mul (gA_diff m z).continuousOn)
    (fun p _ => by rw [mul_pow, gA_sq, H.θs]) H.dU

/-- `ς φ` is positive or negative at a regular real point -/
theorem posA_or {m : ℕ} (z : Fin n → ℝ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {t : ℝ} (h : ∀ k, (t : ℂ) ≠ Zc z k) :
    0 < (ς * phA m (Zc z) t).re ∨ (ς * phA m (Zc z) t).re < 0 := by
  have h1 := phi_ne (m := m) h
  have h2 : phA m (Zc z) t = ((phA m (Zc z) t).re : ℂ) := by
    have := phA_conj m z t; rw [Complex.conj_ofReal] at this
    exact (Complex.conj_eq_iff_re.1 this.symm).symm
  have h3 : (phA m (Zc z) t).re ≠ 0 := fun h => h1 (by rw [h2, h]; simp)
  have h4 : (ς * phA m (Zc z) t).re = ς * (phA m (Zc z) t).re := by simp
  rw [h4]
  have : ς * (phA m (Zc z) t).re ≠ 0 := mul_ne_zero (by rcases hς with h | h <;> rw [h] <;> norm_num) h3
  exact (lt_or_gt_of_ne this).symm

/-- positive real points occur near each special point -/
theorem posA_near {m : ℕ} (hm : Odd m) {R : ℝ} (hR : 0 < R) {z : Fin n → ℝ} (hz : SpA R (Zc z)) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (k : Fin n) :
    ∃ᶠ t : ℝ in 𝓝[≠] (z k), 0 < (ς * phA m (Zc z) t).re := by
  classical
  set ζ := z k with hζ
  let A : ℝ → ℝ := fun t => ς * ∏ j ∈ Finset.univ.erase k, (t - z j) ^ m
  have hf : ∀ t : ℝ, (ς * phA m (Zc z) t).re = (t - ζ) ^ m * A t := by
    intro t
    have : (ς * phA m (Zc z) t) = (((t - ζ) ^ m * A t : ℝ) : ℂ) := by
      unfold phA; simp only [A, Zc]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      push_cast; ring
    rw [this, Complex.ofReal_re]
  have hA0 : A ζ ≠ 0 := by
    refine mul_ne_zero (by rcases hς with h | h <;> rw [h] <;> norm_num) (Finset.prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ ?_)
    have h1 := hz.reg hR j k (Finset.mem_erase.1 hj).1
    simp only [Zc] at h1; exact_mod_cast h1
  have hAc : ContinuousAt A ζ := by simp only [A]; fun_prop
  simp only [hf]
  rcases lt_or_gt_of_ne hA0 with h | h
  · have h1 : ∀ᶠ t in 𝓝[<] ζ, 0 < (t - ζ) ^ m * A t := by
      filter_upwards [(hAc.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h2 h3
      exact mul_pos_of_neg_of_neg (hm.pow_neg (sub_neg.2 h3)) h2
    exact h1.frequently.filter_mono (nhdsWithin_mono _ fun t ht => (show t < ζ from ht).ne)
  · have h1 : ∀ᶠ t in 𝓝[>] ζ, 0 < (t - ζ) ^ m * A t := by
      filter_upwards [(hAc.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h2 h3
      exact mul_pos (pow_pos (sub_pos.2 h3) _) h2
    exact h1.frequently.filter_mono (nhdsWithin_mono _ fun t ht => (show ζ < t from ht).ne')

set_option maxHeartbeats 1600000 in
/-- **Gluing.** If the imaginary part of the primitive on the upper half plane tends to `0` at each regular real point where `ς φ > 0`, then
all periods of `√φ θ l(v) dp` are real. -/
theorem glueA {m : ℕ} (hm : Odd m) {r R : ℝ} (hr : 0 < r) (hR : R = r ^ 2) {z l : Fin n → ℝ} (hz : SpA R (Zc z)) (hlne : l ≠ 0) {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PDA m z l θ ς U)
    (HP : ∀ t : ℝ, (∀ k, (t : ℂ) ≠ Zc z k) → 0 < (ς * phA m (Zc z) t).re → Tendsto (fun p => (U p).im) (𝓝[UH] (t : ℂ)) (𝓝 0)) : HVA m (Zc z) (θ • Zc l) := by
  classical
  have hR0 : 0 < R := by rw [hR]; positivity
  have hθ0 : θ ≠ 0 := fun h => by have := H.θs; rw [h] at this; rcases H.ς1 with h1 | h1 <;> rw [h1] at this <;> norm_num at this
  have hl' : θ • Zc l ≠ 0 := smul_ne_zero hθ0 fun h => hlne (funext fun k => by have := congrFun h k; simpa [Zc] using this)
  let f : ℂ → ℂ := fun p => phA m (Zc z) p * ka m (Zc z) (θ • Zc l) p ^ 2
  have hfe : ∀ p, f p = ς * phA m (Zc z) p * ka m (Zc z) (Zc l) p ^ 2 := fun p => by simp only [f]; rw [ka_smul, mul_pow, H.θs]; ring
  have hfc : ∀ q, f (conj q) = conj (f q) := fun q => by rw [hfe, hfe, phA_conj, kA_conj]; simp
  let h : ℂ → ℝ := fun p => if ∃ k, p = Zc z k then 0 else if 0 < p.im then |(U p).im| else if p.im < 0 then |(U (conj p)).im| else |limUnder (𝓝[UH] p) fun q => (U q).im|
  have hUloc : ∀ p ∈ UH, Loc f (fun p => |(U p).im|) p := fun p hp => by
    refine ⟨U, ?_, ?_⟩
    · rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [(show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp] with q hq using (H.dU q hq).differentiableAt
    · filter_upwards [(show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp] with q hq
      refine ⟨rfl, ?_⟩
      rw [(H.dU q hq).deriv, hfe, mul_pow, mul_pow, gA_sq, H.θs]
  have hhU : ∀ p ∈ UH, h p = |(U p).im| := fun p hp => by
    simp only [h]; rw [ite_eq_right (fun ⟨k, hk⟩ => UH_regA hp z k hk), ite_eq_left (show 0 < p.im from hp)]
  have hhL : ∀ p : ℂ, p.im < 0 → h p = |(U (conj p)).im| := fun p hp => by
    simp only [h]
    rw [ite_eq_right, ite_eq_right (not_lt.2 hp.le), ite_eq_left hp]
    rintro ⟨k, hk⟩
    have h1 : conj p ∈ UH := by show 0 < (conj p).im; simpa using hp
    refine UH_regA h1 z k ?_
    rw [hk]; simp [Zc]
  have hloc : ∀ p, (∀ k, p ≠ Zc z k) → Loc f h p := by
    intro p h0
    rcases lt_trichotomy p.im 0 with h1 | h1 | h1
    · have h2 : conj p ∈ UH := by show 0 < (conj p).im; simpa using h1
      have h3 := (hUloc _ h2).conj' hfc
      rw [Complex.conj_conj] at h3
      refine h3.congr (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h1] with q hq using hhL q hq
    · obtain ⟨t, rfl⟩ : ∃ t : ℝ, p = t := ⟨p.re, by apply Complex.ext <;> simp [h1]⟩
      obtain ⟨ρ, hρ, hreg⟩ := regA_nhd z h0
      obtain ⟨W, γ, hW, -, hWd, hWU, hpos, hneg⟩ := H.local hρ hreg
      have hcB : ∀ p ∈ ball (t : ℂ) ρ, conj p ∈ ball (t : ℂ) ρ := fun p hp => by
        rw [mem_ball, dist_eq_norm] at hp ⊢
        rwa [← Complex.conj_ofReal t, ← map_sub, RCLike.norm_conj]
      have hWc : ∀ q ∈ ball (t : ℂ) ρ, ContinuousAt W q := fun q hq => (hW.differentiableAt (isOpen_ball.mem_nhds hq)).continuousAt
      have hlim : ∀ t' : ℝ, (t' : ℂ) ∈ ball (t : ℂ) ρ → Tendsto (fun q => (U q).im) (𝓝[UH] (t' : ℂ)) (𝓝 (W t').im) := fun t' ht' => by
        refine ((Complex.continuous_im.continuousAt.comp (hWc _ ht')).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht'), self_mem_nhdsWithin] with q h2 h3
        simp only [Function.comp]; rw [(hWU q ⟨h2, h3⟩).1]
      have hsym : ∀ q ∈ ball (t : ℂ) ρ, |(W (conj q)).im| = |(W q).im| := by
        intro q hq
        rcases posA_or (m := m) z H.ς1 h0 with h2 | h2
        · have h3 : (W t).im = 0 := by
            have := UH_bot t
            exact tendsto_nhds_unique (hlim t (mem_ball_self hρ)) (HP t h0 h2)
          rw [(hpos h2).1 q hq, h3]; simp
        · rw [(hneg h2).1 q hq]
          have : (2 * ((W t).re : ℂ)).im = 0 := by simp
          rw [Complex.add_im, this]; simp
      refine ⟨W, hW.analyticAt (ball_mem_nhds _ hρ), ?_⟩
      filter_upwards [ball_mem_nhds (t : ℂ) hρ] with q hq
      refine ⟨?_, by rw [(hWd q hq).1.deriv, mul_pow, (hWd q hq).2, hfe]⟩
      rcases lt_trichotomy q.im 0 with h2 | h2 | h2
      · have h3 : conj q ∈ UH := by show 0 < (conj q).im; simpa using h2
        rw [hhL q h2, ← (hWU _ ⟨hcB q hq, h3⟩).1, hsym q hq]
      · obtain ⟨t', rfl⟩ : ∃ t : ℝ, q = t := ⟨q.re, by apply Complex.ext <;> simp [h2]⟩
        have := UH_bot t'
        simp only [h]
        rw [ite_eq_right (fun ⟨k, hk⟩ => hreg _ hq k hk), ite_eq_right (by simp), ite_eq_right (by simp), (hlim t' hq).limUnder_eq]
      · rw [hhU q h2, (hWU _ ⟨hq, h2⟩).1]
    · refine (hUloc p h1).congr (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [(show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1] with q hq using hhU q hq
  refine ⟨h, fun p => ?_, fun p => ?_, fun p k hk => ?_, hloc⟩
  · by_cases h0 : ∀ k, p ≠ Zc z k
    · exact (hloc p h0).cont
    push Not at h0
    obtain ⟨k, hk⟩ := h0
    obtain ⟨Ω, hΩ⟩ := zero_mod hm hr hR hz (θ • Zc l) k
    rw [← hk] at hΩ
    have hdisc : ∀ q ∈ ball p (r ^ 2), q ≠ p → ∀ j, q ≠ Zc z j := fun q hq hqp j => by
      rw [mem_ball, dist_eq_norm, ← hR, hk] at hq
      by_cases hj : j = k
      · rw [hj, ← hk]; exact hqp
      · exact sub_ne_zero.1 (hz.disc hR0 k hq j hj)
    have hsp : p = ((z k : ℝ) : ℂ) := hk
    have hr2 : 0 < r ^ 2 := by positivity
    set t : ℝ := z k with ht
    rw [hsp] at hΩ hdisc ⊢
    have hhl : ∀ q ∈ ball (t : ℂ) (r ^ 2) ∩ UH, hl (t : ℂ) Ω q = |(U q).im| := by
      obtain ⟨g1, g2, g3⟩ := UH_near t hr2
      have hqt : ∀ q ∈ UH, q ≠ (t : ℂ) := fun q hq h => by have : 0 < q.im := hq; rw [h] at this; simp at this
      obtain ⟨c, hc⟩ := height_const' (f := f) (h := hl (t : ℂ) Ω) (S := U) g2 g3 g1 (fun q hq => hl_loc hr hΩ hq.1 (hqt q hq.2)) (fun q hq => (H.dU q hq.2).differentiableAt.differentiableWithinAt)
        (fun q hq => by rw [(H.dU q hq.2).deriv, hfe, mul_pow, mul_pow, gA_sq, H.θs]) (fun q hq hcon => by
          refine nondeg hm.pos hR0 hz hl' q ?_
          filter_upwards [hcon, (show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hq.2] with q' h1 h2
          show f q' = 0
          rw [(H.dU q' h2).deriv] at h1
          rw [hfe, ← H.θs, ← gA_sq, ← mul_pow, ← mul_pow, h1]; ring)
      have hc0 : c = 0 := by
        by_contra hcon
        have h1 : ∀ᶠ q in 𝓝 (t : ℂ), hl (t : ℂ) Ω q < |c| := (hl_cont hr hΩ).eventually (gt_mem_nhds (by rw [hl_zero hr hΩ]; exact abs_pos.2 hcon))
        have h2 : ∀ᶠ t' : ℝ in 𝓝[≠] t, hl (t : ℂ) Ω t' < |c| ∧ (t' : ℂ) ∈ ball (t : ℂ) (r ^ 2) := (Complex.continuous_ofReal.continuousAt.eventually (h1.and (ball_mem_nhds _ hr2))).filter_mono nhdsWithin_le_nhds
        obtain ⟨t', h3, ⟨h4, h5⟩, h6⟩ := ((posA_near hm hR0 hz H.ς1 k).and_eventually (h2.and self_mem_nhdsWithin)).exists
        have h6' : (t' : ℂ) ≠ (t : ℂ) := fun h => h6 (by exact_mod_cast h)
        have h8 := hdisc _ h5 h6'
        have h9 := HP t' h8 h3
        have := UH_bot t'
        have h10 : Tendsto (fun q => |(U q).im + c|) (𝓝[UH] (t' : ℂ)) (𝓝 |0 + c|) := (h9.add_const c).abs
        have h11 : Tendsto (hl (t : ℂ) Ω) (𝓝[UH] (t' : ℂ)) (𝓝 (hl (t : ℂ) Ω t')) := (hl_loc hr hΩ h5 h6').cont.tendsto.mono_left nhdsWithin_le_nhds
        have h12 := tendsto_nhds_unique h11 (h10.congr' (by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h5), self_mem_nhdsWithin] with q h13 h14 using (hc q ⟨h13, h14⟩).symm))
        rw [zero_add] at h12; exact h4.ne h12
      intro q hq; rw [hc q hq, hc0, add_zero]
    have hfill := fill (ρ := 0) le_rfl hr hΩ (h := h) (fun q h4 h5 => by
      have hq : q ≠ (t : ℂ) := fun h6 => by rw [h6] at h4; simp at h4
      exact hloc q (hdisc q (by rw [mem_ball, dist_eq_norm]; exact h5) hq)) (fun q _ _ => nondeg hm.pos hR0 hz hl' q)
    refine (hl_cont hr hΩ).congr ?_
    filter_upwards [ball_mem_nhds (t : ℂ) hr2] with q hq
    by_cases hqt : q = (t : ℂ)
    · rw [hqt, hl_zero hr hΩ]; simp only [h]
      rw [ite_eq_left ⟨k, by rw [← hsp]; exact hk⟩]
    · refine (hfill q ?_ (by rw [← dist_eq_norm]; exact hq)).symm
      rw [zero_pow two_ne_zero]; exact norm_pos_iff.2 (sub_ne_zero.2 hqt)
  · simp only [h]; split_ifs <;> first | exact le_refl _ | exact abs_nonneg _
  · simp only [h]; rw [ite_eq_left ⟨k, hk⟩]

/-- regular real point where `ς φ > 0` -/
structure PPA (m : ℕ) (z : Fin n → ℝ) (ς : ℝ) (t : ℝ) : Prop where
  rg : ∀ k, (t : ℂ) ≠ Zc z k
  ps : 0 < (ς * phA m (Zc z) t).re

theorem PPA.near {m : ℕ} {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PDA m z l θ ς U) {t : ℝ} (h : PPA m z ς t) :
    ∀ᶠ t' : ℝ in 𝓝 t, Tendsto (fun p => (U p).im) (𝓝[UH] (t' : ℂ)) (𝓝 (VV U t)) := by
  obtain ⟨ρ, hρ, hreg⟩ := regA_nhd z h.rg
  obtain ⟨W, γ, hW, -, hWd, hWU, hpos, hneg⟩ := H.local hρ hreg
  have hlim : ∀ t' : ℝ, (t' : ℂ) ∈ ball (t : ℂ) ρ → Tendsto (fun q => (U q).im) (𝓝[UH] (t' : ℂ)) (𝓝 (W t').im) := fun t' ht' => by
    have hWc : ContinuousAt W t' := (hW.differentiableAt (isOpen_ball.mem_nhds ht')).continuousAt
    refine ((Complex.continuous_im.continuousAt.comp hWc).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht'), self_mem_nhdsWithin] with q h2 h3
    simp only [Function.comp]; rw [(hWU q ⟨h2, h3⟩).1]
  have hv : VV U t = (W t).im := by have := UH_bot t; exact (hlim t (mem_ball_self hρ)).limUnder_eq
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually_mem (ball_mem_nhds (t : ℂ) hρ)] with t' ht'
  have h1 := (hpos h.ps).1 t' ht'
  rw [Complex.conj_ofReal] at h1
  have h2 : (W t').im = (W t).im := by have := congrArg Complex.im h1; simp at this; linarith
  rw [hv, ← h2]; exact hlim t' ht'

theorem PPA.lim {m : ℕ} {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PDA m z l θ ς U) {t : ℝ} (h : PPA m z ς t) :
    Tendsto (fun p => (U p).im) (𝓝[UH] (t : ℂ)) (𝓝 (VV U t)) := (h.near H).self_of_nhds

/-- **The boundary value is constant on an interval of positive points.** -/
theorem VVA_const {m : ℕ} {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PDA m z l θ ς U) {s : Set ℝ} (hs : IsPreconnected s) (hP : ∀ t ∈ s, PPA m z ς t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : VV U a = VV U b := by
  refine hs.induction₂' (fun a b => VV U a = VV U b) (fun t ht => ?_) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) ha hb
  filter_upwards [((hP t ht).near H).filter_mono nhdsWithin_le_nhds] with t' h1
  have := UH_bot t'
  have h2 : VV U t' = VV U t := h1.limUnder_eq
  exact ⟨h2.symm, h2⟩

theorem PDA.shift {m : ℕ} {z l : Fin n → ℝ} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PDA m z l θ ς U) (c : ℂ) : PDA m z l θ ς (fun p => U p + c) :=
  ⟨H.θs, H.ς1, fun p hp => (H.dU p hp).add_const c⟩

/-- **From equal boundary values to real periods.** -/
theorem HVA_of_C {m : ℕ} (hm : Odd m) {R : ℝ} (hR : 0 < R) {z l : Fin n → ℝ} (hz : SpA R (Zc z)) (hlne : l ≠ 0) {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PDA m z l θ ς U)
    (C1 : ∀ a b : ℝ, PPA m z ς a → PPA m z ς b → VV U a = VV U b) : HVA m (Zc z) (θ • Zc l) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, ∀ t : ℝ, PPA m z ς t → VV U t = v := by
    by_cases hex : ∃ t : ℝ, PPA m z ς t
    · obtain ⟨t₀, h1⟩ := hex
      exact ⟨VV U t₀, fun t ht => C1 _ _ ht h1⟩
    · exact ⟨0, fun t ht => (hex ⟨t, ht⟩).elim⟩
  refine glueA hm (Real.sqrt_pos.2 hR) (Real.sq_sqrt hR.le).symm hz hlne (H.shift (-(v * Complex.I))) fun t h2 h3 => ?_
  have h4 : PPA m z ς t := ⟨h2, h3⟩
  have h5 := (h4.lim H).sub_const v
  rw [hv t h4, sub_self] at h5
  refine h5.congr fun p => ?_
  simp [sub_eq_add_neg]

end ANPOS

end partA6

section partA7

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Metric Set Filter Topology ComplexConjugate

namespace ANPOS

open DNPOS

set_option autoImplicit false

variable {n : ℕ}

/-- the real form of `OmA` -/
noncomputable def OA (m : ℕ) (z ξ W : RV n) (k : Fin n) : ℝ :=
  ∑ j, if j = k then 0 else (m / 2) * ((ξ k - ξ j) / (z k - z j) * (W k - W j))

theorem OA_eq (m : ℕ) (z ξ W : RV n) (k : Fin n) : OmA m (Zc z) (Zc ξ) (Zc W) k = (OA m z ξ W k : ℂ) := by
  unfold OmA OA
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [Zc]

theorem OA_re (m : ℕ) (z ξ : RV n) (W : CV n) (k : Fin n) : (OmA m (Zc z) (Zc ξ) W k).re = OA m z ξ (fun k => (W k).re) k := by
  unfold OmA OA
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · have : (m / 2 : ℂ) * ((Zc ξ k - Zc ξ j) / (Zc z k - Zc z j) * (W k - W j)) =
        ((m / 2 * ((ξ k - ξ j) / (z k - z j)) : ℝ) : ℂ) * (W k - W j) := by
      simp only [Zc]; push_cast; ring
    rw [this, Complex.re_ofReal_mul]; simp; ring

/-- a real flat field -/
def RFA (σ : ℝ) (m : ℕ) (w : RV n → RV n) (S : Set (RV n)) : Prop :=
  ∀ x ∈ S, ∀ k, ∃ D : RV n →L[ℝ] ℝ, HasFDerivAt (fun x => w x k) D x ∧ ∀ ξ, D ξ = σ * OA m x ξ (w x) k

/-- regular real points -/
def RegRA (n : ℕ) : Set (RV n) := {z | ∀ j k, j ≠ k → z k - z j ≠ 0}

theorem rfA_exists (σ : ℝ) (m : ℕ) {S : Set (RV n)} (hS : IsOpen S) (hc : Convex ℝ S) (hr : S ⊆ RegRA n) {x₀ : RV n} (h0 : x₀ ∈ S) (w₀ : RV n) :
    ∃ w : RV n → RV n, w x₀ = w₀ ∧ RFA σ m w S := by
  let U : Set (CV n) := ReL ⁻¹' S
  have hU : IsOpen U := hS.preimage ReL.continuous
  have hUc : Convex ℝ U := hc.is_linear_preimage ReL.toLinearMap.isLinear
  have hUr : U ⊆ RegA n := fun z hz j k hjk => by
    refine fun h => hr hz j k hjk ?_
    have := congrArg Complex.re h; rw [Complex.sub_re] at this; exact this
  have hmem : ∀ x ∈ S, Zc x ∈ U := fun x hx => by
    show ReL (Zc x) ∈ S; have : ReL (Zc x) = x := by funext k; rfl
    rw [this]; exact hx
  obtain ⟨Φ, h1, h2⟩ := fl_exists (σ : ℂ) m hU hUc hUr (hmem _ h0) (Zc w₀)
  refine ⟨fun x k => (Φ (Zc x) k).re, by funext k; simp only [h1]; rfl, fun x hx k => ?_⟩
  obtain ⟨D, h3, h4⟩ := h2 _ (hmem x hx) k
  refine ⟨Complex.reCLM.comp ((D.restrictScalars ℝ).comp ZcL), ?_, fun ξ => ?_⟩
  · exact Complex.reCLM.hasFDerivAt.comp x ((h3.restrictScalars ℝ).comp x ZcL.hasFDerivAt)
  · show (D (Zc ξ)).re = _
    rw [h4, Complex.re_ofReal_mul, OA_re]

theorem OA_symm (m : ℕ) (z ξ l w : RV n) : bpR (OA m z ξ l) w = bpR l (OA m z ξ w) := by
  have h := OmA_symm m (Zc z) (Zc ξ) (Zc l) (Zc w)
  have e1 : OmA m (Zc z) (Zc ξ) (Zc l) = Zc (OA m z ξ l) := funext fun k => OA_eq m z ξ l k
  have e2 : OmA m (Zc z) (Zc ξ) (Zc w) = Zc (OA m z ξ w) := funext fun k => OA_eq m z ξ w k
  rw [e1, e2, bpR_eq, bpR_eq] at h; exact_mod_cast h

theorem RFA.along {σ : ℝ} {m : ℕ} {w : RV n → RV n} {S : Set (RV n)} (H : RFA σ m w S) {γ : ℝ → RV n} {t : ℝ} {ξ : RV n} (hz : γ t ∈ S) (hγ : HasDerivAt γ ξ t) (k : Fin n) :
    HasDerivAt (fun t => w (γ t) k) (σ * OA m (γ t) ξ (w (γ t)) k) t := by
  obtain ⟨D, h, h1⟩ := H (γ t) hz k
  rw [← h1 ξ]; exact h.comp_hasDerivAt t hγ

theorem RFA.pair {σ : ℝ} {m : ℕ} {L w : RV n → RV n} {S : Set (RV n)} (hc : Convex ℝ S) (hL : RFA (-σ) m L S) (hw : RFA σ m w S) {z z' : RV n} (hz : z ∈ S) (hz' : z' ∈ S) :
    bpR (L z') (w z') = bpR (L z) (w z) := by
  let γ : ℝ → RV n := fun t => z + t • (z' - z)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht => hc.add_smul_sub_mem hz hz' ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => bpR (L (γ t)) (w (γ t))) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun t => bpR (L (γ t)) (w (γ t))) (∑ k, ((-σ * OA m (γ t) (z' - z) (L (γ t)) k) * w (γ t) k + L (γ t) k * (σ * OA m (γ t) (z' - z) (w (γ t)) k))) t :=
      HasDerivAt.fun_sum fun k _ => (hL.along (hγ t ht) (rline z z' t) k).mul (hw.along (hγ t ht) (rline z z' t) k)
    convert h1 using 1
    have h2 := OA_symm m (γ t) (z' - z) (L (γ t)) (w (γ t))
    unfold bpR at h2
    rw [Finset.sum_add_distrib]
    have e1 : ∑ k, -σ * OA m (γ t) (z' - z) (L (γ t)) k * w (γ t) k = -σ * ∑ k, OA m (γ t) (z' - z) (L (γ t)) k * w (γ t) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, L (γ t) k * (σ * OA m (γ t) (z' - z) (w (γ t)) k) = σ * ∑ k, L (γ t) k * OA m (γ t) (z' - z) (w (γ t)) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, h2]; ring
  have h3 := constant_of_has_deriv_right_zero (f := fun t => bpR (L (γ t)) (w (γ t))) (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simpa [γ] using h3

theorem RFA.unique {σ : ℝ} {m : ℕ} {w w' : RV n → RV n} {S : Set (RV n)} (hS : IsOpen S) (hc : Convex ℝ S) (hr : S ⊆ RegRA n) (h1 : RFA σ m w S) (h2 : RFA σ m w' S)
    {z₀ z : RV n} (h0 : z₀ ∈ S) (hz : z ∈ S) (h : w z₀ = w' z₀) : w z = w' z := by
  refine bpR_ext fun k => ?_
  obtain ⟨L, h3, h4⟩ := rfA_exists (-σ) m hS hc hr hz (Pi.single k 1)
  have h5 := RFA.pair hc h4 h1 h0 hz
  have h6 := RFA.pair hc h4 h2 h0 hz
  rw [h3] at h5 h6
  rw [h5, h6, h]

theorem RFA.cont {σ : ℝ} {m : ℕ} {w : RV n → RV n} {S : Set (RV n)} (H : RFA σ m w S) {z : RV n} (hz : z ∈ S) : ContinuousAt w z :=
  continuousAt_pi.2 fun k => by obtain ⟨D, h, _⟩ := H z hz k; exact h.continuousAt

theorem Zc_RegA {z : RV n} (hz : z ∈ RegRA n) : Zc z ∈ RegA n := fun j k hjk => by
  have h1 := hz j k hjk
  simp only [Zc]; exact_mod_cast h1

/-- a real dual flat field on a segment -/
theorem RFA.seg {m : ℕ} {L : RV n → RV n} {S : Set (RV n)} (hr : S ⊆ RegRA n) (hc : Convex ℝ S) (H : RFA (-1) m L S) {z z' : RV n} (hz : z ∈ S) (hz' : z' ∈ S) :
    SegA m (fun t => Zc (z + t • (z' - z))) (fun t => Zc (L (z + t • (z' - z)))) (Zc (z' - z)) := by
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (z' - z) ∈ S := fun t ht => hc.add_smul_sub_mem hz hz' ht
  refine ⟨fun t _ k => ((hasDerivAt_pi.1 (rline z z' t)) k).ofReal_comp, fun t ht k => ?_, fun t ht => Zc_RegA (hr (hγ t ht))⟩
  have h1 := (H.along (hγ t ht) (rline z z' t) k).ofReal_comp
  refine h1.congr_deriv ?_
  rw [OA_eq]; push_cast; ring

/-- the flat function -/
theorem RFA.grad {m : ℕ} {w : RV n → RV n} {S : Set (RV n)} (hr : S ⊆ RegRA n) (H : RFA 1 m w S) {γ : ℝ → RV n} {t : ℝ} {ξ : RV n} (hz : γ t ∈ S) (hγ : HasDerivAt γ ξ t)
    (h0 : ∑ k, w (γ t) k = 0) :
    HasDerivAt (fun t => bpR (γ t) (w (γ t))) ((m * n / 2 + 1) * bpR ξ (w (γ t))) t := by
  classical
  have h1 : HasDerivAt (fun t => bpR (γ t) (w (γ t))) (∑ k, (ξ k * w (γ t) k + γ t k * (1 * OA m (γ t) ξ (w (γ t)) k))) t :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 hγ k).mul (H.along hz hγ k)
  convert h1 using 1
  have h2 := OA_symm m (γ t) ξ (γ t) (w (γ t))
  have h3 : OA m (γ t) ξ (γ t) = fun k => (m * n / 2 : ℝ) * ξ k - m / 2 * ∑ j, ξ j := by
    funext k
    unfold OA
    have h4 : ∀ j, (if j = k then (0 : ℝ) else (m / 2 : ℝ) * ((ξ k - ξ j) / (γ t k - γ t j) * (γ t k - γ t j))) = (m / 2 : ℝ) * (ξ k - ξ j) := by
      intro j
      by_cases h : j = k
      · subst h; simp
      · rw [ite_eq_right h, div_mul_cancel₀ _ (hr hz j k h)]
    simp only [h4]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [h3] at h2
  rw [Finset.sum_add_distrib]
  simp only [one_mul]
  unfold bpR at h2 ⊢
  rw [← h2]
  have h5 : ∀ X : ℝ, ∑ k, ((m * n / 2 : ℝ) * ξ k - m / 2 * X) * w (γ t) k = (m * n / 2 : ℝ) * ∑ k, ξ k * w (γ t) k - (m / 2 * X) * ∑ k, w (γ t) k := fun X => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h5, h0]; ring

theorem OA_const (m : ℕ) (z ξ : RV n) (c : ℝ) (k : Fin n) : OA m z ξ (fun _ => c) k = 0 := by unfold OA; simp

/-- the field `(1, ..., 1)` is flat -/
theorem RFA_one (σ : ℝ) (m : ℕ) (S : Set (RV n)) : RFA σ m (fun _ _ => (1 : ℝ)) S := fun x _ k => ⟨0, hasFDerivAt_const _ _, fun ξ => by simp [OA_const]⟩

theorem gA_ne (m : ℕ) (z : Fin n → ℝ) {p : ℂ} (hp : p ∈ UH) : gA m z p ≠ 0 := fun h =>
  phi_ne (m := m) (UH_regA hp z) (by rw [← gA_sq, h]; ring)

theorem gA_dp (m : ℕ) (z : Fin n → ℝ) {p : ℂ} (hp : p ∈ UH) : HasDerivAt (gA m z) (gA m z p * La m (Zc z) p) p := by
  have h1 := ((gA_diff m z).differentiableAt ((show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp)).hasDerivAt
  have h2 := h1.fun_pow 2
  have h3 : HasDerivAt (fun p => gA m z p ^ 2) (phA m (Zc z) p * (2 * La m (Zc z) p)) p := by
    refine (phi_dp m (UH_regA hp z)).congr_of_eventuallyEq (Eventually.of_forall fun q => gA_sq m z q)
  have h4 := h2.unique h3
  rw [← gA_sq] at h4
  have h5 := gA_ne m z hp
  refine h1.congr_deriv ?_
  have h6 : (2 * gA m z p) ≠ 0 := mul_ne_zero two_ne_zero h5
  refine mul_left_cancel₀ h6 ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] at h4
  linear_combination h4

set_option maxHeartbeats 1600000 in
/-- **The difference of two boundary values is carried along by the dual flat fields.** -/
theorem locA_const {m : ℕ} {z₀ : Fin n → ℝ} {t₁ t₂ : ℝ} {ς : ℝ} (h1 : PPA m z₀ ς t₁) (h2 : PPA m z₀ ς t₂) : ∃ η > 0, ∀ (ζ lam : ℝ → Fin n → ℝ) (ξ : Fin n → ℝ) (θ : ℂ),
    SegA m (fun t => Zc (ζ t)) (fun t => Zc (lam t)) (Zc ξ) → (∀ t ∈ Icc (0 : ℝ) 1, ∀ k, |ζ t k - z₀ k| < η) → ∀ U₀ U₁, PDA m (ζ 0) (lam 0) θ ς U₀ → PDA m (ζ 1) (lam 1) θ ς U₁ →
    PPA m (ζ 0) ς t₁ → PPA m (ζ 0) ς t₂ → PPA m (ζ 1) ς t₁ → PPA m (ζ 1) ς t₂ → VV U₁ t₁ - VV U₁ t₂ = VV U₀ t₁ - VV U₀ t₂ := by
  classical
  have hstrip : ∀ t : ℝ, PPA m z₀ ς t → ∃ ρ > 0, ∃ c > 0, ∀ x : ℝ, |x - t| < ρ → ∀ k, c < |x - z₀ k| := by
    intro t ht
    have h3 : ∀ k, 0 < |t - z₀ k| := fun k => abs_pos.2 fun h => ht.rg k (by simp only [Zc]; exact_mod_cast sub_eq_zero.1 h)
    obtain ⟨c, hc, h4⟩ := small_ex h3
    have h5 : ∀ᶠ x : ℝ in 𝓝 t, ∀ k, c / 2 < |x - z₀ k| := by
      refine eventually_all.2 fun k => ?_
      exact (by fun_prop : ContinuousAt (fun x : ℝ => |x - z₀ k|) t).eventually (lt_mem_nhds (by linarith [h4 k]))
    obtain ⟨ρ, hρ, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
    exact ⟨ρ, hρ, c / 2, by positivity, fun x hx => h6 x hx⟩
  obtain ⟨ρ₁, hρ₁, c₁, hc₁, hs₁⟩ := hstrip t₁ h1
  obtain ⟨ρ₂, hρ₂, c₂, hc₂, hs₂⟩ := hstrip t₂ h2
  set c := min 1 (min c₁ c₂) with hc
  have hc0 : 0 < c := by positivity
  let K₁ : Set ℂ := {p | |p.re - t₁| < ρ₁}
  let K₂ : Set ℂ := {p | |p.re - t₂| < ρ₂}
  let K₃ : Set ℂ := {p | 1 < p.im}
  let K : Set ℂ := K₁ ∪ K₂ ∪ K₃
  have hcvx : ∀ (t ρ : ℝ), Convex ℝ {p : ℂ | |p.re - t| < ρ} := fun t ρ => by
    have : {p : ℂ | |p.re - t| < ρ} = {p : ℂ | t - ρ < p.re} ∩ {p : ℂ | p.re < t + ρ} := by
      ext p; simp only [mem_ofPred_eq, mem_inter_iff, abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this]; exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hop : ∀ (t ρ : ℝ), IsOpen {p : ℂ | |p.re - t| < ρ} := fun t ρ => isOpen_lt (by fun_prop) continuous_const
  have hKo : IsOpen K := ((hop _ _).union (hop _ _)).union (isOpen_lt continuous_const Complex.continuous_im)
  have hlow : ∀ p ∈ K, ∀ k, c ≤ ‖p - (z₀ k : ℂ)‖ := by
    have hre : ∀ (p : ℂ) (a : ℝ), |p.re - a| ≤ ‖p - (a : ℂ)‖ := fun p a => by have := Complex.abs_re_le_norm (p - a); simpa using this
    rintro p ((hp | hp) | hp) k
    · exact (((min_le_right _ _).trans (min_le_left _ _)).trans (hs₁ p.re hp k).le).trans (hre p _)
    · exact (((min_le_right _ _).trans (min_le_right _ _)).trans (hs₂ p.re hp k).le).trans (hre p _)
    · have hp' : 1 < p.im := hp
      refine (min_le_left _ _).trans ?_
      have := Complex.abs_im_le_norm (p - z₀ k); simp at this; exact hp'.le.trans ((le_abs_self _).trans this)
  refine ⟨c / 4, by positivity, fun ζ lam ξ θ Hs hζ U₀ U₁ H₀ H₁ p₁ p₂ q₁ q₂ => ?_⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have cn : ∀ a b : ℝ, ‖(a : ℂ) - (b : ℂ)‖ = |a - b| := fun a b => by rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
  have hG : ∀ p ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, GoodA (Zc (ζ 0)) (Zc (ζ t)) p := fun p hp t ht k => by
    have h4 := hlow p hp k
    have h5 := hζ t ht k; have h6 := hζ 0 i0 k
    have h7 : ‖Zc (ζ t) k - Zc (ζ 0) k‖ < c / 2 := by
      simp only [Zc]; rw [cn]
      have := abs_sub (ζ t k - z₀ k) (ζ 0 k - z₀ k)
      rw [sub_sub_sub_cancel_right] at this; linarith
    have h8 := norm_sub_norm_le (p - (z₀ k : ℂ)) ((ζ 0 k : ℂ) - (z₀ k : ℂ))
    rw [cn, sub_sub_sub_cancel_right] at h8
    simp only [Zc] at h7 ⊢
    linarith
  have hN := fun p (hp : p ∈ K) => NA_deriv Hs hKo hG hp
  let N := NA m (fun t => Zc (ζ t)) (fun t => Zc (lam t)) (Zc ξ)
  have hgr : ∀ p ∈ K ∩ UH, gA m (ζ 1) p = gA m (ζ 0) p * ra m (Zc (ζ 0)) (Zc (ζ 1)) p := by
    rintro p ⟨hpK, hpU⟩
    have hζc : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt (fun t => (ζ t k : ℂ)) t := fun k t ht => (Hs.dz t ht k).continuousAt
    have hc1 : ContinuousOn (fun t => gA m (ζ t) p) (Icc 0 1) := fun t ht => by
      have h3 : ∀ k, ContinuousAt (fun t => (p - ζ t k) ^ (1 / 2 : ℂ)) t := fun k => by
        have h5 := UH_slit hpU (-(ζ t k))
        rw [Complex.ofReal_neg, ← sub_eq_add_neg] at h5
        exact (continuousAt_const.sub (hζc k t ht)).cpow continuousAt_const h5
      exact ((tendsto_finsetProd _ fun k _ => h3 k).pow m).mono_left nhdsWithin_le_nhds
    have hc2 : ContinuousOn (fun t => gA m (ζ 0) p * ra m (Zc (ζ 0)) (Zc (ζ t)) p) (Icc 0 1) := fun t ht => by
      have h3 : ContinuousAt (fun t => ra m (Zc (ζ 0)) (Zc (ζ t)) p) t := by
        unfold ra
        have h4 : ∀ k, ContinuousAt (fun t => (((p - Zc (ζ t) k) / (p - Zc (ζ 0) k)) ^ (1 / 2 : ℂ)) ^ m) t := fun k => by
          have h5 : ContinuousAt (fun t => (p - Zc (ζ t) k) / (p - Zc (ζ 0) k)) t := (continuousAt_const.sub (hζc k t ht)).div_const _
          exact (h5.cpow continuousAt_const ((hG p hpK t ht).slit k)).pow m
        exact tendsto_finsetProd _ fun k _ => h4 k
      exact (continuousAt_const.mul h3).continuousWithinAt
    have hreg0 : ∀ k, p - Zc (ζ 0) k ≠ 0 := fun k => sub_ne_zero.2 (UH_regA hpU _ k)
    have hsq : EqOn ((fun t => gA m (ζ t) p) ^ 2) ((fun t => gA m (ζ 0) p * ra m (Zc (ζ 0)) (Zc (ζ t)) p) ^ 2) (Icc 0 1) := fun t _ => by
      simp only [Pi.pow_apply]; rw [mul_pow, gA_sq, gA_sq]; exact phi_rr m hreg0
    have hne : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → gA m (ζ 0) p * ra m (Zc (ζ 0)) (Zc (ζ t)) p ≠ 0 := fun {t} ht h => by
      have := hsq ht; simp only [Pi.pow_apply] at this; rw [h] at this
      exact gA_ne m (ζ t) hpU (by simpa using this)
    rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq hc1 hc2 hsq hne with h | h
    · exact h i1
    · exfalso
      have h3 : gA m (ζ 0) p = -(gA m (ζ 0) p * ra m (Zc (ζ 0)) (Zc (ζ 0)) p) := h i0
      rw [ra_self m hreg0, mul_one] at h3
      have h4 : gA m (ζ 0) p = 0 := by linear_combination (1 / 2 : ℂ) * h3
      exact gA_ne m (ζ 0) hpU h4
  have hD : ∀ p ∈ K ∩ UH, HasDerivAt (fun p => U₁ p - U₀ p - θ * (gA m (ζ 0) p * N p)) 0 p := by
    rintro p ⟨hpK, hpU⟩
    refine (((H₁.dU p hpU).sub (H₀.dU p hpU)).sub (((gA_dp m (ζ 0) hpU).mul (hN p hpK)).const_mul θ)).congr_deriv ?_
    rw [hgr p ⟨hpK, hpU⟩]; ring
  have hpre : IsPreconnected (K ∩ UH) := by
    have e : K ∩ UH = (K₃ ∪ (K₁ ∩ UH)) ∪ (K₂ ∩ UH) := by
      ext p; simp only [K, K₃, UH, mem_inter_iff, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨(h | h) | h, h'⟩ <;> tauto
      · rintro ((h | h) | h)
        · exact ⟨Or.inr h, by linarith⟩
        · exact ⟨Or.inl (Or.inl h.1), h.2⟩
        · exact ⟨Or.inl (Or.inr h.1), h.2⟩
    have hK₃ : Convex ℝ K₃ := convex_halfSpace_im_gt 1
    have hpt : ∀ t : ℝ, ∀ ρ > 0, ((t : ℂ) + 2 * Complex.I) ∈ K₃ ∧ ((t : ℂ) + 2 * Complex.I) ∈ {p : ℂ | |p.re - t| < ρ} ∩ UH := fun t ρ hρ => by
      refine ⟨by simp [K₃], ?_, by simp [UH]⟩
      simpa using hρ
    rw [e]
    refine IsPreconnected.union ((t₂ : ℂ) + 2 * Complex.I) (Or.inl (hpt t₂ ρ₂ hρ₂).1) (hpt t₂ ρ₂ hρ₂).2 ?_ ((hcvx t₂ ρ₂).inter (show Convex ℝ UH from convex_halfSpace_im_gt 0)).isPreconnected
    exact IsPreconnected.union ((t₁ : ℂ) + 2 * Complex.I) (hpt t₁ ρ₁ hρ₁).1 (hpt t₁ ρ₁ hρ₁).2 hK₃.isPreconnected ((hcvx t₁ ρ₁).inter (show Convex ℝ UH from convex_halfSpace_im_gt 0)).isPreconnected
  have hKU : IsOpen (K ∩ UH) := hKo.inter (show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im)
  obtain ⟨C, hC⟩ : ∃ C : ℂ, ∀ p ∈ K ∩ UH, U₁ p - U₀ p = C + θ * (gA m (ζ 0) p * N p) := by
    obtain ⟨C, hC⟩ := hKU.exists_is_const_of_deriv_eq_zero hpre (fun p hp => (hD p hp).differentiableAt.differentiableWithinAt) (fun p hp => (hD p hp).deriv)
    exact ⟨C, fun p hp => by rw [← hC p hp]; ring⟩
  have hend : ∀ t : ℝ, (t : ℂ) ∈ K → PPA m (ζ 0) ς t → PPA m (ζ 1) ς t → VV U₁ t - VV U₀ t = C.im := by
    intro t htK g₀ g₁
    have := UH_bot t
    have h3 := (g₁.lim H₁).sub (g₀.lim H₀)
    obtain ⟨ρ, hρ, hreg⟩ := regA_nhd (ζ 0) g₀.rg
    obtain ⟨W, γ, -, hγ, -, hWU, hpos, -⟩ := H₀.local hρ hreg
    have htB : (t : ℂ) ∈ ball (t : ℂ) ρ := mem_ball_self hρ
    have hγr : (γ t).im = 0 := by
      have := (hpos g₀.ps).2 t htB
      rw [Complex.conj_ofReal] at this
      exact Complex.conj_eq_iff_im.1 this.symm
    have hNr : (N t).im = 0 := by
      have h4 : ∀ s ∈ Icc (0 : ℝ) 1, ra m (Zc (ζ 0)) (Zc (ζ s)) t * Ea m (Zc (ζ s)) (Zc ξ) (Zc (lam s)) t = ((ra m (Zc (ζ 0)) (Zc (ζ s)) t * Ea m (Zc (ζ s)) (Zc ξ) (Zc (lam s)) t).re : ℂ) := fun s hs => by
        refine (Complex.conj_eq_iff_re.1 ?_).symm
        rw [map_mul]
        congr 1
        · unfold ra
          rw [map_prod]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [map_pow, half_real ((hG t htK s hs).slit k) (by simp [Zc])]
        · unfold Ea; simp [Zc, map_sum, map_ofNat]
      have h5 : N t = ((∫ s in (0 : ℝ)..1, (ra m (Zc (ζ 0)) (Zc (ζ s)) t * Ea m (Zc (ζ s)) (Zc ξ) (Zc (lam s)) t).re : ℝ) : ℂ) := by
        simp only [N, NA]
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le zero_le_one] at hs
        exact h4 s hs
      rw [h5, Complex.ofReal_im]
    have h6 : Tendsto (fun p => (C + γ p * N p).im) (𝓝[UH] (t : ℂ)) (𝓝 (C + γ t * N t).im) := by
      have h7 : ContinuousAt γ t := hγ.continuousAt (isOpen_ball.mem_nhds htB)
      have h8 : ContinuousAt N t := (hN t htK).continuousAt
      exact (Complex.continuous_im.continuousAt.comp (continuousAt_const.add (h7.mul h8))).tendsto.mono_left nhdsWithin_le_nhds
    have h9 : (C + γ t * N t).im = C.im := by rw [Complex.add_im, Complex.mul_im, hγr, hNr]; ring
    rw [h9] at h6
    refine tendsto_nhds_unique h3 (h6.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htB), mem_nhdsWithin_of_mem_nhds (hKo.mem_nhds htK), self_mem_nhdsWithin] with p g1 g2 g3
    rw [← Complex.sub_im, hC p ⟨g2, g3⟩, (hWU p ⟨g1, g3⟩).2]; congr 2; ring
  have e1 := hend t₁ (Or.inl (Or.inl (by simp [K₁, hρ₁]))) p₁ q₁
  have e2 := hend t₂ (Or.inl (Or.inr (by simp [K₂, hρ₂]))) p₂ q₂
  linarith

theorem pdA_ex (m : ℕ) (z l : RV n) (θ : ℂ) : ∃ U : ℂ → ℂ, ∀ p ∈ UH, HasDerivAt U (θ * gA m z p * ka m (Zc z) (Zc l) p) p := by
  refine UH_prim fun p hp => ?_
  exact ((((gA_diff m z).differentiableAt ((show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp)).const_mul θ).mul (ka_an (UH_regA hp z)).differentiableAt).differentiableWithinAt

/-- a primitive on the upper half plane -/
noncomputable def PrA (m : ℕ) (z l : RV n) (θ : ℂ) : ℂ → ℂ := (pdA_ex m z l θ).choose

theorem PrA_pd (m : ℕ) (z l : RV n) {θ : ℂ} {ς : ℝ} (h : θ ^ 2 = (ς : ℂ)) (h1 : ς = 1 ∨ ς = -1) : PDA m z l θ ς (PrA m z l θ) :=
  ⟨h, h1, (pdA_ex m z l θ).choose_spec⟩

/-- the period between two positive real points -/
noncomputable def PerA (m : ℕ) (z : RV n) (θ : ℂ) (t₁ t₂ : ℝ) (l : RV n) : ℝ := VV (PrA m z l θ) t₁ - VV (PrA m z l θ) t₂

theorem VVA_lin {m : ℕ} {z l₁ l₂ l : RV n} {θ : ℂ} {ς : ℝ} {U₁ U₂ U : ℂ → ℂ} (H₁ : PDA m z l₁ θ ς U₁) (H₂ : PDA m z l₂ θ ς U₂) (H : PDA m z l θ ς U) (a b : ℝ)
    (hl : l = a • l₁ + b • l₂) : ∃ c : ℝ, ∀ t, PPA m z ς t → VV U t = a * VV U₁ t + b * VV U₂ t + c := by
  have hk : ∀ p, ka m (Zc z) (Zc l) p = a * ka m (Zc z) (Zc l₁) p + b * ka m (Zc z) (Zc l₂) p := fun p => by
    rw [← ka_add]; congr 1; funext k; rw [hl]; simp [Zc]
  have hd : ∀ p ∈ UH, HasDerivAt (fun p => a * U₁ p + b * U₂ p) (θ * gA m z p * ka m (Zc z) (Zc l) p) p := fun p hp => by
    refine (((H₁.dU p hp).const_mul (a : ℂ)).add ((H₂.dU p hp).const_mul (b : ℂ))).congr_deriv ?_
    rw [hk]; ring
  have hi : Complex.I ∈ UH := by show 0 < Complex.I.im; simp
  set C : ℂ := U Complex.I - (a * U₁ Complex.I + b * U₂ Complex.I) with hC
  have h1 : EqOn U (fun p => a * U₁ p + b * U₂ p + C) UH :=
    (show IsOpen UH from isOpen_lt continuous_const Complex.continuous_im).eqOn_of_deriv_eq (show Convex ℝ UH from convex_halfSpace_im_gt 0).isPreconnected (fun p hp => (H.dU p hp).differentiableAt.differentiableWithinAt)
      (fun p hp => ((hd p hp).add_const C).differentiableAt.differentiableWithinAt) (fun p hp => by rw [(H.dU p hp).deriv, ((hd p hp).add_const C).deriv]) hi (by simp only [hC]; ring)
  refine ⟨C.im, fun t ht => ?_⟩
  have := UH_bot t
  have h2 := ((((ht.lim H₁).const_mul a).add ((ht.lim H₂).const_mul b))).add_const C.im
  refine tendsto_nhds_unique (ht.lim H) (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [h1 hp]; simp

theorem PerA_eq {m : ℕ} {z l : RV n} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PDA m z l θ ς U) {t₁ t₂ : ℝ} (h1 : PPA m z ς t₁) (h2 : PPA m z ς t₂) :
    PerA m z θ t₁ t₂ l = VV U t₁ - VV U t₂ := by
  obtain ⟨c, hc⟩ := VVA_lin H H (PrA_pd m z l H.θs H.ς1) 1 0 (by simp)
  unfold PerA; rw [hc _ h1, hc _ h2]; ring

theorem PerA_sum {m : ℕ} {z : RV n} {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) {t₁ t₂ : ℝ} (h1 : PPA m z ς t₁) (h2 : PPA m z ς t₂) (l : RV n) :
    PerA m z θ t₁ t₂ l = bpR l fun k => PerA m z θ t₁ t₂ (Pi.single k 1) := by
  classical
  have hP := fun l => PrA_pd m z l hθ hς
  have key : ∀ (a b : ℝ) (l₁ l₂ : RV n), PerA m z θ t₁ t₂ (a • l₁ + b • l₂) = a * PerA m z θ t₁ t₂ l₁ + b * PerA m z θ t₁ t₂ l₂ := fun a b l₁ l₂ => by
    obtain ⟨c, hc⟩ := VVA_lin (hP l₁) (hP l₂) (hP _) a b rfl
    unfold PerA; rw [hc _ h1, hc _ h2]; ring
  let F : RV n →ₗ[ℝ] ℝ :=
    { toFun := PerA m z θ t₁ t₂
      map_add' := fun x y => by simpa using key 1 1 x y
      map_smul' := fun c x => by simpa using key c 0 x 0 }
  have h3 := F.pi_apply_eq_sum_univ l
  simp only [smul_eq_mul] at h3
  show F l = _
  rw [h3]; unfold bpR
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  show F _ = F _
  congr 1; funext j; simp [Pi.single_apply, eq_comm]

/-- positivity is open in the point and the parameter -/
theorem PPA_open {m : ℕ} {z₀ : RV n} {ς t₀ : ℝ} (h : PPA m z₀ ς t₀) : ∀ᶠ q : RV n × ℝ in 𝓝 (z₀, t₀), PPA m q.1 ς q.2 := by
  have h2 : ∀ᶠ q : RV n × ℝ in 𝓝 (z₀, t₀), ∀ k, (q.2 : ℂ) ≠ Zc q.1 k := eventually_all.2 fun k => by
    have h3 : Continuous fun q : RV n × ℝ => (q.2 : ℂ) - Zc q.1 k := by unfold Zc; fun_prop
    filter_upwards [h3.continuousAt.eventually_ne (sub_ne_zero.2 (h.rg k))] with q hq using sub_ne_zero.1 hq
  have h3 : ContinuousAt (fun q : RV n × ℝ => (ς * phA m (Zc q.1) q.2).re) (z₀, t₀) := by
    have h4 : ContinuousAt (fun q : RV n × ℝ => phA m (Zc q.1) q.2) (z₀, t₀) := by
      unfold phA
      have : Continuous fun q : RV n × ℝ => ∏ k, ((q.2 : ℂ) - Zc q.1 k) ^ m := by unfold Zc; fun_prop
      exact this.continuousAt
    exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul h4)
  filter_upwards [h2, h3.eventually (lt_mem_nhds h.ps)] with q g2 g3 using ⟨g2, g3⟩

/-- the parameter may be moved to a near point -/
theorem PPA_move {m : ℕ} {z₀ : RV n} {ς : ℝ} {τ : RV n → ℝ} {S : Set (RV n)} (hz : z₀ ∈ S) (hτ : ContinuousOn τ S) (h : PPA m z₀ ς (τ z₀)) :
    ∀ᶠ z in 𝓝[S] z₀, PPA m z ς (τ z₀) ∧ PPA m z ς (τ z) ∧ ∀ {l : RV n} {θ : ℂ} {U : ℂ → ℂ}, PDA m z l θ ς U → VV U (τ z) = VV U (τ z₀) := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (PPA_open h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z₀ hε), (hτ z₀ hz).eventually_mem (ball_mem_nhds (τ z₀) hε)] with z g1 g2
  have h2 : ∀ t ∈ ball (τ z₀) ε, PPA m z ς t := fun t ht => h1 (z, t) (by
    rw [mem_ball, Prod.dist_eq]; exact max_lt g1 ht)
  exact ⟨h2 _ (mem_ball_self hε), h2 _ g2, fun H => VVA_const H (convex_ball _ _).isPreconnected h2 g2 (mem_ball_self hε)⟩

/-- **The period between two moving positive points is carried along by the dual flat fields.** -/
theorem PerA_const {m : ℕ} {S : Set (RV n)} (hr : S ⊆ RegRA n) (hc : Convex ℝ S) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) {τ₁ τ₂ : RV n → ℝ}
    (c₁ : ContinuousOn τ₁ S) (c₂ : ContinuousOn τ₂ S) (p₁ : ∀ z ∈ S, PPA m z ς (τ₁ z)) (p₂ : ∀ z ∈ S, PPA m z ς (τ₂ z)) {L : RV n → RV n} (hL : RFA (-1) m L S)
    {a b : RV n} (ha : a ∈ S) (hb : b ∈ S) : PerA m a θ (τ₁ a) (τ₂ a) (L a) = PerA m b θ (τ₁ b) (τ₂ b) (L b) := by
  refine hc.isPreconnected.induction₂' (fun a b => PerA m a θ (τ₁ a) (τ₂ a) (L a) = PerA m b θ (τ₁ b) (τ₂ b) (L b)) (fun z₀ h0 => ?_) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) ha hb
  obtain ⟨η, hη, h1⟩ := locA_const (p₁ z₀ h0) (p₂ z₀ h0)
  have h2 : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, |(z₀ + t • (z - z₀)) k - z₀ k| < η := by
    obtain ⟨ε, hε, h3⟩ : ∃ ε > 0, ∀ y ∈ ball z₀ ε, ∀ k, |y k - z₀ k| < η := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun k => by
      have h4 : Continuous fun y : RV n => |y k - z₀ k| := by fun_prop
      exact h4.continuousAt.eventually (gt_mem_nhds (by simpa using hη)))
    filter_upwards [ball_mem_nhds z₀ hε] with z hz t ht
    exact h3 _ ((convex_ball z₀ ε).add_smul_sub_mem (mem_ball_self hε) hz ht)
  filter_upwards [PPA_move h0 c₁ (p₁ z₀ h0), PPA_move h0 c₂ (p₂ z₀ h0), h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h3 hz
  have e0 : z₀ + (0 : ℝ) • (z - z₀) = z₀ := by simp
  have e1 : z₀ + (1 : ℝ) • (z - z₀) = z := by simp
  have P0 := PrA_pd m z₀ (L z₀) hθ hς
  have P1 := PrA_pd m z (L z) hθ hς
  have h4 := h1 (fun t => z₀ + t • (z - z₀)) (fun t => L (z₀ + t • (z - z₀))) (z - z₀) θ (hL.seg hr hc h0 hz) h3 (PrA m z₀ (L z₀) θ) (PrA m z (L z) θ)
    (by simp only [e0]; exact P0) (by simp only [e1]; exact P1) (by simp only [e0]; exact p₁ z₀ h0) (by simp only [e0]; exact p₂ z₀ h0) (by simp only [e1]; exact a1) (by simp only [e1]; exact b1)
  have h5 : PerA m z₀ θ (τ₁ z₀) (τ₂ z₀) (L z₀) = PerA m z θ (τ₁ z) (τ₂ z) (L z) := by
    unfold PerA; rw [a3 P1, b3 P1, h4]
  exact ⟨h5, h5.symm⟩

/-- **The period vector is a flat field.** -/
theorem PerA_flat {m : ℕ} {S : Set (RV n)} (hS : IsOpen S) (hr : S ⊆ RegRA n) (hc : Convex ℝ S) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) {τ₁ τ₂ : RV n → ℝ}
    (c₁ : ContinuousOn τ₁ S) (c₂ : ContinuousOn τ₂ S) (p₁ : ∀ z ∈ S, PPA m z ς (τ₁ z)) (p₂ : ∀ z ∈ S, PPA m z ς (τ₂ z)) {w : RV n → RV n} (hw : RFA 1 m w S)
    {z₀ : RV n} (h0 : z₀ ∈ S) (h : ∀ l, PerA m z₀ θ (τ₁ z₀) (τ₂ z₀) l = bpR l (w z₀)) {z : RV n} (hz : z ∈ S) (l : RV n) : PerA m z θ (τ₁ z) (τ₂ z) l = bpR l (w z) := by
  obtain ⟨L, h3, h4⟩ := rfA_exists (-1) m hS hc hr hz l
  have h5 := RFA.pair hc h4 hw h0 hz
  rw [← h3, h5, ← h, PerA_const hr hc hθ hς c₁ c₂ p₁ p₂ h4 hz h0]

end ANPOS

end partA7

section partA8

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Metric Set Filter Topology ComplexConjugate

namespace ANPOS

open DNPOS

set_option autoImplicit false

variable {n : ℕ}

theorem gA_contc (m : ℕ) (z : RV n) : ContinuousOn (gA m z) cH := by
  intro p hp
  have hs : ∀ a : ℝ, ContinuousWithinAt (fun p : ℂ => (p + a) ^ (1 / 2 : ℂ)) cH p := fun a => by
    have h1 : p + a ∈ cH := by show 0 ≤ (p + a).im; simpa using (show 0 ≤ p.im from hp)
    exact ContinuousWithinAt.comp (g := fun w : ℂ => w ^ (1 / 2 : ℂ)) (f := fun p : ℂ => p + a) (t := cH) (sqrt_cont h1) (by fun_prop : Continuous fun p : ℂ => p + a).continuousWithinAt
      (fun q hq => by show 0 ≤ (q + a).im; simpa using (show 0 ≤ q.im from hq))
  have hk : ∀ k, ContinuousWithinAt (fun p : ℂ => (p - z k) ^ (1 / 2 : ℂ)) cH p := fun k => by
    have := hs (-(z k))
    simpa only [Complex.ofReal_neg, ← sub_eq_add_neg] using this
  have h2 : ContinuousWithinAt (fun p : ℂ => ∏ k, (p - z k) ^ (1 / 2 : ℂ)) cH p := tendsto_finsetProd _ fun k _ => hk k
  exact h2.pow m

/-- **Boundary values as an integral on the real axis.** -/
theorem bdryA_int {m : ℕ} {z : RV n} {θ : ℂ} {H : ℂ → ℂ} (hH : ∀ p ∈ UH, HasDerivAt H (θ * gA m z p) p) {a b : ℝ} (hab : a ≤ b) {va vb : ℝ}
    (la : Tendsto (fun p => (H p).im) (𝓝[UH] (a : ℂ)) (𝓝 va)) (lb : Tendsto (fun p => (H p).im) (𝓝[UH] (b : ℂ)) (𝓝 vb)) :
    vb - va = ∫ t in a..b, (θ * gA m z t).im := by
  let pt : ℝ × ℝ → ℂ := fun q => (q.2 : ℂ) + ((max q.1 0 : ℝ) : ℂ) * Complex.I
  have hpt : Continuous pt := by fun_prop
  have hptm : ∀ q, pt q ∈ cH := fun q => by
    have h1 : (pt q).im = max q.1 0 := by simp [pt]
    show 0 ≤ (pt q).im; rw [h1]; exact le_max_right _ _
  have hF : Continuous fun q : ℝ × ℝ => (θ * gA m z (pt q)).im :=
    Complex.continuous_im.comp (continuous_const.mul ((gA_contc m z).comp_continuous hpt hptm))
  let G : ℝ → ℝ := fun ε => ∫ t in a..b, (θ * gA m z (pt (ε, t))).im
  have hG : Continuous G := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun ε t => (θ * gA m z (pt (ε, t))).im) hF a b
  have h1 : ∀ ε : ℝ, 0 < ε → G ε = (H (b + ε * Complex.I)).im - (H (a + ε * Complex.I)).im := by
    intro ε hε
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (H (t + ε * Complex.I)).im) (fun t ht => ?_) ((hF.comp (Continuous.prodMk_right ε)).intervalIntegrable _ _)
    have h2 : pt (ε, t) = (t : ℂ) + ε * Complex.I := by simp only [pt]; rw [max_eq_left hε.le]
    have h3 : (t : ℂ) + ε * Complex.I ∈ UH := by show 0 < ((t : ℂ) + ε * Complex.I).im; simpa using hε
    rw [h2]
    have h4 : HasDerivAt (fun t : ℝ => (t : ℂ) + ε * Complex.I) 1 t := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const _
    have h5 := (hH _ h3).comp t h4
    rw [mul_one] at h5
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h5
  have h2 : Tendsto G (𝓝[>] 0) (𝓝 (vb - va)) := by
    refine ((lb.comp (up_lim b)).sub (la.comp (up_lim a))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using (h1 ε hε).symm
  have h3 := tendsto_nhds_unique h2 (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [h3]
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [pt]; rw [max_self]; simp

/-- a primitive of the root, and the primitive for `l = z` -/
theorem primA_self (m : ℕ) (z : RV n) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) : ∃ H : ℂ → ℂ, (∀ p ∈ UH, HasDerivAt H (θ * gA m z p) p) ∧
    PDA m z z θ ς (fun p => ((m * n / 2 + 1 : ℝ) : ℂ) * H p - p * (θ * gA m z p)) := by
  obtain ⟨H, hH⟩ := UH_prim (F := fun p => θ * gA m z p) ((gA_diff m z).const_mul θ)
  refine ⟨H, hH, hθ, hς, fun p hp => ?_⟩
  have h1 := ka_self m (z := Zc z) (p := p) (fun k => sub_ne_zero.2 (UH_regA hp z k))
  refine (((hH p hp).const_mul _).sub ((hasDerivAt_id p).mul ((gA_dp m z hp).const_mul θ))).congr_deriv ?_
  unfold kpA at h1
  push_cast; simp only [id]
  linear_combination (-(θ * gA m z p)) * h1

theorem PPA.real {m : ℕ} {z : RV n} {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) {t : ℝ} (h : PPA m z ς t) : (θ * gA m z t).im = 0 := by
  have h1 : (θ * gA m z t) ^ 2 = ς * phA m (Zc z) t := by rw [mul_pow, gA_sq, hθ]
  have h2 := h.ps
  have h3 : (phA m (Zc z) t).im = 0 := by
    have := phA_conj m z t; rw [Complex.conj_ofReal] at this; exact Complex.conj_eq_iff_im.1 this.symm
  rw [← h1] at h2
  have h4 : ((θ * gA m z t) ^ 2).im = 0 := by rw [h1]; simp [h3]
  rw [pow_two, Complex.mul_im] at h4
  rw [pow_two, Complex.mul_re] at h2
  by_contra h5
  have h6 : (θ * gA m z t).re = 0 := by
    have : (θ * gA m z t).re * (θ * gA m z t).im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right h5
  rw [h6] at h2; nlinarith [sq_nonneg (θ * gA m z t).im]

/-- **The flat function of a period field.** -/
theorem flatA_int {m : ℕ} {z : RV n} {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) {t₁ t₂ : ℝ} (h1 : PPA m z ς t₁) (h2 : PPA m z ς t₂) (h : t₂ ≤ t₁) :
    PerA m z θ t₁ t₂ z = (m * n / 2 + 1) * ∫ t in t₂..t₁, (θ * gA m z t).im := by
  obtain ⟨H, hH, hP⟩ := primA_self m z hθ hς
  set κ : ℝ := m * n / 2 + 1 with hκ
  have hκ0 : κ ≠ 0 := by positivity
  set U : ℂ → ℂ := fun p => (κ : ℂ) * H p - p * (θ * gA m z p) with hU
  have hv : ∀ t, PPA m z ς t → Tendsto (fun p => (H p).im) (𝓝[UH] (t : ℂ)) (𝓝 (VV U t / κ)) := fun t ht => by
    have h1 := ht.lim hP
    have h2 : Tendsto (fun p : ℂ => (p * (θ * gA m z p)).im) (𝓝[UH] (t : ℂ)) (𝓝 0) := by
      have h3 : ContinuousWithinAt (fun p : ℂ => (p * (θ * gA m z p)).im) cH t :=
        Complex.continuous_im.continuousAt.comp_continuousWithinAt (continuousWithinAt_id.mul (continuousWithinAt_const.mul (gA_contc m z t (by simp [cH]))))
      have h4 : ((t : ℂ) * (θ * gA m z t)).im = 0 := by rw [Complex.im_ofReal_mul, ht.real hθ, mul_zero]
      have h5 := h3.tendsto.mono_left (nhdsWithin_mono (t : ℂ) (fun p hp => (show 0 < p.im from hp).le : UH ⊆ cH))
      simp only [h4] at h5; exact h5
    have h6 := (h1.add h2).div_const κ
    rw [add_zero] at h6
    refine h6.congr fun p => ?_
    simp only [hU]; rw [Complex.sub_im, Complex.im_ofReal_mul]; field_simp; ring
  rw [PerA_eq hP h1 h2, ← bdryA_int hH h (hv _ h2) (hv _ h1)]; field_simp

theorem gA_nsq (m : ℕ) (z : RV n) (t : ℝ) : ‖gA m z t‖ ^ 2 = (∏ k, |t - z k|) ^ m := by
  rw [← norm_pow, gA_sq]
  unfold phA
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [norm_pow, ← Real.norm_eq_abs, ← Complex.norm_real]; simp only [Zc]; push_cast; rfl

/-- a bound of the root -/
theorem gA_bd (m : ℕ) {M : ℝ} (hM : 1 ≤ M) {z : RV n} (hz : ∀ k, |z k| ≤ M) {t : ℝ} (ht : |t| ≤ 2 * M) : ‖gA m z t‖ ≤ (3 * M) ^ (n * m) := by
  have h1 : ∏ k, |t - z k| ≤ (3 * M) ^ n := by
    calc _ ≤ ∏ _k : Fin n, (3 * M) := by
          gcongr with k; have := abs_sub t (z k); linarith [hz k]
      _ = _ := by simp
  have h2 : ‖gA m z t‖ ^ 2 ≤ (3 * M) ^ (n * m) := by
    rw [gA_nsq, pow_mul]; exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _) h1 m
  have h3 : (1 : ℝ) ≤ (3 * M) ^ (n * m) := one_le_pow₀ (by linarith)
  by_contra h8
  push Not at h8
  nlinarith

theorem gA_low {m : ℕ} {z : RV n} {t c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : c ≤ ∏ k, |t - z k|) : c ^ m ≤ ‖gA m z t‖ := by
  have h1 : c ^ m ≤ ‖gA m z t‖ ^ 2 := by rw [gA_nsq m z]; exact pow_le_pow_left₀ hc h m
  have h2 : (c ^ m) ^ 2 ≤ c ^ m := by
    have h3 : c ^ m ≤ 1 := pow_le_one₀ hc hc1
    have h4 : 0 ≤ c ^ m := pow_nonneg hc m
    nlinarith
  exact le_of_abs_le (abs_le_of_sq_le_sq (h2.trans h1) (norm_nonneg _))

/-- the open chamber in coordinates -/
def ChA (n : ℕ) : Set (RV n) := {z | ∀ i j, i < j → z j < z i}

/-- `t` lies below exactly the first `c` coordinates -/
structure CutA (z : RV n) (c : ℕ) (t : ℝ) : Prop where
  up : ∀ i : Fin n, i.val < c → t < z i
  dn : ∀ i : Fin n, c ≤ i.val → z i < t

theorem gA_cut (m : ℕ) {z : RV n} {c : ℕ} (hc : c ≤ n) {t : ℝ} (h : CutA z c t) : ∃ r : ℝ, 0 < r ∧ gA m z t = (Complex.I ^ c) ^ m * (r : ℂ) := by
  classical
  let ρ : Fin n → ℝ := fun k => Real.sqrt |t - z k|
  have hk : ∀ k : Fin n, ((t : ℂ) - z k) ^ (1 / 2 : ℂ) = (if k.val < c then Complex.I else 1) * (ρ k : ℂ) ∧ 0 < ρ k := by
    intro k
    split_ifs with h1
    · have h2 := h.up k h1
      have h3 : |t - z k| = z k - t := by rw [abs_of_neg (by linarith)]; ring
      refine ⟨?_, Real.sqrt_pos.2 (by rw [h3]; linarith)⟩
      have e1 : (t : ℂ) - z k = -((z k - t : ℝ) : ℂ) := by push_cast; ring
      rw [e1, half_neg (by linarith)]
      simp only [ρ]; rw [h3]
    · have h2 := h.dn k (not_lt.1 h1)
      have h3 : |t - z k| = t - z k := abs_of_pos (by linarith)
      refine ⟨?_, Real.sqrt_pos.2 (by rw [h3]; linarith)⟩
      have e1 : (t : ℂ) - z k = ((t - z k : ℝ) : ℂ) := by push_cast; ring
      rw [e1, DNPOS.half_pos (by linarith)]
      simp only [ρ]; rw [h3]; ring
  refine ⟨(∏ k, ρ k) ^ m, pow_pos (Finset.prod_pos fun k _ => (hk k).2) m, ?_⟩
  unfold gA
  rw [Finset.prod_congr rfl fun k _ => (hk k).1, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hcard : (Finset.univ.filter fun k : Fin n => k.val < c).card = c := by
    rw [Fin.card_filter_val_lt, min_eq_right hc]
  rw [hcard]; push_cast; rw [mul_pow]

theorem CutA.pp {m : ℕ} (hm : Odd m) {z : RV n} {c : ℕ} (hc : c ≤ n) {t : ℝ} (h : CutA z c t) {ς : ℝ} (hς : ς * (-1) ^ c = 1) : PPA m z ς t := by
  obtain ⟨r, hr, hg⟩ := gA_cut m hc h
  refine ⟨fun k hk => ?_, ?_⟩
  · have h1 : t = z k := by simp only [Zc] at hk; exact_mod_cast hk
    rcases lt_or_ge k.val c with h3 | h3
    · have := h.up k h3; linarith
    · have := h.dn k h3; linarith
  · rw [← gA_sq, hg, mul_pow, I_sq_pow hm]
    have : (ς : ℂ) * ((((-1 : ℝ) ^ c : ℝ) : ℂ) * (r : ℂ) ^ 2) = ((ς * (-1) ^ c * r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re, hς]; positivity

/-- the sign on a negative interval -/
theorem negA_sign {m : ℕ} (hm : Odd m) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) {c : ℕ} (hc : c ≤ n) (hς : ς * (-1) ^ c = -1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ (z : RV n) (t : ℝ), CutA z c t → s * (θ * gA m z t).im = ‖gA m z t‖ := by
  have h1 : (θ * (Complex.I ^ c) ^ m) ^ 2 = Complex.I ^ 2 := by
    rw [mul_pow, I_sq_pow hm, hθ, Complex.I_sq, ← Complex.ofReal_mul, hς]; simp
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → θ * (Complex.I ^ c) ^ m = s * Complex.I → ∀ (z : RV n) (t : ℝ), CutA z c t → s * (θ * gA m z t).im = ‖gA m z t‖ := by
    intro s hs hI z t h
    obtain ⟨r, hr, hg⟩ := gA_cut m hc h
    rw [hg, ← mul_assoc, hI, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have : ((s : ℂ) * Complex.I * r).im = s * r := by simp
    rw [this]; rcases hs with h | h <;> rw [h] <;> ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact ⟨1, Or.inl rfl, key 1 (Or.inl rfl) (by rw [h]; simp)⟩
  · exact ⟨-1, Or.inr rfl, key (-1) (Or.inr rfl) (by rw [h]; simp)⟩

theorem gA_zero {m : ℕ} (hm : m ≠ 0) (z : RV n) (k : Fin n) : gA m z (z k) = 0 := by
  unfold gA
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [sub_self, Complex.zero_cpow (by norm_num)]), zero_pow hm]

/-- **The integrand on an interval that contains one negative gap.** -/
theorem gapA_sign {m : ℕ} (hm : Odd m) {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) {j k : Fin n} (hjk : k.val = j.val + 1) (hς : ς * (-1) ^ j.val = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ ChA n, ∀ t₁ t₂, CutA z j.val t₁ → CutA z (j.val + 2) t₂ → ∀ t ∈ Icc t₂ t₁,
      0 ≤ s * (θ * gA m z t).im ∧ (t ∈ Icc (z k) (z j) → s * (θ * gA m z t).im = ‖gA m z t‖) := by
  have hj2 : j.val + 2 ≤ n := by have := k.2; omega
  obtain ⟨s, hs, h⟩ := negA_sign (n := n) hm hθ (c := j.val + 1) (by omega) (by rw [pow_succ]; linarith)
  refine ⟨s, hs, fun z hz t₁ t₂ h1 h2 t ht => ?_⟩
  have hzz : z k < z j := hz j k (Fin.lt_def.2 (by omega))
  have up : ∀ i : Fin n, i.val < j.val → t < z i := fun i hi => ht.2.trans_lt (h1.up i hi)
  have dn : ∀ i : Fin n, j.val + 2 ≤ i.val → z i < t := fun i hi => (h2.dn i hi).trans_le ht.1
  have ej : ∀ i : Fin n, i.val = j.val → i = j := fun i hi => Fin.ext hi
  have ek : ∀ i : Fin n, i.val = j.val + 1 → i = k := fun i hi => Fin.ext (by omega)
  have zj : (θ * gA m z (z j)).im = 0 := by rw [gA_zero hm.pos.ne']; simp
  have zk : (θ * gA m z (z k)).im = 0 := by rw [gA_zero hm.pos.ne']; simp
  have a1 : t < z k → (θ * gA m z t).im = 0 := fun h3 => by
    have : CutA z (j.val + 2) t := ⟨fun i hi => by
      rcases lt_trichotomy i.val j.val with h4 | h4 | h4
      · exact up i h4
      · rw [ej i h4]; linarith
      · rw [ek i (by omega)]; exact h3, dn⟩
    exact (this.pp hm hj2 (ς := ς) (by rw [pow_add]; linarith)).real hθ
  have a2 : z j < t → (θ * gA m z t).im = 0 := fun h3 => by
    have : CutA z j.val t := ⟨up, fun i hi => by
      rcases Nat.lt_or_ge i.val (j.val + 2) with h4 | h4
      · rcases Nat.lt_or_ge i.val (j.val + 1) with h5 | h5
        · rw [ej i (by omega)]; exact h3
        · rw [ek i (by omega)]; linarith
      · exact dn i h4⟩
    exact (this.pp hm (by omega) hς).real hθ
  have a3 : t ∈ Icc (z k) (z j) → s * (θ * gA m z t).im = ‖gA m z t‖ := fun h3 => by
    rcases h3.1.eq_or_lt with h4 | h4
    · rw [← h4, zk, gA_zero hm.pos.ne']; simp
    rcases h3.2.eq_or_lt with h5 | h5
    · rw [h5, zj, gA_zero hm.pos.ne']; simp
    refine h z t ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge i.val j.val with h6 | h6
      · exact up i h6
      · rw [ej i (by omega)]; exact h5
    · rcases Nat.lt_or_ge i.val (j.val + 2) with h6 | h6
      · rw [ek i (by omega)]; exact h4
      · exact dn i h6
  refine ⟨?_, a3⟩
  rcases lt_or_ge t (z k) with h3 | h3
  · rw [a1 h3, mul_zero]
  rcases lt_or_ge (z j) t with h4 | h4
  · rw [a2 h4, mul_zero]
  rw [a3 ⟨h3, h4⟩]; exact norm_nonneg _

theorem imA_cont (m : ℕ) (z : RV n) (θ : ℂ) : Continuous (fun t : ℝ => (θ * gA m z t).im) := by
  refine Complex.continuous_im.comp (continuous_const.mul ((gA_contc m z).comp_continuous Complex.continuous_ofReal fun t => by simp [cH]))

theorem ChA_reg : ChA n ⊆ RegRA n := fun z hz j k hjk => by
  rcases lt_or_gt_of_ne hjk with h | h
  · have := hz j k h; exact fun h => by linarith
  · have := hz k j h; exact fun h => by linarith

theorem ChA_open : IsOpen (ChA n) := by
  have : ChA n = ⋂ i, ⋂ j, {z : RV n | i < j → z j < z i} := by ext; simp [ChA]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i < j
  · simp only [h, true_imp_iff]
    exact isOpen_lt (continuous_apply j) (continuous_apply i)
  · simp [h]

theorem ChA_convex : Convex ℝ (ChA n) := by
  intro x hx y hy a b ha hb hab i j hij
  have h1 := hx i j hij
  have h3 := hy i j hij
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · subst h; have : b = 1 := by linarith
    subst this; linarith
  · nlinarith [mul_pos h (sub_pos.2 h1), mul_nonneg hb (sub_pos.2 h3).le]

theorem v0A_mem : v0 n ∈ ChA n := fun i j h => v0_lt h

/-- the closed chamber -/
def ChCA (n : ℕ) : Set (RV n) := {z | ∀ i j, i < j → z j ≤ z i}

theorem ChCA_add {y : RV n} (hy : y ∈ ChCA n) {ε : ℝ} (hε : 0 < ε) : y + ε • v0 n ∈ ChA n := fun i j h => by
  have h1 := hy i j h
  have h3 := mul_lt_mul_of_pos_left (v0_lt h) hε
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

theorem ChA_sub : ChA n ⊆ ChCA n := fun z hz i j h => (hz i j h).le

theorem ChA_ray {x : RV n} (hx : x ∈ ChA n) {t : ℝ} (ht : 0 ≤ t) : x + t • v0 n ∈ ChA n := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]; simpa using hx
  · exact ChCA_add (ChA_sub hx) h

/-- the connection form is positive in positive directions -/
theorem OA_pos {m : ℕ} {z ξ : RV n} (hz : z ∈ ChA n) (hξ : ξ ∈ ChA n) (W : RV n) : 0 ≤ bpR W (OA m z ξ W) := by
  classical
  let F : Fin n → Fin n → ℝ := fun k j => W k * (if j = k then 0 else (m / 2) * ((ξ k - ξ j) / (z k - z j) * (W k - W j)))
  have h1 : bpR W (OA m z ξ W) = ∑ k, ∑ j, F k j := by unfold bpR OA; simp only [Finset.mul_sum, F]
  have h2 : ∀ k j, 0 ≤ F k j + F j k := by
    intro k j
    by_cases h : j = k
    · subst h; simp [F]
    · have h' : ¬ k = j := fun h3 => h h3.symm
      simp only [F, ite_eq_right h, ite_eq_right h']
      have e1 : (ξ j - ξ k) / (z j - z k) = (ξ k - ξ j) / (z k - z j) := by rw [← neg_sub (ξ k), ← neg_sub (z k), neg_div_neg_eq]
      have p1 : 0 ≤ (ξ k - ξ j) / (z k - z j) := by
        rcases lt_or_gt_of_ne h with h3 | h3
        · exact div_nonneg_of_nonpos (by linarith [hξ j k h3]) (by linarith [hz j k h3])
        · exact div_nonneg (by linarith [hξ k j h3]) (by linarith [hz k j h3])
      rw [e1]
      have hm : (0 : ℝ) ≤ m / 2 := by positivity
      have := mul_nonneg hm (mul_nonneg p1 (sq_nonneg (W k - W j)))
      nlinarith
  have h3 : 0 ≤ ∑ k, ∑ j, (F k j + F j k) := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => h2 k j
  simp only [Finset.sum_add_distrib] at h3
  rw [Finset.sum_comm (f := fun k j => F j k)] at h3
  rw [h1]; linarith

/-- the length grows along positive directions -/
theorem RFA.grow {m : ℕ} {w : RV n → RV n} (H : RFA 1 m w (ChA n)) {x : RV n} (hx : x ∈ ChA n) : bpR (w x) (w x) ≤ bpR (w (x + v0 n)) (w (x + v0 n)) := by
  let γ : ℝ → RV n := fun t => x + t • v0 n
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ChA n := fun t ht => ChA_ray hx ht.1
  have hγd : ∀ t, HasDerivAt γ (v0 n) t := fun t => by
    have := ((hasDerivAt_id t).smul_const (v0 n)).const_add x
    simpa [γ] using this
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => bpR (w (γ t)) (w (γ t))) (2 * bpR (w (γ t)) (OA m (γ t) (v0 n) (w (γ t)))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => bpR (w (γ t)) (w (γ t))) (∑ k, ((1 * OA m (γ t) (v0 n) (w (γ t)) k) * w (γ t) k + w (γ t) k * (1 * OA m (γ t) (v0 n) (w (γ t)) k))) t :=
      HasDerivAt.fun_sum fun k _ => (H.along (hγ t ht) (hγd t) k).mul (H.along (hγ t ht) (hγd t) k)
    refine h1.congr_deriv ?_
    unfold bpR; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hmono : MonotoneOn (fun t => bpR (w (γ t)) (w (γ t))) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t (interior_subset ht)).deriv]
    exact mul_nonneg zero_le_two (OA_pos (hγ t (interior_subset ht)) v0A_mem _)
  have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simpa [γ] using this

/-- **A flat function is Lipschitz near each point of the closed chamber.** -/
theorem ffA_lip {m : ℕ} {w : RV n → RV n} (H : RFA 1 m w (ChA n)) (hs : ∀ z ∈ ChA n, ∑ k, w z k = 0) {y : RV n} (hy : y ∈ ChCA n) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ x ∈ ball y ε ∩ ChA n, ∀ x' ∈ ball y ε ∩ ChA n, |fR w x' - fR w x| ≤ C * ‖x' - x‖ := by
  have hyv : y + v0 n ∈ ChA n := by simpa using ChCA_add hy one_pos
  have hc : ContinuousAt (fun x => bpR (w (x + v0 n)) (w (x + v0 n))) y := by
    have h1 : ContinuousAt (fun x => w (x + v0 n)) y := ContinuousAt.comp_of_eq (g := w) (H.cont hyv) (continuous_id.add continuous_const).continuousAt rfl
    unfold bpR
    exact tendsto_finsetSum _ fun k _ => ((continuousAt_pi.1 h1 k).mul (continuousAt_pi.1 h1 k))
  set B := bpR (w (y + v0 n)) (w (y + v0 n)) + 1 with hB
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually (gt_mem_nhds (lt_add_one _)))
  have hBx : ∀ x ∈ ball y ε ∩ ChA n, ∀ k, |w x k| ≤ B + 1 := by
    intro x hx k
    have h2 := (H.grow hx.2).trans (h1 x hx.1).le
    have h3 : w x k * w x k ≤ bpR (w x) (w x) := Finset.single_le_sum (f := fun k => w x k * w x k) (fun i _ => mul_self_nonneg _) (Finset.mem_univ k)
    rw [← abs_mul_abs_self] at h3
    nlinarith [abs_nonneg (w x k), sq_nonneg (|w x k| - 1)]
  have hB0 : 0 ≤ B + 1 := by
    have : 0 ≤ bpR (w (y + v0 n)) (w (y + v0 n)) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    linarith
  have hn : (0 : ℝ) ≤ (m * n / 2 + 1) := by positivity
  refine ⟨ε, hε, (m * n / 2 + 1) * (n * (B + 1)), mul_nonneg hn (mul_nonneg (Nat.cast_nonneg n) hB0), fun x hx x' hx' => ?_⟩
  let γ : ℝ → RV n := fun t => x + t • (x' - x)
  have hcv : Convex ℝ (ball y ε ∩ ChA n) := (convex_ball y ε).inter ChA_convex
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball y ε ∩ ChA n := fun t ht => hcv.add_smul_sub_mem hx hx' ht
  have h4 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => fR w (γ t)) (f' := fun t => (m * n / 2 + 1) * bpR (x' - x) (w (γ t))) (C := (m * n / 2 + 1) * (n * (B + 1)) * ‖x' - x‖)
    (fun t ht => (H.grad ChA_reg (hγ t ht).2 (rline x x' t) (hs _ (hγ t ht).2)).hasDerivWithinAt) (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hn
      unfold bpR
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _k : Fin n, ‖x' - x‖ * (B + 1) := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x' - x) k) (hBx _ (hγ t ⟨ht.1, ht.2.le⟩) k) (abs_nonneg _) (norm_nonneg _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  simpa [γ, Real.norm_eq_abs] using h4

theorem neA_bot {y : RV n} (hy : y ∈ ChCA n) : (𝓝[ChA n] y).NeBot := ne_bot_ray fun e he => ChCA_add hy he

/-- a limit exists at each point of the closed chamber -/
theorem ffA_lim {m : ℕ} {w : RV n → RV n} (H : RFA 1 m w (ChA n)) (hs : ∀ z ∈ ChA n, ∑ k, w z k = 0) {y : RV n} (hy : y ∈ ChCA n) : ∃ a, Tendsto (fR w) (𝓝[ChA n] y) (𝓝 a) := by
  obtain ⟨ε, hε, C, hC, h1⟩ := ffA_lip H hs hy
  have hb : (𝓝[ChA n] y).NeBot := neA_bot hy
  have hL : LipschitzOnWith ⟨C, hC⟩ (fR w) (ball y ε ∩ ChA n) := LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => by
    rw [Real.dist_eq, dist_eq_norm]; exact h1 x' hx' x hx
  obtain ⟨g, hg, hgE⟩ := hL.extend_real
  refine ⟨g y, (hg.continuous.tendsto y).mono_left nhdsWithin_le_nhds |>.congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hε), self_mem_nhdsWithin] with x h2 h3 using (hgE ⟨h2, h3⟩).symm

end ANPOS

end partA8

section partA9

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Metric Set Filter Topology ComplexConjugate

namespace ANPOS

open DNPOS

set_option autoImplicit false

variable {n : ℕ}

theorem CutA.btw {z : RV n} {c : ℕ} {a b t : ℝ} (ha : CutA z c a) (hb : CutA z c b) (ht : t ∈ uIcc a b) : CutA z c t := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at ht
    exact ⟨fun i hi => ht.2.trans_lt (hb.up i hi), fun i hi => (ha.dn i hi).trans_le ht.1⟩
  · rw [uIcc_of_ge h] at ht
    exact ⟨fun i hi => ht.2.trans_lt (ha.up i hi), fun i hi => (hb.dn i hi).trans_le ht.1⟩

theorem VVA_cut {m : ℕ} (hm : Odd m) {z l : RV n} {θ : ℂ} {ς : ℝ} {U : ℂ → ℂ} (H : PDA m z l θ ς U) {c : ℕ} (hc : c ≤ n) (hς : ς * (-1) ^ c = 1) {a b : ℝ} (ha : CutA z c a) (hb : CutA z c b) :
    VV U a = VV U b :=
  VVA_const H isPreconnected_uIcc (fun _ ht => (ha.btw hb ht).pp hm hc hς) left_mem_uIcc right_mem_uIcc

theorem ChA.le {z : RV n} (hz : z ∈ ChA n) {i j : Fin n} (h : i ≤ j) : z j ≤ z i := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (hz i j h).le

/-- a continuous parameter just above `z_j` -/
theorem cutA1 (j : Fin n) : ∃ τ : RV n → ℝ, Continuous τ ∧ ∀ z ∈ ChA n, CutA z j.val (τ z) := by
  by_cases h : 0 < j.val
  · let j' : Fin n := ⟨j.val - 1, by omega⟩
    refine ⟨fun z => (z j' + z j) / 2, by fun_prop, fun z hz => ?_⟩
    have h1 : z j < z j' := hz j' j (Fin.lt_def.2 (by simp [j']; omega))
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := ChA.le hz (show i ≤ j' from Fin.le_def.2 (by simp [j']; omega)); linarith
    · have := ChA.le hz (Fin.le_def.2 hi : j ≤ i); linarith
  · refine ⟨fun z => z j + 1, by fun_prop, fun z hz => ⟨fun i hi => by omega, fun i hi => ?_⟩⟩
    have := ChA.le hz (Fin.le_def.2 hi : j ≤ i); linarith

/-- a continuous parameter just below `z_k` -/
theorem cutA2 (k : Fin n) : ∃ τ : RV n → ℝ, Continuous τ ∧ ∀ z ∈ ChA n, CutA z (k.val + 1) (τ z) := by
  have hup : ∀ z ∈ ChA n, ∀ i : Fin n, i.val < k.val + 1 → z k ≤ z i := fun z hz i hi => ChA.le hz (Fin.le_def.2 (by omega))
  by_cases h : k.val + 1 < n
  · let k' : Fin n := ⟨k.val + 1, h⟩
    refine ⟨fun z => (z k' + z k) / 2, by fun_prop, fun z hz => ?_⟩
    have h1 : z k' < z k := hz k k' (Fin.lt_def.2 (by simp [k']))
    refine ⟨fun i hi => by have := hup z hz i hi; linarith, fun i hi => ?_⟩
    have := ChA.le hz (Fin.le_def.2 hi : k' ≤ i); linarith
  · refine ⟨fun z => z k - 1, by fun_prop, fun z hz => ⟨fun i hi => by have := hup z hz i hi; linarith, fun i hi => ?_⟩⟩
    have := i.2; omega

theorem PerA_one {m : ℕ} {z : RV n} {θ : ℂ} {ς : ℝ} (hθ : θ ^ 2 = (ς : ℂ)) (hς : ς = 1 ∨ ς = -1) {t₁ t₂ : ℝ} (h1 : PPA m z ς t₁) (h2 : PPA m z ς t₂) :
    PerA m z θ t₁ t₂ (fun _ => 1) = 0 := by
  have hP : PDA m z (fun _ => 1) θ ς (fun p => -(θ * gA m z p)) := ⟨hθ, hς, fun p hp => by
    refine (((gA_dp m z hp).const_mul θ).neg).congr_deriv ?_
    have : ka m (Zc z) (Zc fun _ => 1) p = -La m (Zc z) p := by
      unfold ka va La Zc; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [this]; ring⟩
  have hv : ∀ t, PPA m z ς t → VV (fun p => -(θ * gA m z p)) t = 0 := fun t ht => by
    have := UH_bot t
    refine tendsto_nhds_unique (ht.lim hP) ?_
    have h3 : ContinuousWithinAt (fun p : ℂ => (-(θ * gA m z p)).im) cH t :=
      Complex.continuous_im.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul (gA_contc m z t (by simp [cH]))).neg
    have h4 : (-(θ * gA m z t)).im = 0 := by rw [Complex.neg_im, ht.real hθ, neg_zero]
    have h5 := h3.tendsto.mono_left (nhdsWithin_mono (t : ℂ) (fun p hp => (show 0 < p.im from hp).le : UH ⊆ cH))
    simp only [h4] at h5; exact h5
  rw [PerA_eq hP h1 h2, hv _ h1, hv _ h2, sub_zero]

/-- **The period field of the gap between `z_k` and `z_j`, `k = j + 1`.** -/
theorem gapA_field {m : ℕ} (hm : Odd m) {j k : Fin n} (hjk : k.val = j.val + 1) : ∃ w : RV n → RV n, RFA 1 m w (ChA n) ∧
    ∀ z ∈ ChA n, ∀ t₁ t₂, CutA z j.val t₁ → CutA z (j.val + 2) t₂ → ∀ l, PerA m z (th j.val) t₁ t₂ l = bpR l (w z) := by
  classical
  obtain ⟨τ₁, c₁, h₁⟩ := cutA1 j
  obtain ⟨τ₂, c₂, h₂⟩ := cutA2 k
  have e : k.val + 1 = j.val + 2 := by omega
  have hj : j.val ≤ n := j.2.le
  have hj2 : j.val + 2 ≤ n := by have := k.2; omega
  simp only [e] at h₂
  have p₁ : ∀ z ∈ ChA n, PPA m z (sg j.val) (τ₁ z) := fun z hz => (h₁ z hz).pp hm hj (sg_mul _)
  have p₂ : ∀ z ∈ ChA n, PPA m z (sg j.val) (τ₂ z) := fun z hz => (h₂ z hz).pp hm hj2 (sg_two _)
  obtain ⟨w, h1, h2⟩ := rfA_exists 1 m ChA_open ChA_convex ChA_reg (v0A_mem (n := n)) (fun i => PerA m (v0 n) (th j.val) (τ₁ (v0 n)) (τ₂ (v0 n)) (Pi.single i 1))
  refine ⟨w, h2, fun z hz t₁ t₂ g1 g2 l => ?_⟩
  rw [← PerA_flat ChA_open ChA_reg ChA_convex (th_sq j.val) (sg_one j.val) c₁.continuousOn c₂.continuousOn p₁ p₂ h2 v0A_mem (fun l => by
    rw [h1]; exact PerA_sum (th_sq j.val) (sg_one j.val) (p₁ _ v0A_mem) (p₂ _ v0A_mem) l) hz l]
  have hP := PrA_pd m z l (th_sq j.val) (sg_one j.val)
  unfold PerA
  rw [VVA_cut hm hP hj (sg_mul _) g1 (h₁ z hz), VVA_cut hm hP hj2 (sg_two _) g2 (h₂ z hz)]

/-- the period property of the gap `i` -/
def GapA (m : ℕ) (i : Fin n) (w : RV n → RV n) : Prop :=
  ∀ z ∈ ChA n, ∀ t₁ t₂, CutA z i.val t₁ → CutA z (i.val + 2) t₂ → ∀ l, PerA m z (th i.val) t₁ t₂ l = bpR l (w z)

theorem GapA.sum0 {m : ℕ} (hm : Odd m) {j k : Fin n} (hjk : k.val = j.val + 1) {w : RV n → RV n} (hw : GapA m j w) : ∀ z ∈ ChA n, ∑ i, w z i = 0 := fun z hz => by
  obtain ⟨τ₁, c₁, h₁⟩ := cutA1 j
  obtain ⟨τ₂, c₂, h₂⟩ := cutA2 k
  have e : k.val + 1 = j.val + 2 := by omega
  have hj2 : j.val + 2 ≤ n := by have := k.2; omega
  simp only [e] at h₂
  have h1 := hw z hz _ _ (h₁ z hz) (h₂ z hz) (fun _ => 1)
  rw [PerA_one (th_sq _) (sg_one _) ((h₁ z hz).pp hm j.2.le (sg_mul _)) ((h₂ z hz).pp hm hj2 (sg_two _))] at h1
  simpa [bpR] using h1.symm

/-- **Upper bound of the period of a gap.** -/
theorem gapA_up {m : ℕ} (hm : Odd m) {j k : Fin n} (hjk : k.val = j.val + 1) {z : RV n} (hz : z ∈ ChA n) {M : ℝ} (hM : 1 ≤ M) (hzM : ∀ i, |z i| ≤ M) {t₁ t₂ : ℝ} (g1 : CutA z j.val t₁) (g2 : CutA z (j.val + 2) t₂) :
    |PerA m z (th j.val) t₁ t₂ z| ≤ (m * n / 2 + 1) * ((3 * M) ^ (n * m) * (z j - z k)) := by
  have hj : j.val ≤ n := j.2.le
  have hj2 : j.val + 2 ≤ n := by have := k.2; omega
  have hP := PrA_pd m z z (th_sq j.val) (sg_one j.val)
  have hkj : z k < z j := hz j k (Fin.lt_def.2 (by omega))
  have a1 : z j < t₁ := g1.dn j le_rfl
  have a2 : t₂ < z k := g2.up k (by omega)
  set K := (3 * M) ^ (n * m) with hK
  have hK0 : 0 ≤ K := by positivity
  have hκ : (0 : ℝ) ≤ m * n / 2 + 1 := by positivity
  let E : ℝ → ℝ := fun δ => (m * n / 2 + 1) * (K * ((z j + δ * (t₁ - z j)) - (z k - δ * (z k - t₂))))
  have hE : Tendsto E (𝓝[>] 0) (𝓝 ((m * n / 2 + 1) * (K * (z j - z k)))) := by
    have h1 : Continuous E := by fun_prop
    have h2 := h1.tendsto 0
    simp only [E, zero_mul, add_zero, sub_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hE ?_
  have hsm : ∀ᶠ δ : ℝ in 𝓝[>] 0, z j + δ * (t₁ - z j) < 2 * M := by
    have h1 : Continuous fun δ : ℝ => z j + δ * (t₁ - z j) := by fun_prop
    refine (h1.continuousAt.eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    have := (le_abs_self (z j)).trans (hzM j); simp only [zero_mul, add_zero]; linarith
  have hsm' : ∀ᶠ δ : ℝ in 𝓝[>] 0, -(2 * M) < z k - δ * (z k - t₂) := by
    have h1 : Continuous fun δ : ℝ => z k - δ * (z k - t₂) := by fun_prop
    refine (h1.continuousAt.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    have := (abs_le.1 (hzM k)).1; simp only [zero_mul, sub_zero]; linarith
  filter_upwards [hsm, hsm', Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with δ h1 h1' h2
  set u₁ := z j + δ * (t₁ - z j) with hu₁
  set u₂ := z k - δ * (z k - t₂) with hu₂
  have b1 : z j < u₁ := by have := mul_pos h2.1 (sub_pos.2 a1); linarith
  have b2 : u₁ ≤ t₁ := by nlinarith [h2.2]
  have b3 : u₂ < z k := by have := mul_pos h2.1 (sub_pos.2 a2); linarith
  have b4 : t₂ ≤ u₂ := by nlinarith [h2.2]
  have c1 : CutA z j.val u₁ := ⟨fun i hi => b2.trans_lt (g1.up i hi), fun i hi => (ChA.le hz (Fin.le_def.2 hi : j ≤ i)).trans_lt b1⟩
  have c2 : CutA z (j.val + 2) u₂ := ⟨fun i hi => b3.trans_le (ChA.le hz (Fin.le_def.2 (by omega))), fun i hi => (g2.dn i hi).trans_le b4⟩
  have h3 : PerA m z (th j.val) t₁ t₂ z = PerA m z (th j.val) u₁ u₂ z := by
    unfold PerA; rw [VVA_cut hm hP hj (sg_mul _) g1 c1, VVA_cut hm hP hj2 (sg_two _) g2 c2]
  rw [h3, flatA_int (th_sq _) (sg_one _) (c1.pp hm hj (sg_mul _)) (c2.pp hm hj2 (sg_two _)) (by linarith), abs_mul, abs_of_nonneg hκ]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u₂) (b := u₁) (f := fun t : ℝ => (th j.val * gA m z t).im) (C := K) (fun t ht => by
    rw [uIoc_of_le (by linarith)] at ht
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, th_norm, one_mul]
    exact gA_bd m hM hzM (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  rwa [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ u₁ - u₂ by linarith)] at h4

/-- **The flat function of a gap field tends to `0` at the wall `x_j = x_k`.** -/
theorem gapA_wall {m : ℕ} (hm : Odd m) {j k : Fin n} (hjk : k.val = j.val + 1) {w : RV n → RV n} (hw : GapA m j w) {y : RV n} (hyj : y j = y k) :
    Tendsto (fR w) (𝓝[ChA n] y) (𝓝 0) := by
  obtain ⟨M, hM, h1⟩ := bd_near y
  have hg : Tendsto (fun z : RV n => (m * n / 2 + 1) * ((3 * M) ^ (n * m) * (z j - z k))) (𝓝 y) (𝓝 0) := by
    have : Continuous fun z : RV n => (m * n / 2 + 1) * ((3 * M) ^ (n * m) * (z j - z k)) := by fun_prop
    have h2 := this.tendsto y
    simpa [hyj] using h2
  refine squeeze_zero_norm' ?_ (hg.mono_left nhdsWithin_le_nhds)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h2 hz
  obtain ⟨τ₁, -, h₁⟩ := cutA1 j
  obtain ⟨τ₂, -, h₂⟩ := cutA2 k
  have g1 := h₁ z hz
  have g2 := h₂ z hz
  rw [show k.val + 1 = j.val + 2 by omega] at g2
  unfold fR; rw [← hw z hz _ _ g1 g2]
  exact gapA_up hm hjk hz hM h2 g1 g2

theorem omA_mem (j : ℕ) : om j ∈ ChCA n := fun i i' h => by
  have := Fin.lt_def.1 h
  unfold om; split_ifs <;> first | omega | norm_num

/-- **The flat function of a gap field does not vanish at its own ray.** -/
theorem gapA_ray {m : ℕ} (hm : Odd m) {j k : Fin n} (hjk : k.val = j.val + 1) {w : RV n → RV n} (hw : GapA m j w) {a : ℝ}
    (ha : Tendsto (fR w) (𝓝[ChA n] (om j.val)) (𝓝 a)) : a ≠ 0 := by
  obtain ⟨s, hs, hsg⟩ := gapA_sign (n := n) hm (th_sq j.val) hjk (sg_mul _)
  set η : ℝ := (m * n / 2 + 1) * ((1 / 2 - 1 / 4) * ((1 / 8 : ℝ) ^ n) ^ m) with hη
  have hη0 : 0 < η := by positivity
  have hT : (𝓝[ChA n] (om j.val : RV n)).NeBot := neA_bot (omA_mem _)
  have hle : η ≤ |a| := by
    refine ge_of_tendsto ha.abs ?_
    have hnear : ∀ᶠ z : RV n in 𝓝 (om j.val), ∀ i, |z i - om j.val i| < 1 / 8 := eventually_all.2 fun i => by
      have h1 : Continuous fun z : RV n => |z i - om j.val i| := by fun_prop
      exact h1.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h1 hz
    have hlo : ∀ i : Fin n, i.val ≤ j.val → 7 / 8 < z i := fun i hi => by have := abs_lt.1 (h1 i); simp only [om, ite_eq_left hi] at this; linarith
    have hhi : ∀ i : Fin n, ¬ i.val ≤ j.val → z i < 1 / 8 := fun i hi => by have := abs_lt.1 (h1 i); simp only [om, ite_eq_right hi, sub_zero] at this; exact this.2
    obtain ⟨τ₁, -, h₁⟩ := cutA1 j
    obtain ⟨τ₂, -, h₂⟩ := cutA2 k
    have hzj := hlo j le_rfl
    have hzk := hhi k (by omega)
    have g1 := h₁ z hz
    have g2 := h₂ z hz
    rw [show k.val + 1 = j.val + 2 by omega] at g2
    have hj : j.val ≤ n := j.2.le
    have hj2 : j.val + 2 ≤ n := by have := k.2; omega
    have b1 : z j < τ₁ z := g1.dn j le_rfl
    have b2 : τ₂ z < z k := g2.up k (by omega)
    have h3 : s * fR w z = (m * n / 2 + 1) * (s * ∫ t in (τ₂ z)..(τ₁ z), (th j.val * gA m z t).im) := by
      unfold fR
      rw [← hw z hz _ _ g1 g2, flatA_int (th_sq _) (sg_one _) (g1.pp hm hj (sg_mul _)) (g2.pp hm hj2 (sg_two _)) (by linarith)]; ring
    have h4 : ((1 : ℝ) / 2 - 1 / 4) * ((1 / 8 : ℝ) ^ n) ^ m ≤ s * ∫ t in (τ₂ z)..(τ₁ z), (th j.val * gA m z t).im := by
      rw [← intervalIntegral.integral_const_mul]
      refine int_low (by linarith) (by norm_num) (by linarith) ((imA_cont m z _).const_smul s).continuousOn (fun t ht => (hsg z hz _ _ g1 g2 t ht).1) fun t ht => ?_
      rw [(hsg z hz _ _ g1 g2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2 ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      refine gA_low (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) ?_
      calc (1 / 8 : ℝ) ^ n = ∏ _i : Fin n, (1 / 8 : ℝ) := by simp
        _ ≤ _ := by
          gcongr with i
          by_cases hi : i.val ≤ j.val
          · have := hlo i hi
            rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
          · have h6 := hhi i hi
            rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    have h9 : η ≤ s * fR w z := by rw [h3]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
    refine h9.trans ?_
    rcases hs with h | h <;> rw [h]
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  intro h; rw [h, abs_zero] at hle; linarith

theorem OA_lin (m : ℕ) (z ξ : RV n) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (W : ι → RV n) (k : Fin n) :
    OA m z ξ (fun k => ∑ i ∈ s, c i * W i k) k = ∑ i ∈ s, c i * OA m z ξ (W i) k := by
  unfold OA
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem RFA.lin {σ : ℝ} {m : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) {W : ι → RV n → RV n} {S : Set (RV n)} (H : ∀ i, RFA σ m (W i) S) : RFA σ m (fun x k => ∑ i ∈ s, c i * W i x k) S := by
  intro x hx k
  choose D h1 h2 using fun i => H i x hx k
  refine ⟨∑ i ∈ s, c i • D i, HasFDerivAt.fun_sum fun i _ => (h1 i).const_mul (c i), fun ξ => ?_⟩
  rw [OA_lin, Finset.mul_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show c i * D i ξ = _
  rw [h2]; ring

/-- **The wall flat fields.** The last one is the constant field, a help for the linear algebra. -/
structure WFA (m : ℕ) (W : Fin n → RV n → RV n) : Prop where
  rf : ∀ i, RFA 1 m (W i) (ChA n)
  gp : ∀ i : Fin n, i.val + 1 < n → GapA m i (W i)
  la : ∀ i : Fin n, i.val + 1 = n → ∀ x k, W i x k = 1

theorem WFA_ex {m : ℕ} (hm : Odd m) : ∃ W : Fin n → RV n → RV n, WFA m W := by
  classical
  have h1 : ∀ i : Fin n, ∃ w : RV n → RV n, RFA 1 m w (ChA n) ∧ (i.val + 1 < n → GapA m i w) ∧ (i.val + 1 = n → ∀ x k, w x k = 1) := fun i => by
    by_cases h : i.val + 1 < n
    · obtain ⟨w, h2, h3⟩ := gapA_field (n := n) hm (j := i) (k := ⟨i.val + 1, h⟩) rfl
      exact ⟨w, h2, fun _ => h3, fun h' => by omega⟩
    · exact ⟨fun _ _ => 1, RFA_one 1 m _, fun h' => (h h').elim, fun _ _ _ => rfl⟩
  choose w h2 h3 h4 using h1
  exact ⟨w, h2, h3, h4⟩

theorem WFA.sum0 {m : ℕ} (hm : Odd m) {W : Fin n → RV n → RV n} (H : WFA m W) {i : Fin n} (hi : i.val + 1 < n) : ∀ z ∈ ChA n, ∑ k, W i z k = 0 :=
  GapA.sum0 hm (k := ⟨i.val + 1, hi⟩) rfl (H.gp i hi)

/-- **The wall flat fields are independent.** -/
theorem WFA.indep {m : ℕ} (hm : Odd m) {W : Fin n → RV n → RV n} (H : WFA m W) {z : RV n} (hz : z ∈ ChA n) {c : Fin n → ℝ} (h : ∀ k, ∑ i, c i * W i z k = 0) : ∀ i, c i = 0 := by
  classical
  have h1 : ∀ x ∈ ChA n, (fun k => ∑ i, c i * W i x k) = 0 := fun x hx => by
    have h2 := RFA.lin (Finset.univ) c H.rf
    have h3 : RFA 1 m (fun _ => (0 : RV n)) (ChA n) := fun x _ k => ⟨0, hasFDerivAt_const _ _, fun ξ => by
      have : OA m x ξ 0 k = 0 := by unfold OA; simp
      rw [this]; simp⟩
    exact RFA.unique ChA_open ChA_convex ChA_reg h2 h3 hz hx (funext h)
  have hla : ∀ i : Fin n, ¬ i.val + 1 < n → c i = 0 := fun i hi => by
    have hi' : i.val + 1 = n := by have := i.2; omega
    have h2 : ∑ k, ∑ j, c j * W j z k = 0 := Finset.sum_eq_zero fun k _ => h k
    rw [Finset.sum_comm, Finset.sum_eq_single i (fun j _ hj => by
      have hj' : j.val + 1 < n := by have := j.2; have : j.val ≠ i.val := fun h => hj (Fin.ext h); omega
      rw [← Finset.mul_sum, H.sum0 hm hj' z hz, mul_zero]) (fun h => (h (Finset.mem_univ _)).elim)] at h2
    simp only [H.la i hi', mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    refine (mul_eq_zero.1 h2).resolve_left ?_
    have := i.pos; exact_mod_cast this.ne'
  have h2 : ∀ x ∈ ChA n, ∑ i, c i * fR (W i) x = 0 := fun x hx => by
    rw [← fR_lin]; have h3 := h1 x hx; unfold fR; dsimp only; rw [h3]; simp [bpR]
  intro j
  by_cases hj : j.val + 1 < n
  swap
  · exact hla j hj
  obtain ⟨a, ha⟩ := ffA_lim (H.rf j) (H.sum0 hm hj) (omA_mem (n := n) j.val)
  have ha0 : a ≠ 0 := gapA_ray hm (k := ⟨j.val + 1, hj⟩) rfl (H.gp j hj) ha
  have h3 : Tendsto (fun x => ∑ i, c i * fR (W i) x) (𝓝[ChA n] (om j.val)) (𝓝 (∑ i, if i = j then c j * a else 0)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact ha.const_mul _
    · rw [ite_eq_right hij]
      by_cases hi : i.val + 1 < n
      · have h4 := (gapA_wall hm (k := ⟨i.val + 1, hi⟩) rfl (H.gp i hi) (y := om j.val) (by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          unfold om; simp only
          split_ifs <;> first | rfl | omega)).const_mul (c i)
        rwa [mul_zero] at h4
      · rw [hla i hi]; simp only [zero_mul]; exact tendsto_const_nhds
  have := neA_bot (omA_mem (n := n) j.val)
  have h4 := tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) (h3.congr' (eventually_nhdsWithin_of_forall fun x hx => h2 x hx))
  simp at h4
  exact h4.resolve_right ha0

/-- the dual basis -/
theorem WFA.dual {m : ℕ} (hm : Odd m) {W : Fin n → RV n → RV n} (H : WFA m W) {z : RV n} (hz : z ∈ ChA n) :
    ∃ ℓ : Fin n → RV n, (∀ i j, bpR (ℓ i) (W j z) = if i = j then 1 else 0) := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => W i z k
  have hA : LinearIndependent ℝ (fun i => A i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine H.indep hm hz fun k => ?_
    have := congrFun hc k
    simpa [A, Finset.sum_apply] using this
  have hu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hA
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hu
  refine ⟨fun i k => A⁻¹ k i, fun i j => ?_⟩
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv A hd) j) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  have h2 : bpR (fun k => A⁻¹ k i) (W j z) = ∑ k, A j k * A⁻¹ k i := Finset.sum_congr rfl fun k _ => by simp only [A, Matrix.of_apply]; ring
  rw [h2, h1]; simp [eq_comm]

/-- each regular parameter has a cut -/
theorem cutA_ex {z : RV n} (hz : z ∈ ChA n) {t : ℝ} (hr : ∀ i, t ≠ z i) : ∃ c ≤ n, CutA z c t := by
  classical
  have hex : ∃ c, ∀ h : c < n, z ⟨c, h⟩ < t := ⟨n, fun h => (lt_irrefl _ h).elim⟩
  refine ⟨Nat.find hex, Nat.find_min' hex fun h => (lt_irrefl _ h).elim, fun i hi => ?_, fun i hi => ?_⟩
  · have := Nat.find_min hex hi
    push Not at this
    obtain ⟨h1, h2⟩ := this
    exact lt_of_le_of_ne h2 (hr i)
  · have hc : Nat.find hex < n := hi.trans_lt i.2
    exact (ChA.le hz (show (⟨_, hc⟩ : Fin n) ≤ i from Fin.le_def.2 hi)).trans_lt (Nat.find_spec hex hc)

/-- **The dual basis has real periods.** -/
theorem dualA_HV {m : ℕ} (hm : Odd m) {W : Fin n → RV n → RV n} (H : WFA m W) {z : RV n} (hz : z ∈ ChA n) {R : ℝ} (hR : 0 < R) (hSp : SpA R (Zc z))
    {i : Fin n} {l : RV n} (hl0 : l ≠ 0) (hl : ∀ j, j ≠ i → bpR l (W j z) = 0) : HVA m (Zc z) (th (i.val + 1) • Zc l) := by
  classical
  have hP := PrA_pd m z l (th_sq (i.val + 1)) (sg_one (i.val + 1))
  set U := PrA m z l (th (i.val + 1)) with hU
  refine HVA_of_C hm hR hSp hl0 hP ?_
  have step : ∀ d c : ℕ, ∀ a b : ℝ, c + 2 * d ≤ n → sg (i.val + 1) * (-1) ^ c = 1 → CutA z c a → CutA z (c + 2 * d) b → VV U a = VV U b := by
    intro d
    induction d with
    | zero => intro c a b hc hs ha hb; exact VVA_cut hm hP (by omega) hs ha hb
    | succ d ih =>
      intro c a b hc hs ha hb
      let j : Fin n := ⟨c + 2 * d, by omega⟩
      obtain ⟨τ, -, hτ⟩ := cutA1 j
      have he := hτ _ hz
      rw [ih c a _ (by omega) hs ha he]
      have hs' : sg (i.val + 1) * (-1) ^ j.val = 1 := by
        have hh : (-1 : ℝ) ^ (c + 2 * d) = (-1) ^ c := by rw [pow_add, pow_mul]; simp
        show sg (i.val + 1) * (-1) ^ (c + 2 * d) = 1
        rw [hh]; exact hs
      obtain ⟨p1, p2, p3⟩ := sg_par hs'
      have hji : j ≠ i := fun h => by
        rw [h, Nat.even_add_one] at p3
        tauto
      have h3 := H.gp j (by simp only [j]; omega) z hz (τ z) b he hb l
      rw [hl j hji] at h3
      unfold PerA at h3
      rw [← p1] at h3
      exact sub_eq_zero.1 h3
  have cutP : ∀ a : ℝ, PPA m z (sg (i.val + 1)) a → ∃ c ≤ n, CutA z c a ∧ sg (i.val + 1) * (-1) ^ c = 1 := by
    intro a hp
    obtain ⟨c, hc, h1⟩ := cutA_ex hz (t := a) fun i h => hp.rg i (by rw [h]; rfl)
    refine ⟨c, hc, h1, ?_⟩
    by_contra h2
    have h3 : sg (i.val + 1) * (-1) ^ c = -1 := by
      rcases sg_one (i.val + 1) with h | h <;> rcases neg_one_pow_eq_or ℝ c with h' | h' <;> rw [h, h'] at h2 ⊢ <;> first | (norm_num; done) | (exfalso; apply h2; norm_num)
    have h4 : -sg (i.val + 1) * (-1) ^ c = 1 := by linarith
    have h5 := (h1.pp hm hc h4).ps
    have h6 := hp.ps
    have h7 : (((-sg (i.val + 1) : ℝ) : ℂ) * phA m (Zc z) a).re = -((sg (i.val + 1) : ℂ) * phA m (Zc z) a).re := by push_cast; rw [neg_mul, Complex.neg_re]
    rw [h7] at h5; linarith
  intro a b hpa hpb
  obtain ⟨c, hc, h1, h2⟩ := cutP a hpa
  obtain ⟨c', hc', h1', h2'⟩ := cutP b hpb
  have hpar : Even c ↔ Even c' := (sg_par h2).2.2.symm.trans (sg_par h2').2.2
  rcases le_total c c' with h | h
  · obtain ⟨d, hd⟩ : ∃ d, c' = c + 2 * d := by
      have : Even (c' - c) := (Nat.even_sub h).2 hpar.symm
      obtain ⟨d, hd⟩ := this; exact ⟨d, by omega⟩
    subst hd; exact step d c a b hc' h2 h1 h1'
  · obtain ⟨d, hd⟩ : ∃ d, c = c' + 2 * d := by
      have : Even (c - c') := (Nat.even_sub h).2 hpar
      obtain ⟨d, hd⟩ := this; exact ⟨d, by omega⟩
    subst hd; exact (step d c' b a hc h2' h1' h1).symm

end ANPOS

end partA9

section partA10

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open FOLDU THMRED Set Filter Topology

open scoped InnerProductSpace

namespace ANPOS

open DNPOS

set_option autoImplicit false

variable (r : ℕ)

/-- the coordinate sum -/
noncomputable def suA : ED (r + 1) →ₗ[ℝ] ℝ where
  toFun x := ∑ k, x k
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

/-- the space of type `A_r` -/
noncomputable abbrev UA : Submodule ℝ (ED (r + 1)) := LinearMap.ker (suA r)

theorem UA_mem (x : ED (r + 1)) : x ∈ UA r ↔ ∑ k, x k = 0 := Iff.rfl

theorem UA_sum (x : UA r) : ∑ k, x.1 k = 0 := x.2

variable {r}

/-- the vector `e_p - e_q` -/
noncomputable def rA (p q : Fin (r + 1)) : UA r := ⟨ev (r + 1) p - ev (r + 1) q, by rw [UA_mem]; simp [ev_apply, Finset.sum_sub_distrib]⟩

theorem rA_apply (p q k : Fin (r + 1)) : (rA p q).1 k = (if k = p then 1 else 0) - (if k = q then 1 else 0) := by simp [rA, ev_apply]

theorem inner_rA (p q : Fin (r + 1)) (x : UA r) : ⟪rA p q, x⟫_ℝ = x.1 p - x.1 q := by
  show ⟪(rA p q).1, x.1⟫_ℝ = _
  simp only [rA]; rw [inner_sub_left, inner_ev, inner_ev]

/-- the simple roots -/
noncomputable def aA (i : Fin r) : UA r := rA i.castSucc i.succ

theorem inner_aA (i : Fin r) (x : UA r) : ⟪aA i, x⟫_ℝ = x.1 i.castSucc - x.1 i.succ := inner_rA _ _ _

theorem aA_gram (i j : Fin r) : ⟪aA i, aA j⟫_ℝ = (CartanMatrix.A r i j : ℝ) := by
  rw [inner_aA]; unfold aA; rw [rA_apply, rA_apply]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem aA_indep : LinearIndependent ℝ (aA (r := r)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : ∀ k : Fin (r + 1), ∑ i, c i * ((if k = i.castSucc then 1 else 0) - (if k = i.succ then 1 else 0)) = 0 := fun k => by
    have := congrArg (fun x : UA r => x.1 k) hc
    simpa [aA, rA_apply] using this
  have h2 : ∀ d : ℕ, ∀ hd : d < r, c ⟨d, hd⟩ = 0 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have := h1 (Fin.castSucc ⟨0, hd⟩)
      rw [Finset.sum_eq_single ⟨0, hd⟩ (fun i _ hi => by
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp) (by simp)] at this
      simpa [Fin.ext_iff] using this
    | succ d ih =>
      intro hd
      have := h1 (Fin.castSucc ⟨d + 1, hd⟩)
      rw [Finset.sum_eq_single ⟨d + 1, hd⟩ (fun i _ hi => by
        have h3 : i.val ≠ d + 1 := fun h => hi (Fin.ext h)
        by_cases h4 : i.val = d
        · rw [show i = ⟨d, by omega⟩ from Fin.ext h4, ih]; simp
        · simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp) (by simp)] at this
      simpa [Fin.ext_iff] using this
  exact fun i => h2 i.val i.2

theorem aA_span : Submodule.span ℝ (Set.range (aA (r := r))) = ⊤ := by
  refine aA_indep.span_eq_top_of_card_eq_finrank' ?_
  have h1 : suA r ≠ 0 := fun h => by
    have := congrArg (fun f : ED (r + 1) →ₗ[ℝ] ℝ => f (ev (r + 1) 0)) h
    simp [suA, ev_apply] at this
  have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero (K := ℝ) (V₁ := ED (r + 1)) (f := suA r) h1
  rw [finrank_euclideanSpace_fin] at h2
  rw [Fintype.card_fin]
  exact (Nat.succ_injective h2).symm

variable (r) in
/-- the roots -/
noncomputable def PhA : Set (UA r) := latticeRoots (aA (r := r))

theorem realizes_A (hr : 1 ≤ r) : Realizes (fun i j => (CartanMatrix.A r i j : ℝ)) (PhA r) aA := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  refine realizes_lattice aA_gram (fun i => by simp [CartanMatrix.A]) (fun i j h => by simp only [CartanMatrix.A, Matrix.of_apply, h, ite_false]; split_ifs <;> omega) aA_indep aA_span ?_
  intro p hp
  have step : ∀ i j : Fin r, i.val + 1 = j.val → (p i ↔ p j) := by
    intro i j h
    have hij : i ≠ j := fun h' => by rw [h'] at h; omega
    constructor
    · exact fun h1 => hp i j h1 (by simp [CartanMatrix.A, hij, h])
    · exact fun h1 => hp j i h1 (by simp [CartanMatrix.A, hij.symm, h])
  have h0 : ∀ d : ℕ, ∀ hd : d < r, (p ⟨0, by omega⟩ ↔ p ⟨d, hd⟩) := by
    intro d
    induction d with
    | zero => intro hd; rfl
    | succ d ih => intro hd; exact (ih (by omega)).trans (step _ _ rfl)
  intro i j hi
  exact (h0 j.val j.2).1 ((h0 i.val i.2).2 hi)

theorem rA_neg (p q : Fin (r + 1)) : -rA p q = rA q p := by unfold rA; ext k; simp

theorem rA_lat (d : ℕ) : ∀ p q : Fin (r + 1), p.val + d = q.val → ∃ c : Fin r → ℤ, rA p q = ∑ i, (c i : ℝ) • aA i := by
  induction d with
  | zero => intro p q h; refine ⟨0, ?_⟩; rw [Fin.ext (show p.val = q.val by omega)]; ext k; simp [rA]
  | succ d ih =>
    intro p q h
    have hq := q.2
    obtain ⟨c, hc⟩ := ih ⟨p.val + 1, by omega⟩ q (by simp only; omega)
    refine ⟨c + Pi.single ⟨p.val, by omega⟩ 1, ?_⟩
    have h1 : rA p q = rA ⟨p.val + 1, by omega⟩ q + aA ⟨p.val, by omega⟩ := by
      unfold aA; ext k
      rw [Submodule.coe_add, PiLp.add_apply, rA_apply, rA_apply, rA_apply]
      have e1 : (Fin.castSucc ⟨p.val, by omega⟩ : Fin (r + 1)) = p := rfl
      have e2 : (Fin.succ ⟨p.val, by omega⟩ : Fin (r + 1)) = ⟨p.val + 1, by omega⟩ := rfl
      rw [e1, e2]; ring
    rw [h1, hc]
    simp only [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨p.val, by omega⟩ (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp

theorem rA_norm {p q : Fin (r + 1)} (h : p ≠ q) : ⟪rA p q, rA p q⟫_ℝ = 2 := by
  rw [inner_rA, rA_apply, rA_apply]; simp [h, h.symm]; norm_num

theorem rA_Ph {p q : Fin (r + 1)} (h : p < q) : rA p q ∈ PhA r := ⟨rA_norm h.ne, rA_lat (q.val - p.val) p q (by have := Fin.lt_def.1 h; omega)⟩

/-- the height functional -/
theorem ht_pos {b : UA r} (hb : b ∈ posRoots (PhA r) aA) : 0 ≤ ∑ k : Fin (r + 1), -(k.val : ℝ) * b.1 k := by
  obtain ⟨_, c, hc, h0⟩ := hb
  have h1 : ∀ i : Fin r, ∑ k : Fin (r + 1), -(k.val : ℝ) * (aA i).1 k = 1 := fun i => by
    unfold aA; simp only [rA_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp
  have h2 : ∑ k : Fin (r + 1), -(k.val : ℝ) * b.1 k = ∑ i, c i := by
    rw [hc]
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : ∑ k : Fin (r + 1), -(k.val : ℝ) * (c i * (aA i).1 k) = c i * ∑ k : Fin (r + 1), -(k.val : ℝ) * (aA i).1 k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1 i, mul_one] at h3; exact h3
  rw [h2]; exact Finset.sum_nonneg fun i _ => h0 i

theorem rA_pos (hr : 1 ≤ r) {p q : Fin (r + 1)} (h : p < q) : rA p q ∈ posRoots (PhA r) aA := by
  have H := realizes_A hr
  rcases pos_or_neg H.root H.simple (rA_Ph h) with h1 | h1
  · exact h1
  · exfalso
    have h2 := ht_pos h1
    rw [rA_neg] at h2
    simp only [rA_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    have : (p.val : ℝ) < q.val := by exact_mod_cast h
    linarith

theorem pos_formA {b : UA r} (hb : b ∈ posRoots (PhA r) aA) : ∃ p q : Fin (r + 1), p < q ∧ b = rA p q := by
  classical
  obtain ⟨hnorm, c, hc⟩ := hb.1
  have h1 : ∀ k, ∃ d : ℤ, b.1 k = d := by
    intro k
    refine ⟨∑ i, c i * ((if k = i.castSucc then 1 else 0) - (if k = i.succ then 1 else 0)), ?_⟩
    rw [hc]; simp [aA, rA_apply]
  choose d hd using h1
  have h2 : ∑ k, d k ^ 2 = 2 := by
    have h3 : ⟪b, b⟫_ℝ = ∑ k, (d k : ℝ) ^ 2 := by
      show ⟪b.1, b.1⟫_ℝ = _
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [hd]; simp [pow_two]
    rw [h3] at hnorm; exact_mod_cast hnorm
  have h3 : ∑ k, d k = 0 := by
    have := UA_sum r b
    simp only [hd] at this; exact_mod_cast this
  obtain ⟨p, hp⟩ : ∃ p, 0 < d p := by
    by_contra h; push Not at h
    have h4 := (Finset.sum_eq_zero_iff_of_nonpos fun k _ => h k).1 h3
    simp [h4] at h2
  obtain ⟨q, hq⟩ : ∃ q, d q < 0 := by
    by_contra h; push Not at h
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h k).1 h3
    simp [h4] at h2
  have hpq : p ≠ q := fun h => by rw [h] at hp; omega
  have h4 : d p ^ 2 + (d q ^ 2 + ∑ k ∈ (Finset.univ.erase p).erase q, d k ^ 2) = 2 := by
    rw [Finset.add_sum_erase _ (fun k => d k ^ 2) (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩), Finset.add_sum_erase _ (fun k => d k ^ 2) (Finset.mem_univ p)]; exact h2
  have h5 : 0 ≤ ∑ k ∈ (Finset.univ.erase p).erase q, d k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp1 : d p = 1 := by nlinarith
  have hq1 : d q = -1 := by nlinarith
  have h9 : ∀ k, k ≠ p → k ≠ q → d k = 0 := by
    intro k hk1 hk2
    have h10 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (d k))).1 (by rw [hp1, hq1] at h4; linarith : ∑ k ∈ (Finset.univ.erase p).erase q, d k ^ 2 = 0) k (by simp [hk1, hk2])
    exact pow_eq_zero_iff two_ne_zero |>.1 h10
  have hbe : b = rA p q := by
    ext k
    rw [rA_apply, hd]
    by_cases h6 : k = p
    · subst h6; simp [hp1, hpq]
    · by_cases h7 : k = q
      · subst h7; simp [hq1, h6]
      · simp [h9 k h6 h7, h6, h7]
  refine ⟨p, q, ?_, hbe⟩
  have h6 := ht_pos hb
  rw [hbe] at h6
  simp only [rA_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h6
  rcases lt_or_gt_of_ne hpq with h | h
  · exact h
  · have : (q.val : ℝ) < p.val := by exact_mod_cast h
    linarith

theorem rA_inj {p q p' q' : Fin (r + 1)} (h : p < q) (h' : p' < q') (he : rA p q = rA p' q') : p = p' ∧ q = q' := by
  have key : ∀ k, (if k = p then (1 : ℝ) else 0) - (if k = q then 1 else 0) = (if k = p' then 1 else 0) - (if k = q' then 1 else 0) := fun k => by
    rw [← rA_apply, ← rA_apply, he]
  have h1 := key p
  have h2 := key q
  rw [ite_eq_left rfl, ite_eq_right h.ne] at h1
  rw [ite_eq_right h.ne', ite_eq_left rfl] at h2
  constructor
  · by_contra h3; rw [ite_eq_right h3] at h1; split_ifs at h1 <;> norm_num at h1
  · by_contra h3; rw [ite_eq_right h3] at h2; split_ifs at h2 <;> norm_num at h2

/-- the complex coordinates of a pair -/
noncomputable def cA (r : ℕ) : (UA r × UA r) →L[ℝ] CV (r + 1) := LinearMap.toContinuousLinearMap
  { toFun := fun z k => ⟨z.1.1 k, z.2.1 k⟩
    map_add' := fun x y => by funext k; apply Complex.ext <;> simp
    map_smul' := fun c x => by funext k; apply Complex.ext <;> simp }

theorem cA_apply (z : UA r × UA r) (k : Fin (r + 1)) : cA r z k = ⟨z.1.1 k, z.2.1 k⟩ := rfl

/-- the projection of a real vector to the space -/
noncomputable def prA (r : ℕ) : RV (r + 1) →L[ℝ] UA r := LinearMap.toContinuousLinearMap
  { toFun := fun w => ⟨WithLp.toLp 2 fun k => w k - (∑ j, w j) / (r + 1 : ℝ), by
      rw [UA_mem]; simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; have : (r + 1 : ℝ) ≠ 0 := by positivity
      field_simp; ring⟩
    map_add' := fun x y => by ext k; simp [Finset.sum_add_distrib]; ring
    map_smul' := fun c x => by ext k; simp [← Finset.mul_sum]; ring }

theorem prA_apply (w : RV (r + 1)) (k : Fin (r + 1)) : (prA r w).1 k = w k - (∑ j, w j) / (r + 1 : ℝ) := rfl

/-- the projection of a complex vector to the pairs -/
noncomputable def pA (r : ℕ) : CV (r + 1) →L[ℝ] (UA r × UA r) := LinearMap.toContinuousLinearMap
  { toFun := fun w => (prA r fun k => (w k).re, prA r fun k => (w k).im)
    map_add' := fun x y => by rw [Prod.mk_add_mk, ← map_add, ← map_add]; rfl
    map_smul' := fun c x => by
      rw [RingHom.id_apply, Prod.smul_mk, ← map_smul, ← map_smul]
      congr 2 <;> (funext k; simp) }

theorem pA_apply (w : CV (r + 1)) : pA r w = (prA r fun k => (w k).re, prA r fun k => (w k).im) := rfl

theorem cA_sum (z : UA r × UA r) : ∑ k, cA r z k = 0 := by
  have h1 := UA_sum r z.1; have h2 := UA_sum r z.2
  apply Complex.ext
  · rw [Complex.re_sum]; simpa [cA_apply] using h1
  · rw [Complex.im_sum]; simpa [cA_apply] using h2

theorem pA_cA (z : UA r × UA r) : pA r (cA r z) = z := by
  refine Prod.ext ?_ ?_
  · ext k; rw [pA_apply]; simp only [cA_apply]; rw [prA_apply, UA_sum]; simp
  · ext k; rw [pA_apply]; simp only [cA_apply]; rw [prA_apply, UA_sum]; simp

theorem cA_pA (w : CV (r + 1)) (k : Fin (r + 1)) : cA r (pA r w) k = w k - (∑ j, w j) / (r + 1 : ℂ) := by
  rw [cA_apply, pA_apply]; simp only
  rw [prA_apply, prA_apply]
  have : (r + 1 : ℂ) = ((r + 1 : ℝ) : ℂ) := by push_cast; ring
  apply Complex.ext
  · rw [Complex.sub_re, this, Complex.div_ofReal_re, Complex.re_sum]
  · rw [Complex.sub_im, this, Complex.div_ofReal_im, Complex.im_sum]

theorem cdotA (z w : UA r × UA r) : cdot z w = bp (cA r z) (cA r w) := by
  unfold cdot bp
  apply Complex.ext
  · simp [cA_apply, PiLp.inner_apply, Finset.sum_sub_distrib, mul_comm]
  · simp [cA_apply, PiLp.inner_apply, Finset.sum_add_distrib, mul_comm]

theorem OmA_shift (m : ℕ) (z ξ W : CV (r + 1)) (c : ℂ) : OmA m z ξ (fun k => W k - c) = OmA m z ξ W := by
  funext k; unfold OmA; exact Finset.sum_congr rfl fun j _ => by split_ifs; · rfl
                                                                 · ring

theorem bp_shift (z W : CV (r + 1)) (hz : ∑ k, z k = 0) (c : ℂ) : bp z (fun k => W k - c) = bp z W := by
  unfold bp; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]

theorem cval_rA (p q : Fin (r + 1)) (z : UA r × UA r) : cval (rA p q) z = cA r z p - cA r z q := by
  unfold cval; rw [inner_rA, inner_rA]; apply Complex.ext <;> simp [cA_apply]

theorem cA_cvec (k : Fin (r + 1)) (c : ℂ) (b : UA r) : cA r (cvec c b) k = c * (b.1 k : ℂ) := by
  apply Complex.ext <;> simp [cA_apply, cvec]

theorem half_sumA (m : ℕ) (z ξ W : CV (r + 1)) (k : Fin (r + 1)) :
    (m : ℂ) * ∑ i : {q : Fin (r + 1) × Fin (r + 1) // q.1 < q.2}, (ξ i.1.1 - ξ i.1.2) / (z i.1.1 - z i.1.2) * ((W i.1.1 - W i.1.2) / 2) *
      ((if k = i.1.1 then 1 else 0) - (if k = i.1.2 then 1 else 0)) = OmA m z ξ W k := by
  classical
  let T : Fin (r + 1) → Fin (r + 1) → ℂ := fun a b => (ξ a - ξ b) / (z a - z b) * (W a - W b)
  let δ : Fin (r + 1) → ℂ := fun a => if k = a then 1 else 0
  let G : Fin (r + 1) × Fin (r + 1) → ℂ := fun q => (1 / 2 : ℂ) * ((δ q.1 - δ q.2) * T q.1 q.2)
  have hT : ∀ a b, T b a = -T a b := fun a b => by
    have : (ξ a - ξ b) / (z a - z b) = (ξ b - ξ a) / (z b - z a) := by rw [← neg_sub (ξ b), ← neg_sub (z b), neg_div_neg_eq]
    simp only [T]; rw [this]; ring
  have h1 : ∑ i : {q : Fin (r + 1) × Fin (r + 1) // q.1 < q.2}, (ξ i.1.1 - ξ i.1.2) / (z i.1.1 - z i.1.2) * ((W i.1.1 - W i.1.2) / 2) *
      ((if k = i.1.1 then 1 else 0) - (if k = i.1.2 then 1 else 0)) = ∑ a, ∑ b, if a < b then G (a, b) else 0 := by
    rw [Finset.sum_congr rfl fun q _ => show _ = G q.1 by simp only [G, T, δ]; ring,
      ← Finset.sum_subtype (Finset.univ.filter fun q : Fin (r + 1) × Fin (r + 1) => q.1 < q.2) (by simp) G, Finset.sum_filter, Fintype.sum_prod_type]
  have h3 : ∑ a, ∑ b, (if a < b then G (a, b) else 0) = ∑ a, ∑ b, (1 / 2 : ℂ) * (δ a * (if b = a then 0 else T a b)) := by
    refine sum_sym fun a b => ?_
    rcases lt_trichotomy a b with h | h | h
    · simp only [G, ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right h.ne, ite_eq_right h.ne']
      rw [hT a b]; ring
    · subst h; simp
    · simp only [G, ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right h.ne, ite_eq_right h.ne']
      rw [hT a b]; ring
  rw [h1, h3]
  have h4 : ∀ a, ∑ b, (1 / 2 : ℂ) * (δ a * (if b = a then 0 else T a b)) = if a = k then (1 / 2) * ∑ b, (if b = k then 0 else T k b) else 0 := fun a => by
    by_cases h : a = k
    · subst h; simp only [δ, ite_true, one_mul]; rw [Finset.mul_sum]
    · simp [δ, h, Ne.symm h]
  simp only [h4]
  rw [Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k)]
  unfold OmA
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b = k
  · simp [h]
  · simp only [ite_eq_right h, T]; ring

theorem omegaA (hr : 1 ≤ r) (m : ℕ) (x u w : UA r × UA r) : cA r (omega (PhA r) aA m x u w) = OmA m (cA r x) (cA r u) (cA r w) := by
  funext k
  rw [← half_sumA]
  let tk : (UA r × UA r) →ₗ[ℝ] ℂ := (LinearMap.proj k).comp (cA r).toLinearMap
  have htk : ∀ z, cA r z k = tk z := fun z => rfl
  have h1 : posRoots (PhA r) aA = Set.range fun i : {q : Fin (r + 1) × Fin (r + 1) // q.1 < q.2} => rA i.1.1 i.1.2 := by
    ext b; constructor
    · intro hb; obtain ⟨p, q, h, h2⟩ := pos_formA hb; exact ⟨⟨(p, q), h⟩, h2.symm⟩
    · rintro ⟨i, rfl⟩; exact rA_pos hr i.2
  have hinj : Function.Injective fun i : {q : Fin (r + 1) × Fin (r + 1) // q.1 < q.2} => (rA i.1.1 i.1.2 : UA r) := fun i j h => by
    obtain ⟨h3, h4⟩ := rA_inj i.2 j.2 h
    exact Subtype.ext (Prod.ext h3 h4)
  rw [htk]; unfold omega
  rw [map_smul, h1, finsum_mem_range hinj, finsum_eq_sum_of_fintype, map_sum]
  rw [show ∀ c : ℂ, (m : ℝ) • c = (m : ℂ) * c from fun c => by simp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← htk, cA_cvec, cval_rA, cval_rA, cval_rA, rA_apply]
  congr 1
  push_cast
  split_ifs <;> simp

theorem regA_c (hr : 1 ≤ r) {z : UA r × UA r} (h : ∀ b ∈ PhA r, cval b z ≠ 0) : cA r z ∈ RegA (r + 1) := by
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · have := h _ (rA_Ph h1); rw [cval_rA] at this; exact fun h => this (by linear_combination -h)
  · have := h _ (rA_Ph h1); rwa [cval_rA] at this

theorem refl_aA (i : Fin r) (x : UA r) (k : Fin (r + 1)) : (refl (aA i) x).1 k = x.1 (Equiv.swap i.castSucc i.succ k) := by
  rw [refl_apply2 (by rw [aA_gram]; simp [CartanMatrix.A]), inner_aA]
  show x.1 k - ((x.1 i.castSucc - x.1 i.succ) • (aA i).1) k = _
  rw [PiLp.smul_apply]; unfold aA; rw [rA_apply, smul_eq_mul]
  have h2 : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ).ne'
  by_cases h1 : k = i.castSucc
  · subst h1; simp [h2.symm]
  · by_cases h3 : k = i.succ
    · subst h3; simp [h2]
    · simp [h1, h3, Equiv.swap_apply_of_ne_of_ne h1 h3]

/-- the product of the transpositions -/
def swA (l : List (Fin r)) : Equiv.Perm (Fin (r + 1)) := (l.map fun i => Equiv.swap i.castSucc i.succ).prod

theorem cox_act (l : List (Fin r)) (x : UA r) (k : Fin (r + 1)) : (coxElt aA l x).1 k = x.1 ((swA l)⁻¹ k) := by
  induction l generalizing k with
  | nil => simp only [coxElt, swA, List.map_nil, List.prod_nil, inv_one]; rfl
  | cons i l ih =>
    rw [coxElt_cons]
    show (refl (aA i) (coxElt aA l x)).1 k = _
    rw [refl_aA, ih]
    have : swA (i :: l) = Equiv.swap i.castSucc i.succ * swA l := by simp [swA]
    rw [this, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv]

theorem swA_form : swA (List.finRange r) = (List.finRange (r + 1)).formPerm := by
  have hd : ∀ (n j : ℕ) (hj : j < n), (List.finRange n).drop j = ⟨j, hj⟩ :: (List.finRange n).drop (j + 1) := by
    intro n j hj
    rw [List.drop_eq_getElem_cons (by simpa using hj)]; simp
  have key : ∀ d j : ℕ, j + d = r → swA ((List.finRange r).drop j) = ((List.finRange (r + 1)).drop j).formPerm := by
    intro d
    induction d with
    | zero =>
      intro j hj
      rw [hd (r + 1) j (by omega), List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
      simp [swA]
    | succ d ih =>
      intro j hj
      have h1 := ih (j + 1) (by omega)
      rw [hd r j (by omega), hd (r + 1) j (by omega), hd (r + 1) (j + 1) (by omega), List.formPerm_cons_cons, ← hd (r + 1) (j + 1) (by omega), ← h1]
      simp [swA]
  simpa using key r 0 (by omega)

theorem cox_orderA (hr : 1 ≤ r) : orderOf (coxElt (aA (r := r)) (List.finRange r)) = r + 1 := by
  have h1 : orderOf (swA (List.finRange r)) = r + 1 := by
    rw [swA_form, (List.isCycle_formPerm (List.nodup_finRange _) (by simp; omega)).orderOf, List.support_formPerm_of_nodup _ (List.nodup_finRange _) (fun x h => by
      have := congrArg List.length h; simp at this; omega), List.toFinset_finRange]
    simp
  refine Eq.trans ?_ h1
  rw [orderOf_eq_orderOf_iff]
  intro n
  have hp : ∀ n : ℕ, ∀ x : UA r, ∀ k, ((coxElt aA (List.finRange r) ^ n) x).1 k = x.1 (((swA (List.finRange r)) ^ n)⁻¹ k) := by
    intro n
    induction n with
    | zero => intro x k; rw [pow_zero, pow_zero, inv_one]; rfl
    | succ n ih =>
      intro x k
      rw [pow_succ']
      show (coxElt aA (List.finRange r) ((coxElt aA (List.finRange r) ^ n) x)).1 k = _
      rw [cox_act, ih, pow_succ', mul_inv_rev, Equiv.Perm.mul_apply]
  constructor
  · intro h
    rw [← inv_eq_one]
    ext1 k
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (r + 1), k' ≠ k := by
      have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      exact exists_ne k
    have h2 := hp n (rA k k') k
    rw [h] at h2
    simp only [LinearIsometryEquiv.coe_one, id_eq] at h2
    rw [rA_apply, rA_apply, ite_eq_left rfl, ite_eq_right hk'.symm] at h2
    rw [Equiv.Perm.one_apply]
    by_contra h3
    rw [ite_eq_right h3] at h2
    split_ifs at h2 <;> norm_num at h2
  · intro h
    ext x k
    rw [hp, h, inv_one]; rfl

theorem refl_comm_gen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : E} (ha : ⟪a, a⟫_ℝ = 2) (hb : ⟪b, b⟫_ℝ = 2) (h1 : ⟪a, b⟫_ℝ = 0) :
    Commute (refl a) (refl b) := by
  have h2 : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
  ext1 x
  show refl a (refl b x) = refl b (refl a x)
  simp only [refl_apply2 ha, refl_apply2 hb, inner_sub_right, real_inner_smul_right, h1, h2]
  module

theorem order_A (hr : 1 ≤ r) (l : List (Fin r)) (hl : IsOrder l) : orderOf (coxElt (aA (r := r)) l) = r + 1 := by
  refine Eq.trans ?_ (cox_orderA hr)
  refine word_order_independent (fun i j : Fin r => i.val + 1 = j.val ∨ j.val + 1 = i.val) ?_ (fun a h => by omega) Finset.univ _
    (fun i _ j _ hij hr => ?_) l (List.finRange r) hl.1 (List.nodup_finRange r) (fun i => by simp [hl.2 i]) (fun i => by simp)
  · intro D hD
    refine ⟨D.max' hD, D.max'_mem hD, fun j hj k hk hj' hk' => ?_⟩
    have h1 : j.val ≤ (D.max' hD).val := D.le_max' j hj
    have h2 : k.val ≤ (D.max' hD).val := D.le_max' k hk
    ext; omega
  · have h1 : ⟪aA i, aA j⟫_ℝ = 0 := by rw [aA_gram]; simp only [CartanMatrix.A, Matrix.of_apply, ite_eq_right hij, ite_eq_right hr]; simp
    exact refl_comm_gen (by rw [aA_gram]; simp [CartanMatrix.A]) (by rw [aA_gram]; simp [CartanMatrix.A]) h1

end ANPOS

end partA10

section partA11

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open FOLDU THMRED Metric Set Filter Topology

open scoped InnerProductSpace

namespace ANPOS

open DNPOS

set_option autoImplicit false

variable {r : ℕ}

/-- the real coordinates -/
def coA (x : UA r) : RV (r + 1) := fun k => x.1 k

theorem coA_cont : Continuous (coA (r := r)) := by unfold coA; fun_prop

theorem cA_co (x : UA r) : cA r (x, 0) = Zc (coA x) := by funext k; apply Complex.ext <;> simp [cA_apply, Zc, coA]

theorem mem_chA (x : UA r) : x ∈ chamber (aA (r := r)) ↔ coA x ∈ ChA (r + 1) := by
  constructor
  · intro hx
    have h1 : ∀ i : Fin r, x.1 i.succ < x.1 i.castSucc := fun i => by have := hx i; rw [inner_aA] at this; linarith
    have h3 : ∀ d : ℕ, ∀ i j : Fin (r + 1), j.val = i.val + 1 + d → x.1 j < x.1 i := by
      intro d
      induction d with
      | zero =>
        intro i j h
        have hj := j.2
        have := h1 ⟨i.val, by omega⟩
        rwa [show (Fin.succ ⟨i.val, by omega⟩ : Fin (r + 1)) = j from Fin.ext (by simp; omega)] at this
      | succ d ih =>
        intro i j h
        have hj := j.2
        have h4 := ih i ⟨i.val + 1 + d, by omega⟩ rfl
        have h5 := h1 ⟨i.val + 1 + d, by omega⟩
        rw [show (Fin.succ ⟨i.val + 1 + d, by omega⟩ : Fin (r + 1)) = j from Fin.ext (by simp; omega)] at h5
        exact h5.trans h4
    intro i j h
    exact h3 (j.val - i.val - 1) i j (by have := Fin.lt_def.1 h; omega)
  · intro hx i
    rw [inner_aA]; exact sub_pos.2 (hx _ _ Fin.castSucc_lt_succ)

/-- the complexified chamber -/
def UCA (n : ℕ) : Set (CV n) := {z | (fun k => (z k).re) ∈ ChA n}

theorem UCA_open (n : ℕ) : IsOpen (UCA n) := ChA_open.preimage (by fun_prop : Continuous fun z : CV n => fun k => (z k).re)

theorem UCA_convex (n : ℕ) : Convex ℝ (UCA n) := by
  intro z hz w hw p q hp hq hpq
  have := ChA_convex hz hw hp hq hpq
  have e : (fun k => ((p • z + q • w) k).re) = p • (fun k => (z k).re) + q • (fun k => (w k).re) := by funext k; simp
  show (fun k => ((p • z + q • w) k).re) ∈ ChA n
  rw [e]; exact this

theorem UCA_reg (n : ℕ) : UCA n ⊆ RegA n := fun z hz j k hjk h => ChA_reg hz j k hjk (by
  have := congrArg Complex.re h; simpa [sub_eq_zero] using this)

theorem mem_UCA {x : UA r} (hx : x ∈ chamber (aA (r := r))) (y : UA r) : cA r (x, y) ∈ UCA (r + 1) := (mem_chA x).1 hx

theorem wall_eqA (hr : 1 ≤ r) {m : ℕ} {j : Fin r} {w : UA r → UA r} (hw : IsWallFlat (PhA r) aA m j w) {Φ : CV (r + 1) → CV (r + 1)} (hΦ : IsFlA 1 m Φ (UCA (r + 1)))
    {x₀ x : UA r} (h0 : x₀ ∈ chamber (aA (r := r))) (hx : x ∈ chamber (aA (r := r))) (h : Φ (cA r (x₀, 0)) = cA r (w x₀, 0)) : Φ (cA r (x, 0)) = cA r (w x, 0) := by
  classical
  have key : ∀ L : CV (r + 1) → CV (r + 1), IsFlA (-1) m L (UCA (r + 1)) → bp (L (cA r (x, 0))) (cA r (w x, 0)) = bp (L (cA r (x₀, 0))) (cA r (w x₀, 0)) := by
    intro L hL
    let γ : ℝ → UA r := fun t => x₀ + t • (x - x₀)
    have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ chamber (aA (r := r)) := by
      intro t ht
      rw [mem_chA]
      have h5 := ChA_convex.add_smul_sub_mem ((mem_chA x₀).1 h0) ((mem_chA x).1 hx) ht
      have h6 : coA (γ t) = coA x₀ + t • (coA x - coA x₀) := by funext k; simp [coA, γ]
      rw [h6]; exact h5
    have hγd : ∀ t, HasDerivAt γ (x - x₀) t := fun t => by
      have := ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
      simpa [γ] using this
    have hz : ∀ t, HasDerivAt (fun t => cA r (γ t, 0)) (cA r (x - x₀, 0)) t := fun t => by
      have h2 : HasDerivAt (fun t => ((γ t, 0) : UA r × UA r)) (x - x₀, 0) t := (hγd t).prodMk (hasDerivAt_const t 0)
      exact (cA r).hasFDerivAt.comp_hasDerivAt t h2
    have hWd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => cA r (w (γ t), 0)) (OmA m (cA r (γ t, 0)) (cA r (x - x₀, 0)) (cA r (w (γ t), 0))) t := fun t ht => by
      obtain ⟨h1, h2⟩ := hw.1 (γ t) (hγ t ht)
      have h3 : HasDerivAt (fun t => ((w (γ t), 0) : UA r × UA r)) (fderiv ℝ w (γ t) (x - x₀), 0) t := (h1.hasFDerivAt.comp_hasDerivAt t (hγd t)).prodMk (hasDerivAt_const t 0)
      rw [h2] at h3
      have h4 := (cA r).hasFDerivAt.comp_hasDerivAt t h3
      rw [omegaA hr] at h4; exact h4
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => bp (L (cA r (γ t, 0))) (cA r (w (γ t), 0))) 0 t := by
      intro t ht
      have h1 : HasDerivAt (fun t => bp (L (cA r (γ t, 0))) (cA r (w (γ t), 0))) (∑ k, ((-1 * OmA m (cA r (γ t, 0)) (cA r (x - x₀, 0)) (L (cA r (γ t, 0))) k) * cA r (w (γ t), 0) k +
          L (cA r (γ t, 0)) k * OmA m (cA r (γ t, 0)) (cA r (x - x₀, 0)) (cA r (w (γ t), 0)) k)) t :=
        HasDerivAt.fun_sum fun k _ => (hL.along (γ := fun t => cA r (γ t, 0)) (mem_UCA (hγ t ht) 0) (hz t) k).mul ((hasDerivAt_pi.1 (hWd t ht)) k)
      convert h1 using 1
      have h2 := OmA_symm m (cA r (γ t, 0)) (cA r (x - x₀, 0)) (L (cA r (γ t, 0))) (cA r (w (γ t), 0))
      unfold bp at h2
      rw [Finset.sum_add_distrib, ← h2, ← Finset.sum_add_distrib]
      exact (Finset.sum_eq_zero fun k _ => by ring).symm
    have h3 := constant_of_has_deriv_right_zero (f := fun t => bp (L (cA r (γ t, 0))) (cA r (w (γ t), 0))) (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
    simpa [γ] using h3
  funext k
  obtain ⟨L, h3, h4⟩ := fl_exists (-1) m (UCA_open _) (UCA_convex _) (UCA_reg _) (mem_UCA hx 0) (Pi.single k 1)
  have h5 := pair_const (UCA_convex _) h4 hΦ (mem_UCA h0 0) (mem_UCA hx 0)
  have h6 := key L h4
  rw [h, ← h6, h3] at h5
  simpa [bp, Pi.single_apply] using h5

/-- the phase of the wall `j` in the definition of `SIG_1` -/
noncomputable def phC (χ : Fin r → Bool) (m : ℕ) (j : Fin r) : ℂ := if χ j then Complex.I ^ m else 1

theorem phC_ne (χ : Fin r → Bool) (m : ℕ) (j : Fin r) : phC χ m j ≠ 0 := by
  unfold phC; split_ifs; exacts [pow_ne_zero _ Complex.I_ne_zero, one_ne_zero]

/-- **The sentence on one real point of the chamber.** -/
def BaseRealA (r : ℕ) (χ : Fin r → Bool) (m : ℕ) : Prop :=
  ∃ e : ℂ, e ≠ 0 ∧ ∃ w : Fin r → UA r → UA r, (∀ j, IsWallFlat (PhA r) aA m j (w j)) ∧ ∃ z ∈ chamber (aA (r := r)),
    ∃ ℓ : Fin r → CV (r + 1), (∀ i, ∑ k, ℓ i k = 0) ∧ (∀ i j, bp (ℓ i) (cA r (w j z, 0)) = if i = j then e / phC χ m j else 0) ∧ ∀ j, HVA m (cA r (z, 0)) (ℓ j)

/-- expansion in a dual system of the vectors with coordinate sum zero -/
theorem dual_expandA {ℓ w : Fin r → CV (r + 1)} {p : Fin r → ℂ} (hp : ∀ j, p j ≠ 0) (hl : ∀ i, ∑ k, ℓ i k = 0) (hw : ∀ i, ∑ k, w i k = 0)
    (h : ∀ i j, bp (ℓ i) (w j) = if i = j then p j else 0) (z : CV (r + 1)) (hz : ∑ k, z k = 0) (k : Fin (r + 1)) :
    z k = ∑ j, bp z (w j) / p j * ℓ j k := by
  classical
  let ℓ' : Fin (r + 1) → CV (r + 1) := Fin.snoc ℓ (fun _ => 1)
  let w' : Fin (r + 1) → CV (r + 1) := Fin.snoc w (fun _ => 1)
  let p' : Fin (r + 1) → ℂ := Fin.snoc p (r + 1 : ℂ)
  have hn : (r + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero r)
  have h1 := dual_expand (r + 1) (ℓ := ℓ') (w := w') (p := p') (fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [p', Fin.snoc_last]; exact hn
    · simp only [p', Fin.snoc_castSucc]; exact hp j) (fun i j => by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [ℓ', w', p', bp]
    · simp only [ℓ', w', p', Fin.snoc_last, Fin.snoc_castSucc, bp, one_mul, hw]; rw [ite_eq_right (Fin.castSucc_lt_last j).ne']
    · simp only [ℓ', w', p', Fin.snoc_last, Fin.snoc_castSucc, bp, mul_one, hl]; rw [ite_eq_right (Fin.castSucc_lt_last i).ne]
    · simp only [ℓ', w', p', Fin.snoc_castSucc, h, Fin.castSucc_inj]) z k
  rw [Fin.sum_univ_castSucc] at h1
  simp only [ℓ', w', p', Fin.snoc_castSucc, Fin.snoc_last] at h1
  rw [h1]
  have : bp z (fun _ => 1) = 0 := by simpa [bp] using hz
  rw [this]; simp

/-- **The period property at each point of `SIG_1`.** -/
def PointPeriodsA (r : ℕ) (χ : Fin r → Bool) (m : ℕ) : Prop :=
  ∃ e : ℂ, e ≠ 0 ∧ ∀ z ∈ REDS.SIG1S (PhA r) aA χ m (r + 1), cA r z = 0 ∨ HasA m e (cA r z)

set_option maxHeartbeats 1600000 in
/-- **From one real point to all points of `SIG_1`.** -/
theorem point_of_baseA (hr : 1 ≤ r) {χ : Fin r → Bool} {m : ℕ} (hm : Odd m) (H : BaseRealA r χ m) : PointPeriodsA r χ m := by
  classical
  have hm1 : 1 ≤ m := hm.pos
  obtain ⟨e, he, w, hw, z₀, hz₀, ℓ, hℓs, hℓ, hHV⟩ := H
  set κ : ℝ := m * (r + 1 : ℕ) / 2 + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  have hkp : kpA (r + 1) m = (κ : ℂ) := by unfold kpA; rw [hκ]; push_cast; ring
  have hkp0 : kpA (r + 1) m ≠ 0 := by rw [hkp]; exact_mod_cast hκ0.ne'
  refine ⟨e * kpA (r + 1) m, mul_ne_zero he hkp0, fun X hX => ?_⟩
  by_cases hX0 : cA r X = 0
  · exact Or.inl hX0
  refine Or.inr ?_
  obtain ⟨c, hc, ⟨v, δ, hδ, hst⟩, hval⟩ := hX
  have hz₀U : cA r (z₀, 0) ∈ UCA (r + 1) := mem_UCA hz₀ 0
  have Uo := UCA_open (r + 1)
  have Uc := UCA_convex (r + 1)
  have Ur := UCA_reg (r + 1)
  choose Φ₀ h1 h2 using fun j => fl_exists 1 m Uo Uc Ur hz₀U (cA r (w j z₀, 0))
  choose L₀ h3 h4 using fun j => fl_exists (-1) m Uo Uc Ur hz₀U (ℓ j)
  have hp0 : ∀ j, e / phC χ m j ≠ 0 := fun j => div_ne_zero he (phC_ne χ m j)
  have hℓ0 : ∀ j, ℓ j ≠ 0 := fun j h => by
    have h5 := hℓ j j
    rw [ite_eq_left rfl, h] at h5
    exact hp0 j (h5.symm.trans (by simp [bp]))
  have hne : ∀ j, ∀ z ∈ UCA (r + 1), L₀ j z ≠ 0 := fun j z hz => fl_ne Uo Uc Ur (h4 j) hz₀U (by rw [h3]; exact hℓ0 j) hz
  let C : ℝ → CV (r + 1) := fun t => cA r (c t)
  have hCc : ContinuousOn C (Icc 0 1) := (cA r).continuous.comp_continuousOn hc.cont
  have hCd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt C (cA r (deriv c t)) t := fun t ht =>
    (cA r).hasFDerivAt.comp_hasDerivAt t (hc.diff t ht).hasDerivAt
  have hC0 : c 0 = ((c 0).1, 0) := by rw [← hc.start_real]
  have hCr : ∀ t ∈ Ico (0 : ℝ) 1, C t ∈ RegA (r + 1) := fun t ht => regA_c hr (hc.regular t ht)
  have hC0U : C 0 ∈ UCA (r + 1) := by simp only [C]; rw [hC0]; exact mem_UCA hc.start_mem 0
  have i01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  obtain ⟨S, hS0, hS1, hSU⟩ : ∃ S, 0 < S ∧ S ≤ 1 ∧ ∀ t ∈ Ico 0 S, C t ∈ UCA (r + 1) := by
    have h5 := (hCc 0 i01).eventually (Uo.mem_nhds hC0U)
    rw [eventually_nhdsWithin_iff] at h5
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
    exact ⟨min ε 1, by positivity, min_le_right _ _, fun t ht => h6 t (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_le (min_le_left _ _))
      ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).le⟩⟩
  have St0 : St m C (fun j => cA r (w j (c 0).1, 0)) (fun i j => if i = j then e / phC χ m j else 0) 0 S (UCA (r + 1)) Φ₀ L₀ (fun j t => Φ₀ j (C t)) :=
    { T0 := le_refl _, TS := hS0, S1 := hS1, op := Uo, cv := Uc, rg := Ur, inU := hSU, fl := h2, dl := h4, ne := hne
      hv := fun j => HV_convex hm Uo Uc Ur (h4 j) (hne j) hz₀U (by rw [h3]; exact hHV j)
      lz := fun j z hz => by rw [fl_sum Uc (h4 j) hz₀U hz, h3]; exact hℓs j
      bpc := fun i j z hz => by rw [pair_const Uc (h4 i) (h2 j) hz₀U hz, h1, h3]; exact hℓ i j
      w0 := fun j => by simp only [C]; rw [hC0]; exact wall_eqA hr (hw j) (h2 j) hz₀ hc.start_mem (h1 j)
      wc := fun j t ht => ((h2 j).cont (hSU t ht)).comp_continuousWithinAt ((hCc t ⟨ht.1, ht.2.le.trans hS1⟩).mono fun s hs => ⟨hs.1, hs.2.le.trans hS1⟩)
      wd := fun j t ht => fl_curve (h2 j) (hSU t ⟨ht.1.le, ht.2⟩) (hCd t ⟨ht.1, ht.2.trans_le hS1⟩).differentiableAt
      wΦ := fun j t _ => rfl }
  set x := cA r X with hx
  set vv := cA r v with hvv
  have hC : ∀ s : ℝ, 0 ≤ s → s ≤ δ → C (1 - s) = x + (s : ℂ) • vv := by
    intro s hs hs2
    simp only [C]
    rw [hst (1 - s) ⟨by linarith, by linarith⟩, sub_sub_cancel]
    rw [map_add, map_smul]
    funext k; simp [x, vv]
  obtain ⟨V, hVo, hVc, hVr, ε, hε, hεδ, hVin⟩ := ray_convex (x := x) (v := vv) (δ := min δ 1) (by positivity) (fun s hs => by
    rw [← hC s hs.1.le (hs.2.trans (min_le_left _ _))]
    exact hCr _ ⟨by linarith [hs.2.trans (min_le_right δ 1)], by linarith [hs.1]⟩)
  obtain ⟨T, Φ, L, W, hτT, HT⟩ := St0.reach hm hCc (fun t ht => (hCd t ht).differentiableAt) hCr (τ := 1 - ε) (by linarith) hVo hVc hVr (fun t ht => by
    have h5 := hVin (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [← hC (1 - t) (by linarith [ht.2]) (by linarith [ht.1, hεδ, min_le_left δ 1]), sub_sub_cancel] at h5
    exact h5)
  set δ₂ := 1 - T with hδ₂
  have hδ₂0 : 0 < δ₂ := by have := HT.TS; linarith
  have hδ₂ε : δ₂ ≤ ε := by linarith
  let z : ℝ → CV (r + 1) := fun s => x + (s : ℂ) • vv
  have hzV : ∀ s ∈ Ioc 0 δ₂, z s ∈ V := fun s hs => hVin s ⟨hs.1, hs.2.trans hδ₂ε⟩
  have hzC : ∀ s ∈ Ioc 0 δ₂, C (1 - s) = z s := fun s hs => hC s hs.1.le ((hs.2.trans hδ₂ε).trans (hεδ.trans (min_le_left _ _)))
  have hxs : ∑ k, x k = 0 := cA_sum X
  have hvs : ∑ k, vv k = 0 := cA_sum v
  have hzs : ∀ s, ∑ k, z s k = 0 := fun s => by
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hxs, hvs]; simp
  let av : CV (r + 1) → ℂ := fun u => (∑ k, u k) / (r + 1 : ℂ)
  have hcp : ∀ u : CV (r + 1), cA r (pA r u) = fun k => u k - av u := fun u => funext fun k => cA_pA u k
  have hlim : ∀ j, ∃ y : ℝ, Tendsto (fun s => bp (z s) (Φ j (z s))) (𝓝[>] 0) (𝓝 (kpA (r + 1) m * y / phC χ m j)) := by
    intro j
    have hflat : IsFlatAlong (PhA r) aA m c (fun t => pA r (W j t)) := by
      refine ⟨(pA r).continuous.comp_continuousOn (HT.wc j), fun t ht => ?_⟩
      have h5 := (pA r).hasFDerivAt.comp_hasDerivAt t (HT.wd j t ht)
      rw [(hCd t ht).deriv] at h5
      have h6 : OmA m (C t) (cA r (deriv c t)) (W j t) = cA r (omega (PhA r) aA m (c t) (deriv c t) (pA r (W j t))) := by
        rw [omegaA hr, hcp, OmA_shift]
      rw [h6, pA_cA] at h5; exact h5
    obtain ⟨y, hy⟩ := hval j (w j) (hw j) _ hflat (by
      show pA r (W j 0) = _
      rw [HT.w0 j]; exact pA_cA _)
    refine ⟨y, ?_⟩
    have hs : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ => 1 - s := by fun_prop
        have h5 := this.tendsto 0
        rw [sub_zero] at h5; exact h5.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have : (0 : ℝ) < s := hs
        show 1 - s < 1; linarith
    have h5 := ((hy.comp hs).const_mul (kpA (r + 1) m)).div_const (phC χ m j)
    refine h5.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hδ₂0] with s hs2
    have h6 : (1 - s) ∈ Ico T 1 := ⟨by linarith [hs2.2], by linarith [hs2.1]⟩
    have h7 : (1 + m * ((r + 1 : ℕ) : ℂ) / 2) = kpA (r + 1) m := by unfold kpA; push_cast; ring
    simp only [Function.comp]
    rw [h7, cdotA, hcp, bp_shift _ _ (cA_sum _), HT.wΦ j _ h6]
    show kpA (r + 1) m * (phC χ m j * (bp (C (1 - s)) (Φ j (C (1 - s))) / kpA (r + 1) m)) / phC χ m j = _
    rw [hzC s hs2]
    have := phC_ne χ m j
    field_simp
  choose y hy using hlim
  have hexp : ∀ s ∈ Ioc 0 δ₂, ∀ k, z s k = ∑ j, bp (z s) (Φ j (z s)) / (e / phC χ m j) * L j (z s) k := by
    intro s hs k
    have h8 := dual_expandA (ℓ := fun j => L j (z s)) (w := fun j k => Φ j (z s) k - av (Φ j (z s))) hp0 (fun j => HT.lz j _ (hzV s hs)) (fun j => by
      rw [← hcp]; exact cA_sum _) (fun i j => by rw [bp_shift _ _ (HT.lz i _ (hzV s hs))]; exact HT.bpc i j _ (hzV s hs)) (z s) (hzs s) k
    rw [h8]
    exact Finset.sum_congr rfl fun j _ => by rw [bp_shift _ _ (hzs s)]
  have hdr := drift (m := m) (x := x) (v := vv) hδ₂0 (z := z) (fun s k => by simp [z]) (fun s hs j k hjk => hVr (hzV s hs) j k hjk) hvs
    (l := fun j s => L j (z s)) (fun j s hs k => by
      have hγ : HasDerivAt z vv s := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := s)).smul_const vv).const_add x
        simpa [z] using this
      have := (HT.dl j).along (γ := z) (hzV s hs) hγ k
      rwa [neg_one_mul] at this)
    (φ := fun j s => bp (z s) (Φ j (z s)) / (e / phC χ m j)) hexp
    (c := fun j => kpA (r + 1) m * y j / e) (fun j => by
      have h5 := (hy j).div_const (e / phC χ m j)
      have h6 : kpA (r + 1) m * y j / phC χ m j / (e / phC χ m j) = kpA (r + 1) m * y j / e := by
        have := phC_ne χ m j; field_simp
      rwa [h6] at h5)
  let q : Fin r → ℝ := fun j => κ * y j
  let Lr : CV (r + 1) → CV (r + 1) := fun z => ∑ j, (q j : ℂ) • L j z
  have hLr : Tendsto (fun s => Lr (z s)) (𝓝[>] 0) (𝓝 (e • x)) := by
    have h5 := hdr.const_smul e
    refine h5.congr' (Eventually.of_forall fun s => ?_)
    funext k
    simp only [Lr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [q]; rw [hkp]; push_cast; field_simp
  have hzl : Tendsto z (𝓝[>] 0) (𝓝 x) := by
    have h5 : Continuous z := by fun_prop
    have h6 := h5.tendsto 0
    have h7 : z 0 = x := by simp [z]
    rw [h7] at h6; exact h6.mono_left nhdsWithin_le_nhds
  let yy : ℝ → CV (r + 1) := fun s k => Lr (z s) k - e * z s k
  have hyy : Tendsto yy (𝓝[>] 0) (𝓝 0) := by
    have h5 := hLr.sub (hzl.const_smul e)
    rw [sub_self] at h5
    exact h5
  have hHS : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ h, HSA m e (z s) (yy s) h := by
    filter_upwards [Ioc_mem_nhdsGT hδ₂0, hLr.eventually_ne (smul_ne_zero he hX0)] with s hs h6
    obtain ⟨R, hR, hSp⟩ := SpA_ex (hVr (hzV s hs)) 3 (by norm_num)
    exact HVA.scalar hm1 hR hSp h6 (HVA.sum hm1 hR hSp Finset.univ (l := fun j => L j (z s)) (fun j => HT.hv j _ (hzV s hs)) q) e
  let h : ℝ → ℂ → ℝ := fun s => if H : ∃ h, HSA m e (z s) (yy s) h then H.choose else fun _ => 0
  refine endA_height (by omega) hm1 (mul_ne_zero he hkp0) (x := x) (v := vv) hyy (h := h) ?_
  filter_upwards [hHS] with s hs
  simp only [h, dite_eq_left hs]; exact hs.choose_spec

theorem isFormA {D : ℕ} {g : CV (r + 1) → ℂ} (hg : IsF D g) : IsForm (E := UA r) (⊤ : Subring ℂ) D fun z => g (cA r z) := by
  classical
  obtain ⟨P, h1, h2⟩ := hg
  refine ⟨r + 1, fun k => prA r (Pi.single k 1), P, h1, fun _ => Subring.mem_top _, fun z => ?_⟩
  show g (cA r z) = _
  rw [h2]
  congr 2
  funext k
  have h3 : ∀ x : UA r, ⟪prA r (Pi.single k 1), x⟫_ℝ = x.1 k := fun x => by
    show ⟪(prA r (Pi.single k 1)).1, x.1⟫_ℝ = _
    rw [PiLp.inner_apply]
    simp only [prA_apply, RCLike.inner_apply, conj_trivial, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, UA_sum, zero_mul, sub_zero, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [cval, h3, cA_apply]

theorem inv_of_symA (hr : 1 ≤ r) (g : CV (r + 1) → ℂ) (hg : ∀ (τ : Equiv.Perm (Fin (r + 1))) x, g (fun l => x (τ l)) = g x) :
    ∀ w ∈ reflGroup (PhA r), ∀ z : UA r × UA r, g (cA r (w z.1, w z.2)) = g (cA r z) := by
  intro w hw
  rw [reflGroup_eq (realizes_A hr).root (realizes_A hr).simple] at hw
  unfold simpleGroup at hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro z
    rw [← hg (Equiv.swap i.castSucc i.succ) (cA r z)]
    congr 1; funext k
    simp only [cA_apply, refl_aA]
  | one => intro z; rfl
  | mul x y _ _ hx hy => intro z; exact (hx (y z.1, y z.2)).trans (hy z)
  | inv x _ hx =>
    intro z
    have := hx (x⁻¹ z.1, x⁻¹ z.2)
    simp only [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply] at this ⊢
    exact this.symm

theorem posodd_of_baseA (hr : 1 ≤ r) (m : ℕ) (hm : Odd m) (H : ∀ χ, IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ → BaseRealA r χ m) :
    REDS.POSODDS (fun i j : Fin r => (CartanMatrix.A r i j : ℝ)) m := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  intro χ hχ E _ _ _ Φ a ha l hl
  refine REDS.goodForm_transferS (realizes_A hr) ha ?_
  have ho := order_A hr l hl
  obtain ⟨e, he, hh⟩ := point_of_baseA hr hm (H χ hχ)
  obtain ⟨g, g1, g2, g3, g4⟩ := core_A (N := r + 1) (by omega) hm.pos he
  have key : REDS.GoodFormS ⊤ (fun w => 0 < w.re) (PhA r) aA χ m (r + 1) := by
    refine ⟨fun z => g (cA r z), isFormA g1, inv_of_symA hr g g2, fun z hz hz0 => ?_⟩
    have h0 : cA r z ≠ 0 := fun h => hz0 (by rw [← pA_cA z, h, map_zero])
    refine g4 _ ((hh z hz).resolve_left h0) ?_
    by_contra h1
    push Not at h1
    apply h0
    have h2 := cA_sum z
    rw [Finset.sum_congr rfl fun k _ => h1 k 0] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : cA r z 0 = 0 := (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast Nat.succ_ne_zero r)
    funext k; rw [h1 k 0, h3]; rfl
  convert key using 1

end ANPOS

end partA11

section partA12

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open FOLDU THMRED Metric Set Filter Topology

open scoped InnerProductSpace

namespace ANPOS

open DNPOS

set_option autoImplicit false

variable {r : ℕ}

theorem OA_sum0 (m : ℕ) (z ξ W : RV (r + 1)) : ∑ k, OA m z ξ W k = 0 := by
  have h1 := OA_symm m z ξ (fun _ => 1) W
  have h2 : OA m z ξ (fun _ => 1) = 0 := by funext k; simp [OA]
  rw [h2] at h1
  simpa [bpR] using h1.symm

/-- the field on the space of type `A_r` -/
noncomputable def liftA (w : RV (r + 1) → RV (r + 1)) (x : UA r) : UA r := prA r (w (coA x))

theorem co_pr {w : RV (r + 1)} (h : ∑ k, w k = 0) : coA (prA r w) = w := by
  funext k; show (prA r w).1 k = _; rw [prA_apply, h]; simp

/-- **The field `W_i` is wall flat.** -/
theorem wallflatA (hr : 1 ≤ r) {m : ℕ} (hm : Odd m) {W : Fin (r + 1) → RV (r + 1) → RV (r + 1)} (H : WFA m W) (i : Fin r) : IsWallFlat (PhA r) aA m i (liftA (W i.castSucc)) := by
  have hi : i.castSucc.val + 1 < r + 1 := by simp
  have hs := H.sum0 hm hi
  refine ⟨fun x hx => ?_, fun y hy hiy => ?_⟩
  · have hx' := (mem_chA x).1 hx
    choose D h1 h2 using H.rf i.castSucc _ hx'
    let e : UA r →L[ℝ] RV (r + 1) := LinearMap.toContinuousLinearMap { toFun := coA, map_add' := fun x y => by funext k; simp [coA], map_smul' := fun c x => by funext k; simp [coA] }
    have he : ∀ x, e x = coA x := fun x => rfl
    have h3 : HasFDerivAt (W i.castSucc) (ContinuousLinearMap.pi D) (e x) := hasFDerivAt_pi.2 h1
    have h4 : HasFDerivAt (liftA (W i.castSucc)) ((prA r).comp ((ContinuousLinearMap.pi D).comp e)) x := (prA r).hasFDerivAt.comp x (h3.comp x e.hasFDerivAt)
    refine ⟨h4.differentiableAt, fun u => ?_⟩
    have hinj : Function.Injective (cA r) := fun a b h => by rw [← pA_cA a, h, pA_cA]
    apply hinj
    rw [omegaA hr, cA_co, cA_co, cA_co, cA_co]
    have h5 : coA (liftA (W i.castSucc) x) = W i.castSucc (coA x) := co_pr (hs _ hx')
    have h6 : fderiv ℝ (liftA (W i.castSucc)) x u = prA r (OA m (coA x) (coA u) (W i.castSucc (coA x))) := by
      rw [h4.fderiv]
      show prA r (fun k => D k (coA u)) = _
      congr 1; funext k; rw [h2, one_mul]
    rw [h5, h6, co_pr (OA_sum0 _ _ _ _)]
    funext k; exact (OA_eq _ _ _ _ k).symm
  · have h1 : Tendsto coA (𝓝[chamber (aA (r := r))] y) (𝓝[ChA (r + 1)] (coA y)) :=
      tendsto_nhdsWithin_iff.2 ⟨(coA_cont.tendsto y).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx => (mem_chA x).1 hx⟩
    rw [inner_aA] at hiy
    refine ((gapA_wall hm (j := i.castSucc) (k := i.succ) (by simp) (H.gp i.castSucc hi) (y := coA y) (sub_eq_zero.1 hiy)).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h5 : coA (liftA (W i.castSucc) x) = W i.castSucc (coA x) := co_pr (hs _ ((mem_chA x).1 hx))
    simp only [Function.comp, fR]
    rw [← h5]
    show bpR (coA x) (coA (liftA (W i.castSucc) x)) = ⟪x.1, (liftA (W i.castSucc) x).1⟫_ℝ
    rw [PiLp.inner_apply]; unfold bpR
    exact Finset.sum_congr rfl fun k _ => by simp [coA, mul_comm]

/-- two neighbours in the diagram -/
theorem col_stepA (hr : 1 ≤ r) {χ : Fin r → Bool} (h : IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ) : ∀ i : Fin r, (χ i = true ↔ (Even (i.val + 1) ↔ ¬ χ ⟨0, hr⟩ = true)) := by
  have h1 : ∀ i j : Fin r, i.val + 1 = j.val → χ i ≠ χ j := fun i j hij => h i j (fun h => by rw [h] at hij; omega) (by
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num)
  have h3 : ∀ d : ℕ, ∀ hd : d < r, (χ ⟨d, hd⟩ = true ↔ (Even (d + 1) ↔ ¬ χ ⟨0, hr⟩ = true)) := by
    intro d
    induction d with
    | zero => intro hd; simp
    | succ d ih =>
      intro hd
      have h4 := ih (by omega)
      have h5 := h1 ⟨d, by omega⟩ ⟨d + 1, by omega⟩ rfl
      rw [Nat.even_add_one]
      revert h4 h5
      cases χ ⟨d, by omega⟩ <;> cases χ ⟨d + 1, by omega⟩ <;> cases χ ⟨0, hr⟩ <;> simp
  exact fun i => h3 i.val i.2

theorem HVA.neg {n m : ℕ} {z l : CV n} (H : HVA m z l) : HVA m z (-l) := by
  have := HVA.smul H (-1)
  simpa using this

/-- **The sentence on one real point holds.** -/
theorem baseRealA (hr : 1 ≤ r) (m : ℕ) (hm : Odd m) (χ : Fin r → Bool) (hχ : IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ) : BaseRealA r χ m := by
  classical
  obtain ⟨W, H⟩ := WFA_ex (n := r + 1) hm
  have hz : v0 (r + 1) ∈ ChA (r + 1) := v0A_mem
  set z : UA r := prA r (v0 (r + 1)) with hzd
  have hzc : z ∈ chamber (aA (r := r)) := (mem_chA z).2 fun i j hij => by
    show (prA r _).1 j < (prA r _).1 i
    rw [prA_apply, prA_apply]; have := hz i j hij; linarith
  have hz' : coA z ∈ ChA (r + 1) := (mem_chA z).1 hzc
  obtain ⟨ℓ, d1⟩ := H.dual hm hz'
  have hla : ∀ x k, W (Fin.last r) x k = 1 := H.la (Fin.last r) rfl
  have hls : ∀ i : Fin r, ∑ k, ℓ i.castSucc k = 0 := fun i => by
    have h1 := d1 i.castSucc (Fin.last r)
    rw [ite_eq_right (Fin.castSucc_lt_last i).ne] at h1
    simpa [bpR, hla] using h1
  obtain ⟨R, hR, hSp⟩ := SpA_ex (n := r + 1) (z := Zc (coA z)) (fun j k hjk h => ChA_reg hz' j k hjk (by simp only [Zc] at h; exact_mod_cast h)) 3 (by norm_num)
  have hHV : ∀ i : Fin r, HVA m (Zc (coA z)) (th (i.val + 1) • Zc (ℓ i.castSucc)) := fun i => by
    refine dualA_HV hm H hz' hR hSp (i := i.castSucc) (fun h => ?_) fun j hj => by rw [d1, ite_eq_right fun h => hj h.symm]
    have := d1 i.castSucc i.castSucc; rw [h] at this; simp [bpR] at this
  have hIm : Complex.I ^ m = Complex.I ∨ Complex.I ^ m = -Complex.I := by
    have : (Complex.I ^ m) ^ 2 = Complex.I ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq, hm.neg_one_pow]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  obtain ⟨e, he, hph⟩ : ∃ e : ℂ, e ≠ 0 ∧ ∀ i : Fin r, e / phC χ m i = th (i.val + 1) ∨ e / phC χ m i = -th (i.val + 1) := by
    have hc := col_stepA hr hχ
    have i1 : (Complex.I)⁻¹ = -Complex.I := Complex.inv_I
    by_cases hb : ¬ χ ⟨0, hr⟩ = true
    · refine ⟨Complex.I, Complex.I_ne_zero, fun i => ?_⟩
      have h3 : χ i = true ↔ Even (i.val + 1) := by have := hc i; tauto
      unfold phC th
      by_cases h4 : χ i = true
      · rw [ite_eq_left h4, ite_eq_left (h3.1 h4)]
        rcases hIm with h | h <;> rw [h]
        · left; exact div_self Complex.I_ne_zero
        · right; rw [div_neg, div_self Complex.I_ne_zero]
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 (h3.2 h)]; left; simp
    · refine ⟨1, one_ne_zero, fun i => ?_⟩
      have h3 : χ i = true ↔ ¬ Even (i.val + 1) := by have := hc i; tauto
      unfold phC th
      by_cases h4 : χ i = true
      · rw [ite_eq_left h4, ite_eq_right (h3.1 h4)]
        rcases hIm with h | h <;> rw [h]
        · right; rw [one_div, i1]
        · left; rw [one_div, inv_neg, i1, neg_neg]
      · rw [ite_eq_right h4, ite_eq_left (by by_contra h; exact h4 (h3.2 h))]; left; simp
  refine ⟨e, he, fun i => liftA (W i.castSucc), fun i => wallflatA hr hm H i, z, hzc, fun i => (e / phC χ m i) • Zc (ℓ i.castSucc), fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Zc]
    rw [← Complex.ofReal_sum, hls]; simp
  · rw [cA_co]
    have h3 : coA (liftA (W j.castSucc) z) = W j.castSucc (coA z) := co_pr (H.sum0 hm (by simp) _ hz')
    rw [h3]
    have h4 : bp ((e / phC χ m i) • Zc (ℓ i.castSucc)) (Zc (W j.castSucc (coA z))) = (e / phC χ m i) * bp (Zc (ℓ i.castSucc)) (Zc (W j.castSucc (coA z))) := by
      unfold bp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h4, bpR_eq, d1]
    simp only [Fin.castSucc_inj]
    split_ifs with h5
    · rw [h5]; simp
    · simp
  · rw [cA_co]
    show HVA m (Zc (coA z)) ((e / phC χ m i) • Zc (ℓ i.castSucc))
    rcases hph i with h | h <;> rw [h]
    · exact hHV i
    · rw [neg_smul]; exact HVA.neg (hHV i)

/-- **POSODD for the type `A_r`**, for the repaired set `SIG1S`: each rank `r ≥ 1` and each odd level `m`. -/
theorem anpos.{v} (hr : 1 ≤ r) (m : ℕ) (hm : Odd m) : REDS.POSODDS.{v} (fun i j : Fin r => (CartanMatrix.A r i j : ℝ)) m :=
  posodd_of_baseA hr m hm fun χ hχ => baseRealA hr m hm χ hχ

theorem gramA (r : ℕ) : gramOf (CoxeterMatrix.A r) = fun i j => (CartanMatrix.A r i j : ℝ) := by
  have h1 : ∀ i j, (CoxeterMatrix.A r) i j = if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 := fun i j => rfl
  rw [gramOf_int fun i j => by rw [h1]; split_ifs <;> simp]
  funext i j
  simp only [intGram, CartanMatrix.A, Matrix.of_apply, h1]
  by_cases h : i = j
  · simp [h]
  · by_cases h2 : j.val + 1 = i.val ∨ i.val + 1 = j.val
    · simp [h, h2, h2.symm]
    · have h3 : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := fun h3 => h2 (Or.symm h3)
      rw [ite_eq_right h, ite_eq_right h2, ite_eq_right h, ite_eq_right h3]; norm_num

/-- the same for the Gram matrix of the Coxeter matrix `A_r` -/
theorem levelone_A.{v} : ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, Odd m → REDS.POSODDS.{v} (gramOf (CoxeterMatrix.A r)) m := fun r hr m hm => by
  rw [gramA]; exact anpos hr m hm

end ANPOS

end partA12

section partA13

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open FOLDU THMRED Finset

open scoped InnerProductSpace

namespace ANPOS

open DNPOS

set_option autoImplicit false

/-- the block of a node: the parity -/
def pbl (r : ℕ) : Fin r → Fin 2 := fun i => ⟨i.val % 2, Nat.mod_lt _ two_pos⟩

/-- the weight `sin(π (i+1) / (r+1))` -/
noncomputable def swt (r : ℕ) : Fin r → ℝ := fun i => Real.sin (Real.pi * (i.val + 1) / (r + 1))

theorem folding_I {r : ℕ} (hr : 2 ≤ r) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {a : Fin r → E}
    (ha : ∀ i j, ⟪a i, a j⟫_ℝ = (CartanMatrix.A r i j : ℝ)) : IsFolding a (pbl r) (swt r) (fun _ _ => 2 * Real.cos (Real.pi / (r + 1))) := by
  classical
  have hr1 : (0 : ℝ) < r + 1 := by positivity
  let D : ℕ → ℝ := fun j => Real.sin (Real.pi * j / (r + 1))
  have hD0 : D 0 = 0 := by simp [D]
  have hDr : D (r + 1) = 0 := by
    simp only [D]; push_cast; rw [mul_div_assoc, div_self hr1.ne', mul_one, Real.sin_pi]
  have hrec : ∀ j : ℕ, D j + D (j + 2) = 2 * Real.cos (Real.pi / (r + 1)) * D (j + 1) := fun j => by
    simp only [D]; push_cast
    rw [show Real.pi * j / (r + 1) = Real.pi * (j + 1) / (r + 1) - Real.pi / (r + 1) by ring, show Real.pi * (j + 2) / (r + 1) = Real.pi * (j + 1) / (r + 1) + Real.pi / (r + 1) by ring,
      Real.sin_sub, Real.sin_add]; ring
  have hsw : ∀ i : Fin r, swt r i = D (i.val + 1) := fun i => by simp only [swt, D]; push_cast; rfl
  refine folding_of_adj (fun i k => i.val + 1 = k.val ∨ k.val + 1 = i.val) ?_ ?_ ?_ ?_ ?_
  · intro i k
    rw [ha]; simp only [CartanMatrix.A, Matrix.of_apply]
    split_ifs <;> simp
  · intro j
    exact ⟨⟨j.val, by omega⟩, Fin.ext (by simp only [pbl]; omega)⟩
  · intro i
    have hi : (i.val : ℝ) + 1 < r + 1 := by have := i.2; exact_mod_cast Nat.succ_lt_succ this
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hr1]; exact mul_lt_mul_of_pos_left hi Real.pi_pos
  · intro i k hik h
    simp only [pbl, Fin.ext_iff] at h
    omega
  · intro i l hil
    have hil' : i.val % 2 ≠ l.val := fun h => hil (Fin.ext h)
    have hl := l.2
    have e0 : ∀ k : Fin r, (if pbl r k = l ∧ (i.val + 1 = k.val ∨ k.val + 1 = i.val) then swt r k else 0) = (if i.val + 1 = k.val then D (i.val + 2) else 0) + (if k.val + 1 = i.val then D i.val else 0) := by
      intro k
      rw [hsw]
      have h1 : (pbl r k = l ∧ (i.val + 1 = k.val ∨ k.val + 1 = i.val)) ↔ (i.val + 1 = k.val ∨ k.val + 1 = i.val) := by
        refine ⟨fun h => h.2, fun h => ⟨Fin.ext ?_, h⟩⟩
        simp only [pbl]; omega
      simp only [h1]
      by_cases h2 : i.val + 1 = k.val
      · rw [ite_eq_left (Or.inl h2), ite_eq_left h2, ite_eq_right (by omega), ← h2, add_zero]
      · by_cases h3 : k.val + 1 = i.val
        · rw [ite_eq_left (Or.inr h3), ite_eq_right h2, ite_eq_left h3, h3, zero_add]
        · rw [ite_eq_right (by tauto), ite_eq_right h2, ite_eq_right h3, zero_add]
    rw [sum_congr rfl fun k _ => e0 k, sum_add_distrib]
    have e1 : ∑ k : Fin r, (if i.val + 1 = k.val then D (i.val + 2) else 0) = D (i.val + 2) := by
      by_cases h : i.val + 1 < r
      · rw [sum_eq_single ⟨i.val + 1, h⟩ (fun k _ hk => ite_eq_right fun h' => hk (Fin.ext h'.symm)) (by simp), ite_eq_left rfl]
      · have h' : i.val + 2 = r + 1 := by have := i.2; omega
        rw [h', hDr]; simp
    have e2 : ∑ k : Fin r, (if k.val + 1 = i.val then D i.val else 0) = D i.val := by
      by_cases h : i.val = 0
      · rw [h, hD0]; simp
      · rw [sum_eq_single ⟨i.val - 1, by have := i.2; omega⟩ (fun k _ hk => ite_eq_right fun h' => hk (Fin.ext (by simp only; omega))) (by simp), ite_eq_left (by simp only; omega)]
    rw [e1, e2, hsw, add_comm, hrec]

theorem fold_I {r : ℕ} (hr : 2 ≤ r) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : Set E} {a : Fin r → E}
    (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ)) (ha : ∀ i j, ⟪a i, a j⟫_ℝ = (CartanMatrix.A r i j : ℝ)) :
    HasType (foldSimple a (pbl r) (swt r)) (CoxeterMatrix.I (r - 1)) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨h1, h2⟩ := fold_u h hs hI (folding_I hr ha)
  refine type_of_sq (fun j => h1.rootSystem.norm _ (h1.h4_simple.mem j)) h2 fun j l hjl => ?_
  have e : (CoxeterMatrix.I (r - 1)).M j l = r + 1 := by
    have h5 : (CoxeterMatrix.I (r - 1)).M j l = if j = l then 1 else r - 1 + 2 := rfl
    rw [h5, ite_eq_right hjl]; omega
  change 0 ≤ Real.cos (Real.pi / ((CoxeterMatrix.I (r - 1)).M j l : ℝ)) ∧ 4 * Real.cos (Real.pi / ((CoxeterMatrix.I (r - 1)).M j l : ℝ)) ^ 2 = _
  rw [e]; push_cast
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩, by ring⟩
  · have : 0 ≤ Real.pi / (r + 1 : ℝ) := by positivity
    linarith [Real.pi_pos]
  · have : (2 : ℝ) ≤ r + 1 := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr
                                 linarith
    exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos this

/-- **Type `I_2(k)`, `k = s + 2 ≥ 3`, every odd level** -/
theorem levelone_I.{v} : ∀ s : ℕ, 1 ≤ s → ∀ m : ℕ, Odd m → REDS.POSODDS.{v} (gramOf (CoxeterMatrix.I s)) m := fun s hs m hm => by
  have : Nonempty (Fin (s + 1)) := ⟨0⟩
  have h := realizes_A (r := s + 1) (by omega)
  exact REDS.reducesS h (folding_I (by omega) h.gram) (fold_I (by omega) h.root h.simple h.irred h.gram) m (anpos (by omega) m hm)

def UNIT_ANPOS.{v} : Prop :=
  (∀ r : ℕ, 1 ≤ r → ∀ m : ℕ, Odd m → REDS.POSODDS.{v} (gramOf (CoxeterMatrix.A r)) m) ∧
  (∀ s : ℕ, 1 ≤ s → ∀ m : ℕ, Odd m → REDS.POSODDS.{v} (gramOf (CoxeterMatrix.I s)) m)

theorem unitProof_ANPOS.{v} : UNIT_ANPOS.{v} := ⟨levelone_A, levelone_I⟩

end ANPOS

end partA13
