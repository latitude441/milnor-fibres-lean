/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-! # Expansion at periodic points: compactness, disk lifting, the Cauchy estimate

HAND PROOF. Let `Q` be a proper map of class C¹ (over `ℂ`) of a finite-dimensional complex space `L`, `U` open and bounded by `R`, `K ⊂ U`, `s > 0`, `Q⁻¹(U) ⊂ K`, `dQ_x` injective for `x ∈ K`, and
`a + s(x - a) ∈ U` for `a, x ∈ K`.
1. `Q` is a covering over `U`: it is a closed map, by the inverse function theorem it is a local homeomorphism on `Q⁻¹(U)`, and a fibre is compact and discrete, so finite (`covering`).
2. A holomorphic disk `f : {|z| < 1} → U` and a point `a` with `Q(a) = f(0)` have a holomorphic lift `g` with `g(0) = a`: the disk is simply connected, so there is a continuous lift; near each point it is a local inverse of
   `Q` composed with `f` (`lift_disk`).
3. The values of `g` are in `Q⁻¹(U)`, so in `K`. So `a + s(g - a)` is a disk in `U` with centre `a`. Its derivative at 0 is `s (dQ_a)⁻¹ f'(0)` (`disk_step`).
4. Let `Q^r(p) = p` with the orbit in `K` and `d(Q^r)_p v = μ v`, `v ≠ 0`. Then `μ ≠ 0`. One turn backwards along the orbit gives from a disk at `p` with the derivative `w = d(Q^r)_p w'` a disk at `p` with the derivative
   `s^r w'` (`disk_turn`). Start with the disk `p + z η v` and do `j` turns: there is a disk in `U` with centre `p` and derivative `(s^r/μ)^j η v`. Cauchy's estimate on the circle of radius 1/2 gives
   `(s^r/|μ|)^j η |v| ≤ 2R` for all `j`. So `|μ| ≥ s^r` (`expand`). -/

open Metric Set Filter Topology

namespace LeDirect

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]

/-- an injective endomorphism of a finite-dimensional space as a continuous equivalence -/
theorem exists_equiv (T : L →L[ℂ] L) (h : ∀ v, T v = 0 → v = 0) : ∃ e : L ≃L[ℂ] L, (e : L →L[ℂ] L) = T := by
  have hi : Function.Injective (T : L →ₗ[ℂ] L) := (injective_iff_map_eq_zero _).2 h
  refine ⟨(LinearEquiv.ofInjectiveEndo (T : L →ₗ[ℂ] L) hi).toContinuousLinearEquiv, ?_⟩
  ext v; rfl

/-- step 7: `Q` is a covering over `U` -/
theorem covering {Q : L → L} {U : Set L} (hQ : ContDiff ℂ 1 Q) (hp : Tendsto Q (cocompact L) (cocompact L))
    (hreg : ∀ x, Q x ∈ U → ∀ v, fderiv ℂ Q x v = 0 → v = 0) : IsCoveringMapOn Q U := by
  have : ProperSpace L := FiniteDimensional.proper ℂ L
  have hpr : IsProperMap Q := isProperMap_iff_tendsto_cocompact.2 ⟨hQ.continuous, hp⟩
  have hloc : IsLocalHomeomorphOn Q (Q ⁻¹' U) := by
    intro x hx
    obtain ⟨e, he⟩ := exists_equiv _ (hreg x hx)
    have h1 : HasStrictFDerivAt Q (e : L →L[ℂ] L) x := by
      rw [he]; exact hQ.contDiffAt.hasStrictFDerivAt one_ne_zero
    exact ⟨h1.toOpenPartialHomeomorph Q, h1.mem_toOpenPartialHomeomorph_source, rfl⟩
  refine IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hpr.isClosedMap (fun y hy => ?_) hloc
  refine (hpr.isCompact_preimage isCompact_singleton).finite (.of_openPartialHomeomorph Q subset_rfl fun x hx => ?_)
  obtain ⟨φ, h1, h2⟩ := hloc x (by rw [mem_preimage, show Q x = y from hx]; exact hy)
  exact ⟨φ, h1, h2.symm⟩

/-- step 8: a holomorphic disk in `U` lifts through `Q` -/
theorem lift_disk {Q : L → L} {U : Set L} (hQ : ContDiff ℂ 1 Q) (hp : Tendsto Q (cocompact L) (cocompact L))
    (hreg : ∀ x, Q x ∈ U → ∀ v, fderiv ℂ Q x v = 0 → v = 0) {f : ℂ → L} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hfU : MapsTo f (ball 0 1) U) {a : L} (ha : Q a = f 0) :
    ∃ g : ℂ → L, DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = a ∧ ∀ z ∈ ball (0 : ℂ) 1, Q (g z) = f z := by
  classical
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have : ContractibleSpace (ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, h0⟩
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := (covering hQ hp hreg).existsUnique_continuousMap_lifts
    (⟨fun z => f z.1, continuousOn_iff_continuous_domRestrict.1 hf.continuousOn⟩ : C(ball (0 : ℂ) 1, L))
    (a₀ := ⟨0, h0⟩) (e₀ := a) ha (fun z => hfU z.2)
  let g : ℂ → L := fun z => if h : z ∈ ball (0 : ℂ) 1 then F ⟨z, h⟩ else 0
  have hg : ∀ z (h : z ∈ ball (0 : ℂ) 1), g z = F ⟨z, h⟩ := fun z h => by simp only [g, dite_eq_left h]
  have hQg : ∀ z ∈ ball (0 : ℂ) 1, Q (g z) = f z := fun z h => by
    rw [hg z h]; exact congrFun hF ⟨z, h⟩
  have hgc : ContinuousOn g (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (ball (0 : ℂ) 1).domRestrict g = F := by funext z; exact hg z.1 z.2
    rw [this]; exact F.continuous
  refine ⟨g, fun z hz => ?_, by rw [hg 0 h0]; exact hF0, hQg⟩
  have hzn : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  obtain ⟨e, he⟩ := exists_equiv _ (hreg (g z) (by rw [hQg z hz]; exact hfU hz))
  have h1 : HasStrictFDerivAt Q (e : L →L[ℂ] L) (g z) := by
    rw [he]; exact hQ.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 : ∀ᶠ w in 𝓝 z, h1.localInverse Q e (g z) (f w) = g w := by
    have h3 := (hgc.continuousAt hzn).eventually h1.eventually_left_inverse
    filter_upwards [h3, hzn] with w hw hwb
    rw [← hQg w hwb]; exact hw
  have h4 : DifferentiableAt ℂ (h1.localInverse Q e (g z)) (f z) := by
    rw [← hQg z hz]; exact h1.to_localInverse.hasFDerivAt.differentiableAt
  have h5 : DifferentiableAt ℂ (fun w => h1.localInverse Q e (g z) (f w)) z :=
    h4.comp z (hf.differentiableAt hzn)
  exact (h5.congr_of_eventuallyEq (h2.mono fun w hw => hw.symm)).differentiableWithinAt

/-- there is a holomorphic disk in `U` with centre `c` and derivative `w` at the centre -/
def Disk (U : Set L) (c w : L) : Prop :=
  ∃ f : ℂ → L, DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) U ∧ f 0 = c ∧ HasDerivAt f w 0

section core
variable {Q : L → L} {U K : Set L} {s : ℝ}

/-- step 9: lift a disk and enlarge it by the factor `s` -/
theorem disk_step (hQ : ContDiff ℂ 1 Q) (hp : Tendsto Q (cocompact L) (cocompact L)) (hinv : ∀ x, Q x ∈ U → x ∈ K)
    (hreg : ∀ x ∈ K, ∀ v, fderiv ℂ Q x v = 0 → v = 0) (hexp : ∀ a ∈ K, ∀ x ∈ K, a + (s : ℂ) • (x - a) ∈ U)
    {a w : L} (ha : a ∈ K) (h : Disk U (Q a) (fderiv ℂ Q a w)) : Disk U a ((s : ℂ) • w) := by
  obtain ⟨f, hf, hfU, hf0, hfd⟩ := h
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  obtain ⟨g, hg, hg0, hgQ⟩ := lift_disk hQ hp (fun x hx => hreg x (hinv x hx)) hf hfU hf0.symm
  have hgK : ∀ z ∈ ball (0 : ℂ) 1, g z ∈ K := fun z hz => hinv _ (by rw [hgQ z hz]; exact hfU hz)
  have hgd : HasDerivAt g (deriv g 0) 0 := (hg.differentiableAt h0).hasDerivAt
  have h1 : HasDerivAt (fun z => Q (g z)) (fderiv ℂ Q a (deriv g 0)) 0 := by
    have h2 : HasFDerivAt Q (fderiv ℂ Q a) (g 0) := by
      rw [hg0]; exact (hQ.differentiable one_ne_zero a).hasFDerivAt
    exact h2.comp_hasDerivAt 0 hgd
  have h3 : HasDerivAt f (fderiv ℂ Q a (deriv g 0)) 0 :=
    h1.congr_of_eventuallyEq (by filter_upwards [h0] with z hz using (hgQ z hz).symm)
  have h4 : deriv g 0 = w := by
    have h5 := hreg a ha (deriv g 0 - w) (by rw [map_sub, h3.unique hfd, sub_self])
    exact sub_eq_zero.1 h5
  rw [h4] at hgd
  refine ⟨fun z => a + (s : ℂ) • (g z - a), ((hg.sub_const a).const_smul (s : ℂ)).const_add a,
    fun z hz => hexp a ha _ (hgK z hz), by simp [hg0], ?_⟩
  exact ((hgd.sub_const a).const_smul (s : ℂ)).const_add a

/-- step 10: the disk after one turn of the orbit -/
theorem disk_turn (hQ : ContDiff ℂ 1 Q) (hp : Tendsto Q (cocompact L) (cocompact L)) (hinv : ∀ x, Q x ∈ U → x ∈ K)
    (hreg : ∀ x ∈ K, ∀ v, fderiv ℂ Q x v = 0 → v = 0) (hexp : ∀ a ∈ K, ∀ x ∈ K, a + (s : ℂ) • (x - a) ∈ U)
    (r : ℕ) : ∀ {p w : L}, (∀ j, Q^[j] p ∈ K) → Disk U (Q^[r] p) (fderiv ℂ (Q^[r]) p w) → Disk U p ((s : ℂ) ^ r • w) := by
  induction r with
  | zero => intro p w _ h; simpa using h
  | succ r ih =>
    intro p w hK h
    have h1 : fderiv ℂ (Q^[r + 1]) p w = fderiv ℂ (Q^[r]) (Q p) (fderiv ℂ Q p w) := by
      rw [Function.iterate_succ, fderiv_comp p (((hQ.differentiable one_ne_zero).iterate r) (Q p)) (hQ.differentiable one_ne_zero p)]
      rfl
    rw [h1, Function.iterate_succ_apply] at h
    have h2 := ih (p := Q p) (w := fderiv ℂ Q p w) (fun j => by rw [← Function.iterate_succ_apply]; exact hK _) h
    rw [← map_smul] at h2
    have h3 := disk_step hQ hp hinv hreg hexp (hK 0) h2
    rwa [smul_smul, ← pow_succ'] at h3

omit [FiniteDimensional ℂ L] in
/-- the derivative of an iterate is injective along an orbit in `K` -/
theorem iter_inj (hQ : ContDiff ℂ 1 Q) (hreg : ∀ x ∈ K, ∀ v, fderiv ℂ Q x v = 0 → v = 0) (r : ℕ) :
    ∀ {p : L}, (∀ j, Q^[j] p ∈ K) → ∀ v, fderiv ℂ (Q^[r]) p v = 0 → v = 0 := by
  induction r with
  | zero => intro p _ v h; simpa using h
  | succ r ih =>
    intro p hK v h
    rw [Function.iterate_succ, fderiv_comp p (((hQ.differentiable one_ne_zero).iterate r) (Q p)) (hQ.differentiable one_ne_zero p)] at h
    exact hreg p (hK 0) v (ih (p := Q p) (fun j => by rw [← Function.iterate_succ_apply]; exact hK _) _ h)

/-- **Lemma 4** (step 11): strict expansion of the return derivative -/
theorem expand (hU : IsOpen U) (hKU : K ⊆ U) {R : ℝ} (hR : ∀ x ∈ U, ‖x‖ ≤ R) (hs : 0 < s)
    (hQ : ContDiff ℂ 1 Q) (hp : Tendsto Q (cocompact L) (cocompact L)) (hinv : ∀ x, Q x ∈ U → x ∈ K)
    (hreg : ∀ x ∈ K, ∀ v, fderiv ℂ Q x v = 0 → v = 0) (hexp : ∀ a ∈ K, ∀ x ∈ K, a + (s : ℂ) • (x - a) ∈ U)
    {r : ℕ} {p : L} (hK : ∀ j, Q^[j] p ∈ K) (hper : Q^[r] p = p) {μ : ℂ} {v : L} (hv : v ≠ 0)
    (hμ : fderiv ℂ (Q^[r]) p v = μ • v) : s ^ r ≤ ‖μ‖ := by
  have hμ0 : μ ≠ 0 := fun h => hv (iter_inj hQ hreg r hK v (by rw [hμ, h, zero_smul]))
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- the first disk
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p (hKU (hK 0))
  set η : ℝ := ε / ‖v‖ with hη
  have hη0 : 0 < η := div_pos hε hvn
  have hd0 : Disk U p ((η : ℂ) • v) := by
    refine ⟨fun z => p + z • ((η : ℂ) • v), by fun_prop, fun z hz => hεU ?_, by simp, ?_⟩
    · rw [mem_ball_zero_iff] at hz
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη0.le,
        hη, div_mul_cancel₀ _ hvn.ne']
      nlinarith
    · simpa using ((hasDerivAt_id (0 : ℂ)).smul_const ((η : ℂ) • v)).const_add p
  -- all disks
  have hd : ∀ j : ℕ, Disk U p (((s : ℂ) ^ r / μ) ^ j • ((η : ℂ) • v)) := by
    intro j
    induction j with
    | zero => simpa using hd0
    | succ j ih =>
      have h1 : fderiv ℂ (Q^[r]) p ((((s : ℂ) ^ r / μ) ^ j * η / μ) • v) = ((s : ℂ) ^ r / μ) ^ j • ((η : ℂ) • v) := by
        rw [map_smul, hμ, smul_smul, smul_smul, div_mul_cancel₀ _ hμ0]
      have h2 := disk_turn hQ hp hinv hreg hexp r hK (w := (((s : ℂ) ^ r / μ) ^ j * η / μ) • v) (by rw [hper, h1]; exact ih)
      have h3 : (s : ℂ) ^ r • (((s : ℂ) ^ r / μ) ^ j * η / μ) • v = ((s : ℂ) ^ r / μ) ^ (j + 1) • ((η : ℂ) • v) := by
        rw [smul_smul, smul_smul, pow_succ]; congr 1; ring
      rwa [h3] at h2
  -- the Cauchy estimate
  have hb : ∀ j : ℕ, (s ^ r / ‖μ‖) ^ j * ε ≤ R / (1 / 2) := by
    intro j
    obtain ⟨f, hf, hfU, -, hfd⟩ := hd j
    have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / 2) (C := R) (f := f) (by norm_num)
      ((hf.mono hsub).diffContOnCl_ball le_rfl) (fun z hz => hR _ (hfU (hsub (sphere_subset_closedBall hz))))
    rw [hfd.deriv, norm_smul, norm_smul, norm_pow, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hη0.le, hη, div_mul_cancel₀ _ hvn.ne'] at h1
    exact h1
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 1 < s ^ r / ‖μ‖ := (one_lt_div (norm_pos_iff.2 hμ0)).2 hlt
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop (R / (1 / 2) / ε)).exists
  rw [div_lt_iff₀ hε] at hj
  exact absurd (hb j) (not_le.2 hj)

end core
end LeDirect
