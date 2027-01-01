/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.BallNice

@[expose] public section

/-!
# The flat vector field of a wall

HAND PROOF. Let `a` be a simple system that spans the Euclidean space `E`. (1) `P_ex`, `Q_ex`: linear forms on `ℂ^B` are pairs of vectors of `E`, and points of `ℂ^B` are pairs of points of `E`, because `a` is a basis and the form is definite. (2) `edge_facts`: the functions `p_j` of the edge basis are the ones of the boundary
theorem on the closed tube (compare the expansions in the basis). So `p_j` commutes with the conjugation, and it is `0` on its wall. (3) `wall_ex`: let `w` be the gradient of `p_j` on the real chamber, as a vector by (1). On the real chamber `p_j` is real by (2), so the gradient is real. The equations of a solution `p_j` say that `w` is a
flat field of the system, and its flat function `⟨x, w(x)⟩` is a multiple of `p_j`, so it tends to `0` at the wall `j`.

FIDELITY. This is a support file; it states no printed result.
-/

namespace PLZ1S

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open HREALM (IsRealFormm sol_eqOn)

open BOUNDM (Goodm)

open FOLDU

open SETCMP

open Z3Flat (Nice RLim RlOn Sig IsRl good_nice rl_ex sector_nice sig_iff)

open scoped InnerProductSpace

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ψ : Set E} {a : B → E}

theorem orth_zero (hsp : Submodule.span ℝ (Set.range a) = ⊤) {y : E} (h : ∀ i, ⟪a i, y⟫_ℝ = 0) : y = 0 := by
  have h1 : ∀ v ∈ Submodule.span ℝ (Set.range a), ⟪v, y⟫_ℝ = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨i, rfl⟩ := hv; exact h i
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul r v _ hv => rw [real_inner_smul_left, hv, mul_zero]
  exact inner_self_eq_zero.1 (h1 y (by rw [hsp]; trivial))

theorem Lw_single (w : E × E) (i : B) : Lw a w (Pi.single i 1) = cval (a i) w := by
  rw [Lw_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- linear forms are vectors -/
theorem P_ex (hs : LinearIndependent ℝ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤) :
    ∃ P : ((B → ℂ) →L[ℂ] ℂ) →L[ℝ] (E × E), (∀ l, Lw a (P l) = l) ∧ ∀ w, P (Lw a w) = w := by
  have hinj : Function.Injective (LL a : (E × E) →L[ℝ] ((B → ℂ) →L[ℂ] ℂ)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [LL_apply] at hw
    have h1 : ∀ i, cval (a i) w = 0 := fun i => by rw [← Lw_single, hw]; rfl
    exact Prod.ext (orth_zero hsp fun i => congrArg Complex.re (h1 i)) (orth_zero hsp fun i => congrArg Complex.im (h1 i))
  let φ : E →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => (innerSL ℝ (a i)).toLinearMap
  have hφ : Function.Surjective φ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 ?_
    · rw [Module.finrank_eq_card_basis (Module.Basis.mk hs hsp.ge), Module.finrank_fintype_fun_eq_card]
    · refine (injective_iff_map_eq_zero _).2 fun y hy => orth_zero hsp fun i => ?_
      have := congrFun hy i
      simpa [φ] using this
  have hsurj : Function.Surjective (LL a : (E × E) →L[ℝ] ((B → ℂ) →L[ℂ] ℂ)) := fun l => by
    obtain ⟨y1, h1⟩ := hφ fun i => (l (Pi.single i 1)).re
    obtain ⟨y2, h2⟩ := hφ fun i => (l (Pi.single i 1)).im
    refine ⟨(y1, y2), ?_⟩
    rw [LL_apply]
    have h3 : ∀ i, Lw a (y1, y2) (Pi.single i 1) = l (Pi.single i 1) := fun i => by
      rw [Lw_single]
      have e1 := congrFun h1 i
      have e2 := congrFun h2 i
      simp only [φ, LinearMap.pi_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at e1 e2
      exact Complex.ext e1 e2
    refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    exact h3 i
  let e := (LinearEquiv.ofBijective (LL a : (E × E) →L[ℝ] ((B → ℂ) →L[ℂ] ℂ)).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨e.symm, fun l => ?_, fun w => ?_⟩
  · rw [← LL_apply]; exact e.apply_symm_apply l
  · rw [← LL_apply]; exact e.symm_apply_apply w

/-- points are coordinates -/
theorem Q_ex (hs : IsSimpleSystem Ψ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤) :
    ∃ Q : (E × E) →L[ℝ] (B → ℂ), (∀ z, Q (TC a z) = z) ∧ ∀ w, TC a (Q w) = w := by
  have hinj : Function.Injective (TC a) := fun z z' h => by
    rw [TC_apply, TC_apply, Prod.mk.injEq] at h
    have h1 := Tr_inj hs h.1
    have h2 := Tr_inj hs h.2
    exact funext fun i => Complex.ext (congrFun h1 i) (congrFun h2 i)
  have hT : ∀ y : E, ∃ x : B → ℝ, Tr a x = y := fun y => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (show y ∈ Submodule.span ℝ (Set.range a) by rw [hsp]; trivial)
    exact ⟨c, by rw [Tr_apply]; exact hc⟩
  have hsurj : Function.Surjective (TC a) := fun w => by
    obtain ⟨x1, h1⟩ := hT w.1
    obtain ⟨x2, h2⟩ := hT w.2
    exact ⟨fun i => ⟨x1 i, x2 i⟩, by rw [TC_apply]; exact Prod.ext h1 h2⟩
  let e := (LinearEquiv.ofBijective (TC a).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  exact ⟨e.symm, fun z => e.symm_apply_apply z, fun w => e.apply_symm_apply w⟩

/-- the edge basis: symmetric for the conjugation and `0` on its wall -/
theorem edge_facts (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hω : F8.IsFundamentalWeights M ω) (hp : ORTHM.IsEdgeBasism cs χ m ω p) (j : B) :
    (∀ z ∈ closure (OBEDGE.tube M), p j (fun i => (starRingEnd ℂ) (z i)) = (starRingEnd ℂ) (p j z)) ∧
    ∀ z ∈ closure (OBEDGE.tube M), pr M (simpleRoot j) z = 0 → p j z = 0 := by
  obtain ⟨p', b1, b2, b3, b4, b5, b6, b7, b8⟩ := (BOUNDM.unitProof_BOUNDM B W M cs hM χ m hm).2.2.2.2.2 ω hω
  have hcl := (BOUNDM.unitProof_BOUNDM B W M cs hM χ m hm).2.2.2.2.1.1
  have hpp : ∀ j, ∀ z ∈ closure (OBEDGE.tube M), p j z = p' j z := fun j z hz => by
    rw [b3 (p j) (hp.1 j) z hz, Finset.sum_eq_single j]
    · rw [hp.2 j j, ite_eq_left rfl, one_mul]
    · intro i _ hi; rw [hp.2 i j, ite_eq_right hi, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcj : ∀ z ∈ closure (OBEDGE.tube M), (fun i => (starRingEnd ℂ) (z i)) ∈ closure (OBEDGE.tube M) := fun z hz => by
    rw [hcl] at hz ⊢
    intro k
    have h1 : pr M (simpleRoot k) (fun i => (starRingEnd ℂ) (z i)) = (starRingEnd ℂ) (pr M (simpleRoot k) z) := by
      simp [pr_apply, map_sum]
    rw [h1, Complex.conj_re]; exact hz k
  exact ⟨fun z hz => by rw [hpp j _ (hcj z hz), hpp j z hz]; exact b5 j z hz, fun z hz h => by rw [hpp j z hz]; exact b7 j z hz h⟩

/-- **the flat vector of a wall**: the gradient of the function `p_j` of the edge basis, on the real chamber -/
theorem wall_ex (hM : IsIrreducible M) (hm : 1 ≤ m) (hG : IsGram M a) (hΨ : IsRootSystem Ψ) (hs : IsSimpleSystem Ψ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤)
    {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hω : F8.IsFundamentalWeights M ω) (hp : ORTHM.IsEdgeBasism cs χ m ω p) (j : B) :
    ∃ w : E → E, IsWallFlat Ψ a m j w ∧ ∀ x ∈ OBEDGE.oCh M, Lw a (w (Tr a x), 0) = fderiv ℂ (p j) (OBEDGE.re2c x) := by
  obtain ⟨P, hP1, hP2⟩ := P_ex hs.indep hsp
  obtain ⟨Q, hQ1, hQ2⟩ := Q_ex hs hsp
  obtain ⟨hcj, hwz⟩ := edge_facts hM χ hm hω hp j
  have hO : IsOpen (OBEDGE.tube M) := (BOUNDM.good_tube cs χ m hM).1
  have hsol := (hp.1 j).1
  have hcont := (hp.1 j).2
  let I : E →L[ℝ] (B → ℂ) := Q.comp (ContinuousLinearMap.inl ℝ E E)
  have hI : ∀ y, TC a (I y) = (y, 0) := fun y => hQ2 _
  have hIx : ∀ x : B → ℝ, I (Tr a x) = OBEDGE.re2c x := fun x => by
    show Q (Tr a x, 0) = _
    rw [← TC_re, hQ1]
  have hch : ∀ y ∈ chamber a, ∃ x ∈ OBEDGE.oCh M, Tr a x = y := fun y hy => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (show y ∈ Submodule.span ℝ (Set.range a) by rw [hsp]; trivial)
    have h1 : Tr a c = y := by rw [Tr_apply]; exact hc
    exact ⟨c, (mem_ch hG).1 (by rw [h1]; exact hy), h1⟩
  have hIt : ∀ y ∈ chamber a, I y ∈ OBEDGE.tube M := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hch y hy
    rw [hIx]; exact tube_re hx
  have hcO : IsOpen (chamber a) := by
    have : chamber a = ⋂ i, {x | 0 < ⟪a i, x⟫_ℝ} := by ext x; simp [chamber]
    rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  let v : E → E × E := fun y => P (fderiv ℂ (p j) (I y))
  have hv : ∀ y ∈ chamber a, HasFDerivAt v (P.comp (((fderiv ℂ (fderiv ℂ (p j)) (I y)).restrictScalars ℝ).comp I)) y := fun y hy =>
    P.hasFDerivAt.comp y (((sol_deriv (hsol _ (hIt y hy))).1.restrictScalars ℝ).comp y I.hasFDerivAt)
  have hv2 : ∀ y ∈ chamber a, (v y).2 = 0 := fun y hy => orth_zero hsp fun i => by
    obtain ⟨x, hx, rfl⟩ := hch y hy
    have h1 : ⟪a i, (v (Tr a x)).2⟫_ℝ = (fderiv ℂ (p j) (OBEDGE.re2c x) (Pi.single i 1)).im := by
      rw [← hIx, ← hP1 (fderiv ℂ (p j) (I (Tr a x))), Lw_single]; rfl
    rw [h1]
    let c : ℝ → B → ℂ := fun t => OBEDGE.re2c x + (t : ℂ) • Pi.single i 1
    have hc0 : c 0 = OBEDGE.re2c x := by simp [c]
    have hcd : HasDerivAt c ((1 : ℂ) • Pi.single i 1) 0 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const _).const_add _
    have h2 : HasDerivAt (fun t => p j (c t)) (fderiv ℂ (p j) (OBEDGE.re2c x) (Pi.single i 1)) 0 := by
      have h3 := (hsol _ (tube_re hx)).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      rw [← hc0] at h3
      have h4 := h3.comp_hasDerivAt 0 hcd
      rw [one_smul, hc0] at h4
      exact h4
    have h5 : HasDerivAt (fun t => (p j (c t)).im) (fderiv ℂ (p j) (OBEDGE.re2c x) (Pi.single i 1)).im 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    have h6 : (fun t => (p j (c t)).im) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have h7 : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ OBEDGE.tube M := hcd.continuousAt.eventually (by rw [hc0]; exact hO.mem_nhds (tube_re hx))
      filter_upwards [h7] with t ht
      have h8 : (fun k => (starRingEnd ℂ) (c t k)) = c t := funext fun k => by
        by_cases hk : k = i
        · subst hk; simp [c, OBEDGE.re2c]
        · simp [c, OBEDGE.re2c, hk]
      have h9 := hcj (c t) (subset_closure ht)
      rw [h8] at h9
      exact Complex.conj_eq_iff_im.1 h9.symm
    exact h5.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h6)
  have hvw : ∀ y ∈ chamber a, ((v y).1, (0 : E)) = v y := fun y hy => Prod.ext rfl (hv2 y hy).symm
  have hLv : ∀ y ∈ chamber a, Lw a ((v y).1, 0) = fderiv ℂ (p j) (I y) := fun y hy => by rw [hvw y hy]; exact hP1 _
  refine ⟨fun y => (v y).1, ⟨fun y hy => ?_, fun y hy hj => ?_⟩, fun x hx => ?_⟩
  · have h1 : HasFDerivAt (fun y => (v y).1) _ y := hasFDerivAt_fst.comp y (hv y hy)
    have h2 : HasFDerivAt (fun y => (v y).2) _ y := hasFDerivAt_snd.comp y (hv y hy)
    have h3 := h2.unique ((hasFDerivAt_const (0 : E) y).congr_of_eventuallyEq (by filter_upwards [hcO.mem_nhds hy] with z hz using hv2 z hz))
    refine ⟨h1.differentiableAt, fun u => ?_⟩
    have h4 : ((fderiv ℝ (fun y => (v y).1) y u, (0 : E))) = P (fderiv ℂ (fderiv ℂ (p j)) (I y) (I u)) := by
      refine Prod.ext ?_ ?_
      · rw [h1.fderiv]; rfl
      · have := congrArg (fun L : E →L[ℝ] E => L u) h3
        exact this.symm
    rw [h4, (sol_deriv (hsol _ (hIt y hy))).2, ← hP2 (omega Ψ a m (y, 0) (u, 0) ((v y).1, 0)), ← hI y, ← hI u, Lw_omega (cs := cs) hG hΨ hs, hLv y hy]
  · have hIc : I y ∈ closure (OBEDGE.tube M) := map_mem_closure I.continuous hy fun z hz => hIt z hz
    have h0 : p j (I y) = 0 := by
      refine hwz _ hIc ?_
      have h1 := cval_TC hG (simpleRoot j) (I y)
      rw [Tr_simple, hI] at h1
      have h2 : cval (a j) (y, (0 : E)) = 0 := Complex.ext hj (by show ⟪a j, (0 : E)⟫_ℝ = 0; simp)
      rw [h2] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left two_ne_zero
    have h1 : Tendsto (fun x => (((m : ℂ) * (χ.order : ℂ) + 2) / 2 * p j (I x)).re) (𝓝[chamber a] y) (𝓝 0) := by
      have h2 : Tendsto (fun x => p j (I x)) (𝓝[chamber a] y) (𝓝 (p j (I y))) :=
        (hcont _ hIc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨I.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure (hIt z hz)⟩)
      have h3 := (Complex.continuous_re.tendsto _).comp (h2.const_mul (((m : ℂ) * (χ.order : ℂ) + 2) / 2))
      rw [h0, mul_zero, Complex.zero_re] at h3
      exact h3
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← (hsol _ (hIt x hx)).2.self_of_nhds.2, ← hLv x hx, ← cdot_TC, hI]
    simp [cdot]
  · rw [hLv _ ((mem_ch hG).2 hx), hIx]

end PLZ1S
