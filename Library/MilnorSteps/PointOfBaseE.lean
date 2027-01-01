/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HasHeightOfA

@[expose] public section

/-!
# Type `A`, `m` odd: from one base point to all points of the real locus

HAND PROOF. `BaseE` says that at one real point `z₀` of the chamber there are covectors `ℓ_i` with the coordinate sum 0, dual to the wall solutions `w_j` up to the factors `e / phase`, such that each has a height function. (1) `point_of_baseE`: let `X ≠ 0` be a point of the real locus. It is the end of a regular path from the chamber that ends in a fixed direction. The wall solutions and the covectors `ℓ_j` are continued along this path through finitely many open convex sets of regular points; the pairing of the two families stays constant, and the property to have a height function
passes from one point of a convex set to all its points. Near the end the wall solutions have real limits, up to the phases. So the vector of the point is, up to the factor `e κ`, `κ = m(r+1)/2 + 1`, a real combination of the continued `ℓ_j`, and the height function passes to the end point `X` (`endA_height`). (2) `baseE`: for odd `m` the wall solutions of type `A` exist (`WFA_ex`); their dual covectors at a chamber point have height functions by the space of such covectors (`SpA_ex`). The phases of the colouring are powers of `i`, so `e = 1` or `e = i` makes all the factors real.
(3) `periodsA` puts (1) and (2) together.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open FOLDU THMRED Metric Set Filter Topology

open scoped InnerProductSpace

namespace PLZ1A

open DNPOS ANPOS

set_option autoImplicit false

variable {r : ℕ}

/-- `ANPOS.BaseRealA` for a given phase `e` -/
def BaseE (r : ℕ) (χ : Fin r → Bool) (m : ℕ) (e : ℂ) : Prop :=
  ∃ w : Fin r → UA r → UA r, (∀ j, IsWallFlat (PhA r) aA m j (w j)) ∧ ∃ z ∈ chamber (aA (r := r)),
    ∃ ℓ : Fin r → CV (r + 1), (∀ i, ∑ k, ℓ i k = 0) ∧ (∀ i j, bp (ℓ i) (cA r (w j z, 0)) = if i = j then e / phC χ m j else 0) ∧ ∀ j, HVA m (cA r (z, 0)) (ℓ j)

set_option maxHeartbeats 3200000 in
theorem point_of_baseE (hr : 1 ≤ r) {χ : Fin r → Bool} {m : ℕ} (hm : Odd m) {e : ℂ} (he : e ≠ 0) (H : BaseE r χ m e) :
    ∀ z ∈ REDS.SIG1S (PhA r) aA χ m (r + 1), cA r z = 0 ∨ HasA m (e * kpA (r + 1) m) (cA r z) := by
  classical
  have hm1 : 1 ≤ m := hm.pos
  obtain ⟨w, hw, z₀, hz₀, ℓ, hℓs, hℓ, hHV⟩ := H
  set κ : ℝ := m * (r + 1 : ℕ) / 2 + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  have hkp : kpA (r + 1) m = (κ : ℂ) := by unfold kpA; rw [hκ]; push_cast; ring
  have hkp0 : kpA (r + 1) m ≠ 0 := by rw [hkp]; exact_mod_cast hκ0.ne'
  refine fun X hX => ?_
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
  have St0 : ANPOS.St m C (fun j => cA r (w j (c 0).1, 0)) (fun i j => if i = j then e / phC χ m j else 0) 0 S (UCA (r + 1)) Φ₀ L₀ (fun j t => Φ₀ j (C t)) :=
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

set_option maxHeartbeats 3200000 in
theorem baseE (hr : 1 ≤ r) (m : ℕ) (hm : Odd m) (χ : Fin r → Bool) (hχ : IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ) : ∃ e : ℂ, (e = 1 ∨ e = Complex.I) ∧ BaseE r χ m e := by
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
  obtain ⟨e, he, hph⟩ : ∃ e : ℂ, (e = 1 ∨ e = Complex.I) ∧ ∀ i : Fin r, e / phC χ m i = th (i.val + 1) ∨ e / phC χ m i = -th (i.val + 1) := by
    have hc := col_stepA hr hχ
    have i1 : (Complex.I)⁻¹ = -Complex.I := Complex.inv_I
    by_cases hb : ¬ χ ⟨0, hr⟩ = true
    · refine ⟨Complex.I, Or.inr rfl, fun i => ?_⟩
      have h3 : χ i = true ↔ Even (i.val + 1) := by have := hc i; tauto
      unfold phC th
      by_cases h4 : χ i = true
      · rw [ite_eq_left h4, ite_eq_left (h3.1 h4)]
        rcases hIm with h | h <;> rw [h]
        · left; exact div_self Complex.I_ne_zero
        · right; rw [div_neg, div_self Complex.I_ne_zero]
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 (h3.2 h)]; left; simp
    · refine ⟨1, Or.inl rfl, fun i => ?_⟩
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

theorem periodsA (hr : 1 ≤ r) {m : ℕ} (hm : Odd m) (χ : Fin r → Bool) (hχ : IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ) :
    ∃ e : ℂ, (e = 1 ∨ e = Complex.I) ∧ ∀ z ∈ REDS.SIG1S (PhA r) aA χ m (r + 1), cA r z = 0 ∨ HasA m (e * kpA (r + 1) m) (cA r z) := by
  obtain ⟨e, he, H⟩ := baseE hr m hm χ hχ
  exact ⟨e, he, point_of_baseE hr hm (by rcases he with rfl | rfl <;> simp) H⟩

end PLZ1A
