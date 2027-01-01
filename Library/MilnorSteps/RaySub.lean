/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.EdgeFacts

@[expose] public section

/-!
# The two descriptions of the real locus are equal

HAND PROOF. `SIG1S` describes the locus by paths: `x` is the end of a path from the chamber, with a last straight piece, along which the continued wall functions have real limits up to the factors `1` or `i^m`. `Sig` describes it by sectors. `ray_sub`: let `x` be the end of such a path `γ`. Near `x` the path is a segment without mirror points, so its last part is in an open convex set of regular points with `x` in the closure. Each real flat function there is, by continuation back along `γ`, a real combination `∑ d_j` of the wall functions with their factors. So its limit at `x` along the segment is `∑ d_j y_j` with real `y_j`. The limit in the
convex set exists, and so it is this real number, and `x ∈ Σ` by the test on one convex set (`sig_iff`). `sig_eq` adds the opposite inclusion `sig_sub`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1S

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open HREALM (IsRealFormm sol_eqOn)

open FOLDU

open SETCMP

open Z3Flat (Nice RLim RlOn Sig IsRl good_nice rl_ex sector_nice sig_iff)

open scoped InnerProductSpace

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ψ : Set E} {a : B → E}

theorem uS_ne (χ : Bicolouring cs) (m : ℕ) (j : B) : ODDPLAN.uS χ m j ≠ 0 := by
  show (if χ.colour j = true then Complex.I ^ m else 1 : ℂ) ≠ 0
  split_ifs
  · exact pow_ne_zero _ Complex.I_ne_zero
  · exact one_ne_zero

/-- **`SIG1S ⊆ Σ(W)`** -/
theorem ray_sub (hM : IsIrreducible M) (hm : 1 ≤ m) (hR : IsRl cs χ m R) (hG : IsGram M a) (hΨ : IsRootSystem Ψ) (hs : IsSimpleSystem Ψ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤)
    {x : B → ℂ} (hx : TC a x ∈ REDS.SIG1S Ψ a χ.colour m χ.order) : x ∈ Sig cs χ m R := by
  obtain ⟨c, ⟨k1, k2, k3, k4, k5, k6⟩, ⟨v, δ, hδ, hv⟩, hlim⟩ := hx
  obtain ⟨ω, p, hω, hp, hspn⟩ := hR.span
  obtain ⟨P, hP1, hP2⟩ := P_ex hs.indep hsp
  obtain ⟨Q, hQ1, hQ2⟩ := Q_ex hs hsp
  set γ : ℝ → B → ℂ := fun t => Q (c t) with hγ
  have hTγ : ∀ t, TC a (γ t) = c t := fun t => hQ2 _
  have hγ1 : γ 1 = x := by show Q (c 1) = x; rw [k5, hQ1]
  have hγc : ContinuousOn γ (Icc 0 1) := Q.continuous.comp_continuousOn k1
  have hγd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (Q (deriv c t)) t := fun t ht => Q.hasFDerivAt.comp_hasDerivAt t (k2 t ht).hasDerivAt
  have hreg : ∀ t ∈ Ico (0 : ℝ) 1, ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (γ t) ≠ 0 := fun t ht u hu h => by
    have h1 := k6 t ht _ (root_mem (cs := cs) hG hΨ hs (CLJOIN.lbl_root cs hu))
    rw [← hTγ t, cval_TC hG, h, mul_zero] at h1
    exact h1 rfl
  obtain ⟨x₀, hx0⟩ : ∃ x₀ : B → ℝ, Tr a x₀ = (c 0).1 := by
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (show (c 0).1 ∈ Submodule.span ℝ (Set.range a) by rw [hsp]; trivial)
    exact ⟨d, by rw [Tr_apply]; exact hd⟩
  have hx₀ : x₀ ∈ OBEDGE.oCh M := (mem_ch hG).1 (by rw [hx0]; exact k4)
  have hc0 : c 0 = (Tr a x₀, 0) := Prod.ext hx0.symm k3
  have hγ0 : γ 0 = OBEDGE.re2c x₀ := by show Q (c 0) = _; rw [hc0, ← TC_re, hQ1]
  obtain ⟨r, hr, hsm⟩ := Z3Flat.small_ex cs x
  have hc1 : Tendsto γ (𝓝[<] 1) (𝓝 x) := by
    have h1 := (hγc 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ico_mem_nhdsLT zero_lt_one) Ico_subset_Icc_self))
    rwa [hγ1] at h1
  obtain ⟨t₀, ht1, ht2⟩ : ∃ t₀, γ t₀ ∈ Metric.ball x r ∧ t₀ ∈ Ioo (max 0 (1 - δ)) 1 :=
    ((hc1.eventually (Metric.ball_mem_nhds x hr)).and (Ioo_mem_nhdsLT (max_lt one_pos (by linarith)))).exists
  have t0 : 0 ≤ t₀ := (le_max_left _ _).trans ht2.1.le
  have t1 : t₀ < 1 := ht2.2
  have hstr : ∀ t ∈ Icc t₀ 1, γ t = x + ((1 - t : ℝ) : ℂ) • Q v := fun t ht => by
    show Q (c t) = _
    rw [hv t ⟨(le_max_right _ _).trans (ht2.1.le.trans ht.1), ht.2⟩, map_add, hQ1, map_smul]
    congr 1
  obtain ⟨e₁, he₁⟩ := reg_iff'.2 (hreg t₀ ⟨t0, t1⟩)
  obtain ⟨S, hS, hSU, huS, hxS⟩ := Z3Flat.nice_ex (Z3Flat.small_ball hr hsm) ht1 (fun b hb => by rw [← he₁]; exact pr_ne cs hb e₁.2)
  have hγS : ∀ t ∈ Ico (0 : ℝ) 1, t₀ ≤ t → γ t ∈ S := fun t ht h => by
    have h1 : γ t = x + (((1 - t) / (1 - t₀) : ℝ) : ℂ) • (γ t₀ - x) := by
      rw [hstr t ⟨h, ht.2.le⟩, hstr t₀ ⟨le_rfl, t1.le⟩, add_sub_cancel_left, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith)]
    rw [h1]
    exact Z3Flat.seg_mem hS.1 hS.2.1 huS hxS (div_pos (by linarith [ht.2]) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
  obtain ⟨G, hG1, hG0⟩ := Cn.exists (f := fun j z => ODDPLAN.uS χ m j * p j z) hM hR.form t0 (hγc.mono (Icc_subset_Icc_right t1.le)) (fun t ht => hreg t ⟨ht.1, ht.2.trans_lt t1⟩) (fun e he => by
    have h1 := hspn e (by rw [he, hγ0]; exact tube_re hx₀)
    rw [he] at h1
    exact ⟨fun j => (h1 _).2 ⟨Pi.single j 1, Eventually.of_forall fun z => by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h⟩, fun g hg => (h1 g).1 hg⟩)
  obtain ⟨F, hF, hC, hall⟩ := hG1.ext hM hR.form t0 (J := Ico 0 1) (fun _ h => h.1) ⟨t0, t1⟩ (hγc.mono Ico_subset_Icc_self) hS hγS
  set G' : ℝ → B → (B → ℂ) → ℂ := fun t => if t ≤ t₀ then G t else F with hG'
  have hsol : ∀ t ∈ Ico (0 : ℝ) 1, ∀ j, IsSolm cs χ m (G' t j) (γ t) := fun t ht j => by
    obtain ⟨e, he⟩ := reg_iff'.2 (hreg t ht)
    rw [← he]; exact RFJOINM.mem_sol cs hR.form (((hC t ht).1 e he).1 j)
  have hy : ∀ j, ∃ y : ℝ, Tendsto (fun t => F j (γ t)) (𝓝[<] 1) (𝓝 (y : ℂ)) := fun j => by
    obtain ⟨w, hw, hw2⟩ := wall_ex hM hm hG hΨ hs hsp hω hp j
    have hu := uS_ne χ m j
    let Wt : ℝ → ℝ → E × E := fun t s => P ((ODDPLAN.uS χ m j)⁻¹ • fderiv ℂ (G' t j) (γ s))
    let Wf : ℝ → E × E := fun t => Wt t t
    have hloc : ∀ t ∈ Ico (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, s ∈ Ico (0 : ℝ) 1 → Wf s = Wt t s := fun t ht => by
      filter_upwards [(hC t ht).2] with s h1 h2
      show P _ = P _
      rw [(h1 h2 j).fderiv_eq]
    have hflat : IsFlatAlong Ψ a m c Wf := by
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have h1 : ContinuousWithinAt (Wt t) (Ico 0 1) t := by
          have h2 : ContinuousWithinAt (fun s => fderiv ℂ (G' t j) (γ s)) (Ico 0 1) t := ((sol_deriv (hsol t ht j)).1.continuousAt).comp_continuousWithinAt (hγc.mono Ico_subset_Icc_self t ht)
          have h3 : ContinuousWithinAt (fun s => (ODDPLAN.uS χ m j)⁻¹ • fderiv ℂ (G' t j) (γ s)) (Ico 0 1) t := (continuous_const_smul (ODDPLAN.uS χ m j)⁻¹).continuousAt.comp_continuousWithinAt h2
          exact P.continuous.continuousAt.comp_continuousWithinAt h3
        exact h1.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 (hloc t ht)) rfl
      · have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        obtain ⟨g1, g2⟩ := sol_deriv (hsol t ht' j)
        have h1 := (((g1.restrictScalars ℝ).comp_hasDerivAt t (hγd t ht)).const_smul (ODDPLAN.uS χ m j)⁻¹)
        have h2 : HasDerivAt (Wt t) (P ((ODDPLAN.uS χ m j)⁻¹ • fderiv ℂ (fderiv ℂ (G' t j)) (γ t) (Q (deriv c t)))) t := P.hasFDerivAt.comp_hasDerivAt t h1
        have h3 : HasDerivAt Wf (P ((ODDPLAN.uS χ m j)⁻¹ • fderiv ℂ (fderiv ℂ (G' t j)) (γ t) (Q (deriv c t)))) t := by
          refine h2.congr_of_eventuallyEq ?_
          filter_upwards [hloc t ht', Ioo_mem_nhds ht.1 ht.2] with s h4 h5 using h4 ⟨h5.1.le, h5.2⟩
        convert h3 using 1
        rw [← hP2 (omega Ψ a m (c t) (deriv c t) (Wf t)), ← hTγ t, ← hQ2 (deriv c t), Lw_omega (cs := cs) hG hΨ hs, g2, hQ2 (deriv c t)]
        show P (Lam cs m (γ t) (Q (deriv c t)) (Lw a (P _))) = _
        rw [hP1, map_smul]
    have hW0 : Wf 0 = (w (c 0).1, 0) := by
      show P ((ODDPLAN.uS χ m j)⁻¹ • fderiv ℂ (G' 0 j) (γ 0)) = _
      have h1 : G' 0 j = fun z => ODDPLAN.uS χ m j * p j z := by simp only [hG', if_pos t0, hG0]
      rw [h1, hγ0, fderiv_const_mul ((hp.1 j).1 _ (tube_re hx₀)).1.differentiableAt, smul_smul, inv_mul_cancel₀ hu, one_smul, ← hw2 x₀ hx₀, hP2, hx0]
    obtain ⟨y, hy⟩ := hlim j w hw Wf hflat hW0
    refine ⟨y, hy.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT t1] with t ht
    have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨t0.trans ht.1.le, ht.2⟩
    have h1 : cdot (c t) (Wf t) = (ODDPLAN.uS χ m j)⁻¹ * ((((m : ℂ) * (χ.order : ℂ) + 2) / 2) * F j (γ t)) := by
      rw [← hTγ t, cdot_TC]
      show Lw a (P _) (γ t) = _
      rw [hP1, ContinuousLinearMap.smul_apply, (hsol t ht' j).2.self_of_nhds.2, smul_eq_mul]
      simp only [hG', if_neg (not_le.2 ht.1)]
    rw [h1]
    show ODDPLAN.uS χ m j * _ = _
    have h2 := SOLM.deg_ne χ m
    have h3 : (1 + (m : ℂ) * (χ.order : ℂ) / 2) = ((m : ℂ) * (χ.order : ℂ) + 2) / 2 := by ring
    rw [h3, mul_div_assoc, mul_div_cancel_left₀ _ h2, mul_inv_cancel_left₀ hu]
  choose y hy using hy
  refine (sig_iff hM hR.form hS hxS).2 fun f hf => ?_
  obtain ⟨d, hd⟩ := hall f hf
  obtain ⟨c', hc'⟩ := Z3Flat.lim_ex hM hS hf.1 hxS
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), γ t ∈ S := by
    filter_upwards [Ioo_mem_nhdsLT t1] with t ht using hγS t ⟨t0.trans ht.1.le, ht.2⟩ ht.1.le
  have h1 : Tendsto (fun t => f (γ t)) (𝓝[<] 1) (𝓝 c') := hc'.comp (tendsto_nhdsWithin_iff.2 ⟨hc1, hev⟩)
  have h2 : Tendsto (fun t => f (γ t)) (𝓝[<] 1) (𝓝 (∑ j, (d j : ℂ) * (y j : ℂ))) := by
    refine (tendsto_finsetSum _ fun j _ => (hy j).const_mul (d j : ℂ)).congr' ?_
    filter_upwards [hev] with t ht using (hd ht).symm
  refine ⟨∑ j, d j * y j, ?_⟩
  have h3 : c' = ((∑ j, d j * y j : ℝ) : ℂ) := by rw [tendsto_nhds_unique h1 h2]; push_cast; rfl
  rw [← h3]; exact hc'

theorem sig_eq (hM : IsIrreducible M) (hm : 1 ≤ m) (hR : IsRl cs χ m R) (hG : IsGram M a) (hΨ : IsRootSystem Ψ) (hs : IsSimpleSystem Ψ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤)
    (x : B → ℂ) : x ∈ Sig cs χ m R ↔ TC a x ∈ REDS.SIG1S Ψ a χ.colour m χ.order :=
  ⟨sig_sub hM hm hR hG hΨ hs, ray_sub hM hm hR hG hΨ hs hsp⟩

end PLZ1S
