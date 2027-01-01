/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TurnUniq

@[expose] public section

/-!
# Half turns at orthogonal nodes, and a real form

HAND PROOF. The file proves `unitProof_ODDREAL`: with a phase for each colour, the half turns of the edge basis are real matrices, so the real combinations are a real form.
(1) On a complex line in the closed domain the boundary values of a solution are holomorphic (`line_hol`).
(2) Let α_j be orthogonal to α_k, j ≠ k, and let the half turn of p_k at the wall j be p_k + a p_j. Then a = 0 (`comm_zero`). Let v be the sum of all fundamental weights except ω_k. On the points v + ζα_j with −2 < Re ζ < 0 and Im ζ > 0 the continuation of p_k is holomorphic. For Re ζ > −1 it is p_k at a point of the wall of α_k, so it is 0 there. By the identity theorem it is 0 on the whole strip, and by continuity it is 0 at ζ = −2, which is the point s_j v. The half-turn relation at v becomes p_k(v) + a p_j(v) = 0. Here p_k(v) = 0 and p_j(v) > 0, so a = 0.
(3) The coefficients a_jk of the half turns satisfy 1 + a_jj = (−1)^(m+1), and the complex conjugate of a_jk is (−1)^m a_jk. This is an earlier lemma.
(4) Multiply p_j by 1 for a black node and by i^m for a white node. The cases j = k, equal colours (then a_jk = 0 by (2)) and different colours show that all half turns become real (`td_all`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace ODDREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsFramem IsEdgeBasism)

open CLHREAL (Dj wa)

open OBEDGE (tube)

open HREALM (IsTurnm IsRealFormm)

/-- the factor of the node `j`: `1` for black, `i^m` for white -/
noncomputable def cw {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (j : B) : ℂ := if χ.colour j = true then 1 else Complex.I ^ m

def UNIT_ODDREAL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ ω : B → B →₀ ℝ, F8.IsFundamentalWeights M ω → ∀ p, IsEdgeBasism cs χ m ω p → ∃ a : B → B → ℂ,
      (∀ j k, IsTurnm cs χ m 1 j (p k) (fun z => p k z + a j k * p j z) ∧ IsTurnm cs χ m (-1) j (p k) (fun z => p k z + (starRingEnd ℂ) (a j k) * p j z)) ∧
      (∀ j, 1 + a j j = (-1) ^ (m + 1)) ∧
      (∀ j k, (starRingEnd ℂ) (a j k) = (-1) ^ m * a j k) ∧
      (∀ j k, j ≠ k → F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) = 0 → a j k = 0) ∧
      ∃ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealFormm cs χ m R ∧
        ∀ e : Reg cs, vc cs e.1 ∈ tube M → ∀ f, f ∈ R e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * (cw χ m i * p i z)

end ODDREAL

open Topology Filter

namespace ODDREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open EDGEM (IsRSolm)

open EDGEM hiding UNIT_EDGEM

open BOUNDM hiding UNIT_BOUNDM hh2

open ORTHM (IsFramem)

open HREALM hiding UNIT_HREALM

open OBEDGE hiding IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open CLBOUND (closure_tube re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj ell ell_pr ell_re comb_pos lip_cl)

open CLHREAL (Dj wa wa_eq wC wC_cv wC_sj PR mem_PR simple_PR sj_PR pr_neg pr_cv cv_neg cv_add cv_smul gf_pos gf_act pr_wC pr_sj pr_sj_self mem_Dj isOpen_Dj convex_Dj rho_ex)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Zero

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

/-- on a line `x + ζ y` in the closed set of `D_j^+`, `ζ` in an open set `S`, the boundary values of a solution are holomorphic -/
theorem line_hol (hM : IsIrreducible M) {j : B} {G : (B → ℂ) → ℂ} (hG : BVm cs χ m (Dj cs 1 j) G) (x y : B → ℝ) (x₀ : B →₀ ℝ) {S : Set ℂ} (hSO : IsOpen S)
    (hT : ∀ ζ ∈ S, ∀ ε : ℝ, 0 < ε → ell x y x₀ ε ζ ∈ Dj cs 1 j) : DifferentiableOn ℂ (fun ζ => G (ell x y x₀ 0 ζ)) S := by
  obtain ⟨hO, -, -, hg⟩ := good_Dj cs χ m hM j (s := 1) (Or.inl rfl)
  obtain ⟨-, hL, -⟩ := hg G hG.1
  have hc : ∀ ζ, Continuous fun ε : ℝ => ell x y x₀ ε ζ := fun ζ => by unfold ell; fun_prop
  have hT0 : ∀ ζ ∈ S, ell x y x₀ 0 ζ ∈ closure (Dj cs 1 j) := fun ζ hζ => by
    have h1 : Tendsto (fun ε : ℝ => ell x y x₀ ε ζ) (𝓝[>] 0) (𝓝 (ell x y x₀ 0 ζ)) := ((hc ζ).tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with ε hε using hT ζ hζ ε hε)
  let φ : ℝ → ℂ → ℂ := fun ε ζ => G (ell x y x₀ ε ζ)
  have hφ : ∀ ε : ℝ, 0 < ε → DifferentiableOn ℂ (φ ε) S := fun ε hε ζ hζ => by
    have h1 : DifferentiableAt ℂ (ell x y x₀ ε) ζ := ((differentiableAt_const _).add (differentiableAt_id.smul_const _)).add (differentiableAt_const _)
    exact (DifferentiableAt.comp ζ (hG.1 _ (hT ζ hζ ε hε)).1.differentiableAt h1).differentiableWithinAt
  have hlim : TendstoLocallyUniformlyOn φ (φ 0) (𝓝[>] 0) S := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun η hη ζ₀ hζ₀ => ?_
    let r : ℝ := ‖re2c x‖ + (‖ζ₀‖ + 1) * ‖re2c y‖ + ‖(cv x₀ : B → ℂ)‖ + 1
    obtain ⟨L, hL⟩ := hL r
    refine ⟨S ∩ Metric.ball ζ₀ 1, inter_mem_nhdsWithin S (Metric.ball_mem_nhds ζ₀ one_pos), ?_⟩
    have hN : 0 < (L : ℝ) * ‖(cv x₀ : B → ℂ)‖ + 1 := by positivity
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min 1 (η / ((L : ℝ) * ‖(cv x₀ : B → ℂ)‖ + 1)) := nhdsWithin_le_nhds (gt_mem_nhds (lt_min one_pos (div_pos hη hN)))
    filter_upwards [h1, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε) ζ hζ
    have hball : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ell x y x₀ ε ζ ∈ Metric.ball (0 : B → ℂ) r := fun ε h0 h1 => by
      rw [mem_ball_zero_iff]
      have a1 : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
        have := norm_sub_norm_le ζ ζ₀
        have h2 := (mem_ball_iff_norm.1 hζ.2).le
        linarith
      have a2 : ‖ell x y x₀ ε ζ‖ ≤ ‖re2c x‖ + ‖ζ‖ * ‖re2c y‖ + ε * ‖(cv x₀ : B → ℂ)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_smul_le _ _))) ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      have a3 := mul_le_mul_of_nonneg_right a1 (norm_nonneg (re2c y))
      have a4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (cv x₀ : B → ℂ))
      show _ < ‖re2c x‖ + (‖ζ₀‖ + 1) * ‖re2c y‖ + ‖(cv x₀ : B → ℂ)‖ + 1
      linarith
    have hcl : closure (Dj cs 1 j) ∩ Metric.ball (0 : B → ℂ) r ⊆ closure (Dj cs 1 j ∩ Metric.closedBall 0 r) := fun q hq =>
      closure_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall) (by
        have := Metric.isOpen_ball.inter_closure (t := Dj cs 1 j) ⟨hq.2, hq.1⟩
        rwa [Set.inter_comm] at this)
    have h2 := lip_cl hL (hG.2.mono (closure_mono Set.inter_subset_left)) (hcl ⟨hT0 ζ hζ.1, hball 0 le_rfl zero_le_one⟩)
      (hcl ⟨subset_closure (hT ζ hζ.1 ε hε0), hball ε hε0.le (hε.le.trans (min_le_left _ _))⟩)
    have h3 : dist (ell x y x₀ 0 ζ) (ell x y x₀ ε ζ) = ε * ‖(cv x₀ : B → ℂ)‖ := by
      have : ell x y x₀ 0 ζ - ell x y x₀ ε ζ = -((ε : ℂ) • (cv x₀ : B → ℂ)) := by simp only [ell, Complex.ofReal_zero, zero_smul]; abel
      rw [dist_eq_norm, this, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    rw [h3] at h2
    refine lt_of_le_of_lt h2 ?_
    have h4 := (lt_div_iff₀ hN).1 (hε.trans_le (min_le_right _ _))
    nlinarith
  exact hlim.differentiableOn (by filter_upwards [self_mem_nhdsWithin] with ε hε using hφ ε hε) hSO

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

theorem sr_ne {i j : B} (h : i ≠ j) : (simpleRoot i : B →₀ ℝ) ≠ simpleRoot j := fun e => by
  have h1 : (simpleRoot i : B →₀ ℝ) i = simpleRoot j i := by rw [e]
  rw [F16.Glue.simpleRoot_apply_self] at h1
  unfold simpleRoot at h1; rw [Finsupp.single_apply, ite_eq_right (Ne.symm h)] at h1; norm_num at h1

/-- `p_k` is 0 on the complex wall `H_k` -/
theorem p_wall (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (k : B) : ∀ z ∈ closure Tb, pr M (simpleRoot k) z = 0 → p k z = 0 :=
  wall_zero cs χ m hM hω (E.bv k) fun x hx h0 => by rw [E.re k x hx, E.wall k x hx h0, Complex.ofReal_zero]

/-- **COMMUTING NODES: the half turn of `p_k` at the wall `H_j` is `p_k`**, if `j ≠ k` and the roots `α_j`, `α_k` are orthogonal -/
theorem comm_zero (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {j k : B} (hjk : j ≠ k) (h0 : gf (simpleRoot j) (simpleRoot k) = 0) {a : ℂ}
    (h : IsTurnm cs χ m 1 j (p k) (fun z => p k z + a * p j z)) : a = 0 := by
  obtain ⟨F, hF, hFe, hFg⟩ := h
  obtain ⟨G, hG, eG⟩ := BVm.ex cs χ m (good_Dj cs χ m hM j (Or.inl rfl)) hF
  obtain ⟨x₀, hx₀⟩ := rho_ex cs
  let v : B →₀ ℝ := ∑ i ∈ Finset.univ.erase k, ω i
  have hv : ∀ i, gf (simpleRoot i) v = if i = k then 0 else 1 := fun i => by
    have h1 : ∀ i j, gf (simpleRoot i) (ω j) = if i = j then 1 else 0 := fun i j => hω j i
    rw [map_sum]
    simp only [h1, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hi : i = k <;> simp [hi]
  have hv0 : ∀ b ∈ PR cs, 0 ≤ gf b v := fun b hb => by
    rw [CLHREAL.gf_sum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (((mem_PR cs).1 hb).2 i) (by rw [hv]; split_ifs <;> norm_num)
  have hjj : gf (simpleRoot j) (simpleRoot j) = 1 := F73.RootApi.form_root_self cs (F16.Glue.simpleRoot_mem_roots cs j)
  let x : B → ℝ := fun i => v i
  let y : B → ℝ := fun i => simpleRoot j i
  have e1 : ∀ (ε : ℝ) ζ b, pr M b (ell x y x₀ ε ζ) = ((gf b v : ℝ) : ℂ) + ζ * ((gf b (simpleRoot j) : ℝ) : ℂ) + ((ε * gf b x₀ : ℝ) : ℂ) := fun ε ζ b => by
    have : ell x y x₀ ε ζ = cv v + ζ • cv (simpleRoot j) + (ε : ℂ) • cv x₀ := rfl
    rw [this, map_add, map_add, map_smul, map_smul, pr_cv, pr_cv, pr_cv, smul_eq_mul, smul_eq_mul]; push_cast; ring
  have e2 : ∀ (ε : ℝ) ζ b, (pr M b (ell x y x₀ ε ζ)).re = gf b v + ζ.re * gf b (simpleRoot j) + ε * gf b x₀ := fun ε ζ b => by rw [e1]; simp
  have hx0 : ∀ b ∈ PR cs, 0 < gf b x₀ := fun b hb => gf_pos cs hb fun i => by rw [hx₀]; exact one_pos
  have e3 : ∀ b ∈ PR cs, b ≠ simpleRoot j → ∀ t : ℝ, -2 ≤ t → t ≤ 0 → 0 ≤ gf b v + t * gf b (simpleRoot j) := fun b hb hbj t h1 h2 => by
    have h3 := hv0 b hb
    have h4 := hv0 _ (sj_PR cs j hb hbj)
    have h5 : gf (σ (cs.simple j) b) v = gf b v - 2 * gf b (simpleRoot j) := by
      have h6 := gf_act cs (cs.simple j) b v
      rw [cs.inv_simple] at h6
      rw [← h6, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, hv, ite_eq_right hjk, smul_eq_mul]; ring
    rw [h5] at h4
    nlinarith
  let S : Set ℂ := {ζ | -2 < ζ.re ∧ ζ.re < 0 ∧ 0 < ζ.im}
  have hSO : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im))
  have hSc : Convex ℝ S := ((convex_halfSpace_re_gt (-2)).inter ((convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_gt 0)))
  have hT : ∀ ζ ∈ S, ∀ ε : ℝ, 0 < ε → ell x y x₀ ε ζ ∈ Dj cs 1 j := fun ζ hζ ε hε => by
    rw [mem_Dj]
    refine ⟨fun b hb hbj => ?_, ?_⟩
    · rw [e2]
      have := e3 b hb hbj ζ.re hζ.1.le hζ.2.1.le
      have := mul_pos hε (hx0 b hb)
      linarith
    · rw [e1, hjj, hv, ite_eq_right hjk]
      have := hζ.2.2
      simpa using this
  have hd := line_hol cs hM hG x y x₀ hSO hT
  have hc : ∀ ζ, Continuous fun ε : ℝ => ell x y x₀ ε ζ := fun ζ => by unfold ell; fun_prop
  have hlim : ∀ ζ, Tendsto (fun ε : ℝ => ell x y x₀ ε ζ) (𝓝[>] 0) (𝓝 (ell x y x₀ 0 ζ)) := fun ζ => ((hc ζ).tendsto 0).mono_left nhdsWithin_le_nhds
  have hz : ∀ ζ ∈ S, -1 < ζ.re → G (ell x y x₀ 0 ζ) = 0 := fun ζ hζ h1 => by
    have ht : ∀ ε : ℝ, 0 < ε → ell x y x₀ ε ζ ∈ Tb := fun ε hε i => by
      rw [e2]
      by_cases hi : i = j
      · subst hi; rw [hjj, hv, ite_eq_right hjk, hx₀]; linarith
      · have := e3 _ (simple_PR cs i) (sr_ne hi) ζ.re hζ.1.le hζ.2.1.le
        rw [hx₀]; linarith
    have hcl : ell x y x₀ 0 ζ ∈ closure (Dj cs 1 j ∩ Tb) := mem_closure_of_tendsto (hlim ζ) (by filter_upwards [self_mem_nhdsWithin] with ε hε using ⟨hT ζ hζ ε hε, ht ε hε⟩)
    have h2 : Set.EqOn G (p k) (Dj cs 1 j ∩ Tb) := fun z hz => by rw [eG hz.1, hFe z hz.2 hz.1]
    have h3 := h2.of_subset_closure (hG.2.mono (closure_mono Set.inter_subset_left)) ((E.bv k).2.mono (closure_mono Set.inter_subset_right)) subset_closure le_rfl hcl
    rw [h3]
    refine p_wall cs hM hω E k _ (closure_mono Set.inter_subset_right hcl) ?_
    rw [e1, hv, ite_eq_left rfl, F16.Glue.geometricForm_comm, h0]; simp
  have hw₀ : (⟨-1/2, 1⟩ : ℂ) ∈ S := ⟨by norm_num, by norm_num, by norm_num⟩
  have hall : ∀ ζ ∈ S, G (ell x y x₀ 0 ζ) = 0 := by
    have h1 := (hd.analyticOnNhd hSO).eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected hw₀ (by
      have h2 : S ∩ {ζ : ℂ | -1 < ζ.re} ∈ 𝓝 (⟨-1/2, 1⟩ : ℂ) := (hSO.inter (isOpen_lt continuous_const Complex.continuous_re)).mem_nhds ⟨hw₀, by show (-1 : ℝ) < -1/2; norm_num⟩
      filter_upwards [h2] with ζ hζ using hz ζ hζ.1 hζ.2)
    exact fun ζ hζ => h1 hζ
  have hsv : wC cs (cs.simple j) (cv v) = ell x y x₀ 0 (-2) := by
    rw [wC_simple, pr_cv, hv, ite_eq_right hjk]
    show _ = cv v + (-2 : ℂ) • cv (simpleRoot j) + ((0 : ℝ) : ℂ) • cv x₀
    rw [Complex.ofReal_zero, zero_smul, add_zero, neg_smul, sub_eq_add_neg]; simp
  have hcS : ∀ ζ ∈ S, ell x y x₀ 0 ζ ∈ closure (Dj cs 1 j) := fun ζ hζ => mem_closure_of_tendsto (hlim ζ) (by filter_upwards [self_mem_nhdsWithin] with ε hε using hT ζ hζ ε hε)
  have hpath : Tendsto (fun t : ℝ => ell x y x₀ 0 (-2 + (t : ℂ) * (1 + Complex.I))) (𝓝[>] 0) (𝓝 (ell x y x₀ 0 (-2))) := by
    have h1 : Continuous fun t : ℝ => ell x y x₀ 0 (-2 + (t : ℂ) * (1 + Complex.I)) := by unfold ell; fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h2
  have hpS : ∀ᶠ t : ℝ in 𝓝[>] 0, (-2 + (t : ℂ) * (1 + Complex.I) : ℂ) ∈ S := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (one_pos : (0 : ℝ) < 1))] with t ht ht1
    have ht' : 0 < t := ht
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  have hcl2 : ell x y x₀ 0 (-2) ∈ closure (Dj cs 1 j) := by
    rw [← closure_closure]
    exact mem_closure_of_tendsto hpath (hpS.mono fun t ht => hcS _ ht)
  have hG0 : G (ell x y x₀ 0 (-2)) = 0 := by
    have h1 : Tendsto (fun t : ℝ => G (ell x y x₀ 0 (-2 + (t : ℂ) * (1 + Complex.I)))) (𝓝[>] 0) (𝓝 (G (ell x y x₀ 0 (-2)))) :=
      (hG.2 _ hcl2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpath, hpS.mono fun t ht => hcS _ ht⟩)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hpS] with t ht using (hall _ ht).symm
  let zz : ℝ → B → ℂ := fun ε => cv v + (ε : ℂ) • cv x₀ + (-(ε : ℂ) * Complex.I) • cv (simpleRoot j)
  have hzz : ∀ ε b, pr M b (zz ε) = ((gf b v : ℝ) : ℂ) + (ε : ℂ) * ((gf b x₀ : ℝ) : ℂ) + (-(ε : ℂ) * Complex.I) * ((gf b (simpleRoot j) : ℝ) : ℂ) := fun ε b => by
    show pr M b (cv v + (ε : ℂ) • cv x₀ + (-(ε : ℂ) * Complex.I) • cv (simpleRoot j)) = _
    rw [map_add, map_add, map_smul, map_smul, pr_cv, pr_cv, pr_cv, smul_eq_mul, smul_eq_mul]
  have hzr : ∀ ε b, (pr M b (zz ε)).re = gf b v + ε * gf b x₀ := fun ε b => by rw [hzz]; simp
  have hzT : ∀ ε : ℝ, 0 < ε → zz ε ∈ Tb := fun ε hε i => by
    rw [hzr, hx₀, hv]; split_ifs <;> linarith
  have hzD : ∀ ε : ℝ, 0 < ε → wC cs (cs.simple j) (zz ε) ∈ Dj cs 1 j := fun ε hε => by
    rw [mem_Dj]
    refine ⟨fun b hb hbj => ?_, ?_⟩
    · rw [pr_sj, hzr]
      have h1 := sj_PR cs j hb hbj
      have := hv0 _ h1
      have := mul_pos hε (hx0 _ h1)
      linarith
    · rw [pr_sj_self, hzz, hjj]; simpa using hε
  have hzc : Tendsto zz (𝓝[>] 0) (𝓝 (cv v)) := by
    have h1 : Continuous zz := by
      show Continuous fun ε : ℝ => cv v + (ε : ℂ) • cv x₀ + (-(ε : ℂ) * Complex.I) • cv (simpleRoot j)
      fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h3 : zz 0 = cv v := by
      show cv v + ((0 : ℝ) : ℂ) • cv x₀ + (-((0 : ℝ) : ℂ) * Complex.I) • cv (simpleRoot j) = cv v
      simp
    rwa [h3] at h2
  have hvc : (v : B → ℝ) ∈ cCh M := fun i => by
    rw [prR_coe, hv]; split_ifs <;> norm_num
  have hvT : (cv v : B → ℂ) ∈ closure Tb := re2c_cl cs χ hM hvc
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, zz ε ∈ Tb := by filter_upwards [self_mem_nhdsWithin] with ε hε using hzT ε hε
  have l1 : ∀ i, Tendsto (fun ε => p i (zz ε)) (𝓝[>] 0) (𝓝 (p i (cv v))) := fun i =>
    ((E.bv i).2 _ hvT).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hzc, hev.mono fun ε hε => subset_closure hε⟩)
  have l2 : Tendsto (fun ε => G (wC cs (cs.simple j) (zz ε))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε => wC cs (cs.simple j) (zz ε)) (𝓝[>] 0) (𝓝 (ell x y x₀ 0 (-2))) := by
      rw [← hsv]; exact ((wC cs (cs.simple j)).continuous.tendsto _).comp hzc
    have h2 := (hG.2 _ hcl2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, by
      filter_upwards [self_mem_nhdsWithin] with ε hε using subset_closure (hzD ε hε)⟩)
    rwa [hG0] at h2
  have l3 := tendsto_nhds_unique ((l1 k).add ((l1 j).const_mul a)) (l2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h1 := hFg _ (hzT ε hε) (by rw [wa_eq]; exact hzD ε hε)
    rw [wa_eq] at h1
    rw [eG (hzD ε hε)]; exact h1.symm))
  have l4 : p k (cv v) = 0 := p_wall cs hM hω E k _ hvT (by rw [pr_cv, hv, ite_eq_left rfl, Complex.ofReal_zero])
  have l5 : p j (cv v) = ((q j v : ℝ) : ℂ) := E.re j _ hvc
  have l6 : 0 < q j v := E.pos j _ hvc (by rw [prR_coe, hv, ite_eq_right hjk]; exact one_ne_zero)
  rw [l4, zero_add, l5] at l3
  exact (mul_eq_zero.1 l3).resolve_right (by exact_mod_cast l6.ne')

end Zero

section Form

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem cw_ne (χ : Bicolouring cs) (m : ℕ) (j : B) : cw χ m j ≠ 0 := by
  unfold cw; split_ifs
  · exact one_ne_zero
  · exact pow_ne_zero _ Complex.I_ne_zero

/-- a number that is equal to its conjugate is real -/
theorem re_of {z : ℂ} (h : (starRingEnd ℂ) z = z) : ((z.re : ℝ) : ℂ) = z := Complex.conj_eq_iff_re.1 h

theorem conj_Im (m : ℕ) : (starRingEnd ℂ) (Complex.I ^ m) = (-1) ^ m * Complex.I ^ m := by
  rw [map_pow, Complex.conj_I, neg_pow]

/-- the half turns are real matrices in the basis `cw_j p_j` -/
theorem td_all {p : B → (B → ℂ) → ℂ} {a : B → B → ℂ}
    (h1 : ∀ j k, IsTurnm cs χ m 1 j (p k) (fun z => p k z + a j k * p j z)) (h2 : ∀ j, 1 + a j j = (-1) ^ (m + 1)) (h3 : ∀ j k, (starRingEnd ℂ) (a j k) = (-1) ^ m * a j k)
    (h4 : ∀ j k, j ≠ k → F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) = 0 → a j k = 0) :
    TDm cs χ m (cw χ m) p a (fun k l => (a k l * cw χ m l * (cw χ m k)⁻¹).re) := by
  have hs : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have key : ∀ k l, (((a k l * cw χ m l * (cw χ m k)⁻¹).re : ℝ) : ℂ) = a k l * cw χ m l * (cw χ m k)⁻¹ := fun k l => by
    apply re_of
    by_cases hkl : k = l
    · subst hkl
      have h5 : (starRingEnd ℂ) (a k k) = a k k := by
        have h6 : a k k = (-1) ^ (m + 1) - 1 := by linear_combination h2 k
        rw [h6]; simp
      rw [mul_assoc, mul_inv_cancel₀ (cw_ne χ m k), mul_one, h5]
    · by_cases hc : χ.colour k = χ.colour l
      · rw [h4 k l hkl (F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hkl hc)]; simp
      · have hI : Complex.I ^ m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
        have h7 := conj_Im m
        have h8 := h3 k l
        unfold cw
        cases hk : χ.colour k <;> cases hl : χ.colour l
        · exact absurd (hk.trans hl.symm) hc
        · simp only [if_true, mul_one, map_mul, map_inv₀, h8, h7, Bool.false_eq_true, if_false]
          field_simp
        · simp only [if_true, mul_one, map_mul, map_inv₀, h8, h7, Bool.false_eq_true, if_false, map_one, inv_one]
          linear_combination (a k l * Complex.I ^ m) * hs
        · exact absurd (hk.trans hl.symm) hc
  refine ⟨h1, cw_ne χ m, fun k l => ?_, fun k h => ?_⟩
  · rw [key, mul_assoc, inv_mul_cancel₀ (cw_ne χ m k), mul_one]
  · have h5 := key k k
    rw [mul_assoc, mul_inv_cancel₀ (cw_ne χ m k), mul_one] at h5 h
    have h6 := h2 k
    rw [← h5] at h6
    have h7 : (1 : ℂ) + (((a k k).re : ℝ) : ℂ) = 0 := by exact_mod_cast h
    rw [h7] at h6
    exact pow_ne_zero (m + 1) (neg_ne_zero.2 one_ne_zero) h6.symm

theorem unitProof_ODDREAL : UNIT_ODDREAL := by
  intro B W _ _ M _ _ cs hM χ m hm ω hω p hp
  obtain ⟨q, E⟩ := ex_model' cs hm hM hω hp
  obtain ⟨a, h1, h2, h3, h4⟩ := numbers cs hm hM hω E
  have h5 : ∀ j k, j ≠ k → F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) = 0 → a j k = 0 := fun j k hjk h0 => comm_zero cs hm hM hω E hjk h0 (h1 j k)
  obtain ⟨h6, h7⟩ := real_form cs hm hM hω E (td_all h1 h3 h4 h5)
  exact ⟨a, fun j k => ⟨h1 j k, h2 j k⟩, h3, h4, h5, _, h6, fun e he f => (h7 e he f).trans (exists_congr fun c => by simp only [qq])⟩

end Form

end ODDREAL
