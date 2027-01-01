/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AlPowSj
public import Library.MilnorTools.EquiSimple
public import Library.MilnorTools.PfFrame
public import Library.MilnorTools.LiftOfFlat
public import Library.MilnorTools.LmAddImNe
public import Library.MilnorTools.KSConvex

@[expose] public section

/-!
# The half turn numbers at an odd level, the fit of the end tubes, and the belt maps

HAND PROOF. The level `m` is odd, and `ε` is the sign with `i^m = ε i`. The half turn at the wall `H_j` changes `p_k` to `p_k ± i d_jk p_j`. These numbers `d_jk` are real.
(1) Zeros and products (`half_bc`). If `m_jk = 2`, then `d_jk = 0`; if `m_jk ≥ 3`, then `d_jk ≠ 0`. The continuation along the two words of the braid relation is the same, so the two matrices satisfy the braid relation (`braid`), and `d_jk d_kj = 4 cos²(πt/m_jk)` with `1 ≤ t < m_jk/2`.
(2) Rank two (`num_w`, `num_b`). At an isotropic point of the tube the symmetry that exchanges the nodes and the conjugation give `|p_w| = |p_b|`. A continuation along an arc of a circle gives `p_w = i(d - ε e^(-πi/h)) p_b`. So `|d - ε e^(-πi/h)| = 1`, and `d ≠ 0` gives `d = 2ε cos(π/h)`.
(3) An eigenvector (`eig_ex`). Restrict the `p_j` to the plane of the Coxeter element. There they are positive multiples `v_j` of the two functions of rank two. The half turn of one colour class restricts to a half turn in the plane, so `∑_j d_jk v_j = 2ε cos(π/h) v_k`.
(4) The scaling (`num_scale`). The diagram is a tree, so there are positive factors `s_j` for which the matrix `s_k ε d_jk / s_j` has entries at most `2 cos(π/m_jk)`, by (1). By (3) it has a positive eigenvector with the eigenvalue `2 cos(π/h)`, which is also the eigenvalue of a positive eigenvector of the symmetric matrix `(2 cos(π/m_jk))`. So the two matrices are equal: `s_k ε d_jk = 2 cos(π/m_jk) s_j`.
(5) Near a face of the chamber the inverse of `p` lifts to parameters `t` with `p_k = e^(t_k)` on the face colour. If `t_k` grows by `(m+1)πi`, with the correction of the other coordinates, then the lift changes by the simple reflection, so the orbit does not change (`lift_t`, `joint_t`). With the numbers of (4) this says that the tubes at the two ends of the strip fit at the wall of each colour (`face_fit`, `fit_white`, `fit_black`); the lift on the strip and the lift at the face agree by the uniqueness of lifts (`strip`, `cmp`).
(6) The map `-w₀` permutes the `p_j` and keeps the numbers `d_jk` (`p_nu`, `d_st`), so the factors can be chosen symmetric (`num_sym`), and the lift has a half period (`per_x`, `per_F`). The belt maps `fs` are the two end tubes, turned by multiples of `mπ`. They fit at each belt wall (`fs_fit`), and after `mh + 2` times they repeat up to `-w₀` (`fs_per`).

FIDELITY. This is a support file. It states no printed result of the paper. The rank is at least two and the level is odd.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

section Part1

open Topology Filter

namespace ENDSM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open OBEDGE hiding IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open SOLM (IsSolm)

open ORTHM (IsFramem IsEdgeBasism)

open HREALM (IsTurnm EBm EBm.edge)

open CLORTH (PP kc)

open CLHREAL (PR mem_PR wC wC_sj pr_sj_self mem_Dj Dj wa wa_eq simple_PR re_pos)

open CLENDS (Vt JDom Kc Face Star al mem_Kc gf_K al_self al_K al_sj Dj_al Face_Star Face_al rf rf_apply rf_empty al_rf_in al_rf_out rf_insert rf_ind rf_mem mem_Star isOpen_Star convex_Star Star_sj Star_rf tube_Star out_K Star_out tube_iff
  RK Jn mem_Jn Jn_sub RK_neBot rf_tube tube_ne star_eqOn inv_ext bd_of_cont cl_eq inv_rf al_ne log_neg sq_log_bound lin_sum inv_of_ker prod_PR Rp prodF_split Rp_ne fd_an Gd rf_real real_ext log_const wC_simple isOpen_JD vc_ker nbhd_v divide sc_ex)

section Sh

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) {m : ℕ} {d : B → B → ℝ}

/-- the turn of the parameter by `(m+1)πi` at the node `k` -/
noncomputable def shm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (c : Bool) (d : B → B → ℝ) (k : B) (t : B → ℂ) : B → ℂ := fun j =>
  if j = k then t k + ((m : ℂ) + 1) * Real.pi * Complex.I else if χ.colour j = c then t j else t j + Complex.I * d k j * Complex.exp (t k)

theorem exp_mpi (ho : Odd m) : Complex.exp (((m : ℂ) + 1) * Real.pi * Complex.I) = 1 := by
  obtain ⟨n, rfl⟩ := ho
  rw [show (((2 * n + 1 : ℕ) : ℂ) + 1) * Real.pi * Complex.I = ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

theorem ps_shm (ho : Odd m) {t : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : psm χ m c d (shm χ m c d k t) = Function.update (psm χ m c d t) k (-psm χ m c d t k) := by
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h1 : ∀ l ∈ Kc χ c, l ≠ k → shm χ m c d k t l = t l := fun l hl hlk => by
    unfold shm; rw [ite_eq_right hlk, ite_eq_left ((mem_Kc cs χ c).1 hl)]
  have h2 : shm χ m c d k t k = t k + ((m : ℂ) + 1) * Real.pi * Complex.I := by unfold shm; rw [ite_eq_left rfl]
  funext j
  by_cases hj : j ∈ Kc χ c
  · rw [ps_in cs χ c hj]
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self, ps_in cs χ c hj, h2, show 1 / ((m : ℂ) + 1) * (t j + ((m : ℂ) + 1) * Real.pi * Complex.I) = 1 / ((m : ℂ) + 1) * t j + Real.pi * Complex.I by field_simp, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    · rw [Function.update_of_ne hjk, ps_in cs χ c hj, h1 j hj hjk]
  · have hjk : j ≠ k := fun h => hj (h ▸ hk)
    have h3 : shm χ m c d k t j = t j + Complex.I * d k j * Complex.exp (t k) := by
      unfold shm; rw [ite_eq_right hjk, ite_eq_right fun h => hj ((mem_Kc cs χ c).2 h)]
    rw [Function.update_of_ne hjk, ps_out cs χ c hj, ps_out cs χ c hj, h3]
    rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ (fun k => ((d k j / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (Complex.exp (t k) * t k)) hk, h2, Complex.exp_add, exp_mpi ho]
    rw [Finset.sum_congr rfl fun l hl => by rw [h1 l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)]]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring

end Sh

section Jt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

variable (N : NFm cs χ m c p d u H) (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p)

include N hm hM hω hp

/-- the lift in `V_ℂ`, with the turn at one node -/
theorem lift_t (E : EBm cs χ m ω p q) {v : B → ℝ} (hv : ∀ j, 0 < v j) (A : ℝ) : ∃ (r₀ δ : ℝ) (Z : (B → ℂ) → B → ℂ), 0 < δ ∧
    (∀ t ∈ JDom χ c v r₀ A δ, Z t ∈ Gd cs χ c u ∧ AnalyticAt ℂ Z t ∧ Phm χ m c d u H (Z t) = psm χ m c d t) ∧
    (∀ t ∈ JDom χ c v r₀ A δ, (∀ j, (t j).im = 0) → ∃ x ∈ oCh M, Z t = re2c x) ∧
    ∀ t ∈ JDom χ c v r₀ A δ, ∀ k ∈ Kc χ c, shm χ m c d k t ∈ JDom χ c v r₀ A δ → Z (shm χ m c d k t) = wC cs (cs.simple k) (Z t) := by
  obtain ⟨x₀, hx, hPx⟩ := face_ex cs χ c hm hM hω hp hv
  have hG := face_Gd cs χ c N hm hM hω E hx
  obtain ⟨e, he, hs, ha⟩ := CLORTH.loc_inv (ph_an cs χ c N hG) (ph_inv cs χ c N hm hM hω E hx)
  have hsy : e.symm (Phm χ m c d u H (re2c x₀)) = re2c x₀ := by rw [← he]; exact e.left_inv hs
  have hGn := (isOpen_Gd cs χ c N).mem_nhds hG
  have hO : ∀ᶠ y in 𝓝 (Phm χ m c d u H (re2c x₀)), y ∈ e.target ∧ AnalyticAt ℂ e.symm y ∧ e.symm y ∈ Gd cs χ c u ∧ ∀ k ∈ Kc χ c, wC cs (cs.simple k) (e.symm y) ∈ e.source := by
    refine Filter.Eventually.and (e.open_target.mem_nhds (by rw [← he]; exact e.map_source hs)) (ha.eventually_analyticAt.and (Filter.Eventually.and (ha.continuousAt.eventually (by rw [hsy]; exact hGn)) ((Filter.eventually_all_finset (Kc χ c)).2 fun k hk => ?_)))
    have h1 : ContinuousAt (fun y => wC cs (cs.simple k) (e.symm y)) (Phm χ m c d u H (re2c x₀)) := (wC cs (cs.simple k)).continuous.continuousAt.comp ha.continuousAt
    refine h1.eventually (e.open_source.mem_nhds ?_)
    show wC cs (cs.simple k) (e.symm (Phm χ m c d u H (re2c x₀))) ∈ e.source
    rw [hsy, wC_simple, Face_al cs χ c hx hk, mul_zero, zero_smul, sub_zero]; exact hs
  let Ps : (B → ℂ) × (B → ℂ) → B → ℂ := fun a j => if j ∈ Kc χ c then a.1 j else a.1 j - ∑ k ∈ Kc χ c, ((d k j / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * a.2 k
  have hPs : Continuous Ps := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ∈ Kc χ c
    · simp only [Ps, hj, ite_true]; fun_prop
    · simp only [Ps, hj, ite_false]; fun_prop
  have hP0 : Ps (fun j => if j ∈ Kc χ c then 0 else (v j : ℂ), 0) = Phm χ m c d u H (re2c x₀) := by
    rw [ph_face cs χ c N hm hM hω hp E hx]
    funext j
    simp only [Ps, hPx j]
    by_cases hj : j ∈ Kc χ c
    · simp [hj]
    · simp [hj]
  have hPc : Tendsto Ps (𝓝 (fun j => if j ∈ Kc χ c then 0 else (v j : ℂ), 0)) (𝓝 (Phm χ m c d u H (re2c x₀))) := by rw [← hP0]; exact hPs.tendsto _
  have h1 := hPc.eventually hO
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
  obtain ⟨ε₂, hε₂, h3⟩ := PP_near cs χ hm hM hω hp hx.1 (h2.continuousAt.preimage_mem_nhds (Filter.inter_mem hGn (e.open_source.mem_nhds hs)))
  obtain ⟨r₀, hr₀⟩ := exp_small m A (lt_min hε₁ hε₂)
  have hvm : ∃ r > 0, ∀ j, r ≤ v j := by
    by_cases hB : Nonempty B
    · obtain ⟨j, hj⟩ := Finite.exists_min v
      exact ⟨v j, hv j, hj⟩
    · exact ⟨1, one_pos, fun j => (hB ⟨j⟩).elim⟩
  obtain ⟨r, hr, hrv⟩ := hvm
  refine ⟨r₀, min r (min ε₁ ε₂), fun t => e.symm (psm χ m c d t), lt_min hr (lt_min hε₁ hε₂), ?_⟩
  have hK : ∀ t ∈ JDom χ c v r₀ A (min r (min ε₁ ε₂)), ∀ k ∈ Kc χ c, ‖Complex.exp (1 / ((m : ℂ) + 1) * t k)‖ < min ε₁ ε₂ ∧ ‖Complex.exp (t k) * t k‖ < min ε₁ ε₂ ∧ Real.exp (t k).re < min ε₁ ε₂ := fun t ht k hk => by
    have h4 := ht k
    rw [ite_eq_left ((mem_Kc cs χ c).1 hk)] at h4
    exact hr₀ _ h4.1 h4.2
  have hI : ∀ t ∈ JDom χ c v r₀ A (min r (min ε₁ ε₂)), ∀ i, i ∉ Kc χ c → ‖t i - v i‖ < min r (min ε₁ ε₂) := fun t ht i hi => by
    have h4 := ht i
    rwa [ite_eq_right fun h => hi ((mem_Kc cs χ c).2 h)] at h4
  have hgood : ∀ t ∈ JDom χ c v r₀ A (min r (min ε₁ ε₂)), psm χ m c d t ∈ e.target ∧ AnalyticAt ℂ e.symm (psm χ m c d t) ∧ e.symm (psm χ m c d t) ∈ Gd cs χ c u ∧ ∀ k ∈ Kc χ c, wC cs (cs.simple k) (e.symm (psm χ m c d t)) ∈ e.source := fun t ht => by
    have h4 : psm χ m c d t = Ps (fun j => if j ∈ Kc χ c then Complex.exp (1 / ((m : ℂ) + 1) * t j) else t j, fun k => if k ∈ Kc χ c then Complex.exp (t k) * t k else 0) := by
      funext j
      by_cases hj : j ∈ Kc χ c
      · simp only [Ps, psm, hj, ite_true]
      · simp only [Ps, psm, hj, ite_false]
        congr 1
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk]
    rw [h4]
    refine h1 ?_
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε₁, dist_pi_lt_iff hε₁]
    refine ⟨fun j => ?_, fun k => ?_⟩
    · by_cases hj : j ∈ Kc χ c
      · simp only [hj, ite_true, dist_zero_right]; exact (hK t ht j hj).1.trans_le (min_le_left _ _)
      · simp only [hj, ite_false, dist_eq_norm]; exact (hI t ht j hj).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · by_cases hk : k ∈ Kc χ c
      · simp only [hk, ite_true, Pi.zero_apply, dist_zero_right]; exact (hK t ht k hk).2.1.trans_le (min_le_left _ _)
      · simp only [hk, ite_false, Pi.zero_apply, dist_self]; exact hε₁
  have hPhi : ∀ t ∈ JDom χ c v r₀ A (min r (min ε₁ ε₂)), Phm χ m c d u H (e.symm (psm χ m c d t)) = psm χ m c d t := fun t ht => by rw [← he]; exact e.right_inv (hgood t ht).1
  refine ⟨fun t ht => ⟨(hgood t ht).2.2.1, (hgood t ht).2.1.comp (ps_an cs χ c t), hPhi t ht⟩, fun t ht hre => ?_, fun t ht k hk hsh => ?_⟩
  ·
    have hre' : ∀ j, t j = (((t j).re : ℝ) : ℂ) := fun j => Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact hre j)
    have hpos : ∀ i, i ∉ Kc χ c → 0 < (t i).re := fun i hi => by
      have h4 := (Complex.abs_re_le_norm _).trans_lt ((hI t ht i hi).trans_le (min_le_left _ _))
      rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h4
      linarith [hrv i, h4.1]
    obtain ⟨x, hxc, hxP⟩ := ORTHM.PP_onto cs hm hM hω hp (y := fun j => if j ∈ Kc χ c then Real.exp (t j).re else (t j).re) (fun j => by split_ifs with h; exacts [(Real.exp_pos _).le, (hpos j h).le])
    have hxP' := congrFun hxP
    have hxo : x ∈ oCh M := (ORTHM.PP_open cs hm hM hω hp hxc).2 fun j => by rw [hxP']; split_ifs with h; exacts [Real.exp_pos _, hpos j h]
    have h4 := h3 x hxc fun j => by
      rw [hxP', hPx]
      by_cases hj : j ∈ Kc χ c
      · simp only [hj, ite_true, sub_zero, abs_of_pos (Real.exp_pos _)]; exact (hK t ht j hj).2.2.trans_le (min_le_right _ _)
      · simp only [hj, ite_false]
        have h5 := (Complex.abs_re_le_norm _).trans_lt ((hI t ht j hj).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        rwa [Complex.sub_re, Complex.ofReal_re] at h5
    refine ⟨x, hxo, ?_⟩
    have h5 : psm χ m c d t = e (re2c x) := by
      rw [he, ph_ch cs χ c N hm hM hω hp E hxo h4.1]
      congr 1
      funext j
      rw [hxP']
      by_cases hj : j ∈ Kc χ c
      · simp only [hj, ite_true, Real.log_exp]; exact hre' j
      · simp only [hj, ite_false]; exact hre' j
    show e.symm (psm χ m c d t) = _
    rw [h5]; exact e.left_inv h4.2
  ·
    show e.symm (psm χ m c d (shm χ m c d k t)) = _
    have h4 : e (wC cs (cs.simple k) (e.symm (psm χ m c d t))) = psm χ m c d (shm χ m c d k t) := by
      rw [he, ph_sj cs χ c N hk (hgood t ht).2.2.1, hPhi t ht, ps_shm cs χ c N.od hk]
    rw [← h4]; exact e.left_inv ((hgood t ht).2.2.2 k hk)

/-- **JOINT at an odd level, with the turn**: if `t_k` grows by `(m+1)πi` and each `t_i` of the other colour by `i d_ki e^(t_k)`, the point of `V_ℂ^reg / W` does not change. -/
theorem joint_t (E : EBm cs χ m ω p q) {v : B → ℝ} (hv : ∀ j, 0 < v j) (A : ℝ) : ∃ (r₀ δ : ℝ) (X : (B → ℂ) → Reg cs), 0 < δ ∧ ContinuousOn X (JDom χ c v r₀ A δ) ∧
    (∀ t ∈ JDom χ c v r₀ A δ, ∃ g, IsFramem cs χ m g (X t) ∧ ∀ᶠ t' in 𝓝 t, g (vc cs (X t').1) = Vt χ c t') ∧
    (∀ t ∈ JDom χ c v r₀ A δ, (∀ j, (t j).im = 0) → (∃ x ∈ oCh M, vc cs (X t).1 = re2c x) ∧ ∀ᶠ t' in 𝓝 t, ∀ j, p j (vc cs (X t').1) = Vt χ c t' j) ∧
    ∀ t ∈ JDom χ c v r₀ A δ, ∀ k, χ.colour k = c → shm χ m c d k t ∈ JDom χ c v r₀ A δ → oc cs (X (shm χ m c d k t)) = oc cs (X t) := by
  classical
  obtain ⟨r₀, δ, Z, hδ, h1, h2, h3⟩ := lift_t cs χ c N hm hM hω hp E hv A
  have hpsn : ∀ (t : B → ℂ), ∀ k ∈ Kc χ c, psm χ m c d t k ≠ 0 := fun t k hk => by rw [ps_in cs χ c hk]; exact Complex.exp_ne_zero _
  have hX : ∀ t ∈ JDom χ c v r₀ A δ, ∃ e : Reg cs, vc cs e.1 = Z t := fun t ht => CLRFUNIQ.reg_of cs (gd_reg cs χ c N (h1 t ht).1 fun k hk => by rw [(h1 t ht).2.2]; exact hpsn t k hk)
  obtain ⟨e₀⟩ : Nonempty (Reg cs) := by
    obtain ⟨φ, hφ⟩ := ex_model cs
    obtain ⟨x, hx⟩ := ex_point cs hφ hM hω χ
    obtain ⟨e, -⟩ := CLRFUNIQ.reg_of cs (z := re2c x) fun b hb h0 => by
      have := CLHREAL.re_pos cs hb (re2c_tube.2 hx); rw [h0] at this; exact lt_irrefl _ this
    exact ⟨e⟩
  let X : (B → ℂ) → Reg cs := fun t => if ht : t ∈ JDom χ c v r₀ A δ then (hX t ht).choose else e₀
  have hXv : ∀ t ∈ JDom χ c v r₀ A δ, vc cs (X t).1 = Z t := fun t ht => by
    show vc cs (dite _ _ _ : Reg cs).1 = _
    rw [dite_eq_left ht]; exact (hX t ht).choose_spec
  have hop := isOpen_JD cs χ c v r₀ A δ
  refine ⟨r₀, δ, X, hδ, fun t ht => ?_, fun t ht => ?_, fun t ht hre => ⟨?_, ?_⟩, fun t ht k hk hsh => ?_⟩
  · refine (CLJOIN.vc_emb cs).continuousWithinAt_iff.2 ?_
    exact ((h1 t ht).2.1.continuousAt.continuousWithinAt).congr (fun t' ht' => hXv t' ht') (hXv t ht)
  · have hsq : ∀ k ∈ Kc χ c, Phm χ m c d u H (Z t) k ^ (m + 1) = Complex.exp (t k) := fun k hk => by rw [(h1 t ht).2.2, ps_pw cs χ c hk]
    have hev : ∀ᶠ t' in 𝓝 t, Fgm χ m c d u H t (Z t') = Vt χ c t' := by
      have h4 : ∀ᶠ t' in 𝓝 t, ∀ k ∈ Kc χ c, |(t' k - t k).im| < Real.pi := (Filter.eventually_all_finset (Kc χ c)).2 fun k hk => by
        have h5 : ContinuousAt (fun t' : B → ℂ => |(t' k - t k).im|) t := (Complex.continuous_im.comp ((continuous_apply k).sub continuous_const)).abs.continuousAt
        exact h5.eventually_lt continuousAt_const (by simp [Real.pi_pos])
      filter_upwards [h4, hop.mem_nhds ht] with t' h5 h6
      exact fg_ps cs χ c (h1 t' h6).2.2 h5
    refine ⟨Fgm χ m c d u H t, ⟨fun i => ?_, ?_⟩, ?_⟩
    · rw [hXv t ht]; exact fg_sol cs χ c N E (h1 t ht).1 hsq i
    · rw [hXv t ht]
      have hfa : AnalyticAt ℂ (Fgm χ m c d u H t) (Z t) := by
        have h4 := (ph_near cs χ c N (h1 t ht).1 hsq).self_of_nhds
        exact fg_an cs χ c N h4.1 h4.2
      have h4 : (fderiv ℂ (Fgm χ m c d u H t) (Z t)).comp (fderiv ℂ Z t) = fderiv ℂ (Vt χ c) t := by
        rw [← fderiv_comp t hfa.differentiableAt (h1 t ht).2.1.differentiableAt]
        exact Filter.EventuallyEq.fderiv_eq hev
      obtain ⟨L, hL⟩ := inv_of_ker (L := fderiv ℂ Z t) fun w hw => (vc_ker cs χ c (t := t)).2 (by rw [← h4, ContinuousLinearMap.comp_apply, hw, map_zero])
      refine inv_of_ker fun w hw => ?_
      have h5 : fderiv ℂ Z t (L.symm w) = w := by rw [← hL]; exact L.apply_symm_apply w
      have h6 : L.symm w = 0 := (vc_ker cs χ c (t := t)).2 (by rw [← h4, ContinuousLinearMap.comp_apply, h5, hw])
      rw [← h5, h6, map_zero]
    · filter_upwards [hev, hop.mem_nhds ht] with t' h5 h6
      rw [hXv t' h6]; exact h5
  · obtain ⟨x, hx, h4⟩ := h2 t ht hre
    exact ⟨x, hx, by rw [hXv t ht, h4]⟩
  · obtain ⟨x, hx, h4⟩ := h2 t ht hre
    have h5 : ∀ᶠ t' in 𝓝 t, Z t' ∈ tube M := (h1 t ht).2.1.continuousAt.eventually (isOpen_tube.mem_nhds (by rw [h4]; exact re2c_tube.2 hx))
    have h6 : ∀ᶠ t' in 𝓝 t, ∀ k ∈ Kc χ c, |(t' k).im| < Real.pi := (Filter.eventually_all_finset (Kc χ c)).2 fun k hk => by
      have h5 : ContinuousAt (fun t' : B → ℂ => |(t' k).im|) t := (Complex.continuous_im.comp (continuous_apply k)).abs.continuousAt
      exact h5.eventually_lt continuousAt_const (by rw [hre k]; simp [Real.pi_pos])
    filter_upwards [h5, h6, hop.mem_nhds ht] with t' h7 h8 h9
    obtain ⟨a1, -, a3⟩ := h1 t' h9
    have h10 : ∀ k ∈ Kc χ c, p k (Z t') = Complex.exp (t' k) := fun k hk => by rw [N.pk k hk _ h7, ← ps_pw cs χ c (d := d) hk, ← a3, ph_pw cs χ c N a1 hk]
    intro j
    rw [hXv t' h9]
    by_cases hj : j ∈ Kc χ c
    · rw [h10 j hj]; exact (ite_eq_left ((mem_Kc cs χ c).1 hj)).symm
    · rw [ph_pi cs χ c N a1 h7 hj, a3, ps_out cs χ c hj, sub_add, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k hk => ?_, sub_zero]
      · exact (ite_eq_right fun h => hj ((mem_Kc cs χ c).2 h)).symm
      · have h11 := abs_lt.1 (h8 k hk)
        have h12 : (1 / ((m : ℂ) + 1) * t' k).im = (t' k).im / ((m : ℝ) + 1) := by
          rw [show 1 / ((m : ℂ) + 1) * t' k = ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * t' k by push_cast; ring, Complex.im_ofReal_mul]; ring
        have h13 : |(t' k).im / ((m : ℝ) + 1)| < Real.pi := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          exact lt_of_le_of_lt (div_le_self (abs_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) (h8 k hk)
        rw [abs_lt] at h13
        have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        rw [← ph_log cs χ c N a1 h7 hk, a3, ps_in cs χ c hk, Complex.log_exp (by rw [h12]; linarith [Real.pi_pos]) (by rw [h12]; linarith [Real.pi_pos]), h10 k hk]; field_simp; ring
  · have hk' := (mem_Kc cs χ c).2 hk
    have h4 : X (shm χ m c d k t) = cs.simple k • X t := CLJOIN.vc_inj cs (by
      rw [hXv _ hsh, h3 t ht k hk' hsh, ← hXv t ht]; exact CLHREAL.wC_vc cs _ _)
    rw [h4]; exact (oc_eq cs).2 ⟨_, rfl⟩

end Jt

end ENDSM

end Part1

section Part2

open Topology Filter

namespace NUMM

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (PR mem_PR simple_PR Dj mem_Dj wa wa_eq wC lc ph Up ptt ptt_surj wC_ptt nbr alt_pos Alg.alt Alg.Tr Alg.comm_zero Alg.braid_two Alg.cos_of_braid Alg.Um Alg.Lm)

open OBEDGE hiding order_ge IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open CLORTH

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism)

open HREALM (EBm IsTurnm Viam turn_congr turn_sum turn_uniq' via_one via_step via_uniq lc_sol lc_inj)

open ENDSM (TDo half_o)

open CLHREAL

local notation "gf" => F16.CoxeterMatrix.geometricForm

/-- the sign `ε`: `i^m = ε i` for odd `m` -/
noncomputable def ep (m : ℕ) : ℝ := (-1) ^ (m / 2)

theorem ep_sq (m : ℕ) : ep m * ep m = 1 := by unfold ep; rw [← pow_add, ← two_mul, pow_mul]; simp

theorem I_pow {m : ℕ} (ho : Odd m) : Complex.I ^ m = (ep m : ℂ) * Complex.I := by
  obtain ⟨k, rfl⟩ := ho
  unfold ep
  rw [show (2 * k + 1) / 2 = k by omega, pow_succ, pow_mul, Complex.I_sq]; push_cast; ring

section Bra

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

theorem lc_turn {d : B → B → ℝ} (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurnm cs χ m s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)) (j : B) (c : B → ℂ) :
    IsTurnm cs χ m 1 j (lc p c) (lc p (Alg.Tr (ph d) j c)) :=
  HREALM.lc_turn cs (fun j k => turn_congr cs χ m (ht 1 (Or.inl rfl) j k) (fun z _ => rfl) fun z _ => by show p k z + Complex.I * d j k * p j z = _; push_cast; ring) j c

/-- the continuation along an alternating word is the alternating product of the matrices -/
theorem via_alt (hM : IsIrreducible M) (E : EBm cs χ m ω p q) {d : B → B → ℝ} (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurnm cs χ m s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)) (n : ℕ) :
    ∀ {a b : B}, a ≠ b → n ≤ M a b → ∀ c, Viam cs χ m (cs.wordProd (CoxeterSystem.alternatingWord a b n)) (lc p c) (lc p (Alg.alt n (Alg.Tr (ph d) a) (Alg.Tr (ph d) b) c)) := by
  induction n with
  | zero =>
    intro a b _ _ c
    simp only [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd_nil]
    exact via_one cs hM (lc_sol cs E c)
  | succ n ih =>
    intro a b hab hn c
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat]
    have hn' : n + 1 ≤ M b a := by rw [M.symmetric]; exact hn
    exact via_step cs (alt_pos cs hab.symm hn') (lc_sol cs E _) (lc_sol cs E _) (ih hab.symm (by omega) c) (lc_turn cs ht b _)

/-- **the braid relation** -/
theorem braid (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {d : B → B → ℝ} (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurnm cs χ m s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z))
    {a b : B} (hab : a ≠ b) : Alg.alt (M a b) (Alg.Tr (ph d) a) (Alg.Tr (ph d) b) = Alg.alt (M a b) (Alg.Tr (ph d) b) (Alg.Tr (ph d) a) := by
  refine LinearMap.ext fun c => lc_inj cs hM hω E ?_
  have h1 := via_alt cs hM E ht (M a b) hab le_rfl c
  have h2 := via_alt cs hM E ht (M a b) hab.symm (by rw [M.symmetric]) c
  have h3 : cs.wordProd (CoxeterSystem.alternatingWord a b (M a b)) = cs.wordProd (CoxeterSystem.alternatingWord b a (M a b)) := by
    have := cs.wordProd_braidWord_eq a b
    unfold CoxeterSystem.braidWord at this
    rwa [M.symmetric b a] at this
  rw [h3] at h1
  exact via_uniq cs (lc_sol cs E _) (lc_sol cs E _) h1 h2

/-- **the numbers**: zeros and products -/
theorem half_bc (hm : 1 ≤ m) (ho : Odd m) (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {d : B → B → ℝ} (D : TDo cs χ m p d) :
    (∀ j k, M j k = 2 → d j k = 0) ∧ (∀ j k, 3 ≤ M j k → d j k ≠ 0) ∧
    ∀ j k, 3 ≤ M j k → ∃ t : ℕ, 1 ≤ t ∧ 2 * t < M j k ∧ d j k * d k j = 4 * Real.cos (Real.pi * t / M j k) ^ 2 := by
  have hne : ∀ {j k}, 2 ≤ M j k → j ≠ k := fun {j k} h h1 => by rw [h1, M.diagonal] at h; omega
  have hp0 : ∀ j k, ph d j k = 0 ↔ d j k = 0 := fun j k => by simp [ph]
  have hp1 : ∀ j k, 3 ≤ M j k → d j k ≠ 0 := fun j k h h0 => by
    refine RFJOINM.bond cs hm hM hω E h (a := 0) (turn_congr cs χ m (D.turn 1 (Or.inl rfl) j k) (fun z _ => rfl) fun z _ => ?_) rfl
    show _ = p k z + ((1 : ℝ) : ℂ) * Complex.I * d j k * p j z
    rw [h0]; simp
  refine ⟨fun j k h => ?_, hp1, fun j k h => ?_⟩
  · have h1 := hne h.ge
    have h3 := braid cs hM hω E D.turn h1
    rw [h] at h3
    obtain ⟨i, hi, hi'⟩ := nbr hM h2 k
    have hki : 3 ≤ M k i := by
      have a1 := M.off_diagonal k i (Ne.symm hi)
      have a2 := F16.Glue.coxeterMatrix_ne_zero cs k i
      have a3 : M k i ≠ 2 := fun h5 => hi' (by
        exact (F73.RootApi.form_simpleRoot_eq_zero_iff (M := M) i k hi).2 (by rw [M.symmetric]; exact h5))
      omega
    refine (hp0 j k).1 (Alg.comm_zero h1 ⟨i, fun h4 => hp1 k i hki ((hp0 k i).1 h4)⟩ ?_)
    have h4 : Alg.Tr (ph d) k * (Alg.Tr (ph d) j * 1) = Alg.Tr (ph d) j * (Alg.Tr (ph d) k * 1) := h3
    rw [mul_one, mul_one] at h4; exact h4.symm
  · have h1 := hne (by omega : 2 ≤ M j k)
    have h3 := Alg.braid_two (φ := ph d) (fun j => (hp0 j j).2 (D.col j j rfl)) h1 (braid cs hM hω E D.turn h1)
    obtain ⟨t, ht1, ht2, ht3⟩ := Alg.cos_of_braid (fun h4 => hp1 j k h ((hp0 j k).1 h4)) (fun h4 => hp1 k j (by rw [M.symmetric]; exact h) ((hp0 k j).1 h4)) (by omega) h3
    have h4 : d j k * d k j = 4 * Real.cos (Real.pi * t / M j k) ^ 2 := by
      have h5 : -(ph d j k * ph d k j) = ((d j k * d k j : ℝ) : ℂ) := by
        simp only [ph]; push_cast; linear_combination (-(d j k : ℂ) * d k j) * Complex.I_mul_I
      rw [h5] at ht3; exact_mod_cast ht3
    exact ⟨t, ht1, ht2, h4⟩

/-- a point of the tube where all `p_j` are not zero -/
theorem pt_ne (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) : ∃ z ∈ tube M, ∀ j, p j z ≠ 0 := by
  obtain ⟨x, hx, hP⟩ := ORTHM.PP_onto cs hm hM hω hp (y := fun _ => 1) fun _ => zero_le_one
  refine ⟨re2c x, re2c_tube.2 ((ORTHM.PP_open cs hm hM hω hp hx).2 fun j => by rw [hP]; exact one_pos), fun j => ?_⟩
  rw [ORTHM.edge_real cs hm hM hω hp hx, hP]; simp

end Bra

section Two

open CLRANK2 CLRK2HOL

open CLNUM (iso_ro iso_arc sb_sg)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

local notation "η" => eta (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

variable {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

include r

/-- the point `c0` is isotropic -/
theorem c0_iso (hω : F8.IsFundamentalWeights M ω) : zmL χ w b (RK2M.c0 χ w b ω) = 0 := by
  have hs : ((Real.sin ϑ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sin_pos (hm3 r)).ne'
  have h1 : (Complex.exp (((ϑ / 2 : ℝ) : ℂ) * Complex.I)) = η * Complex.exp (-(((ϑ / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [eta_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hη := eta_ne χ.order
  rw [zm_app]; unfold RK2M.c0
  rw [X_vec r hω, Y_vec r hω, h1]
  field_simp
  ring

/-- **the number of the half turn of `p_b` through the white wall** at the level `m`: `|p_w| = |p_b|` at the isotropic point gives `d = 0` or `d = 2 ε cos(π/h)` -/
theorem num_w (hm : 1 ≤ m) (ho : Odd m) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {d : ℝ} (hd : d ≠ 0) (h : IsTurnm cs χ m (-1) w (p b) fun z => p b z + ((-1 : ℝ) : ℂ) * Complex.I * d * p w z) :
    d = ep m * (2 * Real.cos (Real.pi / χ.order)) := by
  have hp : IsEdgeBasism cs χ m ω p := ⟨E.bv, E.edge cs hω⟩
  set z := RK2M.c0 χ w b ω with hzd
  have ht : z ∈ tube M := RK2M.c0_tube r hω
  have hz : zmL χ w b z = 0 := c0_iso r hω
  have hcj : p w z = (starRingEnd ℂ) (p b z) := by
    have h1 := RK2M.p_sg' r hm hω hp (subset_closure ht)
    rw [← h1, RK2M.c0_sg r hω]
    have h2 := HREALM.EBm.conj cs hm r.irr hω E b z ht
    rw [← h2, Complex.conj_conj]
  have hne : p b z ≠ 0 := fun h0 => RK2M.nz2 r hω hm E ht h0 (by rw [hcj, h0, map_zero])
  obtain ⟨h1, h2⟩ := iso_ro r hz
  obtain ⟨F, f1, f2, f3⟩ := h
  have hη := eta_ne χ.order
  have he : Complex.exp (-((ϑ : ℂ) * Complex.I)) = η⁻¹ := by rw [eta_eq, Complex.exp_neg]
  have ht' : sg w b z ∈ tube M := (sg_tube r).2 ht
  have harc := fun τ (hτ : τ ∈ Set.Icc (0 : ℝ) 1) => iso_arc r ht hz hτ
  have a0 : z ∈ Dj cs (-1) w := by have := harc 0 ⟨le_rfl, zero_le_one⟩; simpa using this
  have a1 : η⁻¹ • z ∈ Dj cs (-1) w := by have := harc 1 ⟨zero_le_one, le_rfl⟩; rwa [Complex.ofReal_one, one_mul, he] at this
  have g1 := RK2M.hom_path (χ := χ) (m := m) (f := F) (z := z) (s := -((ϑ : ℂ) * Complex.I)) fun τ hτ => f1 _ (harc τ hτ)
  rw [he, f2 z ht a0] at g1
  have g2 : p b (sg w b z) + ((-1 : ℝ) : ℂ) * Complex.I * d * p w (sg w b z) = F (wa cs (cs.simple w) (sg w b z)) := f3 (sg w b z) ht' (by rw [wa_eq, h1]; exact a1)
  rw [wa_eq, h1, g1, RK2M.p_sg r hm hω hp (subset_closure ht), RK2M.p_sg' r hm hω hp (subset_closure ht)] at g2
  have hk : Complex.exp (RK2M.km χ m * -((ϑ : ℂ) * Complex.I)) = -((ep m : ℂ) * Complex.I) * η⁻¹ := by
    have h3 : (RK2M.km χ m * -((ϑ : ℂ) * Complex.I)) = (m : ℂ) * -((Real.pi : ℂ) / 2 * Complex.I) + -((ϑ : ℂ) * Complex.I) := by
      have h4 : ((χ.order : ℂ)) * (ϑ : ℂ) = (Real.pi : ℂ) := by exact_mod_cast th_mul (hm3 r)
      unfold RK2M.km; linear_combination (-((m : ℂ) * Complex.I / 2)) * h4
    rw [h3, Complex.exp_add, he, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, ho.neg_pow, I_pow ho]
  rw [hk] at g2
  have h5 : p w z = Complex.I * ((d : ℂ) - (ep m : ℂ) * η⁻¹) * p b z := by push_cast at g2; linear_combination g2
  have h6 : ‖(d : ℂ) - (ep m : ℂ) * η⁻¹‖ = 1 := by
    have h7 := congrArg norm h5
    rw [hcj, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_I, one_mul] at h7
    have h8 : 0 < ‖p b z‖ := norm_pos_iff.2 hne
    nlinarith
  have h7 : (d - ep m * Real.cos ϑ) ^ 2 + (Real.sin ϑ) ^ 2 = 1 := by
    have h8 : Complex.normSq ((d : ℂ) - (ep m : ℂ) * η⁻¹) = 1 := by rw [Complex.normSq_eq_norm_sq, h6]; norm_num
    rw [Complex.normSq_apply] at h8
    have r1 : ((d : ℂ) - (ep m : ℂ) * η⁻¹).re = d - ep m * Real.cos ϑ := by rw [Complex.sub_re, Complex.re_ofReal_mul, etai_re, Complex.ofReal_re]
    have r2 : ((d : ℂ) - (ep m : ℂ) * η⁻¹).im = ep m * Real.sin ϑ := by rw [Complex.sub_im, Complex.im_ofReal_mul, etai_im, Complex.ofReal_im]; ring
    rw [r1, r2] at h8
    have := ep_sq m
    nlinarith
  have h8 := Real.sin_sq_add_cos_sq ϑ
  have h9 : d * (d - ep m * (2 * Real.cos ϑ)) = 0 := by have := ep_sq m; nlinarith
  have h10 := sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_left hd)
  rw [h10]; rfl

/-- the swap maps a half turn through the black wall to a half turn through the white wall -/
theorem turn_sg {s : ℝ} {f g : (B → ℂ) → ℂ} (h : IsTurnm cs χ m s b f g) : IsTurnm cs χ m s w (fun z => f (sg w b z)) fun z => g (sg w b z) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  have hD : ∀ z, z ∈ Dj cs s w → sg w b z ∈ Dj cs s b := fun z hz => by
    rw [mem_Dj] at hz ⊢
    refine ⟨fun u hu hne => ?_, ?_⟩
    · rw [pr_sg r]
      exact hz.1 _ (dl_PR r hu) fun h => hne (by have := congrArg (dl w b) h; rwa [dl_dl, dl_simple, Equiv.swap_apply_left] at this)
    · rw [pr_sg r, dl_simple, Equiv.swap_apply_right]; exact hz.2
  refine ⟨fun z => F (sg w b z), fun z hz => RK2M.sol_sg r (h1 _ (hD z hz)), fun z hz hz' => h2 _ ((sg_tube r).2 hz) (hD z hz'), fun z hz hz' => ?_⟩
  rw [wa_eq] at hz' ⊢
  have := h3 (sg w b z) ((sg_tube r).2 hz) (by rw [wa_eq, sb_sg r]; exact hD _ hz')
  rw [wa_eq, sb_sg r] at this
  exact this

/-- **the number of the half turn of `p_w` through the black wall** -/
theorem num_b (hm : 1 ≤ m) (ho : Odd m) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {d : ℝ} (hd : d ≠ 0) (h : IsTurnm cs χ m (-1) b (p w) fun z => p w z + ((-1 : ℝ) : ℂ) * Complex.I * d * p b z) :
    d = ep m * (2 * Real.cos (Real.pi / χ.order)) :=
  have hp : IsEdgeBasism cs χ m ω p := ⟨E.bv, E.edge cs hω⟩
  num_w r hm ho hω E hd (turn_congr cs χ m (turn_sg r h) (fun z hz => (RK2M.p_sg r hm hω hp (subset_closure hz)).symm) fun z hz => by rw [RK2M.p_sg r hm hω hp (subset_closure hz), RK2M.p_sg' r hm hω hp (subset_closure hz)])

end Two

section Gen

open CLNUM (eS)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

theorem lc_eS (d : B → B → ℝ) {k : B} {S : Finset B} (hk : k ∉ S) (z : B → ℂ) : lc p (eS d k S) z = p k z + ∑ j ∈ S, Complex.I * d j k * p j z := by
  unfold lc eS
  have h1 : ∀ i, (if i = k then (1 : ℂ) else if i ∈ S then Complex.I * d i k else 0) * p i z = (if i = k then p k z else 0) + if i ∈ S then Complex.I * d i k * p i z else 0 := fun i => by
    by_cases e : i = k
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hk, one_mul, add_zero]
    · rw [ite_eq_right e, ite_eq_right e]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k)]
  congr 1
  rw [← Finset.sum_filter]; congr 1; ext i; simp

/-- **the continuation along the product of the reflections of one colour** -/
theorem via_class (hM : IsIrreducible M) (E : EBm cs χ m ω p q) {d : B → B → ℝ} (h0 : ∀ j, d j j = 0) (h2 : ∀ j k, M j k = 2 → d j k = 0) (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurnm cs χ m s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z))
    {c : Bool} {k : B} (hk : χ.colour k ≠ c) (S : Finset B) : (∀ i ∈ S, χ.colour i = c) → ∀ comm, Viam cs χ m (S.noncommProd cs.simple comm) (lc p (eS d k ∅)) (lc p (eS d k S)) ∧
      ∀ a, χ.colour a = c → a ∉ S → F16.CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) (simpleRoot a) = simpleRoot a := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ comm
    rw [Finset.noncommProd_empty]
    exact ⟨via_one cs hM (lc_sol cs E _), fun a _ _ => F16.Glue.geometricRepresentation_one_apply cs _⟩
  | insert a S ha ih =>
    intro hS comm
    have hS' : ∀ i ∈ S, χ.colour i = c := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have hac : χ.colour a = c := hS a (Finset.mem_insert_self a S)
    have comm' : (S : Set B).Pairwise (Function.onFun Commute cs.simple) := comm.mono fun i hi => Finset.mem_insert_of_mem hi
    obtain ⟨h3, h4⟩ := ih hS' comm'
    have h5 : (insert a S).noncommProd cs.simple comm = S.noncommProd cs.simple comm' * cs.simple a := Finset.noncommProd_insert_of_notMem' S a cs.simple comm ha
    rw [h5]
    constructor
    · refine via_step cs (by rw [h4 a hac ha]; exact simple_PR cs a) (lc_sol cs E _) (lc_sol cs E _) h3 ?_
      have h6 := lc_turn cs ht a (eS d k S)
      have hka : a ≠ k := fun e => hk (by rw [← e]; exact hac)
      have h7 : ∑ l, ph d a l * eS d k S l = Complex.I * d a k := by
        rw [Finset.sum_eq_single k (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ k) h]
        · unfold ph eS; rw [ite_eq_left rfl, mul_one]
        · unfold ph eS
          rw [ite_eq_right hl]
          by_cases hlS : l ∈ S
          · rw [CLNUM.same_col cs (χ := χ) h0 h2 (hac.trans (hS' l hlS).symm)]; simp
          · rw [ite_eq_right hlS, mul_zero]
      have h8 : Alg.Tr (ph d) a (eS d k S) = eS d k (insert a S) := by
        show eS d k S + (∑ l, ph d a l * eS d k S l) • Pi.single a 1 = _
        rw [h7]
        funext i
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        unfold eS
        by_cases hia : i = a
        · subst hia
          rw [ite_eq_right hka, ite_eq_right hka, ite_eq_right ha, ite_eq_left (Finset.mem_insert_self _ _), Pi.single_eq_same]; simp
        · rw [Pi.single_eq_of_ne hia, mul_zero, add_zero]
          by_cases hik : i = k
          · rw [ite_eq_left hik, ite_eq_left hik]
          · rw [ite_eq_right hik, ite_eq_right hik]
            by_cases hiS : i ∈ S
            · rw [ite_eq_left hiS, ite_eq_left (Finset.mem_insert_of_mem hiS)]
            · rw [ite_eq_right hiS, ite_eq_right fun h => (Finset.mem_insert.1 h).elim hia hiS]
      rw [h8] at h6; exact h6
    · intro a' ha' hn
      have hne : a ≠ a' := fun e => hn (by rw [e]; exact Finset.mem_insert_self _ _)
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hne (hac.trans ha'.symm), mul_zero, zero_smul, sub_zero]
      exact h4 a' ha' fun h => hn (Finset.mem_insert_of_mem h)

end Gen

section Plane

open CLRANK2 (R2 order_eq)

open CLSLICE (nd nd_t nd_f nd_col col_nd IsPv Lr Lr_apply Lc Lc_cv form_L pr_Ls tube_L wb_ne)

open CLNUM (eS equi_simple)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

variable (r : R2 χ' w b) (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include r hh P

/-- the continuation through `V + iC` restricts to the plane -/
theorem via_L (ho : χ'.order = χ.order) {g : W} {g' : W'} (hg : ∀ v, Lr χ ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g' v) = F16.CoxeterSystem.geometricRepresentation cs g (Lr χ ρ w b v)) {f k : (B → ℂ) → ℂ}
    (h : Viam cs χ m g f k) : Viam cs' χ' m g' (fun z => f (Lc χ ρ w b z)) fun z => k (Lc χ ρ w b z) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  have hU : ∀ z ∈ Up M', Lc χ ρ w b z ∈ Up M := fun z hz j => by
    rw [pr_Ls r hh P, Complex.im_ofReal_mul]; exact mul_pos (P.pos j) (hz _)
  have hw : ∀ z, Lc χ ρ w b (wC cs' g' z) = wC cs g (Lc χ ρ w b z) := fun z => by
    obtain ⟨x, y, rfl⟩ := ptt_surj z
    have e : ∀ x y, Lc χ ρ w b (ptt x y) = ptt (Lr χ ρ w b x) (Lr χ ρ w b y) := fun x y => by rw [ptt, map_add, map_smul, Lc_cv, Lc_cv, ptt]
    rw [wC_ptt, e, e, wC_ptt, hg, hg]
  refine ⟨fun z => F (Lc χ ρ w b z), fun z hz => SLICEM.sol_L r hh P ho (h1 _ (hU z hz)), fun z hz hz' => h2 _ (tube_L r hh P hz) (hU z hz'), fun z hz hz' => ?_⟩
  have h4 : wC cs g (Lc χ ρ w b z) ∈ Up M := by rw [← hw]; exact hU _ hz'
  show k (Lc χ ρ w b z) = F (Lc χ ρ w b (wC cs' g' z))
  rw [hw]; exact h3 _ (tube_L r hh P hz) h4

/-- **the eigenvector of the half turn numbers**: `∑_j d_jk v_j = ε 2 cos(π/h) v_k` -/
theorem eig_ex (hm : 1 ≤ m) (ho' : Odd m) (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q)
    {ω' : B' → B' →₀ ℝ} (hω' : F8.IsFundamentalWeights M' ω') {p' : B' → (B' → ℂ) → ℂ} (hp' : IsEdgeBasism cs' χ' m ω' p') {d : B → B → ℝ} (D : TDo cs χ m p d) :
    ∃ v : B → ℝ, (∀ j, 0 < v j) ∧ ∀ k, ∑ j, d j k * v j = ep m * (2 * Real.cos (Real.pi / χ.order)) * v k := by
  have hp : IsEdgeBasism cs χ m ω p := ⟨E.bv, E.edge cs hω⟩
  have h0 : ∀ j, d j j = 0 := fun j => D.col j j rfl
  have ht := D.turn
  have ho : χ'.order = χ.order := by rw [order_eq r]; exact hh
  obtain ⟨v, hv, hb⟩ := SLICEM.base_L r hh P hm hM ho hω hp hω' hp'
  obtain ⟨a1, -, -⟩ := half_bc cs hm ho' hM h2 hω E D
  refine ⟨v, hv, fun k => ?_⟩
  set c := !χ.colour k with hc
  have hkc : χ.colour k ≠ c := by rw [hc]; cases χ.colour k <;> simp
  have hck : χ.colour k = !c := by rw [hc, Bool.not_not]
  set i := nd w b c with hi
  set i' := nd w b (!c) with hi'
  have h2' : 2 ≤ Fintype.card B' := (CLRK2HOL.card_of (wb_ne r) r.all).ge
  obtain ⟨q', d', E', D'⟩ := half_o cs' χ' hm ho' r.irr hω' hp'
  obtain ⟨-, b2, -⟩ := half_bc cs' hm ho' r.irr h2' hω' E' D'
  have hM3 : 3 ≤ M' w b := by rw [← order_eq r]; exact CLRANK2.order_ge r
  have hM3' : 3 ≤ M' b w := by rw [M'.symmetric]; exact hM3
  let e : B' → ℝ := fun l => d' i l
  have het : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ l, IsTurnm cs' χ' m s i (p' l) (fun z => p' l z + s * Complex.I * e l * p' i z) := fun s hs l => D'.turn s hs i l
  have hnum : e i' = ep m * (2 * Real.cos (Real.pi / χ.order)) := by
    rw [← ho]
    have h3 := het (-1) (Or.inr rfl) i'
    have h4 : e i' ≠ 0 := by
      show d' i i' ≠ 0
      cases hcc : c
      · rw [hi, hi', hcc]; exact b2 _ _ hM3
      · rw [hi, hi', hcc]; exact b2 _ _ hM3'
    cases hcc : c
    · rw [hi, hi', hcc] at h3
      rw [hi', hcc] at h4 ⊢; exact num_w r hm ho' hω' E' h4 h3
    · rw [hi, hi', hcc] at h3
      rw [hi', hcc] at h4 ⊢; exact num_b r hm ho' hω' E' h4 h3
  have sol1 : ∀ x y : ℂ, ∀ z ∈ tube M', IsSolm cs' χ' m (fun z => x * p' i' z + y * p' i z) z := fun x y z hz => (SOLM.isSol_lin cs' χ' m ((hp'.1 i').1 z hz) ((hp'.1 i).1 z hz) x y).1
  have v1 : Viam cs' χ' m (cs'.simple i) (fun z => (v k : ℂ) * p' i' z) fun z => (v k : ℂ) * p' i' z + (v k * e i' * Complex.I : ℂ) * p' i z := by
    have s1 : ∀ z ∈ tube M', IsSolm cs' χ' m (fun z => (v k : ℂ) * p' i' z) z := fun z hz => by simpa using sol1 (v k) 0 z hz
    have t1 : IsTurnm cs' χ' m 1 i (fun z => (v k : ℂ) * p' i' z) fun z => (v k : ℂ) * p' i' z + (v k * e i' * Complex.I : ℂ) * p' i z :=
      turn_congr cs' χ' m (turn_sum cs' χ' m ({()} : Finset Unit) (fun _ => het 1 (Or.inl rfl) i') fun _ => (v k : ℂ)) (fun z _ => by simp) fun z _ => by simp; ring
    have := via_step cs' (w := 1) (k := i) (by rw [F16.Glue.geometricRepresentation_one_apply]; exact simple_PR cs' i) s1 (sol1 _ _) (via_one cs' r.irr s1) t1
    rwa [one_mul] at this
  have hS : ∀ j ∈ Finset.univ.filter (fun j => χ.colour j = c), χ.colour j = c := fun j hj => (Finset.mem_filter.1 hj).2
  have hkS : k ∉ Finset.univ.filter (fun j => χ.colour j = c) := fun h => hkc (hS k h)
  have v2 := via_L r hh P ho (g := χ.prod c) (g' := cs'.simple i) (fun x => by rw [equi_simple r hh P, hi, col_nd r]) (via_class cs hM E h0 a1 ht hkc (Finset.univ.filter fun j => χ.colour j = c) hS _).1
  have hbj : ∀ z ∈ tube M', ∀ j, p j (Lc χ ρ w b z) = (v j : ℂ) * p' (nd w b (χ.colour j)) z := fun z hz j => hb z (subset_closure hz) j
  set T : ℝ := ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = c), d j k * v j with hT
  have v3 : Viam cs' χ' m (cs'.simple i) (fun z => (v k : ℂ) * p' i' z) fun z => (v k : ℂ) * p' i' z + (T * Complex.I : ℂ) * p' i z := by
    obtain ⟨F, f1, f2, f3⟩ := v2
    refine ⟨F, f1, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
    · rw [f2 z hz hz']
      show lc p (eS d k ∅) (Lc χ ρ w b z) = (v k : ℂ) * p' i' z
      rw [lc_eS d (Finset.notMem_empty k), Finset.sum_empty, add_zero, hbj z hz, hck]
    · rw [← f3 z hz hz']
      show _ = lc p (eS d k _) (Lc χ ρ w b z)
      rw [lc_eS d hkS, hbj z hz, hck, hT]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hbj z hz, hS j hj]; ring
  obtain ⟨z, hz, hne⟩ := pt_ne cs' hm r.irr hω' hp'
  have h5 := add_left_cancel (via_uniq cs' (sol1 _ _) (sol1 _ _) v3 v1 z hz)
  have h6 := mul_right_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ (hne i) h5)
  have h7 : T = v k * e i' := by exact_mod_cast h6
  rw [hnum] at h7
  have h8 : ∑ j, d j k * v j = T := by
    rw [hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : χ.colour j = c
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, CLNUM.same_col cs (χ := χ) h0 a1 (by rw [hck]; exact Bool.eq_not.2 hj), zero_mul]
  rw [h8, h7]; ring

end Plane

section Main

open CLRANK2 (R2)

open CLNUM (tree_scale two_eig)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

/-- **the scaling of the half turn numbers at an odd level**: `s_k (ε d_jk) = 2 cos(π/m_jk) s_j` -/
theorem num_scale (hm : 1 ≤ m) (ho : Odd m) (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) {d : B → B → ℝ} (D : TDo cs χ m p d) :
    ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ j k, j ≠ k → s k * (ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * s j := by
  have h0 : ∀ j, d j j = 0 := fun j => D.col j j rfl
  have h3 := CLSLICE.three_le cs χ hM h2
  have h1 : χ.order ≠ 1 := by omega
  obtain ⟨ρ, P⟩ := CLSLICE.pv_ex cs χ hM h2
  have hf := CLSLICE.i2_fin χ.order h1 (by omega)
  obtain ⟨ω', hω'⟩ := F8.exists_isFundamentalWeights (CLSLICE.i2 χ.order h1).toCoxeterSystem
  have r : R2 (CLSLICE.i2c χ.order h1) false true := CLSLICE.i2_R2 χ.order h3
  obtain ⟨p', q', E'⟩ := EBm.ex (CLSLICE.i2 χ.order h1).toCoxeterSystem hm r.irr (CLSLICE.i2c χ.order h1) hω'
  obtain ⟨v, hv, he⟩ := eig_ex r (CLSLICE.i2_wb _ _) P hm ho hM h2 hω E hω' ⟨E'.bv, E'.edge _ hω'⟩ D
  obtain ⟨a1, a2, a3⟩ := half_bc cs hm ho hM h2 hω E D
  have apos : ∀ j k, 3 ≤ M j k → 0 < d j k * d k j := fun j k h => by
    obtain ⟨t, t1, t2, t3⟩ := a3 j k h
    have h4 : d j k * d k j ≠ 0 := mul_ne_zero (a2 j k h) (a2 k j (by rw [M.symmetric]; exact h))
    exact lt_of_le_of_ne (by rw [t3]; positivity) h4.symm
  have hsym : ∀ j k, M j k = M k j := fun j k => M.symmetric j k
  have hbond : ∀ j k, j ≠ k → M j k = 2 ∨ 3 ≤ M j k := fun j k hjk => by
    have h4 : M j k ≠ 1 := M.off_diagonal j k hjk
    have h5 : M j k ≠ 0 := by
      rw [← F16.Glue.orderOf_simple_mul_simple cs j k]; exact (orderOf_pos _).ne'
    omega
  have hadj : ∀ j k, (F16.coxeterGraph M).Adj j k → j ≠ k ∧ 3 ≤ M j k := fun j k h => by
    have h4 : j ≠ k ∧ M j k ≠ 2 := (F13.Glue.coxeterGraph_adj_iff M j k).1 h
    exact ⟨h4.1, (hbond j k h4.1).resolve_left h4.2⟩
  have hadj' : ∀ j k, 3 ≤ M j k → (F16.coxeterGraph M).Adj j k := fun j k h => (F13.Glue.coxeterGraph_adj_iff M j k).2 ⟨fun e => by rw [e, M.diagonal] at h; omega, by omega⟩
  let f : B → B → ℝ := fun j k => Real.sqrt (d j k * d k j)
  have fsym : ∀ j k, f j k = f k j := fun j k => by show Real.sqrt _ = Real.sqrt _; rw [mul_comm]
  have fpos : ∀ j k, 3 ≤ M j k → 0 < f j k := fun j k h => Real.sqrt_pos.2 (apos j k h)
  have fsq : ∀ j k, 3 ≤ M j k → f j k * f j k = d j k * d k j := fun j k h => Real.mul_self_sqrt (apos j k h).le
  have fz : ∀ j k, d j k = 0 → f j k = 0 := fun j k h => by show Real.sqrt _ = 0; rw [h, zero_mul, Real.sqrt_zero]
  let e : B → B → ℝ := fun j k => if k = j then 0 else 2 * Real.cos (Real.pi / (M j k : ℝ))
  have hle : ∀ j k, f j k ≤ e j k := fun j k => by
    by_cases hjk : j = k
    · subst hjk; rw [fz j j (h0 j)]; exact (ite_eq_left rfl).ge
    · have he' : e j k = 2 * Real.cos (Real.pi / (M j k : ℝ)) := ite_eq_right (Ne.symm hjk)
      rw [he']
      rcases hbond j k hjk with h4 | h4
      · rw [fz j k (a1 j k h4), h4]
        have : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by exact_mod_cast Real.cos_pi_div_two
        rw [this, mul_zero]
      · obtain ⟨t, t1, t2, t3⟩ := a3 j k h4
        have hm : (3 : ℝ) ≤ M j k := by exact_mod_cast h4
        have hm0 : (0 : ℝ) < M j k := by linarith
        have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast t1
        have ht2 : 2 * (t : ℝ) < M j k := by exact_mod_cast t2
        have hpi := Real.pi_pos
        have hc0 : 0 ≤ Real.cos (Real.pi * t / M j k) := Real.cos_nonneg_of_mem_Icc ⟨by have : 0 ≤ Real.pi * t / M j k := by positivity
                                                                                        linarith, by rw [div_le_div_iff₀ hm0 two_pos]; nlinarith⟩
        have h5 : f j k = 2 * Real.cos (Real.pi * t / M j k) := by
          show Real.sqrt _ = _
          rw [t3, show 4 * Real.cos (Real.pi * t / M j k) ^ 2 = (2 * Real.cos (Real.pi * t / M j k)) ^ 2 by ring, Real.sqrt_sq (by linarith)]
        rw [h5]
        have h6 : Real.cos (Real.pi * t / M j k) ≤ Real.cos (Real.pi / M j k) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hm0]; nlinarith) (by rw [div_le_div_iff_of_pos_right hm0]; nlinarith)
        linarith
  obtain ⟨s, hs, hst⟩ := tree_scale (F16.coxeterGraph M) (F24.Glue.coxeterGraph_isAcyclic cs) hM.2 χ.colour (fun u v h => F16.Glue.colour_ne_of_adj χ h) (fun j k => |d j k| / f j k)
    (fun j k h => div_pos (abs_pos.2 (a2 j k (hadj j k h).2)) (fpos j k (hadj j k h).2)) fun j k h => by
      have h4 := (hadj j k h).2
      rw [fsym k j, div_mul_div_comm, fsq j k h4, ← abs_mul, abs_of_pos (apos j k h4), div_self (apos j k h4).ne']
  have hsd : ∀ j k, s k * |d j k| = f j k * s j := fun j k => by
    by_cases h : 3 ≤ M j k
    · have h4 := hst j k (hadj' j k h)
      rw [← h4]; have := (fpos j k h).ne'; field_simp
    · have h4 : d j k = 0 := by
        by_cases hjk : j = k
        · rw [hjk, h0]
        · exact a1 j k ((hbond j k hjk).resolve_right h)
      rw [fz j k h4, h4, abs_zero, mul_zero, zero_mul]
  let f' : B → B → ℝ := fun j k => s k * (ep m * d j k) / s j
  have hf' : ∀ j k, f' j k * s j = s k * (ep m * d j k) := fun j k => div_mul_cancel₀ _ (hs j).ne'
  have hep : |ep m| = 1 := by unfold ep; simp
  have hle' : ∀ j k, f' j k ≤ e j k := fun j k => by
    refine le_trans ?_ (hle j k)
    show s k * (ep m * d j k) / s j ≤ _
    rw [div_le_iff₀ (hs j), ← hsd j k]
    refine mul_le_mul_of_nonneg_left ?_ (hs k).le
    calc ep m * d j k ≤ |ep m * d j k| := le_abs_self _
      _ = |d j k| := by rw [abs_mul, hep, one_mul]
  have h4 := two_eig (f := f') (e := e) (x := fun j => s j * v j) (ρ := ρ) (l := 2 * Real.cos (Real.pi / χ.order)) hle' (fun j => mul_pos (hs j) (hv j)) P.pos (fun k => by
      have : ∑ j, f' j k * (s j * v j) = s k * (ep m * ∑ j, d j k * v j) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hf' j k]; ring
      rw [this, he k]; have := ep_sq m; linear_combination (s k * (2 * Real.cos (Real.pi / χ.order)) * v k) * this) fun j => by
      rw [mul_assoc, ← P.eig j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      show (if k = j then 0 else 2 * Real.cos (Real.pi / (M j k : ℝ))) * ρ k = _
      split_ifs <;> ring
  exact ⟨s, hs, fun j k hjk => by rw [← hf' j k, h4 j k]; show (if k = j then 0 else _) * s j = _; rw [ite_eq_right (Ne.symm hjk)]⟩

end Main

end NUMM

end Part2

section Part3

namespace BELTM

open Set Filter Topology RAY ODDEND

section Core

variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*} {P : Type*} [TopologicalSpace P]

variable {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q : ℝ → X → X}

/-- the map `Y` is near `a` a flat map of the coordinates `q` -/
def Loc (Fl : ((B → ℂ) → X) → (B → ℂ) → Prop) (q : P → B → ℂ) (Y : P → X) (a : P) : Prop := ∃ f, Fl f (q a) ∧ ∀ᶠ a' in 𝓝 a, Y a' = f (q a')

/-- `q` is open at `a` -/
def OpAt (q : P → B → ℂ) (a : P) : Prop := ∀ V ∈ 𝓝 a, q '' V ∈ 𝓝 (q a)

theorem loc_uniq (hF : FlatSys Fl) {S : Set P} (hSo : IsOpen S) (hS : IsPreconnected S) {q : P → B → ℂ} (hq : ∀ a ∈ S, ContinuousAt q a) (ho : ∀ a ∈ S, OpAt q a) {Y Y' : P → X}
    (h : ∀ a ∈ S, Loc Fl q Y a) (h' : ∀ a ∈ S, Loc Fl q Y' a) {a₀ : P} (ha₀ : a₀ ∈ S) (h0 : Y =ᶠ[𝓝 a₀] Y') : ∀ a ∈ S, Y a = Y' a := by
  have hU : IsOpen {a | Y =ᶠ[𝓝 a] Y'} := isOpen_iff_mem_nhds.2 fun w hw => eventually_eventually_nhds.2 hw
  have h1 : S ⊆ {a | Y =ᶠ[𝓝 a] Y'} := by
    refine hS.subset_of_closure_inter_subset hU ⟨a₀, ha₀, h0⟩ fun a ⟨ha, haS⟩ => ?_
    obtain ⟨f, f1, f2⟩ := h a haS
    obtain ⟨f', f1', f2'⟩ := h' a haS
    have hfr : ∃ᶠ b in 𝓝 a, b ∈ {a | Y =ᶠ[𝓝 a] Y'} := mem_closure_iff_frequently.1 ha
    have h2 : ∃ᶠ b in 𝓝 a, f =ᶠ[𝓝 (q b)] f' := by
      refine (hfr.and_eventually ((hSo.eventually_mem haS).and ((eventually_eventually_nhds.2 f2).and (eventually_eventually_nhds.2 f2')))).mono fun b ⟨b1, b2, b3, b4⟩ => ?_
      have b5 : {a' | Y a' = Y' a' ∧ Y a' = f (q a') ∧ Y' a' = f' (q a')} ∈ 𝓝 b := by
        filter_upwards [b1, b3, b4] with a' c1 c2 c3 using ⟨c1, c2, c3⟩
      filter_upwards [ho b b2 _ b5] with v hv
      obtain ⟨a', ⟨c1, c2, c3⟩, rfl⟩ := hv
      rw [← c2, ← c3, c1]
    have h3 := hF.uniq f f' (q a) f1 f1' ((hq a haS).tendsto.frequently h2)
    show ∀ᶠ a' in 𝓝 a, Y a' = Y' a'
    filter_upwards [f2, f2', (hq a haS).eventually h3] with a' c1 c2 c3
    rw [c1, c2, c3]
  exact fun a ha => (h1 ha).self_of_nhds

/-- the signs -/
theorem lin_diag (hL : LinSys Fl) {f : (B → ℂ) → X} (ε : B → ℝ) (hε : ∀ j, ε j * ε j = 1) {w : B → ℂ} (h : Fl f fun j => (ε j : ℂ) * w j) : Fl (fun v => f fun j => (ε j : ℂ) * v j) w := by
  have e : ∀ v : B → ℂ, (fun i => ∑ j, ((Matrix.diagonal ε i j : ℝ) : ℂ) * v j) = fun j => (ε j : ℂ) * v j := fun v => by
    funext i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ (Ne.symm hj)]; simp) (fun h => absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq]
  have := hL (Matrix.diagonal ε) (Matrix.diagonal ε) (by rw [Matrix.diagonal_mul_diagonal]; simp only [hε]; exact Matrix.diagonal_one) f w (by rw [e]; exact h)
  simpa only [e] using this

/-- the parameters near a face -/
def DD (K : Finset B) (r A δ : ℝ) : Set (B → ℂ) := {t | ∀ j, if j ∈ K then (t j).re < r ∧ |(t j).im| < A else ‖t j - 1‖ < δ}

/-- the coordinates -/
noncomputable def Nn (K : Finset B) (ρ : B → ℝ) (a : ℂ) (t : B → ℂ) : B → ℂ := fun j => if j ∈ K then ((ρ j)⁻¹ : ℂ) * (a * Complex.exp (t j)) else ((ρ j)⁻¹ : ℂ) * t j

/-- the turn at one node -/
noncomputable def tu (K : Finset B) (m : ℕ) (d : B → B → ℝ) (k : B) (t : B → ℂ) : B → ℂ := fun j =>
  if j = k then t k + ((m : ℂ) + 1) * Real.pi * Complex.I else if j ∈ K then t j else t j + Complex.I * d k j * Complex.exp (t k)

/-- the turns at the nodes in `S` -/
noncomputable def TS (K : Finset B) (m : ℕ) (d : B → B → ℝ) (S : Finset B) (t : B → ℂ) : B → ℂ := fun j =>
  if j ∈ S then t j + ((m : ℂ) + 1) * Real.pi * Complex.I else if j ∈ K then t j else t j + ∑ k ∈ S, Complex.I * d k j * Complex.exp (t k)

theorem TS_ins {K : Finset B} {m : ℕ} {d : B → B → ℝ} {S : Finset B} (hS : S ⊆ K) {k : B} (hk : k ∈ K) (hkS : k ∉ S) (t : B → ℂ) : TS K m d (insert k S) t = tu K m d k (TS K m d S t) := by
  have h1 : TS K m d S t k = t k := by simp [TS, hkS, hk]
  funext j
  by_cases hjk : j = k
  · subst hjk; simp only [TS, tu, Finset.mem_insert_self, ite_true, hkS, hk, ite_false]
  · by_cases hjS : j ∈ S
    · have hjK := hS hjS
      simp only [TS, tu, Finset.mem_insert, hjk, hjS, hjK, or_true, ite_true, ite_false]
    · by_cases hjK : j ∈ K
      · simp only [TS, tu, Finset.mem_insert, hjk, hjS, hjK, or_false, ite_true, ite_false]
      · unfold tu
        rw [h1]
        simp only [TS, Finset.mem_insert, hjk, hjS, hjK, or_false, ite_false]
        rw [Finset.sum_insert hkS]; ring

theorem TS_cont (K : Finset B) (m : ℕ) (d : B → B → ℝ) (S : Finset B) : Continuous (TS K m d S) := by
  refine continuous_pi fun j => ?_
  unfold TS
  split_ifs <;> fun_prop

theorem op_of {g g' : ℂ → ℂ} (h : ∀ z, HasStrictDerivAt g (g' z) z) (hne : ∀ z, g' z ≠ 0) : IsOpenMap g := isOpenMap_iff_nhds_le.2 fun z => ((h z).map_nhds_eq (hne z)).ge

theorem Nn_cont (K : Finset B) (ρ : B → ℝ) (a : ℂ) : Continuous (Nn K ρ a) := by
  refine continuous_pi fun j => ?_
  unfold Nn
  split_ifs <;> fun_prop

theorem Nn_op {K : Finset B} {ρ : B → ℝ} (hρ : ∀ j, 0 < ρ j) {a : ℂ} (ha : a ≠ 0) (t : B → ℂ) : OpAt (Nn K ρ a) t := by
  have hr : ∀ j, ((ρ j)⁻¹ : ℂ) ≠ 0 := fun j => inv_ne_zero (by exact_mod_cast (hρ j).ne')
  have h1 : IsOpenMap (Pi.map fun j (z : ℂ) => if j ∈ K then ((ρ j)⁻¹ : ℂ) * (a * Complex.exp z) else ((ρ j)⁻¹ : ℂ) * z) := by
    refine IsOpenMap.piMap (fun j => ?_) ?_
    · by_cases hj : j ∈ K
      · simp only [hj, ite_true]
        exact op_of (g' := fun z => ((ρ j)⁻¹ : ℂ) * (a * Complex.exp z)) (fun z => ((Complex.hasStrictDerivAt_exp z).const_mul a).const_mul _) fun z => mul_ne_zero (hr j) (mul_ne_zero ha (Complex.exp_ne_zero z))
      · simp only [hj, ite_false]
        exact op_of (g' := fun z => ((ρ j)⁻¹ : ℂ) * 1) (fun z => (hasStrictDerivAt_id z).const_mul _) fun z => mul_ne_zero (hr j) one_ne_zero
    · rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot
  exact fun V hV => h1.image_mem_nhds hV

end Core

end BELTM

end Part3

section Part4

namespace BELTM

open Set Filter Topology RAY ODDEND

open NUMM (ep ep_sq I_pow)

section Core

variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*}

variable {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q : ℝ → X → X}

variable {K : Finset B} {ρ : B → ℝ} {m : ℕ} {r A δ : ℝ}

theorem I_exp (m : ℕ) : Complex.I ^ m = Complex.exp (((m * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [show (((m * Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (m : ℂ) * (Real.pi / 2 * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

theorem I_exp' {m : ℕ} (ho : Odd m) : -Complex.I ^ m = Complex.exp (((-(m * Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
  have h1 : Complex.exp (((-(m * Real.pi / 2) : ℝ) : ℂ) * Complex.I) = (Complex.I ^ m)⁻¹ := by
    rw [I_exp, ← Complex.exp_neg]; congr 1; push_cast; ring
  have h2 : Complex.I ^ m * -Complex.I ^ m = 1 := by
    have h3 := I_pow ho
    have h4 : (ep m : ℂ) * ep m = 1 := by exact_mod_cast ep_sq m
    rw [h3]; linear_combination (-(ep m : ℂ) * ep m) * Complex.I_mul_I + h4
  rw [h1]; exact (inv_eq_of_mul_eq_one_right h2).symm

theorem Nn_in (θ : ℝ) {t : B → ℂ} {j : B} (hj : j ∈ K) : Nn K ρ (Complex.exp ((θ : ℂ) * Complex.I)) t j = ((((ρ j)⁻¹ * Real.exp (t j).re : ℝ)) : ℂ) * Complex.exp ((((t j).im + θ : ℝ) : ℂ) * Complex.I) := by
  unfold Nn; rw [ite_eq_left hj]
  have h1 : Complex.exp (t j) = (Real.exp (t j).re : ℂ) * Complex.exp (((t j).im : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [h1]; push_cast; rw [add_mul, Complex.exp_add]; ring

theorem Nn_re (θ : ℝ) {t : B → ℂ} {j : B} (hj : j ∈ K) : (Nn K ρ (Complex.exp ((θ : ℂ) * Complex.I)) t j).re = (ρ j)⁻¹ * Real.exp (t j).re * Real.cos ((t j).im + θ) := by
  rw [Nn_in θ hj, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem Nn_im (θ : ℝ) {t : B → ℂ} {j : B} (hj : j ∈ K) : (Nn K ρ (Complex.exp ((θ : ℂ) * Complex.I)) t j).im = (ρ j)⁻¹ * Real.exp (t j).re * Real.sin ((t j).im + θ) := by
  rw [Nn_in θ hj, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem Nn_re' (a : ℂ) {t : B → ℂ} {j : B} (hj : j ∉ K) : (Nn K ρ a t j).re = (ρ j)⁻¹ * (t j).re := by
  unfold Nn; rw [ite_eq_right hj, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

theorem Nn_im' (a : ℂ) {t : B → ℂ} {j : B} (hj : j ∉ K) : (Nn K ρ a t j).im = (ρ j)⁻¹ * (t j).im := by
  unfold Nn; rw [ite_eq_right hj, ← Complex.ofReal_inv, Complex.im_ofReal_mul]

theorem Nn_RP (hρ : ∀ j, 0 < ρ j) (θ : ℝ) {t : B → ℂ} (h1 : ∀ k ∈ K, |(t k).im + θ| < Real.pi / 2) (h2 : ∀ e, e ∉ K → 0 < (t e).re) : Nn K ρ (Complex.exp ((θ : ℂ) * Complex.I)) t ∈ RP B := fun j => by
  by_cases hj : j ∈ K
  · rw [Nn_re θ hj]; exact mul_pos (mul_pos (inv_pos.2 (hρ j)) (Real.exp_pos _)) (Real.cos_pos_of_mem_Ioo (abs_lt.1 (h1 j hj)))
  · rw [Nn_re' _ hj]; exact mul_pos (inv_pos.2 (hρ j)) (h2 j hj)

/-- the region after the turn -/
def Ut (K : Finset B) (m : ℕ) (r A δ : ℝ) : Set (B → ℂ) := {t | ∀ j, if j ∈ K then ((t j).re < r ∧ |(t j).im| < A) ∧ m * Real.pi / 2 < (t j).im ∧ (t j).im < (m + 2) * Real.pi / 2 else ‖t j - 1‖ < δ ∧ 0 < (t j).im}

theorem Ut_open : IsOpen (Ut K m r A δ) := by
  have : Ut K m r A δ = ⋂ j, {t : B → ℂ | if j ∈ K then ((t j).re < r ∧ |(t j).im| < A) ∧ m * Real.pi / 2 < (t j).im ∧ (t j).im < (m + 2) * Real.pi / 2 else ‖t j - 1‖ < δ ∧ 0 < (t j).im} := by ext t; simp [Ut]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  have c1 : Continuous fun t : B → ℂ => (t j).re := Complex.continuous_re.comp (continuous_apply j)
  have c2 : Continuous fun t : B → ℂ => (t j).im := Complex.continuous_im.comp (continuous_apply j)
  by_cases hj : j ∈ K
  · simp only [hj, ite_true]
    exact ((isOpen_lt c1 continuous_const).inter (isOpen_lt c2.abs continuous_const)).inter ((isOpen_lt continuous_const c2).inter (isOpen_lt c2 continuous_const))
  · simp only [hj, ite_false]
    exact (isOpen_lt (((continuous_apply j).sub continuous_const).norm) continuous_const).inter (isOpen_lt continuous_const c2)

theorem DD_open : IsOpen (DD K r A δ) := by
  have : DD K r A δ = ⋂ j, {t : B → ℂ | if j ∈ K then (t j).re < r ∧ |(t j).im| < A else ‖t j - 1‖ < δ} := by ext t; simp [DD]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  have c1 : Continuous fun t : B → ℂ => (t j).re := Complex.continuous_re.comp (continuous_apply j)
  have c2 : Continuous fun t : B → ℂ => (t j).im := Complex.continuous_im.comp (continuous_apply j)
  by_cases hj : j ∈ K
  · simp only [hj, ite_true]
    exact (isOpen_lt c1 continuous_const).inter (isOpen_lt c2.abs continuous_const)
  · simp only [hj, ite_false]
    exact isOpen_lt (((continuous_apply j).sub continuous_const).norm) continuous_const

theorem Ut_convex : Convex ℝ (Ut K m r A δ) := by
  have : Ut K m r A δ = Set.pi univ fun j => {z : ℂ | if j ∈ K then (z.re < r ∧ |z.im| < A) ∧ m * Real.pi / 2 < z.im ∧ z.im < (m + 2) * Real.pi / 2 else ‖z - 1‖ < δ ∧ 0 < z.im} := by ext t; simp [Ut]
  rw [this]
  refine convex_pi fun j _ => ?_
  by_cases hj : j ∈ K
  · simp only [hj, ite_true]
    have e : {z : ℂ | (z.re < r ∧ |z.im| < A) ∧ m * Real.pi / 2 < z.im ∧ z.im < (m + 2) * Real.pi / 2} = ({z | z.re < r} ∩ ({z | -A < z.im} ∩ {z | z.im < A})) ∩ ({z | m * Real.pi / 2 < z.im} ∩ {z | z.im < (m + 2) * Real.pi / 2}) := by
      ext z; simp [abs_lt]
    rw [e]
    exact ((convex_halfSpace_re_lt r).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  · simp only [hj, ite_false]
    have e : {z : ℂ | ‖z - 1‖ < δ ∧ 0 < z.im} = Metric.ball 1 δ ∩ {z | 0 < z.im} := by ext z; simp [dist_eq_norm]
    rw [e]
    exact (convex_ball _ _).inter (convex_halfSpace_im_gt _)

theorem Ut_DD {t : B → ℂ} (h : t ∈ Ut K m r A δ) : t ∈ DD K r A δ := fun j => by
  have := h j
  by_cases hj : j ∈ K
  · simp only [hj, ite_true] at this ⊢; exact this.1
  · simp only [hj, ite_false] at this ⊢; exact this.1

/-- **THE FIT AT ONE FACE.** `Y` is one flat map near the face (parameters `t`, coordinates `e^(t_k)`, `k ∈ K`, and `t_e`), invariant under the turns; `g₀` is `Y` in the sector `Im t_k ≈ - m π/2`, `g₁` is `Y` in the sector `Im t_k ≈ m π/2`. Then `g₀` and `g₁` fit at the wall. -/
theorem face_fit (hF : FlatSys Fl) (hL : LinSys Fl) (hQ : ActSys Fl roA Q) (ho : Odd m) (hρ : ∀ j, 0 < ρ j) (hδ : 0 < δ) (hA : (m + 3) * Real.pi ≤ A) {d cm : B → B → ℝ} (hc : ∀ e, e ∉ K → ∀ k ∈ K, d k e * ρ k = ep m * cm e k * ρ e)
    {Y : (B → ℂ) → X} (hY : ∀ t ∈ DD K r A δ, Loc Fl (Nn K ρ (Complex.I ^ m)) Y t) (hT : ∀ t ∈ DD K r A δ, ∀ k ∈ K, tu K m d k t ∈ DD K r A δ → Y (tu K m d k t) = Y t)
    {g₀ g₁ : (B → ℂ) → X} (hg₀ : ∀ w ∈ RP B, Fl g₀ w) (hg₁ : ∀ w ∈ RP B, Fl g₁ w)
    (h0 : ∀ t ∈ DD K r A δ, (∀ k ∈ K, |(t k).im + m * Real.pi / 2| < Real.pi / 2) → (∀ e, e ∉ K → 0 < (t e).re) → g₀ (Nn K ρ (Complex.I ^ m) t) = Y t)
    (h1 : ∀ t ∈ DD K r A δ, (∀ k ∈ K, |(t k).im - m * Real.pi / 2| < Real.pi / 2) → (∀ e, e ∉ K → 0 < (t e).re) → g₁ (Nn K ρ (-Complex.I ^ m) t) = Y t) : Fit Q 1 K cm g₀ g₁ := by
  have hp := Real.pi_pos
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmp : 0 ≤ m * Real.pi / 2 := by positivity
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ j, ∑ k ∈ K, |d k j| ≤ D := ⟨∑ j, ∑ k ∈ K, |d k j|, Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _, fun j => Finset.single_le_sum (f := fun j => ∑ k ∈ K, |d k j|) (fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ j)⟩
  obtain ⟨l, hlr, hl⟩ : ∃ l : ℝ, l < r ∧ Real.exp l * D < δ / 4 := by
    refine ⟨min (r - 1) (Real.log (δ / (4 * (D + 1)))), (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have h2 : 0 < δ / (4 * (D + 1)) := by positivity
    have h3 : Real.exp (min (r - 1) (Real.log (δ / (4 * (D + 1))))) ≤ δ / (4 * (D + 1)) := by
      calc _ ≤ Real.exp (Real.log (δ / (4 * (D + 1)))) := Real.exp_le_exp.2 (min_le_right _ _)
        _ = _ := Real.exp_log h2
    calc _ ≤ δ / (4 * (D + 1)) * D := mul_le_mul_of_nonneg_right h3 hD0
      _ < δ / (4 * (D + 1)) * (D + 1) := by nlinarith
      _ = δ / 4 := by field_simp
  have hδn : ‖((1 : ℂ) + (δ / 2 : ℝ) * Complex.I) - 1‖ = δ / 2 := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have key : ∀ t ∈ Ut K m r A δ, Y t = hat Q 1 g₁ (Nn K ρ (-Complex.I ^ m) t) := by
    have hUP : ∀ t ∈ Ut K m r A δ, Nn K ρ (-Complex.I ^ m) t ∈ UP B 1 := fun t ht j => by
      have h2 := ht j
      rw [one_mul, I_exp' ho]
      by_cases hj : j ∈ K
      · simp only [hj, ite_true] at h2
        rw [Nn_im _ hj]
        exact mul_pos (mul_pos (inv_pos.2 (hρ j)) (Real.exp_pos _)) (Real.sin_pos_of_pos_of_lt_pi (by linarith [h2.2.1]) (by linarith [h2.2.2]))
      · simp only [hj, ite_false] at h2
        rw [Nn_im' _ hj]; exact mul_pos (inv_pos.2 (hρ j)) h2.2
    let t₁ : B → ℂ := fun j => if j ∈ K then (l : ℂ) + ((m * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ) * Complex.I else 1 + (δ / 2 : ℝ) * Complex.I
    have i1 : ∀ k ∈ K, t₁ k = (l : ℂ) + ((m * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ) * Complex.I := fun k hk => ite_eq_left hk
    have i2 : ∀ k, k ∉ K → t₁ k = 1 + (δ / 2 : ℝ) * Complex.I := fun k hk => ite_eq_right hk
    have hre : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).re = a := fun a b => by simp
    have him : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).im = b := fun a b => by simp
    have him' : ∀ b : ℝ, ((1 : ℂ) + (b : ℂ) * Complex.I).im = b := fun b => by simp
    have hre' : ∀ b : ℝ, ((1 : ℂ) + (b : ℂ) * Complex.I).re = 1 := fun b => by simp
    have ht₁ : t₁ ∈ Ut K m r A δ := fun j => by
      by_cases hj : j ∈ K
      · simp only [hj, ite_true]
        rw [i1 j hj, hre, him]
        refine ⟨⟨hlr, ?_⟩, by linarith, by linarith⟩
        rw [abs_of_pos (by linarith)]; nlinarith
      · simp only [hj, ite_false]
        rw [i2 j hj, him', hδn]; exact ⟨by linarith, by linarith⟩
    have hn : -Complex.I ^ m ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ Complex.I_ne_zero)
    refine loc_uniq hF Ut_open Ut_convex.isPreconnected (q := Nn K ρ (-Complex.I ^ m)) (fun t _ => (Nn_cont K ρ _).continuousAt) (fun t _ => Nn_op hρ hn t) (fun t ht => ?_)
      (fun t ht => ⟨hat Q 1 g₁, hat_fl hQ (Or.inl rfl) hg₁ (hUP t ht), Eventually.of_forall fun _ => rfl⟩) ht₁ ?_
    · obtain ⟨f, f1, f2⟩ := hY t (Ut_DD ht)
      let ε : B → ℝ := fun j => if j ∈ K then -1 else 1
      have e : ∀ t : B → ℂ, (fun j => (ε j : ℂ) * Nn K ρ (-Complex.I ^ m) t j) = Nn K ρ (Complex.I ^ m) t := fun t => by
        funext j; by_cases hj : j ∈ K
        · simp only [ε, Nn, hj, ite_true]; push_cast; ring
        · simp only [ε, Nn, hj, ite_false]; push_cast; ring
      refine ⟨fun v => f fun j => (ε j : ℂ) * v j, lin_diag hL ε (fun j => by simp only [ε]; split_ifs <;> norm_num) (by rw [e]; exact f1), ?_⟩
      filter_upwards [f2] with t' ht'
      rw [ht', e]
    · have c1 : ∀ᶠ t in 𝓝 t₁, ∀ k, (k ∈ K → |(t k).im - m * Real.pi / 2| < Real.pi / 2) ∧ (k ∉ K → 0 < (t k).re) := by
        refine eventually_all.2 fun k => ?_
        have a1 : ContinuousAt (fun t : B → ℂ => |(t k).im - m * Real.pi / 2|) t₁ := ((Complex.continuous_im.comp (continuous_apply k)).sub continuous_const).abs.continuousAt
        have a2 : ContinuousAt (fun t : B → ℂ => (t k).re) t₁ := (Complex.continuous_re.comp (continuous_apply k)).continuousAt
        by_cases hk : k ∈ K
        · filter_upwards [a1.eventually (gt_mem_nhds (show |(t₁ k).im - m * Real.pi / 2| < Real.pi / 2 by rw [i1 k hk, him, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith))] with t ht
          exact ⟨fun _ => ht, fun h => absurd hk h⟩
        · filter_upwards [a2.eventually (lt_mem_nhds (show 0 < (t₁ k).re by rw [i2 k hk, hre']; exact one_pos))] with t ht
          exact ⟨fun h => absurd h hk, fun _ => ht⟩
      filter_upwards [c1, Ut_open.mem_nhds ht₁] with t a1 a2
      rw [← h1 t (Ut_DD a2) (fun k hk => (a1 k).1 hk) (fun k hk => (a1 k).2 hk)]
      refine (hat_eq hQ (Or.inl rfl) hg₁ ?_ (hUP t a2)).symm
      rw [I_exp' ho]
      refine Nn_RP hρ _ (fun k hk => ?_) fun k hk => (a1 k).2 hk
      have := (a1 k).1 hk
      rwa [sub_eq_add_neg] at this
  let t₀ : B → ℂ := fun j => if j ∈ K then (l : ℂ) + ((-(m * Real.pi / 2) - Real.pi / 4 : ℝ) : ℂ) * Complex.I else 1 + (δ / 2 : ℝ) * Complex.I
  have i1 : ∀ k ∈ K, t₀ k = (l : ℂ) + ((-(m * Real.pi / 2) - Real.pi / 4 : ℝ) : ℂ) * Complex.I := fun k hk => ite_eq_left hk
  have i2 : ∀ k, k ∉ K → t₀ k = 1 + (δ / 2 : ℝ) * Complex.I := fun k hk => ite_eq_right hk
  have r1 : ∀ k ∈ K, (t₀ k).re = l := fun k hk => by rw [i1 k hk]; simp
  have r2 : ∀ k ∈ K, (t₀ k).im = -(m * Real.pi / 2) - Real.pi / 4 := fun k hk => by rw [i1 k hk]; simp
  have r3 : ∀ k, k ∉ K → (t₀ k).re = 1 := fun k hk => by rw [i2 k hk]; simp
  have r4 : ∀ k, k ∉ K → (t₀ k).im = δ / 2 := fun k hk => by rw [i2 k hk]; simp
  have hsm : ∀ S ⊆ K, ∀ j, ‖∑ k ∈ S, Complex.I * d k j * Complex.exp (t₀ k)‖ < δ / 4 := fun S hS j => by
    refine lt_of_le_of_lt ?_ hl
    calc _ ≤ ∑ k ∈ S, ‖Complex.I * d k j * Complex.exp (t₀ k)‖ := norm_sum_le _ _
      _ = ∑ k ∈ S, |d k j| * Real.exp l := Finset.sum_congr rfl fun k hk => by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, r1 k (hS hk)]
      _ ≤ ∑ k ∈ K, |d k j| * Real.exp l := Finset.sum_le_sum_of_subset_of_nonneg hS fun k _ _ => by positivity
      _ = Real.exp l * ∑ k ∈ K, |d k j| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ Real.exp l * D := mul_le_mul_of_nonneg_left (hD j) (Real.exp_pos l).le
  have himp : ∀ z : ℂ, (z + ((m : ℂ) + 1) * Real.pi * Complex.I).im = z.im + (m + 1) * Real.pi ∧ (z + ((m : ℂ) + 1) * Real.pi * Complex.I).re = z.re := fun z => by
    rw [show ((m : ℂ) + 1) * Real.pi * Complex.I = (((m + 1) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have hTS : ∀ S ⊆ K, TS K m d S t₀ ∈ DD K r A δ := fun S hS j => by
    by_cases hj : j ∈ K
    · simp only [hj, ite_true]
      by_cases hjS : j ∈ S
      · have e : TS K m d S t₀ j = t₀ j + ((m : ℂ) + 1) * Real.pi * Complex.I := by simp only [TS, hjS, ite_true]
        rw [e, (himp _).1, (himp _).2, r1 j hj, r2 j hj]
        refine ⟨hlr, ?_⟩
        rw [abs_lt]; constructor <;> nlinarith
      · have e : TS K m d S t₀ j = t₀ j := by simp only [TS, hjS, hj, ite_true, ite_false]
        rw [e, r1 j hj, r2 j hj]
        refine ⟨hlr, ?_⟩
        rw [abs_lt]; constructor <;> nlinarith
    · simp only [hj, ite_false]
      have hjS : j ∉ S := fun h => hj (hS h)
      have e : TS K m d S t₀ j = t₀ j + ∑ k ∈ S, Complex.I * d k j * Complex.exp (t₀ k) := by simp only [TS, hjS, hj, ite_false]
      rw [e, i2 j hj, add_sub_right_comm]
      refine (norm_add_le _ _).trans_lt ?_
      rw [hδn]; linarith [hsm S hS j]
  have ht₀ : t₀ ∈ DD K r A δ := by
    have := hTS ∅ (Finset.empty_subset _)
    have e : TS K m d ∅ t₀ = t₀ := by funext j; simp [TS]
    rwa [e] at this
  have hTU : TS K m d K t₀ ∈ Ut K m r A δ := fun j => by
    have h2 := hTS K subset_rfl j
    by_cases hj : j ∈ K
    · simp only [hj, ite_true] at h2 ⊢
      refine ⟨h2, ?_⟩
      have e : TS K m d K t₀ j = t₀ j + ((m : ℂ) + 1) * Real.pi * Complex.I := by simp only [TS, hj, ite_true]
      rw [e, (himp _).1, r2 j hj]
      constructor <;> nlinarith
    · simp only [hj, ite_false] at h2 ⊢
      refine ⟨h2, ?_⟩
      have e : TS K m d K t₀ j = t₀ j + ∑ k ∈ K, Complex.I * d k j * Complex.exp (t₀ k) := by simp only [TS, hj, ite_false]
      rw [e, Complex.add_im, r4 j hj]
      have h3 := (Complex.abs_im_le_norm _).trans_lt (hsm K subset_rfl j)
      linarith [(abs_lt.1 h3).1]
  have hturn : ∀ t : B → ℂ, (∀ S ⊆ K, TS K m d S t ∈ DD K r A δ) → ∀ S ⊆ K, Y (TS K m d S t) = Y t := fun t ht S => by
    induction S using Finset.induction_on with
    | empty => intro _; congr 1; funext j; simp [TS]
    | insert k S hk ih =>
      intro hS
      have h2 : S ⊆ K := (Finset.subset_insert k S).trans hS
      have h3 : k ∈ K := hS (Finset.mem_insert_self k S)
      rw [TS_ins h2 h3 hk t, hT _ (ht S h2) k h3 (by rw [← TS_ins h2 h3 hk t]; exact ht _ hS), ih h2]
  have hco : ∀ t : B → ℂ, Nn K ρ (-Complex.I ^ m) (TS K m d K t) = flS K cm (Nn K ρ (Complex.I ^ m) t) := fun t => by
    funext j
    by_cases hj : j ∈ K
    · simp only [Nn, TS, flS, hj, ite_true]
      rw [Complex.exp_add, ENDSM.exp_mpi ho]; ring
    · simp only [Nn, TS, flS, hj, ite_false]
      have h5 : ((ρ j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hρ j).ne'
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left hk, I_pow ho]
      have h6 : ((ρ k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hρ k).ne'
      have h7 : (d k j : ℂ) * ρ k = ep m * cm j k * ρ j := by exact_mod_cast hc j hj k hk
      have h8 : (d k j : ℂ) = ep m * cm j k * ρ j * ((ρ k : ℝ) : ℂ)⁻¹ := by rw [← h7, mul_assoc, mul_inv_cancel₀ h6, mul_one]
      rw [h8]
      linear_combination (Complex.I * (ep m : ℂ) * cm j k * ((ρ k : ℝ) : ℂ)⁻¹ * Complex.exp (t k)) * (inv_mul_cancel₀ h5)
  have hO : IsOpen {t : B → ℂ | (∀ S ∈ K.powerset, TS K m d S t ∈ DD K r A δ) ∧ TS K m d K t ∈ Ut K m r A δ ∧ ∀ k, (k ∈ K → |(t k).im + m * Real.pi / 2| < Real.pi / 2) ∧ (k ∉ K → 0 < (t k).re)} := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have a1 : ∀ᶠ t' in 𝓝 t, ∀ S ∈ K.powerset, TS K m d S t' ∈ DD K r A δ := (Finset.eventually_all _).2 fun S hS => (TS_cont K m d S).continuousAt.eventually (DD_open.mem_nhds (ht.1 S hS))
    have a2 : ∀ᶠ t' in 𝓝 t, TS K m d K t' ∈ Ut K m r A δ := (TS_cont K m d K).continuousAt.eventually (Ut_open.mem_nhds ht.2.1)
    have a3 : ∀ᶠ t' in 𝓝 t, ∀ k, (k ∈ K → |(t' k).im + m * Real.pi / 2| < Real.pi / 2) ∧ (k ∉ K → 0 < (t' k).re) := by
      refine eventually_all.2 fun k => ?_
      have b1 : ContinuousAt (fun t : B → ℂ => |(t k).im + m * Real.pi / 2|) t := ((Complex.continuous_im.comp (continuous_apply k)).add continuous_const).abs.continuousAt
      have b2 : ContinuousAt (fun t : B → ℂ => (t k).re) t := (Complex.continuous_re.comp (continuous_apply k)).continuousAt
      by_cases hk : k ∈ K
      · filter_upwards [b1.eventually (gt_mem_nhds ((ht.2.2 k).1 hk))] with t' h; exact ⟨fun _ => h, fun h' => absurd hk h'⟩
      · filter_upwards [b2.eventually (lt_mem_nhds ((ht.2.2 k).2 hk))] with t' h; exact ⟨fun h' => absurd h' hk, fun _ => h⟩
    filter_upwards [a1, a2, a3] with t' b1 b2 b3 using ⟨b1, b2, b3⟩
  have ht₀O : t₀ ∈ {t : B → ℂ | (∀ S ∈ K.powerset, TS K m d S t ∈ DD K r A δ) ∧ TS K m d K t ∈ Ut K m r A δ ∧ ∀ k, (k ∈ K → |(t k).im + m * Real.pi / 2| < Real.pi / 2) ∧ (k ∉ K → 0 < (t k).re)} :=
    ⟨fun S hS => hTS S (Finset.mem_powerset.1 hS), hTU, fun k => ⟨fun hk => by rw [r2 k hk, abs_lt]; constructor <;> linarith, fun hk => by rw [r3 k hk]; exact one_pos⟩⟩
  have hV := Nn_op (K := K) hρ (pow_ne_zero m Complex.I_ne_zero) t₀ _ (hO.mem_nhds ht₀O)
  obtain ⟨V, hV1, hV2, hV3⟩ := mem_nhds_iff.1 hV
  have hC : Convex ℝ (Tb (Pos B) (KS 1 K cm)) := Tb_conv (fun x hx y hy a b ha hb hab j => by
    show 0 < a * x j + b * y j
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy j
    · have := mul_pos ha' (hx j); have := mul_nonneg hb (hy j).le; linarith) (KS_convex 1 K cm)
  refine ident hF hC (fun w hw => hg₀ w hw.1) (fun w hw => hL.flip (f := hat Q 1 g₁) (hat_fl hQ (Or.inl rfl) hg₁ (flS_up hw.2))) hV2 (w₀ := Nn K ρ (Complex.I ^ m) t₀) ⟨?_, ?_⟩ hV3 fun w hw => ?_
  · have := Nn_RP (K := K) (t := t₀) hρ (m * Real.pi / 2) (fun k hk => (ht₀O.2.2 k).1 hk) fun k hk => (ht₀O.2.2 k).2 hk
    rw [← I_exp] at this; exact this
  · refine ⟨fun k hk => ?_, fun e he => ?_⟩
    · show 1 * (Nn K ρ (Complex.I ^ m) t₀ k).im < 0
      rw [one_mul, I_exp, Nn_im _ hk, r2 k hk]
      refine mul_neg_of_pos_of_neg (mul_pos (inv_pos.2 (hρ k)) (Real.exp_pos _)) (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_) <;> linarith
    · show 0 < 1 * ((Nn K ρ (Complex.I ^ m) t₀ e).im + ∑ k ∈ K, cm e k * (Nn K ρ (Complex.I ^ m) t₀ k).im)
      rw [one_mul, ← flS_im K cm _ he, ← hco, Nn_im' _ he]
      have := hTU e
      simp only [he, ite_false] at this
      exact mul_pos (inv_pos.2 (hρ e)) this.2
  · obtain ⟨t, ⟨a1, a2, a3⟩, rfl⟩ := hV1 hw
    have a4 : ∀ S ⊆ K, TS K m d S t ∈ DD K r A δ := fun S hS => a1 S (Finset.mem_powerset.2 hS)
    have a5 : t ∈ DD K r A δ := by
      have := a4 ∅ (Finset.empty_subset _)
      have e : TS K m d ∅ t = t := by funext j; simp [TS]
      rwa [e] at this
    rw [h0 t a5 (fun k hk => (a3 k).1 hk) fun k hk => (a3 k).2 hk, ← hturn t a4 K subset_rfl, key _ a2, hco]

end Core

end BELTM

end Part4

section Part5

open Topology Filter Set

namespace BELTM

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open OBEDGE (tube re2c oCh cCh)

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem TFramem)

open HREALM (EBm IsRealFormm)

open CLORTH (PP)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one Sp)

open CLFLOW (gl)

open RK2M (Sig Sig_open Sig_convex real_Sig)

open JOINM

open ENDSM (Pm AtP shm)

open SLICEM (pf pf_frame)

open BASEM

open CLENDS (JDom Vt Kc mem_Kc)

open RAYM (Flm germ_ex flow_frame flat_sys act_sys)

open RAY (FlatSys ActSys)

open ODDEND (roA RP LinSys)

open NUMM (ep ep_sq I_pow)

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] {q : P → B → ℂ} {x x' : P → Reg cs} {a : P} {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem loc_of_rfr (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) (hx : ContinuousAt x a) (h : RFr (χ := χ) (m := m) R q x a) : Loc (Flm cs χ m R) q (fun a => oc cs (x a)) a := by
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := h
  obtain ⟨Γ, b1, b2⟩ := germ_ex hM hR h1 h3
  have h4 : g (vc cs (x a).1) = q a := h2.self_of_nhds
  rw [h4] at b1 b2
  refine ⟨Γ, b1, ?_⟩
  filter_upwards [h2, hx.eventually (ORTHM.near_right b2 b1.cont).2] with a' c1 c2
  rw [← c1]; exact c2.symm

/-- the multiples `e^(iθ)` -/
noncomputable def rt (Φ : ℂ × ℂ → Reg cs → Reg cs) (θ : ℝ) (e : Reg cs) : Reg cs := Φ (θ • (Complex.I, (0 : ℂ))) e

theorem rot_rfr (hR : IsRealFormm cs χ m R) {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (hm : CLFLOW.Moves cs R Φ fun a => NormedSpace.exp (gl a))
    (hx : ContinuousAt x a) (h : RFr (χ := χ) (m := m) R q x a) {θ : P → ℝ} (hθ : ContinuousAt θ a) :
    ContinuousAt (fun a => rt Φ (θ a) (x a)) a ∧ RFr (χ := χ) (m := m) R (fun a j => Complex.exp ((θ a : ℂ) * Complex.I) * q a j) (fun a => rt Φ (θ a) (x a)) a := by
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := h
  obtain ⟨g', b1, b2, b3⟩ := flow_frame hR hΦ hm (θ a • (Complex.I, (0 : ℂ))) h1 h3
  have c1 : ContinuousAt (fun a => (θ a • (Complex.I, (0 : ℂ)), x a)) a := (hθ.smul continuousAt_const).prodMk hx
  refine ⟨ContinuousAt.comp (g := fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) (f := fun a => (θ a • (Complex.I, (0 : ℂ)), x a)) hΦ.1.continuousAt c1, g', ⟨b1, ?_⟩, b2⟩
  filter_upwards [h2, c1.eventually b3] with a' d1 d2
  funext i
  have d3 := d2 i
  have e : θ a' • (Complex.I, (0 : ℂ)) = ((θ a' : ℂ) * Complex.I, (0 : ℂ)) := by ext <;> simp
  show g' (vc cs (Φ (θ a' • (Complex.I, (0 : ℂ))) (x a')).1) i = _
  rw [d3, d1, e, CLFLOW.exp_scal]

/-- the rotation on `V_ℂ^reg / W` -/
theorem rot_act (hR : IsRealFormm cs χ m R) {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (hm : CLFLOW.Moves cs R Φ fun a => NormedSpace.exp (gl a)) :
    ∃ Q : ℝ → Orb cs → Orb cs, (∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) ∧ ActSys (Flm cs χ m R) roA Q :=
  act_sys hR hΦ hm (Complex.I, 0) (A := roA) (fun t w i => by
    have h1 : t • (Complex.I, (0 : ℂ)) = ((t : ℂ) * Complex.I, (0 : ℂ)) := by ext <;> simp
    rw [h1, CLFLOW.exp_scal]; rfl) (by unfold roA; fun_prop)

theorem rt_add {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (s t : ℝ) (e : Reg cs) : rt Φ (s + t) e = rt Φ s (rt Φ t e) := hΦ.2.2.1 s t _ e

theorem rt_zero {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (e : Reg cs) : rt Φ 0 e = e := by
  unfold rt; rw [zero_smul]; exact hΦ.2.1 e

theorem lo_cw {S : Set P} (h : LO cs χ m (fun a j => cw χ m j * q a j) S x) : LO cs χ m q S x := by
  have h1 := lo_diag h (d := fun j => (cw χ m j)⁻¹) fun j => inv_ne_zero (cw_ne j)
  have e : (fun a j => (cw χ m j)⁻¹ * (cw χ m j * q a j)) = q := by funext a j; exact inv_mul_cancel_left₀ (cw_ne j) _
  rwa [e] at h1

end Gen

section Tub

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

/-- the base lift and its tubes (the conclusion of `BASEM.base_odd`) -/
structure Bs (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : B → (B → ℂ) → ℂ) (x : (B → ℝ) × ℂ → Reg cs) (F : ℕ → (B → ℂ) → Reg cs) : Prop where
  lo : LO cs χ m (Pm χ) (Po B ×ˢ Sig m) x
  at' : ∀ v ∈ Po B, ∀ s : ℝ, AtP cs χ p v s (x (v, (s : ℂ)))
  hF : ∀ k ≤ m, LO cs χ m (fun w => w) (Uk χ m k) (F k)
  Fx : ∀ k ≤ m, ∀ v ∈ Po B, ∀ s : ℂ, |(s - sg m k).im| < Real.pi / 2 → F k (Pm χ (v, s)) = x (v, s)

theorem bs_ex (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (ho : Odd m) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) : ∃ x F, Bs cs χ m p x F := by
  obtain ⟨x, a1, a2, -, a4⟩ := base_odd cs hM h2 χ ho hω hp
  haveI : Nonempty (Reg cs) := ⟨x (one B, 0)⟩
  choose! F b1 b2 b3 using a4
  exact ⟨x, F, a1, a2, b1, b2⟩

theorem sg_of (k : ℕ) : sg m k = (((sg m k).im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [sg_re]

theorem x_rfr {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} (C : Cm cs χ m ω p R ψ Φ) (H : Bs cs χ m p x F) : ∀ a ∈ Po B ×ˢ Sig m, RFr (χ := χ) (m := m) R (Qr χ m) x a := by
  have h1 : one B ∈ Po B := fun j => one_pos
  have l : LO cs χ m (Qr χ m) (Po B ×ˢ Sig m) x := by
    have := lo_diag H.lo (d := cw χ m) cw_ne
    have e : (fun a j => cw χ m j * Pm χ a j) = Qr χ m := (funext Qr_cw).symm
    rwa [e] at this
  have m0 : (one B, ((0 : ℝ) : ℂ)) ∈ Po B ×ˢ Sig m := ⟨h1, real_Sig m 0⟩
  refine real_prop C.hM C.hR (Po_open.prod (Sig_open m)) (Po_convex.prod (Sig_convex m)).isPreconnected (fun a _ => sp_R a) l m0 ?_
  exact fr_real C (end_fr C (Po_open.prod (Sig_open m)) H.lo m0 ((Po_open.eventually_mem h1).mono fun v hv => H.at' v hv 0)) (atp_tube C (H.at' _ h1 0))

theorem F_rfr {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} (C : Cm cs χ m ω p R ψ Φ) (H : Bs cs χ m p x F) {k : ℕ} (hk : k ≤ m) : ∀ w ∈ Uk χ m k, RFr (χ := χ) (m := m) R (fun w j => dk χ m k j * w j) (F k) w := by
  have h1 : one B ∈ Po B := fun j => one_pos
  have m0 : ((one B, sg m k) : (B → ℝ) × ℂ) ∈ Po B ×ˢ Sig m := ⟨h1, sg_mem hk (by rw [sub_self, Complex.zero_im, abs_zero]; positivity)⟩
  have hdk : ∀ j, dk χ m k j * Pm χ (one B, sg m k) j = 1 := fun j => by
    unfold dk Pm one; split_ifs
    · simp
    · rw [Complex.ofReal_one, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have m1 : Pm χ (one B, sg m k) ∈ Uk χ m k := fun j => by rw [hdk]; simp
  have hl := lo_diag (H.hF k hk) (d := dk χ m k) (dk_ne k)
  have hsp : ∀ w : B → ℂ, Sp (fun (w : B → ℂ) (j : B) => dk χ m k j * w j) w := fun w => CLBASE.sp_of_lines fun j => ⟨dk χ m k j, fun t => w + (t : ℂ) • (Pi.single j 1 : B → ℂ), dk_ne k j, by fun_prop, by simp, fun t => by
    funext i
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]⟩
  refine real_prop C.hM C.hR (Uk_open k) (Uk_convex k).isPreconnected (fun w _ => hsp w) hl m1 ?_
  obtain ⟨g, g1, g2⟩ := (H.hF k hk).2 _ m1
  obtain ⟨g', ⟨c1, c2⟩, c3⟩ := x_rfr C H _ m0
  have cx := H.lo.at (Po_open.prod (Sig_open m)) m0
  have e0 : F k (Pm χ (one B, sg m k)) = x (one B, sg m k) := H.Fx k hk _ h1 _ (by rw [sub_self, Complex.zero_im, abs_zero]; positivity)
  have hev : ∀ᶠ a : (B → ℝ) × ℂ in 𝓝 (one B, sg m k), F k (Pm χ a) = x a := by
    have a1 : ContinuousAt (fun a : (B → ℝ) × ℂ => |(a.2 - sg m k).im|) (one B, sg m k) := by fun_prop
    filter_upwards [(Po_open.prod (Sig_open m)).mem_nhds m0, a1.eventually (gt_mem_nhds (show |(((one B, sg m k) : (B → ℝ) × ℂ).2 - sg m k).im| < Real.pi / 2 by rw [sub_self, Complex.zero_im, abs_zero]; positivity))] with a b1 b2
    exact H.Fx k hk _ b1.1 _ b2
  have f1 : Fr1 cs χ m (Pm χ) x g (one B, sg m k) := ⟨by rw [← e0]; exact g1, by
    filter_upwards [hev, (Pm_cont (χ := χ)).continuousAt.eventually g2] with a b1 b2
    rw [← b1]; exact b2⟩
  have f2 := fr_diag f1 (d := cw χ m) cw_ne
  have f3 : Fr1 cs χ m (Qr χ m) x (fun z j => cw χ m j * g z j) (one B, sg m k) := ⟨f2.1, f2.2.mono fun a h => h.trans (Qr_cw a).symm⟩
  have f4 := fr_uniq C.hM cx (sp_R _) ⟨c1, c2⟩ f3
  have f5 : ∀ i, (fun z => cw χ m i * g z i) ∈ R (x (one B, sg m k)) := fun i => r_congr C.hR (c3 i) (f4.mono fun z hz => congrFun hz i)
  refine ⟨fun z j => dk χ m k j * g z j, fr_diag ⟨g1, g2⟩ (dk_ne k), fun i => ?_⟩
  rw [e0]
  by_cases hi : χ.colour i = true
  · have h := f5 i
    have e : dk χ m k i = cw χ m i := by unfold dk cw; rw [ite_eq_left hi, ite_eq_left hi]
    simp only [e]; exact h
  · have h := r_smul C.hR (f5 i) ((-1) ^ k)
    have e : dk χ m k i = (((-1 : ℝ) ^ k : ℝ) : ℂ) * cw χ m i := by
      unfold dk cw; rw [ite_eq_right hi, ite_eq_right hi, ← lm_sg]
      unfold lm
      have h4 : (((-1 : ℝ) ^ k : ℝ) : ℂ) * (((-1 : ℝ) ^ k : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← pow_add, ← two_mul, pow_mul]; simp
      rw [← lm_sg (m := m)] at h4
      unfold lm at h4
      rw [Complex.exp_neg]
      field_simp
      linear_combination -h4
    simp only [e, mul_assoc]; exact h

/-- the real tube of the facet number `k` with the scaling `ρ` -/
noncomputable def ff (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (F : ℕ → (B → ℂ) → Reg cs) (ρ : B → ℝ) (k : ℕ) (w : B → ℂ) : Orb cs := oc cs (F k fun j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * w j))

theorem ff_fl {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} (C : Cm cs χ m ω p R ψ Φ) (H : Bs cs χ m p x F) {ρ : B → ℝ} (hρ : ∀ j, 0 < ρ j) {k : ℕ} (hk : k ≤ m) : ∀ w ∈ RP B, Flm cs χ m R (ff cs χ m F ρ k) w := fun w hw => by
  let A : (B → ℂ) → B → ℂ := fun w j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * w j)
  have hA : Continuous A := by unfold A; fun_prop
  have h1 : A w ∈ Uk χ m k := fun j => by
    show 0 < (dk χ m k j * ((dk χ m k j)⁻¹ * ((ρ j : ℂ) * w j))).re
    rw [mul_inv_cancel_left₀ (dk_ne k j), Complex.re_ofReal_mul]; exact mul_pos (hρ j) (hw j)
  have h2 := RFr.diag C.hR (RFr.comp (f := A) (F_rfr C H hk _ h1) hA.continuousAt) (d := fun j => (ρ j)⁻¹) fun j => inv_ne_zero (hρ j).ne'
  have e : (fun (a : B → ℂ) (j : B) => (((ρ j)⁻¹ : ℝ) : ℂ) * ((fun (w : B → ℂ) (j : B) => dk χ m k j * w j) ∘ A) a j) = fun w => w := by
    funext a j
    have h5 : ((ρ j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hρ j).ne'
    show (((ρ j)⁻¹ : ℝ) : ℂ) * (dk χ m k j * ((dk χ m k j)⁻¹ * ((ρ j : ℂ) * a j))) = a j
    rw [mul_inv_cancel_left₀ (dk_ne k j), Complex.ofReal_inv, inv_mul_cancel_left₀ h5]
  rw [e] at h2
  obtain ⟨f, f1, f2⟩ := loc_of_rfr C.hM C.hR (ContinuousAt.comp (g := F k) (f := A) ((H.hF k hk).at (Uk_open k) h1) hA.continuousAt) h2
  exact f1.congr (f2.mono fun w h => h.symm)

end Tub

end BELTM

end Part5

section Part6

open Topology Filter Set

namespace BELTM

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open OBEDGE (tube re2c oCh cCh)

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem TFramem)

open HREALM (EBm IsRealFormm)

open CLORTH (PP)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one Sp)

open CLFLOW (gl)

open RK2M (Sig Sig_open Sig_convex real_Sig)

open JOINM

open ENDSM (Pm AtP shm TDo half_o nf_ex joint_t)

open SLICEM (pf pf_frame)

open BASEM

open CLENDS (JDom Vt Kc mem_Kc isOpen_JD)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys)

open ODDEND (roA RP LinSys Fit lin_sys)

open NUMM (ep ep_sq I_pow)

section Cmp

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

theorem jd_dd (χ : Bicolouring cs) (c : Bool) (r A δ : ℝ) : JDom χ c (fun _ => 1) r A δ = DD (Kc χ c) r A δ := by
  ext t; simp only [JDom, DD, mem_setOf_eq, mem_Kc, Complex.ofReal_one]

theorem DD_convex {K : Finset B} {r A δ : ℝ} : Convex ℝ (DD K r A δ) := by
  have : DD K r A δ = Set.pi univ fun j => {z : ℂ | if j ∈ K then z.re < r ∧ |z.im| < A else ‖z - 1‖ < δ} := by ext t; simp [DD]
  rw [this]
  refine convex_pi fun j _ => ?_
  by_cases hj : j ∈ K
  · simp only [hj, ite_true]
    have e : {z : ℂ | z.re < r ∧ |z.im| < A} = {z | z.re < r} ∩ ({z | -A < z.im} ∩ {z | z.im < A}) := by ext z; simp [abs_lt]
    rw [e]
    exact (convex_halfSpace_re_lt r).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  · simp only [hj, ite_false]
    have e : {z : ℂ | ‖z - 1‖ < δ} = Metric.ball 1 δ := by ext z; simp [dist_eq_norm]
    rw [e]; exact convex_ball _ _

/-- the data of the joint lift at the face of the colour `c` -/
structure Jt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : B → (B → ℂ) → ℂ) (c : Bool) (r A δ : ℝ) (Y : (B → ℂ) → Reg cs) : Prop where
  hδ : 0 < δ
  hA : 0 < A
  lo : LO cs χ m (Vt χ c) (DD (Kc χ c) r A δ) Y
  re : ∀ t ∈ DD (Kc χ c) r A δ, (∀ j, (t j).im = 0) → (∃ x ∈ oCh M, vc cs (Y t).1 = re2c x) ∧ ∀ᶠ t' in 𝓝 t, ∀ j, p j (vc cs (Y t').1) = Vt χ c t' j

theorem Vt_cont (c : Bool) : Continuous (Vt χ c) := by
  refine continuous_pi fun j => ?_
  unfold Vt; split_ifs <;> fun_prop

/-- the parameter of the point `(v, iθ)` of the strip -/
noncomputable def ta (χ : Bicolouring cs) (c : Bool) (s : ℝ) (a : (B → ℝ) × ℝ) : B → ℂ := fun j => if χ.colour j = c then (Real.log (a.1 j) : ℂ) + ((s * a.2 : ℝ) : ℂ) * Complex.I else (a.1 j : ℂ)

/-- the two colours: `c` white, no rotation; `c` black, rotation by `θ` -/
def Cs (c : Bool) (r₀ s : ℝ) : Prop := c = false ∧ r₀ = 0 ∧ s = 1 ∨ c = true ∧ r₀ = 1 ∧ s = -1

theorem ta_val {c : Bool} {r₀ s : ℝ} (h : Cs c r₀ s) {a : (B → ℝ) × ℝ} (ha : a.1 ∈ Po B) (j : B) : Complex.exp (((r₀ * a.2 : ℝ) : ℂ) * Complex.I) * Vt χ c (ta χ c s a) j = Pm χ (a.1, (a.2 : ℂ) * Complex.I) j := by
  have h1 : Complex.exp (Real.log (a.1 j) : ℂ) = a.1 j := by rw [← Complex.ofReal_exp, Real.exp_log (ha j)]
  unfold Vt ta Pm
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · by_cases hj : χ.colour j = true
    · simp [hj]
    · have hj' : χ.colour j = false := by simpa using hj
      simp only [hj', ite_true, Bool.false_eq_true, ite_false, Complex.exp_add, h1]
      push_cast; simp; ring
  · by_cases hj : χ.colour j = true
    · simp only [hj, ite_true, Complex.exp_add, h1]
      rw [mul_left_comm, ← Complex.exp_add]; push_cast; simp
    · simp [hj]

theorem ta_cont {c : Bool} {s : ℝ} {a : (B → ℝ) × ℝ} (ha : a.1 ∈ Po B) : ContinuousAt (ta χ c s) a := by
  refine continuousAt_pi.2 fun j => ?_
  have h0 : ContinuousAt (fun q : (B → ℝ) × ℝ => q.1 j) a := ((continuous_apply j).comp continuous_fst).continuousAt
  unfold ta
  by_cases hj : χ.colour j = c
  · simp only [hj, ite_true]
    exact (Complex.continuous_ofReal.continuousAt.comp (h0.log (ha j).ne')).add ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul continuousAt_snd)).mul continuousAt_const)
  · simp only [hj, ite_false]; exact Complex.continuous_ofReal.continuousAt.comp h0

/-- the strip near the face -/
def Stp (χ : Bicolouring cs) (c : Bool) (r δ A : ℝ) : Set ((B → ℝ) × ℝ) := {v | ∀ j, 0 < v j ∧ if χ.colour j = c then v j < Real.exp r else |v j - 1| < δ} ×ˢ {θ | |θ| < A}

theorem Stp_open {c : Bool} {r δ A : ℝ} : IsOpen (Stp χ c r δ A) := by
  refine IsOpen.prod ?_ (isOpen_lt continuous_abs continuous_const)
  have : {v : B → ℝ | ∀ j, 0 < v j ∧ if χ.colour j = c then v j < Real.exp r else |v j - 1| < δ} = ⋂ j, {v : B → ℝ | 0 < v j ∧ if χ.colour j = c then v j < Real.exp r else |v j - 1| < δ} := by ext t; simp
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  show IsOpen ({v : B → ℝ | 0 < v j} ∩ {v : B → ℝ | if χ.colour j = c then v j < Real.exp r else |v j - 1| < δ})
  refine (isOpen_lt continuous_const (continuous_apply j)).inter ?_
  by_cases hj : χ.colour j = c
  · simp only [hj, ite_true]; exact isOpen_lt (continuous_apply j) continuous_const
  · simp only [hj, ite_false]; exact isOpen_lt ((continuous_apply j).sub continuous_const).abs continuous_const

theorem Stp_convex {c : Bool} {r δ A : ℝ} : Convex ℝ (Stp χ c r δ A) := by
  refine Convex.prod ?_ ?_
  · have : {v : B → ℝ | ∀ j, 0 < v j ∧ if χ.colour j = c then v j < Real.exp r else |v j - 1| < δ} = Set.pi univ fun j => {z : ℝ | 0 < z ∧ if χ.colour j = c then z < Real.exp r else |z - 1| < δ} := by ext t; simp
    rw [this]
    refine convex_pi fun j _ => ?_
    by_cases hj : χ.colour j = c
    · simp only [hj, ite_true]; exact (convex_Ioi 0).inter (convex_Iio _)
    · simp only [hj, ite_false]
      have e : {z : ℝ | 0 < z ∧ |z - 1| < δ} = Ioi 0 ∩ Metric.ball 1 δ := by ext z; simp [Real.dist_eq]
      rw [e]; exact (convex_Ioi 0).inter (convex_ball _ _)
  · have e : {θ : ℝ | |θ| < A} = Metric.ball 0 A := by ext z; simp
    rw [e]; exact convex_ball _ _

/-- a base point of the strip -/
noncomputable def bp (χ : Bicolouring cs) (c : Bool) (r : ℝ) : B → ℝ := fun j => if χ.colour j = c then Real.exp (r - 1) else 1

theorem bp_mem {c : Bool} {r δ A θ : ℝ} (hδ : 0 < δ) (hθ : |θ| < A) : (bp χ c r, θ) ∈ Stp χ c r δ A := ⟨fun j => by
  show 0 < bp χ c r j ∧ if χ.colour j = c then bp χ c r j < Real.exp r else |bp χ c r j - 1| < δ
  unfold bp
  by_cases hj : χ.colour j = c
  · simp only [hj, ite_true]; exact ⟨Real.exp_pos _, Real.exp_lt_exp.2 (by linarith)⟩
  · simp only [hj, ite_false, sub_self, abs_zero]; exact ⟨one_pos, hδ⟩, hθ⟩

theorem ta_mem {c : Bool} {r δ A : ℝ} {s : ℝ} (hs : |s| = 1) {a : (B → ℝ) × ℝ} (ha : a ∈ Stp χ c r δ A) : ta χ c s a ∈ DD (Kc χ c) r A δ := fun j => by
  have h1 := ha.1 j
  unfold ta
  by_cases hj : χ.colour j = c
  · simp only [mem_Kc, hj, ite_true] at h1 ⊢
    constructor
    · have := Real.log_lt_log h1.1 h1.2
      rw [Real.log_exp] at this; simpa using this
    · have h2 : ((Real.log (a.1 j) : ℂ) + ((s * a.2 : ℝ) : ℂ) * Complex.I).im = s * a.2 := by simp
      rw [h2, abs_mul, hs, one_mul]; exact ha.2
  · simp only [mem_Kc, hj, ite_false] at h1 ⊢
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]; exact h1.2

theorem Cs.abs {c : Bool} {r₀ s : ℝ} (h : Cs c r₀ s) : |s| = 1 := by rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp

theorem Vt_sp (c : Bool) (t : B → ℂ) : Sp (fun t j => cw χ m j * Vt χ c t j) t := by
  intro T hT
  have h1 : ∀ᶠ v in 𝓝 (Nn (Kc χ c) (fun _ => 1) 1 t), T (fun j => cw χ m j * v j) = fun j => cw χ m j * v j := by
    have e : ∀ t : B → ℂ, Nn (Kc χ c) (fun _ => (1 : ℝ)) 1 t = Vt χ c t := fun t => by funext j; simp [Nn, Vt, mem_Kc]
    have h2 := Nn_op (K := Kc χ c) (ρ := fun _ => 1) (fun _ => one_pos) (one_ne_zero : (1 : ℂ) ≠ 0) t _ hT
    filter_upwards [h2] with v hv
    obtain ⟨t', ht', rfl⟩ := hv
    rw [e]; exact ht'
  have hsp : Sp (fun (w : B → ℂ) (j : B) => cw χ m j * w j) (Nn (Kc χ c) (fun _ => 1) 1 t) := CLBASE.sp_of_lines fun j => ⟨cw χ m j, fun s => Nn (Kc χ c) (fun _ => 1) 1 t + (s : ℂ) • (Pi.single j 1 : B → ℂ), cw_ne j, by fun_prop, by simp, fun s => by
    funext i
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]⟩
  exact hsp T h1

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {c : Bool} {r A δ r₀ s : ℝ} {Y : (B → ℂ) → Reg cs}

/-- the joint lift has real frames -/
theorem Y_rfr (C : Cm cs χ m ω p R ψ Φ) (J : Jt cs χ m p c r A δ Y) : ∀ t ∈ DD (Kc χ c) r A δ, RFr (χ := χ) (m := m) R (fun t j => cw χ m j * Vt χ c t j) Y t := by
  have h1 := bp_mem (χ := χ) (c := c) (r := r) (θ := 0) J.hδ (by rw [abs_zero]; exact J.hA)
  have h2 := ta_mem (s := 1) (by simp) h1
  have h3 : ∀ j, (ta χ c 1 (bp χ c r, 0) j).im = 0 := fun j => by unfold ta; split_ifs <;> simp
  obtain ⟨⟨y, hy, hy'⟩, h4⟩ := J.re _ h2 h3
  have ht : vc cs (Y (ta χ c 1 (bp χ c r, 0))).1 ∈ tube M := by rw [hy']; exact OBEDGE.re2c_tube.2 hy
  refine real_prop C.hM C.hR DD_open DD_convex.isPreconnected (fun t _ => Vt_sp c t) (lo_diag J.lo (d := cw χ m) cw_ne) h2 ?_
  exact ⟨_, fr_diag (d := cw χ m) ⟨pf_frame C.ho.pos C.hM C.hω C.hp ht, h4.mono fun t' h => funext h⟩ cw_ne, fun i => C.hQ _ ht i⟩

theorem Stp_po {a : (B → ℝ) × ℝ} (ha : a ∈ Stp χ c r δ A) : a.1 ∈ Po B := fun j => (ha.1 j).1

theorem Stp_sig {a : (B → ℝ) × ℝ} (ha : a ∈ Stp χ c r δ (Am m)) : (a.1, (a.2 : ℂ) * Complex.I) ∈ Po B ×ˢ Sig m := ⟨Stp_po ha, by
  have h : |a.2| < Am m := ha.2
  show |((a.2 : ℂ) * Complex.I).im| < (m + 1) * Real.pi / 2
  have e : ((a.2 : ℂ) * Complex.I).im = a.2 := by simp
  rw [e]; exact h⟩

theorem strip1 (C : Cm cs χ m ω p R ψ Φ) (H : Bs cs χ m p x F) (r δ : ℝ) (c : Bool) : LO cs χ m (fun a : (B → ℝ) × ℝ => Qr χ m (a.1, (a.2 : ℂ) * Complex.I)) (Stp χ c r δ (Am m)) fun a => x (a.1, (a.2 : ℂ) * Complex.I) := by
  have hf : Continuous fun a : (B → ℝ) × ℝ => (a.1, (a.2 : ℂ) * Complex.I) := by fun_prop
  refine lo_of_rfr (R := R) fun a ha => ?_
  have h1 := x_rfr C H _ (Stp_sig ha)
  have h2 := H.lo.at (Po_open.prod (Sig_open m)) (Stp_sig ha)
  exact ⟨ContinuousAt.comp (g := x) (f := fun a : (B → ℝ) × ℝ => (a.1, (a.2 : ℂ) * Complex.I)) h2 hf.continuousAt, RFr.comp (f := fun a : (B → ℝ) × ℝ => (a.1, (a.2 : ℂ) * Complex.I)) h1 hf.continuousAt⟩

theorem strip2 (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (J : Jt cs χ m p c r A δ Y) (hA : Am m ≤ A) (hc : Cs c r₀ s) :
    LO cs χ m (fun a : (B → ℝ) × ℝ => Qr χ m (a.1, (a.2 : ℂ) * Complex.I)) (Stp χ c r δ (Am m)) fun a => rt Φ (r₀ * a.2) (Y (ta χ c s a)) := by
  refine lo_of_rfr (R := R) fun a ha => ?_
  have ht := ta_mem (δ := δ) (r := r) (A := A) (χ := χ) (c := c) hc.abs ⟨ha.1, lt_of_lt_of_le ha.2 hA⟩
  have hct := ta_cont (χ := χ) (c := c) (s := s) (Stp_po ha)
  have h1 := RFr.comp (f := ta χ c s) (Y_rfr C J _ ht) hct
  have h2 : ContinuousAt (Y ∘ ta χ c s) a := ContinuousAt.comp (g := Y) (f := ta χ c s) (J.lo.at DD_open ht) hct
  obtain ⟨b1, b2⟩ := rot_rfr C.hR hΦ C.hm (θ := fun a : (B → ℝ) × ℝ => r₀ * a.2) h2 h1 (by fun_prop)
  refine ⟨b1, b2.congr ((Stp_open.eventually_mem ha).mono fun a' ha' => ?_)⟩
  funext j
  rw [Qr_cw]
  show _ * (cw χ m j * Vt χ c (ta χ c s a') j) = cw χ m j * Pm χ (a'.1, (a'.2 : ℂ) * Complex.I) j
  rw [← ta_val hc (Stp_po ha') j]; ring

theorem strip0 (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (J : Jt cs χ m p c r A δ Y) (hA : Am m ≤ A) (hc : Cs c r₀ s) {v : B → ℝ} (hv : ((v, 0) : (B → ℝ) × ℝ) ∈ Stp χ c r δ (Am m)) :
    x (v, ((0 : ℝ) : ℂ) * Complex.I) = rt Φ (r₀ * 0) (Y (ta χ c s (v, 0))) := by
  have hvP : v ∈ Po B := Stp_po hv
  rw [mul_zero, rt_zero hΦ, Complex.ofReal_zero, zero_mul]
  have h5 := H.at' v hvP 0
  rw [Complex.ofReal_zero] at h5
  refine atp_uniq C h5 ?_
  have h3 : ∀ j, (ta χ c s (v, 0) j).im = 0 := fun j => by unfold ta; split_ifs <;> simp
  obtain ⟨⟨y, hy, hy'⟩, h4⟩ := J.re _ (ta_mem hc.abs ⟨hv.1, lt_of_lt_of_le hv.2 hA⟩) h3
  refine ⟨y, hy, hy', fun j => ?_⟩
  have h7 := h4.self_of_nhds j
  rw [hy', ORTHM.edge_real cs C.ho.pos C.hM C.hω C.hp (fun j => (hy j).le) j] at h7
  have h8 := ta_val (χ := χ) hc (a := (v, 0)) hvP j
  rw [← h7] at h8
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h8
  apply Complex.ofReal_injective
  rw [h8]; unfold Pm; split_ifs <;> simp

theorem stp_sp (a : (B → ℝ) × ℝ) : Sp (fun a : (B → ℝ) × ℝ => Qr χ m (a.1, (a.2 : ℂ) * Complex.I)) a := by
  have h : Sp (fun v : B → ℝ => Qr χ m (v, (a.2 : ℂ) * Complex.I)) a.1 := sp_Rv a.1 ((a.2 : ℂ) * Complex.I)
  intro T hT
  have hf : ContinuousAt (fun v : B → ℝ => ((v, a.2) : (B → ℝ) × ℝ)) a.1 := by fun_prop
  exact h T (hf.eventually hT)

theorem strip_sh (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (J : Jt cs χ m p c r A δ Y) (hA : Am m ≤ A) (hc : Cs c r₀ s) :
    Sh cs χ m (fun a : (B → ℝ) × ℝ => Qr χ m (a.1, (a.2 : ℂ) * Complex.I)) (fun a => x (a.1, (a.2 : ℂ) * Complex.I)) (fun a => rt Φ (r₀ * a.2) (Y (ta χ c s a))) (bp χ c r, 0) := by
  have m0 : ((bp χ c r, 0) : (B → ℝ) × ℝ) ∈ Stp χ c r δ (Am m) := bp_mem J.hδ (by rw [abs_zero]; exact Am_pos)
  have hfc : Continuous fun v : B → ℝ => ((v, 0) : (B → ℝ) × ℝ) := by fun_prop
  obtain ⟨g, hg⟩ := (strip1 C H r δ c).2 _ m0
  obtain ⟨g', hg'⟩ := (strip2 C hΦ J hA hc).2 _ m0
  have h1 := (strip1 C H r δ c).at Stp_open m0
  have h2 := (strip2 C hΦ J hA hc).at Stp_open m0
  have hev : ∀ᶠ v in 𝓝 (bp χ c r), ((v, 0) : (B → ℝ) × ℝ) ∈ Stp χ c r δ (Am m) := hfc.continuousAt.eventually (Stp_open.mem_nhds m0)
  refine sh_sub (f := fun v : B → ℝ => ((v, 0) : (B → ℝ) × ℝ)) (z := bp χ c r) C.hM hfc.continuousAt h1 h2 ?_ hg hg' ?_
  · exact sp_Rv (bp χ c r) (((0 : ℝ) : ℂ) * Complex.I)
  · filter_upwards [hev] with v hv
    exact strip0 C hΦ H J hA hc hv

/-- **the strip**: the base lift at `(v, iθ)` is the joint lift, rotated by `r₀ θ` -/
theorem strip (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (J : Jt cs χ m p c r A δ Y) (hA : Am m ≤ A) (hc : Cs c r₀ s) : ∀ a ∈ Stp χ c r δ (Am m), x (a.1, (a.2 : ℂ) * Complex.I) = rt Φ (r₀ * a.2) (Y (ta χ c s a)) := by
  have m0 : ((bp χ c r, 0) : (B → ℝ) × ℝ) ∈ Stp χ c r δ (Am m) := bp_mem J.hδ (by rw [abs_zero]; exact Am_pos)
  exact LO.uniq (q := fun a : (B → ℝ) × ℝ => Qr χ m (a.1, (a.2 : ℂ) * Complex.I)) (x := fun a => x (a.1, (a.2 : ℂ) * Complex.I)) (x' := fun a => rt Φ (r₀ * a.2) (Y (ta χ c s a))) C.hM Stp_open Stp_convex.isPreconnected (fun a _ => stp_sp a) (strip1 C H r δ c) (strip2 C hΦ J hA hc) m0 (strip_sh C hΦ H J hA hc)

/-- **the tube of the end number `k`** is the joint lift, rotated, in the sector `Im t_j ≈ s Im σ_k` -/
theorem cmp (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (J : Jt cs χ m p c r A δ Y) (hA : Am m ≤ A) (hc : Cs c r₀ s) {k : ℕ} (hk : k ≤ m) {φ : ℝ} (hφ : φ = (sg m k).im) :
    ∀ t ∈ DD (Kc χ c) r A δ, (∀ j ∈ Kc χ c, |(t j).im - s * φ| < Real.pi / 2) → (∀ e, e ∉ Kc χ c → 0 < (t e).re) → F k (fun j => Complex.exp (((r₀ * φ : ℝ) : ℂ) * Complex.I) * Vt χ c t j) = rt Φ (r₀ * φ) (Y t) := by
  have hp0 := Real.pi_pos
  have hsgk : sg m k = (φ : ℂ) * Complex.I := by rw [hφ]; exact sg_of k
  let S : Set (B → ℂ) := DD (Kc χ c) r A δ ∩ {t | ∀ j, if j ∈ Kc χ c then |(t j).im - s * φ| < Real.pi / 2 else 0 < (t j).re}
  have hS2 : IsOpen {t : B → ℂ | ∀ j, if j ∈ Kc χ c then |(t j).im - s * φ| < Real.pi / 2 else 0 < (t j).re} := by
    have : {t : B → ℂ | ∀ j, if j ∈ Kc χ c then |(t j).im - s * φ| < Real.pi / 2 else 0 < (t j).re} = ⋂ j, {t : B → ℂ | if j ∈ Kc χ c then |(t j).im - s * φ| < Real.pi / 2 else 0 < (t j).re} := by ext t; simp
    rw [this]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases hj : j ∈ Kc χ c
    · simp only [hj, ite_true]; exact isOpen_lt (by fun_prop) continuous_const
    · simp only [hj, ite_false]; exact isOpen_lt continuous_const (by fun_prop)
  have hS3 : Convex ℝ {t : B → ℂ | ∀ j, if j ∈ Kc χ c then |(t j).im - s * φ| < Real.pi / 2 else 0 < (t j).re} := by
    have : {t : B → ℂ | ∀ j, if j ∈ Kc χ c then |(t j).im - s * φ| < Real.pi / 2 else 0 < (t j).re} = Set.pi univ fun j => {z : ℂ | if j ∈ Kc χ c then |z.im - s * φ| < Real.pi / 2 else 0 < z.re} := by ext t; simp
    rw [this]
    refine convex_pi fun j _ => ?_
    by_cases hj : j ∈ Kc χ c
    · simp only [hj, ite_true]
      have e : {z : ℂ | |z.im - s * φ| < Real.pi / 2} = {z | s * φ - Real.pi / 2 < z.im} ∩ {z | z.im < s * φ + Real.pi / 2} := by
        ext z; simp only [abs_lt, mem_setOf_eq, mem_inter_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [e]; exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
    · simp only [hj, ite_false]; exact convex_halfSpace_re_gt 0
  have hSo : IsOpen S := DD_open.inter hS2
  have hSc : Convex ℝ S := DD_convex.inter hS3
  let u : (B → ℂ) → B → ℂ := fun t j => Complex.exp (((r₀ * φ : ℝ) : ℂ) * Complex.I) * Vt χ c t j
  have hu : Continuous u := by
    refine continuous_pi fun j => ?_
    exact continuous_const.mul ((continuous_apply j).comp (Vt_cont c))
  have hrex : ∀ (α : ℝ) (z : ℂ), |z.im + α| < Real.pi / 2 → 0 < (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp z).re := fun α z hz => by
    rw [← Complex.exp_add, Complex.exp_re]
    have e : ((α : ℂ) * Complex.I + z).im = z.im + α := by simp; ring
    rw [e]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hz))
  have huU : ∀ t ∈ S, u t ∈ Uk χ m k := fun t ht j => by
    have h1 := ht.2 j
    show 0 < (dk χ m k j * (Complex.exp (((r₀ * φ : ℝ) : ℂ) * Complex.I) * Vt χ c t j)).re
    unfold dk Vt; rw [hsgk]
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · by_cases hj : χ.colour j = true
      · simpa [hj, mem_Kc] using h1
      · have hj' : χ.colour j = false := by simpa using hj
        simp only [mem_Kc, hj', ite_true, one_mul] at h1
        have := hrex (-φ) (t j) (by rwa [← sub_eq_add_neg])
        simp only [hj', Bool.false_eq_true, ite_true, ite_false, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
        rwa [Complex.ofReal_neg, neg_mul] at this
    · by_cases hj : χ.colour j = true
      · simp only [mem_Kc, hj, ite_true] at h1
        have := hrex φ (t j) (by rwa [neg_one_mul, sub_neg_eq_add] at h1)
        simp only [hj, ite_true, one_mul]; exact this
      · simp only [mem_Kc, hj, Bool.false_eq_true, ite_false] at h1
        simp only [hj, Bool.false_eq_true, ite_false, one_mul]
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]; exact h1
  have l1 : LO cs χ m u S (F k ∘ u) := LO.comp (H.hF k hk) (Uk_open k) hSo hu.continuousOn huU
  have l2 : LO cs χ m u S fun t => rt Φ (r₀ * φ) (Y t) := by
    refine lo_cw (lo_of_rfr (R := R) fun t ht => ?_)
    obtain ⟨b1, b2⟩ := rot_rfr C.hR hΦ C.hm (θ := fun _ : B → ℂ => r₀ * φ) (J.lo.at DD_open ht.1) (Y_rfr C J _ ht.1) continuousAt_const
    refine ⟨b1, b2.congr (Eventually.of_forall fun a' => ?_)⟩
    funext j
    show _ * (cw χ m j * Vt χ c a' j) = cw χ m j * (_ * Vt χ c a' j)
    ring
  have hφA : |φ| < Am m := by
    rw [hφ]
    have h1 : sg m k ∈ Sig m := sg_mem hk (by rw [sub_self, Complex.zero_im, abs_zero]; positivity)
    exact h1
  have m0 : ((bp χ c r, φ) : (B → ℝ) × ℝ) ∈ Stp χ c r δ (Am m) := bp_mem J.hδ hφA
  have hmS : ∀ v, ((v, φ) : (B → ℝ) × ℝ) ∈ Stp χ c r δ (Am m) → ta χ c s (v, φ) ∈ S := fun v hv => ⟨ta_mem hc.abs ⟨hv.1, lt_of_lt_of_le hv.2 hA⟩, fun j => by
    unfold ta
    by_cases hj : χ.colour j = c
    · simp only [mem_Kc, hj, ite_true]
      have e : ((Real.log (v j) : ℂ) + ((s * φ : ℝ) : ℂ) * Complex.I).im - s * φ = 0 := by simp
      rw [e, abs_zero]; positivity
    · simp only [mem_Kc, hj, ite_false, Complex.ofReal_re]; exact (hv.1 j).1⟩
  have hut : ∀ v ∈ Po B, u (ta χ c s (v, φ)) = Pm χ (v, sg m k) := fun v hv => by
    funext j; rw [hsgk]; exact ta_val hc (a := (v, φ)) hv j
  have hu1 : ∀ (T : B → ℂ), Sp u T := fun T => by
    have h1 := Vt_sp (χ := χ) (m := m) c T
    intro L hL w
    let E : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.pi fun j => (cw χ m j) • ContinuousLinearMap.proj j
    let E' : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.pi fun j => (cw χ m j)⁻¹ • ContinuousLinearMap.proj j
    have hE : ∀ w j, E w j = cw χ m j * w j := fun w j => rfl
    have hE' : ∀ w j, E' w j = (cw χ m j)⁻¹ * w j := fun w j => rfl
    have hz : Complex.exp (((r₀ * φ : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h2 := h1 (E.comp (L.comp E')) (by
      filter_upwards [hL] with t ht
      have h3 : u t = Complex.exp (((r₀ * φ : ℝ) : ℂ) * Complex.I) • Vt χ c t := rfl
      rw [h3, map_smul] at ht
      have h4 := smul_right_injective _ hz ht
      have h5 : E' (fun j => cw χ m j * Vt χ c t j) = Vt χ c t := by funext j; rw [hE']; exact inv_mul_cancel_left₀ (cw_ne j) _
      show E (L (E' _)) = _
      rw [h5, h4]; rfl)
    have h3 := h2 (E w)
    have h5 : E' (E w) = w := by funext j; rw [hE', hE]; exact inv_mul_cancel_left₀ (cw_ne j) _
    have h6 : E (L (E' (E w))) = E w := h3
    rw [h5] at h6
    funext j
    have h7 := congrFun h6 j
    rw [hE, hE] at h7
    exact mul_left_cancel₀ (cw_ne j) h7
  have hfc : ContinuousAt (fun v : B → ℝ => ta χ c s (v, φ)) (bp χ c r) := ContinuousAt.comp (g := ta χ c s) (f := fun v : B → ℝ => (v, φ)) (ta_cont fun j => (m0.1 j).1) (by fun_prop)
  have hev : ∀ᶠ v in 𝓝 (bp χ c r), ((v, φ) : (B → ℝ) × ℝ) ∈ Stp χ c r δ (Am m) := (by fun_prop : Continuous fun v : B → ℝ => ((v, φ) : (B → ℝ) × ℝ)).continuousAt.eventually (Stp_open.mem_nhds m0)
  have hsp : Sp (u ∘ fun v : B → ℝ => ta χ c s (v, φ)) (bp χ c r) := fun T hT => sp_Pv (χ := χ) (bp χ c r) (sg m k) T (by
    filter_upwards [hT, hev] with v h1 h2
    rw [← hut v fun j => (h2.1 j).1]; exact h1)
  have key := l1.uniq C.hM hSo hSc.isPreconnected (fun a _ => hu1 a) l2 (hmS _ m0) (LO.sub (f := fun v : B → ℝ => ta χ c s (v, φ)) (z := bp χ c r) C.hM hSo hSo l1 l2 hfc (hmS _ m0) (hmS _ m0) hsp (by
    filter_upwards [hev] with v hv
    have hvP : v ∈ Po B := fun j => (hv.1 j).1
    show F k (u (ta χ c s (v, φ))) = _
    rw [hut v hvP, H.Fx k hk v hvP _ (by rw [sub_self, Complex.zero_im, abs_zero]; positivity), hsgk]
    exact strip C hΦ H J hA hc _ hv))
  intro t ht h1 h2
  exact key t ⟨ht, fun j => by by_cases hj : j ∈ Kc χ c <;> simp only [hj, ite_true, ite_false]; exacts [h1 j hj, h2 j hj]⟩

end Cmp

end BELTM

end Part6

section Part7

open Topology Filter Set

namespace BELTM

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open OBEDGE (tube re2c oCh cCh)

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem TFramem)

open HREALM (EBm IsRealFormm)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one Sp)

open CLFLOW (gl)

open JOINM

open ENDSM (Pm AtP shm TDo half_o nf_ex joint_t)

open BASEM

open CLENDS (JDom Vt Kc mem_Kc isOpen_JD)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys)

open ODDEND (roA RP LinSys Fit lin_sys)

open NUMM (ep ep_sq I_pow)

section Abs

variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*}

variable {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q : ℝ → X → X}

theorem exp_npi (n : ℤ) : ∃ e : ℝ, e * e = 1 ∧ (e = 1 ∨ e = -1) ∧ Complex.exp (((n * Real.pi : ℝ) : ℂ) * Complex.I) = e := by
  have h : Complex.exp (((n * Real.pi : ℝ) : ℂ) * Complex.I) = ((-1 : ℝ) ^ n : ℝ) := by
    rw [show ((n * Real.pi : ℝ) : ℂ) * Complex.I = (n : ℂ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]; push_cast; rfl
  have h2 : ((-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1) := by
    rcases Int.even_or_odd n with h | h
    · exact Or.inl h.neg_one_zpow
    · exact Or.inr h.neg_one_zpow
  exact ⟨_, by rcases h2 with h | h <;> rw [h] <;> norm_num, h2, h⟩

/-- the rotation by a multiple of `π` keeps the tubes -/
theorem rot_int (hL : LinSys Fl) (hQ : ActSys Fl roA Q) {f : (B → ℂ) → X} (hf : ∀ w ∈ RP B, Fl f w) (n : ℤ) : ∀ w ∈ RP B, Fl (fun w => Q (n * Real.pi) (f w)) w := fun w hw => by
  obtain ⟨e, h1, h2, h3⟩ := exp_npi (-n)
  have hA : ∀ v : B → ℂ, roA (-(n * Real.pi)) v = fun j => (e : ℂ) * v j := fun v => by
    unfold roA
    have h4 : ((-(n * Real.pi) : ℝ) : ℂ) = ((((-n : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h4, h3]; rfl
  have hee : ∀ v : B → ℂ, (fun j => (e : ℂ) * ((e : ℂ) * v j)) = v := fun v => by
    funext j; rw [← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_mul]
  have h5 := hQ.move f (fun j => (e : ℂ) * w j) (n * Real.pi) (by rw [hA, hee]; exact hf w hw)
  have h6 := lin_diag hL (fun _ => e) (fun _ => h1) h5
  simpa only [hA, hee] using h6

theorem hat_rot (hQ : ActSys Fl roA Q) (σ t : ℝ) (f : (B → ℂ) → X) (w : B → ℂ) : ODDEND.hat Q σ (fun w => Q t (f w)) w = Q t (ODDEND.hat Q σ f w) := by
  unfold ODDEND.hat; rw [← hQ.Cadd, add_comm, hQ.Cadd]

theorem fit_rot (hQ : ActSys Fl roA Q) {A : Finset B} {c : B → B → ℝ} {f f' : (B → ℂ) → X} (h : Fit Q 1 A c f f') (t : ℝ) : Fit Q 1 A c (fun w => Q t (f w)) fun w => Q t (f' w) := fun w hw => by
  rw [hat_rot hQ]; exact congrArg (Q t) (h w hw)

end Abs

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs}

/-- the numbers of the belt flips -/
noncomputable def cM (M : CoxeterMatrix B) (e k : B) : ℝ := 2 * Real.cos (Real.pi / M e k)

theorem jt_ex (ho : Odd m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (D : TDo cs χ m p d) (c : Bool) {A : ℝ} (hA : 0 < A) :
    ∃ r δ Y, Jt cs χ m p c r A δ Y ∧ ∀ t ∈ DD (Kc χ c) r A δ, ∀ k ∈ Kc χ c, tu (Kc χ c) m d k t ∈ DD (Kc χ c) r A δ → oc cs (Y (tu (Kc χ c) m d k t)) = oc cs (Y t) := by
  obtain ⟨u, H, N⟩ := nf_ex cs χ c ho hM hω E D
  obtain ⟨r, δ, Y, h1, h2, h3, h4, h5⟩ := joint_t cs χ c N ho.pos hM hω ⟨E.bv, E.edge cs hω⟩ E (v := fun _ => 1) (fun _ => one_pos) A
  have hD := jd_dd χ c r A δ
  rw [hD] at h2 h3 h4 h5
  refine ⟨r, δ, Y, ⟨h1, hA, ⟨h2, fun t ht => ?_⟩, h4⟩, fun t ht k hk htk => ?_⟩
  · obtain ⟨g, a1, a2⟩ := h3 t ht; exact ⟨g, a1, a2⟩
  · have e : tu (Kc χ c) m d k t = shm χ m c d k t := by funext j; simp only [tu, shm, mem_Kc]
    rw [e] at htk ⊢
    exact h5 t ht k ((mem_Kc cs χ c).1 hk) htk

theorem I_sq_pow (ho : Odd m) : Complex.I ^ m * Complex.I ^ m = -1 := by
  have h4 : (ep m : ℂ) * ep m = 1 := by exact_mod_cast ep_sq m
  rw [I_pow ho]; linear_combination (ep m : ℂ) * ep m * Complex.I_mul_I - h4

theorem sg_im0 : (sg m 0).im = -(m * Real.pi / 2) := by rw [sg_im]; push_cast; ring

theorem sg_imm : (sg m m).im = m * Real.pi / 2 := by rw [sg_im]; ring

theorem dk0 (j : B) : dk χ m 0 j = if χ.colour j = true then 1 else Complex.I ^ m := by
  unfold dk; rw [sg_of, sg_im0, I_exp]; congr 2; push_cast; ring

theorem dkm (ho : Odd m) (j : B) : dk χ m m j = if χ.colour j = true then 1 else -Complex.I ^ m := by
  unfold dk; rw [sg_of, sg_imm, I_exp' ho]; congr 2; push_cast; ring

/-- the numbers in the form of `face_fit` -/
theorem num_rho {s : B → ℝ} (hs : ∀ j, 0 < s j) (h : ∀ j k, j ≠ k → s k * (ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * s j) {e k : B} (hek : k ≠ e) : d k e * (s k)⁻¹ = ep m * cM M e k * (s e)⁻¹ := by
  have h1 := h k e hek
  have h2 := (hs e).ne'
  have h3 := (hs k).ne'
  have h4 := ep_sq m
  unfold cM; rw [M.symmetric e k]
  field_simp
  linear_combination ep m * h1 - s e * d k e * h4

/-- **THE WHITE CLOSING** -/
theorem fit_white (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (E : EBm cs χ m ω p q) (D : TDo cs χ m p d) {s : B → ℝ} (hs : ∀ j, 0 < s j)
    (h : ∀ j k, j ≠ k → s k * (ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * s j) {Q : ℝ → Orb cs → Orb cs} (hQ : ActSys (Flm cs χ m R) roA Q) :
    Fit Q 1 (Kc χ false) (cM M) (ff cs χ m F (fun j => (s j)⁻¹) 0) (ff cs χ m F (fun j => (s j)⁻¹) m) := by
  have hp0 := Real.pi_pos
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨r, δ, Y, J, hT⟩ := jt_ex C.ho C.hM C.hω E D false (A := (m + 3) * Real.pi) (by positivity)
  have hAm : Am m ≤ (m + 3) * Real.pi := by unfold Am; nlinarith
  have hρ : ∀ j, 0 < (s j)⁻¹ := fun j => inv_pos.2 (hs j)
  have hρ' : ∀ j, (((s j)⁻¹ : ℝ) : ℂ) ≠ 0 := fun j => by exact_mod_cast (hρ j).ne'
  have hI : Complex.I ^ m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  refine face_fit (flat_sys C.hM C.hR) (lin_sys C.hR) hQ C.ho hρ J.hδ le_rfl (d := d) (fun e he k hk => num_rho hs h fun h => he (h ▸ hk)) (Y := fun t => oc cs (Y t)) (fun t ht => ?_) hT (ff_fl C H hρ (Nat.zero_le m)) (ff_fl C H hρ le_rfl)
    (fun t ht h1 h2 => ?_) fun t ht h1 h2 => ?_
  · have h3 := RFr.diag C.hR (Y_rfr C J t ht) (d := fun j => ((s j)⁻¹)⁻¹) fun j => inv_ne_zero (hρ j).ne'
    refine loc_of_rfr C.hM C.hR (J.lo.at DD_open ht) (h3.congr (Eventually.of_forall fun t => ?_))
    funext j
    unfold cw Vt Nn
    by_cases hj : χ.colour j = true
    · simp [mem_Kc, hj]
    · have hj' : χ.colour j = false := by simpa using hj
      simp [mem_Kc, hj']
  · have h3 := cmp C hΦ H J hAm (Or.inl ⟨rfl, rfl, rfl⟩) (Nat.zero_le m) rfl t ht (fun j hj => by rw [sg_im0, one_mul, sub_neg_eq_add]; exact h1 j hj) h2
    rw [zero_mul, rt_zero hΦ] at h3
    rw [← h3]; unfold ff; congr 2
    funext j
    rw [dk0]; unfold Nn Vt
    by_cases hj : χ.colour j = true
    · simp only [mem_Kc, hj, ite_true, Bool.true_eq_false, ite_false, inv_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      exact mul_inv_cancel_left₀ (hρ' j) _
    · have hj' : χ.colour j = false := by simpa using hj
      simp only [mem_Kc, hj', ite_true, Bool.false_eq_true, ite_false, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      rw [mul_inv_cancel_left₀ (hρ' j), inv_mul_cancel_left₀ hI]
  · have h3 := cmp C hΦ H J hAm (Or.inl ⟨rfl, rfl, rfl⟩) le_rfl rfl t ht (fun j hj => by rw [sg_imm, one_mul]; exact h1 j hj) h2
    rw [zero_mul, rt_zero hΦ] at h3
    rw [← h3]; unfold ff; congr 2
    funext j
    rw [dkm C.ho]; unfold Nn Vt
    by_cases hj : χ.colour j = true
    · simp only [mem_Kc, hj, ite_true, Bool.true_eq_false, ite_false, inv_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      exact mul_inv_cancel_left₀ (hρ' j) _
    · have hj' : χ.colour j = false := by simpa using hj
      simp only [mem_Kc, hj', ite_true, Bool.false_eq_true, ite_false, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      rw [mul_inv_cancel_left₀ (hρ' j), inv_mul_cancel_left₀ (neg_ne_zero.2 hI)]

/-- **THE BLACK CLOSING** -/
theorem fit_black (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (E : EBm cs χ m ω p q) (D : TDo cs χ m p d) {s : B → ℝ} (hs : ∀ j, 0 < s j)
    (h : ∀ j k, j ≠ k → s k * (ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * s j) {Q : ℝ → Orb cs → Orb cs} (hQ : ActSys (Flm cs χ m R) roA Q) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) :
    Fit Q 1 (Kc χ true) (cM M) (ff cs χ m F (fun j => (s j)⁻¹) m) fun w => Q (((m : ℤ) : ℝ) * Real.pi) (ff cs χ m F (fun j => (s j)⁻¹) 0 w) := by
  have hp0 := Real.pi_pos
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨r, δ, Y, J, hT⟩ := jt_ex C.ho C.hM C.hω E D true (A := (m + 3) * Real.pi) (by positivity)
  have hAm : Am m ≤ (m + 3) * Real.pi := by unfold Am; nlinarith
  have hρ : ∀ j, 0 < (s j)⁻¹ := fun j => inv_pos.2 (hs j)
  have hρ' : ∀ j, (((s j)⁻¹ : ℝ) : ℂ) ≠ 0 := fun j => by exact_mod_cast (hρ j).ne'
  have hI : Complex.I ^ m ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hI2 := I_sq_pow C.ho
  refine face_fit (flat_sys C.hM C.hR) (lin_sys C.hR) hQ C.ho hρ J.hδ le_rfl (d := d) (fun e he k hk => num_rho hs h fun h => he (h ▸ hk)) (Y := fun t => oc cs (rt Φ (m * Real.pi / 2) (Y t))) (fun t ht => ?_)
    (fun t ht k hk htk => by rw [← hQe, ← hQe, hT t ht k hk htk]) (ff_fl C H hρ le_rfl) (rot_int (lin_sys C.hR) hQ (ff_fl C H hρ (Nat.zero_le m)) m) (fun t ht h1 h2 => ?_) fun t ht h1 h2 => ?_
  · obtain ⟨b1, b2⟩ := rot_rfr C.hR hΦ C.hm (θ := fun _ : B → ℂ => m * Real.pi / 2) (J.lo.at DD_open ht) (Y_rfr C J t ht) continuousAt_const
    have h3 := RFr.diag C.hR b2 (d := fun j => if χ.colour j = true then ((s j)⁻¹)⁻¹ else -((s j)⁻¹)⁻¹) fun j => by split_ifs; exacts [inv_ne_zero (hρ j).ne', neg_ne_zero.2 (inv_ne_zero (hρ j).ne')]
    refine loc_of_rfr C.hM C.hR b1 (h3.congr (Eventually.of_forall fun t => ?_))
    funext j
    rw [← I_exp]
    unfold cw Vt Nn
    by_cases hj : χ.colour j = true
    · simp [mem_Kc, hj]
    · simp only [mem_Kc, hj, Bool.false_eq_true, ite_false]
      push_cast
      linear_combination (-((s j : ℂ)⁻¹)⁻¹ * t j) * hI2
  · have h3 := cmp C hΦ H J hAm (Or.inr ⟨rfl, rfl, rfl⟩) le_rfl rfl t ht (fun j hj => by rw [sg_imm, neg_one_mul, sub_neg_eq_add]; exact h1 j hj) h2
    rw [one_mul, sg_imm] at h3
    rw [← h3, ← I_exp]; unfold ff; congr 2
    funext j
    rw [dkm C.ho]; unfold Nn Vt
    by_cases hj : χ.colour j = true
    · simp only [mem_Kc, hj, ite_true, inv_one, one_mul]
      exact mul_inv_cancel_left₀ (hρ' j) _
    · simp only [mem_Kc, hj, Bool.false_eq_true, ite_false]
      rw [mul_inv_cancel_left₀ (hρ' j)]
      have h5 : (-Complex.I ^ m)⁻¹ = Complex.I ^ m := inv_eq_of_mul_eq_one_right (by linear_combination -hI2)
      rw [h5]
  · have h3 := cmp C hΦ H J hAm (Or.inr ⟨rfl, rfl, rfl⟩) (Nat.zero_le m) rfl t ht (fun j hj => by rw [sg_im0, neg_one_mul, neg_neg]; exact h1 j hj) h2
    rw [one_mul, sg_im0, ← I_exp' C.ho] at h3
    have h6 : ff cs χ m F (fun j => (s j)⁻¹) 0 (Nn (Kc χ true) (fun j => (s j)⁻¹) (-Complex.I ^ m) t) = oc cs (rt Φ (-(m * Real.pi / 2)) (Y t)) := by
      rw [← h3]; unfold ff; congr 2
      funext j
      rw [dk0]; unfold Nn Vt
      by_cases hj : χ.colour j = true
      · simp only [mem_Kc, hj, ite_true, inv_one, one_mul]
        exact mul_inv_cancel_left₀ (hρ' j) _
      · simp only [mem_Kc, hj, Bool.false_eq_true, ite_false]
        rw [mul_inv_cancel_left₀ (hρ' j)]
        have h5 : (Complex.I ^ m)⁻¹ = -Complex.I ^ m := inv_eq_of_mul_eq_one_right (by linear_combination -hI2)
        rw [h5]
    show Q _ _ = _
    rw [h6, hQe, ← rt_add hΦ]; congr 2; push_cast; ring

end Two

end BELTM

end Part7

section Part8

open Topology Filter Set

namespace BELTM

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (wC pr_wC wC_cv wC_vc wa_eq mem_Dj Dj mem_PR)

open OBEDGE (tube re2c oCh cCh)

open SOLM (IsSolm)

open BOUNDM (BVm)

open ORTHM (IsEdgeBasism IsFramem TFramem)

open HREALM (EBm IsRealFormm IsTurnm)

open CLORTH (PP)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one Sp)

open CLFLOW (gl)

open RK2M (Sig Sig_open Sig_convex real_Sig)

open JOINM

open ENDSM (Pm AtP shm TDo half_o nf_ex joint_t)

open BASEM

open CLENDS (JDom Vt Kc mem_Kc isOpen_JD)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys)

open ODDEND (roA RP LinSys Fit lin_sys)

open NUMM (ep ep_sq I_pow)

open FUSSPL (IsPl Fw dv shk)

section Rot

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {X₀ : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

/-- the flow line is the rotation of `V_ℂ` by `2t/(mh+2)` -/
theorem rt_vc (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (t : ℝ) (e : Reg cs) : vc cs (rt Φ t e).1 = Complex.exp (((2 * t / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • vc cs e.1 := by
  have hL : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity
  unfold rt
  set a : ℂ := Complex.I / (((m : ℂ) * (χ.order : ℂ) + 2) / 2) with ha
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * a) • vc cs (Φ (t • (Complex.I, (0 : ℂ))) e).1) 0 t := fun t => by
    have h2 := hΦ.2.2.2.1 (Complex.I, 0) e t
    simp only [zero_smul, add_zero] at h2
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * a)) (Complex.exp (-(t : ℂ) * a) * (-a)) t := by
      have h4 : HasDerivAt (fun t : ℝ => -(t : ℂ) * a) (-a) t := by simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const a)
      exact h4.cexp
    have h5 := h3.smul h2
    convert h5 using 1
    rw [← ha]; module
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_smul, zero_smul] at h2
  have h3 : Φ ((0 : ℂ × ℂ)) e = e := hΦ.2.1 e
  rw [h3] at h2
  rw [← h2, smul_smul, ← Complex.exp_add]
  have h4 : (((2 * t / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) + -(t : ℂ) * a = 0 := by
    rw [ha]; push_cast
    have h5 : ((m : ℂ) * (χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp; ring
  rw [h4, Complex.exp_zero, one_smul]

/-- the half period: `L π / 2` -/
noncomputable def hp (χ : Bicolouring cs) (m : ℕ) : ℝ := Real.pi * ((m : ℝ) * χ.order + 2) / 2

theorem rt_hp (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (e : Reg cs) : vc cs (rt Φ (hp χ m) e).1 = -vc cs e.1 := by
  have hL : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity
  rw [rt_vc hΦ]
  have e1 : 2 * hp χ m / ((m : ℝ) * χ.order + 2) = Real.pi := by unfold hp; field_simp
  rw [e1, Complex.exp_pi_mul_I, neg_one_smul]

theorem rt_per (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (e : Reg cs) : rt Φ (hp χ m) (rt Φ (hp χ m) e) = e := Subtype.ext (ODDEND.vc_inj (by rw [rt_hp hΦ, rt_hp hΦ, neg_neg]))

/-- lifts do not see the group element -/
theorem lo_smul {P : Type*} [TopologicalSpace P] {q : P → B → ℂ} {S : Set P} {x : P → Reg cs} (w : W) (h : LO cs χ m q S x) : LO cs χ m q S fun a => w • x a := by
  refine ⟨h.1.const_smul w, fun a ha => ?_⟩
  obtain ⟨g, h1, h2⟩ := h.2 a ha
  refine ⟨fun z => g (wC cs w⁻¹ z), RFJOINM.frame_smul w⁻¹ (by rw [inv_smul_smul]; exact h1), h2.mono fun a' ha' => ?_⟩
  have e : wC cs w⁻¹ (vc cs (w • x a').1) = vc cs (x a').1 := by
    rw [wC_vc]; congr 1; exact inv_smul_smul w (x a').1
  show g (wC cs w⁻¹ (vc cs (w • x a').1)) = q a'
  rw [e]; exact ha'

/-- a constant linear change of the values -/
theorem lo_lin {P : Type*} [TopologicalSpace P] {q : P → B → ℂ} {S : Set P} {x : P → Reg cs} (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (h : LO cs χ m q S x) : LO cs χ m (fun a => L (q a)) S x := by
  refine ⟨h.1, fun a ha => ?_⟩
  obtain ⟨g, h1, h2⟩ := h.2 a ha
  have h3 := ENDSM.frame_scale (e := x a) (e₁ := x a) (s := 0) (by rw [Complex.exp_zero, one_smul]) h1 L
  simp only [Complex.exp_zero, one_smul] at h3
  exact ⟨_, h3, h2.mono fun a' ha' => congrArg L ha'⟩

end Rot

section Sym

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs}

variable {w : W} {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = -simpleRoot (st i))

/-- `ν = -w` on `V_ℂ` -/
noncomputable def nu (cs : CoxeterSystem M W) (w : W) (z : B → ℂ) : B → ℂ := -(wC cs w z)

include hst

theorem st_inj : Function.Injective st := fun i j h => by
  have h1 : F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot j) := by rw [hst, hst, h]
  have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs w⁻¹) h1
  rw [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at h2
  exact Finsupp.single_left_injective one_ne_zero h2

theorem st_surj : Function.Surjective st := Finite.surjective_of_injective (st_inj hst)

theorem st_inv (i : B) : F16.CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot (st i)) = -simpleRoot i := by
  have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs w⁻¹) (hst i)
  rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_neg] at h2
  rw [h2, neg_neg]

theorem pr_nu (i : B) (z : B → ℂ) : pr M (simpleRoot (st i)) (nu cs w z) = pr M (simpleRoot i) z := by
  unfold nu
  rw [map_neg, pr_wC, st_inv hst]
  have h : pr M (-simpleRoot i) z = -pr M (simpleRoot i) z := by
    have := CLHREAL.pr_wC cs (cs.simple i) (simpleRoot i) z
    obtain ⟨a, b, rfl⟩ := CLHREAL.ptt_surj z
    rw [CLHREAL.pr_ptt, CLHREAL.pr_ptt]; simp [map_neg]; ring
  rw [h, neg_neg]

theorem nu_tube {z : B → ℂ} (hz : z ∈ tube M) : nu cs w z ∈ tube M := fun j => by
  obtain ⟨i, rfl⟩ := st_surj hst j
  rw [pr_nu hst]; exact hz i

omit hst in
theorem nu_cont : Continuous (nu cs w) := (wC cs w).continuous.neg

theorem nu_cl {z : B → ℂ} (hz : z ∈ closure (tube M)) : nu cs w z ∈ closure (tube M) := map_mem_closure nu_cont hz fun _ h => nu_tube hst h

theorem nu_root (i : B) : nu cs w (cv (simpleRoot i)) = cv (simpleRoot (st i)) := by
  unfold nu; rw [wC_cv, hst, CLHREAL.cv_neg, neg_neg]

theorem nu_om (hM : IsIrreducible M) (χ : Bicolouring cs) (hω : F74.IsFundamentalWeights M ω) (i : B) : nu cs w (cv (ω i)) = cv (ω (st i)) := by
  refine sub_eq_zero.1 (CLFLOW.pr_inj (cs := cs) hM χ fun k => ?_)
  obtain ⟨k, rfl⟩ := st_surj hst k
  rw [map_sub, pr_nu hst, CLHREAL.pr_cv, CLHREAL.pr_cv]
  have h1 := hω i k
  have h2 := hω (st i) (st k)
  have e : (st k = st i) = (k = i) := propext (st_inj hst).eq_iff
  rw [h1, h2]; simp only [e, sub_self]

omit hst in
theorem sol_nu {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : IsSolm cs χ m f (nu cs w z)) : IsSolm cs χ m (fun z => f (nu cs w z)) z := by
  have h1 : IsSolm cs χ m (fun z => f ((-1 : ℂ) • z)) (wC cs w z) := ENDSM.sol_scale (-1) (by rw [neg_one_smul]; exact h)
  have h2 := HREALM.sol_act cs χ m w h1
  have e : (fun z => f (nu cs w z)) = fun z => f ((-1 : ℂ) • wC cs w z) := by funext z; rw [neg_one_smul]; rfl
  rw [e]; exact h2

/-- the edge basis under `ν` -/
theorem p_nu (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F74.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) (j : B) : ∀ z ∈ closure (tube M), p (st j) (nu cs w z) = p j z := fun z hz => by
  have h : BVm cs χ m (tube M) fun z => p (st j) (nu cs w z) := ⟨fun z hz => sol_nu ((hp.1 (st j)).1 _ (nu_tube hst hz)), (hp.1 (st j)).2.comp nu_cont.continuousOn fun z hz => nu_cl hst hz⟩
  have h1 := BOUNDM.expand cs χ m hm hM hω hp.1 hp.2 h z hz
  rw [h1, Finset.sum_eq_single j]
  · rw [nu_om hst hM χ hω, hp.2, if_pos rfl, one_mul]
  · intro i _ hij
    rw [nu_om hst hM χ hω, hp.2, if_neg fun h => hij (st_inj hst h), zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- the simple reflections under `ν` -/
theorem nu_refl (j : B) (z : B → ℂ) : nu cs w (wC cs (cs.simple j) z) = wC cs (cs.simple (st j)) (nu cs w z) := by
  rw [HREALM.wC_simple, HREALM.wC_simple, pr_nu hst, ← nu_root hst]
  unfold nu; rw [map_sub, map_smul]; module

theorem pr_nu' (b : B →₀ ℝ) (z : B → ℂ) : pr M b (nu cs w z) = pr M (-F16.CoxeterSystem.geometricRepresentation cs w⁻¹ b) z := by
  unfold nu; rw [map_neg, pr_wC]
  obtain ⟨a, b, rfl⟩ := CLHREAL.ptt_surj z
  rw [CLHREAL.pr_ptt, CLHREAL.pr_ptt]; simp [map_neg]; ring

theorem nu_PR {b : B →₀ ℝ} (hb : b ∈ CLHREAL.PR cs) : -F16.CoxeterSystem.geometricRepresentation cs w⁻¹ b ∈ CLHREAL.PR cs := by
  obtain ⟨h1, h2⟩ := (mem_PR cs).1 hb
  refine (mem_PR cs).2 ⟨(F16.Glue.neg_mem_roots_iff cs _).mpr (F16.Glue.geometricRepresentation_mem_roots cs _ h1), fun i => ?_⟩
  have h3 : F16.CoxeterSystem.geometricRepresentation cs w⁻¹ b = ∑ j, b j • F16.CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot j) := by
    conv_lhs => rw [CLHREAL.vec_sum b]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have h4 : F16.CoxeterSystem.geometricRepresentation cs w⁻¹ b = -∑ j, b (st j) • simpleRoot j := by
    rw [h3, ← Finset.sum_neg_distrib]
    refine (Fintype.sum_bijective st ⟨st_inj hst, st_surj hst⟩ _ _ fun j => ?_).symm
    rw [st_inv hst, smul_neg]
  rw [h4, neg_neg, show (∑ j, b (st j) • simpleRoot j) i = ∑ j, (b (st j) • simpleRoot j) i from map_sum (Finsupp.lapply i : (B →₀ ℝ) →ₗ[ℝ] ℝ) (fun j => b (st j) • simpleRoot j) Finset.univ]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  refine mul_nonneg (h2 _) ?_
  unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem nu_Dj {s : ℝ} {j : B} {z : B → ℂ} (hz : z ∈ Dj cs s j) : nu cs w z ∈ Dj cs s (st j) := by
  rw [mem_Dj] at hz ⊢
  refine ⟨fun b hb hne => ?_, by rw [pr_nu hst]; exact hz.2⟩
  rw [pr_nu' hst]
  refine hz.1 _ (nu_PR hst hb) fun h => hne ?_
  have h1 : F16.CoxeterSystem.geometricRepresentation cs w⁻¹ b = F16.CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot (st j)) := by rw [st_inv hst, ← h, neg_neg]
  have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs w) h1
  rwa [F16.Glue.geometricRepresentation_apply_inv_apply, F16.Glue.geometricRepresentation_apply_inv_apply] at h2

theorem turn_nu {s : ℝ} {j : B} {f g : (B → ℂ) → ℂ} (h : IsTurnm cs χ m s (st j) f g) : IsTurnm cs χ m s j (fun z => f (nu cs w z)) fun z => g (nu cs w z) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨fun z => F (nu cs w z), fun z hz => sol_nu (h1 _ (nu_Dj hst hz)), fun z hz hz' => h2 _ (nu_tube hst hz) (nu_Dj hst hz'), fun z hz hz' => ?_⟩
  rw [wa_eq] at hz' ⊢
  have h4 := h3 (nu cs w z) (nu_tube hst hz) (by rw [wa_eq, ← nu_refl hst]; exact nu_Dj hst hz')
  rw [wa_eq, ← nu_refl hst] at h4
  exact h4

/-- **the turn numbers are symmetric under `st`** -/
theorem d_st (C : Cm cs χ m ω p R ψ Φ) (D : TDo cs χ m p d) (j k : B) : d (st j) (st k) = d j k := by
  have hm := C.ho.pos
  have t1 := D.turn 1 (Or.inl rfl) j k
  have t2 := turn_nu hst (D.turn 1 (Or.inl rfl) (st j) (st k))
  have t3 : IsTurnm cs χ m 1 j (p k) fun z => p k z + ((1 : ℝ) : ℂ) * Complex.I * (d (st j) (st k) : ℂ) * p j z := by
    obtain ⟨F, h1, h2, h3⟩ := t2
    exact ⟨F, h1, fun z hz hz' => (h2 z hz hz').trans (p_nu hst hm C.hM C.hω C.hp k z (subset_closure hz)), fun z hz hz' => by
      have h5 := h3 z hz hz'
      simp only [p_nu hst hm C.hM C.hω C.hp k z (subset_closure hz), p_nu hst hm C.hM C.hω C.hp j z (subset_closure hz)] at h5
      exact h5⟩
  have hs : ∀ c : ℂ, ∀ z ∈ tube M, IsSolm cs χ m (fun z => p k z + c * p j z) z := fun c z hz => by
    have h := ((C.hp.1 k).lin cs χ m (C.hp.1 j) 1 c).1 z hz
    simpa only [one_mul] using h
  have h1 := HREALM.turn_uniq' cs χ m (Or.inl rfl) (hs _) (hs _) t1 t3
  obtain ⟨y1, y2⟩ := C.hψ (one B) fun j => one_pos
  have h2 := h1 (re2c (ψ (one B))) (OBEDGE.re2c_tube.2 y1)
  have h3 : p j (re2c (ψ (one B))) = 1 := by
    rw [ORTHM.edge_real cs hm C.hM C.hω C.hp (fun j => (y1 j).le) j, y2]; simp [one]
  simp only [h3, mul_one, Complex.ofReal_one, one_mul] at h2
  have h4 := mul_left_cancel₀ Complex.I_ne_zero (add_left_cancel h2)
  exact_mod_cast h4.symm

/-- the point of the real chamber under `ν` -/
theorem atp_nu (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F74.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) {v : B → ℝ} {e e' : Reg cs} (h : AtP cs χ p (v ∘ st) 0 e') (he : vc cs e.1 = nu cs w (vc cs e'.1)) : AtP cs χ p v 0 e := by
  obtain ⟨y, h1, h2, h3⟩ := h
  obtain ⟨σ, hσ⟩ : ∃ σ : B ≃ B, ∀ i, σ i = st i := ⟨Equiv.ofBijective st ⟨st_inj hst, st_surj hst⟩, fun _ => rfl⟩
  have h4 : nu cs w (re2c y) = re2c (y ∘ σ.symm) := by
    have e1 : re2c y = ∑ i, (y i : ℂ) • cv (simpleRoot i) := by
      funext k; simp [re2c, CLHREAL.cv_simple, Finset.sum_apply, Pi.single_apply]
    have e2 : re2c (y ∘ σ.symm) = ∑ i, (y i : ℂ) • cv (simpleRoot (st i)) := by
      rw [show (∑ i, (y i : ℂ) • cv (simpleRoot (st i))) = ∑ i, ((y ∘ σ.symm) (σ i) : ℂ) • cv (simpleRoot (σ i)) from Finset.sum_congr rfl fun i _ => by rw [hσ, ← hσ, Function.comp_apply, Equiv.symm_apply_apply]]
      rw [σ.sum_comp fun i => ((y ∘ σ.symm) i : ℂ) • cv (simpleRoot i)]
      funext k; simp [re2c, CLHREAL.cv_simple, Finset.sum_apply, Pi.single_apply]
    rw [e1, e2]
    unfold nu
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← smul_neg]; congr 1; exact nu_root hst i
  have h5 : re2c (y ∘ σ.symm) ∈ tube M := by rw [← h4]; exact nu_tube hst (OBEDGE.re2c_tube.2 h1)
  refine ⟨y ∘ σ.symm, OBEDGE.re2c_tube.1 h5, by rw [he, h2, h4], fun j => ?_⟩
  obtain ⟨j, rfl⟩ := st_surj hst j
  have h6 := h3 j
  unfold CLORTH.PP at h6 ⊢
  rw [← h4, p_nu hst hm hM hω hp j _ (subset_closure (OBEDGE.re2c_tube.2 h1)), h6]
  simp

/-- the factors made symmetric -/
theorem num_sym (C : Cm cs χ m ω p R ψ Φ) (D : TDo cs χ m p d) {s : B → ℝ} (hs : ∀ j, 0 < s j) (h : ∀ j k, j ≠ k → s k * (ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * s j) (hMs : ∀ j k, Real.cos (Real.pi / M (st j) (st k)) = Real.cos (Real.pi / M j k)) (h2 : ∀ i, st (st i) = i) :
    ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ (∀ j, s (st j) = s j) ∧ ∀ j k, j ≠ k → s k * (ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * s j := by
  refine ⟨fun j => √(s j * s (st j)), fun j => Real.sqrt_pos.2 (mul_pos (hs _) (hs _)), fun j => by show √_ = √_; rw [h2, mul_comm], fun j k hjk => ?_⟩
  have h3 := h j k hjk
  have h4 := h (st j) (st k) fun h => hjk (st_inj hst h)
  rw [d_st hst C D, hMs] at h4
  have hc : 0 ≤ 2 * Real.cos (Real.pi / M j k) := by
    have h5 : 2 ≤ M j k := by
      have := M.off_diagonal j k hjk
      have h0 : M j k ≠ 0 := by
        rw [← F16.Glue.orderOf_simple_mul_simple cs j k]; exact (orderOf_pos _).ne'
      omega
    have h6 : (2 : ℝ) ≤ M j k := by exact_mod_cast h5
    refine mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · have : 0 ≤ Real.pi / M j k := by positivity
      linarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos h6
  have hd : 0 ≤ ep m * d j k := by
    have : 0 ≤ s k * (ep m * d j k) := by rw [h3]; exact mul_nonneg hc (hs j).le
    exact nonneg_of_mul_nonneg_right (a := s k) this (hs k)
  show √(s k * s (st k)) * (ep m * d j k) = 2 * Real.cos (Real.pi / M j k) * √(s j * s (st j))
  rw [← Real.sqrt_sq hd, ← Real.sqrt_sq hc, ← Real.sqrt_mul (mul_pos (hs _) (hs _)).le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  calc s k * s (st k) * (ep m * d j k) ^ 2 = (s k * (ep m * d j k)) * (s (st k) * (ep m * d j k)) := by ring
    _ = _ := by rw [h3, h4]; ring

end Sym

end BELTM

end Part8

section Part9

open Topology Filter Set

namespace BELTM

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (wC pr_wC wC_cv wC_vc)

open OBEDGE (tube re2c oCh cCh)

open ORTHM (IsEdgeBasism IsFramem TFramem)

open HREALM (EBm IsRealFormm IsTurnm)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one Sp)

open RK2M (Sig Sig_open Sig_convex real_Sig)

open JOINM

open ENDSM (Pm AtP TDo)

open BASEM

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys)

open ODDEND (roA RP LinSys Fit lin_sys)

open NUMM (ep ep_sq I_pow)

open FUSSPL (IsPl Fw dv shk sgv)

section St

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

theorem st_cos {w : W} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = -simpleRoot (st i)) (j k : B) : Real.cos (Real.pi / M (st j) (st k)) = Real.cos (Real.pi / M j k) := by
  have h := F16.Glue.geometricForm_geometricRepresentation cs w (simpleRoot j) (simpleRoot k)
  rw [hst, hst, map_neg, map_neg, LinearMap.neg_apply, neg_neg, F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.geometricForm_simpleRoot_simpleRoot] at h
  exact neg_injective h

variable (hM : IsIrreducible M) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst

theorem st_st (i : B) : st (st i) = i := by
  have a := VIII11M.dv_sh hM χ (m := 1) hst 2 (0, i)
  have b := VIII11M.dv_sh hM χ (m := 1) hst 1 (shk χ st 1 1 (0, i))
  have c := VIII11M.dv_sh hM χ (m := 1) hst 1 (0, i)
  rw [c] at b
  have e1 : shk χ st 1 1 (shk χ st 1 1 (0, i)) = (2 * ((χ.order : ℤ) + 2), st (st i)) := by
    unfold shk; simp; ring
  have e2 : shk χ st 1 2 (0, i) = (2 * ((χ.order : ℤ) + 2), i) := by
    unfold shk; simp
  rw [e1] at b
  rw [e2] at a
  have h : dv χ (2 * ((χ.order : ℤ) + 2), st (st i)) = dv χ (2 * ((χ.order : ℤ) + 2), i) := by
    rw [a, b]
    have h1 : (2 : ℤ) = 1 + 1 := rfl
    unfold sgv
    simp only [Nat.cast_one, mul_one, one_mul, Int.not_even_one, ite_false, even_two, ite_true, map_neg, neg_neg, zpow_one]
    rw [zpow_two, map_mul (F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true) (χ.prod false * χ.prod true)]; rfl
  unfold dv at h
  have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs (Fw χ (2 * ((χ.order : ℤ) + 2)))⁻¹) h
  rw [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at h2
  exact Finsupp.single_left_injective one_ne_zero h2

/-- `-w₀` keeps the colours for even `h` and changes them for odd `h` -/
theorem st_col (i : B) : χ.colour (st i) = if Even χ.order then χ.colour i else !χ.colour i := by
  have h : ∀ t : ℤ, IsPl χ (t, i) → IsPl χ (t + ((χ.order : ℤ) + 2), st i) := fun t ht => by
    have h1 := VIII11M.sh_pl' hM χ (m := 1) hst ht 1
    have e : shk χ st 1 1 (t, i) = (t + ((χ.order : ℤ) + 2), st i) := by unfold shk; simp
    rwa [e] at h1
  unfold IsPl at h
  have h0 := h (if χ.colour i = true then 1 else 0) (by by_cases hc : χ.colour i = true <;> simp [hc])
  simp only at h0
  rw [h0]
  by_cases hc : χ.colour i = true <;> by_cases he : Even χ.order <;> simp only [hc, he, ite_true, ite_false, Bool.not_true, Bool.false_eq_true]
  · rw [decide_eq_true_iff]; have := (Nat.even_iff.1 he); omega
  · rw [decide_eq_false_iff_not]; have := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 he); omega
  · have hc' : χ.colour i = false := by simpa using hc
    rw [decide_eq_false_iff_not]; have := (Nat.even_iff.1 he); omega
  · have hc' : χ.colour i = false := by simpa using hc
    rw [Bool.not_false, decide_eq_true_iff]; have := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 he); omega

end St

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs}

variable {w : W} {st : B → B} {r s : ℝ}

/-- the two parities of `h` -/
def Ds (χ : Bicolouring cs) (st : B → B) (r s : ℝ) : Prop := r = 0 ∧ s = 1 ∧ (∀ i, χ.colour (st i) = χ.colour i) ∨ r = -1 ∧ s = -1 ∧ ∀ i, χ.colour (st i) = !χ.colour i

theorem Ds.abs (h : Ds χ st r s) : |s| = 1 := by rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp

/-- the strip `(v, θ)` -/
def Sp0 (B : Type) (m : ℕ) : Set ((B → ℝ) × ℝ) := Po B ×ˢ {θ | |θ| < Am m}

theorem Sp0_open : IsOpen (Sp0 B m) := Po_open.prod (isOpen_lt continuous_abs continuous_const)

theorem Sp0_convex : Convex ℝ (Sp0 B m) := by
  refine Po_convex.prod ?_
  have e : {θ : ℝ | |θ| < Am m} = Metric.ball 0 (Am m) := by ext z; simp
  rw [e]; exact convex_ball _ _

theorem Sp0_sig (hs : |s| = 1) {a : (B → ℝ) × ℝ} (ha : a ∈ Sp0 B m) : (a.1, ((s * a.2 : ℝ) : ℂ) * Complex.I) ∈ Po B ×ˢ Sig m := ⟨ha.1, by
  have h : |a.2| < Am m := ha.2
  show |(((s * a.2 : ℝ) : ℂ) * Complex.I).im| < (m + 1) * Real.pi / 2
  have e : (((s * a.2 : ℝ) : ℂ) * Complex.I).im = s * a.2 := by simp
  rw [e, abs_mul, hs, one_mul]; exact h⟩

theorem ds_val (h : Ds χ st r s) (v : B → ℝ) (θ : ℝ) (j : B) : Complex.exp (((r * θ : ℝ) : ℂ) * Complex.I) * Pm χ (v ∘ st, ((θ : ℝ) : ℂ) * Complex.I) j = Pm χ (v, ((s * θ : ℝ) : ℂ) * Complex.I) (st j) := by
  unfold Pm
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · by_cases hj : χ.colour j = true
    · simp [h, hj]
    · simp [h, hj]
  · by_cases hj : χ.colour j = true
    · simp [h, hj]
    · have hj' : χ.colour j = false := by simpa using hj
      simp only [h, hj', Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Function.comp_apply]
      rw [← mul_assoc, ← Complex.exp_add]
      have e : ((-1 * θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [e, Complex.exp_zero, one_mul]

/-- from the values `c_j w_(st j)` to the values `w` -/
theorem lo_perm {P : Type*} [TopologicalSpace P] {S : Set P} {y : P → Reg cs} {q q' : P → B → ℂ} {c : B → ℂ} (hc : ∀ j, c j ≠ 0) (hs : Function.Bijective st) (hq : ∀ a j, q a j = c j * q' a (st j)) (h : LO cs χ m q S y) : LO cs χ m q' S y := by
  have h1 := lo_diag h (d := fun j => (c j)⁻¹) fun j => inv_ne_zero (hc j)
  have h2 := lo_lin (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.ofBijective st hs).symm) h1
  have e : (fun a => (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.ofBijective st hs).symm) fun j => (c j)⁻¹ * q a j) = q' := by
    funext a j
    show (c _)⁻¹ * q a ((Equiv.ofBijective st hs).symm j) = q' a j
    rw [hq, inv_mul_cancel_left₀ (hc _)]; congr 1
    exact (Equiv.ofBijective st hs).apply_symm_apply j
  rwa [e] at h2

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = -simpleRoot (st i))

include hst

theorem per1 (H : Bs cs χ m p x F) (hs : |s| = 1) : LO cs χ m (fun a : (B → ℝ) × ℝ => Pm χ (a.1, ((s * a.2 : ℝ) : ℂ) * Complex.I)) (Sp0 B m) fun a => x (a.1, ((s * a.2 : ℝ) : ℂ) * Complex.I) :=
  LO.comp (f := fun a : (B → ℝ) × ℝ => (a.1, ((s * a.2 : ℝ) : ℂ) * Complex.I)) H.lo (Po_open.prod (Sig_open m)) Sp0_open (by fun_prop) fun a ha => Sp0_sig hs ha

theorem per2 (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hd : Ds χ st r s) :
    LO cs χ m (fun a : (B → ℝ) × ℝ => Pm χ (a.1, ((s * a.2 : ℝ) : ℂ) * Complex.I)) (Sp0 B m) fun a => w • rt Φ (hp χ m + r * a.2) (x (a.1 ∘ st, (a.2 : ℂ) * Complex.I)) := by
  refine lo_smul w (lo_perm (c := fun j => Complex.exp ((hp χ m : ℂ) * Complex.I) * cw χ m j) (q := fun a j => Complex.exp (((hp χ m + r * a.2 : ℝ) : ℂ) * Complex.I) * (cw χ m j * Pm χ (a.1 ∘ st, (a.2 : ℂ) * Complex.I) j)) (fun j => mul_ne_zero (Complex.exp_ne_zero _) (cw_ne j)) ⟨st_inj hst, st_surj hst⟩ (fun a j => ?_) (lo_of_rfr (R := R) fun a ha => ?_))
  · rw [← ds_val hd a.1 a.2 j]
    have e : ((hp χ m + r * a.2 : ℝ) : ℂ) * Complex.I = (hp χ m : ℂ) * Complex.I + ((r * a.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.exp_add]; ring
  · have hf : Continuous fun a : (B → ℝ) × ℝ => (a.1 ∘ st, (a.2 : ℂ) * Complex.I) := by
      refine (continuous_pi fun j => ?_).prodMk (by fun_prop)
      exact (continuous_apply (st j)).comp continuous_fst
    have h0 : (a.1 ∘ st, (a.2 : ℂ) * Complex.I) ∈ Po B ×ˢ Sig m := by
      have := Sp0_sig (s := 1) (by simp) (a := (a.1 ∘ st, a.2)) ⟨fun j => ha.1 (st j), ha.2⟩
      simpa only [one_mul] using this
    have h1 := RFr.comp (f := fun a : (B → ℝ) × ℝ => (a.1 ∘ st, (a.2 : ℂ) * Complex.I)) (x_rfr C H _ h0) hf.continuousAt
    have h2 : ContinuousAt (x ∘ fun a : (B → ℝ) × ℝ => (a.1 ∘ st, (a.2 : ℂ) * Complex.I)) a := ContinuousAt.comp (g := x) (f := fun a : (B → ℝ) × ℝ => (a.1 ∘ st, (a.2 : ℂ) * Complex.I)) (H.lo.at (Po_open.prod (Sig_open m)) h0) hf.continuousAt
    obtain ⟨b1, b2⟩ := rot_rfr C.hR hΦ C.hm (θ := fun a : (B → ℝ) × ℝ => hp χ m + r * a.2) h2 h1 (by fun_prop)
    refine ⟨b1, b2.congr (Eventually.of_forall fun a' => ?_)⟩
    funext j
    show _ * Qr χ m (a'.1 ∘ st, (a'.2 : ℂ) * Complex.I) j = _
    rw [Qr_cw]

theorem per0 (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) {v : B → ℝ} (hv : v ∈ Po B) : x (v, ((s * 0 : ℝ) : ℂ) * Complex.I) = w • rt Φ (hp χ m + r * 0) (x (v ∘ st, ((0 : ℝ) : ℂ) * Complex.I)) := by
  rw [mul_zero, mul_zero, add_zero, Complex.ofReal_zero, zero_mul]
  have h1 := H.at' v hv 0
  have h2 := H.at' (v ∘ st) (fun j => hv (st j)) 0
  rw [Complex.ofReal_zero] at h1 h2
  refine atp_uniq C h1 (atp_nu hst C.ho.pos C.hM C.hω C.hp h2 ?_)
  have h3 := wC_vc cs w (rt Φ (hp χ m) (x (v ∘ st, 0))).1
  rw [rt_hp hΦ, map_neg] at h3
  exact h3.symm

/-- **the period of the base lift** -/
theorem per_x (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hd : Ds χ st r s) :
    ∀ a ∈ Sp0 B m, x (a.1, ((s * a.2 : ℝ) : ℂ) * Complex.I) = w • rt Φ (hp χ m + r * a.2) (x (a.1 ∘ st, (a.2 : ℂ) * Complex.I)) := by
  have l1 := per1 hst (x := x) H hd.abs
  have l2 := per2 hst C hΦ H hd
  have m0 : ((one B, 0) : (B → ℝ) × ℝ) ∈ Sp0 B m := ⟨fun _ => one_pos, by show |(0 : ℝ)| < Am m; rw [abs_zero]; exact Am_pos⟩
  have hfc : Continuous fun v : B → ℝ => ((v, 0) : (B → ℝ) × ℝ) := by fun_prop
  have hsh : Sh cs χ m (fun a : (B → ℝ) × ℝ => Pm χ (a.1, ((s * a.2 : ℝ) : ℂ) * Complex.I)) (fun a => x (a.1, ((s * a.2 : ℝ) : ℂ) * Complex.I)) (fun a => w • rt Φ (hp χ m + r * a.2) (x (a.1 ∘ st, (a.2 : ℂ) * Complex.I))) (one B, 0) := by
    obtain ⟨g, hg⟩ := l1.2 _ m0
    obtain ⟨g', hg'⟩ := l2.2 _ m0
    refine sh_sub (f := fun v : B → ℝ => ((v, 0) : (B → ℝ) × ℝ)) (z := one B) C.hM hfc.continuousAt (l1.at Sp0_open m0) (l2.at Sp0_open m0) ?_ hg hg' ?_
    · exact sp_Pv (one B) (((s * 0 : ℝ) : ℂ) * Complex.I)
    · filter_upwards [hfc.continuousAt.eventually (Sp0_open.mem_nhds m0)] with v hv
      exact per0 hst C hΦ H hv.1
  refine LO.uniq C.hM Sp0_open Sp0_convex.isPreconnected (fun a _ => ?_) l1 l2 m0 hsh
  have h : Sp (fun v : B → ℝ => Pm χ (v, ((s * a.2 : ℝ) : ℂ) * Complex.I)) a.1 := sp_Pv a.1 _
  intro T hT
  have hf : ContinuousAt (fun v : B → ℝ => ((v, a.2) : (B → ℝ) × ℝ)) a.1 := by fun_prop
  exact h T (hf.eventually hT)

omit hst in
theorem RP_open : IsOpen (RP B) := by
  have : RP B = ⋂ j, {t : B → ℂ | 0 < (t j).re} := by ext t; simp [RP]
  rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)

omit hst in
theorem RP_convex : Convex ℝ (RP B) := by
  have : RP B = Set.pi univ fun _ => {z : ℂ | 0 < z.re} := by ext t; simp [RP]
  rw [this]; exact convex_pi fun j _ => convex_halfSpace_re_gt 0

omit hst in
theorem dk_pm {k : ℕ} (v : B → ℝ) (j : B) : (dk χ m k j)⁻¹ * (v j : ℂ) = Pm χ (v, sg m k) j := by
  unfold dk Pm; split_ifs
  · simp
  · rw [← Complex.exp_neg, neg_neg]

omit hst in
/-- the lift of the tube of the end number `k` -/
theorem lo_F (C : Cm cs χ m ω p R ψ Φ) (H : Bs cs χ m p x F) {ρ : B → ℝ} (hρ : ∀ j, 0 < ρ j) {k : ℕ} (hk : k ≤ m) : ∀ u ∈ RP B, ContinuousAt (fun u : B → ℂ => F k fun j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * u j)) u ∧ RFr (χ := χ) (m := m) R (fun u j => (ρ j : ℂ) * u j) (fun u : B → ℂ => F k fun j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * u j)) u := fun u hu => by
  let A : (B → ℂ) → B → ℂ := fun w j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * w j)
  have hA : Continuous A := by unfold A; fun_prop
  have h1 : A u ∈ Uk χ m k := fun j => by
    show 0 < (dk χ m k j * ((dk χ m k j)⁻¹ * ((ρ j : ℂ) * u j))).re
    rw [mul_inv_cancel_left₀ (dk_ne k j), Complex.re_ofReal_mul]; exact mul_pos (hρ j) (hu j)
  refine ⟨ContinuousAt.comp (g := F k) (f := A) ((H.hF k hk).at (Uk_open k) h1) hA.continuousAt, (RFr.comp (f := A) (F_rfr C H hk _ h1) hA.continuousAt).congr (Eventually.of_forall fun u => ?_)⟩
  funext j
  exact mul_inv_cancel_left₀ (dk_ne k j) _

/-- **the period of the tubes of the ends** -/
theorem per_F (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hd : Ds χ st r s) {ρ : B → ℝ} (hρ : ∀ j, 0 < ρ j) (hρs : ∀ j, ρ (st j) = ρ j) {k k' : ℕ} (hk : k ≤ m) (hk' : k' ≤ m) (hkk : (sg m k).im = s * (sg m k').im) :
    ∀ u ∈ RP B, ff cs χ m F ρ k u = oc cs (rt Φ (hp χ m + r * (sg m k').im) (F k' fun j => (dk χ m k' j)⁻¹ * ((ρ j : ℂ) * u (st j)))) := by
  have hrc : ∀ j, (ρ j : ℂ) ≠ 0 := fun j => by exact_mod_cast (hρ j).ne'
  let P : (B → ℂ) → B → ℂ := fun u j => u (st j)
  have hP : Continuous P := continuous_pi fun j => continuous_apply (st j)
  have l1 : LO cs χ m (fun u : B → ℂ => u) (RP B) fun u : B → ℂ => F k fun j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * u j) := by
    have h := lo_diag (lo_of_rfr (R := R) (lo_F C H hρ hk)) (d := fun j => (ρ j : ℂ)⁻¹) fun j => inv_ne_zero (hrc j)
    have e : (fun (u : B → ℂ) j => (ρ j : ℂ)⁻¹ * ((ρ j : ℂ) * u j)) = fun u => u := by funext u j; exact inv_mul_cancel_left₀ (hrc j) _
    rwa [e] at h
  have l2 : LO cs χ m (fun u : B → ℂ => u) (RP B) fun u : B → ℂ => w • rt Φ (hp χ m + r * (sg m k').im) (F k' fun j => (dk χ m k' j)⁻¹ * ((ρ j : ℂ) * P u j)) := by
    refine lo_smul w (lo_perm (c := fun j => Complex.exp (((hp χ m + r * (sg m k').im : ℝ) : ℂ) * Complex.I) * (ρ j : ℂ)) (q := fun u j => Complex.exp (((hp χ m + r * (sg m k').im : ℝ) : ℂ) * Complex.I) * ((ρ j : ℂ) * P u j)) (fun j => mul_ne_zero (Complex.exp_ne_zero _) (hrc j)) ⟨st_inj hst, st_surj hst⟩ (fun a j => (mul_assoc _ _ _).symm) (lo_of_rfr (R := R) fun u hu => ?_))
    obtain ⟨c1, c2⟩ := lo_F C H hρ hk' (P u) fun j => hu (st j)
    exact rot_rfr C.hR hΦ C.hm (θ := fun _ : B → ℂ => hp χ m + r * (sg m k').im) (ContinuousAt.comp (f := P) c1 hP.continuousAt) (RFr.comp (f := P) c2 hP.continuousAt) continuousAt_const
  have hre : Continuous fun v : B → ℝ => fun j => (v j : ℂ) := by fun_prop
  have m0 : (fun j => ((one B j : ℝ) : ℂ)) ∈ RP B := fun j => by simp [one]
  have hid : ∀ (f : (B → ℂ) → B → ℂ) (u : B → ℂ), (f = fun u => u) → Sp f u := fun f u hf T hT z => by
    subst hf
    have h1 := T.hasFDerivAt (x := u)
    have h2 : HasFDerivAt (fun u : B → ℂ => T u) (ContinuousLinearMap.id ℂ (B → ℂ)) u := (hasFDerivAt_id u).congr_of_eventuallyEq hT
    rw [h1.unique h2]; rfl
  have hsp : Sp ((fun u : B → ℂ => u) ∘ fun v : B → ℝ => fun j => (v j : ℂ)) (one B) := fun T hT => sp_Pv (χ := χ) (one B) 0 T (by
    refine hT.mono fun v hv => ?_
    have e : Pm χ (v, 0) = fun j => (v j : ℂ) := by funext j; unfold Pm; simp
    show T (Pm χ (v, 0)) = Pm χ (v, 0)
    rw [e]; exact hv)
  have hrl : ∀ v ∈ Po B, F k (fun j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * (v j : ℂ))) = w • rt Φ (hp χ m + r * (sg m k').im) (F k' fun j => (dk χ m k' j)⁻¹ * ((ρ j : ℂ) * P (fun j => (v j : ℂ)) j)) := fun v hv => by
    have hv1 : (fun j => ρ j * v j) ∈ Po B := fun j => mul_pos (hρ j) (hv j)
    have e1 : (fun j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * (v j : ℂ))) = Pm χ (fun j => ρ j * v j, sg m k) := by
      funext j; rw [← dk_pm]; push_cast; rfl
    have e2 : (fun j => (dk χ m k' j)⁻¹ * ((ρ j : ℂ) * P (fun j => (v j : ℂ)) j)) = Pm χ ((fun j => ρ j * v j) ∘ st, sg m k') := by
      funext j; rw [← dk_pm]; show _ = (dk χ m k' j)⁻¹ * ((ρ (st j) * v (st j) : ℝ) : ℂ); rw [hρs]; push_cast; rfl
    have hz : ∀ k, |((sg m k) - sg m k).im| < Real.pi / 2 := fun k => by rw [sub_self, Complex.zero_im, abs_zero]; positivity
    rw [e1, e2, H.Fx k hk _ hv1 _ (hz k), H.Fx k' hk' ((fun j => ρ j * v j) ∘ st) (fun j => hv1 (st j)) _ (hz k')]
    have h5 := per_x hst C hΦ H hd (fun j => ρ j * v j, (sg m k').im) ⟨hv1, sg_mem hk' (hz k')⟩
    simp only at h5
    rw [← hkk, ← sg_of, ← sg_of] at h5
    exact h5
  have key := LO.uniq C.hM RP_open RP_convex.isPreconnected (fun u _ => hid _ u rfl) l1 l2 m0 (LO.sub (f := fun v : B → ℝ => fun j => (v j : ℂ)) (z := one B) C.hM RP_open RP_open l1 l2 hre.continuousAt m0 m0 hsp ((Po_open.eventually_mem (show one B ∈ Po B from fun _ => one_pos)).mono fun v hv => hrl v hv))
  intro u hu
  unfold ff
  have h6 := key u hu
  rw [show F k (fun j => (dk χ m k j)⁻¹ * ((ρ j : ℂ) * u j)) = _ from h6]
  exact (oc_eq cs).2 ⟨w, rfl⟩

end Per

end BELTM

end Part9

section Part10

open Topology Filter Set

namespace BELTM

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLHREAL (gf_act)

open OBEDGE (tube re2c oCh cCh)

open ORTHM (IsEdgeBasism)

open HREALM (EBm IsRealFormm)

open ODDREAL (cw)

open CLBASE (Po Po_open Po_convex one Sp)

open JOINM

open ENDSM (Pm AtP TDo half_o)

open BASEM

open CLENDS (Kc mem_Kc)

open RAYM (Flm flat_sys)

open RAY (FlatSys ActSys Pos Tb)

open ODDEND (roA RP LinSys Fit lin_sys flS KS BC NrA BELTm)

open NUMM (ep ep_sq I_pow)

open FUSSPL (IsPl Fw dv shk)

open VIII11M (SL SL_trans SL_symm IsPC IsCl)

open PERC (Joint jp jp_iff jp_snd)

open TUBE (Lab RotM)

section Num

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem fw_step (s : ℤ) : (s % 2 = 0 → Fw χ (s + 1) = Fw χ s * χ.prod false ∧ Fw χ (s + 2) = Fw χ (s + 1) * χ.prod true) ∧ (s % 2 = 1 → Fw χ (s + 1) = Fw χ s * χ.prod true ∧ Fw χ (s + 2) = Fw χ (s + 1) * χ.prod false) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have a1 : (s + 1) / 2 = s / 2 := by omega
    have a2 : (s + 1) % 2 = 1 := by omega
    have a3 : (s + 2) / 2 = s / 2 + 1 := by omega
    have a4 : (s + 2) % 2 = 0 := by omega
    unfold Fw
    simp only [a1, a2, a3, a4, h, ite_true, one_ne_zero, ite_false, mul_one, zpow_add_one, true_and, mul_assoc]
  · have a1 : (s + 1) / 2 = s / 2 + 1 := by omega
    have a2 : (s + 1) % 2 = 0 := by omega
    have a3 : (s + 2) / 2 = s / 2 + 1 := by omega
    have a4 : (s + 2) % 2 = 1 := by omega
    unfold Fw
    simp only [a1, a2, a3, a4, h, ite_true, one_ne_zero, ite_false, mul_one, zpow_add_one, and_true, mul_assoc]

open Classical in
/-- the belt relation with its numbers -/
theorem dv_rel {s : ℤ} {k : B} (hk : IsPl χ (s, k)) : dv χ (s, k) + dv χ (s + 2, k) = F16.CoxeterSystem.geometricRepresentation cs (Fw χ (s + 1)) (∑ e, (if IsPl χ (s + 1, e) then cM M e k else 0) • simpleRoot e) := by
  have key : ∀ b : Bool, χ.colour k = b → (∀ e, IsPl χ (s + 1, e) ↔ χ.colour e = !b) → Fw χ (s + 1) = Fw χ s * χ.prod b → Fw χ (s + 2) = Fw χ (s + 1) * χ.prod (!b) →
      dv χ (s, k) + dv χ (s + 2, k) = F16.CoxeterSystem.geometricRepresentation cs (Fw χ (s + 1)) (∑ e, (if IsPl χ (s + 1, e) then cM M e k else 0) • simpleRoot e) := by
    intro b hb he h1 h2
    have e1 : dv χ (s, k) = F16.CoxeterSystem.geometricRepresentation cs (Fw χ (s + 1)) (-simpleRoot k) := by
      show F16.CoxeterSystem.geometricRepresentation cs (Fw χ s) (simpleRoot k) = _
      rw [h1, F16.Glue.geometricRepresentation_mul_apply, map_neg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b)), CLHALF.prod_self cs χ hb, neg_neg]
    have e2 : dv χ (s + 2, k) = F16.CoxeterSystem.geometricRepresentation cs (Fw χ (s + 1)) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod !b) (simpleRoot k)) := by
      show F16.CoxeterSystem.geometricRepresentation cs (Fw χ (s + 2)) (simpleRoot k) = _
      rw [h2, F16.Glue.geometricRepresentation_mul_apply]
    rw [e1, e2, ← map_add]; congr 1
    rw [F51.XwApi.prod_apply]
    have e3 : ∑ e, (if IsPl χ (s + 1, e) then cM M e k else 0) • (simpleRoot e : B →₀ ℝ) = -∑ i with χ.colour i = !b, (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k)) • simpleRoot i := by
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : χ.colour e = !b
      · rw [if_pos ((he e).2 h), if_pos h, F16.Glue.geometricForm_simpleRoot_simpleRoot, ← neg_smul]; congr 1; unfold cM; ring
      · rw [if_neg fun h' => h ((he e).1 h'), if_neg h, zero_smul, neg_zero]
    rw [e3]; abel
  obtain ⟨f1, f2⟩ := fw_step (χ := χ) s
  have hk' : χ.colour k = decide (s % 2 = 1) := hk
  rcases Int.emod_two_eq_zero_or_one s with h | h
  · refine key false (by rw [hk', h]; rfl) (fun e => ?_) (f1 h).1 (f1 h).2
    show χ.colour e = decide ((s + 1) % 2 = 1) ↔ _
    rw [show (s + 1) % 2 = 1 by omega]; simp
  · refine key true (by rw [hk', h]; rfl) (fun e => ?_) (f2 h).1 (f2 h).2
    show χ.colour e = decide ((s + 1) % 2 = 1) ↔ _
    rw [show (s + 1) % 2 = 0 by omega]; simp

/-- **the numbers `c` of a belt flip are `2cos(π/m_ek)`** -/
theorem bc_num {s : ℤ} {c : B → B → ℝ} (h : BC χ s c) {e k : B} (he : IsPl χ (s + 1, e)) (hk : IsPl χ (s, k)) : c e k = cM M e k := by
  have h1 := h.2 k hk
  rw [dv_rel hk] at h1
  have h2 : ∑ e, c e k • dv χ (s + 1, e) = F16.CoxeterSystem.geometricRepresentation cs (Fw χ (s + 1)) (∑ e, c e k • simpleRoot e) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun e _ => (map_smul _ _ _).symm
  rw [h2] at h1
  have h3 := congrArg (F16.CoxeterSystem.geometricRepresentation cs (Fw χ (s + 1))⁻¹) h1
  rw [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at h3
  have h4 : ∀ a : B → ℝ, (∑ i, a i • (simpleRoot i : B →₀ ℝ)) e = a e := fun a => by
    rw [show (∑ j, a j • (simpleRoot j : B →₀ ℝ)) e = ∑ j, (a j • (simpleRoot j : B →₀ ℝ)) e from map_sum (Finsupp.lapply e : (B →₀ ℝ) →ₗ[ℝ] ℝ) (fun j => a j • simpleRoot j) Finset.univ]
    simp [simpleRoot, Finsupp.single_apply]
  have h5 := congrArg (fun v : B →₀ ℝ => v e) h3
  simp only [h4, he, ite_true] at h5
  exact h5.symm

end Num

section Joints

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

variable (hM : IsIrreducible M) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst

theorem jt_sub (s k : ℤ) : Joint χ st m s ∅ ⊆ Joint χ st m (s + k * ((m : ℤ) * χ.order + 2)) ∅ := by
  rintro z ⟨y, h1, h2, h3⟩
  refine ⟨shk χ st m k y, VIII11M.sh_pl' hM χ hst h1 k, ?_, SL_trans hM χ hst (SL_symm hM χ hst ⟨k, rfl⟩) h3⟩
  show y.1 + k * _ = _ ∨ y.1 + k * _ = _ ∧ _ ∨ y.1 + k * _ = _ ∧ _
  rcases h2 with h | ⟨h, -⟩ | ⟨-, h⟩
  · left; rw [h]; ring
  · right; left; exact ⟨by rw [h], fun h => h⟩
  · exact absurd h fun h => h

theorem jt_per (s k : ℤ) : Joint χ st m (s + k * ((m : ℤ) * χ.order + 2)) ∅ = Joint χ st m s ∅ := by
  refine Subset.antisymm ?_ (jt_sub hM hst s k)
  have h := jt_sub (m := m) hM hst (s + k * ((m : ℤ) * χ.order + 2)) (-k)
  have e : s + k * ((m : ℤ) * χ.order + 2) + -k * ((m : ℤ) * χ.order + 2) = s := by ring
  rwa [e] at h

/-- the belt clusters determine the time up to the period -/
theorem jt_eq (hm : 1 ≤ m) (h2 : 2 ≤ Fintype.card B) {s s' : ℤ} (h : Joint χ st m s ∅ = Joint χ st m s' ∅) : ∃ k : ℤ, s' = s + k * ((m : ℤ) * χ.order + 2) := by
  have hL : 4 ≤ (m : ℤ) * χ.order + 2 := by
    have h1 : (2 : ℤ) ≤ χ.order := by exact_mod_cast PERC.two_h hM χ
    have h2 : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have key : ∀ t, (t = s' ∨ t = s' + 1) → ∃ k : ℤ, t = s + k * ((m : ℤ) * χ.order + 2) ∨ t = s + 1 + k * ((m : ℤ) * χ.order + 2) := fun t ht => by
    obtain ⟨i, hi⟩ := ODDEND.col_ex hM χ h2 t
    have h3 : ((t, i) : ℤ × B) ∈ Joint χ st m s ∅ := by
      rw [h]; refine ⟨(t, i), hi, ?_, ⟨0, by unfold shk; simp⟩⟩
      rcases ht with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, fun h => h⟩)
      · exact Or.inl rfl
    obtain ⟨y, -, h4, k, h5⟩ := h3
    have h6 : t = y.1 + k * ((m : ℤ) * χ.order + 2) := congrArg Prod.fst h5
    rcases h4 with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact ⟨k, Or.inr (by rw [h6, h])⟩
    · exact ⟨k, Or.inl (by rw [h6, h])⟩
    · exact absurd h fun h => h
  obtain ⟨k, h3 | h3⟩ := key s' (Or.inl rfl)
  · exact ⟨k, h3⟩
  · exfalso
    set L := (m : ℤ) * χ.order + 2
    obtain ⟨k', h4 | h4⟩ := key (s' + 1) (Or.inr rfl)
    · have h5 : (k' - k) * L = 2 := by linarith
      have h6 : L ∣ 2 := ⟨k' - k, by linarith⟩
      have := Int.le_of_dvd (by norm_num) h6; omega
    · have h5 : (k' - k) * L = 1 := by linarith
      have h6 : L ∣ 1 := ⟨k' - k, by linarith⟩
      have := Int.le_of_dvd (by norm_num) h6; omega

/-- the places of the belt cluster one period later -/
theorem jp_per (ho : Odd m) (s : ℤ) (j : B) : jp χ (s + ((m : ℤ) * χ.order + 2)) ∅ (st j) = shk χ st m 1 (jp χ s ∅ j) := by
  obtain ⟨h1, h2⟩ := (jp_iff χ s ∅ (jp χ s ∅ j)).2 (by rw [jp_snd])
  have e : (shk χ st m 1 (jp χ s ∅ j)).2 = st j := by
    unfold shk; simp [Nat.not_even_iff_odd.2 ho, jp_snd]
  have h3 := (jp_iff χ (s + ((m : ℤ) * χ.order + 2)) ∅ (shk χ st m 1 (jp χ s ∅ j))).1 ⟨VIII11M.sh_pl' hM χ hst h1 1, by
    show (jp χ s ∅ j).1 + 1 * _ = _ ∨ (jp χ s ∅ j).1 + 1 * _ = _ ∧ _ ∨ (jp χ s ∅ j).1 + 1 * _ = _ ∧ _
    rcases h2 with h | ⟨h, -⟩ | ⟨-, h⟩
    · left; rw [h]; ring
    · right; left; exact ⟨by rw [h]; ring, fun h => h⟩
    · exact absurd h fun h => h⟩
  rw [e] at h3; exact h3.symm

end Joints

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {ψ : (B → ℝ) → B → ℝ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

variable {X₀ : Reg cs → B → ℂ} {x : (B → ℝ) × ℂ → Reg cs} {F : ℕ → (B → ℂ) → Reg cs} {st : B → B} {ρ : B → ℝ} {Q : ℝ → Orb cs → Orb cs}

/-- the data of `R` for a given real form -/
theorem cm_of (hM : IsIrreducible M) (ho : Odd m) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) (hR : IsRealFormm cs χ m R) (hRe : FLOWM.SpanOn cs (cw χ m) p R) : ∃ ψ X₀ Φ, Cm cs χ m ω p R ψ Φ ∧ FLOWM.IsFlowm cs χ m X₀ Φ := by
  obtain ⟨X, Φ, -, -, hΦ, hmo⟩ := FLOWM.unitProof_FLOWM B W M cs hM χ m ho.pos ω hω p hp (cw χ m) cw_ne R hR hRe
  obtain ⟨ψ, b1, b2, b3, b4⟩ := ORTHM.PP_symm cs ho.pos hM hω hp
  refine ⟨ψ, X, Φ, ⟨⟨hM, hR, hΦ.1, hΦ.2.1, hmo⟩, ho, hω, hp, fun e he i => (hRe e he _).2 ⟨Pi.single i 1, Eventually.of_forall fun z => ?_⟩, fun v hv => ⟨b3 v hv, (b1 v fun j => (hv j).le).2⟩, fun v hv => (b4 v hv).continuousAt⟩, hΦ⟩
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  simp

/-- the belt map of the time `s` -/
noncomputable def fs (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (F : ℕ → (B → ℂ) → Reg cs) (ρ : B → ℝ) (Q : ℝ → Orb cs → Orb cs) (s : ℤ) (u : B → ℂ) : Orb cs :=
  Q ((((m : ℤ) * (s / 2) : ℤ) : ℝ) * Real.pi) (ff cs χ m F ρ (if s % 2 = 0 then 0 else m) u)

theorem fs_fl (C : Cm cs χ m ω p R ψ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) (hQ : ActSys (Flm cs χ m R) roA Q) (s : ℤ) : ∀ u ∈ RP B, Flm cs χ m R (fs cs χ m F ρ Q s) u :=
  rot_int (lin_sys C.hR) hQ (ff_fl C H hρ (by split_ifs <;> omega)) _

theorem q_per (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e)) (n : ℕ) (y : Orb cs) : Q ((n : ℝ) * (2 * hp χ m)) y = y := by
  obtain ⟨e, rfl⟩ := oc_surj cs y
  rw [hQe]; congr 1
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, rt_zero hΦ]
  | succ n ih =>
    have e1 : ((n + 1 : ℕ) : ℝ) * (2 * hp χ m) = (n : ℝ) * (2 * hp χ m) + (hp χ m + hp χ m) := by push_cast; ring
    rw [e1, rt_add hΦ, rt_add hΦ (hp χ m), rt_per hΦ, ih]

/-- **the period of the belt maps** -/
theorem fs_per (C : Cm cs χ m ω p R ψ Φ) (hΦ : FLOWM.IsFlowm cs χ m X₀ Φ) (H : Bs cs χ m p x F) (hρ : ∀ j, 0 < ρ j) (hQ : ActSys (Flm cs χ m R) roA Q) (hQe : ∀ t e, Q t (oc cs e) = oc cs (rt Φ t e))
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hρs : ∀ j, ρ (st j) = ρ j) (s : ℤ) :
    ∀ u ∈ RP B, fs cs χ m F ρ Q (s + ((m : ℤ) * χ.order + 2)) u = fs cs χ m F ρ Q s fun j => u (st j) := fun u hu => by
  have hcol := st_col C.hM hst
  obtain ⟨b, hb⟩ := C.ho
  have hbR : (m : ℝ) = 2 * b + 1 := by rw [hb]; push_cast; ring
  have hq := q_per (Q := Q) hΦ hQe (b + 1)
  have key : ∀ (k k' : ℕ) (r σ : ℝ), Ds χ st r σ → k ≤ m → k' ≤ m → (sg m k).im = σ * (sg m k').im → ff cs χ m F ρ k u = Q (hp χ m + r * (sg m k').im) (ff cs χ m F ρ k' fun j => u (st j)) := fun k k' r σ hd hk hk' hkk => by
    rw [per_F hst C hΦ H hd hρ hρs hk hk' hkk u hu]; unfold ff; rw [hQe]
  have fin : ∀ (t t' : ℝ) (y : Orb cs), t = t' + ((b + 1 : ℕ) : ℝ) * (2 * hp χ m) → Q t y = Q t' y := fun t t' y h => by rw [h, hQ.Cadd, hq]
  by_cases he : Even χ.order
  · have hd : Ds χ st 0 1 := Or.inl ⟨rfl, rfl, fun i => by rw [hcol, if_pos he]⟩
    obtain ⟨a, ha⟩ := he
    have e1 : (s + ((m : ℤ) * χ.order + 2)) % 2 = s % 2 := by
      have : (m : ℤ) * χ.order + 2 = 2 * (m * a + 1) := by rw [ha]; push_cast; ring
      rw [this]; omega
    have e2 : (s + ((m : ℤ) * χ.order + 2)) / 2 = s / 2 + (m * a + 1) := by
      have : (m : ℤ) * χ.order + 2 = 2 * (m * a + 1) := by rw [ha]; push_cast; ring
      rw [this]; omega
    unfold fs
    rw [e1, e2, key _ (if s % 2 = 0 then 0 else m) 0 1 hd (by split_ifs <;> omega) (by split_ifs <;> omega) (by rw [one_mul]), ← hQ.Cadd]
    refine fin _ _ _ ?_
    unfold hp; rw [ha]; push_cast; rw [hbR]; ring
  · have hd : Ds χ st (-1) (-1) := Or.inr ⟨rfl, rfl, fun i => by rw [hcol, if_neg he]⟩
    obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.1 he
    obtain ⟨l, hl⟩ : ∃ l : ℤ, (m : ℤ) * χ.order + 2 = 2 * l + 1 := ⟨m * a + b + 1, by rw [ha, hb]; push_cast; ring⟩
    have hlR : (m : ℝ) * χ.order + 2 = 2 * l + 1 := by exact_mod_cast hl
    rw [hl]
    rcases Int.emod_two_eq_zero_or_one s with h | h
    · have e1 : (s + (2 * l + 1)) % 2 = 1 := by omega
      have e2 : (s + (2 * l + 1)) / 2 = s / 2 + l := by omega
      unfold fs
      rw [e1, e2, h, if_neg one_ne_zero, if_pos rfl, key m 0 (-1) (-1) hd le_rfl (Nat.zero_le m) (by rw [sg_im0, sg_imm]; ring), ← hQ.Cadd]
      refine fin _ _ _ ?_
      unfold hp; rw [hlR, sg_im0]; push_cast; rw [hbR]; ring
    · have e1 : (s + (2 * l + 1)) % 2 = 0 := by omega
      have e2 : (s + (2 * l + 1)) / 2 = s / 2 + l + 1 := by omega
      unfold fs
      rw [e1, e2, h, if_neg one_ne_zero, if_pos rfl, key 0 m (-1) (-1) hd (Nat.zero_le m) le_rfl (by rw [sg_im0, sg_imm]; ring), ← hQ.Cadd]
      refine fin _ _ _ ?_
      unfold hp; rw [hlR, sg_imm]; push_cast; rw [hbR]; ring

/-- **the fits of the belt maps** -/
theorem fs_fit (hQ : ActSys (Flm cs χ m R) roA Q) (hw : Fit Q 1 (Kc χ false) (cM M) (ff cs χ m F ρ 0) (ff cs χ m F ρ m)) (hb : Fit Q 1 (Kc χ true) (cM M) (ff cs χ m F ρ m) fun w => Q (((m : ℤ) : ℝ) * Real.pi) (ff cs χ m F ρ 0 w)) (s : ℤ) :
    Fit Q 1 (Kc χ (decide (s % 2 = 1))) (cM M) (fs cs χ m F ρ Q s) (fs cs χ m F ρ Q (s + 1)) := by
  rcases Int.emod_two_eq_zero_or_one s with h | h
  · have e1 : (s + 1) % 2 = 1 := by omega
    have e2 : (s + 1) / 2 = s / 2 := by omega
    have h1 := fit_rot hQ hw ((((m : ℤ) * (s / 2) : ℤ) : ℝ) * Real.pi)
    unfold fs
    simp only [e1, e2, h, ite_true, one_ne_zero, ite_false, zero_ne_one, decide_false]
    exact h1
  · have e1 : (s + 1) % 2 = 0 := by omega
    have e2 : (s + 1) / 2 = s / 2 + 1 := by omega
    have h1 := fit_rot hQ hb ((((m : ℤ) * (s / 2) : ℤ) : ℝ) * Real.pi)
    unfold fs
    simp only [e1, e2, h, ite_true, one_ne_zero, ite_false, decide_true]
    refine fun w hw => (h1 w hw).trans ?_
    unfold ODDEND.hat
    refine congrArg (Q _) ?_
    show Q _ (Q _ _) = Q _ _
    rw [← hQ.Cadd]
    exact congrArg (fun t => Q t _) (by push_cast; ring)

end Main

end BELTM

end Part10
