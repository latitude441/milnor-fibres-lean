/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AlRfOut
public import Library.MilnorTools.CommZero
public import Library.MilnorTools.TubeOfFlat

@[expose] public section

/-!
# The ends of the family `P(v, σ)` at an odd level

HAND PROOF. Let `m` be odd and let `c` be one of the two colours. The star is the set where all positive roots, except the simple roots of the colour `c`, have a positive real part. (1) `half_o`: the half turn through the mirror `j` takes the edge function `p_k` to `p_k ± i d_jk p_j` with real `d_jk`, which is 0 for nodes of one colour. (2) `ext_k`: so for `k` of the colour `c` the function `p_k` has the same continuation on both sides of each mirror of this colour. It is bounded, so it extends to a holomorphic invariant function on the star, and this function is 0 on the mirror `H_k`. (3) `div_step`: if the extension is `α_k^(i+1) v` with `i < m`, the second order equation in the direction `α_k` gives `(i+1)(i-m) v = α_k Q` with a holomorphic `Q`; so `v = 0` on `H_k` and one more factor `α_k` can be divided out. So `p_k = α_k^(m+1) u_k` (`ext_u`). (4) `nf_ex`: for `i` of the other colour `p_i - ∑ (d_ki/π) p_k log α_k` is invariant in the same sense, so it extends to a holomorphic function `H_i`. (5) `jac`: the Jacobian matrix of the `p_j` is a triangular matrix with the determinant `∏ α_k^m` times a matrix `L`. The Jacobian determinant is a constant `C ≠ 0` times the product of the `m`-th powers of all positive roots, so `det L` is `C` times the product over the roots that are not 0 on the star; so `det L ≠ 0`. (6) The coordinates `Φ` are `Φ_k = α_k u_k^(1/(m+1))` and `Φ_i = H_i - ∑ d_ki/((m+1)π) α_k^(m+1) u_k log u_k`. At a point of the open face `u_k > 0`: it is `≥ 0` as a limit from the chamber, and not 0 by (5) (`face_Gd`). There the derivative of `Φ` is invertible, by (5) (`ph_inv`). (7) `fg_sol`: with a logarithm `t_k` of `Φ_k^(m+1)`, the functions `Φ_k^(m+1)` and `Φ_i + ∑ d_ki/((m+1)π) Φ_k^(m+1) log Φ_k^(m+1)` are flat. On a dense set a product of reflections of the colour `c` carries the point into the tube, and there the functions are linear combinations of the `p_j` with locally constant coefficients; the equations then hold everywhere by continuity (`sol_dense`). (8) `lift_ex`, `joint_nf`: if the `t_k` have very negative real parts and bounded imaginary parts, the terms `e^(t_k/(m+1))` and `e^(t_k) t_k` are small. So the local inverse of `Φ` at a point of the face gives a holomorphic family of regular points at which a frame of flat functions has the values `e^(t_k)` and `t_i`; for real `t` the point is in the open chamber and the frame is `p`. (9) `end_minus`: put `t_k = σ + log v_k` at the white nodes. (10) `end_plus`: put `t_k = -σ + log v_k` at the black nodes and multiply the point by `e^(2σ/(mh+2))`. Flat functions are homogeneous of degree `(mh+2)/2`, also for small complex exponents (`hom_ev`), so the values become `v_k` at the black nodes and `e^σ v_i` at the white nodes.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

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

section Nfm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the numbers of the half turns at an odd level: through `D_j^±` the function `p_k` goes to `p_k ± i d_jk p_j`, `d_jk` real -/
structure TDo (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) : Prop where
  turn : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurnm cs χ m s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)
  col : ∀ j k, χ.colour j = χ.colour k → d j k = 0

/-- the numbers of the half turns exist -/
theorem half_o (hm : 1 ≤ m) (ho : Odd m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) : ∃ q d, EBm cs χ m ω p q ∧ TDo cs χ m p d := by
  obtain ⟨q, E⟩ := HREALM.ex_model' cs hm hM hω hp
  obtain ⟨a, ha, hb, hc, hd, -⟩ := ODDREAL.unitProof_ODDREAL B W M cs hM χ m hm ω hω p hp
  have h1 : ∀ j k, a j k = Complex.I * ((a j k).im : ℂ) := fun j k => by
    have h2 := hc j k
    rw [ho.neg_one_pow, neg_one_mul] at h2
    have h3 : (a j k).re = 0 := by
      have := congrArg Complex.re h2
      rw [Complex.conj_re, Complex.neg_re] at this; linarith
    apply Complex.ext <;> simp [h3]
  refine ⟨q, fun j k => (a j k).im, E, ⟨fun s hs j k => ?_, fun j k h => ?_⟩⟩
  · rcases hs with rfl | rfl
    · refine HREALM.turn_congr cs χ m (ha j k).1 (fun z _ => rfl) fun z _ => ?_
      show p k z + _ = p k z + a j k * p j z
      rw [h1 j k]; push_cast; simp
    · refine HREALM.turn_congr cs χ m (ha j k).2 (fun z _ => rfl) fun z _ => ?_
      show p k z + _ = p k z + (starRingEnd ℂ) (a j k) * p j z
      rw [hc j k, ho.neg_one_pow, h1 j k]; push_cast; simp
  · by_cases hjk : j = k
    · subst hjk
      have h2 := hb j
      rw [(ho.add_one).neg_one_pow, add_eq_left] at h2
      rw [h2, Complex.zero_im]
    · rw [hd j k hjk (F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hjk h), Complex.zero_im]

/-- `p_k` extends to the star, and it is invariant -/
theorem ext_k (E : EBm cs χ m ω p q) (D : TDo cs χ m p d) {k : B} (hk : k ∈ Kc χ c) :
    ∃ F : (B → ℂ) → ℂ, AnalyticOnNhd ℂ F (Star cs χ c) ∧ (∀ z ∈ tube M, F z = p k z) ∧ ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, F (wC cs (cs.simple l) z) = F z := by
  refine inv_ext cs χ c (fun z hz => ((E.bv k).1 z hz).1) (fun l hl s hs => ?_) fun z₀ hz₀ _ => ?_
  · obtain ⟨F, h1, h2, h3⟩ := D.turn s hs l k
    refine ⟨F, fun z hz => (h1 z hz).1, h2, fun z hz hz' => ?_⟩
    rw [← wa_eq] at hz' ⊢
    rw [← h3 z hz hz', D.col _ _ (((mem_Kc cs χ c).1 hl).trans ((mem_Kc cs χ c).1 hk).symm)]
    simp
  · exact bd_of_cont (fun z => ‖p k z‖) (((E.bv k).2 z₀ hz₀).norm.mono subset_closure) fun z _ => le_rfl

/-- the extension of `p_k` is zero on the mirror `H_k` -/
theorem ext_zero (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {k : B} (hk : k ∈ Kc χ c) {F : (B → ℂ) → ℂ} (h1 : AnalyticOnNhd ℂ F (Star cs χ c)) (h2 : ∀ z ∈ tube M, F z = p k z)
    (h3 : ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, F (wC cs (cs.simple l) z) = F z) {z : B → ℂ} (hz : z ∈ Star cs χ c) (h0 : al M k z = 0) : F z = 0 := by
  have hJ := Jn_sub cs χ c z
  have hy := Star_rf cs χ c hJ hz
  have hcl : rf M (Jn χ c z) z ∈ closure (tube M) := by
    rw [CLBOUND.closure_tube cs χ hM]
    intro j
    by_cases hj : j ∈ Kc χ c
    · by_cases hJ' : j ∈ Jn χ c z
      · have := al_rf_in cs χ c hJ hJ' z
        change 0 ≤ (al M j _).re
        rw [this, Complex.neg_re]; linarith [((mem_Jn cs χ c).1 hJ').2]
      · have := al_rf_out cs χ c hJ hj hJ' z
        change 0 ≤ (al M j _).re
        rw [this]; exact not_lt.1 fun h' => hJ' ((mem_Jn cs χ c).2 ⟨hj, h'⟩)
    · exact (Star_out cs χ c hy hj).le
  have h4 : al M k (rf M (Jn χ c z) z) = 0 := by
    by_cases hJ' : k ∈ Jn χ c z
    · rw [al_rf_in cs χ c hJ hJ', h0, neg_zero]
    · rw [al_rf_out cs χ c hJ hk hJ', h0]
  rw [← inv_rf cs χ c h3 hJ hz, cl_eq cs χ c h1 (E.bv k).2 h2 hy hcl]
  exact BOUNDM.wall_zero cs χ m hM hω (E.bv k) (fun x hx hx0 => by rw [E.re k x hx, E.wall k x hx hx0, Complex.ofReal_zero]) _ hcl h4

/-- **the order of vanishing**: if the extension `F` of `p_k` is `(α_k, z)^(i+1) v` with `i < m`, then `v = 0` on the mirror `H_k` (the second order equation in the direction `α_k`) -/
theorem div_step (E : EBm cs χ m ω p q) {k : B} (hk : k ∈ Kc χ c) {F v : (B → ℂ) → ℂ} {i : ℕ} (hi : i < m) (h2 : ∀ z ∈ tube M, F z = p k z) (v1 : AnalyticOnNhd ℂ v (Star cs χ c))
    (hv : ∀ z ∈ Star cs χ c, F z = al M k z ^ (i + 1) * v z) {z : B → ℂ} (hz : z ∈ Star cs χ c) (h0 : al M k z = 0) : v z = 0 := by
  classical
  set e : B → ℂ := cv (simpleRoot k) with he
  have hee : al M k e = 1 := al_self k
  set Dv : (B → ℂ) → ℂ := fun z => fderiv ℂ v z e with hDv
  have Dv1 : AnalyticOnNhd ℂ Dv (Star cs χ c) := fun z hz => fd_an (v1 z hz) e
  set DDv : (B → ℂ) → ℂ := fun z => fderiv ℂ Dv z e with hDDv
  have DDv1 : AnalyticOnNhd ℂ DDv (Star cs χ c) := fun z hz => fd_an (Dv1 z hz) e
  set S := PR cs \ (Kc χ c).image (fun k => (simpleRoot k : B →₀ ℝ)) with hS
  let Q : (B → ℂ) → ℂ := fun z => (m : ℂ) * Dv z - 2 * ((i : ℂ) + 1) * Dv z - al M k z * DDv z +
    (m : ℂ) * ∑ b ∈ S, pr M b e * pr M b e / pr M b z * (((i : ℂ) + 1) * al M k (cv b) * v z + al M k z * fderiv ℂ v z (cv b))
  have hreg : ∀ z ∈ Star cs χ c, ∀ b ∈ S, pr M b z ≠ 0 := fun z hz b hb h => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
    have h3 := (mem_Star cs χ c).1 hz b h1 fun l hl hle => h2 (Finset.mem_image.2 ⟨l, hl, hle.symm⟩)
    rw [h] at h3; exact lt_irrefl _ h3
  have Q1 : AnalyticOnNhd ℂ Q (Star cs χ c) := fun z hz =>
    (((analyticAt_const.mul (Dv1 z hz)).sub (analyticAt_const.mul (Dv1 z hz))).sub (((al M k).analyticAt z).mul (DDv1 z hz))).add (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun b hb =>
      (analyticAt_const.div ((pr M b).analyticAt z) (hreg z hz b hb)).mul ((analyticAt_const.mul (v1 z hz)).add (((al M k).analyticAt z).mul (fd_an (v1 z hz) _)))))
  have key : ∀ z ∈ tube M, ((i : ℂ) + 1) * ((i : ℂ) - m) * v z = al M k z * Q z := fun z hz => by
    have hzS := tube_Star cs χ c hz
    have ha : al M k z ≠ 0 := al_ne hz k
    have hal : ∀ z, HasFDerivAt (fun z => al M k z) (al M k) z := fun z => (al M k).hasFDerivAt
    have d1 : ∀ w ∈ tube M, ∀ x, fderiv ℂ (p k) w x = ((i : ℂ) + 1) * al M k w ^ i * al M k x * v w + al M k w ^ (i + 1) * fderiv ℂ v w x := fun w hw x => by
      have h1 := ((hal w).pow (i + 1)).mul (v1 w (tube_Star cs χ c hw)).differentiableAt.hasFDerivAt
      have h3 : p k =ᶠ[𝓝 w] (fun z => al M k z ^ (i + 1)) * v := by
        filter_upwards [(OBEDGE.isOpen_tube).mem_nhds hw] with y hy
        rw [← h2 y hy, hv y (tube_Star cs χ c hy)]; rfl
      rw [h3.fderiv_eq, h1.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.pow_apply, Nat.add_sub_cancel, nsmul_eq_mul]
      push_cast; ring
    have d2 : al M k z * fderiv ℂ (fun w => fderiv ℂ (p k) w e) z e = ((i : ℂ) + 1) * i * al M k z ^ i * v z + 2 * ((i : ℂ) + 1) * al M k z ^ (i + 1) * Dv z + al M k z ^ (i + 2) * DDv z := by
      have h1 : (fun w => fderiv ℂ (p k) w e) =ᶠ[𝓝 z] fun w => ((i : ℂ) + 1) * (al M k w ^ i * v w) + al M k w ^ (i + 1) * Dv w := by
        filter_upwards [(OBEDGE.isOpen_tube).mem_nhds hz] with y hy
        rw [d1 y hy e, hee]; ring
      have h3 := ((((hal z).pow i).mul (v1 z hzS).differentiableAt.hasFDerivAt).const_mul ((i : ℂ) + 1)).add (((hal z).pow (i + 1)).mul (Dv1 z hzS).differentiableAt.hasFDerivAt)
      have h4 : fderiv ℂ (fun w => ((i : ℂ) + 1) * (al M k w ^ i * v w) + al M k w ^ (i + 1) * Dv w) z e = _ := congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L e) h3.fderiv
      rw [h1.fderiv_eq, h4]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.pow_apply, Nat.add_sub_cancel, nsmul_eq_mul, hee]
      change al M k z * (((i : ℂ) + 1) * (al M k z ^ i * Dv z + v z * (↑i * al M k z ^ (i - 1) * 1)) + (al M k z ^ (i + 1) * DDv z + Dv z * (↑(i + 1) * al M k z ^ i * 1))) = _
      have h5 : al M k z * ((i : ℂ) * al M k z ^ (i - 1)) = i * al M k z ^ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h; simp
        · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel h]
      push_cast
      linear_combination (((i : ℂ) + 1) * v z) * h5
    have h3 := ((HREALM.isSol_iff cs χ m).1 ((E.bv k).1 z hz)).2.self_of_nhds.1 e e
    rw [← Finset.mul_sum] at h3
    have h4 : ∑ b ∈ PR cs, pr M b e * pr M b e / pr M b z * fderiv ℂ (p k) z (cv b) = 1 / al M k z * fderiv ℂ (p k) z e + ∑ b ∈ S, pr M b e * pr M b e / pr M b z * fderiv ℂ (p k) z (cv b) := by
      have h5 : (Kc χ c).image (fun k => (simpleRoot k : B →₀ ℝ)) ⊆ PR cs := fun b hb => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hb; exact simple_PR cs k
      rw [← Finset.sum_sdiff h5, add_comm, Finset.sum_image fun a _ b _ h => CLENDS.simple_inj h]
      congr 1
      rw [Finset.sum_eq_single_of_mem k hk fun l hl hlk => ?_]
      · show al M k e * al M k e / al M k z * _ = _
        rw [hee, mul_one]
      · have h6 : pr M (simpleRoot l) e = 0 := al_K cs χ c hl hk hlk
        rw [h6]; ring
    rw [h4] at h3
    have h5 : ∑ b ∈ S, pr M b e * pr M b e / pr M b z * fderiv ℂ (p k) z (cv b) = al M k z ^ i * ∑ b ∈ S, pr M b e * pr M b e / pr M b z * (((i : ℂ) + 1) * al M k (cv b) * v z + al M k z * fderiv ℂ v z (cv b)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [d1 z hz (cv b), pow_succ]; ring
    rw [h5, d1 z hz e, hee] at h3
    have h6 : al M k z ^ i ≠ 0 := pow_ne_zero _ ha
    refine mul_left_cancel₀ h6 ?_
    have h7 := d2
    rw [h3] at h7
    have h8 : al M k z * (1 / al M k z) = 1 := mul_one_div_cancel ha
    show al M k z ^ i * (((i : ℂ) + 1) * ((i : ℂ) - m) * v z) = al M k z ^ i * (al M k z * ((m : ℂ) * Dv z - 2 * ((i : ℂ) + 1) * Dv z - al M k z * DDv z + (m : ℂ) * ∑ b ∈ S, pr M b e * pr M b e / pr M b z * (((i : ℂ) + 1) * al M k (cv b) * v z + al M k z * fderiv ℂ v z (cv b))))
    linear_combination -h7 + (m : ℂ) * (((i : ℂ) + 1) * al M k z ^ i * v z + al M k z ^ (i + 1) * Dv z) * h8
  have h1 := star_eqOn cs χ c (F := fun z => ((i : ℂ) + 1) * ((i : ℂ) - m) * v z) (G := fun z => al M k z * Q z) (fun z hz => analyticAt_const.mul (v1 z hz)) (fun z hz => ((al M k).analyticAt z).mul (Q1 z hz)) key z hz
  simp only [h0, zero_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left (mul_ne_zero ?_ (sub_ne_zero.2 ?_))
  · exact_mod_cast Nat.succ_ne_zero i
  · exact_mod_cast hi.ne

theorem al_pow_sj (ho : Odd m) {k l : B} (hk : k ∈ Kc χ c) (hl : l ∈ Kc χ c) (z : B → ℂ) : al M l (wC cs (cs.simple k) z) ^ (m + 1) = al M l z ^ (m + 1) := by
  by_cases h : l = k
  · subst h; rw [show al M l (wC cs (cs.simple l) z) = -al M l z from pr_sj_self cs l z, (ho.add_one).neg_pow]
  · rw [al_sj cs χ c hk hl h]

/-- `p_k = (α_k, z)^(m+1) u_k` -/
theorem ext_u (ho : Odd m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (D : TDo cs χ m p d) {k : B} (hk : k ∈ Kc χ c) :
    ∃ u : (B → ℂ) → ℂ, AnalyticOnNhd ℂ u (Star cs χ c) ∧ (∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, u (wC cs (cs.simple l) z) = u z) ∧ ∀ z ∈ tube M, p k z = al M k z ^ (m + 1) * u z := by
  obtain ⟨F, h1, h2, h3⟩ := ext_k cs χ c E D hk
  have h4 : ∀ i ≤ m, ∃ v : (B → ℂ) → ℂ, AnalyticOnNhd ℂ v (Star cs χ c) ∧ ∀ z ∈ Star cs χ c, F z = al M k z ^ (i + 1) * v z := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨v, v1, v2⟩ := divide (isOpen_Star cs χ c) (al_self (M := M) k) h1 fun z hz h0 => ext_zero cs χ c hM hω E hk h1 h2 h3 hz h0
      exact ⟨v, v1, fun z hz => by rw [v2 z hz]; ring⟩
    | succ i ih =>
      intro hi
      obtain ⟨v, v1, v2⟩ := ih (by omega)
      obtain ⟨w, w1, w2⟩ := divide (isOpen_Star cs χ c) (al_self (M := M) k) v1 fun z hz h0 => div_step cs χ c E hk (by omega) h2 v1 v2 hz h0
      exact ⟨w, w1, fun z hz => by rw [v2 z hz, w2 z hz]; ring⟩
  obtain ⟨u, u1, u2⟩ := h4 m le_rfl
  refine ⟨u, u1, fun l hl => star_eqOn cs χ c (F := fun z => u (wC cs (cs.simple l) z)) (fun z hz => (u1 _ (Star_sj cs χ c hl hz)).comp ((wC cs (cs.simple l)).analyticAt z)) u1 fun z hz => ?_, fun z hz => by rw [← h2 z hz, u2 z (tube_Star cs χ c hz)]⟩
  have hzS := tube_Star cs χ c hz
  have h5 := h3 l hl z hzS
  rw [u2 _ (Star_sj cs χ c hl hzS), u2 z hzS, al_pow_sj cs χ c ho hl hk] at h5
  exact mul_left_cancel₀ (pow_ne_zero _ (al_ne hz k)) h5

/-- **the normal form at an odd level** -/
structure NFm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (c : Bool) (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) : Prop where
  od : Odd m
  ua : ∀ k ∈ Kc χ c, AnalyticOnNhd ℂ (u k) (Star cs χ c)
  ui : ∀ k ∈ Kc χ c, ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, u k (wC cs (cs.simple l) z) = u k z
  ha : ∀ i, i ∉ Kc χ c → AnalyticOnNhd ℂ (H i) (Star cs χ c)
  hi : ∀ i, i ∉ Kc χ c → ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, H i (wC cs (cs.simple l) z) = H i z
  pk : ∀ k ∈ Kc χ c, ∀ z ∈ tube M, p k z = pr M (simpleRoot k) z ^ (m + 1) * u k z
  pi : ∀ i, i ∉ Kc χ c → ∀ z ∈ tube M, p i z = H i z + ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (pr M (simpleRoot k) z))

theorem ext_h (E : EBm cs χ m ω p q) (D : TDo cs χ m p d) {u : B → (B → ℂ) → ℂ} (hu : ∀ k ∈ Kc χ c, AnalyticOnNhd ℂ (u k) (Star cs χ c)) (hpu : ∀ k ∈ Kc χ c, ∀ z ∈ tube M, p k z = al M k z ^ 2 * u k z) (i : B) :
    ∃ F : (B → ℂ) → ℂ, AnalyticOnNhd ℂ F (Star cs χ c) ∧ (∀ z ∈ tube M, F z = p i z - ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (al M k z))) ∧ ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, F (wC cs (cs.simple l) z) = F z := by
  have hlog : ∀ k, ∀ z, al M k z ∈ Complex.slitPlane → AnalyticAt ℂ (fun z => Complex.log (al M k z)) z := fun k z hz => ((al M k).analyticAt z).clog hz
  refine inv_ext cs χ c (fun z hz => ?_) (fun l hl s hs => ?_) fun z₀ hz₀ hz₀S => ?_
  · refine ((E.bv i).1 z hz).1.sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((E.bv k).1 z hz).1.mul (hlog k z (Or.inl (hz k)))))
  · choose F h1 h2 h3 using fun j => D.turn s hs l j
    refine ⟨fun z => F i z - ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (F k z * Complex.log (al M k z)), fun z hz => ?_, fun z hz hzD => ?_, fun z hz hzD => ?_⟩
    · obtain ⟨h4, h5⟩ := Dj_al cs hz
      refine (h1 i z hz).1.sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul ((h1 k z hz).1.mul (hlog k z ?_)))
      by_cases hkl : k = l
      · subst hkl; exact Or.inr fun h => by rw [h, mul_zero] at h5; exact lt_irrefl _ h5
      · exact Or.inl (h4 k hkl)
    · simp only [h2 _ z hz hzD]
    · have h4 : ∀ j, F j (wC cs (cs.simple l) z) = p j z + s * Complex.I * d l j * p l z := fun j => by
        rw [← wa_eq] at hzD ⊢; exact (h3 j z hz hzD).symm
      have h5 : al M l (wC cs (cs.simple l) z) = -al M l z := pr_sj_self cs l z
      have h6 := (Dj_al cs hzD).2
      rw [h5] at h6
      have h7 : ∀ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (F k (wC cs (cs.simple l) z) * Complex.log (al M k (wC cs (cs.simple l) z))) =
          ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (al M k z)) + if k = l then s * Complex.I * d l i * p l z else 0 := fun k hk => by
        rw [h4 k, D.col _ _ (((mem_Kc cs χ c).1 hl).trans ((mem_Kc cs χ c).1 hk).symm)]
        split_ifs with hkl
        · subst hkl
          rw [h5, log_neg hs h6]
          have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          push_cast; field_simp; ring
        · rw [al_sj cs χ c hl hk hkl]; push_cast; ring
      simp only []
      rw [Finset.sum_congr rfl h7, Finset.sum_add_distrib, Finset.sum_ite_eq' (Kc χ c) l, ite_eq_left hl, h4 i]
      ring
  · refine bd_of_cont (fun z => ‖p i z‖ + ∑ k ∈ Kc χ c, |d k i / Real.pi| * (‖u k z‖ * (‖al M k z‖ ^ 3 + ‖al M k z‖ + Real.pi * ‖al M k z‖ ^ 2))) ?_ fun z hz => ?_
    · refine (((E.bv i).2 z₀ hz₀).norm.mono subset_closure).add (ContinuousAt.continuousWithinAt ?_)
      refine tendsto_finsetSum _ fun k hk => ?_
      have h1 := (hu k hk z₀ hz₀S).continuousAt.norm
      have h2 : Continuous fun z => ‖al M k z‖ ^ 3 + ‖al M k z‖ + Real.pi * ‖al M k z‖ ^ 2 := by fun_prop
      exact (h1.mul h2.continuousAt).const_mul _
    · refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hpu k hk z hz, show al M k z ^ 2 * u k z * Complex.log (al M k z) = u k z * (al M k z ^ 2 * Complex.log (al M k z)) by ring, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sq_log_bound _) (norm_nonneg _)) (abs_nonneg _)

theorem nf_ex (ho : Odd m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (D : TDo cs χ m p d) : ∃ u H, NFm cs χ m c p d u H := by
  choose! u u1 u2 u3 using fun k (hk : k ∈ Kc χ c) => ext_u cs χ c ho hM hω E D hk
  have hm : 1 ≤ m := ho.pos
  choose H h1 h2 h3 using ext_h cs χ c (u := fun k z => al M k z ^ (m - 1) * u k z) E D (fun k hk z hz => (((al M k).analyticAt z).pow _).mul (u1 k hk z hz)) (fun k hk z hz => by
    rw [u3 k hk z hz, ← mul_assoc, ← pow_add, show 2 + (m - 1) = m + 1 by omega])
  exact ⟨u, H, ⟨ho, u1, u2, fun i _ => h1 i, fun i _ => h3 i, u3, fun i _ z hz => by rw [h2 i z hz]; exact (sub_add_cancel _ _).symm⟩⟩

end Nfm

section Jac

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the reduced Jacobian matrix -/
noncomputable def Lmm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (c : Bool) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) (z : B → ℂ) : Matrix B B ℂ := Matrix.of fun j r =>
  if j ∈ Kc χ c then ((m : ℂ) + 1) * u j z * al M j (Pi.single r 1) + al M j z * fderiv ℂ (u j) z (Pi.single r 1)
  else fderiv ℂ (H j) z (Pi.single r 1) + ∑ k ∈ Kc χ c, ((d k j / Real.pi : ℝ) : ℂ) * (al M k z ^ m * u k z * al M k (Pi.single r 1))

/-- the triangular factor -/
noncomputable def Tmm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (c : Bool) (d : B → B → ℝ) (z : B → ℂ) : Matrix B B ℂ := Matrix.of fun i j =>
  if i ∈ Kc χ c then (if i = j then al M i z ^ m else 0) else (if i = j then 1 else 0) + if j ∈ Kc χ c then ((d j i / Real.pi : ℝ) : ℂ) * (al M j z ^ m * Complex.log (al M j z)) else 0

theorem det_Tm (z : B → ℂ) : (Tmm χ m c d z).det = ∏ k ∈ Kc χ c, al M k z ^ m := by
  rw [Matrix.twoBlockTriangular_det' (Tmm χ m c d z) (fun i => χ.colour i = c) fun i hi j hj => by
    simp only [Tmm, Matrix.of_apply, ite_eq_left ((mem_Kc cs χ c).2 hi)]; exact ite_eq_right (fun h : i = j => hj (h ▸ hi))]
  have h1 : (Tmm χ m c d z).toSquareBlockProp (fun i => χ.colour i = c) = Matrix.diagonal fun i => al M i.1 z ^ m := by
    ext i j
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.diagonal_apply]
    simp only [Tmm, Matrix.of_apply, ite_eq_left ((mem_Kc cs χ c).2 i.2), Subtype.ext_iff]
  have h2 : (Tmm χ m c d z).toSquareBlockProp (fun i => ¬ χ.colour i = c) = 1 := by
    ext i j
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.one_apply]
    simp only [Tmm, Matrix.of_apply, ite_eq_right fun h => i.2 ((mem_Kc cs χ c).1 h), ite_eq_right fun h => j.2 ((mem_Kc cs χ c).1 h), add_zero, Subtype.ext_iff]
  rw [h1, h2, Matrix.det_one, mul_one, Matrix.det_diagonal]
  exact (Finset.prod_subtype (Kc χ c) (fun _ => mem_Kc cs χ c) fun k => al M k z ^ m).symm

theorem nf_mat (N : NFm cs χ m c p d u H) {z : B → ℂ} (hz : z ∈ tube M) : CLSOL.Jm p z = Tmm χ m c d z * Lmm χ m c d u H z := by
  have hzS := tube_Star cs χ c hz
  have hal : ∀ k, HasFDerivAt (fun z => al M k z) (al M k) z := fun k => (al M k).hasFDerivAt
  have hK : ∀ k ∈ Kc χ c, HasFDerivAt (p k) (al M k z ^ (m + 1) • fderiv ℂ (u k) z + u k z • ((((m : ℂ) + 1) * al M k z ^ m) • al M k)) z := fun k hk => by
    have h1 : HasFDerivAt (fun z => al M k z ^ (m + 1) * u k z) (al M k z ^ (m + 1) • fderiv ℂ (u k) z + u k z • ((((m : ℂ) + 1) * al M k z ^ m) • al M k)) z := by
      have h2 := (hal k).pow (m + 1)
      have h3 := h2.mul (N.ua k hk z hzS).differentiableAt.hasFDerivAt
      refine h3.congr_fderiv ?_
      ext v; simp
    exact h1.congr_of_eventuallyEq (by filter_upwards [(OBEDGE.isOpen_tube).mem_nhds hz] with y hy; exact N.pk k hk y hy)
  ext i r
  rw [Matrix.mul_apply]
  simp only [CLSOL.Jm, Matrix.of_apply]
  by_cases hi : i ∈ Kc χ c
  · rw [(hK i hi).fderiv, Finset.sum_eq_single i (fun j _ hj => by simp [Tmm, hi, hj.symm]) fun h => absurd (Finset.mem_univ i) h]
    simp only [Tmm, Lmm, Matrix.of_apply, ite_eq_left hi, ↓reduceIte]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · have h1 : HasFDerivAt (fun z => H i z + ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (al M k z)))
        (fderiv ℂ (H i) z + ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) • (p k z • ((al M k z)⁻¹ • al M k) + Complex.log (al M k z) • (al M k z ^ (m + 1) • fderiv ℂ (u k) z + u k z • ((((m : ℂ) + 1) * al M k z ^ m) • al M k)))) z :=
      (N.ha i hi z hzS).differentiableAt.hasFDerivAt.add (HasFDerivAt.fun_sum fun k hk => ((hK k hk).mul ((hal k).clog (Or.inl (hz k)))).const_mul _)
    have h2 := h1.congr_of_eventuallyEq (f₁ := p i) (by filter_upwards [(OBEDGE.isOpen_tube).mem_nhds hz] with y hy; exact N.pi i hi y hy)
    rw [h2.fderiv]
    have h3 : ∀ j, Tmm χ m c d z i j * Lmm χ m c d u H z j r = (if i = j then Lmm χ m c d u H z j r else 0) + if j ∈ Kc χ c then ((d j i / Real.pi : ℝ) : ℂ) * (al M j z ^ m * Complex.log (al M j z)) * Lmm χ m c d u H z j r else 0 := fun j => by
      simp only [Tmm, Matrix.of_apply, ite_eq_right hi, add_mul, ite_mul, one_mul, zero_mul]
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Lmm, Matrix.of_apply, ite_eq_right hi]
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left hk]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [N.pk k hk z hz]
    have h4 : al M k z ≠ 0 := al_ne hz k
    change ((d k i / Real.pi : ℝ) : ℂ) * (al M k z ^ (m + 1) * u k z * ((al M k z)⁻¹ * _) + _) = _
    field_simp
    ring

theorem jac (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (N : NFm cs χ m c p d u H) {z : B → ℂ} (hz : z ∈ Star cs χ c) : (Lmm χ m c d u H z).det ≠ 0 := by
  obtain ⟨C, hC⟩ := SOLM.det_const cs χ m (OBEDGE.isOpen_tube) (OBEDGE.convex_tube) (OBEDGE.noMirror_tube cs) (p := p) fun i z hz => (E.bv i).1 z hz
  have h1 : ∀ z ∈ tube M, (Lmm χ m c d u H z).det = C * Rp cs χ c z ^ m := fun z hz => by
    have h2 := hC z hz
    rw [nf_mat cs χ c N hz, Matrix.det_mul, det_Tm, prodF_split cs χ c, mul_pow, ← Finset.prod_pow] at h2
    have h3 : (∏ k ∈ Kc χ c, al M k z ^ m) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (al_ne hz k)
    exact mul_left_cancel₀ h3 (by linear_combination h2)
  have h2 : AnalyticOnNhd ℂ (fun z => (Lmm χ m c d u H z).det) (Star cs χ c) := fun z hz => by
    simp only [Matrix.det_apply]
    refine Finset.analyticAt_fun_sum _ fun τ _ => AnalyticAt.const_smul (Finset.analyticAt_fun_prod _ fun r _ => ?_)
    simp only [Lmm, Matrix.of_apply]
    split_ifs with h
    · exact ((analyticAt_const.mul (N.ua _ h z hz)).mul analyticAt_const).add (((al M _).analyticAt z).mul (fd_an (N.ua _ h z hz) _))
    · exact (fd_an (N.ha _ h z hz) _).add (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((((al M k).analyticAt z).pow m).mul (N.ua k hk z hz)).mul analyticAt_const))
  have h3 : AnalyticOnNhd ℂ (fun z => C * Rp cs χ c z ^ m) (Star cs χ c) := fun z hz => analyticAt_const.mul (AnalyticAt.pow (by
    classical exact Finset.analyticAt_fun_prod _ fun b _ => (pr M b).analyticAt z) m)
  have hC0 : C ≠ 0 := by
    rintro rfl
    obtain ⟨z₀, h0⟩ := tube_ne cs
    have h4 := hC z₀ h0
    rw [zero_mul] at h4
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h4
    have hda : DifferentiableAt ℂ (fun z i => p i z) z₀ := differentiableAt_pi.2 fun i => ((E.bv i).1 z₀ h0).1.differentiableAt
    obtain ⟨e, he⟩ := BOUNDM.frame_tube cs χ m hM E.bv (fun F hF => ⟨fun i => F (cv (ω i)), BOUNDM.expand cs χ m hm hM hω E.bv (E.edge cs hω) hF⟩) h0
    refine hv ((e : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)).map_eq_zero_iff.1 ?_)
    change (e : (B → ℂ) →L[ℂ] (B → ℂ)) v = 0
    rw [he]
    funext i
    have h5 := congrFun hv0 i
    rw [fderiv_pi fun i => ((E.bv i).1 z₀ h0).1.differentiableAt]
    simp only [ContinuousLinearMap.pi_apply]
    rw [lin_sum]
    exact h5
  rw [star_eqOn cs χ c h2 h3 h1 z hz]
  exact mul_ne_zero hC0 (pow_ne_zero _ (Rp_ne cs χ c hz))

end Jac

section Phi

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the coordinates -/
noncomputable def Phm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (c : Bool) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) (z : B → ℂ) : B → ℂ := fun j =>
  if j ∈ Kc χ c then al M j z * Complex.exp (1 / ((m : ℂ) + 1) * Complex.log (u j z)) else H j z - ∑ k ∈ Kc χ c, ((d k j / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (al M k z ^ (m + 1) * u k z * Complex.log (u k z))

open CLENDS (Gd)

theorem ph_in {z : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : Phm χ m c d u H z k = al M k z * Complex.exp (1 / ((m : ℂ) + 1) * Complex.log (u k z)) := ite_eq_left hk

theorem ph_out {z : B → ℂ} {i : B} (hi : i ∉ Kc χ c) : Phm χ m c d u H z i = H i z - ∑ k ∈ Kc χ c, ((d k i / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (al M k z ^ (m + 1) * u k z * Complex.log (u k z)) := ite_eq_right hi

variable (N : NFm cs χ m c p d u H)

include N

theorem low : CLENDS.NF cs χ c (fun j z => if j ∈ Kc χ c then al M j z ^ 2 * u j z else H j z + ∑ k ∈ Kc χ c, ((d k j / Real.pi : ℝ) : ℂ) * (al M k z ^ 2 * u k z * Complex.log (al M k z))) d u H where
  ua := N.ua
  ui := N.ui
  ha := N.ha
  hi := N.hi
  pk := fun k hk z _ => (ite_eq_left hk).trans rfl
  pi := fun i hi z _ => (ite_eq_right hi).trans (congrArg (H i z + ·) (Finset.sum_congr rfl fun k hk => congrArg (fun x => ((d k i / Real.pi : ℝ) : ℂ) * (x * Complex.log (al M k z))) (ite_eq_left hk).symm))

theorem isOpen_Gd : IsOpen (Gd cs χ c u) := CLENDS.isOpen_Gd cs χ c (low cs χ c N)

theorem Gd_sj {k : B} (hk : k ∈ Kc χ c) {z : B → ℂ} (hz : z ∈ Gd cs χ c u) : wC cs (cs.simple k) z ∈ Gd cs χ c u := CLENDS.Gd_sj cs χ c (low cs χ c N) hk hz

theorem u_ne {z : B → ℂ} (hz : z ∈ Gd cs χ c u) {k : B} (hk : k ∈ Kc χ c) : u k z ≠ 0 := CLENDS.u_ne cs χ c (low cs χ c N) hz hk

theorem ph_an {z : B → ℂ} (hz : z ∈ Gd cs χ c u) : AnalyticAt ℂ (Phm χ m c d u H) z := by
  have hl : ∀ k ∈ Kc χ c, AnalyticAt ℂ (fun z => Complex.log (u k z)) z := fun k hk => (N.ua k hk z hz.1).clog (Or.inl (hz.2 k hk))
  refine analyticAt_pi_iff.2 fun j => ?_
  unfold Phm
  split_ifs with hj
  · exact ((al M j).analyticAt z).mul (analyticAt_const.mul (hl j hj)).cexp
  · exact (N.ha j hj z hz.1).sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((((al M k).analyticAt z).pow (m + 1)).mul (N.ua k hk z hz.1)).mul (hl k hk)))

theorem ph_pw {z : B → ℂ} (hz : z ∈ Gd cs χ c u) {k : B} (hk : k ∈ Kc χ c) : Phm χ m c d u H z k ^ (m + 1) = al M k z ^ (m + 1) * u k z := by
  rw [ph_in cs χ c hk, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [show ((m + 1 : ℕ) : ℂ) * (1 / ((m : ℂ) + 1) * Complex.log (u k z)) = Complex.log (u k z) by push_cast; field_simp, Complex.exp_log (u_ne cs χ c N hz hk)]

theorem ph_sj {k : B} (hk : k ∈ Kc χ c) {z : B → ℂ} (hz : z ∈ Gd cs χ c u) : Phm χ m c d u H (wC cs (cs.simple k) z) = Function.update (Phm χ m c d u H z) k (-Phm χ m c d u H z k) := by
  funext j
  by_cases hj : j ∈ Kc χ c
  · rw [ph_in cs χ c hj, N.ui j hj k hk z hz.1]
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self, ph_in cs χ c hj, show al M j (wC cs (cs.simple j) z) = -al M j z from pr_sj_self cs j z]; ring
    · rw [Function.update_of_ne hjk, ph_in cs χ c hj, al_sj cs χ c hk hj hjk]
  · rw [Function.update_of_ne (fun h : j = k => hj (h ▸ hk)), ph_out cs χ c hj, ph_out cs χ c hj, N.hi j hj k hk z hz.1]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [al_pow_sj cs χ c N.od hk hl, N.ui l hl k hk z hz.1]

theorem ph_zero {z : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : Phm χ m c d u H z k = 0 ↔ al M k z = 0 := by
  rw [ph_in cs χ c hk, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]

theorem ph_log {z : B → ℂ} (hz : z ∈ Gd cs χ c u) (hzt : z ∈ tube M) {k : B} (hk : k ∈ Kc χ c) : ((m : ℂ) + 1) * Complex.log (Phm χ m c d u H z k) = ((m : ℂ) + 1) * Complex.log (al M k z) + Complex.log (u k z) := by
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hm2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ha : al M k z ≠ 0 := al_ne hzt k
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hzt k : 0 < (al M k z).re))
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hz.2 k hk))
  have h3 : Phm χ m c d u H z k = Complex.exp (Complex.log (al M k z) + 1 / ((m : ℂ) + 1) * Complex.log (u k z)) := by rw [ph_in cs χ c hk, Complex.exp_add, Complex.exp_log ha]
  have h4 : (Complex.log (al M k z) + 1 / ((m : ℂ) + 1) * Complex.log (u k z)).im = Complex.arg (al M k z) + Complex.arg (u k z) / ((m : ℝ) + 1) := by
    rw [Complex.add_im, Complex.log_im, show 1 / ((m : ℂ) + 1) * Complex.log (u k z) = ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.log (u k z) by push_cast; ring, Complex.im_ofReal_mul, Complex.log_im]; ring
  have h5 : |Complex.arg (u k z) / ((m : ℝ) + 1)| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hm2]
    exact lt_of_le_of_lt (div_le_self (abs_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) h2
  rw [abs_lt] at h1 h5
  rw [h3, Complex.log_exp (by rw [h4]; linarith [Real.pi_pos]) (by rw [h4]; linarith [Real.pi_pos])]
  field_simp

theorem ph_pi {z : B → ℂ} (hz : z ∈ Gd cs χ c u) (hzt : z ∈ tube M) {i : B} (hi : i ∉ Kc χ c) :
    p i z = Phm χ m c d u H z i + ∑ k ∈ Kc χ c, ((d k i / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (p k z * (((m : ℂ) + 1) * Complex.log (al M k z) + Complex.log (u k z))) := by
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [N.pi i hi z hzt, ph_out cs χ c hi, sub_add, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [N.pk k hk z hzt]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp; ring

theorem u_chamber (E : EBm cs χ m ω p q) {k : B} (hk : k ∈ Kc χ c) {x : B → ℝ} (hx : x ∈ oCh M) : ∃ r : ℝ, 0 < r ∧ u k (re2c x) = r := by
  have h1 := N.pk k hk (re2c x) (re2c_tube.2 hx)
  have hx' : x ∈ cCh M := fun j => (hx j).le
  rw [E.re k x hx', pr_re2c] at h1
  have h2 := hx k
  refine ⟨q k x / prR M (simpleRoot k) x ^ (m + 1), div_pos (E.pos k x hx' h2.ne') (by positivity), ?_⟩
  have h3 : ((prR M (simpleRoot k) x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  push_cast
  rw [h1]; field_simp

theorem u_real (E : EBm cs χ m ω p q) {k : B} (hk : k ∈ Kc χ c) {x : B → ℝ} (hx : re2c x ∈ Star cs χ c) : (u k (re2c x)).im = 0 :=
  real_ext cs χ c (N.ua k hk) (fun l hl => N.ui k hk l hl) (fun y hy => by obtain ⟨r, _, h⟩ := u_chamber cs χ c N E hk hy; rw [h, Complex.ofReal_im]) hx

/-- at a point of the open face `u_k > 0` -/
theorem face_Gd (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ c) : re2c x₀ ∈ Gd cs χ c u := by
  have hS := Face_Star cs χ c hx
  refine ⟨hS, fun k hk => ?_⟩
  have h0 : u k (re2c x₀) ≠ 0 := fun h => by
    refine jac cs χ c hm hM hω E N hS (Matrix.det_eq_zero_of_row_eq_zero k fun r => ?_)
    simp only [Lmm, Matrix.of_apply, ite_eq_left hk]
    rw [h, Face_al cs χ c hx hk]; ring
  have h1 : 0 ≤ (u k (re2c x₀)).re := by
    have h2 : x₀ ∈ closure (oCh M) := by
      obtain ⟨φ, hφ⟩ := ex_model cs
      rw [closure_oCh cs hφ hM hω χ]; exact hx.1
    haveI : (𝓝[oCh M] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
    have h3 : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
    have h4 : Tendsto (fun x => (u k (re2c x)).re) (𝓝[oCh M] x₀) (𝓝 (u k (re2c x₀)).re) :=
      ((Complex.continuous_re.continuousAt.comp (N.ua k hk _ hS).continuousAt).tendsto.comp h3.continuousAt).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨r, hr, h⟩ := u_chamber cs χ c N E hk hy
    rw [h, Complex.ofReal_re]; exact hr.le
  exact lt_of_le_of_ne h1 fun h => h0 (Complex.ext h.symm (u_real cs χ c N E hk hS))

/-- at a point of the open face the derivative of `Φ` is invertible -/
theorem ph_inv (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ c) : (fderiv ℂ (Phm χ m c d u H) (re2c x₀)).IsInvertible := by
  have hG := face_Gd cs χ c N hm hM hω E hx
  have hda : ∀ j, DifferentiableAt ℂ (fun z => Phm χ m c d u H z j) (re2c x₀) := fun j => (analyticAt_pi_iff.1 (ph_an cs χ c N hG) j).differentiableAt
  have hal : ∀ k, HasFDerivAt (fun z => al M k z) (al M k) (re2c x₀) := fun k => (al M k).hasFDerivAt
  refine inv_of_ker fun v hv => ?_
  have hv' : ∀ j, fderiv ℂ (fun z => Phm χ m c d u H z j) (re2c x₀) v = 0 := fun j => by
    have h1 := congrFun hv j
    rw [show Phm χ m c d u H = fun z j => Phm χ m c d u H z j from rfl, fderiv_pi hda] at h1
    exact h1
  have hk0 : ∀ k ∈ Kc χ c, al M k v = 0 := fun k hk => by
    have h1 := hv' k
    simp only [ph_in cs χ c hk] at h1
    have h2 : DifferentiableAt ℂ (fun z => Complex.exp (1 / ((m : ℂ) + 1) * Complex.log (u k z))) (re2c x₀) := (analyticAt_const.mul ((N.ua k hk _ hG.1).clog (Or.inl (hG.2 k hk)))).cexp.differentiableAt
    rw [((hal k).fun_mul h2.hasFDerivAt).fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Face_al cs χ c hx hk, zero_mul, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Complex.exp_ne_zero _)
  have hi0 : ∀ i, i ∉ Kc χ c → fderiv ℂ (H i) (re2c x₀) v = 0 := fun i hi => by
    have h1 := hv' i
    simp only [ph_out cs χ c hi] at h1
    have h2 : ∀ k ∈ Kc χ c, HasFDerivAt (fun z => ((d k i / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (al M k z ^ (m + 1) * u k z * Complex.log (u k z))) (0 : (B → ℂ) →L[ℂ] ℂ) (re2c x₀) := fun k hk => by
      have h3 : DifferentiableAt ℂ (fun z => ((d k i / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (al M k z ^ m * (u k z * Complex.log (u k z)))) (re2c x₀) :=
        (analyticAt_const.mul ((((al M k).analyticAt _).pow m).mul ((N.ua k hk _ hG.1).mul ((N.ua k hk _ hG.1).clog (Or.inl (hG.2 k hk)))))).differentiableAt
      have h4 := (hal k).mul h3.hasFDerivAt
      have h5 := h4.congr_fderiv (g' := (0 : (B → ℂ) →L[ℂ] ℂ)) (by ext v; simp [Face_al cs χ c hx hk, (show m ≠ 0 by omega)])
      exact h5.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
    have h3 := (N.ha i hi _ hG.1).differentiableAt.hasFDerivAt.sub (HasFDerivAt.fun_sum h2)
    rw [Finset.sum_const_zero, sub_zero] at h3
    rw [← h3.fderiv]; exact h1
  by_contra hne
  refine jac cs χ c hm hM hω E N hG.1 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hne, ?_⟩)
  funext j
  change ∑ r, Lmm χ m c d u H (re2c x₀) j r * v r = 0
  by_cases hj : j ∈ Kc χ c
  · have h1 := hk0 j hj
    rw [lin_sum] at h1
    simp only [Lmm, Matrix.of_apply, ite_eq_left hj, Face_al cs χ c hx hj, zero_mul, add_zero, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h1, mul_zero, mul_zero]
  · have h1 := hi0 j hj
    rw [lin_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Lmm, Matrix.of_apply, ite_eq_right hj]
    rw [Finset.sum_eq_zero fun k hk => by rw [Face_al cs χ c hx hk, zero_pow (show m ≠ 0 by omega)]; ring, add_zero]

end Phi

section Frm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- a function that is holomorphic at a regular point and a solution on a dense set is a solution -/
theorem sol_dense {f : (B → ℂ) → ℂ} {z₁ : B → ℂ} (hf : AnalyticAt ℂ f z₁) (hr : ∀ b ∈ PR cs, pr M b z₁ ≠ 0) {S : Set (B → ℂ)} (hS : ∀ z, (𝓝[S] z).NeBot) (h : ∀ᶠ z in 𝓝 z₁, z ∈ S → IsSolm cs χ m f z) : IsSolm cs χ m f z₁ := by
  rw [HREALM.isSol_iff]
  refine ⟨hf, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₁, ∀ b ∈ PR cs, pr M b z ≠ 0 := (Filter.eventually_all_finset (PR cs)).2 fun b hb => (pr M b).continuous.continuousAt.eventually_ne (hr b hb)
  filter_upwards [h1, hf.eventually_analyticAt, h.eventually_nhds] with z h2 h3 h4
  haveI := hS z
  have h5 : ∀ᶠ z' in 𝓝[S] z, (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z' ξ = ∑ b ∈ PR cs, (m : ℂ) * (pr M b ξ * pr M b η / pr M b z' * fderiv ℂ f z' (cv b))) ∧ fderiv ℂ f z' z' = (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * f z' := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with z' h6 h7
    exact ((HREALM.isSol_iff cs χ m).1 (h6 h7)).2.self_of_nhds
  have hfd : AnalyticAt ℂ (fderiv ℂ f) z := h3.fderiv
  constructor
  · intro ξ η
    have a1 : AnalyticAt ℂ (fun w => fderiv ℂ f w η) z := ((ContinuousLinearMap.apply ℂ ℂ η).analyticAt _).comp hfd
    have a2 : ContinuousAt (fun z' => fderiv ℂ (fun w => fderiv ℂ f w η) z' ξ) z := a1.fderiv.continuousAt.clm_apply continuousAt_const
    have a3 : ContinuousAt (fun z' => ∑ b ∈ PR cs, (m : ℂ) * (pr M b ξ * pr M b η / pr M b z' * fderiv ℂ f z' (cv b))) z :=
      tendsto_finsetSum _ fun b hb => continuousAt_const.mul ((continuousAt_const.div (pr M b).continuous.continuousAt (h2 b hb)).mul (hfd.continuousAt.clm_apply continuousAt_const))
    exact tendsto_nhds_unique_of_eventuallyEq (a2.tendsto.mono_left nhdsWithin_le_nhds) (a3.tendsto.mono_left nhdsWithin_le_nhds) (h5.mono fun z' h => h.1 ξ η)
  · have a2 : ContinuousAt (fun z' => fderiv ℂ f z' z') z := hfd.continuousAt.clm_apply continuousAt_id
    have a3 : ContinuousAt (fun z' => (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * f z') z := (analyticAt_const.mul h3).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq (a2.tendsto.mono_left nhdsWithin_le_nhds) (a3.tendsto.mono_left nhdsWithin_le_nhds) (h5.mono fun z' h => h.2)

/-- the frame with the logarithms `t_k` of `Φ_k²` at the point -/
noncomputable def Fgm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (c : Bool) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) (t : B → ℂ) (z : B → ℂ) : B → ℂ := fun j =>
  if j ∈ Kc χ c then Phm χ m c d u H z j ^ (m + 1) else Phm χ m c d u H z j + ∑ k ∈ Kc χ c, ((d k j / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (Phm χ m c d u H z k ^ (m + 1) * (t k + Complex.log (Phm χ m c d u H z k ^ (m + 1) / Complex.exp (t k))))

theorem fg_in {t z : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : Fgm χ m c d u H t z k = Phm χ m c d u H z k ^ (m + 1) := ite_eq_left hk

theorem fg_out {t z : B → ℂ} {i : B} (hi : i ∉ Kc χ c) : Fgm χ m c d u H t z i = Phm χ m c d u H z i + ∑ k ∈ Kc χ c, ((d k i / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (Phm χ m c d u H z k ^ (m + 1) * (t k + Complex.log (Phm χ m c d u H z k ^ (m + 1) / Complex.exp (t k)))) := ite_eq_right hi

variable (N : NFm cs χ m c p d u H)

include N

/-- `Φ_k²` near the point is in the right half plane, relative to its value at the point -/
theorem ph_near {t z₁ : B → ℂ} (hz : z₁ ∈ Gd cs χ c u) (ht : ∀ k ∈ Kc χ c, Phm χ m c d u H z₁ k ^ (m + 1) = Complex.exp (t k)) : ∀ᶠ z in 𝓝 z₁, z ∈ Gd cs χ c u ∧ ∀ k ∈ Kc χ c, Phm χ m c d u H z k ^ (m + 1) / Complex.exp (t k) ∈ Complex.slitPlane := by
  refine Filter.Eventually.and ((isOpen_Gd cs χ c N).mem_nhds hz) ((Filter.eventually_all_finset (Kc χ c)).2 fun k hk => ?_)
  have h1 : ContinuousAt (fun z => Phm χ m c d u H z k ^ (m + 1) / Complex.exp (t k)) z₁ := (((analyticAt_pi_iff.1 (ph_an cs χ c N hz) k).pow (m + 1)).continuousAt).div_const _
  refine h1.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
  show Phm χ m c d u H z₁ k ^ (m + 1) / Complex.exp (t k) ∈ Complex.slitPlane
  rw [ht k hk, div_self (Complex.exp_ne_zero _)]; exact Complex.one_mem_slitPlane

theorem fg_an {t z : B → ℂ} (hz : z ∈ Gd cs χ c u) (h : ∀ k ∈ Kc χ c, Phm χ m c d u H z k ^ (m + 1) / Complex.exp (t k) ∈ Complex.slitPlane) : AnalyticAt ℂ (Fgm χ m c d u H t) z := by
  have hp := analyticAt_pi_iff.1 (ph_an cs χ c N hz)
  refine analyticAt_pi_iff.2 fun j => ?_
  unfold Fgm
  split_ifs with hj
  · exact (hp j).pow (m + 1)
  · exact (hp j).add (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((hp k).pow (m + 1)).mul (analyticAt_const.add ((((hp k).pow (m + 1)).div analyticAt_const (Complex.exp_ne_zero _)).clog (h k hk)))))

/-- **the functions `g_j` are solutions** -/
theorem fg_sol (E : EBm cs χ m ω p q) {t z₁ : B → ℂ} (hz : z₁ ∈ Gd cs χ c u) (ht : ∀ k ∈ Kc χ c, Phm χ m c d u H z₁ k ^ (m + 1) = Complex.exp (t k)) (j : B) : IsSolm cs χ m (fun z => Fgm χ m c d u H t z j) z₁ := by
  have hne : ∀ k ∈ Kc χ c, al M k z₁ ≠ 0 := fun k hk h => by
    have h1 := ht k hk
    rw [(ph_zero cs χ c N hk).2 h] at h1
    exact Complex.exp_ne_zero _ (by rw [← h1, zero_pow (Nat.succ_ne_zero m)])
  have hreg : ∀ b ∈ PR cs, pr M b z₁ ≠ 0 := fun b hb => by
    by_cases h : ∃ k ∈ Kc χ c, b = simpleRoot k
    · obtain ⟨k, hk, rfl⟩ := h; exact hne k hk
    · push_neg at h
      intro h0
      have := (mem_Star cs χ c).1 hz.1 b hb h
      rw [h0] at this; exact lt_irrefl _ this
  have hN := ph_near cs χ c N hz ht
  have hNe : ∀ᶠ z in 𝓝 z₁, ∀ k ∈ Kc χ c, al M k z ≠ 0 := (Filter.eventually_all_finset (Kc χ c)).2 fun k hk => (al M k).continuous.continuousAt.eventually_ne (hne k hk)
  refine sol_dense cs χ (analyticAt_pi_iff.1 (fg_an cs χ c N hz hN.self_of_nhds.2) j) hreg (S := RK χ c) (RK_neBot cs χ c) ?_
  filter_upwards [hN.eventually_nhds, hNe] with z hzN hzne hzR
  have hzG : z ∈ Gd cs χ c u := hzN.self_of_nhds.1
  set J := Jn χ c z with hJ
  have hJK : J ⊆ Kc χ c := Jn_sub cs χ c z
  obtain ⟨g, -, hg⟩ := rf_mem cs χ c hJK
  have hzt : rf M J z ∈ tube M := rf_tube cs χ c hzG.1 hzR
  have hwt : ∀ᶠ w in 𝓝 z, rf M J w ∈ tube M := (rf M J).continuous.continuousAt.eventually ((isOpen_tube).mem_nhds hzt)
  have hps : ∀ i, IsSolm cs χ m (fun w => p i (rf M J w)) z := fun i => by
    have h1 := HREALM.sol_act cs χ m g (f := p i) (z₀ := z) (by rw [← hg]; exact (E.bv i).1 _ hzt)
    simpa only [hg] using h1
  have hGr : ∀ {w}, w ∈ Gd cs χ c u → rf M J w ∈ Gd cs χ c u := fun {w} hw => rf_ind cs χ c (P := fun w => w ∈ Gd cs χ c u) (fun k hk z hz => Gd_sj cs χ c N hk hz) hJK w hw
  have hur : ∀ k ∈ Kc χ c, ∀ w ∈ Star cs χ c, u k (rf M J w) = u k w := fun k hk w hw => inv_rf cs χ c (N.ui k hk) hJK hw
  have hasq : ∀ k ∈ Kc χ c, ∀ w, al M k (rf M J w) ^ (m + 1) = al M k w ^ (m + 1) := fun k hk w => by
    by_cases h : k ∈ J
    · rw [al_rf_in cs χ c hJK h, (N.od.add_one).neg_pow]
    · rw [al_rf_out cs χ c hJK hk h]
  have hpk : ∀ k ∈ Kc χ c, ∀ᶠ w in 𝓝 z, Phm χ m c d u H w k ^ (m + 1) = p k (rf M J w) := fun k hk => by
    filter_upwards [hwt, hzN] with w h1 h2
    rw [ph_pw cs χ c N h2.1 hk, N.pk k hk _ h1, hur k hk w h2.1.1]
    show _ = al M k (rf M J w) ^ (m + 1) * _
    rw [hasq k hk]
  by_cases hj : j ∈ Kc χ c
  · refine SOLM.isSol_congr cs χ m ?_ (hps j)
    filter_upwards [hpk j hj] with w h1
    rw [fg_in cs χ c hj, h1]
  ·
    let L : B → (B → ℂ) → ℂ := fun k w => t k + Complex.log (Phm χ m c d u H w k ^ (m + 1) / Complex.exp (t k)) - (((m : ℂ) + 1) * Complex.log (al M k (rf M J w)) + Complex.log (u k w))
    have hL : ∀ k ∈ Kc χ c, ∀ᶠ w in 𝓝 z, L k w = L k z := fun k hk => by
      refine log_const ?_ ?_
      · have a1 : ContinuousAt (fun w => Complex.log (Phm χ m c d u H w k ^ (m + 1) / Complex.exp (t k))) z :=
          ((((analyticAt_pi_iff.1 (ph_an cs χ c N hzG) k).pow (m + 1)).div analyticAt_const (Complex.exp_ne_zero _)).clog (hzN.self_of_nhds.2 k hk)).continuousAt
        have a2 : ContinuousAt (fun w => Complex.log (al M k (rf M J w))) z :=
          (((al M k).analyticAt _).comp ((rf M J).analyticAt z)).clog (Or.inl (hzt k)) |>.continuousAt
        have a3 : ContinuousAt (fun w => Complex.log (u k w)) z := ((N.ua k hk z hzG.1).clog (Or.inl (hzG.2 k hk))).continuousAt
        exact (continuousAt_const.add a1).sub ((continuousAt_const.mul a2).add a3)
      · filter_upwards [hwt, hzN, hNe.self_of_nhds |> fun _ => (al M k).continuous.continuousAt.eventually_ne (hzne k hk)] with w h1 h2 h3
        have h4 : al M k (rf M J w) ≠ 0 := al_ne h1 k
        have h5 := u_ne cs χ c N h2.1 hk
        have h6 : Phm χ m c d u H w k ^ (m + 1) ≠ 0 := by rw [ph_pw cs χ c N h2.1 hk]; exact mul_ne_zero (pow_ne_zero _ h3) h5
        have h7 : Complex.exp (((m : ℂ) + 1) * Complex.log (al M k (rf M J w))) = al M k (rf M J w) ^ (m + 1) := by
          rw [show ((m : ℂ) + 1) * Complex.log (al M k (rf M J w)) = ((m + 1 : ℕ) : ℂ) * Complex.log (al M k (rf M J w)) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_log h4]
        show Complex.exp (t k + Complex.log (Phm χ m c d u H w k ^ (m + 1) / Complex.exp (t k)) - (((m : ℂ) + 1) * Complex.log (al M k (rf M J w)) + Complex.log (u k w))) = 1
        rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_log (div_ne_zero h6 (Complex.exp_ne_zero _)), Complex.exp_log h5, mul_div_cancel₀ _ (Complex.exp_ne_zero _), h7, hasq k hk, ph_pw cs χ c N h2.1 hk]
        exact div_self (mul_ne_zero (pow_ne_zero _ h3) h5)
    have hpi : ∀ᶠ w in 𝓝 z, p j (rf M J w) + 1 * ∑ k ∈ Kc χ c, (((d k j / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * L k z) * p k (rf M J w) = Fgm χ m c d u H t w j := by
      filter_upwards [hwt, hzN, (Filter.eventually_all_finset (Kc χ c)).2 hL, (Filter.eventually_all_finset (Kc χ c)).2 hpk] with w h1 h2 h3 h4
      rw [fg_out cs χ c hj, ph_pi cs χ c N (hGr h2.1) h1 hj]
      have h5 : Phm χ m c d u H (rf M J w) j = Phm χ m c d u H w j := by
        rw [ph_out cs χ c hj, ph_out cs χ c hj, inv_rf cs χ c (N.hi j hj) hJK h2.1.1]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hasq k hk, hur k hk w h2.1.1]
      rw [h5, one_mul, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← h3 k hk, h4 k hk, hur k hk w h2.1.1]
      show _ + _ * (t k + Complex.log (Phm χ m c d u H w k ^ (m + 1) / Complex.exp (t k)) - (((m : ℂ) + 1) * Complex.log (al M k (rf M J w)) + Complex.log (u k w))) * _ = _
      rw [h4 k hk]; ring
    refine SOLM.isSol_congr cs χ m (hpi.mono fun w h => ?_) (SOLM.isSol_lin cs χ m (hps j) (HREALM.sol_sum cs χ m (Kc χ c) hps fun k => ((d k j / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * L k z) 1 1).1
    show 1 * p j (rf M J w) + 1 * _ = _
    rw [one_mul]; exact h

end Frm

/-- the small terms -/
theorem exp_small (m : ℕ) (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ r : ℝ, ∀ τ : ℂ, τ.re < r → |τ.im| < A → ‖Complex.exp (1 / ((m : ℂ) + 1) * τ)‖ < ε ∧ ‖Complex.exp τ * τ‖ < ε ∧ Real.exp τ.re < ε := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (1 / ((m : ℝ) + 1) * x)) atBot (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
  have h2 : Tendsto (fun x : ℝ => (-x) ^ 1 * Real.exp (-(-x))) atBot (𝓝 0) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
  have h3 : Tendsto (fun x : ℝ => (-x) ^ 1 * Real.exp (-(-x)) + A * Real.exp x) atBot (𝓝 0) := by
    have := h2.add (Real.tendsto_exp_atBot.const_mul A)
    simpa using this
  have h4 := ((h1.eventually (gt_mem_nhds hε)).and ((h3.eventually (gt_mem_nhds hε)).and ((Real.tendsto_exp_atBot.eventually (gt_mem_nhds hε)).and (eventually_lt_atBot (0 : ℝ)))))
  obtain ⟨r, hm⟩ := eventually_atBot.1 h4
  refine ⟨r, fun τ h5 h6 => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hm τ.re h5.le
  refine ⟨?_, ?_, a3⟩
  · rw [Complex.norm_exp, show 1 / ((m : ℂ) + 1) * τ = ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * τ by push_cast; ring, Complex.re_ofReal_mul]; exact a1
  · rw [norm_mul, Complex.norm_exp]
    refine lt_of_le_of_lt ?_ a2
    have h7 := Complex.norm_le_abs_re_add_abs_im τ
    rw [abs_of_neg a4] at h7
    have h8 := Real.exp_pos τ.re
    rw [neg_neg, pow_one]
    nlinarith

section Lift

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the value of the coordinates `Φ` for the parameter `t` -/
noncomputable def psm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (c : Bool) (d : B → B → ℝ) (t : B → ℂ) : B → ℂ := fun j =>
  if j ∈ Kc χ c then Complex.exp (1 / ((m : ℂ) + 1) * t j) else t j - ∑ k ∈ Kc χ c, ((d k j / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (Complex.exp (t k) * t k)

theorem ps_in {t : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : psm χ m c d t k = Complex.exp (1 / ((m : ℂ) + 1) * t k) := ite_eq_left hk

theorem ps_out {t : B → ℂ} {i : B} (hi : i ∉ Kc χ c) : psm χ m c d t i = t i - ∑ k ∈ Kc χ c, ((d k i / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (Complex.exp (t k) * t k) := ite_eq_right hi

theorem ps_pw {t : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : psm χ m c d t k ^ (m + 1) = Complex.exp (t k) := by
  rw [ps_in cs χ c hk, ← Complex.exp_nat_mul]; congr 1
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  push_cast; field_simp

theorem ps_an (t : B → ℂ) : AnalyticAt ℂ (psm χ m c d) t := by
  have hp : ∀ j : B, AnalyticAt ℂ (fun t : B → ℂ => t j) t := fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j).analyticAt t
  refine analyticAt_pi_iff.2 fun j => ?_
  unfold psm
  split_ifs with hj
  · exact (analyticAt_const.mul (hp j)).cexp
  · exact (hp j).sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul ((hp k).cexp.mul (hp k)))

/-- `Φ(z) = ψ(t')` gives the values `V(t')`, for `t'` near `t` -/
theorem fg_ps {t t' z : B → ℂ} (h : Phm χ m c d u H z = psm χ m c d t') (hn : ∀ k ∈ Kc χ c, |(t' k - t k).im| < Real.pi) : Fgm χ m c d u H t z = Vt χ c t' := by
  funext j
  have h1 : ∀ k ∈ Kc χ c, Complex.log (Complex.exp (t' k) / Complex.exp (t k)) = t' k - t k := fun k hk => by
    have h2 := abs_lt.1 (hn k hk)
    rw [← Complex.exp_sub, Complex.log_exp h2.1 h2.2.le]
  by_cases hj : j ∈ Kc χ c
  · rw [fg_in cs χ c hj, h, ps_pw cs χ c hj]; exact (ite_eq_left ((mem_Kc cs χ c).1 hj)).symm
  · rw [fg_out cs χ c hj, h, ps_out cs χ c hj, sub_add, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k hk => ?_, sub_zero]
    · exact (ite_eq_right fun h => hj ((mem_Kc cs χ c).2 h)).symm
    · rw [ps_pw cs χ c hk, h1 k hk]; ring

variable (N : NFm cs χ m c p d u H)

section Real

variable (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p)

include hm hM hω hp

/-- a point of the closed chamber with values near those of `x₀` is near `x₀` -/
theorem PP_near {x₀ : B → ℝ} (hx : x₀ ∈ cCh M) {U : Set (B → ℝ)} (hU : U ∈ 𝓝 x₀) : ∃ ε > 0, ∀ x ∈ cCh M, (∀ j, |PP p x j - PP p x₀ j| < ε) → x ∈ U := by
  obtain ⟨F, hF⟩ := ORTHM.PP_homeo cs hm hM hω hp
  have h1 : ContinuousAt (fun y => (F.symm y).1) (F ⟨x₀, hx⟩) := (continuous_subtype_val.comp F.symm.continuous).continuousAt
  have h2 : ∀ᶠ y in 𝓝 (F ⟨x₀, hx⟩), (F.symm y).1 ∈ U := h1.eventually (by simpa using hU)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨ε, hε, fun x hxc h => ?_⟩
  have h4 := @h3 (F ⟨x, hxc⟩) (by
    rw [Subtype.dist_eq, hF, hF, dist_pi_lt_iff hε]
    intro j; rw [Real.dist_eq]; exact h j)
  simpa using h4

/-- the point of the open face with given values at the nodes of the other colour -/
theorem face_ex {v : B → ℝ} (hv : ∀ j, 0 < v j) : ∃ x₀ ∈ Face χ c, ∀ j, PP p x₀ j = if j ∈ Kc χ c then 0 else v j := by
  obtain ⟨x, hx, h⟩ := ORTHM.PP_onto cs hm hM hω hp (y := fun j => if j ∈ Kc χ c then 0 else v j) (fun j => by split_ifs; exacts [le_rfl, (hv j).le])
  refine ⟨x, ⟨hx, fun j => ?_⟩, congrFun h⟩
  rw [← (ORTHM.PP_sign cs hm hM hω hp hx j).2, h, ← mem_Kc cs χ c]
  by_cases hj : j ∈ Kc χ c
  · simp [hj]
  · simp [hj, (hv j).ne']

include N

/-- the coordinates `Φ` at a point of the open chamber -/
theorem ph_ch (E : EBm cs χ m ω p q) {x : B → ℝ} (hx : x ∈ oCh M) (hG : re2c x ∈ Gd cs χ c u) :
    Phm χ m c d u H (re2c x) = psm χ m c d fun j => if j ∈ Kc χ c then ((Real.log (PP p x j) : ℝ) : ℂ) else ((PP p x j : ℝ) : ℂ) := by
  have hxc : x ∈ cCh M := fun j => (hx j).le
  have hzt : re2c x ∈ tube M := re2c_tube.2 hx
  have hP : ∀ j, 0 < PP p x j := (ORTHM.PP_open cs hm hM hω hp hxc).1 hx
  have hr : ∀ j, p j (re2c x) = ((PP p x j : ℝ) : ℂ) := fun j => ORTHM.edge_real cs hm hM hω hp hxc j
  have hl : ∀ k ∈ Kc χ c, ((m : ℂ) + 1) * Complex.log (al M k (re2c x)) + Complex.log (u k (re2c x)) = ((Real.log (PP p x k) : ℝ) : ℂ) := fun k hk => by
    obtain ⟨r, hr0, hur⟩ := u_chamber cs χ c N E hk hx
    have h1 := N.pk k hk (re2c x) hzt
    rw [hr, pr_re2c, hur] at h1
    have h2 : PP p x k = prR M (simpleRoot k) x ^ (m + 1) * r := by exact_mod_cast h1
    rw [show al M k (re2c x) = ((prR M (simpleRoot k) x : ℝ) : ℂ) from pr_re2c _ _, hur, ← Complex.ofReal_log (hx k).le, ← Complex.ofReal_log hr0.le, h2, Real.log_mul (pow_ne_zero _ (hx k).ne') hr0.ne', Real.log_pow]
    push_cast; ring
  funext j
  by_cases hj : j ∈ Kc χ c
  · rw [ps_in cs χ c hj, ite_eq_left hj, ← hl j hj, ph_in cs χ c hj, mul_add, Complex.exp_add]
    congr 1
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [show 1 / ((m : ℂ) + 1) * (((m : ℂ) + 1) * Complex.log (al M j (re2c x))) = Complex.log (al M j (re2c x)) by field_simp, Complex.exp_log (al_ne hzt j)]
  · rw [ps_out cs χ c hj, ite_eq_right hj, ← hr j, ph_pi cs χ c N hG hzt hj, add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k hk => ?_, add_zero]
    rw [ite_eq_left hk, hl k hk, hr k, ← Complex.ofReal_exp, Real.exp_log (hP k)]; ring

/-- the coordinates `Φ` at a point of the open face -/
theorem ph_face (E : EBm cs χ m ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ c) : Phm χ m c d u H (re2c x₀) = fun j => ((PP p x₀ j : ℝ) : ℂ) := by
  have hG := face_Gd cs χ c N hm hM hω E hx
  have hP0 : ∀ k ∈ Kc χ c, PP p x₀ k = 0 := fun k hk => (ORTHM.PP_sign cs hm hM hω hp hx.1 k).2.2 ((hx.2 k).2 ((mem_Kc cs χ c).1 hk))
  have h2 : x₀ ∈ closure (oCh M) := by
    obtain ⟨φ, hφ⟩ := ex_model cs
    rw [closure_oCh cs hφ hM hω χ]; exact hx.1
  haveI : (𝓝[oCh M] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
  have h3 : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
  have h4 : Tendsto re2c (𝓝[oCh M] x₀) (𝓝 (re2c x₀)) := h3.continuousAt.mono_left nhdsWithin_le_nhds
  have h5 : ∀ j, Tendsto (fun x => PP p x j) (𝓝[oCh M] x₀) (𝓝 (PP p x₀ j)) := fun j => (((continuousOn_pi.1 (ORTHM.PP_cont cs hm hM hω hp) j) x₀ hx.1).mono fun x hx j => (hx j).le)
  funext j
  by_cases hj : j ∈ Kc χ c
  · rw [(ph_zero cs χ c N hj).2 (Face_al cs χ c hx hj), hP0 j hj, Complex.ofReal_zero]
  · have h6 : Tendsto (fun x => Phm χ m c d u H (re2c x) j) (𝓝[oCh M] x₀) (𝓝 (Phm χ m c d u H (re2c x₀) j)) := (analyticAt_pi_iff.1 (ph_an cs χ c N hG) j).continuousAt.tendsto.comp h4
    have h7 : Tendsto (fun x => ((PP p x j - ∑ k ∈ Kc χ c, d k j / (((m : ℝ) + 1) * Real.pi) * (PP p x k * Real.log (PP p x k)) : ℝ) : ℂ)) (𝓝[oCh M] x₀) (𝓝 ((PP p x₀ j - ∑ k ∈ Kc χ c, d k j / (((m : ℝ) + 1) * Real.pi) * (PP p x₀ k * Real.log (PP p x₀ k)) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((h5 j).sub (tendsto_finsetSum _ fun k _ => ((Real.continuous_mul_log.tendsto _).comp (h5 k)).const_mul _))
    have h8 : (fun x => Phm χ m c d u H (re2c x) j) =ᶠ[𝓝[oCh M] x₀] fun x => ((PP p x j - ∑ k ∈ Kc χ c, d k j / (((m : ℝ) + 1) * Real.pi) * (PP p x k * Real.log (PP p x k)) : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin, h4.eventually ((isOpen_Gd cs χ c N).mem_nhds hG)] with x h9 h10
      have hP : ∀ j, 0 < PP p x j := (ORTHM.PP_open cs hm hM hω hp fun j => (h9 j).le).1 h9
      rw [ph_ch cs χ c N hm hM hω hp E h9 h10, ps_out cs χ c hj, ite_eq_right hj]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left hk, ← Complex.ofReal_exp, Real.exp_log (hP k)]
    rw [tendsto_nhds_unique_of_eventuallyEq h6 h7 h8, Finset.sum_eq_zero fun k hk => by rw [hP0 k hk]; simp, sub_zero]

end Real

end Lift

section Jnt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

variable (N : NFm cs χ m c p d u H) (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p)

include N hm hM hω hp

/-- **the lift in `V_ℂ`**: a holomorphic map `Z` on the parameters with `Φ(Z(t)) = ψ(t)` -/
theorem lift_ex (E : EBm cs χ m ω p q) {v : B → ℝ} (hv : ∀ j, 0 < v j) (A : ℝ) : ∃ (r₀ δ : ℝ) (Z : (B → ℂ) → B → ℂ), 0 < δ ∧
    (∀ t ∈ JDom χ c v r₀ A δ, Z t ∈ Gd cs χ c u ∧ AnalyticAt ℂ Z t ∧ Phm χ m c d u H (Z t) = psm χ m c d t) ∧
    (∀ t ∈ JDom χ c v r₀ A δ, (∀ j, (t j).im = 0) → ∃ x ∈ oCh M, Z t = re2c x) := by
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
  refine ⟨fun t ht => ⟨(hgood t ht).2.2.1, (hgood t ht).2.1.comp (ps_an cs χ c t), hPhi t ht⟩, fun t ht hre => ?_⟩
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

omit hm hM hω hp in
/-- a point `z` with `Φ_k(z) ≠ 0`, `k` of the colour `c`, is regular -/
theorem gd_reg {z : B → ℂ} (hz : z ∈ Gd cs χ c u) (h : ∀ k ∈ Kc χ c, Phm χ m c d u H z k ≠ 0) : ∀ b ∈ PR cs, pr M b z ≠ 0 := fun b hb => by
  by_cases h1 : ∃ k ∈ Kc χ c, b = simpleRoot k
  · obtain ⟨k, hk, rfl⟩ := h1; exact fun h0 => h k hk ((ph_zero cs χ c N hk).2 h0)
  · push_neg at h1
    intro h0
    have := (mem_Star cs χ c).1 hz.1 b hb h1
    rw [h0] at this; exact lt_irrefl _ this

/-- **JOINT, with the number `d` of the normal form** -/
theorem joint_nf (E : EBm cs χ m ω p q) {v : B → ℝ} (hv : ∀ j, 0 < v j) (A : ℝ) : ∃ (r₀ δ : ℝ) (X : (B → ℂ) → Reg cs), 0 < δ ∧ ContinuousOn X (JDom χ c v r₀ A δ) ∧
    (∀ t ∈ JDom χ c v r₀ A δ, ∃ g, IsFramem cs χ m g (X t) ∧ ∀ᶠ t' in 𝓝 t, g (vc cs (X t').1) = Vt χ c t') ∧
    (∀ t ∈ JDom χ c v r₀ A δ, (∀ j, (t j).im = 0) → (∃ x ∈ oCh M, vc cs (X t).1 = re2c x) ∧ ∀ᶠ t' in 𝓝 t, ∀ j, p j (vc cs (X t').1) = Vt χ c t' j) := by
  classical
  obtain ⟨r₀, δ, Z, hδ, h1, h2⟩ := lift_ex cs χ c N hm hM hω hp E hv A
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
  refine ⟨r₀, δ, X, hδ, fun t ht => ?_, fun t ht => ?_, fun t ht hre => ⟨?_, ?_⟩⟩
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

end Jnt

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the values `P(v, σ)`: `v_j` at the black nodes, `e^σ v_j` at the white nodes -/
noncomputable def Pm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (q : (B → ℝ) × ℂ) : B → ℂ := fun j => if χ.colour j = true then (q.1 j : ℂ) else Complex.exp q.2 * q.1 j

/-- `x` is a flat lift of the family `P` over `S`: continuous on `S`, and near each point of `S` one frame `g` of solutions of level `m` with `g(x(v, σ)) = P(v, σ)` -/
def LiftP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (S : Set ((B → ℝ) × ℂ)) (x : (B → ℝ) × ℂ → Reg cs) : Prop :=
  ContinuousOn x S ∧ ∀ q ∈ S, ∃ g, IsFramem cs χ m g (x q) ∧ ∀ᶠ q' in 𝓝 q, g (vc cs (x q').1) = Pm χ q'

/-- `e` is the point of the open chamber with `p = P(v, s)`, `s` real -/
def AtP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (v : B → ℝ) (s : ℝ) (e : Reg cs) : Prop :=
  ∃ y ∈ oCh M, vc cs e.1 = re2c y ∧ ∀ j, PP p y j = if χ.colour j = true then v j else Real.exp s * v j

end Defs

section Scale

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the solutions are invariant under the scalings of `V_ℂ` -/
theorem sol_scale {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (l : ℂ) (hf : IsSolm cs χ m f (l • z₀)) : IsSolm cs χ m (fun z => f (l • z)) z₀ := by
  let L : (B → ℂ) →L[ℂ] (B → ℂ) := l • ContinuousLinearMap.id ℂ (B → ℂ)
  have hLa : ∀ z, L z = l • z := fun z => rfl
  have hL : Tendsto L (𝓝 z₀) (𝓝 (l • z₀)) := L.continuous.tendsto _
  have ha : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ f (L z) := hL.eventually hf.1.eventually_analyticAt
  refine ⟨AnalyticAt.comp (g := f) (f := L) hf.1 (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [ha] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, ha, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    show fderiv ℂ (fun w => fderiv ℂ (fun z => f (L z)) w η) z ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ (fun z => f (L z)) z (cv u.1)) else 0
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : IsNonneg u.1
    · rw [ite_eq_left hu, ite_eq_left hu]
      congr 1
      rw [ContinuousLinearMap.comp_apply, hLa, hLa, hLa, hLa, map_smul, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      by_cases h0 : pr M u.1 z = 0
      · rw [h0]; simp
      by_cases hl : l = 0
      · rw [hl]; simp
      field_simp
    · rw [ite_eq_right hu, ite_eq_right hu]
  · show fderiv ℂ (fun z => f (L z)) z z = _
    rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2]; rfl

/-- a frame at `e^s e` gives a frame at `e`, with a linear change of the coordinates -/
theorem frame_scale {g : (B → ℂ) → B → ℂ} {e e₁ : Reg cs} {s : ℂ} (h1 : vc cs e₁.1 = Complex.exp s • vc cs e.1) (h : IsFramem cs χ m g e₁) (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) :
    IsFramem cs χ m (fun z => L (g (Complex.exp s • z))) e := by
  have hs : ∀ i, IsSolm cs χ m (fun z => g (Complex.exp s • z) i) (vc cs e.1) := fun i => sol_scale (Complex.exp s) (f := fun z => g z i) (h1 ▸ h.1 i)
  constructor
  · intro i
    have h2 := HREALM.sol_sum cs χ m Finset.univ hs fun j => L (Pi.single j 1) i
    refine (congrArg (fun f => IsSolm cs χ m f (vc cs e.1)) (funext fun z => ?_)).mpr h2
    show L (g (Complex.exp s • z)) i = _
    generalize g (Complex.exp s • z) = v
    have h3 : v = ∑ j, v j • (Pi.single j 1 : B → ℂ) := by funext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h3]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · obtain ⟨E, hE⟩ := h.2
    let S : (B → ℂ) ≃L[ℂ] (B → ℂ) := (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp s) (Complex.exp_ne_zero s)).toContinuousLinearEquiv
    let L' : (B → ℂ) ≃L[ℂ] (B → ℂ) := L.toContinuousLinearEquiv
    refine ⟨(S.trans E).trans L', ?_⟩
    have h2 : HasFDerivAt g (E : (B → ℂ) →L[ℂ] (B → ℂ)) (S (vc cs e.1)) := by
      have h3 : S (vc cs e.1) = vc cs e₁.1 := h1.symm
      rw [hE, h3]
      exact (ORTHM.frame_an h).differentiableAt.hasFDerivAt
    have h4 := (L' : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp (vc cs e.1) (h2.comp (vc cs e.1) (S : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt)
    exact h4.fderiv.symm

/-- the homogeneity of a frame, for small complex exponents, uniform near the point -/
theorem hom_ev {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFramem cs χ m g e) :
    ∀ᶠ r : ℂ × (B → ℂ) in 𝓝 (0, vc cs e.1), g (Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * r.1) • r.2) = Complex.exp r.1 • g r.2 := by
  have h1 : ∀ᶠ z in 𝓝 (vc cs e.1), ∀ i, IsSolm cs χ m (fun z => g z i) z := eventually_all.2 fun i => (h.1 i).1.eventually_analyticAt.and (h.1 i).2.eventually_nhds
  have hF : Continuous fun r : ℂ × (B → ℂ) => Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * r.1) • r.2 := by fun_prop
  have h3 : ∀ᶠ r : ℂ × (B → ℂ) in 𝓝 (0, vc cs e.1), ∀ i, IsSolm cs χ m (fun z => g z i) (Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * r.1) • r.2) := by
    have h5 : Tendsto (fun r : ℂ × (B → ℂ) => Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * r.1) • r.2) (𝓝 (0, vc cs e.1)) (𝓝 (vc cs e.1)) := by
      have := hF.tendsto (0, vc cs e.1)
      simpa using this
    exact h5.eventually h1
  obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  rw [← ball_prod_same] at h4
  filter_upwards [ball_prod_same (0 : ℂ) (vc cs e.1) ρ ▸ Metric.ball_mem_nhds ((0 : ℂ), vc cs e.1) hρ] with r hr
  funext i
  have hd : ∀ ε ∈ Metric.ball (0 : ℂ) ρ, HasDerivAt (fun ε : ℂ => Complex.exp (-ε) * g (Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2) i) 0 ε := fun ε hε => by
    have hs := h4 (ε, r.2) ⟨hε, hr.2⟩ i
    have a2 : HasDerivAt (fun ε : ℂ => Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2) ((2 / ((m : ℂ) * (χ.order : ℂ) + 2)) • Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2) ε := by
      have : HasDerivAt (fun ε : ℂ => Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2) _ ε := (((hasDerivAt_id ε).const_mul (2 / ((m : ℂ) * (χ.order : ℂ) + 2))).cexp.smul_const r.2)
      convert this using 1
      show _ • (_ • _) = _
      rw [smul_smul, mul_one, mul_comm]; rfl
    have a4 : HasDerivAt (fun ε : ℂ => g (Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2) i) (g (Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2) i) ε := by
      have b1 : HasFDerivAt (fun z => g z i) (fderiv ℂ (fun z => g z i) (Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2)) (Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2) := hs.1.differentiableAt.hasFDerivAt
      have b2 := HasFDerivAt.comp_hasDerivAt ε b1 a2
      have b3 : fderiv ℂ (fun z => g z i) (Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2) ((2 / ((m : ℂ) * (χ.order : ℂ) + 2)) • Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2) = g (Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * ε) • r.2) i := by
        rw [map_smul, hs.2.self_of_nhds.2, smul_eq_mul]
        have := BOUNDM.hh2 (cs := cs) χ m
        field_simp
      rw [b3] at b2
      exact b2
    have a5 : HasDerivAt (fun ε : ℂ => Complex.exp (-ε)) (Complex.exp (-ε) * -1) ε := (hasDerivAt_neg ε).cexp
    have a6 := a5.fun_mul a4
    convert a6 using 1
    ring
  have h5 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) ρ).isPreconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv) hr.1 (Metric.mem_ball_self hρ)
  simp only [neg_zero, Complex.exp_zero, one_mul, mul_zero, one_smul] at h5
  show _ = Complex.exp r.1 * g r.2 i
  rw [← h5, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

end Scale

section End

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ}

/-- the parameter of the family: `ε σ + log v_k` at the nodes of the colour `c`, `v_i` at the other nodes -/
noncomputable def Tc {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (ε : ℝ) (q : (B → ℝ) × ℂ) : B → ℂ := fun j => if χ.colour j = c then ε * q.2 + (Real.log (q.1 j) : ℂ) else (q.1 j : ℂ)

theorem Tc_cont (c : Bool) (ε : ℝ) {q : (B → ℝ) × ℂ} (hq : ∀ j, 0 < q.1 j) : ContinuousAt (Tc χ c ε) q := by
  refine continuousAt_pi.2 fun j => ?_
  have h0 : ContinuousAt (fun q : (B → ℝ) × ℂ => q.1 j) q := ((continuous_apply j).comp continuous_fst).continuousAt
  by_cases hj : χ.colour j = c
  · simp only [Tc, hj, ite_true]
    exact (continuousAt_const.mul continuousAt_snd).add (Complex.continuous_ofReal.continuousAt.comp (h0.log (hq j).ne'))
  · simp only [Tc, hj, ite_false]
    exact Complex.continuous_ofReal.continuousAt.comp h0

theorem Tc_mem (c : Bool) {ε : ℝ} (hε : |ε| = 1) {q : (B → ℝ) × ℂ} {v₁ : B → ℝ} {S r A δ : ℝ} (hq : ∀ j, 0 < q.1 j ∧ q.1 j ≤ S ∧ ‖(q.1 j : ℂ) - v₁ j‖ < δ) (hA : |q.2.im| < A) (hr : ε * q.2.re + Real.log S < r) :
    Tc χ c ε q ∈ JDom χ c v₁ r A δ := fun j => by
  by_cases hj : χ.colour j = c
  · simp only [Tc, hj, ite_true]
    obtain ⟨h1, h3, -⟩ := hq j
    have h4 := Real.log_le_log h1 h3
    constructor
    · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; linarith
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, abs_mul, hε, one_mul]; exact hA
  · simp only [Tc, hj, ite_false]; exact (hq j).2.2

/-- a diagonal scaling -/
noncomputable def sm (κ : ℂ) (h : κ ≠ 0) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.smulOfNeZero ℂ (B → ℂ) κ h

omit [Fintype B] [DecidableEq B] in
theorem sm_apply (κ : ℂ) (h : κ ≠ 0) (x : B → ℂ) : sm κ h x = κ • x := rfl

variable (hm : 1 ≤ m) (ho : Odd m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p)

include hm ho hM hω hp

/-- **the end `Re σ → -∞`** -/
theorem end_minus {v₁ : B → ℝ} (hv₁ : ∀ j, 0 < v₁ j) {A : ℝ} (hA : 0 < A) : ∃ V : Set (B → ℝ), IsOpen V ∧ v₁ ∈ V ∧ (∀ v ∈ V, ∀ j, 0 < v j) ∧ ∃ (r : ℝ) (x : (B → ℝ) × ℂ → Reg cs),
    LiftP cs χ m (V ×ˢ {s | s.re < r ∧ |s.im| < A}) x ∧ ∀ v ∈ V, ∀ s : ℝ, s < r → AtP cs χ p v s (x (v, (s : ℂ))) := by
  obtain ⟨q, d, E, D⟩ := half_o cs χ hm ho hM hω hp
  obtain ⟨u, H, N⟩ := nf_ex cs χ false ho hM hω E D
  obtain ⟨r₀, δ, X, hδ, h1, h3, h4⟩ := joint_nf cs χ false N hm hM hω hp E hv₁ A
  obtain ⟨V, hV, hvV, S, hS, hVS⟩ := nbhd_v hv₁ hδ
  have hT : ∀ q : (B → ℝ) × ℂ, q ∈ V ×ˢ {s : ℂ | s.re < r₀ - Real.log S ∧ |s.im| < A} → Tc χ false 1 q ∈ JDom χ false v₁ r₀ A δ := fun q hq =>
    Tc_mem cs χ false (by norm_num) (hVS _ hq.1) hq.2.2 (by linarith [hq.2.1])
  refine ⟨V, hV, hvV, fun v hv j => (hVS v hv j).1, r₀ - Real.log S, fun q => X (Tc χ false 1 q), ⟨fun q hq => ?_, fun q hq => ?_⟩, fun v hv s hs => ?_⟩
  · exact (((h1 _ (hT q hq)).continuousAt ((isOpen_JD cs χ false v₁ r₀ A δ).mem_nhds (hT q hq))).comp (Tc_cont cs χ false 1 (fun j => (hVS _ hq.1 j).1))).continuousWithinAt
  · obtain ⟨g, hg, hev⟩ := h3 _ (hT q hq)
    refine ⟨g, hg, ?_⟩
    have h5 : ∀ᶠ q' : (B → ℝ) × ℂ in 𝓝 q, q'.1 ∈ V := continuousAt_fst.eventually (hV.mem_nhds hq.1)
    filter_upwards [(Tc_cont cs χ false 1 (fun j => (hVS _ hq.1 j).1)).eventually hev, h5] with q' h6 h7
    rw [h6]
    funext j
    unfold Pm Vt Tc
    by_cases hj : χ.colour j = true
    · simp [hj]
    · have hj' : χ.colour j = false := by simpa using hj
      simp only [hj', ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_one, one_mul]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hVS _ h7 j).1]
  · have h5 := hT (v, (s : ℂ)) ⟨hv, by simpa using hs, by simpa using hA⟩
    have hTr : Tc χ false 1 (v, (s : ℂ)) = fun j => if χ.colour j = false then ((s + Real.log (v j) : ℝ) : ℂ) else (v j : ℂ) := by
      funext j
      simp only [Tc]
      split_ifs <;> push_cast <;> ring
    obtain ⟨⟨y, hy, hy'⟩, h6⟩ := h4 _ h5 (fun j => by rw [hTr]; dsimp only; split_ifs <;> exact Complex.ofReal_im _)
    refine ⟨y, hy, hy', fun j => ?_⟩
    have h7 := h6.self_of_nhds j
    rw [hy', ORTHM.edge_real cs hm hM hω hp (fun j => (hy j).le) j, hTr] at h7
    unfold Vt at h7
    have hvj := (hVS _ hv j).1
    by_cases hj : χ.colour j = true
    · simp only [hj, Bool.true_eq_false, ite_false] at h7
      rw [ite_eq_left hj]; exact_mod_cast h7
    · have hj' : χ.colour j = false := by simpa using hj
      simp only [hj', ite_true] at h7
      rw [← Complex.ofReal_exp, Real.exp_add, Real.exp_log hvj] at h7
      rw [ite_eq_right hj]; exact_mod_cast h7

/-- **the end `Re σ → ∞`** -/
theorem end_plus {v₁ : B → ℝ} (hv₁ : ∀ j, 0 < v₁ j) {A : ℝ} (hA : 0 < A) : ∃ V : Set (B → ℝ), IsOpen V ∧ v₁ ∈ V ∧ (∀ v ∈ V, ∀ j, 0 < v j) ∧ ∃ (r : ℝ) (x : (B → ℝ) × ℂ → Reg cs),
    LiftP cs χ m (V ×ˢ {s | r < s.re ∧ |s.im| < A}) x ∧ ∀ v ∈ V, ∀ s : ℝ, r < s → AtP cs χ p v s (x (v, (s : ℂ))) := by
  obtain ⟨q, d, E, D⟩ := half_o cs χ hm ho hM hω hp
  obtain ⟨u, H, N⟩ := nf_ex cs χ true ho hM hω E D
  obtain ⟨r₀, δ, X, hδ, h1, h3, h4⟩ := joint_nf cs χ true N hm hM hω hp E hv₁ A
  obtain ⟨V, hV, hvV, S, hS, hVS⟩ := nbhd_v hv₁ hδ
  have hT : ∀ q : (B → ℝ) × ℂ, q ∈ V ×ˢ {s : ℂ | Real.log S - r₀ < s.re ∧ |s.im| < A} → Tc χ true (-1) q ∈ JDom χ true v₁ r₀ A δ := fun q hq =>
    Tc_mem cs χ true (by norm_num) (hVS _ hq.1) hq.2.2 (by linarith [hq.2.1])
  choose sc hsc using sc_ex cs
  let r : ℂ := 2 / ((m : ℂ) * (χ.order : ℂ) + 2)
  let x : (B → ℝ) × ℂ → Reg cs := fun q => sc (r * q.2) (X (Tc χ true (-1) q))
  have hx : ∀ q, vc cs (x q).1 = Complex.exp (r * q.2) • vc cs (X (Tc χ true (-1) q)).1 := fun q => hsc _ _
  have hXc : ∀ q ∈ V ×ˢ {s : ℂ | Real.log S - r₀ < s.re ∧ |s.im| < A}, ContinuousAt (fun q => X (Tc χ true (-1) q)) q := fun q hq =>
    ((h1 _ (hT q hq)).continuousAt ((isOpen_JD cs χ true v₁ r₀ A δ).mem_nhds (hT q hq))).comp (Tc_cont cs χ true (-1) (fun j => (hVS _ hq.1 j).1))
  have hvc : Continuous fun e : Reg cs => vc cs e.1 := (CLJOIN.vc_emb cs).continuous
  refine ⟨V, hV, hvV, fun v hv j => (hVS v hv j).1, Real.log S - r₀, x, ⟨fun q hq => ?_, fun q hq => ?_⟩, fun v hv s hs => ?_⟩
  · refine (CLJOIN.vc_emb cs).continuousWithinAt_iff.2 (ContinuousAt.continuousWithinAt ?_)
    show ContinuousAt (fun q => vc cs (x q).1) q
    simp only [hx]
    exact (continuousAt_const.mul continuousAt_snd).cexp.smul (hvc.continuousAt.comp (hXc q hq))
  · obtain ⟨g, hg, hev⟩ := h3 _ (hT q hq)
    refine ⟨fun z => sm (Complex.exp q.2) (Complex.exp_ne_zero _) (g (Complex.exp (-(r * q.2)) • z)), frame_scale (by rw [hx, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]) hg _, ?_⟩
    have h5 : ∀ᶠ q' : (B → ℝ) × ℂ in 𝓝 q, q'.1 ∈ V := continuousAt_fst.eventually (hV.mem_nhds hq.1)
    have h8 : Tendsto (fun q' : (B → ℝ) × ℂ => (q'.2 - q.2, vc cs (X (Tc χ true (-1) q')).1)) (𝓝 q) (𝓝 (0, vc cs (X (Tc χ true (-1) q)).1)) := by
      have a1 : ContinuousAt (fun q' : (B → ℝ) × ℂ => q'.2 - q.2) q := continuousAt_snd.sub continuousAt_const
      have a2 := a1.prodMk (hvc.continuousAt.comp (hXc q hq))
      have a3 : Tendsto (fun q' : (B → ℝ) × ℂ => (q'.2 - q.2, vc cs (X (Tc χ true (-1) q')).1)) (𝓝 q) (𝓝 (q.2 - q.2, vc cs (X (Tc χ true (-1) q)).1)) := a2
      rwa [sub_self] at a3
    filter_upwards [(Tc_cont cs χ true (-1) (fun j => (hVS _ hq.1 j).1)).eventually hev, h5, h8.eventually (hom_ev hg)] with q' h6 h7 h9
    rw [hx, smul_smul, ← Complex.exp_add, show -(r * q.2) + r * q'.2 = 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * (q'.2 - q.2) by show -(2 / ((m : ℂ) * (χ.order : ℂ) + 2) * q.2) + 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * q'.2 = _; ring]
    rw [h9, h6, sm_apply, smul_smul, ← Complex.exp_add, add_sub_cancel]
    funext j
    rw [Pi.smul_apply, smul_eq_mul]
    unfold Pm Vt Tc
    by_cases hj : χ.colour j = true
    · simp only [hj, ite_true]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hVS _ h7 j).1, ← mul_assoc, ← Complex.exp_add, show q'.2 + ((-1 : ℝ) : ℂ) * q'.2 = 0 by push_cast; ring, Complex.exp_zero, one_mul]
    · simp only [hj, Bool.false_eq_true, ite_false]
  · have h5 := hT (v, (s : ℂ)) ⟨hv, by simpa using hs, by simpa using hA⟩
    have hTr : Tc χ true (-1) (v, (s : ℂ)) = fun j => if χ.colour j = true then ((-s + Real.log (v j) : ℝ) : ℂ) else (v j : ℂ) := by
      funext j
      simp only [Tc]
      split_ifs <;> push_cast <;> ring
    obtain ⟨⟨y, hy, hy'⟩, h6⟩ := h4 _ h5 (fun j => by rw [hTr]; dsimp only; split_ifs <;> exact Complex.ofReal_im _)
    have hρ := Real.exp_pos (2 / ((m : ℝ) * (χ.order : ℝ) + 2) * s)
    refine ⟨Real.exp (2 / ((m : ℝ) * (χ.order : ℝ) + 2) * s) • y, fun j => by rw [map_smul]; exact mul_pos hρ (hy j), ?_, fun j => ?_⟩
    · rw [hx, hy']
      funext i
      show Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * (s : ℂ)) * ((y i : ℝ) : ℂ) = ((Real.exp (2 / ((m : ℝ) * (χ.order : ℝ) + 2) * s) * y i : ℝ) : ℂ)
      push_cast; rfl
    · have hyc : y ∈ cCh M := fun j => (hy j).le
      have h7 := h6.self_of_nhds j
      rw [hy', ORTHM.edge_real cs hm hM hω hp hyc j, hTr] at h7
      unfold Vt at h7
      have hvj := (hVS _ hv j).1
      have hmh : (0 : ℝ) < (m : ℝ) * (χ.order : ℝ) + 2 := by positivity
      rw [ORTHM.PP_hom cs hm hM hω hp hyc hρ, ← Real.exp_mul, show 2 / ((m : ℝ) * (χ.order : ℝ) + 2) * s * (((m : ℝ) * (χ.order : ℝ) + 2) / 2) = s by field_simp, Pi.smul_apply, smul_eq_mul]
      by_cases hj : χ.colour j = true
      · simp only [hj, ite_true] at h7
        rw [← Complex.ofReal_exp, Real.exp_add, Real.exp_log hvj] at h7
        rw [ite_eq_left hj, show PP p y j = Real.exp (-s) * v j by exact_mod_cast h7, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      · simp only [hj, Bool.false_eq_true, ite_false] at h7
        rw [ite_eq_right hj, show PP p y j = v j by exact_mod_cast h7]

end End

end ENDSM
