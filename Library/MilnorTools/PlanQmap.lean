/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PlanCloses
public import Library.MilnorTools.BasisApply
public import Library.MilnorTools.OvSimpleIff

@[expose] public section

/-!
# The equivariant flat map at an even level

HAND PROOF.
1. For an even level `m` the edge basis `p_j` extends to polynomials with `p_k(s_j z) = p_k(z) + a_jk p_j(z)`. The structure `PD` holds these data.
2. `form_ex`. A sum over `W` and the weights of products of values of the `p_j` is a positive form `N` with `a_jk N_jj = -2 N_jk` and `N_jk² < N_jj N_kk` for `j ≠ k`. So `0 ≤ a_jk a_kj < 4`.
3. `a_bound`. The order of `s_j s_k` divides `m_jk`, so `a_jk a_kj ≤ 4 cos²(π/m_jk)` (`unity`). So `a_jk = 0` for two nodes of one colour.
4. `cls_all`. Restrict to the Coxeter plane. There the base pair of `I_2(h)` has the numbers `2 cos(dπ/h)` with `d = (m/2)h + 1`; they are computed at an eigenvector of the rotation (`two`). This gives a positive vector `s` with `∑_(j ≠ k) a_jk s_j = 2 cos(dπ/h) s_k`.
5. `perron`. A comparison with the positive eigenvector of the Coxeter graph makes each bound of step 3 an equality, with the sign `(-1)^(m/2)`. So there are numbers `c_k ≠ 0` with `c_k a_jk = -2 (α_j, α_k) c_j` (`numb`).
6. `qmap`. Let `Q(z)` be the point with `(α_k, Q(z)) = c_k p_k(z)`. By step 5 it commutes with each `s_j`, so with `W`. The other properties go over from the `p_k` by a linear isomorphism: the degree, the growth, the conjugation, the derivative that is invertible exactly at the regular points, the flat functions as linear combinations, and the signs on the chamber.

FIDELITY STATEMENT. This is a support file. It states no printed result. It gives the existence of the equivariant polynomial map at the even levels. The printed proposition on this map has its own Lean statement, `MilnorFibres.EvenMap.qmap_new`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

open Topology Filter

namespace EV6Q

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLRANK2 (R2 cc order_eq act_w_b)

open OBEDGE hiding order_ge IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open SOLM (IsSolm)

open BOUNDM (BVm)

open ORTHM (IsEdgeBasism)

open HREALM (EBm)

open TUBEM (PD Fm Fm_act Fm_smul Fm_an)

open CLHREAL (PR mem_PR wC wC_ptt pr_sj pr_sj_self ptt ptt_surj pr_ptt cv_add cv_smul)

open CLORTH (PP)

open CLRK2HOL (Xc vec sg sg_apply sg_cv sg_sg pr_sg sg_vec sg_tube sg_cl X_sg Y_sg X_sw Y_sw dl dl_dl sum_dl sum_B vec10 vec01 ro X_ro Y_ro ext_XY)

open CLSLICE (nd IsPv Lr Lc nd_col form_L sum_L pr_L Lc_cv Lc_apply pr_Ls tube_L ctube_L three_le pv_ex i2 i2_wb i2_fin i2c i2_R2)

local notation "gf" => F16.CoxeterMatrix.geometricForm

section Co

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- a simple reflection changes one coordinate -/
theorem wC_co (j : B) (z : B → ℂ) (i : B) : wC cs (cs.simple j) z i = z i - if i = j then 2 * pr M (simpleRoot j) z else 0 := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  rw [wC_ptt, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, pr_ptt]
  show ((((x - _ : B →₀ ℝ) i : ℝ) : ℂ) + Complex.I * (((y - _ : B →₀ ℝ) i : ℝ) : ℂ)) = (((x i : ℝ) : ℂ) + Complex.I * ((y i : ℝ) : ℂ)) - _
  by_cases h : i = j
  · subst h; simp [simpleRoot]; ring
  · simp [simpleRoot, Finsupp.single_apply, Ne.symm h, h]

/-- the coordinates of `s_j z` -/
theorem pr_s (j k : B) (z : B → ℂ) : pr M (simpleRoot k) (wC cs (cs.simple j) z) = pr M (simpleRoot k) z - 2 * ((gf M (simpleRoot j) (simpleRoot k) : ℝ) : ℂ) * pr M (simpleRoot j) z := by
  rw [pr_sj, F16.Glue.geometricRepresentation_simple_apply, CLSOL.pr_sub]; push_cast; ring

omit [DecidableEq B] in
/-- two entire functions with the same values on an open set are equal -/
theorem ent_ext {f g : (B → ℂ) → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z) {U : Set (B → ℂ)} (hU : IsOpen U) (h0 : U.Nonempty) (h : ∀ z ∈ U, f z = g z) (z : B → ℂ) : f z = g z := by
  obtain ⟨z₀, h0⟩ := h0
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf z) (fun z _ => hg z) (z₀ := z₀) (by filter_upwards [hU.mem_nhds h0] with z hz using h z hz)) z

include cs in
theorem tube_ne : (tube M).Nonempty := by
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  refine ⟨cv (∑ i, ω i), fun j => ?_⟩
  have h : ∀ i, gf M (simpleRoot j) (ω i) = if j = i then 1 else 0 := fun i => hω i j
  rw [CLSOL.pr_cv, Complex.ofReal_re, map_sum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]
  exact one_pos

/-- the two texts of the action of `g` on `V_ℂ` are the same map -/
theorem wC_eq (w : W) (z : B → ℂ) : EVEN.wC cs w z = CLHREAL.wC cs w z := by
  unfold EVEN.wC CLHREAL.wC
  rw [sum_apply]; rfl

end Co

section Sg

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

variable (r : R2 χ w b)

include r

/-- the swap keeps the solutions -/
theorem sol_sg {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSolm cs χ m f (sg w b z₀)) : IsSolm cs χ m (fun z => f (sg w b z)) z₀ := by
  rw [HREALM.isSol_iff] at hf ⊢
  set L := sg w b with hLd
  have hL : Tendsto L (𝓝 z₀) (𝓝 (L z₀)) := L.continuous.tendsto _
  refine ⟨hf.1.comp (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [hL.eventually hf.1.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, hL.eventually hf.1.eventually_analyticAt, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    simp only [ContinuousLinearMap.comp_apply]
    have h8 := sum_dl r (fun b' => (m : ℂ) * (pr M b' ξ * pr M b' η / pr M b' z * fderiv ℂ f (L z) (L (cv b'))))
    rw [← h8]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hLd, pr_sg r, pr_sg r, pr_sg r, sg_cv, dl_dl]
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2]

end Sg

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

variable (r : R2 χ w b) (hm : 1 ≤ m)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p)

include r hm hω hp

/-- each solution on the tube in the edge basis -/
theorem expand2 {F : (B → ℂ) → ℂ} (hF : BVm cs χ m (tube M) F) {z : B → ℂ} (hz : z ∈ closure (tube M)) :
    F z = F (vec w b ω 1 0) * p b z + F (vec w b ω 0 1) * p w z := by
  rw [BOUNDM.expand cs χ m hm r.irr hω hp.1 hp.2 hF z hz, sum_B r, vec10, vec01]

/-- `p_w ∘ σ = p_b` -/
theorem p_sg {z : B → ℂ} (hz : z ∈ closure (tube M)) : p w (sg w b z) = p b z := by
  have h1 : BVm cs χ m (tube M) fun z => p w (sg w b z) :=
    ⟨fun z hz => sol_sg r ((hp.1 w).1 _ ((sg_tube r).2 hz)), (hp.1 w).2.comp (sg w b).continuous.continuousOn fun z hz => (sg_cl r).2 hz⟩
  rw [expand2 r hm hω hp h1 hz, sg_vec r hω, sg_vec r hω, vec01, vec10, hp.2, hp.2, ite_eq_left rfl, ite_eq_right r.ne.symm]; ring

theorem p_sg' {z : B → ℂ} (hz : z ∈ closure (tube M)) : p b (sg w b z) = p w z := by
  rw [← p_sg r hm hω hp ((sg_cl r).2 hz), sg_sg]

end Two

section Sum

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

variable (r : R2 χ' w b) (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include r hh P

/-- **a solution of `W` restricts on the plane to a solution of `I_2(h)`**, at each point of the plane -/
theorem sol_L (ho : χ'.order = χ.order) {f : (B → ℂ) → ℂ} {z₀ : B' → ℂ} (hf : IsSolm cs χ m f (Lc χ ρ w b z₀)) : IsSolm cs' χ' m (fun z => f (Lc χ ρ w b z)) z₀ := by
  classical
  set L := Lc χ ρ w b with hLd
  have hL : Tendsto L (𝓝 z₀) (𝓝 (L z₀)) := L.continuous.tendsto _
  refine ⟨hf.1.comp (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [hL.eventually hf.1.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, hL.eventually hf.1.eventually_analyticAt, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    let A : (B →₀ ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun v => fderiv ℂ f (L z) (cv v)
        map_add' := fun v w => by rw [← map_add, cv_add]
        map_smul' := fun r v => by rw [cv_smul, map_smul]; simp }
    have k1 := CLSOL.pos_sum cs (fun u => (m : ℂ) * (pr M u (L ξ) * pr M u (L η) / pr M u (L z) * fderiv ℂ f (L z) (cv u))) fun u => by
      simp only [CLSOL.pr_neg, CLSOL.cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg]
    have k2 := CLSOL.pos_sum cs' (fun u => (m : ℂ) * (pr M' u ξ * pr M' u η / pr M' u z * ((fderiv ℂ f (L z)).comp L) (cv u))) fun u => by
      simp only [CLSOL.pr_neg, CLSOL.cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg]
    refine k1.trans (Eq.trans ?_ k2.symm)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    refine (sum_L r hh P A ξ η z).trans (Finset.sum_congr rfl fun u' _ => ?_)
    rw [ContinuousLinearMap.comp_apply, hLd, Lc_cv]; rfl
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2, ho]

end Sum

section Base

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

variable (r : R2 χ' w b) (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include r hh P

theorem bv_L (hM : IsIrreducible M) (ho : χ'.order = χ.order) {F : (B → ℂ) → ℂ} (h : BVm cs χ m (tube M) F) : BVm cs' χ' m (tube M') fun z => F (Lc χ ρ w b z) :=
  ⟨fun z hz => sol_L r hh P ho (h.1 _ (tube_L r hh P hz)), h.2.comp (Lc χ ρ w b).continuous.continuousOn fun z hz => ctube_L r hh P hM hz⟩

variable (hm : 1 ≤ m)

include hm

/-- **the base frame of `W` on the plane is the base pair of `I_2(h)`**, with positive factors -/
theorem base_L (hM : IsIrreducible M) (ho : χ'.order = χ.order) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p)
    {ω' : B' → B' →₀ ℝ} (hω' : F8.IsFundamentalWeights M' ω') {p' : B' → (B' → ℂ) → ℂ} (hp' : IsEdgeBasism cs' χ' m ω' p') :
    ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ z ∈ closure (tube M'), ∀ j, p j (Lc χ ρ w b z) = (s j : ℂ) * p' (nd w b (χ.colour j)) z := by
  have e1 : ∀ i, Lc χ ρ w b (cv (ω' i)) = re2c fun j => Lr χ ρ w b (ω' i) j := fun i => by rw [Lc_cv]; rfl
  have e2 : ∀ i k, prR M (simpleRoot k) (fun j => Lr χ ρ w b (ω' i) j) = if nd w b (χ.colour k) = i then ρ k else 0 := fun i k => by
    have h : gf M' (simpleRoot (nd w b (χ.colour k))) (ω' i) = if nd w b (χ.colour k) = i then 1 else 0 := hω' i _
    rw [prR_coe, form_L r hh P, h]; split_ifs <;> simp
  have e3 : ∀ i, (fun j => Lr χ ρ w b (ω' i) j) ∈ cCh M := fun i k => by rw [e2]; split_ifs; exacts [(P.pos k).le, le_rfl]
  refine ⟨fun j => PP p (fun k => Lr χ ρ w b (ω' (nd w b (χ.colour j))) k) j, fun j => ?_, fun z hz j => ?_⟩
  · have h1 := ORTHM.PP_sign cs hm hM hω hp (e3 (nd w b (χ.colour j))) j
    refine lt_of_le_of_ne h1.1 fun h => ?_
    have h2 := h1.2.1 h.symm
    rw [e2, ite_eq_left rfl] at h2
    exact (P.pos j).ne' h2
  · rw [BOUNDM.expand cs' χ' m hm r.irr hω' hp'.1 hp'.2 (bv_L r hh P hM ho (hp.1 j)) z hz, Finset.sum_eq_single (nd w b (χ.colour j)) (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h]
    · rw [e1, ORTHM.edge_real cs hm hM hω hp (e3 _)]
    · have h1 : PP p (fun k => Lr χ ρ w b (ω' i) k) j = 0 := (ORTHM.PP_sign cs hm hM hω hp (e3 i) j).2.2 (by rw [e2, ite_eq_right (Ne.symm hi)])
      show p j (Lc χ ρ w b (cv (ω' i))) * _ = 0
      rw [e1, ORTHM.edge_real cs hm hM hω hp (e3 _), h1]; simp

end Base

section Rank2

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B} {m : ℕ}

variable (r : R2 χ w b) (hm : 1 ≤ m)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ} (P : PD cs χ m p Q a)

include r hm hω hp P

/-- the swap exchanges the two polynomials -/
theorem Fm_sg (z : B → ℂ) : Fm Q (sg w b z) b = Fm Q z w ∧ Fm Q (sg w b z) w = Fm Q z b := by
  have h1 : ∀ z, Fm Q (sg w b z) b = Fm Q z w := ent_ext (fun z => (POLYM.eval_an (Q b) _).comp ((sg w b).analyticAt z)) (fun z => POLYM.eval_an (Q w) z) isOpen_tube (tube_ne cs) fun z hz => by
    show MvPolynomial.eval _ (Q b) = MvPolynomial.eval z (Q w)
    rw [P.cl b _ ((sg_cl r).2 (subset_closure hz)), P.cl w _ (subset_closure hz), p_sg' r hm hω hp (subset_closure hz)]
  exact ⟨h1 z, by rw [← h1, sg_sg]⟩

/-- **the numbers of `I_2(h)`**: `2 cos(d π/h)`, `d` the degree -/
theorem two : (a w b : ℝ) = 2 * Real.cos ((m / 2 * χ.order + 1 : ℕ) * (Real.pi / χ.order)) ∧ a b w = a w b := by
  set d := m / 2 * χ.order + 1 with hd
  obtain ⟨x, hx⟩ : ∃ x : B →₀ ℝ, True := ⟨0, trivial⟩
  have hne := r.ne
  set lam : ℂ := Complex.exp ((Real.pi / χ.order : ℝ) * Complex.I) with hlam
  have hl0 : lam ≠ 0 := Complex.exp_ne_zero _
  have hcc : (cc χ.order : ℂ) = lam + lam⁻¹ := by
    unfold cc
    rw [hlam, ← Complex.exp_neg, ← neg_mul]; push_cast
    rw [Complex.cos]; ring
  let z : B → ℂ := vec w b ω 1 (-lam)
  have hX : Xc M b z = 1 := CLRK2HOL.X_vec r hω _ _
  have hY : Xc M w z = -lam := CLRK2HOL.Y_vec r hω _ _
  have hz0 : z ≠ 0 := fun h => by rw [h, map_zero] at hX; exact zero_ne_one hX
  have hro : ro cs w b z = lam • z := by
    refine ext_XY r ?_ ?_
    · rw [X_ro r, hY, map_smul, hX, smul_eq_mul]; ring
    · rw [Y_ro r, hX, hY, map_smul, hY, smul_eq_mul, hcc]; field_simp; ring
  have e0 : ro cs w b z = sg w b (wC cs (cs.simple w) z) := rfl
  have e1 : lam ^ d * Fm Q z b = -Fm Q z w := by
    have h1 := congrFun (Fm_smul cs P lam z) b
    rw [← hro, e0, (Fm_sg r hm hω hp P _).1, Fm_act cs P, P.neg] at h1
    rw [Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]; push_cast; ring
  have e2 : lam ^ d * Fm Q z w = Fm Q z b + a w b * Fm Q z w := by
    have h1 := congrFun (Fm_smul cs P lam z) w
    rw [← hro, e0, (Fm_sg r hm hω hp P _).2, Fm_act cs P] at h1
    rw [Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
  have hb0 : Fm Q z b ≠ 0 := fun h => by
    have h1 : Fm Q z w = 0 := by rw [h, mul_zero] at e1; rw [← neg_eq_zero, ← e1]
    refine hz0 (TUBEM.null cs P hm r.irr hω hp (funext fun i => ?_))
    rcases r.all i with rfl | rfl
    · exact h1
    · exact h
  have hL0 : lam ^ d ≠ 0 := pow_ne_zero _ hl0
  have e3 : (a w b : ℂ) = lam ^ d + (lam ^ d)⁻¹ := by
    have h1 : Fm Q z w = -(lam ^ d * Fm Q z b) := by rw [e1, neg_neg]
    rw [h1] at e2
    have h2 : (a w b : ℂ) * lam ^ d = lam ^ d * lam ^ d + 1 := mul_right_cancel₀ hb0 (by linear_combination e2)
    field_simp; linear_combination h2
  refine ⟨?_, ?_⟩
  · have h1 : lam ^ d = Complex.exp (((d : ℕ) * (Real.pi / χ.order) : ℝ) * Complex.I) := by
      rw [hlam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : ((a w b : ℝ) : ℂ) = ((2 * Real.cos ((d : ℕ) * (Real.pi / χ.order)) : ℝ) : ℂ) := by
      have h3 : ∀ x : ℝ, ((2 * Real.cos x : ℝ) : ℂ) = Complex.exp (x * Complex.I) + Complex.exp (-x * Complex.I) := fun x => by
        push_cast; rw [Complex.cos]; ring
      rw [e3, h1, h3, ← Complex.exp_neg, ← neg_mul]
    exact_mod_cast h2
  ·
    have h1 : ∀ u, sg w b (wC cs (cs.simple b) u) = wC cs (cs.simple w) (sg w b u) := fun u => by
      funext i
      rw [sg_apply, wC_co, wC_co, sg_apply]
      have h2 : pr M (simpleRoot w) (sg w b u) = pr M (simpleRoot b) u := Y_sg r u
      have h3 : (Equiv.swap w b i = b) ↔ i = w := by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      rw [h2]; simp only [h3]
    have h2 : ∀ u, (a b w : ℂ) * Fm Q u b = a w b * Fm Q u b := fun u => by
      have k1 := Fm_act cs P b u w
      have k2 := Fm_act cs P w (sg w b u) b
      rw [← h1, (Fm_sg r hm hω hp P _).1, (Fm_sg r hm hω hp P _).1, (Fm_sg r hm hω hp P _).2, k1] at k2
      exact add_left_cancel k2
    exact_mod_cast mul_right_cancel₀ hb0 (h2 z)

end Rank2

end EV6Q

open Topology Filter

namespace EV6Q

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLRANK2 (R2 cc order_eq act_w_b)

open OBEDGE hiding order_ge IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open SOLM (IsSolm)

open BOUNDM (BVm)

open ORTHM (IsEdgeBasism)

open HREALM (EBm)

open TUBEM (PD Fm Fm_act Fm_smul Fm_an)

open CLHREAL (PR mem_PR wC wC_ptt wC_mul wC_one wC_cv pr_sj pr_sj_self ptt ptt_surj pr_ptt cv_add cv_smul)

open CLBOUND (CJ CJ_apply CJ_CJ CJ_tube)

open CLSLICE (nd IsPv Lr Lc nd_col form_L sum_L pr_L Lc_cv Lc_apply pr_Ls tube_L ctube_L three_le pv_ex i2 i2_wb i2_fin i2c i2_R2)

local notation "gf" => F16.CoxeterMatrix.geometricForm

section PF

/-- the comparison with a positive eigenvector -/
theorem perron {B : Type} [Fintype B] {b e : B → B → ℝ} {x ρ : B → ℝ} {μ ε : ℝ} (hε : ε * ε = 1) (hx : ∀ j, 0 < x j) (hρ : ∀ j, 0 < ρ j) (hb : ∀ j k, ε * b j k ≤ e j k)
    (h1 : ∀ k, ∑ j, b j k * x j = ε * μ * x k) (h2 : ∀ j, ∑ k, e j k * ρ k = μ * ρ j) (j k : B) : ε * b j k = e j k := by
  have h3 : ∑ j, ∑ k, (e j k - ε * b j k) * (x j * ρ k) = 0 := by
    have k1 : ∑ j, ∑ k, e j k * (x j * ρ k) = ∑ j, μ * (x j * ρ j) := Finset.sum_congr rfl fun j _ => by
      rw [← mul_left_comm, ← h2 j, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have k2 : ∑ j, ∑ k, ε * b j k * (x j * ρ k) = ∑ j, μ * (x j * ρ j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ∑ j, ε * b j k * (x j * ρ k) = ε * ρ k * ∑ j, b j k * x j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this, h1]; linear_combination μ * x k * ρ k * hε
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [k1, k2, sub_self]
  have h4 : ∀ j k, 0 ≤ (e j k - ε * b j k) * (x j * ρ k) := fun j k => mul_nonneg (sub_nonneg.2 (hb j k)) (mul_pos (hx j) (hρ k)).le
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun k _ => h4 j k).1 h3 j (Finset.mem_univ j)
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h4 j k).1 h5 k (Finset.mem_univ k)
  have h7 := (mul_eq_zero.1 h6).resolve_right (mul_pos (hx j) (hρ k)).ne'
  linarith

/-- a root of unity `μ` with `μ + 1/μ = t - 2`, `0 < t < 4`: then `t ≤ 4 cos²(π/N)` -/
theorem unity {t : ℝ} (h0 : 0 < t) (h4 : t < 4) {N : ℕ} (hN : 0 < N) (h : ∀ μ : ℂ, μ ^ 2 - (t - 2 : ℝ) * μ + 1 = 0 → μ ^ N = 1) : t ≤ 4 * Real.cos (Real.pi / N) ^ 2 := by
  set φ := Real.arccos ((t - 2) / 2) with hφ
  have hc : Real.cos φ = (t - 2) / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hφ0 : 0 < φ := Real.arccos_pos.2 (by linarith)
  have hφ1 : φ ≤ Real.pi := Real.arccos_le_pi _
  have h1 : Complex.exp (φ * Complex.I) ^ 2 - (t - 2 : ℝ) * Complex.exp (φ * Complex.I) + 1 = 0 := by
    have k1 : ((t - 2 : ℝ) : ℂ) = Complex.exp (φ * Complex.I) + Complex.exp (-φ * Complex.I) := by
      have : t - 2 = 2 * Real.cos φ := by rw [hc]; ring
      rw [this]; push_cast; rw [Complex.cos]; ring
    have k2 : Complex.exp (-φ * Complex.I) * Complex.exp (φ * Complex.I) = 1 := by rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    rw [k1]; linear_combination -k2
  have h2 := h _ h1
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h2
  obtain ⟨n, hn⟩ := h2
  have h3 : (N : ℝ) * φ = n * (2 * Real.pi) := by
    have : ((N * φ : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; exact mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hn)
    exact_mod_cast this
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ n := by
    have k1 : (0 : ℝ) < n * (2 * Real.pi) := by rw [← h3]; positivity
    have k2 : (0 : ℝ) < n := pos_of_mul_pos_left k1 (by positivity)
    exact_mod_cast (by exact_mod_cast k2 : 0 < n)
  have h5 : 2 * (Real.pi / N) ≤ φ := by
    have : 2 * (Real.pi / N) = 2 * Real.pi / N := by ring
    rw [this, div_le_iff₀ hN']; nlinarith [Real.pi_pos]
  have h6 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hφ1 h5
  rw [Real.cos_two_mul, hc] at h6; linarith

end PF

section Num

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable (hm : 1 ≤ m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ} (P : PD cs χ m p Q a)

include hm hM hω hp P

theorem Fm_edge (i k : B) : Fm Q (cv (ω i)) k = if i = k then 1 else 0 := by
  have h1 : cv (ω i) ∈ closure (tube M) := by
    rw [CLBOUND.closure_tube cs χ hM]
    intro j
    have h2 : gf M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω i j
    rw [CLSOL.pr_cv, Complex.ofReal_re, h2]; split_ifs <;> norm_num
  show MvPolynomial.eval _ (Q k) = _
  rw [P.cl k _ h1, hp.2]

/-- the polynomials commute with the complex conjugation -/
theorem Fm_conj (z : B → ℂ) (k : B) : Fm Q (CJ B z) k = (starRingEnd ℂ) (Fm Q z k) := by
  obtain ⟨q, E⟩ := HREALM.ex_model' cs hm hM hω hp
  have h1 : ∀ z, (starRingEnd ℂ) (Fm Q (CJ B z) k) = MvPolynomial.eval z (MvPolynomial.map (starRingEnd ℂ) (Q k)) := fun z => by
    have h2 := MvPolynomial.eval₂_comp_left (starRingEnd ℂ) (RingHom.id ℂ) (CJ B z) (Q k)
    rw [MvPolynomial.eval_map]
    refine h2.trans ?_
    congr 1
    funext i; show (starRingEnd ℂ) ((CJ B z) i) = z i
    rw [CJ_apply, Complex.conj_conj]
  have h3 : ∀ z, MvPolynomial.eval z (MvPolynomial.map (starRingEnd ℂ) (Q k)) = MvPolynomial.eval z (Q k) :=
    ent_ext (fun z => POLYM.eval_an _ z) (fun z => POLYM.eval_an _ z) isOpen_tube (tube_ne cs) fun z hz => by
      rw [← h1]
      show (starRingEnd ℂ) (MvPolynomial.eval _ (Q k)) = _
      rw [P.cl k _ (subset_closure (CJ_tube hz)), P.cl k _ (subset_closure hz)]
      exact E.conj cs hm hM hω k z hz
  have h4 := h1 z
  rw [h3] at h4
  rw [← Complex.conj_conj (Fm Q (CJ B z) k), h4]; rfl

/-- the values at the real points are real -/
theorem Fm_real (v : B →₀ ℝ) (k : B) : (((Fm Q (cv v) k).re : ℝ) : ℂ) = Fm Q (cv v) k := by
  refine Complex.conj_eq_iff_re.1 ?_
  rw [← Fm_conj hm hM hω hp P]; congr 1
  funext i; exact Complex.conj_ofReal _

/-- the averaged form -/
theorem form_ex : ∃ N : B → B → ℝ, (∀ j, 0 < N j j) ∧ (∀ j k, N j k = N k j) ∧ (∀ j k, a j k * N j j = -2 * N j k) ∧ ∀ j k, j ≠ k → N j k ^ 2 < N j j * N k k := by
  classical
  have := Fintype.ofFinite W
  let q : B → W × B → ℝ := fun j x => (Fm Q (wC cs x.1 (cv (ω x.2))) j).re
  have hq : ∀ j g i, ((q j (g, i) : ℝ) : ℂ) = Fm Q (wC cs g (cv (ω i))) j := fun j g i => by
    show (((Fm Q (wC cs g (cv (ω i))) j).re : ℝ) : ℂ) = _
    rw [wC_cv]; exact Fm_real hm hM hω hp P _ j
  have hs : ∀ j k g i, q k (cs.simple j * g, i) = q k (g, i) + a j k * q j (g, i) := fun j k g i => by
    have h1 : ((q k (cs.simple j * g, i) : ℝ) : ℂ) = ((q k (g, i) + a j k * q j (g, i) : ℝ) : ℂ) := by
      push_cast; rw [hq, hq, hq, wC_mul]; exact Fm_act cs P j _ k
    exact_mod_cast h1
  have h1 : ∀ j k, q k (1, j) = if j = k then 1 else 0 := fun j k => by
    have h2 := hq k 1 j
    rw [wC_one, Fm_edge hm hM hω hp P] at h2
    split_ifs at h2 ⊢ <;> exact_mod_cast h2
  refine ⟨fun j k => ∑ x, q j x * q k x, fun j => ?_, fun j k => Finset.sum_congr rfl fun x _ => mul_comm _ _, fun j k => ?_, fun j k hjk => ?_⟩
  · refine Finset.sum_pos' (fun x _ => mul_self_nonneg _) ⟨(1, j), Finset.mem_univ _, ?_⟩
    rw [h1]; simp
  · let e : W × B ≃ W × B := (Equiv.mulLeft (cs.simple j)).prodCongr (Equiv.refl B)
    have h2 : ∑ x, q j x * q k x = ∑ x, q j (e x) * q k (e x) := (Equiv.sum_comp e fun x => q j x * q k x).symm
    have h3 : ∀ x, q j (e x) * q k (e x) = -(q j x * q k x) - a j k * (q j x * q j x) := fun x => by
      obtain ⟨g, i⟩ := x
      show q j (cs.simple j * g, i) * q k (cs.simple j * g, i) = _
      rw [hs, hs, P.neg]; ring
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at h2
    show a j k * ∑ x, q j x * q j x = -2 * ∑ x, q j x * q k x
    linarith
  · set A := ∑ x, q j x * q j x with hA
    set C := ∑ x, q j x * q k x with hC
    set D := ∑ x, q k x * q k x with hD
    have hA0 : 0 < A := Finset.sum_pos' (fun x _ => mul_self_nonneg _) ⟨(1, j), Finset.mem_univ _, by rw [h1]; simp⟩
    have h2 : 0 < ∑ x, (A * q k x - C * q j x) * (A * q k x - C * q j x) := by
      refine Finset.sum_pos' (fun x _ => mul_self_nonneg _) ⟨(1, k), Finset.mem_univ _, ?_⟩
      rw [h1, h1, ite_eq_left rfl, ite_eq_right (Ne.symm hjk)]; nlinarith
    have h3 : ∑ x, (A * q k x - C * q j x) * (A * q k x - C * q j x) = A * A * D - 2 * A * C * C + C * C * A := by
      have h4 : ∑ x, (A * q k x - C * q j x) * (A * q k x - C * q j x) = ∑ x, (A * A * (q k x * q k x) - 2 * A * C * (q j x * q k x) + C * C * (q j x * q j x)) := Finset.sum_congr rfl fun x _ => by ring
      rw [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h3] at h2
    have : 0 < A * (A * D - C ^ 2) := by nlinarith
    linarith [pos_of_mul_pos_right this hA0.le]

/-- **the bound**: `a_jk a_kj ≤ 4 cos²(π/m_jk)` -/
theorem a_bound {j k : B} (hjk : j ≠ k) (h0 : 0 < a j k * a k j) (h4 : a j k * a k j < 4) : a j k * a k j ≤ 4 * Real.cos (Real.pi / M j k) ^ 2 := by
  rcases Nat.eq_zero_or_pos (M j k) with h | hN
  · rw [h]; simp; exact h4.le
  refine unity h0 h4 hN fun μ hμ => ?_
  have ha : (a j k : ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul h0.ne'
  let l : (B → ℂ) → ℂ := fun u => a j k * Fm Q u j + (μ + 1) * Fm Q u k
  have h1 : ∀ u, l (wC cs (cs.simple j * cs.simple k) u) = μ * l u := fun u => by
    show a j k * Fm Q _ j + (μ + 1) * Fm Q _ k = μ * (a j k * Fm Q u j + (μ + 1) * Fm Q u k)
    rw [wC_mul, Fm_act cs P j _ j, Fm_act cs P j _ k, Fm_act cs P k u j, Fm_act cs P k u k, P.neg, P.neg]
    push_cast at hμ ⊢
    linear_combination (-Fm Q u k) * hμ
  have h2 : ∀ n u, l (wC cs ((cs.simple j * cs.simple k) ^ n) u) = μ ^ n * l u := fun n => by
    induction n with
    | zero => intro u; rw [pow_zero, wC_one, pow_zero, one_mul]
    | succ n ih => intro u; rw [pow_succ, wC_mul, ih, h1, pow_succ]; ring
  have h3 := h2 (M j k) (cv (ω j))
  have h5 : l (cv (ω j)) = a j k := by
    show a j k * Fm Q _ j + (μ + 1) * Fm Q _ k = _
    rw [Fm_edge hm hM hω hp P, Fm_edge hm hM hω hp P, ite_eq_left rfl, ite_eq_right hjk]; ring
  rw [cs.simple_mul_simple_pow, wC_one, h5] at h3
  exact mul_right_cancel₀ ha (by rw [← h3, one_mul])

end Num

end EV6Q

open Topology Filter

namespace EV6Q

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLRANK2 (R2 cc order_eq act_w_b)

open OBEDGE hiding order_ge IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open SOLM (IsSolm)

open BOUNDM (BVm)

open ORTHM (IsEdgeBasism)

open HREALM (EBm)

open TUBEM (PD Fm Fm_act Fm_smul Fm_an)

open CLHREAL (PR mem_PR wC wC_ptt wC_mul wC_one wC_cv pr_sj pr_sj_self ptt ptt_surj pr_ptt cv_add cv_smul)

open CLSLICE (nd IsPv Lr Lc nd_col col_nd form_L sum_L pr_L Lc_cv Lc_apply pr_Ls tube_L ctube_L three_le pv_ex i2 i2_wb i2_fin i2c i2_R2)

local notation "gf" => F16.CoxeterMatrix.geometricForm

section Cls

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable (hm : 1 ≤ m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ} (P : PD cs χ m p Q a)

include P in
/-- the product of reflections of one colour -/
theorem refl_S (h0 : ∀ i j, i ≠ j → χ.colour i = χ.colour j → a i j = 0) (c : Bool) (y : B → ℂ) (S : Finset B) : (∀ j ∈ S, χ.colour j = c) →
    ∃ y' : B → ℂ, (∀ i, y' i = y i - if i ∈ S then 2 * pr M (simpleRoot i) y else 0) ∧ (∀ k, Fm Q y' k = Fm Q y k + ∑ j ∈ S, (a j k : ℂ) * Fm Q y j) ∧
      ∀ i, χ.colour i = c → i ∉ S → pr M (simpleRoot i) y' = pr M (simpleRoot i) y := by
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨y, fun i => by simp, fun k => by simp, fun i _ _ => rfl⟩
  | insert j S hj ih =>
    intro hS
    obtain ⟨y', h1, h2, h3⟩ := ih fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have hc : χ.colour j = c := hS j (Finset.mem_insert_self _ _)
    refine ⟨wC cs (cs.simple j) y', fun i => ?_, fun k => ?_, fun i hi hi' => ?_⟩
    · rw [wC_co, h1, h3 j hc hj]
      by_cases h : i = j
      · subst h; rw [ite_eq_right hj, ite_eq_left rfl, ite_eq_left (Finset.mem_insert_self _ _)]; ring
      · simp only [h, Finset.mem_insert, false_or, ite_false, sub_zero]
    · have h4 : Fm Q y' j = Fm Q y j := by
        rw [h2, Finset.sum_eq_zero, add_zero]
        intro i hi
        rw [h0 i j (fun h => hj (h ▸ hi)) (by rw [hc, hS i (Finset.mem_insert_of_mem hi)])]; simp
      rw [Fm_act cs P, h2, h4, Finset.sum_insert hj]; ring
    · have hij : j ≠ i := fun h => hi' (h ▸ Finset.mem_insert_self _ _)
      rw [pr_s, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (by rw [hc, hi]), h3 i hi fun h => hi' (Finset.mem_insert_of_mem h)]; simp

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

variable (r : R2 χ' w b) (hh : M' w b = χ.order) {ρ : B → ℝ} (V : IsPv χ ρ)

variable {ω' : B' → B' →₀ ℝ} (hω' : F8.IsFundamentalWeights M' ω') {p' : B' → (B' → ℂ) → ℂ} (hp' : IsEdgeBasism cs' χ' m ω' p') {Q' : B' → MvPolynomial B' ℂ} {a' : B' → B' → ℝ} (P' : PD cs' χ' m p' Q' a')

include hm hM hω hp P r hh V hω' hp' P'

/-- **the class sums**: a positive vector `s` with `∑_(j ≠ k) a_jk s_j = 2 cos(d π/h) s_k` -/
theorem cls (h0 : ∀ i j, i ≠ j → χ.colour i = χ.colour j → a i j = 0) (ho : χ'.order = χ.order) :
    ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ k, ∑ j, (if j = k then 0 else a j k * s j) = 2 * Real.cos ((m / 2 * χ.order + 1 : ℕ) * (Real.pi / χ.order)) * s k := by
  obtain ⟨s, hs, hsp⟩ := base_L r hh V hm hM ho hω hp hω' hp'
  refine ⟨s, hs, fun k => ?_⟩
  obtain ⟨t1, t2⟩ := two r hm hω' hp' P'
  rw [ho] at t1
  set A := 2 * Real.cos ((m / 2 * χ.order + 1 : ℕ) * (Real.pi / χ.order)) with hA
  have hL : ∀ j z, Fm Q (Lc χ ρ w b z) j = s j * Fm Q' z (nd w b (χ.colour j)) := fun j =>
    ent_ext (fun z => (POLYM.eval_an (Q j) _).comp ((Lc χ ρ w b).analyticAt z)) (fun z => analyticAt_const.mul (POLYM.eval_an (Q' _) z)) isOpen_tube (tube_ne cs') fun z hz => by
      show MvPolynomial.eval _ (Q j) = s j * MvPolynomial.eval z (Q' _)
      rw [P.cl j _ (ctube_L r hh V hM (subset_closure hz)), P'.cl _ _ (subset_closure hz), hsp z (subset_closure hz)]
  set c := !χ.colour k with hc
  have hck : ∀ {j}, χ.colour j = c → nd w b (χ.colour j) = nd w b c := fun h => by rw [h]
  have hnd : nd w b c ≠ nd w b (χ.colour k) := fun h => by
    have := congrArg χ'.colour h
    rw [col_nd r, col_nd r, hc] at this
    exact Bool.not_ne_self _ this
  have ha' : a' (nd w b c) (nd w b (χ.colour k)) = A := by
    rw [hc]
    cases χ.colour k
    · exact t2.trans t1
    · exact t1
  let S : Finset B := Finset.univ.filter fun j => χ.colour j = c
  have hS : ∀ {j}, j ∈ S ↔ χ.colour j = c := fun {j} => by simp [S]
  let z : B' → ℂ := cv (ω' (nd w b c))
  obtain ⟨y', h1, h2, -⟩ := refl_S P h0 c (Lc χ ρ w b z) S fun j hj => hS.1 hj
  have h3 : y' = Lc χ ρ w b (wC cs' (cs'.simple (nd w b c)) z) := by
    funext i
    rw [h1, Lc_apply, Lc_apply, wC_co, pr_Ls r hh V]
    by_cases h : χ.colour i = c
    · rw [ite_eq_left (hS.2 h), ite_eq_left (hck h), hck h]; ring
    · rw [ite_eq_right fun h' => h (hS.1 h'), ite_eq_right fun h' => h ?_]
      · ring
      · have := congrArg χ'.colour h'
        rwa [col_nd r, col_nd r] at this
  have h4 := h2 k
  have e1 : ∀ i, Fm Q' z i = if nd w b c = i then 1 else 0 := fun i => Fm_edge hm r.irr hω' hp' P' _ i
  rw [h3, hL, hL, Fm_act cs' P', ha', e1, e1, ite_eq_left rfl, ite_eq_right hnd] at h4
  have h5 : ∀ j ∈ S, (a j k : ℂ) * Fm Q (Lc χ ρ w b z) j = ((if j = k then 0 else a j k * s j : ℝ) : ℂ) := fun j hj => by
    have hjk : j ≠ k := fun h => by
      have := hS.1 hj; rw [h, hc] at this; exact Bool.not_ne_self _ this.symm
    rw [hL, e1, ite_eq_left (hck (hS.1 hj)).symm, ite_eq_right hjk]; push_cast; ring
  rw [Finset.sum_congr rfl h5, ← Complex.ofReal_sum] at h4
  have h6 : ∑ j, (if j = k then 0 else a j k * s j) = ∑ j ∈ S, (if j = k then 0 else a j k * s j) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
    split_ifs with h
    · rfl
    · rw [h0 j k h (by
        have := mt hS.2 hj
        rw [hc] at this
        cases h7 : χ.colour j <;> cases h8 : χ.colour k <;> simp_all), zero_mul]
  rw [h6]
  have h7 : ((s k * A : ℝ) : ℂ) = ((∑ j ∈ S, (if j = k then 0 else a j k * s j) : ℝ) : ℂ) := by
    push_cast at h4 ⊢; linear_combination h4
  have h8 : s k * A = ∑ j ∈ S, (if j = k then 0 else a j k * s j) := by exact_mod_cast h7
  rw [← h8, mul_comm]

end Cls

section Numb

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable (hm : 1 ≤ m) (he : Even m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p) {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ} (P : PD cs χ m p Q a)

include hm he hM hω hp P

/-- the class sums for each `W` of rank at least two -/
theorem cls_all (h2 : 2 ≤ Fintype.card B) (h0 : ∀ i j, i ≠ j → χ.colour i = χ.colour j → a i j = 0) :
    ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ k, ∑ j, (if j = k then 0 else a j k * s j) = 2 * Real.cos ((m / 2 * χ.order + 1 : ℕ) * (Real.pi / χ.order)) * s k := by
  have h3 := three_le cs χ hM h2
  have h1 : χ.order ≠ 1 := by omega
  obtain ⟨ρ, V⟩ := pv_ex cs χ hM h2
  have hf := i2_fin χ.order h1 (by omega)
  obtain ⟨ω', hω'⟩ := F8.exists_isFundamentalWeights (i2 χ.order h1).toCoxeterSystem
  have r : R2 (i2c χ.order h1) false true := i2_R2 χ.order h3
  have hh : i2 χ.order h1 false true = χ.order := i2_wb _ _
  have hor : (i2c χ.order h1).order = χ.order := by rw [order_eq r]; exact hh
  obtain ⟨p', q', E'⟩ := EBm.ex (cs := (i2 χ.order h1).toCoxeterSystem) hm r.irr (i2c χ.order h1) hω'
  have hp' : IsEdgeBasism (i2 χ.order h1).toCoxeterSystem (i2c χ.order h1) m ω' p' := ⟨E'.bv, E'.edge _ hω'⟩
  obtain ⟨Q', a', P'⟩ := PD.ex (i2 χ.order h1).toCoxeterSystem hm he r.irr hω' hp'
  exact cls hm hM hω hp P r hh V hω' hp' P' h0 hor

/-- **the numbers of the simple reflections**, with the sign `(-1)^(m/2)`: there are `c_k`, not 0, of the sign `ε_k`, with `c_k a_jk = -2 (α_j, α_k) c_j` -/
theorem numb : ∃ c : B → ℝ, (∀ k, 0 < EVEN.ep χ m k * c k) ∧ ∀ j k, c k * a j k = -2 * gf M (simpleRoot j) (simpleRoot k) * c j := by
  obtain ⟨N, n1, n2, n3, n4⟩ := form_ex hm hM hω hp P
  have t0 : ∀ j k, a j k * a k j * (N j j * N k k) = 4 * N j k ^ 2 := fun j k => by
    have h1 := n3 j k; have h2 := n3 k j
    rw [n2 k j] at h2
    linear_combination (a k j * N k k) * h1 - 2 * N j k * h2
  have t1 : ∀ j k, 0 ≤ a j k * a k j := fun j k => by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) (mul_pos (n1 j) (n1 k))
    rw [t0] at this; nlinarith [sq_nonneg (N j k)]
  have t2 : ∀ j k, j ≠ k → a j k * a k j ≤ 4 * Real.cos (Real.pi / M j k) ^ 2 := fun j k h => by
    rcases (t1 j k).eq_or_lt with h1 | h1
    · rw [← h1]; positivity
    · refine a_bound hm hM hω hp P h h1 (lt_of_mul_lt_mul_right ?_ (mul_pos (n1 j) (n1 k)).le)
      rw [t0]; linarith [n4 j k h]
  let q : B → ℝ := fun j => Real.sqrt (N j j)
  have hq : ∀ j, 0 < q j := fun j => Real.sqrt_pos.2 (n1 j)
  have hq2 : ∀ j, q j * q j = N j j := fun j => Real.mul_self_sqrt (n1 j).le
  let g : B → B → ℝ := fun j k => a j k * q j / q k
  have g1 : ∀ j k, g j k * g j k = a j k * a k j := fun j k => by
    have h1 : a j k * (q j * q j) = a k j * (q k * q k) := by rw [hq2, hq2, n3, n3, n2]
    have h2 := (hq k).ne'
    show a j k * q j / q k * (a j k * q j / q k) = _
    field_simp
    linear_combination a j k * h1
  have hc0 : ∀ j k, j ≠ k → 0 ≤ Real.cos (Real.pi / M j k) := fun j k h => by
    rcases Nat.eq_zero_or_pos (M j k) with h1 | h1
    · rw [h1]; simp
    · have h2 : 2 ≤ M j k := by have := M.off_diagonal j k h; omega
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have : 0 ≤ Real.pi / (M j k : ℝ) := by positivity
        linarith [Real.pi_pos]
      · exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast h2)
  have g2 : ∀ j k, j ≠ k → |g j k| ≤ 2 * Real.cos (Real.pi / M j k) := fun j k h => by
    refine abs_le_of_sq_le_sq ?_ (by linarith [hc0 j k h])
    rw [sq, g1]; linarith [t2 j k h]
  have h0 : ∀ i j, i ≠ j → χ.colour i = χ.colour j → a i j = 0 := fun i j h h1 => by
    have h2 := g2 i j h
    rw [F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ h h1] at h2
    have h3 : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by exact_mod_cast Real.cos_pi_div_two
    rw [h3, mul_zero] at h2
    have h4 : g i j = 0 := abs_nonpos_iff.1 h2
    have h5 : a i j * q i / q j = 0 := h4
    rcases div_eq_zero_iff.1 h5 with h6 | h6
    · exact (mul_eq_zero.1 h6).resolve_right (hq i).ne'
    · exact absurd h6 (hq j).ne'
  set ε : ℝ := (-1) ^ (m / 2) with hε
  have hεε : ε * ε = 1 := by rw [hε, ← mul_pow]; norm_num
  have key : ∀ j k, j ≠ k → ε * g j k = 2 * Real.cos (Real.pi / M j k) := fun j k hjk => by
    have h2 : 2 ≤ Fintype.card B := by
      have : Nontrivial B := ⟨j, k, hjk⟩
      exact Fintype.one_lt_card
    obtain ⟨s, hs, hsk⟩ := cls_all hm he hM hω hp P h2 h0
    obtain ⟨ρ, V⟩ := pv_ex cs χ hM h2
    have hA : 2 * Real.cos ((m / 2 * χ.order + 1 : ℕ) * (Real.pi / χ.order)) = ε * (2 * Real.cos (Real.pi / χ.order)) := by
      have ho : (χ.order : ℝ) ≠ 0 := by
        have := three_le cs χ hM h2
        exact_mod_cast (by omega : χ.order ≠ 0)
      have h3 : ((m / 2 * χ.order + 1 : ℕ) : ℝ) * (Real.pi / χ.order) = Real.pi / χ.order + ((m / 2 : ℕ) : ℝ) * Real.pi := by push_cast; field_simp; ring
      rw [h3, Real.cos_add_nat_mul_pi]; ring
    have h4 := perron (b := fun j k => if j = k then 0 else g j k) (e := fun j k => if j = k then 0 else 2 * Real.cos (Real.pi / M j k)) (x := fun j => s j / q j) (ρ := ρ) (μ := 2 * Real.cos (Real.pi / χ.order)) hεε
      (fun j => div_pos (hs j) (hq j)) V.pos (fun j k => by
        split_ifs with h
        · rw [mul_zero]
        · refine le_trans (le_abs_self _) ?_
          rw [abs_mul, hε, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact g2 j k h) (fun k => ?_) (fun j => ?_) j k
    · simpa only [ite_eq_right hjk] using h4
    · have h5 : ∀ j, (if j = k then 0 else g j k) * (s j / q j) = (if j = k then 0 else a j k * s j) / q k := fun j => by
        split_ifs
        · rw [zero_mul, zero_div]
        · show a j k * q j / q k * (s j / q j) = _
          have := (hq j).ne'; have := (hq k).ne'
          field_simp
      refine (Finset.sum_congr rfl fun j _ => h5 j).trans ?_
      rw [← Finset.sum_div, hsk, hA, mul_div_assoc]
    · have h5 := V.eig j
      refine Eq.trans ?_ (mul_assoc _ _ _).symm
      rw [← h5, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i = j
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
  have e2 : ∀ k, EVEN.ep χ m k * EVEN.ep χ m k = 1 := fun k => by
    unfold EVEN.ep; split_ifs
    · exact hεε
    · norm_num
  refine ⟨fun k => EVEN.ep χ m k / q k, fun k => ?_, fun j k => ?_⟩
  · rw [← mul_div_assoc, e2]; exact div_pos one_pos (hq k)
  · by_cases h : j = k
    · subst h; rw [P.neg, F16.Glue.geometricForm_simpleRoot_self]; ring
    · by_cases hc : χ.colour j = χ.colour k
      · rw [h0 j k h hc, F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h hc]; ring
      · have h1 : EVEN.ep χ m k * ε = EVEN.ep χ m j := by
          unfold EVEN.ep
          cases h3 : χ.colour j <;> cases h4 : χ.colour k <;> simp_all
        have h2 := key j k h
        have h3 : a j k = g j k * q k / q j := by
          show _ = a j k * q j / q k * q k / q j
          have := (hq j).ne'; have := (hq k).ne'
          field_simp
        have h4 : g j k = ε * (2 * Real.cos (Real.pi / M j k)) := by rw [← h2, ← mul_assoc, hεε, one_mul]
        show EVEN.ep χ m k / q k * a j k = _ * (EVEN.ep χ m j / q j)
        rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h3, h4, ← h1]
        have := (hq j).ne'; have := (hq k).ne'
        field_simp

end Numb

end EV6Q

open Topology Filter

namespace EV6Q

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP CLSTAB

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism)

open HREALM (EBm)

open OBEDGE (tube re2c cCh oCh prR)

open TUBEM (PD Fm Fm_act Fm_smul Fm_an)

open CLHREAL (wC wC_mul wC_one)

open CLBOUND (CJ CJ_apply)

local notation "gf" => F16.CoxeterMatrix.geometricForm

section Map

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the point with the coordinates `(α_k, ·) = c_k y_k` -/
noncomputable def Tl (c : B → ℝ) (ω : B → B →₀ ℝ) : (B → ℂ) →ₗ[ℂ] (B → ℂ) where
  toFun y := ∑ k, ((c k : ℂ) * y k) • cv (ω k)
  map_add' y y' := by simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' t y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring

variable {c : B → ℝ} (hc : ∀ k, c k ≠ 0) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

include hω

theorem pr_Tl (y : B → ℂ) (j : B) : pr M (simpleRoot j) (Tl c ω y) = c j * y j := by
  show pr M (simpleRoot j) (∑ k, ((c k : ℂ) * y k) • cv (ω k)) = _
  rw [map_sum, Finset.sum_eq_single j]
  · have h2 : gf M (simpleRoot j) (ω j) = if j = j then 1 else 0 := hω j j
    rw [map_smul, CLSOL.pr_cv, h2, ite_eq_left rfl]; simp
  · intro k _ hk
    have h2 : gf M (simpleRoot j) (ω k) = if j = k then 1 else 0 := hω k j
    rw [map_smul, CLSOL.pr_cv, h2, ite_eq_right (Ne.symm hk)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

include hc

theorem Tl_inj : Function.Injective (Tl c ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  funext j
  have h1 := pr_Tl (c := c) hω y j
  rw [hy, map_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (by exact_mod_cast hc j)

theorem Tl_ex : ∃ e : (B → ℂ) ≃L[ℂ] (B → ℂ), ∀ y, e y = Tl c ω y :=
  ⟨(LinearEquiv.ofInjectiveEndo (Tl c ω) (Tl_inj hc hω)).toContinuousLinearEquiv, fun _ => rfl⟩

theorem pr_ext {y y' : B → ℂ} (h : ∀ j, pr M (simpleRoot j) y = pr M (simpleRoot j) y') : y = y' := by
  obtain ⟨e, he⟩ := Tl_ex hc hω
  obtain ⟨u, rfl⟩ := e.surjective y
  obtain ⟨u', rfl⟩ := e.surjective y'
  congr 1; funext j
  have h1 := h j
  rw [he, he, pr_Tl hω, pr_Tl hω] at h1
  exact mul_left_cancel₀ (by exact_mod_cast hc j) h1

end Map

/-- **E0: the equivariant flat map exists at every even level** -/
theorem qmap {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (he : Even m) :
    ∃ Q, EVEN.IsQ cs χ m Q := by
  classical
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨p, q, E⟩ := EBm.ex (cs := cs) hm hM χ hω
  have hp : IsEdgeBasism cs χ m ω p := ⟨E.bv, E.edge _ hω⟩
  obtain ⟨P, a, D⟩ := PD.ex cs hm he hM hω hp
  obtain ⟨c, hc, hca⟩ := numb hm he hM hω hp D
  have hc0 : ∀ k, c k ≠ 0 := fun k h => by have := hc k; rw [h, mul_zero] at this; exact lt_irrefl _ this
  obtain ⟨T, hT⟩ := Tl_ex (M := M) hc0 hω
  have hTp : ∀ y j, pr M (simpleRoot j) (T y) = c j * y j := fun y j => by rw [hT]; exact pr_Tl hω y j
  have hTi : ∀ y i, T y i = ∑ k, ((c k : ℂ) * y k) * ((ω k i : ℝ) : ℂ) := fun y i => by
    rw [hT]; show (∑ k, ((c k : ℂ) * y k) • cv (ω k)) i = _
    rw [Finset.sum_apply]; rfl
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
    have h3 : Fm P (EVEN.rc v) j = ((q j v : ℝ) : ℂ) := by
      show MvPolynomial.eval (re2c v) (P j) = _
      rw [D.cl j _ (CLBOUND.re2c_cl cs χ hM h2), E.re j v h2]
    show 0 < EVEN.ep χ m j * (pr M (simpleRoot j) (T (Fm P (EVEN.rc v)))).re
    rw [hTp, h3, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc]
    exact mul_pos (hc j) (E.pos j v h2 (h1 j).ne')

theorem unitProof_QMAP : EVEN.UNIT_QMAP := fun B W _ _ M _ _ cs hM χ m hm he => qmap M cs hM χ m hm he

end EV6Q
