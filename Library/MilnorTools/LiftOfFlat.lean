/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FrameSmul
public import Library.MilnorTools.FrameIndep
public import Library.MilnorTools.CommZero

@[expose] public section

/-!
# A half turn at a wall moves the coordinate of each neighbour node

HAND PROOF. The first part has two short facts. The group carries real frames to real frames (`frame_smul`). If a solution on a convex open set without mirrors is in the real form at one point, then it is so at each point: near each point this is true by the identity theorem, and the set is connected (`along`).
The main theorem is `bond`: if `m_jk ≥ 3` and the half turn at the wall `H_j` changes `p_k` to `p_k + a p_j`, then `a ≠ 0`.
(1) The roots in the plane of `α_j`, `α_k`. Let `N` be the number of positive ones. The sum of `(b, z) b` over them is `(N/2) z` for `z` in the plane, by the invariance under the two reflections (`PP_eig`). There is an isotropic vector `v` of the plane with `(α_j, v) = e^(iθ)`, `(α_k, v) = e^(-iθ)`, `cos 2θ = (α_j, α_k)` (`Pl_ex`). Each reflection permutes the positive roots of the plane other than its own. A sum of the arguments of `(b, v)` gives `N(π - 2θ) = π` (`Pl.count`).
(2) Suppose `a = 0`. Take the point `y₀` on the two walls where all other simple roots have the value 1, and the points `y₀ + tv` for small `t`. Along a chord from this point to the reflection of its conjugate, the derivatives of `p_k` along `v` and its conjugate satisfy a linear equation with the exponent `mN/2`, up to an error `O(t)` times the gradient (`sys`, `est`). By (1) the factor of the whole chord is `i^m` at `H_j` and `(-i)^m` at `H_k` (`Pl.fac`).
(3) By the assumption the half turn at `H_j` fixes `p_k`, and the half turn at `H_k` in the other direction multiplies it by `(-1)^(m+1)`. As `p_k` is real, this gives the derivative at the end of each chord from its conjugate at the start. The sum of the two equations has the factor `e^(2iθ) + e^(-2iθ) = 2(α_j, α_k) ≠ 0`. So the derivatives in the plane are `O(t)` times the gradient, and the gradient is bounded by a constant times its parts along the weights of the other nodes (`grad_small`).
(4) These parts go to 0 for `t → 0`, because `p_k = 0` on the complex wall `H_k` (`tau0`, with the estimate of Cauchy). By (2) their derivatives in `t` are bounded by a constant times their maximum. So for small `t` the maximum is at most half of itself, and it is 0 (`boot`).
(5) So the gradient of `p_k` is 0 at a point of the tube. A solution with the gradient 0 at a regular point is 0 near it, and then `p_k = 0` on the whole tube. This is a contradiction.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

namespace RFJOINM

open Topology Filter Set

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsFramem TFramem frame_an frame_inv)

open CLMAXI (rv rv_emb ev_iff)

open CLJOIN (IsLift IsFlatStr Good)

open CLDISC

section Flat

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {ℓ : ℕ}

variable {f f' : (B → ℂ) → Orb cs} {p : B → ℂ} {e : Reg cs} {g g' : (B → ℂ) → B → ℂ}

/-- `W` carries frames to frames -/
theorem frame_smul (w : W) (h : IsFramem cs χ ℓ g (w • e)) : IsFramem cs χ ℓ (fun z => g (CLHREAL.wC cs w z)) e := by
  have h0 : vc cs (w • e).1 = CLHREAL.wC cs w (vc cs e.1) := (CLHREAL.wC_vc cs w e.1).symm
  have h1 := frame_an h
  obtain ⟨h2, a, ha⟩ := h
  rw [h0] at h1 ha
  refine ⟨fun i => HREALM.sol_act cs χ ℓ w (f := fun z => g z i) (by rw [← h0]; exact h2 i), ?_⟩
  let L : (B → ℂ) ≃L[ℂ] (B → ℂ) := ContinuousLinearEquiv.equivOfInverse (CLHREAL.wC cs w) (CLHREAL.wC cs w⁻¹) (CLHREAL.wC_inv cs w) (CLHREAL.wC_inv' cs w)
  refine ⟨L.trans a, ?_⟩
  have h3 : HasFDerivAt (fun z => g (CLHREAL.wC cs w z)) (fderiv ℂ g (CLHREAL.wC cs w (vc cs e.1)) ∘L CLHREAL.wC cs w) (vc cs e.1) :=
    h1.differentiableAt.hasFDerivAt.comp _ (CLHREAL.wC cs w).hasFDerivAt
  rw [h3.fderiv, ← ha]; rfl

end Flat

end RFJOINM

end

section

namespace RFJOINM

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLHREAL

open SOLM (IsSolm)

open ORTHM (IsFramem)

open HREALM (IsRealFormm EBm TDm RFm)

open CLRFUNIQ (reg_of vc_nhds lc_add lc_smul)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Un

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {ℓ : ℕ}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

variable {F : Reg cs → Set ((B → ℂ) → ℂ)}

theorem mem_congr (hF : IsRealFormm cs χ ℓ F) {e : Reg cs} {f g : (B → ℂ) → ℂ} (h : f =ᶠ[𝓝 (vc cs e.1)] g) (hf : f ∈ F e) : g ∈ F e := by
  obtain ⟨Q, -, hQ⟩ := hF.1 e
  obtain ⟨c, hc⟩ := (hQ.self_of_nhds f).1 hf
  exact (hQ.self_of_nhds g).2 ⟨c, by filter_upwards [h, hc] with z h1 h2; rw [← h1, h2]⟩

theorem mem_sol (hF : IsRealFormm cs χ ℓ F) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ F e) : IsSolm cs χ ℓ f (vc cs e.1) := by
  obtain ⟨Q, ⟨h1, -⟩, hQ⟩ := hF.1 e
  obtain ⟨c, hc⟩ := (hQ.self_of_nhds f).1 hf
  exact SOLM.isSol_congr cs χ ℓ (hc.mono fun z hz => hz.symm) (HREALM.sol_sum cs χ ℓ Finset.univ h1 fun i => (c i : ℂ))

/-- **a real form is constant along a solution on a convex set** -/
theorem along (hF : IsRealFormm cs χ ℓ F) {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O) (hm : CLSOL.NoMirror cs O) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ O, IsSolm cs χ ℓ f z) {e e' : Reg cs} (he : vc cs e.1 ∈ O) (he' : vc cs e'.1 ∈ O)
    (h : f ∈ F e) : f ∈ F e' := by
  let P : (B → ℂ) → Prop := fun z => ∀ e : Reg cs, vc cs e.1 = z → f ∈ F e
  have hloc : ∀ z ∈ O, ∀ᶠ z' in 𝓝 z, (P z' ↔ P z) := fun z hz => by
    obtain ⟨a, rfl⟩ := reg_of cs ((noM_iff cs).1 hm z hz)
    obtain ⟨Q, ⟨h1, -⟩, hQ⟩ := hF.1 a
    have h2 := vc_nhds cs a hQ
    have h3 : ∀ᶠ z in 𝓝 (vc cs a.1), ∀ i, IsSolm cs χ ℓ (fun z => Q z i) z := eventually_all.2 fun i => by
      have h4 := (HREALM.isSol_iff cs χ ℓ).1 (h1 i)
      filter_upwards [(h1 i).1.eventually_analyticAt, (h1 i).2.eventually_nhds] with z h5 h6 using ⟨h5, h6⟩
    obtain ⟨r, hr, hrs⟩ := ex_Bx (h2.and (h3.and (hO.eventually_mem hz)))
    have key : ∀ b b' : Reg cs, vc cs b.1 ∈ Bx (vc cs a.1) r → vc cs b'.1 ∈ Bx (vc cs a.1) r → f ∈ F b → f ∈ F b' := fun b b' hb hb' hfb => by
      obtain ⟨c, hc⟩ := ((hrs hb).1 b rfl f).1 hfb
      refine ((hrs hb').1 b' rfl f).2 ⟨c, ?_⟩
      have h5 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Bx (vc cs a.1) r) (f := f) (g := fun z => ∑ i, (c i : ℂ) * Q z i) (fun z hz => (hf z (hrs hz).2.2).1)
        (fun z hz => (HREALM.sol_sum cs χ ℓ Finset.univ (fun i => (hrs hz).2.1 i) fun i => (c i : ℂ)).1) (convex_Bx _ _).isPreconnected hb hc
      filter_upwards [(isOpen_Bx _ _).mem_nhds hb'] with z hz using h5 hz
    filter_upwards [(isOpen_Bx _ _).mem_nhds (mem_Bx (vc cs a.1) hr)] with z' hz'
    obtain ⟨b, rfl⟩ := reg_of cs ((noM_iff cs).1 hm z' (hrs hz').2.2)
    have hinj : ∀ b b' : Reg cs, vc cs b'.1 = vc cs b.1 → b' = b := fun b b' h => Subtype.ext (vc_inj cs h)
    constructor
    · intro hP a' ha'
      rw [hinj _ _ ha']; exact key b a hz' (mem_Bx _ hr) (hP b rfl)
    · intro hP b' hb'
      rw [hinj _ _ hb']; exact key a b (mem_Bx _ hr) hz' (hP a rfl)
  have hconst : ∀ z ∈ O, ∀ z' ∈ O, P z → P z' := fun z hz z' hz' hP => by
    by_contra hn
    have hU : IsOpen {z | z ∈ O ∧ P z} := isOpen_iff_mem_nhds.2 fun y hy => by
      filter_upwards [hloc y hy.1, hO.mem_nhds hy.1] with w h1 h2 using ⟨h2, h1.2 hy.2⟩
    have hV : IsOpen {z | z ∈ O ∧ ¬P z} := isOpen_iff_mem_nhds.2 fun y hy => by
      filter_upwards [hloc y hy.1, hO.mem_nhds hy.1] with w h1 h2 using ⟨h2, fun h => hy.2 (h1.1 h)⟩
    obtain ⟨y, -, h1, h2⟩ := hOc.isPreconnected _ _ hU hV (fun y hy => by by_cases h : P y; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩) ⟨z, hz, hz, hP⟩ ⟨z', hz', hz', hn⟩
    exact h2.2 h1.2
  exact hconst _ he _ he' (fun a ha => by rw [show a = e from Subtype.ext (vc_inj cs ha)]; exact h) e' rfl

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {u : B → ℂ} {a : B → B → ℂ} {rr : B → B → ℝ}

end Un

end RFJOINM

end

section

namespace RFJOINM

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open HREALM (IsTurnm EBm)

open CLBOUND (closure_tube re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj CJ_smul)

open CLHREAL (Dj wa wa_eq wC wC_cv wC_sj PR mem_PR simple_PR sj_PR pr_neg pr_cv cv_neg cv_add cv_smul gf_pos gf_act pr_wC pr_sj pr_sj_self mem_Dj isOpen_Dj convex_Dj rho_ex sum_act pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Bond0

/-- the chord from `a` to `-conj a` -/
noncomputable def chd (a : ℂ) (r : ℝ) : ℂ := (1 - r) * a - r * (starRingEnd ℂ) a

theorem chd_im (a : ℂ) (r : ℝ) : (chd a r).im = a.im := by simp [chd]; ring

theorem chd_zero (a : ℂ) : chd a 0 = a := by simp [chd]

theorem chd_one (a : ℂ) : chd a 1 = -(starRingEnd ℂ) a := by simp [chd]

theorem chd_slit {a : ℂ} (ha : a.im ≠ 0) (r : ℝ) : chd a r ∈ Complex.slitPlane := Or.inr (by rw [chd_im]; exact ha)

theorem chd_deriv (a : ℂ) (r : ℝ) : HasDerivAt (chd a) (-(a + (starRingEnd ℂ) a)) r := by
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have h2 := ((h1.const_sub 1).mul_const a).sub (h1.mul_const ((starRingEnd ℂ) a))
  exact h2.congr_deriv (by ring)

theorem chd_norm {a : ℂ} (ha : ‖a‖ = 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : ‖chd a r‖ ≤ 1 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 : (1 - (r : ℂ)) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, norm_mul, h1, Complex.norm_real, Complex.norm_real, Complex.norm_conj, ha, Real.norm_of_nonneg (by linarith [hr.2]), Real.norm_of_nonneg hr.1]
  linarith

/-- one linear equation along the chord -/
theorem seg0 {a : ℂ} (ha : a.im ≠ 0) (μ : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f R : ℝ → ℂ) (K : ℝ), (∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt f (μ * (-(a + (starRingEnd ℂ) a) / chd a r) * f r + R r) r) →
    (∀ r ∈ Icc (0 : ℝ) 1, ‖R r‖ ≤ K) → ∀ r ∈ Icc (0 : ℝ) 1, ‖f r - Complex.exp (μ * (Complex.log (chd a r) - Complex.log a)) * f 0‖ ≤ C * K ∧ ‖Complex.exp (μ * (Complex.log (chd a r) - Complex.log a))‖ ≤ C := by
  let E : ℝ → ℂ := fun r => Complex.exp (-(μ * (Complex.log (chd a r) - Complex.log a)))
  let E' : ℝ → ℂ := fun r => Complex.exp (μ * (Complex.log (chd a r) - Complex.log a))
  have hEE : ∀ r, E' r * E r = 1 := fun r => by
    show Complex.exp _ * Complex.exp _ = 1
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hl : ∀ r, HasDerivAt (fun r => Complex.log (chd a r)) (-(a + (starRingEnd ℂ) a) / chd a r) r := fun r => (chd_deriv a r).clog_real (chd_slit ha r)
  have hlc : Continuous fun r => Complex.log (chd a r) := continuous_iff_continuousAt.2 fun r => (hl r).continuousAt
  have hc : Continuous E := Complex.continuous_exp.comp ((continuous_const.mul (hlc.sub continuous_const)).neg)
  have hc' : Continuous E' := Complex.continuous_exp.comp (continuous_const.mul (hlc.sub continuous_const))
  obtain ⟨C1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  obtain ⟨C2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc'.continuousOn
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have p1 : 0 ≤ C1 := (norm_nonneg _).trans (h1 0 z0)
  have p2 : 0 ≤ C2 := (norm_nonneg _).trans (h2 0 z0)
  refine ⟨C2 * C1 + C2, by positivity, fun f R K hf hR r hr => ?_⟩
  have pK : 0 ≤ K := (norm_nonneg _).trans (hR 0 z0)
  refine ⟨?_, (h2 r hr).trans (by nlinarith [mul_nonneg p2 p1])⟩
  have hd : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => E r * f r) (E r * R r) r := fun r hr => by
    have a1 : HasDerivAt E (E r * -(μ * (-(a + (starRingEnd ℂ) a) / chd a r))) r := (((hl r).sub_const _).const_mul μ).neg.cexp
    exact (a1.mul (hf r hr)).congr_deriv (by ring)
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => E r * f r) (C := C1 * K) (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => by rw [norm_mul]; exact mul_le_mul (h1 x (Ico_subset_Icc_self hx)) (hR x (Ico_subset_Icc_self hx)) (norm_nonneg _) p1) r hr
  have h4 : E 0 = 1 := by show Complex.exp _ = 1; rw [chd_zero, sub_self, mul_zero, neg_zero, Complex.exp_zero]
  have h5 : f r - E' r * f 0 = E' r * (E r * f r - E 0 * f 0) := by
    rw [h4]; linear_combination (-(f r)) * hEE r
  show ‖f r - E' r * f 0‖ ≤ _
  rw [h5, norm_mul]
  have h6 : C1 * K * (r - 0) ≤ C1 * K := by nlinarith [mul_nonneg p1 pK, hr.2]
  calc _ ≤ C2 * (C1 * K) := mul_le_mul (h2 r hr) (h3.trans h6) (norm_nonneg _) p2
    _ ≤ _ := by nlinarith [mul_nonneg p2 pK]

theorem arg_l {τ : ℝ} (hτ : |τ| < Real.pi) {w : ℂ} (hw : 0 < w.re) (hw' : 0 < (Complex.exp (τ * Complex.I) * (starRingEnd ℂ) w).re) :
    Complex.arg (Complex.exp (τ * Complex.I) * (starRingEnd ℂ) w) = τ - Complex.arg w := by
  set w' := Complex.exp (τ * Complex.I) * (starRingEnd ℂ) w with h
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw')
  have h3 : ‖w'‖ = ‖w‖ := by rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have h4 := Complex.norm_mul_exp_arg_mul_I w'
  have h5 := Complex.norm_mul_exp_arg_mul_I w
  have h6 : (starRingEnd ℂ) w = ‖w‖ * Complex.exp (-(Complex.arg w * Complex.I)) := by
    conv_lhs => rw [← h5]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have h7 : Complex.exp (Complex.arg w' * Complex.I) = Complex.exp (((τ - Complex.arg w : ℝ) : ℂ) * Complex.I) := by
    have h8 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw0
    refine mul_left_cancel₀ h8 ?_
    have h9 : (‖w‖ : ℂ) * Complex.exp (Complex.arg w' * Complex.I) = w' := by rw [← h3]; exact h4
    rw [h9, h, h6, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h7
  have h9 : Complex.arg w' = τ - Complex.arg w + n * (2 * Real.pi) := by
    have h10 : (Complex.arg w' : ℂ) = ((τ - Complex.arg w + n * (2 * Real.pi) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero ?_
      rw [hn]; push_cast; ring
    exact_mod_cast h10
  have hp := Real.pi_pos
  rw [abs_lt] at h1 h2 hτ
  have h11 : (n : ℝ) < 1 := by
    by_contra hc; push Not at hc
    nlinarith
  have h12 : (-1 : ℝ) < n := by
    by_contra hc; push Not at hc
    nlinarith
  have h13 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast h11
    have a2 : -1 < n := by exact_mod_cast h12
    omega
  rw [h9, h13]; simp

/-- a bootstrap: a bounded family whose bound `A` can be improved to `A/2 + D` has the bound `2 D` -/
theorem boot {X : Type*} [Nonempty X] (F : X → ℝ) {A₀ D : ℝ} (h0 : ∀ x, F x ≤ A₀) (h : ∀ A, (∀ x, F x ≤ A) → ∀ x, F x ≤ A / 2 + D) (x : X) : F x ≤ 2 * D := by
  have hb : BddAbove (Set.range F) := ⟨A₀, by rintro _ ⟨x, rfl⟩; exact h0 x⟩
  have h1 := ciSup_le (h _ fun x => le_ciSup hb x)
  have h2 := le_ciSup hb x
  linarith

end Bond0

section Plane

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {j k : B}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

/-- the positive roots in the plane of `α_j`, `α_k` -/
noncomputable def PP (j k : B) : Finset (B →₀ ℝ) := by classical exact (PR cs).filter fun b => ∀ i, i ≠ j → i ≠ k → b i = 0

theorem mem_PP {b : B →₀ ℝ} : b ∈ PP cs j k ↔ b ∈ PR cs ∧ ∀ i, i ≠ j → i ≠ k → b i = 0 := by unfold PP; simp

theorem pr_PP (hjk : j ≠ k) {b : B →₀ ℝ} (hb : ∀ i, i ≠ j → i ≠ k → b i = 0) (z : B → ℂ) : pr M b z = (b j : ℂ) * pr M (simpleRoot j) z + (b k : ℂ) * pr M (simpleRoot k) z := by
  rw [pr_sum b z]
  exact Finset.sum_eq_add j k hjk (fun i _ hi => by rw [hb i hi.1 hi.2]; simp) (fun h => absurd (Finset.mem_univ j) h) (fun h => absurd (Finset.mem_univ k) h)

theorem vec_PP (hjk : j ≠ k) {b : B →₀ ℝ} (hb : ∀ i, i ≠ j → i ≠ k → b i = 0) : b = b j • simpleRoot j + b k • simpleRoot k := by
  ext i
  simp only [simpleRoot, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h1 : i = j
  · subst h1; simp [hjk.symm]
  · by_cases h2 : i = k
    · subst h2; simp [hjk]
    · rw [hb i h1 h2]; simp [Ne.symm h1, Ne.symm h2]

theorem gs (i : B) : gf (simpleRoot i) (simpleRoot i) = 1 := F16.Glue.geometricForm_simpleRoot_self i

include cs in
theorem g_lt (hjk : j ≠ k) : (gf (simpleRoot j) (simpleRoot k)) ^ 2 < 1 := by
  set g := gf (simpleRoot j) (simpleRoot k) with hg
  have h1 : simpleRoot j - g • simpleRoot k ≠ (0 : B →₀ ℝ) := fun h => by
    have h2 := DFunLike.congr_fun h j
    simp [simpleRoot, Finsupp.single_apply, hjk.symm] at h2
  have h2 := F16.Glue.geometricForm_pos cs _ h1
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, gs, F16.Glue.geometricForm_comm (simpleRoot k) (simpleRoot j), ← hg] at h2
  nlinarith

theorem unit_PP (hjk : j ≠ k) {b : B →₀ ℝ} (hb : b ∈ PP cs j k) : b j ^ 2 + b k ^ 2 + 2 * gf (simpleRoot j) (simpleRoot k) * (b j * b k) = 1 := by
  obtain ⟨h1, h2⟩ := (mem_PP cs).1 hb
  have h3 := F73.RootApi.form_root_self cs ((mem_PR cs).1 h1).1
  rw [vec_PP hjk h2] at h3
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, gs, F16.Glue.geometricForm_comm (simpleRoot k) (simpleRoot j)] at h3
  have e : ∀ x y : ℝ, (x • simpleRoot j + y • simpleRoot k : B →₀ ℝ) j = x ∧ (x • simpleRoot j + y • simpleRoot k : B →₀ ℝ) k = y := fun x y => by
    constructor <;> simp [simpleRoot, Finsupp.single_apply, hjk, hjk.symm]
  first
  | linear_combination h3
  | (simp only [(e _ _).1, (e _ _).2] at h3; linear_combination h3)

theorem act_coord (l i : B) (h : i ≠ l) (b : B →₀ ℝ) : σ (cs.simple l) b i = b i := by
  rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply]
  simp [simpleRoot, Finsupp.single_apply, h.symm]

theorem PP_act {l : B} (hl : l = j ∨ l = k) (F : (B →₀ ℝ) → ℝ) (hF : ∀ b, F (-b) = F b) : ∑ b ∈ PP cs j k, F (σ (cs.simple l) b) = ∑ b ∈ PP cs j k, F b := by
  classical
  have h1 : ∀ b, (∀ i, i ≠ j → i ≠ k → σ (cs.simple l) b i = 0) ↔ ∀ i, i ≠ j → i ≠ k → b i = 0 := fun b => by
    refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hi' => ?_
    rw [act_coord cs l i (by rcases hl with rfl | rfl <;> assumption)]
  have h2 := sum_act cs (fun b => if (∀ i, i ≠ j → i ≠ k → b i = 0) then F b else 0) (fun b => by simp only [Finsupp.neg_apply, neg_eq_zero, hF]) (cs.simple l)
  simp only [h1] at h2
  unfold PP
  rw [Finset.sum_filter, Finset.sum_filter]
  exact h2

/-- the three sums over the roots of the plane -/
theorem PP_sums (hjk : j ≠ k) (h0 : gf (simpleRoot j) (simpleRoot k) ≠ 0) : ∃ Q : ℝ, (∑ b ∈ PP cs j k, b j ^ 2 = Q) ∧ (∑ b ∈ PP cs j k, b k ^ 2 = Q) ∧ (∑ b ∈ PP cs j k, b j * b k = -gf (simpleRoot j) (simpleRoot k) * Q) ∧
    Q * (1 - gf (simpleRoot j) (simpleRoot k) ^ 2) = (PP cs j k).card / 2 := by
  set g := gf (simpleRoot j) (simpleRoot k) with hg
  have hv : ∀ b ∈ PP cs j k, gf (simpleRoot j) b = b j + g * b k ∧ gf (simpleRoot k) b = g * b j + b k := fun b hb => by
    have h1 := vec_PP hjk ((mem_PP cs).1 hb).2
    constructor
    · conv_lhs => rw [h1]
      simp only [map_add, map_smul, smul_eq_mul, gs, ← hg]; ring
    · conv_lhs => rw [h1]
      simp only [map_add, map_smul, smul_eq_mul, gs, F16.Glue.geometricForm_comm (simpleRoot k) (simpleRoot j), ← hg]; ring
  have a1 : ∀ b ∈ PP cs j k, σ (cs.simple j) b j = -(b j) - 2 * g * b k := fun b hb => by
    rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, F16.Glue.simpleRoot_apply_self, (hv b hb).1, smul_eq_mul]; ring
  have a2 : ∀ b ∈ PP cs j k, σ (cs.simple k) b k = -(b k) - 2 * g * b j := fun b hb => by
    rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, F16.Glue.simpleRoot_apply_self, (hv b hb).2, smul_eq_mul]; ring
  have b1 := PP_act cs (j := j) (k := k) (Or.inl rfl) (fun b => b j * b k) (fun b => by simp)
  have b2 := PP_act cs (j := j) (k := k) (Or.inr rfl) (fun b => b j * b k) (fun b => by simp)
  rw [Finset.sum_congr rfl fun b hb => by rw [a1 b hb, act_coord cs j k hjk.symm]] at b1
  rw [Finset.sum_congr rfl fun b hb => by rw [a2 b hb, act_coord cs k j hjk]] at b2
  have c1 : ∑ b ∈ PP cs j k, (-(b j) - 2 * g * b k) * b k = -(∑ b ∈ PP cs j k, b j * b k) - 2 * g * ∑ b ∈ PP cs j k, b k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
  have c2 : ∑ b ∈ PP cs j k, b j * (-(b k) - 2 * g * b j) = -(∑ b ∈ PP cs j k, b j * b k) - 2 * g * ∑ b ∈ PP cs j k, b j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [c1] at b1; rw [c2] at b2
  have d1 : ∑ b ∈ PP cs j k, b k ^ 2 = ∑ b ∈ PP cs j k, b j ^ 2 := by
    have : g * (∑ b ∈ PP cs j k, b k ^ 2 - ∑ b ∈ PP cs j k, b j ^ 2) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left h0]
  have d2 : ∑ b ∈ PP cs j k, (b j ^ 2 + b k ^ 2 + 2 * g * (b j * b k)) = ((PP cs j k).card : ℝ) :=
    (Finset.sum_congr rfl fun b hb => unit_PP cs hjk hb).trans (by simp)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, d1] at d2
  refine ⟨_, rfl, d1, by linarith, ?_⟩
  have d3 : ∑ b ∈ PP cs j k, b j * b k = -g * ∑ b ∈ PP cs j k, b j ^ 2 := by linarith
  rw [d3] at d2
  linear_combination d2 / 2

/-- **the sum over the roots of the plane is half of their number**, on the plane -/
theorem PP_eig (hjk : j ≠ k) (h0 : gf (simpleRoot j) (simpleRoot k) ≠ 0) (p q : ℂ) :
    ∑ b ∈ PP cs j k, pr M b (p • cv (simpleRoot j) + q • cv (simpleRoot k)) • (cv b : B → ℂ) = (((PP cs j k).card : ℂ) / 2) • (p • cv (simpleRoot j) + q • cv (simpleRoot k)) := by
  obtain ⟨Q, h1, h2, h3, h4⟩ := PP_sums cs hjk h0
  set g := gf (simpleRoot j) (simpleRoot k) with hg
  have e1 : pr M (simpleRoot j) (p • cv (simpleRoot j) + q • cv (simpleRoot k)) = p + q * g := by
    rw [map_add, map_smul, map_smul, pr_cv, pr_cv, gs, ← hg]; simp
  have e2 : pr M (simpleRoot k) (p • cv (simpleRoot j) + q • cv (simpleRoot k)) = p * g + q := by
    rw [map_add, map_smul, map_smul, pr_cv, pr_cv, gs, F16.Glue.geometricForm_comm (simpleRoot k) (simpleRoot j), ← hg]; simp
  have e3 : ∀ b ∈ PP cs j k, (cv b : B → ℂ) = (b j : ℂ) • cv (simpleRoot j) + (b k : ℂ) • cv (simpleRoot k) := fun b hb => by
    conv_lhs => rw [vec_PP hjk ((mem_PP cs).1 hb).2]
    rw [cv_add, cv_smul, cv_smul]
  funext i
  rw [Finset.sum_apply]
  set X := (cv (simpleRoot j) : B → ℂ) i with hX
  set Y := (cv (simpleRoot k) : B → ℂ) i with hY
  have e4 : ∀ b ∈ PP cs j k, (pr M b (p • cv (simpleRoot j) + q • cv (simpleRoot k)) • (cv b : B → ℂ)) i =
      ((b j ^ 2 : ℝ) : ℂ) * ((p + q * g) * X) + ((b j * b k : ℝ) : ℂ) * ((p + q * g) * Y + (p * g + q) * X) + ((b k ^ 2 : ℝ) : ℂ) * ((p * g + q) * Y) := fun b hb => by
    rw [pr_PP hjk ((mem_PP cs).1 hb).2, e1, e2, e3 b hb]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hX, ← hY]; push_cast; ring
  rw [Finset.sum_congr rfl e4, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum, h1, h2, h3]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hX, ← hY]
  have h5 : (Q : ℂ) * (1 - g ^ 2) = ((PP cs j k).card : ℂ) / 2 := by
    have h6 := congrArg (fun x : ℝ => (x : ℂ)) h4
    push_cast at h6; exact h6
  rw [← h5]; push_cast; ring

end Plane

end RFJOINM

end

section

namespace RFJOINM

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open HREALM (IsTurnm EBm)

open CLBOUND (closure_tube re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj CJ_smul)

open CLHREAL (Dj wa wa_eq wC wC_cv wC_sj PR mem_PR simple_PR sj_PR pr_neg pr_cv cv_neg cv_add cv_smul gf_pos gf_act pr_wC pr_sj pr_sj_self mem_Dj isOpen_Dj convex_Dj rho_ex sum_act pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Plane2

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {j k : B}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

/-- the isotropic vector of the plane and its numbers: `θ` is half of the angle between `α_j` and `α_k` -/
structure Pl (cs : CoxeterSystem M W) (j k : B) (θ : ℝ) (v : B → ℂ) : Prop where
  h0 : 0 < θ
  h1 : θ < Real.pi / 2
  hg : Real.cos (2 * θ) = F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k)
  vj : pr M (simpleRoot j) v = Complex.exp (θ * Complex.I)
  vk : pr M (simpleRoot k) v = Complex.exp (-(θ * Complex.I))
  sj : wC cs (cs.simple j) v = -Complex.exp (2 * θ * Complex.I) • CJ B v
  sk : wC cs (cs.simple k) v = -Complex.exp (-(2 * θ * Complex.I)) • CJ B v
  ex : ∃ p q : ℂ, v = p • cv (simpleRoot j) + q • cv (simpleRoot k)
  ex' : ∃ p q : ℂ, CJ B v = p • cv (simpleRoot j) + q • cv (simpleRoot k)
  sp : ∀ l, l = j ∨ l = k → ∃ p q : ℂ, (cv (simpleRoot l) : B → ℂ) = p • v + q • CJ B v

theorem expc (θ : ℝ) : (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

theorem Pl_ex (hjk : j ≠ k) (hg0 : gf (simpleRoot j) (simpleRoot k) ≠ 0) : ∃ θ v, Pl cs j k θ v := by
  set g := gf (simpleRoot j) (simpleRoot k) with hg
  have hg1 := g_lt cs hjk
  rw [← hg] at hg1
  have hD : (1 - (g : ℂ) ^ 2) ≠ 0 := by
    have : (1 - g ^ 2 : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hgk : gf (simpleRoot k) (simpleRoot j) = g := F16.Glue.geometricForm_comm _ _
  let θ : ℝ := Real.arccos g / 2
  have a1 : -1 < g := by nlinarith
  have a2 : g < 1 := by nlinarith
  have h0 : 0 < θ := half_pos (Real.arccos_pos.2 a2)
  have h1 : θ < Real.pi / 2 := by
    have : Real.arccos g < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi g) fun h => by
      have := Real.arccos_eq_pi.1 h; linarith
    show Real.arccos g / 2 < _; linarith
  have h2 : Real.cos (2 * θ) = g := by
    show Real.cos (2 * (Real.arccos g / 2)) = g
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos a1.le a2.le]
  set c := Complex.exp (θ * Complex.I) with hc
  set d := Complex.exp (-(θ * Complex.I)) with hd
  have hcd : c * d = 1 := by rw [hc, hd, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcc : (starRingEnd ℂ) c = d := expc θ
  have hdc : (starRingEnd ℂ) d = c := by rw [← hcc, Complex.conj_conj]
  have hc2 : c ^ 2 = Complex.exp (2 * θ * Complex.I) := by rw [hc, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hd2 : d ^ 2 = Complex.exp (-(2 * θ * Complex.I)) := by rw [hd, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hG : c ^ 2 + d ^ 2 = 2 * g := by
    have h3 : Complex.cos ((2 * θ : ℝ) : ℂ) = (g : ℂ) := by rw [← Complex.ofReal_cos, h2]
    rw [Complex.cos] at h3
    rw [hc2, hd2, ← h3]
    push_cast
    rw [show -(2 * (θ : ℂ) * Complex.I) = -(2 * (θ : ℂ)) * Complex.I by ring]; ring
  have hgc : (starRingEnd ℂ) (g : ℂ) = g := Complex.conj_ofReal g
  let x : ℂ := (c - g * d) / (1 - g ^ 2)
  let y : ℂ := (d - g * c) / (1 - g ^ 2)
  have hx : x * (1 - g ^ 2) = c - g * d := div_mul_cancel₀ _ hD
  have hy : y * (1 - g ^ 2) = d - g * c := div_mul_cancel₀ _ hD
  have hxy : (starRingEnd ℂ) x = y := by
    show (starRingEnd ℂ) ((c - g * d) / (1 - g ^ 2)) = _
    simp only [map_div₀, map_sub, map_mul, map_pow, map_one, hcc, hdc, hgc]; rfl
  have hyx : (starRingEnd ℂ) y = x := by rw [← hxy, Complex.conj_conj]
  let v : B → ℂ := x • cv (simpleRoot j) + y • cv (simpleRoot k)
  have hrr : ∀ i, CJ B (cv (simpleRoot i)) = cv (simpleRoot i) := fun i => funext fun l => Complex.conj_ofReal _
  have hv' : CJ B v = y • cv (simpleRoot j) + x • cv (simpleRoot k) := by
    show CJ B (x • cv (simpleRoot j) + y • cv (simpleRoot k)) = _
    rw [map_add, CJ_smul, CJ_smul, hrr, hrr, hxy, hyx]
  have vj : pr M (simpleRoot j) v = c := by
    show pr M (simpleRoot j) (x • cv (simpleRoot j) + y • cv (simpleRoot k)) = c
    rw [map_add, map_smul, map_smul, pr_cv, pr_cv, gs, ← hg]
    refine mul_right_cancel₀ hD ?_
    simp only [smul_eq_mul, Complex.ofReal_one, mul_one]
    linear_combination hx + g * hy
  have vk : pr M (simpleRoot k) v = d := by
    show pr M (simpleRoot k) (x • cv (simpleRoot j) + y • cv (simpleRoot k)) = d
    rw [map_add, map_smul, map_smul, pr_cv, pr_cv, gs, hgk]
    refine mul_right_cancel₀ hD ?_
    simp only [smul_eq_mul, Complex.ofReal_one, mul_one]
    linear_combination hy + g * hx
  have k1 : x - 2 * c = -c ^ 2 * y := mul_right_cancel₀ hD (by linear_combination hx + c ^ 2 * hy - g * c * hG + (c + g * d) * hcd)
  have k2 : y = -c ^ 2 * x := mul_right_cancel₀ hD (by linear_combination hy + c ^ 2 * hx + c * hG - (d + g * c) * hcd)
  have k3 : y - 2 * d = -d ^ 2 * x := mul_right_cancel₀ hD (by linear_combination hy + d ^ 2 * hx - g * d * hG + (d + g * c) * hcd)
  have k4 : x = -d ^ 2 * y := mul_right_cancel₀ hD (by linear_combination hx + d ^ 2 * hy + d * hG - (c + g * d) * hcd)
  refine ⟨θ, v, h0, h1, h2, vj, vk, ?_, ?_, ⟨x, y, rfl⟩, ⟨y, x, hv'⟩, ?_⟩
  · rw [HREALM.wC_simple, vj, hv', ← hc2]
    show x • cv (simpleRoot j) + y • cv (simpleRoot k) - _ = _
    rw [smul_add, smul_smul, smul_smul, ← k1, ← k2]; module
  · rw [HREALM.wC_simple, vk, hv', ← hd2]
    show x • cv (simpleRoot j) + y • cv (simpleRoot k) - _ = _
    rw [smul_add, smul_smul, smul_smul, ← k3, ← k4]; module
  ·
    have hs : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hq : x ^ 2 - y ^ 2 ≠ 0 := fun h => by
      have h3 : (x ^ 2 - y ^ 2) * (1 - g ^ 2) = c ^ 2 - d ^ 2 := by
        refine mul_right_cancel₀ hD ?_
        linear_combination (x * (1 - g ^ 2) + (c - g * d)) * hx - (y * (1 - g ^ 2) + (d - g * c)) * hy
      rw [h, zero_mul] at h3
      have h4 : c ^ 2 - d ^ 2 = 2 * Complex.I * ((Real.sin (2 * θ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sin, Complex.sin, hc2, hd2]
        push_cast
        rw [show -(2 * (θ : ℂ) * Complex.I) = -(2 * (θ : ℂ)) * Complex.I by ring]
        linear_combination (Complex.exp (2 * (θ : ℂ) * Complex.I) - Complex.exp (-(2 * (θ : ℂ)) * Complex.I)) * Complex.I_sq
      rw [h4] at h3
      have h5 : ((Real.sin (2 * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h5 h3.symm
    rintro l (rfl | rfl)
    · refine ⟨x / (x ^ 2 - y ^ 2), -y / (x ^ 2 - y ^ 2), ?_⟩
      rw [hv']
      show _ = _ • (x • cv (simpleRoot l) + y • cv (simpleRoot k)) + _
      have e1 : x / (x ^ 2 - y ^ 2) * x + -y / (x ^ 2 - y ^ 2) * y = 1 := by field_simp; ring
      have e2 : x / (x ^ 2 - y ^ 2) * y + -y / (x ^ 2 - y ^ 2) * x = 0 := by field_simp; ring
      rw [show ∀ a b : ℂ, ∀ X Y : B → ℂ, a • (x • X + y • Y) + b • (y • X + x • Y) = (a * x + b * y) • X + (a * y + b * x) • Y from fun a b X Y => by module, e1, e2]
      simp
    · refine ⟨-y / (x ^ 2 - y ^ 2), x / (x ^ 2 - y ^ 2), ?_⟩
      rw [hv']
      show _ = _ • (x • cv (simpleRoot j) + y • cv (simpleRoot l)) + _
      have e1 : -y / (x ^ 2 - y ^ 2) * x + x / (x ^ 2 - y ^ 2) * y = 0 := by field_simp; ring
      have e2 : -y / (x ^ 2 - y ^ 2) * y + x / (x ^ 2 - y ^ 2) * x = 1 := by field_simp; ring
      rw [show ∀ a b : ℂ, ∀ X Y : B → ℂ, a • (x • X + y • Y) + b • (y • X + x • Y) = (a * x + b * y) • X + (a * y + b * x) • Y from fun a b X Y => by module, e1, e2]
      simp

variable {θ : ℝ} {v : B → ℂ}

theorem Pl.re_pos (P : Pl cs j k θ v) (hjk : j ≠ k) {b : B →₀ ℝ} (hb : b ∈ PP cs j k) : 0 < (pr M b v).re := by
  obtain ⟨h1, h2⟩ := (mem_PP cs).1 hb
  have h3 := ((mem_PR cs).1 h1).2
  have h4 := unit_PP cs hjk hb
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [P.h0, Real.pi_pos], P.h1⟩
  have h5 : (pr M b v).re = (b j + b k) * Real.cos θ := by
    have e : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [pr_PP hjk h2, P.vj, P.vk, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, e, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
  rw [h5]
  refine mul_pos (lt_of_le_of_ne (add_nonneg (h3 j) (h3 k)) fun h => ?_) hc
  have a1 := h3 j; have a2 := h3 k
  have a3 : b j = 0 := by linarith
  have a4 : b k = 0 := by linarith
  rw [a3, a4] at h4; norm_num at h4

/-- **the number of the roots of the plane times the angle is `π`** -/
theorem Pl.count (P : Pl cs j k θ v) (hjk : j ≠ k) : ((PP cs j k).card : ℝ) * (Real.pi - 2 * θ) = Real.pi := by
  classical
  have hp := Real.pi_pos
  let A : (B →₀ ℝ) → ℝ := fun b => Complex.arg (pr M b v)
  have hsj : simpleRoot j ∈ PP cs j k := (mem_PP cs).2 ⟨simple_PR cs j, fun i hi _ => by simp [simpleRoot, Finsupp.single_apply, hi.symm]⟩
  have hsk : simpleRoot k ∈ PP cs j k := (mem_PP cs).2 ⟨simple_PR cs k, fun i _ hi => by simp [simpleRoot, Finsupp.single_apply, hi.symm]⟩
  have key : ∀ l, (l = j ∨ l = k) → ∀ τ : ℝ, |τ| < Real.pi → wC cs (cs.simple l) v = Complex.exp (τ * Complex.I) • CJ B v → simpleRoot l ∈ PP cs j k →
      (((PP cs j k).card : ℝ) - 1) * τ = 2 * (∑ b ∈ PP cs j k, A b - A (simpleRoot l)) := fun l hl τ hτ hs hm => by
    have e1 : ∀ b ∈ (PP cs j k).erase (simpleRoot l), σ (cs.simple l) b ∈ (PP cs j k).erase (simpleRoot l) := fun b hb => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hb
      obtain ⟨h3, h4⟩ := (mem_PP cs).1 h2
      refine Finset.mem_erase.2 ⟨HREALM.sj_ne cs h3, (mem_PP cs).2 ⟨sj_PR cs l h3 h1, fun i hi hi' => ?_⟩⟩
      rw [act_coord cs l i (by rcases hl with rfl | rfl <;> assumption)]; exact h4 i hi hi'
    have e2 : ∀ b, σ (cs.simple l) (σ (cs.simple l) b) = b := fun b => by
      have := congrArg (fun f => f b) (map_mul (F16.CoxeterSystem.geometricRepresentation cs) (cs.simple l) (cs.simple l)).symm
      simpa [cs.simple_mul_simple_self] using this
    have e3 : ∀ b ∈ (PP cs j k).erase (simpleRoot l), A (σ (cs.simple l) b) = τ - A b := fun b hb => by
      have h5 : pr M (σ (cs.simple l) b) v = Complex.exp (τ * Complex.I) * (starRingEnd ℂ) (pr M b v) := by
        rw [← pr_sj, hs, map_smul, pr_conj, smul_eq_mul]
      have h6 := P.re_pos cs hjk (Finset.mem_erase.1 (e1 b hb)).2
      show Complex.arg _ = _
      rw [h5] at h6 ⊢
      exact arg_l hτ (P.re_pos cs hjk (Finset.mem_erase.1 hb).2) h6
    have e4 : ∑ b ∈ (PP cs j k).erase (simpleRoot l), A (σ (cs.simple l) b) = ∑ b ∈ (PP cs j k).erase (simpleRoot l), A b :=
      Finset.sum_nbij' (fun b => σ (cs.simple l) b) (fun b => σ (cs.simple l) b) e1 e1 (fun b _ => e2 b) (fun b _ => e2 b) fun b _ => rfl
    rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem hm, nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.2 ⟨_, hm⟩)] at e4
    rw [← Finset.sum_erase_eq_sub hm]
    push_cast at e4 ⊢
    linarith
  have h1 := P.h0
  have h2 := P.h1
  have ee : ∀ z : ℂ, -Complex.exp z = Complex.exp (z - Real.pi * Complex.I) := fun z => by rw [Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have ee' : ∀ z : ℂ, -Complex.exp z = Complex.exp (z + Real.pi * Complex.I) := fun z => by rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have k1 := key j (Or.inl rfl) (2 * θ - Real.pi) (abs_lt.2 ⟨by linarith, by linarith⟩) (by rw [P.sj, ee]; congr 2; push_cast; ring) hsj
  have k2 := key k (Or.inr rfl) (Real.pi - 2 * θ) (abs_lt.2 ⟨by linarith, by linarith⟩) (by rw [P.sk, ee']; congr 2; push_cast; ring) hsk
  have a1 : A (simpleRoot j) = θ := by
    show Complex.arg _ = _
    rw [P.vj, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩
  have a2 : A (simpleRoot k) = -θ := by
    show Complex.arg _ = _
    have e : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [P.vk, e, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩
  rw [a1] at k1; rw [a2] at k2
  linarith

/-- the factor of the chord: `i^m` at `α_j`, `(-i)^m` at `α_k` -/
theorem Pl.fac (P : Pl cs j k θ v) (hjk : j ≠ k) (m : ℕ) :
    Complex.exp ((m : ℂ) * (((PP cs j k).card : ℂ) / 2) * (Complex.log (-(starRingEnd ℂ) (Complex.exp (θ * Complex.I))) - Complex.log (Complex.exp (θ * Complex.I)))) = Complex.I ^ m ∧
    Complex.exp ((m : ℂ) * (((PP cs j k).card : ℂ) / 2) * (Complex.log (-(starRingEnd ℂ) (Complex.exp (-(θ * Complex.I)))) - Complex.log (Complex.exp (-(θ * Complex.I))))) = (-Complex.I) ^ m := by
  have h1 := P.h0
  have h2 := P.h1
  have hp := Real.pi_pos
  have hn : ((PP cs j k).card : ℂ) * (Real.pi - 2 * θ) = Real.pi := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (P.count cs hjk); push_cast at this; exact this
  have im1 : ∀ τ : ℝ, ((τ : ℂ) * Complex.I).im = τ := fun τ => by simp
  have l1 : ∀ τ : ℝ, -Real.pi < τ → τ ≤ Real.pi → Complex.log (Complex.exp (τ * Complex.I)) = τ * Complex.I := fun τ a b => Complex.log_exp (by rw [im1]; exact a) (by rw [im1]; exact b)
  have e : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have ee : ∀ z : ℂ, -Complex.exp z = Complex.exp (z - Real.pi * Complex.I) := fun z => by rw [Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  have ee' : ∀ z : ℂ, -Complex.exp z = Complex.exp (z + Real.pi * Complex.I) := fun z => by rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have s1 : -(starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) := by rw [expc, ee']; congr 1; push_cast; ring
  have s2 : -(starRingEnd ℂ) (Complex.exp (-(θ * Complex.I))) = Complex.exp (((θ - Real.pi : ℝ) : ℂ) * Complex.I) := by rw [e, expc, ee]; congr 1; push_cast; ring
  constructor
  · rw [s1, l1 _ (by linarith) (by linarith), l1 _ (by linarith) (by linarith)]
    have : (m : ℂ) * (((PP cs j k).card : ℂ) / 2) * (((Real.pi - θ : ℝ) : ℂ) * Complex.I - θ * Complex.I) = m * (Real.pi / 2 * Complex.I) := by
      push_cast; linear_combination (m * Complex.I / 2) * hn
    rw [this, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  · rw [s2, e, l1 _ (by linarith) (by linarith), l1 _ (by linarith) (by linarith)]
    have : (m : ℂ) * (((PP cs j k).card : ℂ) / 2) * (((θ - Real.pi : ℝ) : ℂ) * Complex.I - ((-θ : ℝ) : ℂ) * Complex.I) = m * -(Real.pi / 2 * Complex.I) := by
      push_cast; linear_combination (-(m * Complex.I) / 2) * hn
    rw [this, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

end Plane2

end RFJOINM

end

section

namespace RFJOINM

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open HREALM (IsTurnm EBm)

open CLBOUND (closure_tube re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj CJ_smul)

open CLHREAL (Dj wa wa_eq wC wC_cv wC_sj PR mem_PR simple_PR sj_PR pr_neg pr_cv cv_neg cv_add cv_smul gf_pos gf_act pr_wC pr_sj pr_sj_self mem_Dj isOpen_Dj convex_Dj rho_ex sum_act pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Est

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ} {j k : B}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

/-- the nodes away from the bond -/
def Ic (j k : B) : Finset B := Finset.univ.filter fun i => i ≠ j ∧ i ≠ k

theorem mem_Ic {i : B} : i ∈ Ic j k ↔ i ≠ j ∧ i ≠ k := by simp [Ic]

/-- the height of a root off the plane -/
def ht (j k : B) (b : B →₀ ℝ) : ℝ := ∑ i ∈ Ic j k, b i

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {θ : ℝ} {v : B → ℂ}

/-- the point of the two walls `H_j`, `H_k` where all other simple roots are 1 -/
noncomputable def y0 (ω : B → B →₀ ℝ) (j k : B) : B → ℂ := cv (∑ i ∈ Ic j k, ω i)

theorem gf_om (hω : IsFundamentalWeights M ω) (b : B →₀ ℝ) (i : B) : gf b (ω i) = b i := by
  have h1 : ∀ l, gf (simpleRoot l) (ω i) = if l = i then 1 else 0 := fun l => hω i l
  rw [CLHREAL.gf_sum]
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem pr_y0 (hω : IsFundamentalWeights M ω) (b : B →₀ ℝ) : pr M b (y0 ω j k) = ((ht j k b : ℝ) : ℂ) := by
  unfold y0 ht
  rw [pr_cv, map_sum]
  simp only [gf_om hω]

theorem ht_PP {b : B →₀ ℝ} (hb : b ∈ PP cs j k) : ht j k b = 0 := Finset.sum_eq_zero fun i hi => ((mem_PP cs).1 hb).2 i (mem_Ic.1 hi).1 (mem_Ic.1 hi).2

theorem ht_pos {b : B →₀ ℝ} (hb : b ∈ PR cs) (h : b ∉ PP cs j k) : 0 < ht j k b := by
  have h1 := ((mem_PR cs).1 hb).2
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => h1 i) fun h0 => h ((mem_PP cs).2 ⟨hb, fun i hi hi' => ?_⟩)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h1 i).1 h0.symm i (mem_Ic.2 ⟨hi, hi'⟩)

/-- `t` is small: the roots off the plane stay away from 0 -/
def Sm (cs : CoxeterSystem M W) (j k : B) (v : B → ℂ) (t : ℝ) : Prop := ∀ b ∈ PR cs, b ∉ PP cs j k → t * ‖pr M b v‖ ≤ ht j k b / 2

theorem Sm_ev (v : B → ℂ) : ∃ t₀ > 0, ∀ t, 0 < t → t ≤ t₀ → Sm cs j k v t := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ b ∈ PR cs, b ∉ PP cs j k → t * ‖pr M b v‖ < ht j k b / 2 := by
    refine (Filter.eventually_all_finset _).2 fun b hb => ?_
    by_cases h : b ∈ PP cs j k
    · exact Eventually.of_forall fun t h' => absurd h h'
    · have h2 : Tendsto (fun t : ℝ => t * ‖pr M b v‖) (𝓝 0) (𝓝 (0 * ‖pr M b v‖)) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h2
      filter_upwards [h2.eventually_lt_const (half_pos (ht_pos cs hb h))] with t ht _ using ht
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨ε / 2, half_pos hε, fun t h3 h4 b hb h => (h2 (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos h3]; linarith) b hb h).le⟩

theorem re_low (hω : IsFundamentalWeights M ω) {t : ℝ} (hs : Sm cs j k v t) {ζ : ℂ} (hζ : ‖ζ‖ ≤ t) {b : B →₀ ℝ} (hb : b ∈ PR cs) (h : b ∉ PP cs j k) :
    ht j k b / 2 ≤ (pr M b (y0 ω j k + ζ • v)).re := by
  rw [map_add, map_smul, pr_y0 hω, Complex.add_re, Complex.ofReal_re, smul_eq_mul]
  have h1 := (abs_le.1 (Complex.abs_re_le_norm (ζ * pr M b v))).1
  have h2 : ‖ζ * pr M b v‖ ≤ ht j k b / 2 := by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hζ (norm_nonneg _)).trans (hs b hb h)
  linarith

/-- the constant of the rest term -/
noncomputable def Kc (cs : CoxeterSystem M W) (m : ℕ) (j k : B) (v ξ : B → ℂ) : ℝ := ∑ b ∈ PR cs \ PP cs j k, (m : ℝ) * (‖pr M b v‖ * ‖pr M b ξ‖ / (ht j k b / 2))

theorem Kc_nn (v ξ : B → ℂ) : 0 ≤ Kc cs m j k v ξ := Finset.sum_nonneg fun b hb => by
  have := ht_pos cs (Finset.mem_sdiff.1 hb).1 (Finset.mem_sdiff.1 hb).2
  positivity

/-- **the system near the point `y₀`**: along `v` the derivative of `d_ξ G` is `m λ/ζ` times itself, up to a bounded multiple of the gradient -/
theorem sys (hω : IsFundamentalWeights M ω) (P : Pl cs j k θ v) (hjk : j ≠ k) {ξ : B → ℂ} {l : ℂ} (hl : ∑ b ∈ PP cs j k, pr M b ξ • (cv b : B → ℂ) = l • ξ) {t : ℝ} (hs : Sm cs j k v t) {ζ : ℂ} (h0 : ζ ≠ 0) (hζ : ‖ζ‖ ≤ t)
    {G : (B → ℂ) → ℂ} (hG : IsSolm cs χ m G (y0 ω j k + ζ • v)) {A : ℝ} (hA : ∀ b ∈ PR cs, ‖fderiv ℂ G (y0 ω j k + ζ • v) (cv b)‖ ≤ A) (κ : ℂ) :
    ‖fderiv ℂ (fun w => fderiv ℂ G w ξ) (y0 ω j k + ζ • v) (κ • v) - m * l * (κ / ζ) * fderiv ℂ G (y0 ω j k + ζ • v) ξ‖ ≤ ‖κ‖ * (Kc cs m j k v ξ * A) := by
  classical
  set z := y0 ω j k + ζ • v with hz
  have h1 := ((HREALM.isSol_iff cs χ m).1 hG).2.self_of_nhds.1 (κ • v) ξ
  have hsub : PP cs j k ⊆ PR cs := fun b hb => ((mem_PP cs).1 hb).1
  rw [h1, ← Finset.sum_sdiff hsub]
  have h2 : ∑ b ∈ PP cs j k, (m : ℂ) * (pr M b (κ • v) * pr M b ξ / pr M b z * fderiv ℂ G z (cv b)) = m * l * (κ / ζ) * fderiv ℂ G z ξ := by
    have h3 : ∀ b ∈ PP cs j k, (m : ℂ) * (pr M b (κ • v) * pr M b ξ / pr M b z * fderiv ℂ G z (cv b)) = (m * (κ / ζ)) * fderiv ℂ G z (pr M b ξ • cv b) := fun b hb => by
      have h4 : pr M b v ≠ 0 := fun h => by have := P.re_pos cs hjk hb; rw [h] at this; simp at this
      rw [hz, map_add, map_smul, map_smul, pr_y0 hω, ht_PP cs hb, map_smul]
      simp only [smul_eq_mul, Complex.ofReal_zero, zero_add]
      field_simp
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, ← map_sum, hl, map_smul, smul_eq_mul]; ring
  rw [h2, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  unfold Kc
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hb
  have h5 := ht_pos cs h3 h4
  have h6 : ht j k b / 2 ≤ ‖pr M b z‖ := (re_low cs hω hs hζ h3 h4).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [norm_mul, norm_mul, norm_div, norm_mul, map_smul, norm_smul, Complex.norm_natCast]
  have h7 : ‖κ‖ * ‖pr M b v‖ * ‖pr M b ξ‖ / ‖pr M b z‖ ≤ ‖κ‖ * ‖pr M b v‖ * ‖pr M b ξ‖ / (ht j k b / 2) := div_le_div_of_nonneg_left (by positivity) (half_pos h5) h6
  have h8 := mul_le_mul h7 (hA b h3) (norm_nonneg _) (by positivity)
  calc _ ≤ (m : ℝ) * (‖κ‖ * ‖pr M b v‖ * ‖pr M b ξ‖ / (ht j k b / 2) * A) := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg m)
    _ = _ := by ring

theorem dG {G : (B → ℂ) → ℂ} {z : B → ℂ} (hG : IsSolm cs χ m G z) (ξ : B → ℂ) : HasFDerivAt (fun w => fderiv ℂ G w ξ) (fderiv ℂ (fun w => fderiv ℂ G w ξ) z) z :=
  ((hG.1.fderiv.differentiableAt).clm_apply (differentiableAt_const ξ)).hasFDerivAt

/-- the points of the chord -/
noncomputable def Zz (ω : B → B →₀ ℝ) (j k : B) (v : B → ℂ) (a : ℂ) (t r : ℝ) : B → ℂ := y0 ω j k + ((t : ℂ) * (chd a r * (starRingEnd ℂ) a)) • v

/-- **the estimate along the chord** -/
theorem est (hω : IsFundamentalWeights M ω) (P : Pl cs j k θ v) (hjk : j ≠ k) {ξ : B → ℂ} {l : ℂ} (hl : ∑ b ∈ PP cs j k, pr M b ξ • (cv b : B → ℂ) = l • ξ) {a : ℂ} (ha : a.im ≠ 0) (ha1 : ‖a‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → Sm cs j k v t → ∀ G : (B → ℂ) → ℂ, (∀ r ∈ Icc (0 : ℝ) 1, IsSolm cs χ m G (Zz ω j k v a t r)) → ∀ A : ℝ, (∀ r ∈ Icc (0 : ℝ) 1, ∀ b ∈ PR cs, ‖fderiv ℂ G (Zz ω j k v a t r) (cv b)‖ ≤ A) →
      ∀ r ∈ Icc (0 : ℝ) 1, ‖fderiv ℂ G (Zz ω j k v a t r) ξ - Complex.exp (m * l * (Complex.log (chd a r) - Complex.log a)) * fderiv ℂ G (Zz ω j k v a t 0) ξ‖ ≤ C * (t * A) ∧
        ‖Complex.exp (m * l * (Complex.log (chd a r) - Complex.log a))‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := seg0 ha (m * l)
  have hK := Kc_nn cs (m := m) (j := j) (k := k) v ξ
  refine ⟨C * (2 * Kc cs m j k v ξ) + C, by positivity, fun t ht hs G hG A hA r hr => ?_⟩
  have hca : ‖(starRingEnd ℂ) a‖ = 1 := by rw [Complex.norm_conj, ha1]
  have hca0 : (starRingEnd ℂ) a ≠ 0 := norm_ne_zero_iff.1 (by rw [hca]; norm_num)
  have pA : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨le_rfl, zero_le_one⟩ _ (simple_PR cs j))
  let κ : ℂ := t * (-(a + (starRingEnd ℂ) a) * (starRingEnd ℂ) a)
  have hκ : ‖κ‖ ≤ 2 * t := by
    show ‖(t : ℂ) * (-(a + (starRingEnd ℂ) a) * (starRingEnd ℂ) a)‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg, hca, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have := norm_add_le a ((starRingEnd ℂ) a)
    rw [ha1, hca] at this
    nlinarith
  have hch : ∀ r, chd a r ≠ 0 := fun r h => ha (by rw [← chd_im a r, h]; simp)
  have hz : ∀ r, HasDerivAt (fun r => Zz ω j k v a t r) (κ • v) r := fun r => by
    have h1 := ((((chd_deriv a r).mul_const ((starRingEnd ℂ) a)).const_mul (t : ℂ)).smul_const v).const_add (y0 ω j k)
    exact h1
  have hf : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => fderiv ℂ G (Zz ω j k v a t r) ξ) (fderiv ℂ (fun w => fderiv ℂ G w ξ) (Zz ω j k v a t r) (κ • v)) r := fun r hr => by
    have h1 := ((dG cs (hG r hr) ξ).restrictScalars ℝ).comp_hasDerivAt r (hz r)
    exact h1
  have h2 := h (fun r => fderiv ℂ G (Zz ω j k v a t r) ξ)
    (fun r => fderiv ℂ (fun w => fderiv ℂ G w ξ) (Zz ω j k v a t r) (κ • v) - m * l * (-(a + (starRingEnd ℂ) a) / chd a r) * fderiv ℂ G (Zz ω j k v a t r) ξ)
    (2 * t * (Kc cs m j k v ξ * A)) (fun r hr => (hf r hr).congr_deriv (by ring)) (fun r hr => ?_) r hr
  · refine ⟨h2.1.trans ?_, h2.2.trans ?_⟩
    · have := mul_nonneg hC (mul_nonneg ht.le pA)
      calc _ = C * (2 * Kc cs m j k v ξ) * (t * A) := by ring
        _ ≤ _ := by rw [add_mul]; linarith
    · have : 0 ≤ C * (2 * Kc cs m j k v ξ) := by positivity
      linarith
  · have hζ0 : (t : ℂ) * (chd a r * (starRingEnd ℂ) a) ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') (mul_ne_zero (hch r) hca0)
    have hζ : ‖(t : ℂ) * (chd a r * (starRingEnd ℂ) a)‖ ≤ t := by
      rw [norm_mul, norm_mul, hca, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
      nlinarith [chd_norm ha1 hr]
    have h3 := sys cs hω P hjk hl hs hζ0 hζ (hG r hr) (hA r hr) κ
    have h4 : κ / ((t : ℂ) * (chd a r * (starRingEnd ℂ) a)) = -(a + (starRingEnd ℂ) a) / chd a r := by
      show (t : ℂ) * (-(a + (starRingEnd ℂ) a) * (starRingEnd ℂ) a) / _ = _
      have := hch r
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hκ (mul_nonneg hK pA))

theorem cv_sum' {ι : Type*} (s : Finset ι) (f : ι → B →₀ ℝ) : (cv (∑ i ∈ s, f i) : B → ℂ) = ∑ i ∈ s, cv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext i; simp [cv]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cv_add, ih]

/-- the gradient is controlled by its parts along `v`, `conj v` and the weights off the bond -/
theorem dec (hω : IsFundamentalWeights M ω) (P : Pl cs j k θ v) (hjk : j ≠ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : (B → ℂ) →L[ℂ] ℂ, ∀ b ∈ PR cs, ‖L (cv b)‖ ≤ C * (‖L v‖ + ‖L (CJ B v)‖ + ∑ i ∈ Ic j k, ‖L (cv (ω i))‖) := by
  classical
  have h1 : ∀ b : B →₀ ℝ, ∃ (x y : ℂ) (s : B → ℂ), (cv b : B → ℂ) = x • v + y • CJ B v + ∑ i ∈ Ic j k, s i • cv (ω i) := fun b => by
    set g := gf (simpleRoot j) (simpleRoot k) with hg
    have hgk : gf (simpleRoot k) (simpleRoot j) = g := F16.Glue.geometricForm_comm _ _
    have hD : (1 - g ^ 2) ≠ 0 := by have := g_lt cs hjk; rw [← hg] at this; linarith
    let X := gf (simpleRoot j) b
    let Y := gf (simpleRoot k) b
    let u : ℝ := (X - g * Y) / (1 - g ^ 2)
    let w : ℝ := (Y - g * X) / (1 - g ^ 2)
    have hu : u + g * w = X := by show (X - g * Y) / (1 - g ^ 2) + g * ((Y - g * X) / (1 - g ^ 2)) = X; field_simp; ring
    have hw : g * u + w = Y := by show g * ((X - g * Y) / (1 - g ^ 2)) + (Y - g * X) / (1 - g ^ 2) = Y; field_simp; ring
    let e : B →₀ ℝ := b - u • simpleRoot j - w • simpleRoot k
    have hej : gf (simpleRoot j) e = 0 := by
      show gf (simpleRoot j) (b - u • simpleRoot j - w • simpleRoot k) = 0
      simp only [map_sub, map_smul, smul_eq_mul, gs, ← hg]; linarith
    have hek : gf (simpleRoot k) e = 0 := by
      show gf (simpleRoot k) (b - u • simpleRoot j - w • simpleRoot k) = 0
      simp only [map_sub, map_smul, smul_eq_mul, gs, hgk]; linarith
    have he : e = ∑ i ∈ Ic j k, gf (simpleRoot i) e • ω i := by
      have h2 : ∀ l, gf (simpleRoot l) (e - ∑ i ∈ Ic j k, gf (simpleRoot i) e • ω i) = 0 := fun l => by
        rw [map_sub, map_sum]
        have h3 : ∀ i, gf (simpleRoot l) (gf (simpleRoot i) e • ω i) = if l = i then gf (simpleRoot l) e else 0 := fun i => by
          have h4 : gf (simpleRoot l) (ω i) = if l = i then 1 else 0 := hω i l
          rw [map_smul, h4]; split_ifs with h; · rw [h]; simp
          · simp
        rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_ite_eq]
        split_ifs with h
        · exact sub_self _
        · have : l = j ∨ l = k := by by_contra hc; push Not at hc; exact h (mem_Ic.2 hc)
          rcases this with rfl | rfl
          · rw [hej, sub_zero]
          · rw [hek, sub_zero]
      by_contra hne
      have h5 := F16.Glue.geometricForm_pos cs _ (sub_ne_zero.2 hne)
      rw [CLHREAL.gf_sum] at h5
      rw [Finset.sum_eq_zero fun i _ => by rw [h2 i, mul_zero]] at h5
      exact lt_irrefl _ h5
    obtain ⟨p1, q1, e1⟩ := P.sp j (Or.inl rfl)
    obtain ⟨p2, q2, e2⟩ := P.sp k (Or.inr rfl)
    refine ⟨u * p1 + w * p2, u * q1 + w * q2, fun i => ((gf (simpleRoot i) e : ℝ) : ℂ), ?_⟩
    have h6 : b = u • simpleRoot j + w • simpleRoot k + e := by show b = _ + (b - u • simpleRoot j - w • simpleRoot k); abel
    have h7 : (cv e : B → ℂ) = ∑ i ∈ Ic j k, ((gf (simpleRoot i) e : ℝ) : ℂ) • cv (ω i) := by
      conv_lhs => rw [he]
      rw [cv_sum']
      exact Finset.sum_congr rfl fun i _ => cv_smul _ _
    conv_lhs => rw [h6]
    rw [cv_add, cv_add, cv_smul, cv_smul, h7, e1, e2]
    module
  choose x y s hs using h1
  let C : (B →₀ ℝ) → ℝ := fun b => ‖x b‖ + ‖y b‖ + ∑ i ∈ Ic j k, ‖s b i‖
  have hC : ∀ b, 0 ≤ C b := fun b => by positivity
  refine ⟨∑ b ∈ PR cs, C b, Finset.sum_nonneg fun b _ => hC b, fun L b hb => ?_⟩
  have h2 : ∀ i ∈ Ic j k, ‖s b i‖ ≤ ∑ i ∈ Ic j k, ‖s b i‖ := fun i hi => Finset.single_le_sum (f := fun i => ‖s b i‖) (fun i _ => norm_nonneg _) hi
  set S := ∑ i ∈ Ic j k, ‖L (cv (ω i))‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have h3 : ‖L (cv b)‖ ≤ C b * (‖L v‖ + ‖L (CJ B v)‖ + S) := by
    rw [hs b, map_add, map_add, map_smul, map_smul, map_sum]
    have a1 : ‖∑ i ∈ Ic j k, L (s b i • cv (ω i))‖ ≤ (∑ i ∈ Ic j k, ‖s b i‖) * S := by
      refine (norm_sum_le _ _).trans ?_
      rw [hS, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by rw [map_smul, norm_smul]; exact mul_le_mul_of_nonneg_right (h2 i hi) (norm_nonneg _)
    have a2 := norm_add₃_le (a := x b • L v) (b := y b • L (CJ B v)) (c := ∑ i ∈ Ic j k, L (s b i • cv (ω i)))
    rw [norm_smul, norm_smul] at a2
    have n1 := norm_nonneg (x b); have n2 := norm_nonneg (y b); have n3 := norm_nonneg (L v); have n4 := norm_nonneg (L (CJ B v))
    have n5 : 0 ≤ ∑ i ∈ Ic j k, ‖s b i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    show _ ≤ (‖x b‖ + ‖y b‖ + ∑ i ∈ Ic j k, ‖s b i‖) * _
    nlinarith [mul_nonneg n1 n4, mul_nonneg n1 hS0, mul_nonneg n2 n3, mul_nonneg n2 hS0, mul_nonneg n5 n3, mul_nonneg n5 n4]
  exact h3.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun b _ => hC b) hb) (by positivity))

theorem y0_CJ (ω : B → B →₀ ℝ) (j k : B) : CJ B (y0 ω j k) = y0 ω j k := funext fun l => Complex.conj_ofReal _

/-- geometry of the chord at the wall `H_l`, `l = j` or `l = k` -/
theorem chord (hω : IsFundamentalWeights M ω) (P : Pl cs j k θ v) {l : B} (hl : l = j ∨ l = k) {a : ℂ} (ha1 : ‖a‖ = 1) (hla : pr M (simpleRoot l) v = a) (hsl : wC cs (cs.simple l) v = -a ^ 2 • CJ B v)
    {s : ℝ} (hsa : 0 < s * a.im) {t : ℝ} (ht : 0 < t) (hs : Sm cs j k v t) :
    y0 ω j k + (t : ℂ) • v ∈ Tb ∧ Zz ω j k v a t 0 = y0 ω j k + (t : ℂ) • v ∧ Zz ω j k v a t 1 = wC cs (cs.simple l) (CJ B (y0 ω j k + (t : ℂ) • v)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, Zz ω j k v a t r ∈ Dj cs s l := by
  have hac : a * (starRingEnd ℂ) a = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha1]; norm_num
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [P.h0, Real.pi_pos], P.h1⟩
  have e : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hyl : ∀ i, i = j ∨ i = k → pr M (simpleRoot i) (y0 ω j k) = 0 := fun i hi => by
    rw [pr_y0 hω, ht_PP cs ((mem_PP cs).2 ⟨simple_PR cs i, fun l h1 h2 => ?_⟩), Complex.ofReal_zero]
    have : i ≠ l := fun h => by rcases hi with rfl | rfl; exacts [h1 h.symm, h2 h.symm]
    simp [simpleRoot, Finsupp.single_apply, this]
  have hT : y0 ω j k + (t : ℂ) • v ∈ Tb := fun i => by
    by_cases hi : i = j ∨ i = k
    · rw [map_add, hyl i hi, zero_add, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      refine mul_pos ht ?_
      rcases hi with rfl | rfl
      · rw [P.vj, Complex.exp_ofReal_mul_I_re]; exact hc
      · rw [P.vk, e, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; exact hc
    · push Not at hi
      have h1 : simpleRoot i ∉ PP cs j k := fun h => by
        have := ((mem_PP cs).1 h).2 i hi.1 hi.2
        rw [F16.Glue.simpleRoot_apply_self] at this; exact one_ne_zero this
      have h2 := re_low cs hω hs (ζ := (t : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]) (simple_PR cs i) h1
      have h3 := ht_pos cs (simple_PR cs i) h1
      linarith
  have h0 : Zz ω j k v a t 0 = y0 ω j k + (t : ℂ) • v := by unfold Zz; rw [chd_zero, hac, mul_one]
  have h1 : Zz ω j k v a t 1 = wC cs (cs.simple l) (CJ B (y0 ω j k + (t : ℂ) • v)) := by
    rw [← HREALM.CJ_wC, map_add, map_smul, HREALM.wall_fix cs (hyl l hl), hsl, map_add, y0_CJ, CJ_smul, CJ_smul, CJ_CJ, Complex.conj_ofReal]
    unfold Zz
    rw [chd_one, smul_smul]
    congr 2
    simp only [map_neg, map_pow]; ring
  have hD0 : Zz ω j k v a t 0 ∈ Dj cs s l := by
    rw [h0, mem_Dj]
    refine ⟨fun b hb _ => CLHREAL.re_pos cs hb hT, ?_⟩
    rw [map_add, hyl l hl, zero_add, map_smul, hla, smul_eq_mul, Complex.im_ofReal_mul]
    nlinarith
  have hD1 : Zz ω j k v a t 1 ∈ Dj cs s l := by
    rw [mem_Dj]
    constructor
    · intro b hb hne
      rw [h1, pr_sj, pr_conj, Complex.conj_re]
      exact CLHREAL.re_pos cs (sj_PR cs l hb hne) hT
    · rw [h1, pr_sj_self, pr_conj, map_add, hyl l hl, zero_add, map_smul, hla, smul_eq_mul, Complex.neg_im, Complex.conj_im, neg_neg, Complex.im_ofReal_mul]
      nlinarith
  refine ⟨hT, h0, h1, fun r hr => ?_⟩
  have h2 : Zz ω j k v a t r = (1 - r) • Zz ω j k v a t 0 + r • Zz ω j k v a t 1 := by
    unfold Zz
    rw [chd_zero, chd_one]
    funext i
    simp only [chd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  rw [h2]
  exact convex_Dj cs s l hD0 hD1 (by linarith [hr.2]) hr.1 (by ring)

/-- the gradient of `p_i` at the conjugate point -/
theorem conj_grad (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (i : B) {z : B → ℂ} (hz : z ∈ Tb) (η : B → ℂ) :
    fderiv ℂ (p i) (CJ B z) η = (starRingEnd ℂ) (fderiv ℂ (p i) z (CJ B η)) := by
  have h1 := (((E.bv i).1 z hz).1.differentiableAt).hasFDerivAt
  have h2 := (((E.bv i).1 _ (CJ_tube hz)).1.differentiableAt).hasFDerivAt
  have h3 : HasFDerivAt (fun z => (starRingEnd ℂ) (p i (CJ B z))) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (((fderiv ℂ (p i) (CJ B z)).restrictScalars ℝ).comp (CJ B))) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z ((h2.restrictScalars ℝ).comp z (CJ B).hasFDerivAt)
  have h4 : (fun z => (starRingEnd ℂ) (p i (CJ B z))) =ᶠ[𝓝 z] p i := by
    filter_upwards [OBEDGE.isOpen_tube.mem_nhds hz] with y hy using E.conj cs hm hM hω i y hy
  have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (h1.restrictScalars ℝ)
  have h6 := congrArg (fun L => L (CJ B η)) h5
  have h7 : (starRingEnd ℂ) (fderiv ℂ (p i) (CJ B z) (CJ B (CJ B η))) = fderiv ℂ (p i) z (CJ B η) := h6
  rw [CJ_CJ] at h7
  rw [← h7, Complex.conj_conj]

/-- the gradients at the two ends of the chord, for a half turn `E p_k = e p_k` -/
theorem ends (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (P : Pl cs j k θ v) {l : B} (hl : l = j ∨ l = k) {a : ℂ} (ha1 : ‖a‖ = 1) (hla : pr M (simpleRoot l) v = a)
    (hsl : wC cs (cs.simple l) v = -a ^ 2 • CJ B v) {s : ℝ} (hsa : 0 < s * a.im) {e : ℂ} {G : (B → ℂ) → ℂ} (hG : ∀ z ∈ Dj cs s l, IsSolm cs χ m G z) (hGp : ∀ z ∈ Tb, z ∈ Dj cs s l → G z = p k z)
    (hGe : ∀ z ∈ Tb, wa cs (cs.simple l) z ∈ Dj cs s l → e * p k z = G (wa cs (cs.simple l) z)) {t : ℝ} (ht : 0 < t) (hs : Sm cs j k v t) :
    (∀ ξ, fderiv ℂ G (Zz ω j k v a t 0) ξ = fderiv ℂ (p k) (y0 ω j k + (t : ℂ) • v) ξ) ∧
    fderiv ℂ G (Zz ω j k v a t 1) v = -(e * a ^ 2) * (starRingEnd ℂ) (fderiv ℂ (p k) (y0 ω j k + (t : ℂ) • v) v) ∧
    fderiv ℂ G (Zz ω j k v a t 1) (CJ B v) = -(e * (starRingEnd ℂ) a ^ 2) * (starRingEnd ℂ) (fderiv ℂ (p k) (y0 ω j k + (t : ℂ) • v) (CJ B v)) := by
  obtain ⟨hT, h0, h1, hD⟩ := chord cs hω P hl ha1 hla hsl hsa ht hs
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set Z := y0 ω j k + (t : ℂ) • v with hZ
  have key : ∀ ξ, fderiv ℂ G (Zz ω j k v a t 1) ξ = e * fderiv ℂ (p k) (CJ B Z) (wC cs (cs.simple l) ξ) := fun ξ => by
    have h2 := (((E.bv k).1 _ (CJ_tube hT)).1.differentiableAt).hasFDerivAt.const_mul e
    have h3 := ((hG _ (hD 1 z1)).1.differentiableAt).hasFDerivAt
    rw [h1] at h3 ⊢
    have h4 := h3.comp (CJ B Z) (wC cs (cs.simple l)).hasFDerivAt
    have h5 : (fun z => e * p k z) =ᶠ[𝓝 (CJ B Z)] (G ∘ wC cs (cs.simple l)) := by
      have h6 : ∀ᶠ z in 𝓝 (CJ B Z), wC cs (cs.simple l) z ∈ Dj cs s l := (wC cs (cs.simple l)).continuous.continuousAt.eventually ((isOpen_Dj cs s l).mem_nhds (by rw [← h1]; exact hD 1 z1))
      filter_upwards [h6, OBEDGE.isOpen_tube.mem_nhds (CJ_tube hT)] with z h7 h8
      have := hGe z h8 (by rw [wa_eq]; exact h7)
      rw [wa_eq] at this; exact this
    have h6 := (h4.congr_of_eventuallyEq h5).unique h2
    have h7 := congrArg (fun L => L (wC cs (cs.simple l) ξ)) h6
    have h8 : fderiv ℂ G (wC cs (cs.simple l) (CJ B Z)) (wC cs (cs.simple l) (wC cs (cs.simple l) ξ)) = e * fderiv ℂ (p k) (CJ B Z) (wC cs (cs.simple l) ξ) := h7
    rwa [wC_sj] at h8
  refine ⟨fun ξ => ?_, ?_, ?_⟩
  · have h2 : G =ᶠ[𝓝 Z] p k := by
      filter_upwards [(isOpen_Dj cs s l).mem_nhds (by rw [← h0]; exact hD 0 z0), OBEDGE.isOpen_tube.mem_nhds hT] with z h3 h4 using hGp z h4 h3
    rw [h0, h2.fderiv_eq]
  · rw [key, hsl, map_smul, conj_grad cs hm hM hω E k hT, CJ_CJ, smul_eq_mul]; ring
  · have h2 : wC cs (cs.simple l) (CJ B v) = -(starRingEnd ℂ) a ^ 2 • v := by
      rw [← HREALM.CJ_wC, hsl, CJ_smul, CJ_CJ, map_neg, map_pow]
    rw [key, h2, map_smul, conj_grad cs hm hM hω E k hT, smul_eq_mul]; ring

theorem alg {H x y : ℂ} {X : ℝ} (h1 : ‖-(1 * x) * (starRingEnd ℂ) H - Complex.I ^ m * H‖ ≤ X) (h2 : ‖-((-1) ^ (m + 1) * y) * (starRingEnd ℂ) H - (-Complex.I) ^ m * H‖ ≤ X) : ‖x + y‖ * ‖H‖ ≤ 2 * X := by
  have e1 : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have e2 : (-Complex.I) ^ m = (-1) ^ m * Complex.I ^ m := by rw [← mul_pow]; congr 1; ring
  have h3 : (x + y) * (starRingEnd ℂ) H = (-1) ^ m * (-((-1) ^ (m + 1) * y) * (starRingEnd ℂ) H - (-Complex.I) ^ m * H) - (-(1 * x) * (starRingEnd ℂ) H - Complex.I ^ m * H) := by
    rw [e2, pow_succ]; linear_combination (-(y * (starRingEnd ℂ) H) + Complex.I ^ m * H) * e1
  have h4 : ‖x + y‖ * ‖H‖ = ‖(x + y) * (starRingEnd ℂ) H‖ := by rw [norm_mul, Complex.norm_conj]
  rw [h4, h3]
  refine (norm_sub_le _ _).trans ?_
  have h5 : ‖(-1 : ℂ) ^ m‖ = 1 := by rw [norm_pow]; simp
  rw [norm_mul, h5, one_mul]; linarith

theorem im_e {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) : 0 < (Complex.exp (θ * Complex.I)).im ∧ (Complex.exp (-(θ * Complex.I))).im < 0 ∧ ‖Complex.exp (θ * Complex.I)‖ = 1 ∧ ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
  have e : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  refine ⟨by rw [Complex.exp_ofReal_mul_I_im]; exact h2, by rw [e, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; linarith, Complex.norm_exp_ofReal_mul_I θ, by rw [e]; exact Complex.norm_exp_ofReal_mul_I _⟩

set_option maxHeartbeats 2000000 in
/-- **the gradient of `p_k` near `y₀` is controlled by its parts along the weights off the bond**, if `E_j p_k = p_k` -/
theorem grad_small (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (P : Pl cs j k θ v) (hjk : j ≠ k) (hg0 : gf (simpleRoot j) (simpleRoot k) ≠ 0)
    (t1 : IsTurnm cs χ m 1 j (p k) (p k)) (t2 : IsTurnm cs χ m (-1) k (p k) (fun z => (-1) ^ (m + 1) * p k z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ → Sm cs j k v t ∧ y0 ω j k + (t : ℂ) • v ∈ Tb ∧
      ∀ b ∈ PR cs, ‖fderiv ℂ (p k) (y0 ω j k + (t : ℂ) • v) (cv b)‖ ≤ C * ∑ i ∈ Ic j k, ‖fderiv ℂ (p k) (y0 ω j k + (t : ℂ) • v) (cv (ω i))‖ := by
  classical
  obtain ⟨G1, s1, g1, r1⟩ := t1
  obtain ⟨G2, s2, g2, r2⟩ := t2
  obtain ⟨i1, i2, n1, n2⟩ := im_e P.h0 P.h1
  set a1 := Complex.exp (θ * Complex.I) with ha1
  set a2 := Complex.exp (-(θ * Complex.I)) with ha2
  have hq1 : a1 ^ 2 = Complex.exp (2 * θ * Complex.I) := by rw [ha1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq2 : a2 ^ 2 = Complex.exp (-(2 * θ * Complex.I)) := by rw [ha2, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have c1 : (starRingEnd ℂ) a1 = a2 := expc θ
  have c2 : (starRingEnd ℂ) a2 = a1 := by rw [← c1, Complex.conj_conj]
  have hsum : a1 ^ 2 + a2 ^ 2 = 2 * (gf (simpleRoot j) (simpleRoot k) : ℂ) := by
    have h3 : Complex.cos ((2 * θ : ℝ) : ℂ) = (gf (simpleRoot j) (simpleRoot k) : ℂ) := by rw [← Complex.ofReal_cos, P.hg]
    rw [Complex.cos] at h3
    rw [hq1, hq2, ← h3]
    push_cast
    rw [show -(2 * (θ : ℂ) * Complex.I) = -(2 * (θ : ℂ)) * Complex.I by ring]; ring
  have hS0 : 0 < ‖a1 ^ 2 + a2 ^ 2‖ := by rw [hsum]; exact norm_pos_iff.2 (mul_ne_zero two_ne_zero (by exact_mod_cast hg0))
  have sj1 : wC cs (cs.simple j) v = -a1 ^ 2 • CJ B v := by rw [hq1]; exact P.sj
  have sk1 : wC cs (cs.simple k) v = -a2 ^ 2 • CJ B v := by rw [hq2]; exact P.sk
  let nn : ℂ := ((PP cs j k).card : ℂ) / 2
  have ev : ∑ b ∈ PP cs j k, pr M b v • (cv b : B → ℂ) = nn • v := by obtain ⟨x, y, h⟩ := P.ex; rw [h]; exact PP_eig cs hjk hg0 x y
  have ev' : ∑ b ∈ PP cs j k, pr M b (CJ B v) • (cv b : B → ℂ) = nn • CJ B v := by obtain ⟨x, y, h⟩ := P.ex'; rw [h]; exact PP_eig cs hjk hg0 x y
  have ew : ∀ i ∈ Ic j k, ∑ b ∈ PP cs j k, pr M b (cv (ω i)) • (cv b : B → ℂ) = (0 : ℂ) • (cv (ω i) : B → ℂ) := fun i hi => by
    rw [zero_smul]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [pr_cv, gf_om hω, ((mem_PP cs).1 hb).2 i (mem_Ic.1 hi).1 (mem_Ic.1 hi).2, Complex.ofReal_zero, zero_smul]
  obtain ⟨C1, p1, e1⟩ := est cs (χ := χ) (m := m) hω P hjk ev i1.ne' n1
  obtain ⟨C2, p2, e2⟩ := est cs (χ := χ) (m := m) hω P hjk ev' i1.ne' n1
  obtain ⟨C3, p3, e3⟩ := est cs (χ := χ) (m := m) hω P hjk ev i2.ne n2
  obtain ⟨C4, p4, e4⟩ := est cs (χ := χ) (m := m) hω P hjk ev' i2.ne n2
  have w1 := fun i : Ic j k => est cs (χ := χ) (m := m) hω P hjk (ew i.1 i.2) i1.ne' n1
  have w2 := fun i : Ic j k => est cs (χ := χ) (m := m) hω P hjk (ew i.1 i.2) i2.ne n2
  choose C5 p5 e5 using w1
  choose C6 p6 e6 using w2
  obtain ⟨D, hD, dD⟩ := dec cs hω P hjk
  let C := C1 + C2 + C3 + C4 + ∑ i, C5 i + ∑ i, C6 i
  have q5 : 0 ≤ ∑ i, C5 i := Finset.sum_nonneg fun i _ => p5 i
  have q6 : 0 ≤ ∑ i, C6 i := Finset.sum_nonneg fun i _ => p6 i
  have hC : 0 ≤ C := by positivity
  have l5 : ∀ i, C5 i ≤ C := fun i => by
    have := Finset.single_le_sum (fun i _ => p5 i) (Finset.mem_univ i)
    show _ ≤ C1 + C2 + C3 + C4 + ∑ i, C5 i + ∑ i, C6 i; linarith
  have l6 : ∀ i, C6 i ≤ C := fun i => by
    have := Finset.single_le_sum (fun i _ => p6 i) (Finset.mem_univ i)
    show _ ≤ C1 + C2 + C3 + C4 + ∑ i, C5 i + ∑ i, C6 i; linarith
  have l1 : C1 ≤ C := by show _ ≤ C1 + C2 + C3 + C4 + ∑ i, C5 i + ∑ i, C6 i; linarith
  have l2 : C2 ≤ C := by show _ ≤ C1 + C2 + C3 + C4 + ∑ i, C5 i + ∑ i, C6 i; linarith
  have l3 : C3 ≤ C := by show _ ≤ C1 + C2 + C3 + C4 + ∑ i, C5 i + ∑ i, C6 i; linarith
  have l4 : C4 ≤ C := by show _ ≤ C1 + C2 + C3 + C4 + ∑ i, C5 i + ∑ i, C6 i; linarith
  clear_value C
  let C7 : ℝ := 2 * C / ‖a1 ^ 2 + a2 ^ 2‖
  have p7 : 0 ≤ C7 := by positivity
  let K : ℝ := D * (2 * (C * C7 + C) + (Ic j k).card * C)
  have pK : 0 ≤ K := by positivity
  obtain ⟨t', ht', hs'⟩ := Sm_ev cs (j := j) (k := k) v
  refine ⟨2 * (D * C), by positivity, min t' (1 / (2 * (K + 1))), lt_min ht' (by positivity), fun t ht htt => ?_⟩
  have hs := hs' t ht (htt.trans (min_le_left _ _))
  have htK : t * K ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (htt.trans (min_le_right _ _))
    nlinarith
  obtain ⟨hT, h10, -, hD1⟩ := chord cs hω P (Or.inl rfl) n1 P.vj sj1 (s := 1) (by rw [one_mul]; exact i1) ht hs
  obtain ⟨-, h20, -, hD2⟩ := chord cs hω P (Or.inr rfl) n2 P.vk sk1 (s := -1) (by linarith) ht hs
  obtain ⟨a10, a11, a12⟩ := ends cs hm hM hω E P (Or.inl rfl) n1 P.vj sj1 (s := 1) (by rw [one_mul]; exact i1) (e := 1) s1 g1 (fun z h h' => by rw [one_mul]; exact r1 z h h') ht hs
  obtain ⟨a20, a21, a22⟩ := ends cs hm hM hω E P (Or.inr rfl) n2 P.vk sk1 (s := -1) (by linarith) (e := (-1) ^ (m + 1)) s2 g2 r2 ht hs
  refine ⟨hs, hT, ?_⟩
  set Z := y0 ω j k + (t : ℂ) • v with hZ
  set T := ∑ i ∈ Ic j k, ‖fderiv ℂ (p k) Z (cv (ω i))‖ with hTd
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => norm_nonneg _
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let F1 : Icc (0 : ℝ) 1 × PR cs → ℝ := fun x => ‖fderiv ℂ G1 (Zz ω j k v a1 t x.1) (cv x.2.1)‖
  let F2 : Icc (0 : ℝ) 1 × PR cs → ℝ := fun x => ‖fderiv ℂ G2 (Zz ω j k v a2 t x.1) (cv x.2.1)‖
  let F : Bool × Icc (0 : ℝ) 1 × PR cs → ℝ := fun x => if x.1 then F1 x.2 else F2 x.2
  haveI : Nonempty (PR cs) := ⟨⟨_, simple_PR cs j⟩⟩
  have hb : ∃ A₀, ∀ x, F x ≤ A₀ := by
    obtain ⟨-, -, -, b1⟩ := BOUNDM.good_Dj cs χ m hM j (s := 1) (Or.inl rfl)
    obtain ⟨-, -, -, b2⟩ := BOUNDM.good_Dj cs χ m hM k (s := -1) (Or.inr rfl)
    let ρ : ℝ := ‖y0 ω j k‖ + t * ‖v‖
    have hρ : ∀ a : ℂ, ‖a‖ = 1 → ∀ r ∈ Icc (0 : ℝ) 1, ‖Zz ω j k v a t r‖ ≤ ρ := fun a ha r hr => by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_conj, ha, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_right (by nlinarith [chd_norm ha hr]) (norm_nonneg _)
    obtain ⟨B1, u1⟩ := (b1 G1 s1).1 ρ
    obtain ⟨B2, u2⟩ := (b2 G2 s2).1 ρ
    let N : ℝ := ∑ b ∈ PR cs, ‖(cv b : B → ℂ)‖
    have hN : ∀ b ∈ PR cs, ‖(cv b : B → ℂ)‖ ≤ N := fun b hb => Finset.single_le_sum (f := fun b => ‖(cv b : B → ℂ)‖) (fun _ _ => norm_nonneg _) hb
    have hB1 : 0 ≤ B1 := (norm_nonneg _).trans (u1 _ (hD1 0 z0) (hρ _ n1 0 z0))
    have hB2 : 0 ≤ B2 := (norm_nonneg _).trans (u2 _ (hD2 0 z0) (hρ _ n2 0 z0))
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨(B1 + B2) * N, ?_⟩
    rintro ⟨b, r, u⟩
    cases b
    · show ‖fderiv ℂ G2 (Zz ω j k v a2 t r) (cv u.1)‖ ≤ _
      refine ((fderiv ℂ G2 _).le_opNorm _).trans ((mul_le_mul (u2 _ (hD2 r.1 r.2) (hρ _ n2 r.1 r.2)) (hN u.1 u.2) (norm_nonneg _) hB2).trans ?_)
      nlinarith [mul_nonneg hB1 hN0]
    · show ‖fderiv ℂ G1 (Zz ω j k v a1 t r) (cv u.1)‖ ≤ _
      refine ((fderiv ℂ G1 _).le_opNorm _).trans ((mul_le_mul (u1 _ (hD1 r.1 r.2) (hρ _ n1 r.1 r.2)) (hN u.1 u.2) (norm_nonneg _) hB1).trans ?_)
      nlinarith [mul_nonneg hB2 hN0]
  obtain ⟨A₀, hA₀⟩ := hb
  obtain ⟨f1, f2⟩ := P.fac cs hjk m
  rw [← ha1] at f1
  rw [← ha2] at f2
  have step : ∀ A, (∀ x, F x ≤ A) → ∀ x, F x ≤ A / 2 + D * C * T := fun A hA => by
    have A1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b ∈ PR cs, ‖fderiv ℂ G1 (Zz ω j k v a1 t r) (cv b)‖ ≤ A := fun r hr b hb => hA (true, ⟨r, hr⟩, ⟨b, hb⟩)
    have A2 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ b ∈ PR cs, ‖fderiv ℂ G2 (Zz ω j k v a2 t r) (cv b)‖ ≤ A := fun r hr b hb => hA (false, ⟨r, hr⟩, ⟨b, hb⟩)
    have pA : 0 ≤ A := (norm_nonneg _).trans (A1 0 z0 _ (simple_PR cs j))
    have ptA : 0 ≤ t * A := mul_nonneg ht.le pA
    have S1 : ∀ r ∈ Icc (0 : ℝ) 1, IsSolm cs χ m G1 (Zz ω j k v a1 t r) := fun r hr => s1 _ (hD1 r hr)
    have S2 : ∀ r ∈ Icc (0 : ℝ) 1, IsSolm cs χ m G2 (Zz ω j k v a2 t r) := fun r hr => s2 _ (hD2 r hr)
    have mo : ∀ {x C' : ℝ}, C' ≤ C → x ≤ C' * (t * A) → x ≤ C * (t * A) := fun h h' => h'.trans (mul_le_mul_of_nonneg_right h ptA)
    have m1 := fun r hr => e1 t ht hs G1 S1 A A1 r hr
    have m2 := fun r hr => e2 t ht hs G1 S1 A A1 r hr
    have m3 := fun r hr => e3 t ht hs G2 S2 A A2 r hr
    have m4 := fun r hr => e4 t ht hs G2 S2 A A2 r hr
    have H1 : ‖fderiv ℂ (p k) Z v‖ ≤ C7 * (t * A) := by
      have x1 := (m1 1 z1).1
      have x2 := (m3 1 z1).1
      rw [chd_one, a10, a11, f1] at x1
      rw [chd_one, a20, a21, f2] at x2
      have x3 := alg (mo l1 x1) (mo l3 x2)
      show _ ≤ 2 * C / ‖a1 ^ 2 + a2 ^ 2‖ * (t * A)
      rw [div_mul_eq_mul_div, le_div_iff₀ hS0]; linarith
    have H2 : ‖fderiv ℂ (p k) Z (CJ B v)‖ ≤ C7 * (t * A) := by
      have x1 := (m2 1 z1).1
      have x2 := (m4 1 z1).1
      rw [chd_one, a10, a12, f1] at x1
      rw [chd_one, a20, a22, f2] at x2
      have x3 := alg (mo l2 x1) (mo l4 x2)
      rw [c1, c2, add_comm (a2 ^ 2)] at x3
      show _ ≤ 2 * C / ‖a1 ^ 2 + a2 ^ 2‖ * (t * A)
      rw [div_mul_eq_mul_div, le_div_iff₀ hS0]; linarith
    have tri : ∀ {x y e : ℂ} {X C' h : ℝ}, C' ≤ C → 0 ≤ h → ‖x - e * y‖ ≤ C' * X ∧ ‖e‖ ≤ C' → 0 ≤ X → ‖y‖ ≤ h → ‖x‖ ≤ C * h + C * X := fun {x y e X C' h} hc hh hx hX hy => by
      have : x = e * y + (x - e * y) := by ring
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hx.1.trans (mul_le_mul_of_nonneg_right hc hX)))
      rw [norm_mul]; exact mul_le_mul (hx.2.trans hc) hy (norm_nonneg _) hC
    have p7' : 0 ≤ C7 * (t * A) := mul_nonneg p7 ptA
    have fin : ∀ L : (B → ℂ) →L[ℂ] ℂ, ‖L v‖ ≤ C * (C7 * (t * A)) + C * (t * A) → ‖L (CJ B v)‖ ≤ C * (C7 * (t * A)) + C * (t * A) →
        (∀ i ∈ Ic j k, ‖L (cv (ω i))‖ ≤ C * ‖fderiv ℂ (p k) Z (cv (ω i))‖ + C * (t * A)) → ∀ b ∈ PR cs, ‖L (cv b)‖ ≤ A / 2 + D * C * T := fun L y1 y2 y3 b hb => by
      refine (dD L b hb).trans ?_
      have y4 : ∑ i ∈ Ic j k, ‖L (cv (ω i))‖ ≤ C * T + (Ic j k).card * (C * (t * A)) := by
        refine (Finset.sum_le_sum y3).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have y5 : D * (‖L v‖ + ‖L (CJ B v)‖ + ∑ i ∈ Ic j k, ‖L (cv (ω i))‖) ≤ D * ((C * (C7 * (t * A)) + C * (t * A)) + (C * (C7 * (t * A)) + C * (t * A)) + (C * T + (Ic j k).card * (C * (t * A)))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add y1 y2) y4) hD
      refine y5.trans ?_
      have y6 : D * ((C * (C7 * (t * A)) + C * (t * A)) + (C * (C7 * (t * A)) + C * (t * A)) + (C * T + (Ic j k).card * (C * (t * A)))) = t * K * A + D * C * T := by
        show _ = t * (D * (2 * (C * C7 + C) + (Ic j k).card * C)) * A + D * C * T; ring
      rw [y6]
      nlinarith [mul_le_mul_of_nonneg_right htK pA]
    rintro ⟨b, r, u⟩
    cases b
    · refine fin (fderiv ℂ G2 (Zz ω j k v a2 t r)) ?_ ?_ (fun i hi => ?_) u.1 u.2
      · exact tri l3 p7' (m3 r.1 r.2) ptA (by rw [a20]; exact H1)
      · exact tri l4 p7' (m4 r.1 r.2) ptA (by rw [a20]; exact H2)
      · exact tri (l6 ⟨i, hi⟩) (norm_nonneg _) (e6 ⟨i, hi⟩ t ht hs G2 S2 A A2 r.1 r.2) ptA (by rw [a20])
    · refine fin (fderiv ℂ G1 (Zz ω j k v a1 t r)) ?_ ?_ (fun i hi => ?_) u.1 u.2
      · exact tri l1 p7' (m1 r.1 r.2) ptA (by rw [a10]; exact H1)
      · exact tri l2 p7' (m2 r.1 r.2) ptA (by rw [a10]; exact H2)
      · exact tri (l5 ⟨i, hi⟩) (norm_nonneg _) (e5 ⟨i, hi⟩ t ht hs G1 S1 A A1 r.1 r.2) ptA (by rw [a10])
  intro b hb
  have h1 := boot F hA₀ step (true, ⟨0, z0⟩, ⟨b, hb⟩)
  have h2 : F (true, ⟨0, z0⟩, ⟨b, hb⟩) = ‖fderiv ℂ (p k) Z (cv b)‖ := by
    show ‖fderiv ℂ G1 (Zz ω j k v a1 t 0) (cv b)‖ = _
    rw [a10]
  rw [h2] at h1
  linarith

/-- the parts of the gradient along the weights off the bond go to 0 at `y₀`: `p_k = 0` on the complex wall `H_k`, and the estimate of Cauchy -/
theorem tau0 (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (P : Pl cs j k θ v) (hjk : j ≠ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ t₁ > 0, ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ i ∈ Ic j k, ‖fderiv ℂ (p k) (y0 ω j k + (t : ℂ) • v) (cv (ω i))‖ ≤ C * t := by
  classical
  obtain ⟨i1, i2, n1, n2⟩ := im_e P.h0 P.h1
  have hq1 : Complex.exp (θ * Complex.I) ^ 2 = Complex.exp (2 * θ * Complex.I) := by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨t', ht', hs'⟩ := Sm_ev cs (j := j) (k := k) v
  have hT := fun t (ht : 0 < t) (htt : t ≤ t') => (chord cs hω P (Or.inl rfl) n1 P.vj (by rw [hq1]; exact P.sj) (s := 1) (by rw [one_mul]; exact i1) ht (hs' t ht htt)).1
  let R : ℝ := ‖y0 ω j k‖ + ‖v‖ + ∑ i, ‖(cv (ω i) : B → ℂ)‖ + 1
  obtain ⟨-, -, -, gd⟩ := BOUNDM.good_tube cs χ m hM
  obtain ⟨-, hL, -⟩ := gd (p k) (E.bv k).1
  obtain ⟨L, hL⟩ := hL R
  refine ⟨(L * ‖v‖) / (1 / 4), by positivity, min t' 1, lt_min ht' one_pos, fun t ht htt i hi => ?_⟩
  have htt' := htt.trans (min_le_left _ _)
  have ht1 := htt.trans (min_le_right _ _)
  set w : B → ℂ := cv (ω i) with hw
  have hw1 : ‖w‖ ≤ ∑ i, ‖(cv (ω i) : B → ℂ)‖ := Finset.single_le_sum (f := fun i => ‖(cv (ω i) : B → ℂ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hpr : ∀ l, pr M (simpleRoot l) w = if l = i then 1 else 0 := fun l => by
    have h4 : gf (simpleRoot l) (ω i) = if l = i then 1 else 0 := hω i l
    rw [hw, pr_cv, h4]; split_ifs <;> simp
  have hin : ∀ s : ℝ, 0 < s → s ≤ t' → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 → y0 ω j k + (s : ℂ) • v + ζ • w ∈ Tb := fun s hs hst ζ hζ l => by
    have h1 := hT s hs hst
    rw [map_add, map_smul, hpr, smul_eq_mul]
    by_cases hl : l = i
    · subst hl
      have h2 : simpleRoot l ∉ PP cs j k := fun h => by
        have := ((mem_PP cs).1 h).2 l (mem_Ic.1 hi).1 (mem_Ic.1 hi).2
        rw [F16.Glue.simpleRoot_apply_self] at this; exact one_ne_zero this
      have h3 := re_low cs hω (hs' s hs hst) (ζ := (s : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]) (simple_PR cs l) h2
      have h4 : RFJOINM.ht j k (simpleRoot l) = 1 := by
        unfold RFJOINM.ht
        rw [Finset.sum_eq_single_of_mem l hi fun x _ hx => by simp [simpleRoot, Finsupp.single_apply, hx.symm]]
        exact F16.Glue.simpleRoot_apply_self l
      have h5 := (abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)).1
      rw [if_pos rfl, mul_one, Complex.add_re]
      rw [h4] at h3; linarith
    · rw [if_neg hl, mul_zero, add_zero]; exact h1 l
  have hbd : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 → y0 ω j k + (s : ℂ) • v + ζ • w ∈ Metric.closedBall (0 : B → ℂ) R := fun s h0 h1 ζ hζ => by
    rw [mem_closedBall_zero_iff]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
    have a1 := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
    have a2 := mul_le_mul_of_nonneg_right hζ (norm_nonneg w)
    have a3 := norm_nonneg w
    show _ ≤ ‖y0 ω j k‖ + ‖v‖ + ∑ i, ‖(cv (ω i) : B → ℂ)‖ + 1
    linarith
  have hcl : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 → y0 ω j k + ζ • w ∈ closure (Tb ∩ Metric.closedBall 0 R) := fun ζ hζ => by
    have hc : Continuous fun s : ℝ => y0 ω j k + (s : ℂ) • v + ζ • w := by fun_prop
    have h1 : Tendsto (fun s : ℝ => y0 ω j k + (s : ℂ) • v + ζ • w) (𝓝[>] 0) (𝓝 (y0 ω j k + ((0 : ℝ) : ℂ) • v + ζ • w)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Complex.ofReal_zero, zero_smul, add_zero] at h1
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT (lt_min ht' one_pos)] with s hs
    exact ⟨hin s hs.1 (hs.2.trans (min_le_left _ _)) ζ hζ, hbd s hs.1.le (hs.2.trans (min_le_right _ _)) ζ hζ⟩
  let f : ℂ → ℂ := fun ζ => p k (y0 ω j k + (t : ℂ) • v + ζ • w)
  have hln : ∀ ζ, HasDerivAt (fun ζ : ℂ => y0 ω j k + (t : ℂ) • v + ζ • w) w ζ := fun ζ => by
    have := ((hasDerivAt_id ζ).smul_const w).const_add (y0 ω j k + (t : ℂ) • v)
    simpa using this
  have hfd : ∀ ζ, ‖ζ‖ ≤ 1 / 4 → HasDerivAt f (fderiv ℂ (p k) (y0 ω j k + (t : ℂ) • v + ζ • w) w) ζ := fun ζ hζ =>
    (((E.bv k).1 _ (hin t ht htt' ζ hζ)).1.differentiableAt.hasFDerivAt).comp_hasDerivAt ζ (hln ζ)
  have h1 : DiffContOnCl ℂ f (Metric.ball 0 (1 / 4)) := by
    refine DifferentiableOn.diffContOnCl fun ζ hζ => ?_
    rw [closure_ball _ (by norm_num), mem_closedBall_zero_iff] at hζ
    exact (hfd ζ hζ).differentiableAt.differentiableWithinAt
  have h2 : ∀ ζ ∈ Metric.sphere (0 : ℂ) (1 / 4), ‖f ζ‖ ≤ L * ‖v‖ * t := fun ζ hζ => by
    have hζ' : ‖ζ‖ ≤ 1 / 4 := (mem_sphere_zero_iff_norm.1 hζ).le
    have h3 : p k (y0 ω j k + ζ • w) = 0 := by
      refine ODDREAL.p_wall cs hM hω E k _ (closure_mono Set.inter_subset_left (hcl ζ hζ')) ?_
      rw [map_add, map_smul, hpr, pr_y0 hω, ht_PP cs ((mem_PP cs).2 ⟨simple_PR cs k, fun l h1 h2 => ?_⟩), if_neg (mem_Ic.1 hi).2.symm]
      · simp
      · simp [simpleRoot, Finsupp.single_apply, h2.symm]
    have h4 := CLBOUND.lip_cl hL ((E.bv k).2.mono (closure_mono Set.inter_subset_left)) (subset_closure ⟨hin t ht htt' ζ hζ', hbd t ht.le ht1 ζ hζ'⟩) (hcl ζ hζ')
    rw [h3, dist_zero_right] at h4
    have h5 : dist (y0 ω j k + (t : ℂ) • v + ζ • w) (y0 ω j k + ζ • w) = t * ‖v‖ := by
      rw [dist_eq_norm, show y0 ω j k + (t : ℂ) • v + ζ • w - (y0 ω j k + ζ • w) = (t : ℂ) • v by abel, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [h5] at h4
    calc _ ≤ (L : ℝ) * (t * ‖v‖) := h4
      _ = _ := by ring
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4) h1 h2
  rw [(hfd 0 (by simp)).deriv, zero_smul, add_zero] at h3
  calc _ ≤ _ := h3
    _ = _ := by ring

/-- **THE BOND**: if `m_jk ≥ 3` then the half turn at the wall `H_j` moves `p_k` -/
theorem bond (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) (h3 : 3 ≤ M j k) {a : ℂ} (h : IsTurnm cs χ m 1 j (p k) (fun z => p k z + a * p j z)) : a ≠ 0 := by
  classical
  rintro rfl
  have hjk : j ≠ k := by rintro rfl; rw [M.diagonal] at h3; omega
  have hg0 : gf (simpleRoot j) (simpleRoot k) ≠ 0 := fun h0 => by
    have := (F73.RootApi.form_simpleRoot_eq_zero_iff (M := M) j k hjk).1 h0; omega
  have t1 : IsTurnm cs χ m 1 j (p k) (p k) := HREALM.turn_congr cs χ m h (fun z _ => rfl) fun z _ => by simp
  obtain ⟨a', -, h2, h4, -⟩ := HREALM.numbers cs hm hM hω E
  have t2 : IsTurnm cs χ m (-1) k (p k) (fun z => (-1) ^ (m + 1) * p k z) := HREALM.turn_congr cs χ m (h2 k k) (fun z _ => rfl) fun z _ => by
    have h5 : 1 + (starRingEnd ℂ) (a' k k) = (-1) ^ (m + 1) := by
      have := congrArg (starRingEnd ℂ) (h4 k)
      simpa using this
    rw [← h5]; ring
  obtain ⟨θ, v, P⟩ := Pl_ex cs hjk hg0
  obtain ⟨C, hC, t₀, ht₀, hg⟩ := grad_small cs hm hM hω E P hjk hg0 t1 t2
  obtain ⟨C', hC', t₁, ht₁, hτ⟩ := tau0 cs hM hω E P hjk
  let K : ℝ := ∑ i ∈ Ic j k, Kc cs m j k v (cv (ω i))
  have hKi : ∀ i, 0 ≤ Kc cs m j k v (cv (ω i)) := fun i => Kc_nn cs v _
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hKi i
  let t₃ : ℝ := min (min t₀ t₁) (1 / (2 * (K * C + 1)))
  have ht₃ : 0 < t₃ := lt_min (lt_min ht₀ ht₁) (by positivity)
  have hK3 : t₃ * (K * C) ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (min t₀ t₁) (1 / (2 * (K * C + 1))))
    nlinarith [mul_nonneg hK hC]
  have b0 : ∀ t, t ≤ t₃ → t ≤ t₀ := fun t h => h.trans ((min_le_left _ _).trans (min_le_left _ _))
  have b1 : ∀ t, t ≤ t₃ → t ≤ t₁ := fun t h => h.trans ((min_le_left _ _).trans (min_le_right _ _))
  let f : B → ℝ → ℂ := fun i t => fderiv ℂ (p k) (y0 ω j k + (t : ℂ) • v) (cv (ω i))
  let F : Ioc (0 : ℝ) t₃ → ℝ := fun t => ∑ i ∈ Ic j k, ‖f i t‖
  haveI : Nonempty (Ioc (0 : ℝ) t₃) := ⟨⟨t₃, ht₃, le_rfl⟩⟩
  have hF0 : ∀ t, 0 ≤ F t := fun t => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hF1 : ∀ t, F t ≤ ∑ i ∈ Ic j k, C' * t₃ := fun t => Finset.sum_le_sum fun i hi => (hτ t.1 t.2.1 (b1 _ t.2.2) i hi).trans (mul_le_mul_of_nonneg_left t.2.2 hC')
  have ew : ∀ i ∈ Ic j k, ∑ b ∈ PP cs j k, pr M b (cv (ω i)) • (cv b : B → ℂ) = (0 : ℂ) • (cv (ω i) : B → ℂ) := fun i hi => by
    rw [zero_smul]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [pr_cv, gf_om hω, ((mem_PP cs).1 hb).2 i (mem_Ic.1 hi).1 (mem_Ic.1 hi).2, Complex.ofReal_zero, zero_smul]
  have hstep : ∀ A, (∀ t, F t ≤ A) → ∀ t, F t ≤ A / 2 + 0 := fun A hA t => by
    have pA : 0 ≤ A := (hF0 t).trans (hA t)
    have h5 : ∀ i ∈ Ic j k, ‖f i t‖ ≤ Kc cs m j k v (cv (ω i)) * (C * A) * t := fun i hi => by
      have hd : ∀ s ∈ Ioc (0 : ℝ) t₃, HasDerivAt (f i) (fderiv ℂ (fun w => fderiv ℂ (p k) w (cv (ω i))) (y0 ω j k + (s : ℂ) • v) v) s ∧
          ‖fderiv ℂ (fun w => fderiv ℂ (p k) w (cv (ω i))) (y0 ω j k + (s : ℂ) • v) v‖ ≤ Kc cs m j k v (cv (ω i)) * (C * A) := fun s hs => by
        obtain ⟨g1, g2, g3⟩ := hg s hs.1 (b0 s hs.2)
        have hl : HasDerivAt (fun s : ℝ => y0 ω j k + (s : ℂ) • v) v s := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := s)).smul_const v).const_add (y0 ω j k)
          simpa using this
        have hco := ((dG cs ((E.bv k).1 _ g2) (cv (ω i))).restrictScalars ℝ).comp_hasDerivAt s hl
        refine ⟨hco, ?_⟩
        have hn : ‖(s : ℂ)‖ ≤ s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        have h6 := sys cs hω P hjk (ew i hi) g1 (by exact_mod_cast hs.1.ne') hn ((E.bv k).1 _ g2) (A := C * A)
          (fun b hb => (g3 b hb).trans (mul_le_mul_of_nonneg_left (hA ⟨s, hs⟩) hC)) 1
        simpa using h6
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨s, hs0, hst, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ t.1 ∧ C' * s ≤ ε := by
        refine ⟨min t.1 (ε / (C' + 1)), lt_min t.2.1 (by positivity), min_le_left _ _, ?_⟩
        have h7 := (le_div_iff₀ (by positivity)).1 (min_le_right t.1 (ε / (C' + 1)))
        have h8 : 0 < min t.1 (ε / (C' + 1)) := lt_min t.2.1 (by positivity)
        nlinarith
      have hsub : ∀ x ∈ Icc s t.1, x ∈ Ioc (0 : ℝ) t₃ := fun x hx => ⟨hs0.trans_le hx.1, hx.2.trans t.2.2⟩
      have h7 := norm_image_sub_le_of_norm_deriv_le_segment' (f := f i) (fun x hx => (hd x (hsub x hx)).1.hasDerivWithinAt) (fun x hx => (hd x (hsub x (Ico_subset_Icc_self hx))).2) t.1 ⟨hst, le_rfl⟩
      have h8 := (hτ s hs0 (b1 s (hst.trans t.2.2)) i hi).trans hsε
      have h9 := norm_sub_norm_le (f i t.1) (f i s)
      have h10 : 0 ≤ Kc cs m j k v (cv (ω i)) * (C * A) := mul_nonneg (hKi i) (mul_nonneg hC pA)
      have h11 : ‖f i s‖ ≤ ε := h8
      nlinarith
    have h6 : F t ≤ ∑ i ∈ Ic j k, Kc cs m j k v (cv (ω i)) * (C * A) * t := Finset.sum_le_sum h5
    rw [← Finset.sum_mul, ← Finset.sum_mul] at h6
    have h7 : K * (C * A) * t ≤ K * (C * A) * t₃ := mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg hK (mul_nonneg hC pA))
    have h8 : K * (C * A) * t₃ = t₃ * (K * C) * A := by ring
    have h9 := mul_le_mul_of_nonneg_right hK3 pA
    have h10 : F t ≤ K * (C * A) * t := h6
    linarith
  have hz := boot F hF1 hstep ⟨t₃, ht₃, le_rfl⟩
  obtain ⟨g1, g2, g3⟩ := hg t₃ ht₃ (b0 _ le_rfl)
  have hz' : ∑ i ∈ Ic j k, ‖fderiv ℂ (p k) (y0 ω j k + (t₃ : ℂ) • v) (cv (ω i))‖ ≤ 0 := by rw [mul_zero] at hz; exact hz
  have hd0 : fderiv ℂ (p k) (y0 ω j k + (t₃ : ℂ) • v) = 0 := by
    refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    show fderiv ℂ (p k) (y0 ω j k + (t₃ : ℂ) • v) (Pi.single i 1) = 0
    rw [← CLHREAL.cv_simple]
    refine norm_le_zero_iff.1 ((g3 _ (simple_PR cs i)).trans ?_)
    nlinarith
  have hN := (CLHREAL.noM_iff cs (U := Tb)).2 fun z hz b hb h => by have := CLHREAL.re_pos cs hb hz; rw [h] at this; simp at this
  have h5 := SOLM.sol_zero cs χ m ((E.bv k).1 _ g2) (fun u hu => ?_) hd0
  · have h6 : ∀ z ∈ Tb, p k z = 0 := fun z hz =>
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z hz => ((E.bv k).1 z hz).1) OBEDGE.convex_tube.isPreconnected g2 h5 hz
    exact one_ne_zero (E.ne cs hM hω (j := k) (c := 1) fun z hz => by rw [h6 z hz, mul_zero])
  · intro h0
    have h7 := CLHREAL.re_pos cs (b := u.1) (Finset.mem_filter.2 ⟨u.2, hu⟩) g2
    rw [h0] at h7; simp at h7

end Est

end RFJOINM

end
