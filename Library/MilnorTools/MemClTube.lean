/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ScalOfComm
public import Library.MilnorTools.OrthConvex
public import Library.MilnorTools.OneOfOpen
public import Library.MilnorTools.PlAddPi

@[expose] public section

/-!
# Rank two: the ratio of the two flat coordinates and its inverse on the slit plane

HAND PROOF. `W` is the dihedral group of order `2h` with `h ≥ 3`. `X`, `Y` are the two simple coordinates of a point, `p_b`, `p_w` is the edge basis of the solutions on the tube (`Re X > 0`, `Re Y > 0`), `θ = π/h`, `η = e^(iθ)`, `z_+ = X + ηY` and `z_- = X + η⁻¹Y`. The main result is `nmap_ex`: a continuous map `n` from the slit plane into the tube with `i p_w(n(u)) = u p_b(n(u))`.
1. The swap of the two coordinates keeps the solutions, and so does the rotation `R`, which fixes `z_+` and multiplies `z_-` by `η⁻²` (`sol_sg`, `sol_Rr`). A solution is homogeneous of degree `(h+2)/2` on the tube (`hom_tube`).
2. (`eigen`, `eigen_edges`) On the region `|z_-| < Re z_+` there is no mirror. The rotation has there two eigenfunctions, with the eigenvalues `1` and `η⁻²`. On the tube they are `p_b + iη p_w` and `p_b + iη⁻¹ p_w`.
3. (`disc_ex`) On the disc `z_+ = 1`, `z_- = x`, `|x| < 1`, they give two holomorphic functions `C₀`, `C₁` that are continuous on the closed disc. The rotation carries the arc of the angle `2θ` to all other arcs of the circle (`circ`), so the boundary values are known from the real points of the closed chamber (`xph`, `lim_arc`).
4. (`one_zero`) On the circle `Re(C₁(x)/x) > 0` (`re_pos_circ`). By the maximum principle for `e^(-C₁(x)/x)` this holds in the disc. So `C₁` is zero only at the centre.
5. (`one_Om`, `one_Omc`) The set of the pairs `(x, z)` with `q_w(x) = z q_b(x)` is closed, `x` is in a compact disc, and inside the disc the ratio is a local homeomorphism (`loc`). For `z` with `Re z > 0` or `Im z < 0` no solution is on the circle (`side`, `inside`). For `z = -η` the only solution is the centre by step 4. So there is exactly one solution for each such `z` (`sheet`). On the positive imaginary axis the solution is on the first arc, because `p_w/p_b` increases strictly along the chamber (`gr_mono`, `arc_ex`). The inverse is continuous (`xi_ex`).
6. (`Nn_tube`, `Nn_arc`) A continuous factor `e^(l(x))` carries the point of the disc to a point of the tube with `XY = 1/(4 sin² θ)`. The first arc goes to the open chamber.
7. (`nmap_ex`) For `Re u ≥ 0` or `Im u < 0` put `n(u)` equal to the point of step 6 at the solution of step 5. On the rest of the slit plane use the swap and `u ↦ -1/u`. The two definitions agree on the positive imaginary axis, because a point of the chamber is determined by `XY` and the ratio (`real_uniq`). The other clauses follow from the rotation.
8. The rest are small facts: a function without zeros on the slit plane has a continuous logarithm, which is unique from its value at one point (`log_ex`, `log_uniq`); the regular points are stable under scalars (`reg_smul`); a diagram with two nodes and a bond `≥ 3` is irreducible (`irr_two`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL

section Co

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-- the swap of the two simple roots on the real vectors -/
noncomputable def dl (w b : B) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) := Finsupp.domLCongr (Equiv.swap w b)

theorem dl_apply (v : B →₀ ℝ) (i : B) : dl w b v i = v (Equiv.swap w b i) := by
  simp [dl, Finsupp.domLCongr_apply]

theorem dl_simple (i : B) : dl w b (simpleRoot i) = simpleRoot (Equiv.swap w b i) := by
  simp [dl, simpleRoot]

theorem dl_dl (v : B →₀ ℝ) : dl w b (dl w b v) = v := by
  ext i; rw [dl_apply, dl_apply, Equiv.swap_apply_self]

variable (r : R2 χ w b)

include r

theorem M_swap (i j : B) : M (Equiv.swap w b i) (Equiv.swap w b j) = M i j := by
  rcases r.all i with rfl | rfl <;> rcases r.all j with rfl | rfl <;> simp [M.symmetric]

theorem gf_dl (u v : B →₀ ℝ) : gf (dl w b u) (dl w b v) = gf u v := by
  have h1 : ∀ i j, gf (dl w b (simpleRoot i)) (dl w b (simpleRoot j)) = gf (simpleRoot i) (simpleRoot j) := fun i j => by
    rw [dl_simple, dl_simple, F16.Glue.geometricForm_simpleRoot_simpleRoot, F16.Glue.geometricForm_simpleRoot_simpleRoot, M_swap r]
  have hv : ∀ v : B →₀ ℝ, v = ∑ i, v i • (simpleRoot i : B →₀ ℝ) := vec_sum
  conv_lhs => rw [hv u, hv v]
  conv_rhs => rw [hv u, hv v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h1]

theorem gf_dl' (u v : B →₀ ℝ) : gf u (dl w b v) = gf (dl w b u) v := by
  rw [← gf_dl r u, dl_dl]

theorem dl_root {v : B →₀ ℝ} (hv : v ∈ roots cs) : dl w b v ∈ roots cs := by
  obtain ⟨g, i, rfl⟩ := hv
  have h : ∀ g : W, ∃ g' : W, ∀ v, dl w b (σ g v) = σ g' (dl w b v) := fun g => by
    induction g using cs.simple_induction with
    | simple j =>
      refine ⟨cs.simple (Equiv.swap w b j), fun v => ?_⟩
      rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, dl_simple, ← gf_dl r (simpleRoot j) v, dl_simple]
    | one => exact ⟨1, fun v => by simp only [F16.Glue.geometricRepresentation_one_apply]⟩
    | mul g h h1 h2 =>
      obtain ⟨g', h1⟩ := h1; obtain ⟨h', h2⟩ := h2
      exact ⟨g' * h', fun v => by simp only [F16.Glue.geometricRepresentation_mul_apply, h1, h2]⟩
  obtain ⟨g', hg⟩ := h g
  exact ⟨g', Equiv.swap w b i, by rw [hg, dl_simple]⟩

theorem dl_PR {v : B →₀ ℝ} (hv : v ∈ CLHREAL.PR cs) : dl w b v ∈ CLHREAL.PR cs := by
  obtain ⟨h1, h2⟩ := (CLHREAL.mem_PR cs).1 hv
  exact (CLHREAL.mem_PR cs).2 ⟨dl_root r h1, fun i => by rw [dl_apply]; exact h2 _⟩

theorem sum_dl {X : Type} [AddCommMonoid X] (F : (B →₀ ℝ) → X) : ∑ v ∈ CLHREAL.PR cs, F (dl w b v) = ∑ v ∈ CLHREAL.PR cs, F v :=
  Finset.sum_nbij' (dl w b) (dl w b) (fun _ h => dl_PR r h) (fun _ h => dl_PR r h) (fun _ _ => dl_dl _) (fun _ _ => dl_dl _) fun _ _ => rfl

omit r in
/-- the swap `(X, Y) ↦ (Y, X)` on `V_ℂ` -/
noncomputable def sg (w b : B) : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Equiv.swap w b i)

omit r in
theorem sg_apply (z : B → ℂ) (i : B) : sg w b z i = z (Equiv.swap w b i) := rfl

omit r in
theorem sg_sg (z : B → ℂ) : sg w b (sg w b z) = z := by funext i; rw [sg_apply, sg_apply, Equiv.swap_apply_self]

omit r in
theorem sg_cv (v : B →₀ ℝ) : sg w b (cv v) = cv (dl w b v) := by funext i; rw [sg_apply]; show ((v _ : ℝ) : ℂ) = ((dl w b v i : ℝ) : ℂ); rw [dl_apply]

theorem pr_sg (u : B →₀ ℝ) (z : B → ℂ) : pr M u (sg w b z) = pr M (dl w b u) z := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  have : sg w b (ptt x y) = ptt (dl w b x) (dl w b y) := by rw [ptt, map_add, map_smul, sg_cv, sg_cv, ptt]
  rw [this, pr_ptt, pr_ptt, gf_dl' r, gf_dl' r]

/-- the swap keeps the solutions -/
theorem sol_sg {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSol cs χ f (sg w b z₀)) : IsSol cs χ (fun z => f (sg w b z)) z₀ := by
  rw [isSol_iff] at hf ⊢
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
    have h8 := sum_dl r (fun b' => pr M b' ξ * pr M b' η / pr M b' z * fderiv ℂ f (L z) (L (cv b')))
    rw [← h8]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hLd, pr_sg r, pr_sg r, pr_sg r, sg_cv, dl_dl]
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2]

omit r in
/-- `X z = (α_b, z)`, `b` the black node -/
noncomputable def Xc (M : CoxeterMatrix B) (b : B) : (B → ℂ) →L[ℂ] ℂ := pr M (simpleRoot b)

theorem X_sg (z : B → ℂ) : Xc M b (sg w b z) = Xc M w z := by unfold Xc; rw [pr_sg r, dl_simple, Equiv.swap_apply_right]

theorem Y_sg (z : B → ℂ) : Xc M w (sg w b z) = Xc M b z := by unfold Xc; rw [pr_sg r, dl_simple, Equiv.swap_apply_left]

theorem X_sw (z : B → ℂ) : Xc M b (wC cs (cs.simple w) z) = Xc M b z + (cc χ.order : ℂ) * Xc M w z := by
  unfold Xc
  rw [pr_sj, act_w_b r]
  have := CLSOL.pr_sub (M := M) (simpleRoot b) (simpleRoot w) (-cc χ.order) z
  rw [neg_smul, sub_neg_eq_add] at this
  rw [this]; push_cast; ring

theorem Y_sw (z : B → ℂ) : Xc M w (wC cs (cs.simple w) z) = -Xc M w z := by unfold Xc; exact pr_sj_self cs w z

omit r in
/-- the rotation `ρ = σ s_w`: `(X, Y) ↦ (-Y, X + cY)` -/
noncomputable def ro (cs : CoxeterSystem M W) (w b : B) : (B → ℂ) →L[ℂ] (B → ℂ) := (sg w b).comp (wC cs (cs.simple w))

theorem X_ro (z : B → ℂ) : Xc M b (ro cs w b z) = -Xc M w z := by
  show Xc M b (sg w b (wC cs (cs.simple w) z)) = _; rw [X_sg r, Y_sw r]

theorem Y_ro (z : B → ℂ) : Xc M w (ro cs w b z) = Xc M b z + (cc χ.order : ℂ) * Xc M w z := by
  show Xc M w (sg w b (wC cs (cs.simple w) z)) = _; rw [Y_sg r, X_sw r]

theorem sol_ro {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSol cs χ f (ro cs w b z₀)) : IsSol cs χ (fun z => f (ro cs w b z)) z₀ :=
  sol_act cs χ (cs.simple w) (f := fun z => f (sg w b z)) (sol_sg r hf)

theorem sum_B {X : Type} [AddCommMonoid X] (F : B → X) : ∑ i, F i = F b + F w := by
  have : (Finset.univ : Finset B) = {b, w} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact (r.all i).symm
  rw [this, Finset.sum_pair r.ne.symm]

/-- each linear form of a real vector is a real combination of `X` and `Y` -/
theorem pr_XY (u : B →₀ ℝ) (z : B → ℂ) : pr M u z = (u b : ℂ) * Xc M b z + (u w : ℂ) * Xc M w z := by
  rw [CLHREAL.pr_sum, sum_B r]; rfl

theorem ext_XY {z z' : B → ℂ} (h1 : Xc M b z = Xc M b z') (h2 : Xc M w z = Xc M w z') : z = z' := by
  rw [← sub_eq_zero]
  refine CLBOUND.bil_zero cs (ContinuousLinearMap.ext fun y => ?_)
  rw [CLBOUND.bil_symm]
  have h3 : ∀ u : B →₀ ℝ, LOC6Z.bil M (cv u) (z - z') = 0 := fun u => by
    rw [CLBOUND.bil_vec, pr_XY r, map_sub, map_sub, h1, h2]; ring
  obtain ⟨x, y, rfl⟩ := ptt_surj y
  have h4 : LOC6Z.bil M (ptt x y) = LOC6Z.bil M (cv x) + Complex.I • LOC6Z.bil M (cv y) := by
    have a := (CLBOUND.bilL M).map_add (cv x) (Complex.I • cv y)
    have b := (CLBOUND.bilL M).map_smul Complex.I (cv y)
    rw [b] at a; exact a
  rw [h4]
  show LOC6Z.bil M (cv x) (z - z') + Complex.I * LOC6Z.bil M (cv y) (z - z') = 0
  rw [h3, h3]; simp

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

omit r in
/-- the point with the coordinates `X = x`, `Y = y` -/
noncomputable def vec (w b : B) (ω : B → B →₀ ℝ) (x y : ℂ) : B → ℂ := x • cv (ω b) + y • cv (ω w)

include hω

theorem X_vec (x y : ℂ) : Xc M b (vec w b ω x y) = x := by
  unfold Xc vec
  rw [map_add, map_smul, map_smul, CLHREAL.pr_cv, CLHREAL.pr_cv, CLBOUND.wt_val hω, CLBOUND.wt_val hω, ite_eq_left rfl, ite_eq_right r.ne.symm]; simp

theorem Y_vec (x y : ℂ) : Xc M w (vec w b ω x y) = y := by
  unfold Xc vec
  rw [map_add, map_smul, map_smul, CLHREAL.pr_cv, CLHREAL.pr_cv, CLBOUND.wt_val hω, CLBOUND.wt_val hω, ite_eq_left rfl, ite_eq_right r.ne]; simp

theorem vec_eq (z : B → ℂ) : vec w b ω (Xc M b z) (Xc M w z) = z := ext_XY r (X_vec r hω _ _) (Y_vec r hω _ _)

theorem sg_vec (x y : ℂ) : sg w b (vec w b ω x y) = vec w b ω y x := ext_XY r (by rw [X_sg r, Y_vec r hω, X_vec r hω]) (by rw [Y_sg r, X_vec r hω, Y_vec r hω])

omit r hω in
theorem vec_smul (s x y : ℂ) : s • vec w b ω x y = vec w b ω (s * x) (s * y) := by unfold vec; rw [smul_add, smul_smul, smul_smul]

end Co

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- half of `h + 2`: the degree of the solutions -/
noncomputable def kap (χ : Bicolouring cs) : ℂ := ((χ.order : ℂ) + 2) / 2

theorem kap_ne : kap χ ≠ 0 := div_ne_zero (CLBOUND.hh2 cs χ) two_ne_zero

/-- homogeneity along a path of scalings -/
theorem hom_path {f : (B → ℂ) → ℂ} {z : B → ℂ} {s : ℂ} (h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSol cs χ f (Complex.exp ((τ : ℂ) * s) • z)) :
    f (Complex.exp s • z) = Complex.exp (kap χ * s) * f z := by
  have hd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => Complex.exp (-(kap χ * ((τ : ℂ) * s))) * f (Complex.exp ((τ : ℂ) * s) • z)) 0 τ := by
    intro t ht
    have hs := h t ht
    have a1 : HasDerivAt (fun t : ℝ => (t : ℂ) * s) s t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const s
    have a2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * s) • z) (s • Complex.exp ((t : ℂ) * s) • z) t := by
      have := a1.cexp.smul_const z
      rwa [mul_comm, ← smul_smul] at this
    have a4 : HasDerivAt (fun t : ℝ => f (Complex.exp ((t : ℂ) * s) • z)) (kap χ * s * f (Complex.exp ((t : ℂ) * s) • z)) t := by
      have b1 : HasFDerivAt (𝕜 := ℝ) f ((fderiv ℂ f (Complex.exp ((t : ℂ) * s) • z)).restrictScalars ℝ) (Complex.exp ((t : ℂ) * s) • z) := hs.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      have b2 : HasDerivAt (fun t : ℝ => f (Complex.exp ((t : ℂ) * s) • z)) _ t := b1.comp_hasDerivAt t a2
      convert b2 using 1
      show _ = fderiv ℂ f _ (s • _)
      rw [map_smul, hs.2.self_of_nhds.2, smul_eq_mul, kap]; ring
    have a5 := (a1.const_mul (kap χ)).neg.cexp
    have a6 := a5.mul a4
    convert a6 using 1
    ring
  have h1 := constant_of_has_deriv_right_zero (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt) (fun τ hτ => (hd τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt) 1 (Set.right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, mul_zero, neg_zero, Complex.exp_zero, one_smul] at h1
  rw [← h1, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem re_exp (s x : ℂ) : (Complex.exp s * x).re = Real.exp s.re * (‖x‖ * Real.cos (s.im + Complex.arg x)) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I x]
  rw [show Complex.exp s * ((‖x‖ : ℂ) * Complex.exp (Complex.arg x * Complex.I)) = ((‖x‖ : ℝ) : ℂ) * Complex.exp (s + Complex.arg x * Complex.I) by rw [Complex.exp_add]; ring, Complex.re_ofReal_mul, Complex.exp_re]
  simp
  ring

/-- a sector of angle less than `π` around the right half-plane is star shaped -/
theorem re_star {s x : ℂ} (h0 : 0 < x.re) (h1 : 0 < (Complex.exp s * x).re) (hs : |s.im| < Real.pi) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 0 < (Complex.exp ((τ : ℂ) * s) * x).re := by
  rw [re_exp] at h1 ⊢
  have hx : 0 < ‖x‖ := norm_pos_iff.2 fun h => by rw [h] at h0; simp at h0
  have ha := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h0)
  rw [abs_lt] at ha hs
  have hc : 0 < Real.cos (s.im + Complex.arg x) := by
    have := pos_of_mul_pos_right h1 (Real.exp_pos _).le
    exact pos_of_mul_pos_right this hx.le
  have hb : -(Real.pi / 2) < s.im + Complex.arg x ∧ s.im + Complex.arg x < Real.pi / 2 := by
    constructor
    · by_contra hc'
      push Not at hc'
      have : Real.cos (s.im + Complex.arg x) ≤ 0 := by
        rw [← Real.cos_neg]; exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      linarith
    · by_contra hc'
      push Not at hc'
      have : Real.cos (s.im + Complex.arg x) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      linarith
  refine mul_pos (Real.exp_pos _) (mul_pos hx (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩))
  · simp only [Complex.im_ofReal_mul]
    nlinarith [hτ.1, hτ.2, mul_nonneg hτ.1 (by linarith [hb.1] : (0 : ℝ) ≤ s.im + Complex.arg x + Real.pi / 2), mul_nonneg (by linarith [hτ.2] : (0 : ℝ) ≤ 1 - τ) (by linarith [ha.1] : (0 : ℝ) ≤ Complex.arg x + Real.pi / 2)]
  · simp only [Complex.im_ofReal_mul]
    nlinarith [hτ.1, hτ.2, mul_nonneg hτ.1 (by linarith [hb.2] : (0 : ℝ) ≤ Real.pi / 2 - (s.im + Complex.arg x)), mul_nonneg (by linarith [hτ.2] : (0 : ℝ) ≤ 1 - τ) (by linarith [ha.2] : (0 : ℝ) ≤ Real.pi / 2 - Complex.arg x)]

/-- **HOM on the tube** -/
theorem hom_tube {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ tube M, IsSol cs χ f z) {z : B → ℂ} {s : ℂ} (hz : z ∈ tube M) (hz' : Complex.exp s • z ∈ tube M) (hs : |s.im| < Real.pi) :
    f (Complex.exp s • z) = Complex.exp (kap χ * s) * f z := by
  refine hom_path fun τ hτ => hf _ fun j => ?_
  have h1 := hz' j
  rw [map_smul, smul_eq_mul] at h1 ⊢
  exact re_star (hz j) h1 hs hτ

end Gen

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

variable (r : R2 χ w b)

include r

theorem mem_tube {z : B → ℂ} : z ∈ tube M ↔ 0 < (Xc M b z).re ∧ 0 < (Xc M w z).re :=
  ⟨fun h => ⟨h b, h w⟩, fun h j => by rcases r.all j with rfl | rfl; exacts [h.2, h.1]⟩

theorem mem_cl_tube {z : B → ℂ} : z ∈ closure (tube M) ↔ 0 ≤ (Xc M b z).re ∧ 0 ≤ (Xc M w z).re := by
  rw [closure_tube cs χ r.irr]
  exact ⟨fun h => ⟨h b, h w⟩, fun h j => by rcases r.all j with rfl | rfl; exacts [h.2, h.1]⟩

theorem sg_tube {z : B → ℂ} : sg w b z ∈ tube M ↔ z ∈ tube M := by rw [mem_tube r, mem_tube r, X_sg r, Y_sg r, and_comm]

theorem sg_cl {z : B → ℂ} : sg w b z ∈ closure (tube M) ↔ z ∈ closure (tube M) := by rw [mem_cl_tube r, mem_cl_tube r, X_sg r, Y_sg r, and_comm]

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include hω hp

omit r hω hp in
theorem vec10 : vec w b ω 1 0 = cv (ω b) := by unfold vec; simp

omit r hω hp in
theorem vec01 : vec w b ω 0 1 = cv (ω w) := by unfold vec; simp

/-- each solution on the tube in the edge basis -/
theorem expand2 {F : (B → ℂ) → ℂ} (hF : BV cs χ (tube M) F) {z : B → ℂ} (hz : z ∈ closure (tube M)) :
    F z = F (vec w b ω 1 0) * p b z + F (vec w b ω 0 1) * p w z := by
  rw [CLBOUND.expand cs χ r.irr hω hp.1 hp.2 hF z hz, sum_B r, vec10, vec01]

/-- `p_w ∘ σ = p_b` -/
theorem p_sg {z : B → ℂ} (hz : z ∈ closure (tube M)) : p w (sg w b z) = p b z := by
  have h1 : BV cs χ (tube M) fun z => p w (sg w b z) :=
    ⟨fun z hz => sol_sg r ((hp.1 w).1 _ ((sg_tube r).2 hz)), (hp.1 w).2.comp (sg w b).continuous.continuousOn fun z hz => (sg_cl r).2 hz⟩
  rw [expand2 r hω hp h1 hz, sg_vec r hω, sg_vec r hω, vec01, vec10, hp.2, hp.2, ite_eq_left rfl, ite_eq_right r.ne.symm]; ring

theorem p_sg' {z : B → ℂ} (hz : z ∈ closure (tube M)) : p b (sg w b z) = p w z := by
  rw [← p_sg r hω hp ((sg_cl r).2 hz), sg_sg]

omit hp in
theorem vec_cl {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {t : ℝ} (ht : |t| ≤ Real.pi / 2) : Complex.exp ((t : ℂ) * Complex.I) • vec w b ω x y ∈ closure (tube M) := by
  have hc : 0 ≤ Real.cos t := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (neg_le_of_abs_le ht) (le_of_abs_le ht)
  rw [vec_smul, mem_cl_tube r, X_vec r hω, Y_vec r hω, Complex.re_mul_ofReal, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  exact ⟨mul_nonneg hc hx, mul_nonneg hc hy⟩

omit hp in
theorem vec_op {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {t : ℝ} (ht : |t| < Real.pi / 2) : Complex.exp ((t : ℂ) * Complex.I) • vec w b ω x y ∈ tube M := by
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo (abs_lt.1 ht)
  rw [vec_smul, mem_tube r, X_vec r hω, Y_vec r hω, Complex.re_mul_ofReal, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  exact ⟨mul_pos hc hx, mul_pos hc hy⟩

omit hp in
/-- homogeneity at the points of the closed chamber, turned by less than a right angle -/
theorem hom_real {F : (B → ℂ) → ℂ} (hF : BV cs χ (tube M) F) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {t : ℝ} (ht : |t| < Real.pi / 2) :
    F (Complex.exp ((t : ℂ) * Complex.I) • vec w b ω x y) = Complex.exp (kap χ * ((t : ℂ) * Complex.I)) * F (vec w b ω x y) := by
  have hc : ∀ t : ℝ, |t| < Real.pi / 2 → Tendsto (fun ε : ℝ => F (Complex.exp ((t : ℂ) * Complex.I) • vec w b ω ((x + ε : ℝ) : ℂ) ((y + ε : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (F (Complex.exp ((t : ℂ) * Complex.I) • vec w b ω x y))) := fun t ht => by
    have h1 : Continuous fun ε : ℝ => Complex.exp ((t : ℂ) * Complex.I) • vec w b ω ((x + ε : ℝ) : ℂ) ((y + ε : ℝ) : ℂ) := by unfold vec; fun_prop
    have h2 := h1.tendsto 0
    simp only [add_zero] at h2
    refine (hF.2 _ (vec_cl r hω hx hy ht.le)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact vec_cl r hω (add_nonneg hx (le_of_lt hε)) (add_nonneg hy (le_of_lt hε)) ht.le
  have h0 : |(0 : ℝ)| < Real.pi / 2 := by rw [abs_zero]; positivity
  have h3 := (hc 0 h0).const_mul (Complex.exp (kap χ * ((t : ℂ) * Complex.I)))
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h3
  refine tendsto_nhds_unique (hc t ht) (h3.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h4 : ∀ {t : ℝ}, |t| < Real.pi / 2 → Complex.exp ((t : ℂ) * Complex.I) • vec w b ω ((x + ε : ℝ) : ℂ) ((y + ε : ℝ) : ℂ) ∈ tube M := fun ht => vec_op r hω (add_pos_of_nonneg_of_pos hx hε) (add_pos_of_nonneg_of_pos hy hε) ht
  have h5 := h4 h0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h5
  refine (hom_tube hF.1 h5 (h4 ht) ?_).symm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  linarith [Real.pi_pos]

end Two

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

section Num

/-- `θ = π/m` -/
noncomputable def th (m : ℕ) : ℝ := Real.pi / m

theorem eta_eq (m : ℕ) : eta m = Complex.exp ((th m : ℂ) * Complex.I) := rfl

theorem etai_eq (m : ℕ) : (eta m)⁻¹ = Complex.exp (((-th m : ℝ) : ℂ) * Complex.I) := by rw [eta_eq, ← Complex.exp_neg]; push_cast; rw [neg_mul]

theorem eta_re (m : ℕ) : (eta m).re = Real.cos (th m) := by rw [eta_eq, Complex.exp_ofReal_mul_I_re]

theorem eta_imm (m : ℕ) : (eta m).im = Real.sin (th m) := by rw [eta_eq, Complex.exp_ofReal_mul_I_im]

theorem etai_re (m : ℕ) : ((eta m)⁻¹).re = Real.cos (th m) := by rw [etai_eq, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem etai_im (m : ℕ) : ((eta m)⁻¹).im = -Real.sin (th m) := by rw [etai_eq, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

theorem eta_conj (m : ℕ) : (starRingEnd ℂ) (eta m) = (eta m)⁻¹ := by
  apply Complex.ext
  · rw [Complex.conj_re, eta_re, etai_re]
  · rw [Complex.conj_im, eta_imm, etai_im]

theorem eta_norm (m : ℕ) : ‖eta m‖ = 1 := by rw [eta_eq, Complex.norm_exp_ofReal_mul_I]

variable {m : ℕ} (hm : 3 ≤ m)

include hm

theorem th_pos : 0 < th m := div_pos Real.pi_pos (by exact_mod_cast (by omega : 0 < m))

theorem th_le : th m ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hm)

theorem th_lt : th m < Real.pi / 2 := lt_of_le_of_lt (th_le hm) (by linarith [Real.pi_pos])

theorem sin_pos : 0 < Real.sin (th m) := Real.sin_pos_of_pos_of_lt_pi (th_pos hm) (by linarith [th_lt hm, Real.pi_pos])

theorem cos_pos : 0 < Real.cos (th m) := Real.cos_pos_of_mem_Ioo ⟨by linarith [th_pos hm, Real.pi_pos], th_lt hm⟩

theorem th_mul : (m : ℝ) * th m = Real.pi := mul_div_cancel₀ _ (by exact_mod_cast (by omega : m ≠ 0))

omit hm in
/-- `η - η⁻¹ = 2 i sin θ` -/
noncomputable def dd (m : ℕ) : ℂ := eta m - (eta m)⁻¹

omit hm in
theorem dd_eq (m : ℕ) : dd m = ((2 * Real.sin (th m) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [dd, Complex.sub_re, eta_re, etai_re]; simp
  · rw [dd, Complex.sub_im, eta_imm, etai_im, Complex.im_ofReal_mul, Complex.I_im]; ring

theorem dd_ne : dd m ≠ 0 := by
  rw [dd_eq]; exact mul_ne_zero (by exact_mod_cast (mul_pos two_pos (sin_pos hm)).ne') Complex.I_ne_zero

omit hm in
theorem div_dd (v : ℂ) : v / dd m = -(Complex.I * v) / ((2 * Real.sin (th m) : ℝ) : ℂ) := by
  rw [dd_eq, div_mul_eq_div_div_swap, Complex.div_I]; ring

omit hm in
theorem re_dd (v : ℂ) : (v / dd m).re = v.im / (2 * Real.sin (th m)) := by
  rw [div_dd, Complex.div_ofReal_re]; simp

omit hm in
theorem im_dd (v : ℂ) : (v / dd m).im = -v.re / (2 * Real.sin (th m)) := by
  rw [div_dd, Complex.div_ofReal_im]; simp

end Num

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "δ" => dd (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

/-- `z_+ = X + η Y` -/
noncomputable def zpL (χ : Bicolouring cs) (w b : B) : (B → ℂ) →L[ℂ] ℂ := Xc M b + eta χ.order • Xc M w

/-- `z_- = X + η⁻¹ Y` -/
noncomputable def zmL (χ : Bicolouring cs) (w b : B) : (B → ℂ) →L[ℂ] ℂ := Xc M b + (eta χ.order)⁻¹ • Xc M w

theorem zp_app (z : B → ℂ) : zpL χ w b z = Xc M b z + η * Xc M w z := rfl

theorem zm_app (z : B → ℂ) : zmL χ w b z = Xc M b z + η⁻¹ * Xc M w z := rfl

/-- the point with `z_+ = P`, `z_- = Q` -/
noncomputable def pq (χ : Bicolouring cs) (w b : B) (ω : B → B →₀ ℝ) (P Q : ℂ) : B → ℂ :=
  vec w b ω ((eta χ.order * Q - (eta χ.order)⁻¹ * P) / dd χ.order) ((P - Q) / dd χ.order)

/-- the point `[x]` of the disc: `z_+ = 1`, `z_- = x` -/
noncomputable def br (χ : Bicolouring cs) (w b : B) (ω : B → B →₀ ℝ) (x : ℂ) : B → ℂ := pq χ w b ω 1 x

/-- the region `|z_-| < Re z_+` -/
def Ud (χ : Bicolouring cs) (w b : B) : Set (B → ℂ) := {z | ‖zmL χ w b z‖ < (zpL χ w b z).re}

theorem Ud_open : IsOpen (Ud χ w b) := isOpen_lt (zmL χ w b).continuous.norm (Complex.continuous_re.comp (zpL χ w b).continuous)

theorem Ud_convex : Convex ℝ (Ud χ w b) := by
  intro x hx y hy s t hs ht hst
  simp only [Ud, Set.mem_ofPred_eq] at hx hy ⊢
  have h1 : ∀ L : (B → ℂ) →L[ℂ] ℂ, L (s • x + t • y) = (s : ℂ) * L x + (t : ℂ) * L y := fun L => by
    rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul]; rfl
  rw [h1, h1, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h2 : ‖(s : ℂ) * zmL χ w b x + (t : ℂ) * zmL χ w b y‖ ≤ s * ‖zmL χ w b x‖ + t * ‖zmL χ w b y‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  refine lt_of_le_of_lt h2 ?_
  rcases hs.eq_or_lt with h | h
  · subst h; rw [zero_add] at hst; subst hst; simpa using hy
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left hy.le ht)

variable (r : R2 χ w b)

include r

theorem hm3 : 3 ≤ χ.order := order_ge r

theorem Ud_noM : CLSOL.NoMirror cs (Ud χ w b) := by
  refine (noM_iff cs).2 fun z hz u hu h0 => ?_
  have hu0 := ne_PR cs hu
  rw [pr_XY r] at h0
  have hs := sin_pos (hm3 r)
  have h1 : ((u w : ℂ) - η⁻¹ * (u b : ℂ)) * zpL χ w b z = ((u w : ℂ) - η * (u b : ℂ)) * zmL χ w b z := by
    have h2 : ((u w : ℂ) - η⁻¹ * (u b : ℂ)) * zpL χ w b z - ((u w : ℂ) - η * (u b : ℂ)) * zmL χ w b z = (η - η⁻¹) * ((u b : ℂ) * Xc M b z + (u w : ℂ) * Xc M w z) := by
      rw [zp_app, zm_app]
      have := mul_inv_cancel₀ (eta_ne χ.order)
      linear_combination (0 : ℂ) * this
    rw [h0, mul_zero, sub_eq_zero] at h2
    exact h2
  have h3 : ‖(u w : ℂ) - η⁻¹ * (u b : ℂ)‖ = ‖(u w : ℂ) - η * (u b : ℂ)‖ := by
    rw [← Complex.norm_conj ((u w : ℂ) - η * (u b : ℂ))]
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, eta_conj]
  have h4 : (u w : ℂ) - η * (u b : ℂ) ≠ 0 := fun h => by
    have h5 := congrArg Complex.im h
    have h6 := congrArg Complex.re h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add, zero_sub, Complex.zero_im, eta_imm, eta_re, Complex.sub_re, Complex.mul_re, sub_zero, Complex.zero_re] at h5 h6
    have h7 : u b = 0 := by
      have : Real.sin ϑ * u b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hs.ne'
    rw [h7, mul_zero, sub_zero] at h6
    exact hu0 (Finsupp.ext fun i => by rcases r.all i with rfl | rfl; exacts [h6, h7])
  have h5 := congrArg norm h1
  rw [norm_mul, norm_mul, h3] at h5
  have h6 := mul_left_cancel₀ (norm_ne_zero_iff.2 h4) h5
  have h7 := lt_of_lt_of_le hz (Complex.re_le_norm _)
  rw [h6] at h7
  exact lt_irrefl _ h7

theorem ext_pm {z z' : B → ℂ} (h1 : zpL χ w b z = zpL χ w b z') (h2 : zmL χ w b z = zmL χ w b z') : z = z' := by
  have hd := dd_ne (hm3 r)
  rw [zp_app, zp_app] at h1
  rw [zm_app, zm_app] at h2
  have h3 : Xc M w z = Xc M w z' := mul_left_cancel₀ hd (by unfold dd; linear_combination h1 - h2)
  exact ext_XY r (by rw [h3] at h1; exact add_right_cancel h1) h3

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

include hω

theorem zp_pq (P Q : ℂ) : zpL χ w b (pq χ w b ω P Q) = P := by
  have hd := dd_ne (hm3 r)
  rw [zp_app, pq, X_vec r hω, Y_vec r hω]
  rw [← mul_div_assoc, ← add_div, div_eq_iff hd]
  unfold dd
  ring

theorem zm_pq (P Q : ℂ) : zmL χ w b (pq χ w b ω P Q) = Q := by
  have hd := dd_ne (hm3 r)
  rw [zm_app, pq, X_vec r hω, Y_vec r hω]
  rw [← mul_div_assoc, ← add_div, div_eq_iff hd]
  unfold dd
  ring

theorem br_mem {x : ℂ} (hx : ‖x‖ < 1) : br χ w b ω x ∈ Ud χ w b := by
  show ‖zmL χ w b _‖ < (zpL χ w b _).re
  rw [br, zp_pq r hω, zm_pq r hω]; simpa using hx

omit r hω in
theorem br_aff (x : ℂ) : br χ w b ω x = pq χ w b ω 1 0 + x • pq χ w b ω 0 1 := by
  unfold br pq vec
  simp only [mul_one, mul_zero, zero_sub, sub_zero, smul_add, smul_smul]
  module

omit r hω in
theorem br_cont : Continuous (br χ w b ω) := by
  have : br χ w b ω = fun x => pq χ w b ω 1 0 + x • pq χ w b ω 0 1 := funext br_aff
  rw [this]; fun_prop

theorem br_one : br χ w b ω 1 = vec w b ω 1 0 := by
  have hd := dd_ne (hm3 r)
  unfold br pq
  rw [mul_one, mul_one, sub_self, zero_div]
  congr 1
  exact div_self hd

theorem X_br (x : ℂ) : Xc M b (br χ w b ω x) = (η * x - η⁻¹) / δ := by rw [br, pq, X_vec r hω, mul_one]

theorem Y_br (x : ℂ) : Xc M w (br χ w b ω x) = (1 - x) / δ := by rw [br, pq, Y_vec r hω]

theorem br_tube {x : ℂ} : br χ w b ω x ∈ tube M ↔ -Real.sin ϑ < (η * x).im ∧ x.im < 0 := by
  have hs := sin_pos (hm3 r)
  rw [mem_tube r, X_br r hω, Y_br r hω, re_dd, re_dd, Complex.sub_im, Complex.sub_im, etai_im]
  rw [div_pos_iff_of_pos_right (by linarith), div_pos_iff_of_pos_right (by linarith)]
  simp only [Complex.one_im, zero_sub, Left.neg_pos_iff, sub_neg_eq_add]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

omit r hω in
/-- `R = η⁻¹ ρ` fixes `z_+` and multiplies `z_-` by `η⁻²` -/
noncomputable def Rr (χ : Bicolouring cs) (w b : B) : (B → ℂ) →L[ℂ] (B → ℂ) := (eta χ.order)⁻¹ • ro cs w b

omit r hω in
theorem Rr_app (z : B → ℂ) : Rr χ w b z = η⁻¹ • ro cs w b z := rfl

omit hω in
theorem zp_ro (z : B → ℂ) : zpL χ w b (ro cs w b z) = η * zpL χ w b z := by
  rw [zp_app, zp_app, X_ro r, Y_ro r, eta_cc]
  have := mul_inv_cancel₀ (eta_ne χ.order)
  linear_combination Xc M w z * this

omit hω in
theorem zm_ro (z : B → ℂ) : zmL χ w b (ro cs w b z) = η⁻¹ * zmL χ w b z := by
  rw [zm_app, zm_app, X_ro r, Y_ro r, eta_cc]
  have := mul_inv_cancel₀ (eta_ne χ.order)
  linear_combination Xc M w z * this

omit hω in
theorem zp_Rr (z : B → ℂ) : zpL χ w b (Rr χ w b z) = zpL χ w b z := by
  rw [Rr_app, map_smul, zp_ro r, smul_eq_mul, inv_mul_cancel_left₀ (eta_ne _)]

omit hω in
theorem zm_Rr (z : B → ℂ) : zmL χ w b (Rr χ w b z) = η⁻¹ ^ 2 * zmL χ w b z := by
  rw [Rr_app, map_smul, zm_ro r, smul_eq_mul]; ring

theorem Rr_br (x : ℂ) : Rr χ w b (br χ w b ω x) = br χ w b ω (η⁻¹ ^ 2 * x) :=
  ext_pm r (by rw [zp_Rr r, br, br, zp_pq r hω, zp_pq r hω]) (by rw [zm_Rr r, br, br, zm_pq r hω, zm_pq r hω])

omit hω in
theorem Rr_Ud {z : B → ℂ} (hz : z ∈ Ud χ w b) : Rr χ w b z ∈ Ud χ w b := by
  show ‖_‖ < _
  rw [zp_Rr r, zm_Rr r, norm_mul, norm_pow, norm_inv, eta_norm, inv_one, one_pow, one_mul]; exact hz

omit hω in
theorem sol_Rr {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSol cs χ f (Rr χ w b z₀)) : IsSol cs χ (fun z => f (Rr χ w b z)) z₀ :=
  sol_ro r (f := fun z => f (η⁻¹ • z)) (REDUCE.sol_scale η⁻¹ hf)

/-- **the two eigenfunctions of the rotation** -/
theorem eigen : ∃ f₀ f₁ : (B → ℂ) → ℂ, (∀ z ∈ Ud χ w b, IsSol cs χ f₀ z) ∧ (∀ z ∈ Ud χ w b, IsSol cs χ f₁ z) ∧
    fderiv ℂ f₀ (br χ w b ω 0) = zpL χ w b ∧ fderiv ℂ f₁ (br χ w b ω 0) = zmL χ w b ∧
    (∀ z ∈ Ud χ w b, f₀ (Rr χ w b z) = f₀ z) ∧ (∀ z ∈ Ud χ w b, f₁ (Rr χ w b z) = η⁻¹ ^ 2 * f₁ z) ∧ f₁ (br χ w b ω 0) = 0 := by
  have h0 : br χ w b ω 0 ∈ Ud χ w b := br_mem r hω (by simp)
  obtain ⟨f₀, h1, h2⟩ := CLSOL.exist_sol cs χ r.irr Ud_open Ud_convex (Ud_noM r) h0 (zpL χ w b)
  obtain ⟨f₁, h3, h4⟩ := CLSOL.exist_sol cs χ r.irr Ud_open Ud_convex (Ud_noM r) h0 (zmL χ w b)
  have hfix : Rr χ w b (br χ w b ω 0) = br χ w b ω 0 := by rw [Rr_br r hω, mul_zero]
  have hD : ∀ f : (B → ℂ) → ℂ, (∀ z ∈ Ud χ w b, IsSol cs χ f z) → fderiv ℂ (fun z => f (Rr χ w b z)) (br χ w b ω 0) = (fderiv ℂ f (br χ w b ω 0)).comp (Rr χ w b) := fun f hf => by
    have h5 : HasFDerivAt f (fderiv ℂ f (br χ w b ω 0)) (Rr χ w b (br χ w b ω 0)) := by rw [hfix]; exact (hf _ h0).1.differentiableAt.hasFDerivAt
    exact (h5.comp _ (Rr χ w b).hasFDerivAt).fderiv
  refine ⟨f₀, f₁, h1, h3, h2, h4, ?_, ?_, ?_⟩
  · refine CLSOL.sol_uniq cs χ Ud_convex (Ud_noM r) h0 (fun z hz => sol_Rr r (h1 _ (Rr_Ud r hz))) h1 ?_
    rw [hD f₀ h1, h2]; ext1 z; exact zp_Rr r z
  · have h5 : ∀ z ∈ Ud χ w b, IsSol cs χ (fun z => η⁻¹ ^ 2 * f₁ z + 0 * 0) z := fun z hz => (CLSOL.isSol_lin cs χ (h3 z hz) (CLSOL.isSol_zero cs χ z) (η⁻¹ ^ 2) 0).1
    have h6 := CLSOL.sol_uniq cs χ Ud_convex (Ud_noM r) h0 (fun z hz => sol_Rr r (h3 _ (Rr_Ud r hz))) h5 (by
      rw [hD f₁ h3, h4]
      have h7 : HasFDerivAt (fun z => η⁻¹ ^ 2 * f₁ z + 0 * 0) (η⁻¹ ^ 2 • zmL χ w b) (br χ w b ω 0) := by
        have := (h4 ▸ (h3 _ h0).1.differentiableAt.hasFDerivAt).const_mul (η⁻¹ ^ 2)
        simpa using this
      rw [h7.fderiv]; ext1 z; exact zm_Rr r z)
    intro z hz
    have := h6 hz
    simpa using this
  · have h5 := (h3 _ h0).2.self_of_nhds.2
    rw [h4, br, zm_pq r hω] at h5
    exact ((mul_eq_zero.1 h5.symm).resolve_left (kap_ne (χ := χ)))

end Two

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "δ" => dd (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

local notation "𝔻" => Metric.ball (0 : ℂ) 1

/-- `e^(κ i θ) = i η` -/
theorem kap_th (hm : 3 ≤ χ.order) : Complex.exp (kap χ * ((ϑ : ℂ) * Complex.I)) = Complex.I * η := by
  have h : kap χ * ((ϑ : ℂ) * Complex.I) = Real.pi / 2 * Complex.I + (ϑ : ℂ) * Complex.I := by
    have h1 : ((χ.order : ℂ)) * (ϑ : ℂ) = (Real.pi : ℂ) := by exact_mod_cast th_mul hm
    unfold kap
    linear_combination (Complex.I / 2) * h1
  rw [h, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← eta_eq]

theorem ball_ne {x : ℂ} (hx : ‖x‖ ≤ 1) : (𝓝[𝔻] x).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [closure_ball (0 : ℂ) one_ne_zero]; simpa using hx

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

include r hω

/-- near `x = 1` the points `[x]` of the disc are in the region `D_w^-` -/
theorem br_Dj : ∀ᶠ x in 𝓝[𝔻] (1 : ℂ), br χ w b ω x ∈ CLBOUND.Dj cs (-1) w := by
  have hs := sin_pos (hm3 r)
  have h1 : ∀ u : Lbl cs, ∀ᶠ x in 𝓝 (1 : ℂ), IsNonneg u.1 → u.1 ≠ simpleRoot w → 0 < (pr M u.1 (br χ w b ω x)).re := fun u => by
    by_cases hu : IsNonneg u.1 ∧ u.1 ≠ simpleRoot w
    · have hP : u.1 ∈ CLHREAL.PR cs := (CLHREAL.mem_PR cs).2 (CLBOUND.lbl_PR cs hu.1)
      obtain ⟨i, hi, hi0⟩ := CLHREAL.ex_coord cs hP hu.2
      have hib : i = b := (r.all i).resolve_left hi
      subst hib
      have h2 : Continuous fun x => (pr M u.1 (br χ w i ω x)).re := Complex.continuous_re.comp ((pr M u.1).continuous.comp br_cont)
      have h3 : 0 < (pr M u.1 (br χ w i ω 1)).re := by
        rw [br_one r hω, pr_XY r, X_vec r hω, Y_vec r hω]; simpa using hi0
      filter_upwards [h2.continuousAt.eventually (lt_mem_nhds h3)] with x hx _ _ using hx
    · exact Eventually.of_forall fun x a b => absurd ⟨a, b⟩ hu
  filter_upwards [(Filter.eventually_all.2 h1).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx1
  refine ⟨hx, ?_⟩
  have h4 : pr M (simpleRoot w) (br χ w b ω x) = (1 - x) / δ := Y_br r hω x
  rw [h4, im_dd, Complex.sub_re, Complex.one_re]
  have h5 : x.re < 1 := lt_of_le_of_lt (Complex.re_le_norm x) (by simpa using hx1)
  have : 0 < (1 - x.re) / (2 * Real.sin ϑ) := div_pos (by linarith) (by linarith)
  rw [neg_div]; linarith

/-- a solution on the region of the disc has a limit at `x = 1` -/
theorem lim_one {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ Ud χ w b, IsSol cs χ f z) : ∃ A, Tendsto (fun x => f (br χ w b ω x)) (𝓝[𝔻] 1) (𝓝 A) := by
  have := ball_ne (x := 1) (by simp)
  have hU : ∀ᶠ x in 𝓝[𝔻] (1 : ℂ), br χ w b ω x ∈ Ud χ w b := by
    filter_upwards [self_mem_nhdsWithin] with x hx using br_mem r hω (by simpa using hx)
  have hG := CLBOUND.good_Dj cs χ r.irr w (s := -1) (Or.inr rfl)
  obtain ⟨x₀, h1, h2⟩ := ((br_Dj r hω).and hU).exists
  obtain ⟨F, h3, h4⟩ := CLHREAL.sol_ext cs χ r.irr hG.1 hG.2.1 hG.2.2.1 Ud_open Ud_convex h1 h2 hf
  obtain ⟨H, h5, h6⟩ := CLBOUND.BV.ex cs χ hG h3
  have h7 : Tendsto (br χ w b ω) (𝓝[𝔻] 1) (𝓝 (br χ w b ω 1)) := (br_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have h8 : br χ w b ω 1 ∈ closure (CLBOUND.Dj cs (-1) w) := mem_closure_of_tendsto h7 (br_Dj r hω)
  have h9 : Tendsto (br χ w b ω) (𝓝[𝔻] 1) (𝓝[closure (CLBOUND.Dj cs (-1) w)] (br χ w b ω 1)) :=
    tendsto_nhdsWithin_iff.2 ⟨h7, (br_Dj r hω).mono fun x hx => subset_closure hx⟩
  refine ⟨H (br χ w b ω 1), ((h5.2 _ h8).tendsto.comp h9).congr' ?_⟩
  filter_upwards [br_Dj r hω, hU] with x hx hx'
  show H _ = _
  rw [h6 hx, h4 _ hx' hx]

/-- the points `1 - ε + s ε i` go to `1` inside the disc -/
theorem path_one (s : ℝ) (hs : s = 1 ∨ s = -1) : Tendsto (fun ε : ℝ => (1 - ε : ℂ) + (s * ε : ℝ) * Complex.I) (𝓝[>] 0) (𝓝[𝔻] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Continuous fun ε : ℝ => (1 - ε : ℂ) + (s * ε : ℝ) * Complex.I := by fun_prop
    have h2 := h1.tendsto 0
    simp only [Complex.ofReal_zero, sub_zero, mul_zero, zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
    rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero,
      Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    have : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    nlinarith [hε.1, hε.2]

/-- the continuation of a solution on the region of the disc to the tube, with its boundary values at the two edges -/
theorem bv_edges {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ Ud χ w b, IsSol cs χ f z) {A e : ℂ} (hA : Tendsto (fun x => f (br χ w b ω x)) (𝓝[𝔻] 1) (𝓝 A)) (he : ∀ z ∈ Ud χ w b, f (Rr χ w b z) = e * f z) :
    ∃ G, BV cs χ (tube M) G ∧ (∀ z ∈ tube M, z ∈ Ud χ w b → G z = f z) ∧ G (vec w b ω 1 0) = A ∧ G (vec w b ω 0 1) = Complex.I * η * (e * A) := by
  have hs := sin_pos (hm3 r)
  have hc := cos_pos (hm3 r)
  have hmem : ∀ᶠ x in 𝓝[𝔻] (1 : ℂ), br χ w b ω x ∈ Ud χ w b := by
    filter_upwards [self_mem_nhdsWithin] with x hx using br_mem r hω (by simpa using hx)
  have p1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, br χ w b ω ((1 - ε : ℂ) + ((-1) * ε : ℝ) * Complex.I) ∈ tube M := by
    have h1 : ∀ᶠ x in 𝓝[𝔻] (1 : ℂ), -Real.sin ϑ < (η * x).im := by
      have h2 : Continuous fun x : ℂ => (η * x).im := by fun_prop
      refine (h2.continuousAt.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      show -Real.sin ϑ < (η * 1).im; rw [mul_one, eta_imm]; linarith
    filter_upwards [(path_one r hω (-1) (Or.inr rfl)).eventually h1, self_mem_nhdsWithin] with ε h2 (h3 : 0 < ε)
    refine (br_tube r hω).2 ⟨h2, ?_⟩
    simpa using h3
  have p2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, br χ w b ω (η⁻¹ ^ 2 * ((1 - ε : ℂ) + (1 * ε : ℝ) * Complex.I)) ∈ tube M := by
    have h1 : ∀ᶠ x in 𝓝[𝔻] (1 : ℂ), (η⁻¹ ^ 2 * x).im < 0 := by
      have h2 : Continuous fun x : ℂ => (η⁻¹ ^ 2 * x).im := by fun_prop
      refine (h2.continuousAt.eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      show (η⁻¹ ^ 2 * 1).im < 0; rw [mul_one, pow_two, Complex.mul_im, etai_re, etai_im]; nlinarith
    filter_upwards [(path_one r hω 1 (Or.inl rfl)).eventually h1, self_mem_nhdsWithin] with ε h2 (h3 : 0 < ε)
    refine (br_tube r hω).2 ⟨?_, h2⟩
    have h4 : η * (η⁻¹ ^ 2 * ((1 - ε : ℂ) + (1 * ε : ℝ) * Complex.I)) = η⁻¹ * ((1 - ε : ℂ) + (1 * ε : ℝ) * Complex.I) := by
      rw [← mul_assoc, pow_two, ← mul_assoc, mul_inv_cancel₀ (eta_ne _), one_mul]
    rw [h4, Complex.mul_im, etai_re, etai_im]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero,
      Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add, one_mul]
    nlinarith
  have hT := good_tube cs χ r.irr
  have hm1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, br χ w b ω ((1 - ε : ℂ) + ((-1) * ε : ℝ) * Complex.I) ∈ Ud χ w b := (path_one r hω (-1) (Or.inr rfl)).eventually hmem
  have hm2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, br χ w b ω ((1 - ε : ℂ) + (1 * ε : ℝ) * Complex.I) ∈ Ud χ w b := (path_one r hω 1 (Or.inl rfl)).eventually hmem
  obtain ⟨ε₀, h1, h2⟩ := (p1.and hm1).exists
  obtain ⟨F, h3, h4⟩ := CLHREAL.sol_ext cs χ r.irr hT.1 hT.2.1 hT.2.2.1 Ud_open Ud_convex h1 h2 hf
  obtain ⟨G, h5, h6⟩ := CLBOUND.BV.ex cs χ hT h3
  have hG : ∀ z ∈ tube M, z ∈ Ud χ w b → G z = f z := fun z hz hz' => by rw [h6 hz, h4 z hz' hz]
  refine ⟨G, h5, hG, ?_, ?_⟩
  · have a1 : Tendsto (fun ε : ℝ => br χ w b ω ((1 - ε : ℂ) + ((-1) * ε : ℝ) * Complex.I)) (𝓝[>] 0) (𝓝 (br χ w b ω 1)) :=
      (br_cont.tendsto 1).comp ((path_one r hω (-1) (Or.inr rfl)).mono_right nhdsWithin_le_nhds)
    have a2 : br χ w b ω 1 ∈ closure (tube M) := mem_closure_of_tendsto a1 p1
    have a3 := (h5.2 _ a2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨a1, p1.mono fun _ h => subset_closure h⟩)
    rw [← br_one r hω]
    refine tendsto_nhds_unique a3 ((hA.comp (path_one r hω (-1) (Or.inr rfl))).congr' ?_)
    filter_upwards [p1, hm1] with ε e1 e2
    exact (hG _ e1 e2).symm
  · have a0 : Tendsto (fun ε : ℝ => η⁻¹ ^ 2 * ((1 - ε : ℂ) + (1 * ε : ℝ) * Complex.I)) (𝓝[>] 0) (𝓝 (η⁻¹ ^ 2)) := by
      have := ((path_one r hω 1 (Or.inl rfl)).mono_right nhdsWithin_le_nhds).const_mul (η⁻¹ ^ 2)
      rwa [mul_one] at this
    have a1 := (br_cont (χ := χ) (w := w) (b := b) (ω := ω)).tendsto (η⁻¹ ^ 2) |>.comp a0
    have a2 : br χ w b ω (η⁻¹ ^ 2) ∈ closure (tube M) := mem_closure_of_tendsto a1 p2
    have a3 := (h5.2 _ a2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨a1, p2.mono fun _ h => subset_closure h⟩)
    have a4 : G (br χ w b ω (η⁻¹ ^ 2)) = e * A := by
      refine tendsto_nhds_unique a3 (((hA.comp (path_one r hω 1 (Or.inl rfl))).const_mul e).congr' ?_)
      filter_upwards [p2, hm2] with ε e1 e2
      show e * f _ = G (br χ w b ω _)
      have e3 := Rr_Ud r e2
      rw [Rr_br r hω] at e3
      rw [hG _ e1 e3, ← Rr_br r hω, he _ e2]
    have a5 : br χ w b ω (η⁻¹ ^ 2) = Complex.exp (((-ϑ : ℝ) : ℂ) * Complex.I) • vec w b ω ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ) := by
      rw [← etai_eq, vec_smul]
      unfold br pq
      have hd := dd_ne (hm3 r)
      congr 1
      · rw [Complex.ofReal_zero, mul_zero, div_eq_zero_iff]; left
        rw [mul_one, pow_two, ← mul_assoc, mul_inv_cancel₀ (eta_ne _), one_mul, sub_self]
      · rw [Complex.ofReal_one, mul_one, div_eq_iff hd]; unfold dd
        rw [mul_sub, inv_mul_cancel₀ (eta_ne _), pow_two]
    have a6 := hom_real r hω h5 (le_refl 0) zero_le_one (t := -ϑ) (by rw [abs_neg, abs_of_pos (th_pos (hm3 r))]; exact th_lt (hm3 r))
    rw [← a5, a4, Complex.ofReal_zero, Complex.ofReal_one] at a6
    rw [a6, ← mul_assoc, ← kap_th (hm3 r), ← Complex.exp_add]
    have : kap χ * ((ϑ : ℂ) * Complex.I) + kap χ * (((-ϑ : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, one_mul]

variable {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include hp

/-- **formula (1) of the route**: `Φ₀ = p_b + i η p_w`, `Φ₁ = p_b + i η⁻¹ p_w` on the tube, for two solutions on the region of the disc with `Φ₀ ∘ R = Φ₀`, `Φ₁ ∘ R = η⁻² Φ₁` -/
theorem eigen_edges : ∃ Φ₀ Φ₁ : (B → ℂ) → ℂ, (∀ z ∈ Ud χ w b, IsSol cs χ Φ₀ z) ∧ (∀ z ∈ Ud χ w b, IsSol cs χ Φ₁ z) ∧
    (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ fderiv ℂ Φ₀ (br χ w b ω 0) = α • zpL χ w b ∧ fderiv ℂ Φ₁ (br χ w b ω 0) = β • zmL χ w b) ∧
    (∀ z ∈ Ud χ w b, Φ₀ (Rr χ w b z) = Φ₀ z) ∧ (∀ z ∈ Ud χ w b, Φ₁ (Rr χ w b z) = η⁻¹ ^ 2 * Φ₁ z) ∧ Φ₁ (br χ w b ω 0) = 0 ∧
    (∀ z ∈ tube M, z ∈ Ud χ w b → Φ₀ z = p b z + Complex.I * η * p w z) ∧ (∀ z ∈ tube M, z ∈ Ud χ w b → Φ₁ z = p b z + Complex.I * η⁻¹ * p w z) ∧
    Tendsto (fun x => Φ₀ (br χ w b ω x)) (𝓝[𝔻] 1) (𝓝 1) ∧ Tendsto (fun x => Φ₁ (br χ w b ω x)) (𝓝[𝔻] 1) (𝓝 1) := by
  obtain ⟨f₀, f₁, h1, h2, h3, h4, h5, h6, h7⟩ := eigen r hω
  have h0 : br χ w b ω 0 ∈ Ud χ w b := br_mem r hω (by simp)
  have key : ∀ (f : (B → ℂ) → ℂ) (e : ℂ) (L : (B → ℂ) →L[ℂ] ℂ), (∀ z ∈ Ud χ w b, IsSol cs χ f z) → (∀ z ∈ Ud χ w b, f (Rr χ w b z) = e * f z) → fderiv ℂ f (br χ w b ω 0) = L → L ≠ 0 →
      ∃ A, A ≠ 0 ∧ Tendsto (fun x => f (br χ w b ω x)) (𝓝[𝔻] 1) (𝓝 A) ∧ ∀ z ∈ tube M, z ∈ Ud χ w b → f z = A * (p b z + Complex.I * η * e * p w z) := by
    intro f e L hf he hL hL0
    obtain ⟨A, hA⟩ := lim_one r hω hf
    obtain ⟨G, g1, g2, g3, g4⟩ := bv_edges r hω hf hA he
    have g5 : ∀ z ∈ tube M, z ∈ Ud χ w b → f z = A * (p b z + Complex.I * η * e * p w z) := fun z hz hz' => by
      rw [← g2 z hz hz', expand2 r hω hp g1 (subset_closure hz), g3, g4]; ring
    refine ⟨A, fun h => hL0 ?_, hA, g5⟩
    have := ball_ne (x := 1) (by simp)
    obtain ⟨z₀, z1, z2⟩ : ∃ z₀, z₀ ∈ tube M ∧ z₀ ∈ Ud χ w b := by
      have hs := sin_pos (hm3 r)
      have h1 : ∀ᶠ x in 𝓝[𝔻] (1 : ℂ), -Real.sin ϑ < (η * x).im := by
        have h2 : Continuous fun x : ℂ => (η * x).im := by fun_prop
        refine (h2.continuousAt.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
        show -Real.sin ϑ < (η * 1).im; rw [mul_one, eta_imm]; linarith
      have h2 := path_one r hω (-1) (Or.inr rfl)
      obtain ⟨ε, e1, e2, e3⟩ := ((h2.eventually h1).and ((h2.eventually self_mem_nhdsWithin).and self_mem_nhdsWithin)).exists
      refine ⟨br χ w b ω ((1 - ε : ℂ) + ((-1) * ε : ℝ) * Complex.I), (br_tube r hω).2 ⟨e1, ?_⟩, br_mem r hω (by simpa using e2)⟩
      have e4 : (0 : ℝ) < ε := e3
      simpa using e4
    have hE : Set.EqOn f (fun _ => 0) (Ud χ w b) := CLHREAL.sol_eqOn cs χ Ud_convex hf (fun z _ => CLSOL.isSol_zero cs χ z) (CLBOUND.good_tube cs χ r.irr).1 z2 z1 (fun z hz hz' => by rw [g5 z hz hz', h, zero_mul]) Ud_open
    rw [← hL, (hE.eventuallyEq_of_mem (Ud_open.mem_nhds h0)).fderiv_eq]; simp
  have hz1 : zpL χ w b ≠ 0 := fun h => by have := DFunLike.congr_fun h (pq χ w b ω 1 0); rw [zp_pq r hω] at this; simp at this
  have hz2 : zmL χ w b ≠ 0 := fun h => by have := DFunLike.congr_fun h (pq χ w b ω 0 1); rw [zm_pq r hω] at this; simp at this
  obtain ⟨A₀, a1, a2, a3⟩ := key f₀ 1 _ h1 (fun z hz => by rw [h5 z hz, one_mul]) h3 hz1
  obtain ⟨A₁, b1, b2, b3⟩ := key f₁ _ _ h2 h6 h4 hz2
  have hs : ∀ (f : (B → ℂ) → ℂ) (A : ℂ), (∀ z ∈ Ud χ w b, IsSol cs χ f z) → ∀ z ∈ Ud χ w b, IsSol cs χ (fun z => A⁻¹ * f z) z := fun f A hf z hz =>
    CLSOL.isSol_congr cs χ (Eventually.of_forall fun y => by simp) (CLSOL.isSol_lin cs χ (hf z hz) (CLSOL.isSol_zero cs χ z) A⁻¹ 0).1
  refine ⟨fun z => A₀⁻¹ * f₀ z, fun z => A₁⁻¹ * f₁ z, hs _ _ h1, hs _ _ h2, ⟨A₀⁻¹, A₁⁻¹, inv_ne_zero a1, inv_ne_zero b1, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h3]; exact fderiv_const_mul (h1 _ h0).1.differentiableAt _
  · rw [← h4]; exact fderiv_const_mul (h2 _ h0).1.differentiableAt _
  · intro z hz; show A₀⁻¹ * f₀ _ = _; rw [h5 z hz]
  · intro z hz; show A₁⁻¹ * f₁ _ = _; rw [h6 z hz]; ring
  · show A₁⁻¹ * f₁ _ = _; rw [h7, mul_zero]
  · intro z hz hz'; show A₀⁻¹ * f₀ _ = _; rw [a3 z hz hz', inv_mul_cancel_left₀ a1, mul_one]
  · intro z hz hz'; show A₁⁻¹ * f₁ _ = _; rw [b3 z hz hz', inv_mul_cancel_left₀ b1, pow_two, mul_assoc Complex.I, ← mul_assoc η, mul_inv_cancel₀ (eta_ne _), one_mul]
  · have := a2.const_mul A₀⁻¹; rwa [inv_mul_cancel₀ a1] at this
  · have := b2.const_mul A₁⁻¹; rwa [inv_mul_cancel₀ b1] at this

end Two

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

/-- the boundary point `e^(-2iφ)` -/
noncomputable def bp (φ : ℝ) : ℂ := Complex.exp (((-2 * φ : ℝ) : ℂ) * Complex.I)

theorem bp_norm (φ : ℝ) : ‖bp φ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

structure Disc (m : ℕ) (C₀ C₁ : ℂ → ℂ) (u v : ℝ → ℝ) : Prop where
  hm : 3 ≤ m
  c0 : ContinuousOn C₀ (Metric.closedBall 0 1)
  c1 : ContinuousOn C₁ (Metric.closedBall 0 1)
  d0 : DifferentiableOn ℂ C₀ (Metric.ball 0 1)
  d1 : DifferentiableOn ℂ C₁ (Metric.ball 0 1)
  r0 : ∀ x, ‖x‖ ≤ 1 → C₀ ((eta m)⁻¹ ^ 2 * x) = C₀ x
  r1 : ∀ x, ‖x‖ ≤ 1 → C₁ ((eta m)⁻¹ ^ 2 * x) = (eta m)⁻¹ ^ 2 * C₁ x
  a0 : ∀ φ ∈ Set.Ico 0 (th m), C₀ (bp φ) = Complex.exp (((-(((m : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) * ((u φ : ℂ) + Complex.I * eta m * (v φ : ℂ))
  a1 : ∀ φ ∈ Set.Ico 0 (th m), C₁ (bp φ) = Complex.exp (((-(((m : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) * ((u φ : ℂ) + Complex.I * (eta m)⁻¹ * (v φ : ℂ))
  u0 : ∀ φ ∈ Set.Ico 0 (th m), 0 < u φ
  v0 : v 0 = 0
  v1 : ∀ φ ∈ Set.Ioo 0 (th m), 0 < v φ
  z1 : C₁ 0 = 0
  wr : ∀ x, ‖x‖ < 1 → C₀ x * deriv C₁ x - deriv C₀ x * C₁ x ≠ 0

/-- each point of the circle is a rotated point of the first arc -/
theorem circ {m : ℕ} (hm : 3 ≤ m) {x : ℂ} (hx : ‖x‖ = 1) : ∃ k < m, ∃ φ ∈ Set.Ico 0 (th m), x = ((eta m)⁻¹ ^ 2) ^ k * bp φ := by
  have ht := th_pos hm
  obtain ⟨ψ, h0, h1, h2⟩ : ∃ ψ : ℝ, 0 ≤ ψ ∧ ψ < Real.pi ∧ x = bp ψ := by
    have h := Complex.norm_mul_exp_arg_mul_I x
    rw [hx, Complex.ofReal_one, one_mul] at h
    have h3 := Complex.neg_pi_lt_arg x
    have h4 := Complex.arg_le_pi x
    by_cases h5 : Complex.arg x ≤ 0
    · refine ⟨-Complex.arg x / 2, by linarith, by linarith, ?_⟩
      rw [bp, ← h]; congr 2
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self (a := -Real.pi) (b := Complex.arg x) Real.two_pi_pos |>.2 ⟨h3, by linarith⟩]
      push_cast; ring
    · push Not at h5
      refine ⟨Real.pi - Complex.arg x / 2, by linarith, by linarith, ?_⟩
      have : ((-2 * (Real.pi - Complex.arg x / 2) : ℝ) : ℂ) * Complex.I = (Complex.arg x : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by push_cast; ring
      rw [bp, this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      exact h.symm
  refine ⟨⌊ψ / th m⌋₊, ?_, ψ - ⌊ψ / th m⌋₊ * th m, ⟨?_, ?_⟩, ?_⟩
  · rw [Nat.floor_lt (div_nonneg h0 ht.le), div_lt_iff₀ ht, th_mul hm]; exact h1
  · have := Nat.floor_le (div_nonneg h0 ht.le)
    rw [le_div_iff₀ ht] at this; linarith
  · have := Nat.lt_floor_add_one (ψ / th m)
    rw [div_lt_iff₀ ht] at this; linarith
  · rw [h2, bp, bp, etai_eq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast; ring

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "δ" => dd (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

local notation "𝔻" => Metric.ball (0 : ℂ) 1

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

include r hω

omit r hω in
/-- the real point of the closed chamber in the direction `φ` -/
noncomputable def xph (χ : Bicolouring cs) (w b : B) (ω : B → B →₀ ℝ) (φ : ℝ) : B → ℂ :=
  vec w b ω ((Real.sin (th χ.order - φ) / Real.sin (th χ.order) : ℝ) : ℂ) ((Real.sin φ / Real.sin (th χ.order) : ℝ) : ℂ)

/-- `[e^(-2iφ)] = e^(-iφ) x_φ` -/
theorem br_bp (φ : ℝ) : br χ w b ω (bp φ) = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) • xph χ w b ω φ := by
  have hs := (sin_pos (hm3 r)).ne'
  have hd := dd_ne (hm3 r)
  have e1 : bp φ = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
    rw [bp, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : (1 : ℂ) = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  have e3 : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = ((2 * Real.sin t : ℝ) : ℂ) * Complex.I := fun t => by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.re_ofReal_mul, Complex.I_re]; ring
    · rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.im_ofReal_mul, Complex.I_im]; ring
  have hI := Complex.I_ne_zero
  have hsc : ((Real.sin ϑ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  unfold br pq xph
  rw [vec_smul]
  congr 1
  · have h1 : η * bp φ - η⁻¹ * 1 = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (((2 * Real.sin (ϑ - φ) : ℝ) : ℂ) * Complex.I) := by
      rw [← e3, mul_sub, ← Complex.exp_add, ← Complex.exp_add, etai_eq, eta_eq, bp, ← Complex.exp_add, mul_one]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [h1, dd_eq]; push_cast; field_simp
  · have h1 : 1 - bp φ = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * (((2 * Real.sin φ : ℝ) : ℂ) * Complex.I) := by
      rw [← e3, mul_sub, ← e2, ← e1]
    rw [h1, dd_eq]; push_cast; field_simp

omit hω in
theorem xph_nn {φ : ℝ} (hφ : φ ∈ Set.Icc 0 ϑ) : 0 ≤ Real.sin (ϑ - φ) / Real.sin ϑ ∧ 0 ≤ Real.sin φ / Real.sin ϑ := by
  have hs := sin_pos (hm3 r)
  have ht := th_lt (hm3 r)
  exact ⟨div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.2]) (by linarith [hφ.1, Real.pi_pos])) hs.le,
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])) hs.le⟩

omit hω in
theorem xph_pos {φ : ℝ} (hφ : φ ∈ Set.Icc 0 ϑ) : (φ < ϑ → 0 < Real.sin (ϑ - φ) / Real.sin ϑ) ∧ (0 < φ → 0 < Real.sin φ / Real.sin ϑ) := by
  have hs := sin_pos (hm3 r)
  have ht := th_lt (hm3 r)
  exact ⟨fun h => div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ.1, Real.pi_pos])) hs,
    fun h => div_pos (Real.sin_pos_of_pos_of_lt_pi h (by linarith [hφ.2, Real.pi_pos])) hs⟩

variable {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include hp

/-- the value of `p_j` at a real point of the closed chamber: real, `≥ 0`, and positive off the wall -/
theorem p_real {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ∃ u v : ℝ, p b (vec w b ω x y) = u ∧ p w (vec w b ω x y) = v ∧ 0 ≤ u ∧ 0 ≤ v ∧ (0 < x → 0 < u) ∧ (0 < y → 0 < v) ∧ (x = 0 → u = 0) ∧ (y = 0 → v = 0) := by
  let X : B → ℝ := fun i => x * ω b i + y * ω w i
  have hX : re2c X = vec w b ω x y := by
    funext i; show ((x * ω b i + y * ω w i : ℝ) : ℂ) = _
    simp [vec, cv]
  have h1 : prR M (simpleRoot b) X = x := by
    have := X_vec r hω (x : ℂ) y; rw [← hX] at this
    have h2 := pr_re2c (M := M) (simpleRoot b) X
    unfold Xc at this; rw [h2] at this; exact_mod_cast this
  have h2 : prR M (simpleRoot w) X = y := by
    have := Y_vec r hω (x : ℂ) y; rw [← hX] at this
    have h2 := pr_re2c (M := M) (simpleRoot w) X
    unfold Xc at this; rw [h2] at this; exact_mod_cast this
  have hC : X ∈ cCh M := fun j => by rcases r.all j with rfl | rfl; exacts [by rw [h2]; exact hy, by rw [h1]; exact hx]
  have h3 := PP_sign cs r.irr hω hp hC
  refine ⟨PP p X b, PP p X w, by rw [← hX]; exact edge_real cs r.irr hω hp hC b, by rw [← hX]; exact edge_real cs r.irr hω hp hC w, (h3 b).1, (h3 w).1, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact lt_of_le_of_ne (h3 b).1 fun h4 => by have := (h3 b).2.1 h4.symm; rw [h1] at this; exact h.ne' this
  · exact lt_of_le_of_ne (h3 w).1 fun h4 => by have := (h3 w).2.1 h4.symm; rw [h2] at this; exact h.ne' this
  · exact (h3 b).2.2 (by rw [h1]; exact h)
  · exact (h3 w).2.2 (by rw [h2]; exact h)

omit r hω hp in
theorem lim_rot {f : ℂ → ℂ} {q e y L : ℂ} (hq : ‖q‖ = 1) (hf : ∀ x ∈ 𝔻, f (q * x) = e * f x) (h : Tendsto f (𝓝[𝔻] y) (𝓝 L)) : Tendsto f (𝓝[𝔻] (q * y)) (𝓝 (e * L)) := by
  have hq0 : q ≠ 0 := fun h => by rw [h, norm_zero] at hq; exact zero_ne_one hq
  have h1 : Tendsto (fun x => q⁻¹ * x) (𝓝[𝔻] (q * y)) (𝓝[𝔻] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun x : ℂ => q⁻¹ * x := by fun_prop
      have h3 := h2.tendsto (q * y)
      rw [inv_mul_cancel_left₀ hq0] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_mul, norm_inv, hq, inv_one, one_mul]; exact hx
  refine ((h.comp h1).const_mul e).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h4 : q⁻¹ * x ∈ 𝔻 := by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_mul, norm_inv, hq, inv_one, one_mul]; exact hx
  show e * f (q⁻¹ * x) = f x
  rw [← hf _ h4, mul_inv_cancel_left₀ hq0]

omit r hω hp in
theorem q_norm (m : ℕ) : ‖(eta m)⁻¹ ^ 2‖ = 1 := by rw [norm_pow, norm_inv, eta_norm, inv_one, one_pow]

/-- the limit at a point of the first arc -/
theorem lim_arc {Φ : (B → ℂ) → ℂ} {c : ℂ} (hT : ∀ z ∈ tube M, z ∈ Ud χ w b → Φ z = p b z + c * p w z) (h1 : Tendsto (fun x => Φ (br χ w b ω x)) (𝓝[𝔻] 1) (𝓝 1)) {φ : ℝ} (hφ : φ ∈ Set.Ico 0 ϑ) :
    Tendsto (fun x => Φ (br χ w b ω x)) (𝓝[𝔻] (bp φ)) (𝓝 (Complex.exp (((-(((χ.order : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) * (p b (xph χ w b ω φ) + c * p w (xph χ w b ω φ)))) := by
  have hth := th_lt (hm3 r)
  rcases hφ.1.eq_or_lt with h0 | h0
  · subst h0
    have e1 : bp 0 = 1 := by simp [bp]
    have e2 : xph χ w b ω 0 = vec w b ω 1 0 := by
      unfold xph; rw [sub_zero, div_self (sin_pos (hm3 r)).ne', Real.sin_zero, zero_div]; simp
    rw [e1, e2, vec10, hp.2, hp.2, ite_eq_left rfl, ite_eq_right r.ne.symm]
    simpa using h1
  · have a1 : |(-φ)| < Real.pi / 2 := by rw [abs_neg, abs_of_pos h0]; linarith [hφ.2]
    have a2 := xph_pos r ⟨hφ.1, hφ.2.le⟩
    have a3 : br χ w b ω (bp φ) ∈ tube M := by rw [br_bp r hω]; exact vec_op r hω (a2.1 hφ.2) (a2.2 h0) a1
    have a4 := xph_nn r ⟨hφ.1, hφ.2.le⟩
    have a5 : ∀ j, p j (br χ w b ω (bp φ)) = Complex.exp (((-(((χ.order : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) * p j (xph χ w b ω φ) := fun j => by
      rw [br_bp r hω, xph, hom_real r hω (hp.1 j) a4.1 a4.2 a1]
      congr 2; unfold kap; push_cast; ring
    have a6 : ContinuousAt (fun z => p b z + c * p w z) (br χ w b ω (bp φ)) :=
      ((hp.1 b).1 _ a3).1.continuousAt.add (((hp.1 w).1 _ a3).1.continuousAt.const_mul c)
    have a7 : Tendsto (br χ w b ω) (𝓝[𝔻] (bp φ)) (𝓝 (br χ w b ω (bp φ))) := (br_cont.tendsto _).mono_left nhdsWithin_le_nhds
    have a8 := a6.tendsto.comp a7
    have a9 : p b (br χ w b ω (bp φ)) + c * p w (br χ w b ω (bp φ)) = Complex.exp (((-(((χ.order : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) * (p b (xph χ w b ω φ) + c * p w (xph χ w b ω φ)) := by rw [a5, a5]; ring
    rw [← a9]
    refine a8.congr' ?_
    filter_upwards [a7.eventually ((good_tube cs χ r.irr).1.mem_nhds a3), self_mem_nhdsWithin] with x h2 h3
    exact (hT _ h2 (br_mem r hω (by simpa using h3))).symm

/-- the limit at each point of the closed disc -/
theorem lim_all {Φ : (B → ℂ) → ℂ} {c e : ℂ} (hs : ∀ z ∈ Ud χ w b, IsSol cs χ Φ z) (hR : ∀ z ∈ Ud χ w b, Φ (Rr χ w b z) = e * Φ z)
    (hT : ∀ z ∈ tube M, z ∈ Ud χ w b → Φ z = p b z + c * p w z) (h1 : Tendsto (fun x => Φ (br χ w b ω x)) (𝓝[𝔻] 1) (𝓝 1)) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ∃ L, Tendsto (fun x => Φ (br χ w b ω x)) (𝓝[𝔻] x) (𝓝 L) := by
  rcases hx.lt_or_eq with h | h
  · exact ⟨_, ((hs _ (br_mem r hω h)).1.continuousAt.comp br_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds⟩
  · obtain ⟨k, -, φ, hφ, rfl⟩ := circ (hm3 r) h
    have h2 : ∀ k : ℕ, ∃ L, Tendsto (fun x => Φ (br χ w b ω x)) (𝓝[𝔻] ((η⁻¹ ^ 2) ^ k * bp φ)) (𝓝 L) := fun k => by
      induction k with
      | zero => rw [pow_zero, one_mul]; exact ⟨_, lim_arc r hω hp hT h1 hφ⟩
      | succ k ih =>
        obtain ⟨L, hL⟩ := ih
        rw [pow_succ', mul_assoc]
        exact ⟨_, lim_rot (q_norm _) (fun x hx => by rw [← Rr_br r hω, hR _ (br_mem r hω (by simpa using hx))]) hL⟩
    exact h2 k

omit hp in
/-- independent gradients -/
theorem grad_ind {Φ₀ Φ₁ : (B → ℂ) → ℂ} (h0 : ∀ z ∈ Ud χ w b, IsSol cs χ Φ₀ z) (h1 : ∀ z ∈ Ud χ w b, IsSol cs χ Φ₁ z)
    (hg : ∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ fderiv ℂ Φ₀ (br χ w b ω 0) = α • zpL χ w b ∧ fderiv ℂ Φ₁ (br χ w b ω 0) = β • zmL χ w b) {z : B → ℂ} (hz : z ∈ Ud χ w b) {s t : ℂ}
    (h : ∀ y, s * fderiv ℂ Φ₀ z y + t * fderiv ℂ Φ₁ z y = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨α, β, ha, hb, h2, h3⟩ := hg
  have hc : br χ w b ω 0 ∈ Ud χ w b := br_mem r hω (by simp)
  have h4 : ∀ z ∈ Ud χ w b, IsSol cs χ (fun z => s * Φ₀ z + t * Φ₁ z) z := fun z hz => (CLSOL.isSol_lin cs χ (h0 z hz) (h1 z hz) s t).1
  have h5 : ∀ z ∈ Ud χ w b, fderiv ℂ (fun z => s * Φ₀ z + t * Φ₁ z) z = s • fderiv ℂ Φ₀ z + t • fderiv ℂ Φ₁ z := fun z hz =>
    (((h0 z hz).1.differentiableAt.hasFDerivAt.const_mul s).add ((h1 z hz).1.differentiableAt.hasFDerivAt.const_mul t)).fderiv
  have h6 := CLSOL.sol_uniq cs χ Ud_convex (Ud_noM r) hz h4 (fun z _ => CLSOL.isSol_zero cs χ z) (by rw [h5 z hz]; ext1 y; simpa using h y)
  have h7 := h5 _ hc
  rw [(h6.eventuallyEq_of_mem (Ud_open.mem_nhds hc)).fderiv_eq, h2, h3] at h7
  have h8 := DFunLike.congr_fun h7 (pq χ w b ω 1 0)
  have h9 := DFunLike.congr_fun h7 (pq χ w b ω 0 1)
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, zp_pq r hω, zm_pq r hω, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h8 h9
  exact ⟨(mul_eq_zero.1 h8.symm).resolve_right ha, (mul_eq_zero.1 h9.symm).resolve_right hb⟩

/-- **the disc data of rank two** -/
theorem disc_ex : ∃ (Φ₀ Φ₁ : (B → ℂ) → ℂ) (C₀ C₁ : ℂ → ℂ) (u v : ℝ → ℝ), Disc χ.order C₀ C₁ u v ∧ (∀ z ∈ Ud χ w b, IsSol cs χ Φ₀ z) ∧ (∀ z ∈ Ud χ w b, IsSol cs χ Φ₁ z) ∧
    (∀ x, ‖x‖ < 1 → C₀ x = Φ₀ (br χ w b ω x) ∧ C₁ x = Φ₁ (br χ w b ω x)) ∧
    (∀ z ∈ tube M, z ∈ Ud χ w b → Φ₀ z = p b z + Complex.I * η * p w z ∧ Φ₁ z = p b z + Complex.I * η⁻¹ * p w z) ∧
    ∀ φ ∈ Set.Icc 0 ϑ, p b (xph χ w b ω φ) = (u φ : ℂ) ∧ p w (xph χ w b ω φ) = (v φ : ℂ) := by
  obtain ⟨Φ₀, Φ₁, h0, h1, hg, h2, h3, h4, h5, h6, h7, h8⟩ := eigen_edges r hω hp
  have h2' : ∀ z ∈ Ud χ w b, Φ₀ (Rr χ w b z) = 1 * Φ₀ z := fun z hz => by rw [h2 z hz, one_mul]
  have L0 : ∀ x : ℂ, ‖x‖ ≤ 1 → ∃ L, Tendsto (fun x => Φ₀ (br χ w b ω x)) (𝓝[𝔻] x) (𝓝 L) := fun x hx => lim_all r hω hp h0 h2' h5 h7 hx
  have L1 : ∀ x : ℂ, ‖x‖ ≤ 1 → ∃ L, Tendsto (fun x => Φ₁ (br χ w b ω x)) (𝓝[𝔻] x) (𝓝 L) := fun x hx => lim_all r hω hp h1 h3 h6 h8 hx
  have hcl : ∀ {x : ℂ}, ‖x‖ ≤ 1 → x ∈ closure 𝔻 := fun hx => by rw [closure_ball (0 : ℂ) one_ne_zero]; simpa using hx
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ closure 𝔻 := fun x hx => hcl (by simpa using hx)
  have hreal : ∀ φ ∈ Set.Icc 0 ϑ, p b (xph χ w b ω φ) = (((p b (xph χ w b ω φ)).re : ℝ) : ℂ) ∧ p w (xph χ w b ω φ) = (((p w (xph χ w b ω φ)).re : ℝ) : ℂ) := fun φ hφ => by
    obtain ⟨u, v, a1, a2, -⟩ := p_real r hω hp (xph_nn r hφ).1 (xph_nn r hφ).2
    unfold xph
    exact ⟨by rw [a1, Complex.ofReal_re], by rw [a2, Complex.ofReal_re]⟩
  have in0 : ∀ x, ‖x‖ < 1 → Tendsto (fun x => Φ₀ (br χ w b ω x)) (𝓝[𝔻] x) (𝓝 (Φ₀ (br χ w b ω x))) := fun x h =>
    ((h0 _ (br_mem r hω h)).1.continuousAt.comp br_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have in1 : ∀ x, ‖x‖ < 1 → Tendsto (fun x => Φ₁ (br χ w b ω x)) (𝓝[𝔻] x) (𝓝 (Φ₁ (br χ w b ω x))) := fun x h =>
    ((h1 _ (br_mem r hω h)).1.continuousAt.comp br_cont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have E0 : ∀ x, ‖x‖ < 1 → extendFrom 𝔻 (fun x => Φ₀ (br χ w b ω x)) x = Φ₀ (br χ w b ω x) := fun x hx => extendFrom_eq (hcl hx.le) (in0 x hx)
  have E1 : ∀ x, ‖x‖ < 1 → extendFrom 𝔻 (fun x => Φ₁ (br χ w b ω x)) x = Φ₁ (br χ w b ω x) := fun x hx => extendFrom_eq (hcl hx.le) (in1 x hx)
  have hbr : ∀ x : ℂ, HasDerivAt (br χ w b ω) (pq χ w b ω 0 1) x := fun x => by
    have : br χ w b ω = fun x => pq χ w b ω 1 0 + x • pq χ w b ω 0 1 := funext br_aff
    rw [this]
    simpa using ((hasDerivAt_id x).smul_const (pq χ w b ω 0 1)).const_add (pq χ w b ω 1 0)
  have D : ∀ (Φ : (B → ℂ) → ℂ), (∀ z ∈ Ud χ w b, IsSol cs χ Φ z) → ∀ x, ‖x‖ < 1 → HasDerivAt (fun x => Φ (br χ w b ω x)) (fderiv ℂ Φ (br χ w b ω x) (pq χ w b ω 0 1)) x := fun Φ hΦ x hx =>
    (hΦ _ (br_mem r hω hx)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt x (hbr x)
  have nb : ∀ x : ℂ, ‖x‖ < 1 → 𝔻 ∈ 𝓝 x := fun x hx => Metric.isOpen_ball.mem_nhds (by simpa using hx)
  have D0 : ∀ x, ‖x‖ < 1 → HasDerivAt (extendFrom 𝔻 (fun x => Φ₀ (br χ w b ω x))) (fderiv ℂ Φ₀ (br χ w b ω x) (pq χ w b ω 0 1)) x := fun x hx =>
    (D Φ₀ h0 x hx).congr_of_eventuallyEq (by filter_upwards [nb x hx] with y hy using E0 y (by simpa using hy))
  have D1 : ∀ x, ‖x‖ < 1 → HasDerivAt (extendFrom 𝔻 (fun x => Φ₁ (br χ w b ω x))) (fderiv ℂ Φ₁ (br χ w b ω x) (pq χ w b ω 0 1)) x := fun x hx =>
    (D Φ₁ h1 x hx).congr_of_eventuallyEq (by filter_upwards [nb x hx] with y hy using E1 y (by simpa using hy))
  refine ⟨Φ₀, Φ₁, extendFrom 𝔻 fun x => Φ₀ (br χ w b ω x), extendFrom 𝔻 fun x => Φ₁ (br χ w b ω x), fun φ => (p b (xph χ w b ω φ)).re, fun φ => (p w (xph χ w b ω φ)).re, ?_, h0, h1,
    fun x hx => ⟨E0 x hx, E1 x hx⟩, fun z hz hz' => ⟨h5 z hz hz', h6 z hz hz'⟩, hreal⟩
  refine ⟨hm3 r, continuousOn_extendFrom hsub fun x hx => L0 x (by simpa using hx), continuousOn_extendFrom hsub fun x hx => L1 x (by simpa using hx),
    fun x hx => (D0 x (by simpa using hx)).differentiableAt.differentiableWithinAt, fun x hx => (D1 x (by simpa using hx)).differentiableAt.differentiableWithinAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨L, hL⟩ := L0 x hx
    have a := lim_rot (q_norm χ.order) (e := 1) (fun x hx => by rw [← Rr_br r hω, h2' _ (br_mem r hω (by simpa using hx))]) hL
    rw [extendFrom_eq (hcl hx) hL, extendFrom_eq (hcl (by rw [norm_mul, q_norm, one_mul]; exact hx)) a, one_mul]
  · intro x hx
    obtain ⟨L, hL⟩ := L1 x hx
    have a := lim_rot (q_norm χ.order) (fun x hx => by rw [← Rr_br r hω, h3 _ (br_mem r hω (by simpa using hx))]) hL
    rw [extendFrom_eq (hcl hx) hL, extendFrom_eq (hcl (by rw [norm_mul, q_norm, one_mul]; exact hx)) a]
  · intro φ hφ
    have h := hreal φ ⟨hφ.1, hφ.2.le⟩
    rw [extendFrom_eq (hcl (bp_norm φ).le) (lim_arc r hω hp h5 h7 hφ), ← h.1, ← h.2]
  · intro φ hφ
    have h := hreal φ ⟨hφ.1, hφ.2.le⟩
    rw [extendFrom_eq (hcl (bp_norm φ).le) (lim_arc r hω hp h6 h8 hφ), ← h.1, ← h.2]
  · intro φ hφ
    have a := xph_nn r ⟨hφ.1, hφ.2.le⟩
    obtain ⟨u, v, a1, a2, a3, a4, a5, a6, a7, a8⟩ := p_real r hω hp a.1 a.2
    show 0 < (p b (xph χ w b ω φ)).re
    unfold xph; rw [a1, Complex.ofReal_re]; exact a5 ((xph_pos r ⟨hφ.1, hφ.2.le⟩).1 hφ.2)
  · have a := xph_nn r ⟨le_refl 0, (th_pos (hm3 r)).le⟩
    obtain ⟨u, v, a1, a2, a3, a4, a5, a6, a7, a8⟩ := p_real r hω hp a.1 a.2
    show (p w (xph χ w b ω 0)).re = 0
    unfold xph; rw [a2, Complex.ofReal_re]; exact a8 (by simp)
  · intro φ hφ
    have a := xph_nn r ⟨hφ.1.le, hφ.2.le⟩
    obtain ⟨u, v, a1, a2, a3, a4, a5, a6, a7, a8⟩ := p_real r hω hp a.1 a.2
    show 0 < (p w (xph χ w b ω φ)).re
    unfold xph; rw [a2, Complex.ofReal_re]; exact a6 ((xph_pos r ⟨hφ.1.le, hφ.2.le⟩).2 hφ.1)
  · rw [E1 0 (by simp), h4]
  · intro x hx hW
    have hz := br_mem (χ := χ) (cs := cs) (ω := ω) r hω hx
    rw [(D0 x hx).deriv, (D1 x hx).deriv, E0 x hx, E1 x hx] at hW
    have e0 := (h0 _ hz).2.self_of_nhds.2
    have e1 := (h1 _ hz).2.self_of_nhds.2
    have hk := kap_ne (χ := χ)
    change _ = kap χ * _ at e0 e1
    set A0 := fderiv ℂ Φ₀ (br χ w b ω x) (br χ w b ω x)
    set A1 := fderiv ℂ Φ₁ (br χ w b ω x) (br χ w b ω x)
    set B0 := fderiv ℂ Φ₀ (br χ w b ω x) (pq χ w b ω 0 1)
    set B1 := fderiv ℂ Φ₁ (br χ w b ω x) (pq χ w b ω 0 1)
    have hW' : A0 * B1 = B0 * A1 := by rw [e0, e1]; linear_combination kap χ * hW
    have hy : ∀ y : B → ℂ, y = zpL χ w b y • br χ w b ω x + (zmL χ w b y - zpL χ w b y * x) • pq χ w b ω 0 1 := fun y => by
      refine ext_pm r ?_ ?_
      · rw [map_add, map_smul, map_smul, br, zp_pq r hω, zp_pq r hω]; simp
      · rw [map_add, map_smul, map_smul, br, zm_pq r hω, zm_pq r hω]; simp
    have hlin : ∀ s t : ℂ, s * A0 + t * A1 = 0 → s * B0 + t * B1 = 0 → s = 0 ∧ t = 0 := fun s t g1 g2 => by
      refine grad_ind r hω h0 h1 hg hz fun y => ?_
      rw [hy y]
      simp only [map_add, map_smul, smul_eq_mul]
      linear_combination (zpL χ w b y) * g1 + (zmL χ w b y - zpL χ w b y * x) * g2
    obtain ⟨g1, g2⟩ := hlin B1 (-B0) (by linear_combination hW') (by ring)
    obtain ⟨g3, g4⟩ := hlin A1 (-A0) (by ring) (by linear_combination -hW')
    exact one_ne_zero (hlin 1 0 (by rw [neg_eq_zero.1 g4]; ring) (by rw [neg_eq_zero.1 g2]; ring)).1

end Two

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open CLRANK2 (eta eta_ne)

/-- **ONE SHEET.** `R` is a closed relation between a compact space `X` and a connected space `Y`; near each point of `R` it is the graph of a function of `y`; and one `y₀` has exactly one partner. Then each `y` has exactly one partner. -/
theorem sheet {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [PreconnectedSpace Y] {R : Set (X × Y)} (hR : IsClosed R)
    (hex : ∀ x y, (x, y) ∈ R → ∀ N ∈ 𝓝 x, ∀ᶠ y' in 𝓝 y, ∃ x' ∈ N, (x', y') ∈ R)
    (hun : ∀ x y, (x, y) ∈ R → ∃ N ∈ 𝓝 x, ∀ x' ∈ N, ∀ x'' ∈ N, ∀ y', (x', y') ∈ R → (x'', y') ∈ R → x' = x'')
    {y₀ : Y} (h0 : ∃! x, (x, y₀) ∈ R) : ∀ y, ∃! x, (x, y) ∈ R := by
  have hsnd : IsClosedMap (Prod.snd : X × Y → Y) := isClosedMap_snd_of_compactSpace
  let A : Set Y := {y | ∃! x, (x, y) ∈ R}
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, hu⟩
    obtain ⟨N, hN, hNu⟩ := hun x y hx
    obtain ⟨N', hN', hNo, hxN⟩ := mem_nhds_iff.1 hN
    have h1 : IsClosed (Prod.snd '' (R ∩ {p : X × Y | p.1 ∉ N'})) := hsnd _ (hR.inter (hNo.preimage continuous_fst).isClosed_compl)
    have h2 : y ∉ Prod.snd '' (R ∩ {p : X × Y | p.1 ∉ N'}) := by
      rintro ⟨⟨x', y'⟩, ⟨h3, h4⟩, rfl⟩
      exact h4 (hu x' h3 ▸ hxN)
    filter_upwards [h1.isOpen_compl.mem_nhds h2, hex x y hx N hN] with y' h3 ⟨x', h4, h5⟩
    refine ⟨x', h5, fun x'' h6 => hNu x'' ?_ x' h4 y' h6 h5⟩
    by_contra h7
    exact h3 ⟨(x'', y'), ⟨h6, fun h8 => h7 (hN' h8)⟩, rfl⟩
  have hAc : IsOpen Aᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    by_cases h1 : ∃ x, (x, y) ∈ R
    · obtain ⟨x, hx⟩ := h1
      obtain ⟨x₂, hx₂, hne⟩ : ∃ x₂, (x₂, y) ∈ R ∧ x₂ ≠ x := by
        by_contra hc; push Not at hc
        exact hy ⟨x, hx, hc⟩
      obtain ⟨U, V, hU, hV, hxU, hxV, hd⟩ := t2_separation hne
      filter_upwards [hex x₂ y hx₂ U (hU.mem_nhds hxU), hex x y hx V (hV.mem_nhds hxV)] with y' ⟨a, a1, a2⟩ ⟨c, c1, c2⟩
      rintro ⟨z, -, hz⟩
      exact Set.disjoint_left.1 hd a1 (by rw [hz a a2, ← hz c c2]; exact c1)
    · have h2 : IsClosed (Prod.snd '' R) := hsnd _ hR
      filter_upwards [h2.isOpen_compl.mem_nhds (fun ⟨p, h3, h4⟩ => h1 ⟨p.1, by rw [← h4]; exact h3⟩)] with y' h3
      rintro ⟨z, hz, -⟩
      exact h3 ⟨(z, y'), hz, rfl⟩
  have : A = Set.univ := IsClopen.eq_univ ⟨⟨hAc⟩, hAo⟩ ⟨y₀, h0⟩
  intro y
  have h3 : y ∈ A := by rw [this]; trivial
  exact h3

section D

variable {m : ℕ} {C₀ C₁ : ℂ → ℂ} {u v : ℝ → ℝ} (H : Disc m C₀ C₁ u v)

local notation "η" => eta m

local notation "ϑ" => th m

include H

theorem r0k (k : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 1) : C₀ ((η⁻¹ ^ 2) ^ k * x) = C₀ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, H.r0 _ (by rw [norm_mul, norm_pow, q_norm, one_pow, one_mul]; exact hx), ih]

theorem r1k (k : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 1) : C₁ ((η⁻¹ ^ 2) ^ k * x) = (η⁻¹ ^ 2) ^ k * C₁ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, H.r1 _ (by rw [norm_mul, norm_pow, q_norm, one_pow, one_mul]; exact hx), ih, mul_assoc]

omit H in
theorem I_exp : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; rw [Complex.exp_pi_div_two_mul_I]

/-- `Re (C₁(x)/x) > 0` on the circle -/
theorem re_pos_circ {x : ℂ} (hx : ‖x‖ = 1) : 0 < (C₁ x / x).re := by
  obtain ⟨k, -, φ, hφ, rfl⟩ := circ H.hm hx
  have hm := H.hm
  have hth := th_pos hm
  have hbn := bp_norm φ
  have hb0 : bp φ ≠ 0 := norm_ne_zero_iff.1 (by rw [hbn]; exact one_ne_zero)
  have hq : (η⁻¹ ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero (eta_ne m)))
  rw [r1k H k hbn.le, mul_div_mul_left _ _ hq, H.a1 φ hφ]
  have h1 : Complex.exp (((-(((m : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) * ((u φ : ℂ) + Complex.I * η⁻¹ * (v φ : ℂ)) / bp φ =
      (u φ : ℂ) * Complex.exp (((-(((m : ℝ) - 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) + (v φ : ℂ) * Complex.exp (((Real.pi / 2 - ϑ - ((m : ℝ) - 2) / 2 * φ : ℝ) : ℂ) * Complex.I) := by
    have e1 : Complex.exp (((-(((m : ℝ) - 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) * bp φ = Complex.exp (((-(((m : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) := by
      rw [bp, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (((Real.pi / 2 - ϑ - ((m : ℝ) - 2) / 2 * φ : ℝ) : ℂ) * Complex.I) * bp φ = Complex.I * η⁻¹ * Complex.exp (((-(((m : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) := by
      have e0 : ∀ y : ℂ, Complex.I * y = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * y := fun y => by rw [← I_exp]
      rw [bp, etai_eq, mul_assoc, e0, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [div_eq_iff hb0]
    linear_combination (-(u φ : ℂ)) * e1 - (v φ : ℂ) * e2
  rw [h1, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 := th_mul hm
  have h3 : ((m : ℝ) - 2) / 2 * φ ≤ Real.pi / 2 - ϑ := by
    have : ((m : ℝ) - 2) / 2 * φ ≤ ((m : ℝ) - 2) / 2 * ϑ := mul_le_mul_of_nonneg_left hφ.2.le (by linarith)
    linarith
  have h4 : 0 ≤ ((m : ℝ) - 2) / 2 * φ := mul_nonneg (by linarith) hφ.1
  have h5 : 0 < Real.cos (-(((m : ℝ) - 2) / 2 * φ)) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have h6 : 0 ≤ Real.cos (Real.pi / 2 - ϑ - ((m : ℝ) - 2) / 2 * φ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  have h7 : 0 ≤ v φ := by
    rcases hφ.1.eq_or_lt with h | h
    · rw [← h, H.v0]
    · exact (H.v1 φ ⟨h, hφ.2⟩).le
  exact add_pos_of_pos_of_nonneg (mul_pos (H.u0 φ hφ) h5) (mul_nonneg h7 h6)

/-- **one zero**: `C₁` is zero only at the centre -/
theorem one_zero {x : ℂ} (hx : ‖x‖ ≤ 1) (h0 : C₁ x = 0) : x = 0 := by
  by_contra hne
  have hb : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds _ one_pos
  have hb' : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ one_pos
  have hd : DifferentiableAt ℂ C₁ 0 := H.d1.differentiableAt hb'
  have hc : ContinuousOn (dslope C₁ 0) (Metric.closedBall 0 1) := (continuousOn_dslope hb).2 ⟨H.c1, hd⟩
  have hD : DifferentiableOn ℂ (dslope C₁ 0) (Metric.ball 0 1) := (Complex.differentiableOn_dslope hb').2 H.d1
  have hval : ∀ y : ℂ, y ≠ 0 → dslope C₁ 0 y = C₁ y / y := fun y hy => by rw [dslope_of_ne _ hy, slope_def_field, H.z1]; simp
  have hS : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere _ _
  obtain ⟨y, hy, hmin⟩ := hS.exists_isMinOn (NormedSpace.sphere_nonempty.2 zero_le_one) (f := fun y => (dslope C₁ 0 y).re) (Complex.continuous_re.comp_continuousOn (hc.mono Metric.sphere_subset_closedBall))
  have hy1 : ‖y‖ = 1 := by simpa using hy
  have hpos : 0 < (dslope C₁ 0 y).re := by
    rw [hval y (norm_ne_zero_iff.1 (by rw [hy1]; exact one_ne_zero))]; exact re_pos_circ H hy1
  have hg : DiffContOnCl ℂ (fun y => Complex.exp (-dslope C₁ 0 y)) (Metric.ball 0 1) := by
    refine ⟨hD.neg.cexp, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact Complex.continuous_exp.comp_continuousOn hc.neg
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg (C := Real.exp (-(dslope C₁ 0 y).re)) (fun z hz => by
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.2 (neg_le_neg (hmin hz))) (z := x) (by rw [closure_ball (0 : ℂ) one_ne_zero]; simpa using hx)
  rw [hval x hne, h0, zero_div, neg_zero, Complex.exp_zero, norm_one] at hle
  have := Real.exp_lt_exp.2 (neg_lt_zero.2 hpos)
  rw [Real.exp_zero] at this
  linarith

omit H in
/-- the black coordinate `q_b = (η C₁ - η⁻¹ C₀)/(η - η⁻¹)` -/
noncomputable def qB (m : ℕ) (C₀ C₁ : ℂ → ℂ) (x : ℂ) : ℂ := (eta m * C₁ x - (eta m)⁻¹ * C₀ x) / dd m

omit H in
/-- the white coordinate `q_w = (C₀ - C₁)/(η - η⁻¹)` -/
noncomputable def qW (m : ℕ) (C₀ C₁ : ℂ → ℂ) (x : ℂ) : ℂ := (C₀ x - C₁ x) / dd m

omit H in
theorem C0_q (hm : 3 ≤ m) (x : ℂ) : C₀ x = qB m C₀ C₁ x + η * qW m C₀ C₁ x := by
  unfold qB qW; rw [← mul_div_assoc, ← add_div, eq_div_iff (dd_ne hm)]; unfold dd; ring

omit H in
theorem C1_q (hm : 3 ≤ m) (x : ℂ) : C₁ x = qB m C₀ C₁ x + η⁻¹ * qW m C₀ C₁ x := by
  unfold qB qW; rw [← mul_div_assoc, ← add_div, eq_div_iff (dd_ne hm)]; unfold dd; ring

omit H in
theorem exp_sub_exp (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = ((2 * Real.sin t : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.re_ofReal_mul, Complex.I_re]; ring
  · rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.im_ofReal_mul, Complex.I_im]; ring

/-- the relation `q_w = z q_b` at a point of the circle, in real numbers -/
theorem side_eq {k : ℕ} {φ : ℝ} (hφ : φ ∈ Set.Ico 0 ϑ) {z : ℂ} (h : qW m C₀ C₁ ((η⁻¹ ^ 2) ^ k * bp φ) = z * qB m C₀ C₁ ((η⁻¹ ^ 2) ^ k * bp φ)) :
    Real.sin (k * ϑ) * u φ + z.re * Real.sin (k * ϑ - ϑ) * u φ - z.im * Real.sin (k * ϑ) * v φ = 0 ∧
    z.im * Real.sin (k * ϑ - ϑ) * u φ + v φ * Real.sin (k * ϑ + ϑ) + z.re * Real.sin (k * ϑ) * v φ = 0 := by
  have hm := H.hm
  have hd := dd_ne hm
  have hn := (bp_norm φ).le
  have h1 : (1 + z * η⁻¹) * C₀ ((η⁻¹ ^ 2) ^ k * bp φ) = (1 + z * η) * C₁ ((η⁻¹ ^ 2) ^ k * bp φ) := by
    unfold qW qB at h
    rw [← mul_div_assoc, div_left_inj' hd] at h
    linear_combination h
  rw [r0k H k hn, r1k H k hn, H.a0 φ hφ, H.a1 φ hφ] at h1
  set e := Complex.exp (((-(((m : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have h2 : (1 + z * η⁻¹) * ((u φ : ℂ) + Complex.I * η * (v φ : ℂ)) = (1 + z * η) * ((η⁻¹ ^ 2) ^ k * ((u φ : ℂ) + Complex.I * η⁻¹ * (v φ : ℂ))) := mul_left_cancel₀ he0 (by linear_combination h1)
  have hη := mul_inv_cancel₀ (eta_ne m)
  have hZ : η ^ k * (η⁻¹ ^ 2) ^ k = η⁻¹ ^ k := by
    rw [← mul_pow]; congr 1; rw [pow_two, ← mul_assoc, hη, one_mul]
  have h3 : (u φ : ℂ) * (η ^ k - η⁻¹ ^ k) + z * (u φ : ℂ) * (η ^ k * η⁻¹ - η⁻¹ ^ k * η) + Complex.I * (v φ : ℂ) * (η ^ k * η - η⁻¹ ^ k * η⁻¹) + Complex.I * z * (v φ : ℂ) * (η ^ k - η⁻¹ ^ k) = 0 := by
    linear_combination (η ^ k) * h2 + ((1 + z * η) * ((u φ : ℂ) + Complex.I * η⁻¹ * (v φ : ℂ))) * hZ - (z * Complex.I * (v φ : ℂ) * (η ^ k - η⁻¹ ^ k)) * hη
  have p1 : η ^ k = Complex.exp (((k * ϑ : ℝ) : ℂ) * Complex.I) := by rw [eta_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have p2 : η⁻¹ ^ k = Complex.exp (((-(k * ϑ) : ℝ) : ℂ) * Complex.I) := by rw [etai_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have p3 : η ^ k * η⁻¹ = Complex.exp (((k * ϑ - ϑ : ℝ) : ℂ) * Complex.I) := by rw [p1, etai_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  have p4 : η⁻¹ ^ k * η = Complex.exp (((-(k * ϑ - ϑ) : ℝ) : ℂ) * Complex.I) := by rw [p2, eta_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  have p5 : η ^ k * η = Complex.exp (((k * ϑ + ϑ : ℝ) : ℂ) * Complex.I) := by rw [p1, eta_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  have p6 : η⁻¹ ^ k * η⁻¹ = Complex.exp (((-(k * ϑ + ϑ) : ℝ) : ℂ) * Complex.I) := by rw [p2, etai_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [p3, p4, p5, p6, p1, p2, exp_sub_exp, exp_sub_exp, exp_sub_exp] at h3
  have r1 := congrArg Complex.re h3
  have r2 := congrArg Complex.im h3
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at r1 r2
  constructor <;> nlinarith

omit H in
/-- the closed three quarter plane without `0`: `Re z ≥ 0` or `Im z < 0` -/
def Omc : Set ℂ := {z | z ≠ 0 ∧ (0 ≤ z.re ∨ z.im < 0)}

omit H in
/-- the open three quarter plane: `Re z > 0` or `Im z < 0` -/
def Om : Set ℂ := {z | 0 < z.re ∨ z.im < 0}

omit H in
theorem Om_sub : Om ⊆ Omc := fun z hz => ⟨fun h => by rcases hz with h1 | h1 <;> simp [h] at h1, hz.imp le_of_lt id⟩

/-- **the side values**: if `q_w = z q_b` at a point of the circle and `z` is in the closed three quarter plane, then `z = i y` with `y > 0`, the point is on the first arc, and `v = y u` there -/
theorem side {x z : ℂ} (hx : ‖x‖ = 1) (hz : z ∈ Omc) (h : qW m C₀ C₁ x = z * qB m C₀ C₁ x) : z.re = 0 ∧ 0 < z.im ∧ ∃ φ ∈ Set.Ioo 0 ϑ, x = bp φ ∧ v φ = z.im * u φ := by
  have hm := H.hm
  have hth := th_pos hm
  have hpi := th_mul hm
  have hs := sin_pos hm
  obtain ⟨k, hk, φ, hφ, rfl⟩ := circ hm hx
  obtain ⟨e1, e2⟩ := side_eq H hφ h
  have hu := H.u0 φ hφ
  have hv : 0 ≤ v φ := by
    rcases hφ.1.eq_or_lt with h | h
    · rw [← h, H.v0]
    · exact (H.v1 φ ⟨h, hφ.2⟩).le
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, zero_sub, zero_add, Real.sin_neg, mul_zero, sub_zero, add_zero, mul_neg, neg_mul, neg_eq_zero] at e1 e2
    have h1 : z.re = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact (mul_eq_zero.1 h).resolve_right hs.ne'
      · exact absurd h hu.ne'
    have h2 : v φ = z.im * u φ := mul_right_cancel₀ hs.ne' (by linarith)
    have h3 : z.im ≠ 0 := fun h => hz.1 (Complex.ext h1 h)
    have h4 : 0 < z.im := by
      refine lt_of_le_of_ne ?_ (Ne.symm h3)
      by_contra hc; push Not at hc; nlinarith
    refine ⟨h1, h4, φ, ⟨lt_of_le_of_ne hφ.1 fun h => ?_, hφ.2⟩, by rw [pow_zero, one_mul], h2⟩
    rw [← h] at h2 hu; rw [H.v0] at h2; exact (mul_pos h4 hu).ne h2
  · exfalso
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have hk2 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have a1 : 0 < Real.sin (k * ϑ) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    have a0 : 0 ≤ Real.sin (k * ϑ - ϑ) := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    have a2 : 0 ≤ Real.sin (k * ϑ + ϑ) := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    have a3 : Real.sin (k * ϑ) ^ 2 - Real.sin (k * ϑ - ϑ) * Real.sin (k * ϑ + ϑ) = Real.sin ϑ ^ 2 := by
      rw [Real.sin_sub, Real.sin_add]
      linear_combination (-(Real.sin (k * ϑ) ^ 2)) * Real.sin_sq_add_cos_sq ϑ + (Real.sin ϑ ^ 2) * Real.sin_sq_add_cos_sq (k * ϑ)
    set s0 := Real.sin (k * ϑ - ϑ)
    set s1 := Real.sin (k * ϑ)
    set s2 := Real.sin (k * ϑ + ϑ)
    have key : z.im * (s0 ^ 2 * u φ ^ 2 + s1 ^ 2 * v φ ^ 2) = (s1 ^ 2 - s0 * s2) * (u φ * v φ) := by
      linear_combination (s0 * u φ) * e2 - (s1 * v φ) * e1
    rw [a3] at key
    have b1 : 0 < s1 * u φ := mul_pos a1 hu
    rcases hz.2 with h1 | h1
    · have c0 : z.im * (s1 * v φ) = s1 * u φ + z.re * s0 * u φ := by linear_combination -e1
      have c1 : 0 < z.im * (s1 * v φ) := by rw [c0]; exact add_pos_of_pos_of_nonneg b1 (mul_nonneg (mul_nonneg h1 a0) hu.le)
      have c2 : 0 ≤ s1 * v φ := mul_nonneg a1.le hv
      have c3 : 0 < z.im := pos_of_mul_pos_left c1 c2
      have c4 : 0 < v φ := pos_of_mul_pos_right (pos_of_mul_pos_right c1 c3.le) a1.le
      have d1 : 0 ≤ z.im * s0 * u φ := mul_nonneg (mul_nonneg c3.le a0) hu.le
      have d2 : 0 ≤ v φ * s2 := mul_nonneg hv a2
      have d3 : 0 ≤ z.re * s1 * v φ := mul_nonneg (mul_nonneg h1 a1.le) hv
      have d4 : z.im * s0 * u φ = 0 := by linarith
      have d5 : v φ * s2 = 0 := by linarith
      have d6 : s0 = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 d4).resolve_right hu.ne')).resolve_left c3.ne'
      have d7 : s2 = 0 := (mul_eq_zero.1 d5).resolve_left c4.ne'
      have d8 : s0 + s2 = 2 * s1 * Real.cos ϑ := by
        show Real.sin (k * ϑ - ϑ) + Real.sin (k * ϑ + ϑ) = 2 * Real.sin (k * ϑ) * Real.cos ϑ
        rw [Real.sin_sub, Real.sin_add]; ring
      rw [d6, d7] at d8
      have := mul_pos (mul_pos two_pos a1) (cos_pos hm)
      linarith
    · have c1 : 0 ≤ Real.sin ϑ ^ 2 * (u φ * v φ) := mul_nonneg (sq_nonneg _) (mul_nonneg hu.le hv)
      have c2 : 0 ≤ s0 ^ 2 * u φ ^ 2 + s1 ^ 2 * v φ ^ 2 := by positivity
      have c3 : s0 ^ 2 * u φ ^ 2 + s1 ^ 2 * v φ ^ 2 = 0 := by
        have d1 : z.im * (s0 ^ 2 * u φ ^ 2 + s1 ^ 2 * v φ ^ 2) = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg h1.le c2) (by rw [key]; exact c1)
        exact (mul_eq_zero.1 d1).resolve_left h1.ne
      have c4 : s0 * u φ = 0 := by
        have : (s0 * u φ) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (s1 * v φ), mul_pow s0 (u φ) 2, mul_pow s1 (v φ) 2]) (sq_nonneg _)
        exact (pow_eq_zero_iff two_ne_zero).1 this
      have c5 : s1 * v φ = 0 := by
        have : (s1 * v φ) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (s0 * u φ), mul_pow s0 (u φ) 2, mul_pow s1 (v φ) 2]) (sq_nonneg _)
        exact (pow_eq_zero_iff two_ne_zero).1 this
      have c6 : s1 * u φ = 0 := by linear_combination e1 - z.re * c4 + z.im * c5
      linarith

end D

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open CLRANK2 (eta eta_ne)

/-- a closed relation with exactly one partner for each `y` is the graph of a continuous function -/
theorem sheet_cont {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] {R : Set (X × Y)} (hR : IsClosed R) {f : Y → X} (hf : ∀ x y, (x, y) ∈ R ↔ x = f y) : Continuous f := by
  refine continuous_iff_isClosed.2 fun F hF => ?_
  have h1 : IsClosed (Prod.snd '' (R ∩ {p : X × Y | p.1 ∈ F})) := isClosedMap_snd_of_compactSpace _ (hR.inter (hF.preimage continuous_fst))
  convert h1 using 1
  ext y
  constructor
  · intro h; exact ⟨(f y, y), ⟨(hf _ _).2 rfl, h⟩, rfl⟩
  · rintro ⟨⟨x, y'⟩, ⟨h2, h3⟩, rfl⟩
    show f y' ∈ F
    rw [← (hf _ _).1 h2]; exact h3

section D

variable {m : ℕ} {C₀ C₁ : ℂ → ℂ} {u v : ℝ → ℝ} (H : Disc m C₀ C₁ u v)

local notation "η" => eta m

local notation "ϑ" => th m

local notation "𝔻" => Metric.ball (0 : ℂ) 1

local notation "qw" => qW m C₀ C₁

local notation "qb" => qB m C₀ C₁

/-- The side data at the first arc: the limits at its second end, the ratio `v/u` separates the points of the arc, and near each point of the arc the disc has points with a ratio in the open three quarter plane. -/
structure DiscS (m : ℕ) (C₀ C₁ : ℂ → ℂ) (u v : ℝ → ℝ) : Prop where
  uc : ContinuousOn u (Set.Icc 0 (th m))
  vc : ContinuousOn v (Set.Icc 0 (th m))
  ut : u (th m) = 0
  vt : 0 < v (th m)
  inj : ∀ φ ∈ Set.Ioo 0 (th m), ∀ φ' ∈ Set.Ioo 0 (th m), v φ * u φ' = v φ' * u φ → bp φ = bp φ'
  fr : ∀ φ ∈ Set.Ioo 0 (th m), ∃ᶠ x in 𝓝[Metric.ball 0 1] (bp φ), ∃ z ∈ Om, qW m C₀ C₁ x = z * qB m C₀ C₁ x

include H

theorem nz {x : ℂ} (hx : ‖x‖ ≤ 1) (h0 : qb x = 0) : qw x ≠ 0 := fun h1 => by
  have a := C0_q (C₀ := C₀) (C₁ := C₁) H.hm x
  have b := C1_q (C₀ := C₀) (C₁ := C₁) H.hm x
  rw [h0, h1, mul_zero, add_zero] at a b
  have h2 := one_zero H hx b
  subst h2
  exact H.wr 0 (by simp) (by rw [a, b]; ring)

theorem nzb {x z : ℂ} (hx : ‖x‖ ≤ 1) (h : qw x = z * qb x) : qb x ≠ 0 := fun h0 => nz H hx h0 (by rw [h, h0, mul_zero])

theorem qb_cont : ContinuousOn qb (Metric.closedBall 0 1) := ((H.c1.const_smul η).sub (H.c0.const_smul η⁻¹)).div_const _

theorem qw_cont : ContinuousOn qw (Metric.closedBall 0 1) := (H.c0.sub H.c1).div_const _

/-- near a point inside the disc the ratio is a local homeomorphism -/
theorem loc {x z : ℂ} (hx : ‖x‖ < 1) (h : qw x = z * qb x) : (∃ N ∈ 𝓝 x, ∀ x' ∈ N, ∀ x'' ∈ N, ∀ z', qw x' = z' * qb x' → qw x'' = z' * qb x'' → x' = x'') ∧
    ∀ N ∈ 𝓝 x, ∀ᶠ z' in 𝓝 z, ∃ x' ∈ N, ‖x'‖ < 1 ∧ qw x' = z' * qb x' := by
  have hb : 𝔻 ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (by simpa using hx)
  have hd := dd_ne H.hm
  have hq := nzb H hx.le h
  have s0 : HasStrictDerivAt C₀ (deriv C₀ x) x := (H.d0.analyticAt hb).hasStrictDerivAt
  have s1 : HasStrictDerivAt C₁ (deriv C₁ x) x := (H.d1.analyticAt hb).hasStrictDerivAt
  have t1 : HasStrictDerivAt qb ((η * deriv C₁ x - η⁻¹ * deriv C₀ x) / dd m) x := ((s1.const_mul η).sub (s0.const_mul η⁻¹)).div_const _
  have t0 : HasStrictDerivAt qw ((deriv C₀ x - deriv C₁ x) / dd m) x := (s0.sub s1).div_const _
  have t := t0.fun_div t1 hq
  have hne : ((deriv C₀ x - deriv C₁ x) / dd m * qb x - qw x * ((η * deriv C₁ x - η⁻¹ * deriv C₀ x) / dd m)) / qb x ^ 2 ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ hq)
    have e : (deriv C₀ x - deriv C₁ x) / dd m * qb x - qw x * ((η * deriv C₁ x - η⁻¹ * deriv C₀ x) / dd m) = -(C₀ x * deriv C₁ x - deriv C₀ x * C₁ x) / dd m := by
      have hdd : dd m = η - η⁻¹ := rfl
      unfold qW qB
      generalize η⁻¹ = i at hdd ⊢
      generalize dd m = d at hd hdd ⊢
      field_simp
      rw [hdd]; ring
    rw [e]; exact div_ne_zero (neg_ne_zero.2 (H.wr x hx)) hd
  have hz : qw x / qb x = z := by rw [h, mul_div_cancel_right₀ _ hq]
  have hqn : ∀ᶠ x' in 𝓝 x, qb x' ≠ 0 := t1.hasDerivAt.continuousAt.eventually_ne hq
  constructor
  · let e := t.hasStrictFDerivAt_equiv hne |>.toOpenPartialHomeomorph (fun y => qw y / qb y)
    refine ⟨e.source ∩ {x' | qb x' ≠ 0}, inter_mem (e.open_source.mem_nhds (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _)) hqn, fun x' h1 x'' h2 z' h3 h4 => e.injOn h1.1 h2.1 ?_⟩
    show qw x' / qb x' = qw x'' / qb x''
    rw [h3, h4, mul_div_cancel_right₀ _ h1.2, mul_div_cancel_right₀ _ h2.2]
  · intro N hN
    have h5 : map (fun y => qw y / qb y) (𝓝 x) = 𝓝 z := by rw [t.map_nhds_eq hne, hz]
    have h6 : (fun y => qw y / qb y) '' (N ∩ (𝔻 ∩ {x' | qb x' ≠ 0})) ∈ 𝓝 z := by rw [← h5]; exact image_mem_map (inter_mem hN (inter_mem hb hqn))
    filter_upwards [h6] with z' ⟨x', ⟨g1, g2, g3⟩, g4⟩
    refine ⟨x', g1, by simpa using g2, ?_⟩
    rw [← g4]; exact (div_mul_cancel₀ _ g3).symm

omit H in
theorem Om_conn : IsPreconnected Om := by
  have h1 : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : IsPreconnected {z : ℂ | z.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
  exact h1.union (1 - Complex.I) (by simp) (by simp) h2

theorem inside {x z : ℂ} (hx : ‖x‖ ≤ 1) (hz : z ∈ Om) (h : qw x = z * qb x) : ‖x‖ < 1 := by
  refine lt_of_le_of_ne hx fun h1 => ?_
  obtain ⟨a, b, -⟩ := side H h1 (Om_sub hz) h
  rcases hz with h2 | h2 <;> linarith

/-- **ONE SHEET over the open three quarter plane** -/
theorem one_Om {z : ℂ} (hz : z ∈ Om) : ∃! x, ‖x‖ ≤ 1 ∧ qw x = z * qb x := by
  have hm := H.hm
  have : PreconnectedSpace Om := isPreconnected_iff_preconnectedSpace.1 Om_conn
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let R : Set (Metric.closedBall (0 : ℂ) 1 × Om) := {p | qw p.1.1 = p.2.1 * qb p.1.1}
  have c1 : Continuous fun x : Metric.closedBall (0 : ℂ) 1 => qw x.1 := continuousOn_iff_continuous_domRestrict.1 (qw_cont H)
  have c2 : Continuous fun x : Metric.closedBall (0 : ℂ) 1 => qb x.1 := continuousOn_iff_continuous_domRestrict.1 (qb_cont H)
  have hR : IsClosed R := isClosed_eq (c1.comp continuous_fst) ((continuous_subtype_val.comp continuous_snd).mul (c2.comp continuous_fst))
  have hin : ∀ (x : Metric.closedBall (0 : ℂ) 1) (y : Om), (x, y) ∈ R → ‖x.1‖ < 1 := fun x y h => inside H (mem_closedBall_zero_iff.1 x.2) y.2 h
  have hη : -η ∈ Om := Or.inr (by rw [Complex.neg_im, eta_imm]; linarith [sin_pos hm])
  have h0 : ∃! x : Metric.closedBall (0 : ℂ) 1, (x, (⟨-η, hη⟩ : Om)) ∈ R := by
    have hc : ∀ x : ℂ, qw x = -η * qb x ↔ C₁ x = 0 := fun x => by
      have hη0 := mul_inv_cancel₀ (eta_ne m)
      rw [C1_q (C₀ := C₀) (C₁ := C₁) hm x]
      constructor
      · intro h; rw [h]; linear_combination (-(qb x)) * hη0
      · intro h; linear_combination η * h - (qw x) * hη0
    refine ⟨⟨0, by simp⟩, (hc 0).2 H.z1, fun x hx => Subtype.ext (one_zero H (mem_closedBall_zero_iff.1 x.2) ((hc _).1 hx))⟩
  have key := sheet hR (fun x y h N hN => ?_) (fun x y h => ?_) h0 ⟨z, hz⟩
  · obtain ⟨x, h1, h2⟩ := key
    exact ⟨x.1, ⟨mem_closedBall_zero_iff.1 x.2, h1⟩, fun x' h3 => congrArg Subtype.val (h2 ⟨x', mem_closedBall_zero_iff.2 h3.1⟩ h3.2)⟩
  · obtain ⟨N', hN', hs⟩ := mem_nhds_subtype _ _ _ |>.1 hN
    have h1 := (loc H (hin x y h) h).2 N' hN'
    filter_upwards [continuous_subtype_val.continuousAt.eventually h1] with y' ⟨x', a, b, c⟩
    exact ⟨⟨x', by simpa using b.le⟩, hs a, c⟩
  · obtain ⟨N', hN', h1⟩ := (loc H (hin x y h) h).1
    exact ⟨Subtype.val ⁻¹' N', continuous_subtype_val.continuousAt.preimage_mem_nhds hN', fun x' a x'' b y' c d => Subtype.ext (h1 _ a _ b _ c d)⟩

/-- the coordinates on the first arc -/
theorem q_arc {φ : ℝ} (hφ : φ ∈ Set.Ico 0 ϑ) : qb (bp φ) = Complex.exp (((-(((m : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) * (u φ : ℂ) ∧
    qw (bp φ) = Complex.exp (((-(((m : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) * (Complex.I * (v φ : ℂ)) := by
  have hd := dd_ne H.hm
  have hη0 := mul_inv_cancel₀ (eta_ne m)
  unfold qB qW
  rw [H.a0 φ hφ, H.a1 φ hφ, div_eq_iff hd, div_eq_iff hd]
  unfold dd
  constructor <;> ring

variable (S : DiscS m C₀ C₁ u v)

include S

/-- the point of the first arc with the ratio `i y` -/
theorem arc_ex {z : ℂ} (hz : z ∈ Omc) (h : z ∉ Om) : ∃ φ ∈ Set.Ioo 0 ϑ, v φ = z.im * u φ ∧ qw (bp φ) = z * qb (bp φ) := by
  have hth := th_pos H.hm
  have hre : z.re = 0 := by
    rcases hz.2 with h1 | h1
    · exact le_antisymm (not_lt.1 fun h2 => h (Or.inl h2)) h1
    · exact absurd (Or.inr h1) h
  have him : 0 < z.im := lt_of_le_of_ne (not_lt.1 fun h2 => h (Or.inr h2)) fun h2 => hz.1 (Complex.ext hre h2.symm)
  obtain ⟨φ, hφ, hφ0⟩ : ∃ φ ∈ Set.Ioo 0 ϑ, v φ - z.im * u φ = 0 := by
    have hc : ContinuousOn (fun φ => v φ - z.im * u φ) (Set.Icc 0 ϑ) := S.vc.sub (S.uc.const_smul z.im)
    have h1 := intermediate_value_Ioo hth.le hc
    have h2 : (0 : ℝ) ∈ Set.Ioo ((fun φ => v φ - z.im * u φ) 0) ((fun φ => v φ - z.im * u φ) ϑ) := by
      constructor
      · show v 0 - z.im * u 0 < 0
        rw [H.v0]; have := mul_pos him (H.u0 0 ⟨le_refl 0, hth⟩); linarith
      · show 0 < v ϑ - z.im * u ϑ
        rw [S.ut]; simpa using S.vt
    exact h1 h2
  have hφ' : φ ∈ Set.Ico 0 ϑ := ⟨hφ.1.le, hφ.2⟩
  have hv : v φ = z.im * u φ := sub_eq_zero.1 hφ0
  have hzi : z = Complex.I * (z.im : ℂ) := by rw [mul_comm]; exact Complex.ext (by simp [hre]) (by simp)
  refine ⟨φ, hφ, hv, ?_⟩
  rw [(q_arc H hφ').1, (q_arc H hφ').2, hv]; nth_rewrite 2 [hzi]; push_cast; ring

/-- **ONE SHEET over the closed three quarter plane** -/
theorem one_Omc {z : ℂ} (hz : z ∈ Omc) : ∃! x, ‖x‖ ≤ 1 ∧ qw x = z * qb x := by
  by_cases h : z ∈ Om
  · exact one_Om H h
  obtain ⟨φ, hφ, hv, hsol⟩ := arc_ex H S hz h
  refine ⟨bp φ, ⟨(bp_norm φ).le, hsol⟩, fun x ⟨h1, h2⟩ => ?_⟩
  rcases h1.lt_or_eq with h3 | h3
  · exfalso
    have hne : x ≠ bp φ := fun e => by rw [e, bp_norm] at h3; exact lt_irrefl _ h3
    obtain ⟨U, V, hU, hV, hxU, hxV, hd⟩ := t2_separation hne
    have a1 := (loc H h3 h2).2 U (hU.mem_nhds hxU)
    have hqb := nzb H (bp_norm φ).le hsol
    have hmem : bp φ ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using (bp_norm φ).le
    have b1 : Tendsto (fun x => qw x / qb x) (𝓝[𝔻] (bp φ)) (𝓝 z) := by
      have := ((qw_cont H _ hmem).div (qb_cont H _ hmem) hqb).tendsto.mono_left (nhdsWithin_mono _ Metric.ball_subset_closedBall)
      have e : qw (bp φ) / qb (bp φ) = z := by rw [hsol, mul_div_cancel_right₀ _ hqb]
      rw [← e]; exact this
    have b2 : ∀ᶠ x in 𝓝[𝔻] (bp φ), qb x ≠ 0 := ((qb_cont H _ hmem).mono Metric.ball_subset_closedBall).eventually_ne hqb
    obtain ⟨x₁, ⟨z', c1, c2⟩, c3, c4, c5, c6⟩ := ((S.fr φ hφ).and_eventually ((b1.eventually a1).and (b2.and ((eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV)) fun _ h => h).and self_mem_nhdsWithin)))).exists
    have c7 : qw x₁ / qb x₁ = z' := by rw [c2, mul_div_cancel_right₀ _ c4]
    rw [c7] at c3
    obtain ⟨x₂, d1, d2, d3⟩ := c3
    have := (one_Om H c1).unique ⟨mem_closedBall_zero_iff.1 (Metric.ball_subset_closedBall c6), c2⟩ ⟨d2.le, d3⟩
    exact Set.disjoint_left.1 hd d1 (this ▸ c5)
  · obtain ⟨-, -, φ', hφ1, e1, e2⟩ := side H h3 hz h2
    rw [e1]
    exact S.inj φ' hφ1 φ hφ (by rw [e2, hv]; ring)

/-- **the inverse of the ratio on the closed three quarter plane** -/
theorem xi_ex : ∃ xi : ℂ → ℂ, ContinuousOn xi Omc ∧ ∀ z ∈ Omc, ‖xi z‖ ≤ 1 ∧ qw (xi z) = z * qb (xi z) ∧ qb (xi z) ≠ 0 ∧ (∀ x, ‖x‖ ≤ 1 → qw x = z * qb x → x = xi z) ∧
    (z ∈ Om → ‖xi z‖ < 1) ∧ (z ∉ Om → ∃ φ ∈ Set.Ioo 0 ϑ, xi z = bp φ ∧ v φ = z.im * u φ) := by
  classical
  have h1 : ∀ z : ℂ, ∃ x, z ∈ Omc → (‖x‖ ≤ 1 ∧ qw x = z * qb x) ∧ ∀ y, ‖y‖ ≤ 1 → qw y = z * qb y → y = x := fun z => by
    by_cases hz : z ∈ Omc
    · obtain ⟨x, a, b⟩ := one_Omc H S hz
      exact ⟨x, fun _ => ⟨a, fun y c d => b y ⟨c, d⟩⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose xi hxi using h1
  refine ⟨xi, ?_, fun z hz => ?_⟩
  · have : CompactSpace (Metric.closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    let R : Set (Metric.closedBall (0 : ℂ) 1 × Omc) := {p | qw p.1.1 = p.2.1 * qb p.1.1}
    have c1 : Continuous fun x : Metric.closedBall (0 : ℂ) 1 => qw x.1 := continuousOn_iff_continuous_domRestrict.1 (qw_cont H)
    have c2 : Continuous fun x : Metric.closedBall (0 : ℂ) 1 => qb x.1 := continuousOn_iff_continuous_domRestrict.1 (qb_cont H)
    have hR : IsClosed R := isClosed_eq (c1.comp continuous_fst) ((continuous_subtype_val.comp continuous_snd).mul (c2.comp continuous_fst))
    have h2 := sheet_cont hR (f := fun z : Omc => (⟨xi z.1, by simpa using (hxi z.1 z.2).1.1⟩ : Metric.closedBall (0 : ℂ) 1)) (fun x z => ⟨fun h => Subtype.ext ((hxi z.1 z.2).2 _ (mem_closedBall_zero_iff.1 x.2) h), fun h => by
      rw [h]; exact (hxi z.1 z.2).1.2⟩)
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h2)
  · obtain ⟨⟨a, b⟩, c⟩ := hxi z hz
    refine ⟨a, b, nzb H a b, c, fun h => inside H a h b, fun h => ?_⟩
    have h3 : ‖xi z‖ = 1 := by
      rcases a.lt_or_eq with h4 | h4
      · exfalso
        obtain ⟨φ, -, -, hφ⟩ := arc_ex H S hz h
        have := c _ (bp_norm φ).le hφ
        rw [← this, bp_norm] at h4; exact lt_irrefl _ h4
      · exact h4
    obtain ⟨-, -, φ, e1, e2, e3⟩ := side H h3 hz b
    exact ⟨φ, e1, e2, e3⟩

end D

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "δ" => dd (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

local notation "𝔻" => Metric.ball (0 : ℂ) 1

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

variable {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include r hω hp

omit r hω hp in
/-- the ratio on the line `X = 1`, `Y = t` -/
noncomputable def Gr (w b : B) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (t : ℂ) : ℂ := p w (vec w b ω 1 t) / p b (vec w b ω 1 t)

omit hp in
theorem line_tube {t : ℂ} (ht : 0 < t.re) : vec w b ω 1 t ∈ tube M := by
  rw [mem_tube r, X_vec r hω, Y_vec r hω]; exact ⟨by simp, ht⟩

omit r hω hp in
theorem vec_line (t : ℂ) : vec w b ω 1 t = vec w b ω 1 0 + t • vec w b ω 0 1 := by unfold vec; simp

theorem p_line {t : ℂ} (ht : 0 < t.re) (j : B) : HasDerivAt (fun t => p j (vec w b ω 1 t)) (fderiv ℂ (p j) (vec w b ω 1 t) (vec w b ω 0 1)) t := by
  have h1 : HasDerivAt (fun t : ℂ => vec w b ω 1 t) (vec w b ω 0 1) t := by
    have : (fun t : ℂ => vec w b ω 1 t) = fun t => vec w b ω 1 0 + t • vec w b ω 0 1 := funext vec_line
    rw [this]; simpa using ((hasDerivAt_id t).smul_const (vec w b ω 0 1)).const_add (vec w b ω 1 0)
  exact ((hp.1 j).1 _ (line_tube r hω ht)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt t h1

/-- real values for `t ≥ 0` -/
theorem line_real {t : ℝ} (ht : 0 ≤ t) : ∃ u v : ℝ, p b (vec w b ω 1 t) = u ∧ p w (vec w b ω 1 t) = v ∧ 0 < u ∧ 0 ≤ v ∧ (0 < t → 0 < v) ∧ (t = 0 → v = 0) := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := p_real r hω hp (zero_le_one' ℝ) ht
  rw [Complex.ofReal_one] at h1 h2
  exact ⟨u, v, h1, h2, h5 one_pos, h4, h6, h8⟩

/-- the ratio has a derivative that is real and not zero at each `t > 0` -/
theorem Gr_deriv {t : ℝ} (ht : 0 < t) : ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (Gr w b ω p) c (t : ℂ) := by
  obtain ⟨u, v, h1, h2, h3, -⟩ := line_real r hω hp ht.le
  have ht' : 0 < ((t : ℂ)).re := by simpa using ht
  have hu : p b (vec w b ω 1 t) ≠ 0 := by rw [h1]; exact_mod_cast h3.ne'
  have hz := line_tube r hω ht'
  refine ⟨_, ?_, (p_line r hω hp ht' w).fun_div (p_line r hω hp ht' b) hu⟩
  refine div_ne_zero (fun h0 => ?_) (pow_ne_zero _ hu)
  set z := vec w b ω 1 (t : ℂ)
  set e := vec w b ω 0 1
  have hk := kap_ne (χ := χ)
  have eu : ∀ j, fderiv ℂ (p j) z z = kap χ * p j z := fun j => ((hp.1 j).1 z hz).2.self_of_nhds.2
  let y := fderiv ℂ (p b) z e • z - (kap χ * p b z) • e
  have hy : ∀ j, fderiv ℂ (p j) z y = 0 := fun j => by
    rcases r.all j with rfl | rfl
    · show fderiv ℂ (p j) z (_ • z - _ • e) = 0
      rw [map_sub, map_smul, map_smul, eu, smul_eq_mul, smul_eq_mul]; linear_combination (-kap χ) * h0
    · show fderiv ℂ (p j) z (_ • z - _ • e) = 0
      rw [map_sub, map_smul, map_smul, eu, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨E, hE⟩ := CLBOUND.frame_tube cs χ r.irr hp.1 (fun F hF => ⟨_, CLBOUND.expand cs χ r.irr hω hp.1 hp.2 hF⟩) hz
  have hy0 : y = 0 := by
    apply E.injective
    rw [map_zero]
    show (E : (B → ℂ) →L[ℂ] (B → ℂ)) y = 0
    rw [hE]; funext j
    rw [fd_coord (G := fun y i => p i y) (fun i => ((hp.1 i).1 z hz).1.differentiableAt) y j]; exact hy j
  have h5 := congrArg (Xc M w) hy0
  have h6 := congrArg (Xc M b) hy0
  rw [map_sub, map_smul, map_smul, X_vec r hω, X_vec r hω] at h6
  rw [map_sub, map_smul, map_smul, Y_vec r hω, Y_vec r hω] at h5
  simp only [smul_eq_mul, mul_one, mul_zero, sub_zero, map_zero] at h5 h6
  rw [h6, zero_mul, zero_sub, neg_eq_zero] at h5
  exact (mul_ne_zero hk hu) h5

omit r hω hp in
noncomputable def gr (w b : B) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (t : ℝ) : ℝ := (Gr w b ω p t).re

theorem gr_eq {t : ℝ} (ht : 0 ≤ t) : Gr w b ω p t = (gr w b ω p t : ℂ) := by
  obtain ⟨u, v, h1, h2, -⟩ := line_real r hω hp ht
  unfold gr Gr
  rw [h1, h2, ← Complex.ofReal_div, Complex.ofReal_re]

/-- **the ratio grows**: `g(t) = p_w/p_b` at `(1, t)` is strictly increasing on `[0, ∞)`, with a positive derivative for `t > 0` -/
theorem gr_mono : StrictMonoOn (gr w b ω p) (Set.Ici 0) ∧ ∀ t : ℝ, 0 < t → ∃ c : ℝ, 0 < c ∧ HasDerivAt (Gr w b ω p) (c : ℂ) (t : ℂ) := by
  have h1 : ∀ t : ℝ, 0 < t → ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt (Gr w b ω p) (c : ℂ) (t : ℂ) := fun t ht => by
    obtain ⟨c, hc, hd⟩ := Gr_deriv r hω hp ht
    have a1 := hd.comp_ofReal
    have a2 := hd.real_of_complex
    have a3 : HasDerivAt (fun y : ℝ => ((gr w b ω p y : ℝ) : ℂ)) (c.re : ℂ) t := a2.ofReal_comp
    have a4 : (fun y : ℝ => ((gr w b ω p y : ℝ) : ℂ)) =ᶠ[𝓝 t] fun y : ℝ => Gr w b ω p y := by
      filter_upwards [lt_mem_nhds ht] with y hy using (gr_eq r hω hp hy.le).symm
    have a5 : c = (c.re : ℂ) := a1.unique (a3.congr_of_eventuallyEq a4.symm)
    refine ⟨c.re, fun h => hc (by rw [a5, h, Complex.ofReal_zero]), by rw [← a5]; exact hd⟩
  choose! c hc hd using h1
  have hr : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (gr w b ω p) (c t) t := fun t ht => by
    have := (hd t ht).real_of_complex; rwa [Complex.ofReal_re] at this
  have hcont : ContinuousOn (gr w b ω p) (Set.Ici 0) := by
    have hm : ∀ t ∈ Set.Ici (0 : ℝ), vec w b ω 1 (t : ℂ) ∈ closure (tube M) := fun t ht => by
      rw [mem_cl_tube r, X_vec r hω, Y_vec r hω]; exact ⟨by simp, by simpa using ht⟩
    have hv : Continuous fun t : ℝ => vec w b ω 1 (t : ℂ) := by unfold vec; fun_prop
    have h2 : ∀ j, ContinuousOn (fun t : ℝ => p j (vec w b ω 1 (t : ℂ))) (Set.Ici 0) := fun j => (hp.1 j).2.comp hv.continuousOn hm
    refine Complex.continuous_re.comp_continuousOn ((h2 w).div (h2 b) fun t ht => ?_)
    obtain ⟨u, v, a1, a2, a3, -⟩ := line_real r hω hp ht
    rw [a1]; exact_mod_cast a3.ne'
  have g0 : gr w b ω p 0 = 0 := by
    obtain ⟨u, v, a1, a2, a3, a4, a5, a6⟩ := line_real r hω hp (le_refl 0)
    unfold gr Gr; rw [a2, a6 rfl]; simp
  have g1 : 0 < gr w b ω p 1 := by
    obtain ⟨u, v, a1, a2, a3, a4, a5, a6⟩ := line_real r hω hp (zero_le_one' ℝ)
    unfold gr Gr; rw [a1, a2, ← Complex.ofReal_div, Complex.ofReal_re]; exact div_pos (a5 one_pos) a3
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < c t := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioi (0 : ℝ)) (fun t ht => (hr t ht).hasDerivWithinAt) (fun t ht => hc t ht) with h | h
    · exfalso
      have h3 : StrictAntiOn (gr w b ω p) (Set.Ici 0) := strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun t ht => by
        rw [interior_Ici] at ht; rw [(hr t ht).deriv]; exact h t ht
      have := h3 (Set.mem_Ici.2 (le_refl 0)) (Set.mem_Ici.2 zero_le_one) one_pos
      linarith
    · exact h
  exact ⟨strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun t ht => by rw [interior_Ici] at ht; rw [(hr t ht).deriv]; exact hpos t ht, fun t ht => ⟨c t, hpos t ht, hd t ht⟩⟩

/-- the ratio at a multiple of a point -/
theorem ratio_hom {z z' : B → ℂ} (hz : z ∈ tube M) (hz' : z' ∈ tube M) {l : ℂ} (hl : z' = l • z) (h0 : l ≠ 0) (h1 : Complex.arg l ≠ Real.pi) : p w z' * p b z = p b z' * p w z := by
  have h2 : Complex.exp (Complex.log l) = l := Complex.exp_log h0
  have h3 : |(Complex.log l).im| < Real.pi := by
    rw [Complex.log_im]; exact abs_lt.2 ⟨Complex.neg_pi_lt_arg l, lt_of_le_of_ne (Complex.arg_le_pi l) h1⟩
  have h4 : ∀ j, p j z' = Complex.exp (kap χ * Complex.log l) * p j z := fun j => by
    rw [hl, ← h2]; nth_rewrite 2 [h2]
    exact hom_tube (hp.1 j).1 hz (by rw [h2, ← hl]; exact hz') h3
  rw [h4, h4]; ring

end Two

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "δ" => dd (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

local notation "𝔻" => Metric.ball (0 : ℂ) 1

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

include r

omit r in
theorem xph_cont : Continuous (xph χ w b ω) := by
  unfold xph vec; fun_prop

include hω

theorem zp_line (t : ℂ) : zpL χ w b (vec w b ω 1 t) = 1 + η * t := by
  rw [zp_app, X_vec r hω, Y_vec r hω]

theorem zm_line (t : ℂ) : zmL χ w b (vec w b ω 1 t) = 1 + η⁻¹ * t := by
  rw [zm_app, X_vec r hω, Y_vec r hω]

/-- the point of the line is a multiple of a point of the disc -/
theorem line_br {t : ℂ} (h : 1 + η * t ≠ 0) : vec w b ω 1 t = (1 + η * t) • br χ w b ω ((1 + η⁻¹ * t) / (1 + η * t)) := by
  refine ext_pm r ?_ ?_
  · rw [map_smul, zp_line r hω, br, zp_pq r hω, smul_eq_mul, mul_one]
  · rw [map_smul, zm_line r hω, br, zm_pq r hω, smul_eq_mul, mul_div_cancel₀ _ h]

omit hω in
theorem line_ne {t : ℂ} (ht : 0 < t.re) (h2 : 0 < (η * t).im) : 1 + η * t ≠ 0 := fun h => by
  have := congrArg Complex.im h; rw [Complex.add_im, Complex.one_im, zero_add, Complex.zero_im] at this; exact h2.ne' this

/-- the point `t` of the line for a point `φ` of the first arc -/
theorem arc_t {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 ϑ) : ∃ t X : ℝ, 0 < t ∧ 0 < X ∧ xph χ w b ω φ = (X : ℂ) • vec w b ω 1 t ∧ bp φ = (1 + η⁻¹ * t) / (1 + η * t) := by
  have hs := sin_pos (hm3 r)
  have h1 := xph_pos r ⟨hφ.1.le, hφ.2.le⟩
  have hX := h1.1 hφ.2
  have hY := h1.2 hφ.1
  set X := Real.sin (ϑ - φ) / Real.sin ϑ with hXd
  set Y := Real.sin φ / Real.sin ϑ with hYd
  have h2 : xph χ w b ω φ = (X : ℂ) • vec w b ω 1 ((Y / X : ℝ) : ℂ) := by
    rw [vec_smul, mul_one]
    show vec w b ω (X : ℂ) (Y : ℂ) = _
    congr 1; push_cast; rw [mul_div_cancel₀ _ (by exact_mod_cast hX.ne')]
  have ht : 0 < Y / X := div_pos hY hX
  refine ⟨Y / X, X, ht, hX, h2, ?_⟩
  have h3 := br_bp r hω φ
  rw [h2, smul_smul] at h3
  have h4 := congrArg (zpL χ w b) h3
  have h5 := congrArg (zmL χ w b) h3
  rw [map_smul, zp_line r hω, br, zp_pq r hω, smul_eq_mul] at h4
  rw [map_smul, zm_line r hω, br, zm_pq r hω, smul_eq_mul] at h5
  have h6 : 1 + η * ((Y / X : ℝ) : ℂ) ≠ 0 := line_ne r (by simpa using ht) (by rw [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re, eta_imm]; exact mul_pos hs ht)
  rw [eq_div_iff h6, h5]
  linear_combination (-(1 + η⁻¹ * ((Y / X : ℝ) : ℂ))) * h4

omit hω in
theorem disc_of_im {t : ℂ} (ht : t.im < 0) (h0 : 1 + η * t ≠ 0) : ‖(1 + η⁻¹ * t) / (1 + η * t)‖ < 1 := by
  have hs := sin_pos (hm3 r)
  rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, eta_re, eta_imm, etai_re, etai_im]
  have := mul_pos hs (neg_pos.2 ht)
  nlinarith

variable {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include hp

/-- **the side data** -/
theorem discS {Φ₀ Φ₁ : (B → ℂ) → ℂ} {C₀ C₁ : ℂ → ℂ} {u v : ℝ → ℝ} (H : Disc χ.order C₀ C₁ u v) (hC : ∀ x, ‖x‖ < 1 → C₀ x = Φ₀ (br χ w b ω x) ∧ C₁ x = Φ₁ (br χ w b ω x))
    (hT : ∀ z ∈ tube M, z ∈ Ud χ w b → Φ₀ z = p b z + Complex.I * η * p w z ∧ Φ₁ z = p b z + Complex.I * η⁻¹ * p w z)
    (hv : ∀ φ ∈ Set.Icc 0 ϑ, p b (xph χ w b ω φ) = (u φ : ℂ) ∧ p w (xph χ w b ω φ) = (v φ : ℂ)) : DiscS χ.order C₀ C₁ u v := by
  have hth := th_pos (hm3 r)
  have hs := sin_pos (hm3 r)
  have hcl : ∀ φ ∈ Set.Icc 0 ϑ, xph χ w b ω φ ∈ closure (tube M) := fun φ hφ => by
    have := vec_cl r hω (xph_nn r hφ).1 (xph_nn r hφ).2 (t := 0) (by rw [abs_zero]; positivity)
    simpa [xph] using this
  have hc : ∀ j, ContinuousOn (fun φ => (p j (xph χ w b ω φ)).re) (Set.Icc 0 ϑ) := fun j => Complex.continuous_re.comp_continuousOn ((hp.1 j).2.comp xph_cont.continuousOn hcl)
  have hend : xph χ w b ω ϑ = vec w b ω 0 1 := by unfold xph; rw [sub_self, Real.sin_zero, zero_div, div_self hs.ne']; simp
  have hr : (ϑ : ℝ) ∈ Set.Icc 0 ϑ := ⟨hth.le, le_rfl⟩
  have hrat : ∀ {φ t X : ℝ}, φ ∈ Set.Ioo 0 ϑ → 0 < t → 0 < X → xph χ w b ω φ = (X : ℂ) • vec w b ω 1 t → v φ = gr w b ω p t * u φ := fun {φ t X} hφ ht hX hx => by
    have hφ' : φ ∈ Set.Icc 0 ϑ := ⟨hφ.1.le, hφ.2.le⟩
    have h1 : xph χ w b ω φ ∈ tube M := by
      have := vec_op r hω ((xph_pos r hφ').1 hφ.2) ((xph_pos r hφ').2 hφ.1) (t := 0) (by rw [abs_zero]; positivity)
      simpa [xph] using this
    have h2 := ratio_hom r hω hp (line_tube r hω (t := (t : ℂ)) (by simpa using ht)) h1 hx (by exact_mod_cast hX.ne') (by rw [Complex.arg_ofReal_of_nonneg hX.le]; exact Real.pi_pos.ne)
    obtain ⟨U, V, a1, a2, a3, -⟩ := line_real r hω hp ht.le
    have hg : gr w b ω p t = V / U := by unfold gr Gr; rw [a1, a2, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [(hv φ hφ').1, (hv φ hφ').2, a1, a2] at h2
    have h3 : v φ * U = u φ * V := by exact_mod_cast h2
    rw [hg, div_mul_eq_mul_div, eq_div_iff a3.ne', h3]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hc b).congr fun φ hφ => by show u φ = (p b _).re; rw [(hv φ hφ).1, Complex.ofReal_re]
  · exact (hc w).congr fun φ hφ => by show v φ = (p w _).re; rw [(hv φ hφ).2, Complex.ofReal_re]
  · have h1 := (hv ϑ hr).1
    rw [hend, vec01, hp.2, ite_eq_right r.ne] at h1; exact_mod_cast h1.symm
  · have h1 := (hv ϑ hr).2
    rw [hend, vec01, hp.2, ite_eq_left rfl] at h1
    have : v ϑ = 1 := by exact_mod_cast h1.symm
    rw [this]; exact one_pos
  · intro φ hφ φ' hφ' h
    obtain ⟨t, X, h1, h2, h3, h4⟩ := arc_t r hω hφ
    obtain ⟨t', X', h1', h2', h3', h4'⟩ := arc_t r hω hφ'
    have e1 := hrat hφ h1 h2 h3
    have e2 := hrat hφ' h1' h2' h3'
    have u1 := H.u0 φ ⟨hφ.1.le, hφ.2⟩
    have u2 := H.u0 φ' ⟨hφ'.1.le, hφ'.2⟩
    have e3 : gr w b ω p t = gr w b ω p t' := by
      rw [e1, e2] at h
      exact mul_right_cancel₀ (mul_pos u1 u2).ne' (by linear_combination h)
    have e4 := (gr_mono r hω hp).1.injOn (Set.mem_Ici.2 h1.le) (Set.mem_Ici.2 h1'.le) e3
    rw [h4, h4', e4]
  · intro φ hφ
    obtain ⟨t, X, h1, h2, h3, h4⟩ := arc_t r hω hφ
    obtain ⟨c, hc0, hcd⟩ := (gr_mono r hω hp).2 t h1
    have hφ' : φ ∈ Set.Icc 0 ϑ := ⟨hφ.1.le, hφ.2.le⟩
    let P : ℝ → ℂ := fun ε => (t : ℂ) + (ε : ℂ) * -Complex.I
    have P0 : P 0 = t := by simp [P]
    have Pc : Continuous P := by fun_prop
    have him : 0 < (η * (t : ℂ)).im := by rw [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re, eta_imm]; exact mul_pos hs h1
    have n0 : 1 + η * (t : ℂ) ≠ 0 := line_ne r (by simpa using h1) him
    have a1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (P ε).re := (Complex.continuous_re.comp Pc).continuousAt.eventually (lt_mem_nhds (by show 0 < (P 0).re; rw [P0]; simpa using h1))
    have a2 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (η * P ε).im := by
      have hh : Continuous fun ε => (η * P ε).im := by fun_prop
      exact hh.continuousAt.eventually (lt_mem_nhds (by show 0 < (η * P 0).im; rw [P0]; exact him))
    let Q : ℝ → ℂ := fun ε => (1 + η⁻¹ * P ε) / (1 + η * P ε)
    have Qc : ContinuousAt Q 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      rw [P0]; exact n0
    have Q0 : Q 0 = bp φ := by show (1 + η⁻¹ * P 0) / (1 + η * P 0) = _; rw [P0, h4]
    have hbT : br χ w b ω (bp φ) ∈ tube M := by
      rw [br_bp r hω]
      exact vec_op r hω ((xph_pos r hφ').1 hφ.2) ((xph_pos r hφ').2 hφ.1) (by rw [abs_neg, abs_of_pos hφ.1]; linarith [hφ.2, th_lt (hm3 r)])
    have a3 : ∀ᶠ ε in 𝓝 (0 : ℝ), br χ w b ω (Q ε) ∈ tube M := (br_cont.continuousAt.comp Qc).eventually ((good_tube cs χ r.irr).1.mem_nhds (by show br χ w b ω (Q 0) ∈ _; rw [Q0]; exact hbT))
    have a4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (Gr w b ω p (P ε)).im < 0 := by
      have b1 : HasDerivAt P (-Complex.I) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-Complex.I)).const_add (t : ℂ)
        simpa [P] using this
      have b2 : HasDerivAt (fun ε => Gr w b ω p (P ε)) ((c : ℂ) * -Complex.I) 0 := by
        have b3 : HasDerivAt (Gr w b ω p) (c : ℂ) (P 0) := by rw [P0]; exact hcd
        exact b3.comp 0 b1
      have b4 : HasDerivAt (fun ε => (Gr w b ω p (P ε)).im) (-c) 0 := by
        have b7 : HasDerivAt (fun ε => (Gr w b ω p (P ε)).im) _ 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) b2
        convert b7 using 1
        simp
      have b5 := (hasDerivAt_iff_tendsto_slope_zero.1 b4).mono_left (nhdsWithin_mono 0 (fun x hx => Set.mem_compl_singleton_iff.2 (ne_of_gt hx) : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ))
      have b6 : (Gr w b ω p (P 0)).im = 0 := by rw [P0, gr_eq r hω hp h1.le, Complex.ofReal_im]
      filter_upwards [b5.eventually (gt_mem_nhds (neg_lt_zero.2 hc0)), self_mem_nhdsWithin] with ε e1 (e2 : 0 < ε)
      rw [zero_add, b6, sub_zero, smul_eq_mul] at e1
      have := mul_neg_of_pos_of_neg e2 e1
      rwa [mul_inv_cancel_left₀ e2.ne'] at this
    have a5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖Q ε‖ < 1 ∧ ∃ z ∈ Om, qW χ.order C₀ C₁ (Q ε) = z * qB χ.order C₀ C₁ (Q ε) := by
      filter_upwards [a4, a1.filter_mono nhdsWithin_le_nhds, a2.filter_mono nhdsWithin_le_nhds, a3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε e1 e2 e3 e4 (e5 : 0 < ε)
      have n1 : 1 + η * P ε ≠ 0 := line_ne r e2 e3
      have hQ : ‖Q ε‖ < 1 := disc_of_im r (by simp [P, e5]) n1
      refine ⟨hQ, Complex.I * Gr w b ω p (P ε), Or.inl (by simpa using e1), ?_⟩
      have hU := br_mem (χ := χ) (cs := cs) (ω := ω) r hω hQ
      have t1 := hT _ e4 hU
      have t2 := hC _ hQ
      have hd := dd_ne (hm3 r)
      have hη0 := mul_inv_cancel₀ (eta_ne χ.order)
      have f1 : qB χ.order C₀ C₁ (Q ε) = p b (br χ w b ω (Q ε)) := by
        unfold qB; rw [t2.1, t2.2, t1.1, t1.2, div_eq_iff hd]; unfold dd; ring
      have f2 : qW χ.order C₀ C₁ (Q ε) = Complex.I * p w (br χ w b ω (Q ε)) := by
        unfold qW; rw [t2.1, t2.2, t1.1, t1.2, div_eq_iff hd]; unfold dd; ring
      have f3 := ratio_hom r hω hp e4 (line_tube r hω e2) (line_br r hω n1) n1 (fun h => by
        have := (Complex.arg_eq_pi_iff.1 h).2
        rw [Complex.add_im, Complex.one_im, zero_add] at this; exact e3.ne' this)
      have f4 : p b (vec w b ω 1 (P ε)) ≠ 0 := fun h => by
        have : Gr w b ω p (P ε) = 0 := by unfold Gr; rw [h, div_zero]
        rw [this] at e1; simp at e1
      rw [f1, f2]; unfold Gr
      rw [mul_assoc, div_mul_eq_mul_div, f3, mul_div_cancel_left₀ _ f4]
    have a6 : Tendsto Q (𝓝[>] 0) (𝓝[𝔻] (bp φ)) := tendsto_nhdsWithin_iff.2 ⟨by rw [← Q0]; exact Qc.tendsto.mono_left nhdsWithin_le_nhds, a5.mono fun ε h => by simpa using h.1⟩
    exact a6.frequently (a5.mono fun ε h => h.2).frequently

end Two

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

/-- the logarithm of the scaling that carries `[x]` into the tube -/
noncomputable def lg (m : ℕ) (x : ℂ) : ℂ := ((th m / 2 : ℝ) : ℂ) * Complex.I - Complex.log (1 - x) / 2 - Complex.log (1 - eta m ^ 2 * x) / 2

/-- the closed disc without the two end points of the first arc -/
def Kd (m : ℕ) : Set ℂ := {x | ‖x‖ ≤ 1 ∧ x ≠ 1 ∧ eta m ^ 2 * x ≠ 1}

theorem one_sub_re {x : ℂ} (h : ‖x‖ ≤ 1) (h1 : x ≠ 1) : 0 < (1 - x).re := by
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  refine lt_of_le_of_ne ((Complex.re_le_norm x).trans h) fun h2 => h1 ?_
  have h3 : Complex.normSq x ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) h
  rw [Complex.normSq_apply, h2] at h3
  have h4 : x.im = 0 := by nlinarith [mul_self_nonneg x.im]
  exact Complex.ext h2 h4

theorem eta2_norm (m : ℕ) (x : ℂ) : ‖eta m ^ 2 * x‖ = ‖x‖ := by rw [norm_mul, norm_pow, eta_norm, one_pow, one_mul]

theorem Kd_re {m : ℕ} {x : ℂ} (h : x ∈ Kd m) : 0 < (1 - x).re ∧ 0 < (1 - eta m ^ 2 * x).re :=
  ⟨one_sub_re h.1 h.2.1, one_sub_re (by rw [eta2_norm]; exact h.1) h.2.2⟩

theorem ball_Kd {m : ℕ} {x : ℂ} (h : ‖x‖ < 1) : x ∈ Kd m :=
  ⟨h.le, fun e => by rw [e, norm_one] at h; exact lt_irrefl _ h, fun e => by rw [← eta2_norm m, e, norm_one] at h; exact lt_irrefl _ h⟩

theorem lg_cont (m : ℕ) : ContinuousOn (lg m) (Kd m) := by
  intro x hx
  obtain ⟨h1, h2⟩ := Kd_re hx
  have a1 : ContinuousAt (fun x => Complex.log (1 - x)) x := (by fun_prop : ContinuousAt (fun x : ℂ => 1 - x) x).clog (Or.inl h1)
  have a2 : ContinuousAt (fun x => Complex.log (1 - eta m ^ 2 * x)) x := (by fun_prop : ContinuousAt (fun x : ℂ => 1 - eta m ^ 2 * x) x).clog (Or.inl h2)
  exact ((continuousAt_const.sub (a1.div_const 2)).sub (a2.div_const 2)).continuousWithinAt

theorem lg_diff (m : ℕ) : DifferentiableOn ℂ (lg m) (Metric.ball 0 1) := by
  intro x hx
  obtain ⟨h1, h2⟩ := Kd_re (ball_Kd (m := m) (by simpa using hx))
  have a1 : DifferentiableAt ℂ (fun x => Complex.log (1 - x)) x := (by fun_prop : DifferentiableAt ℂ (fun x : ℂ => 1 - x) x).clog (Or.inl h1)
  have a2 : DifferentiableAt ℂ (fun x => Complex.log (1 - eta m ^ 2 * x)) x := (by fun_prop : DifferentiableAt ℂ (fun x : ℂ => 1 - eta m ^ 2 * x) x).clog (Or.inl h2)
  exact (((differentiableAt_const _).sub (a1.div_const 2)).sub (a2.div_const 2)).differentiableWithinAt

theorem lg_im {m : ℕ} (hm : 3 ≤ m) {x : ℂ} (hx : x ∈ Kd m) : |(lg m x).im| < Real.pi := by
  obtain ⟨h1, h2⟩ := Kd_re hx
  have a1 := Complex.abs_arg_le_pi_div_two_iff.2 h1.le
  have a2 := Complex.abs_arg_le_pi_div_two_iff.2 h2.le
  have a3 := th_pos hm
  have a4 := th_lt hm
  have e : (lg m x).im = th m / 2 - Complex.arg (1 - x) / 2 - Complex.arg (1 - eta m ^ 2 * x) / 2 := by
    unfold lg
    have h : ∀ z : ℂ, (z / 2).im = z.im / 2 := fun z => by simpa using Complex.div_ofReal_im z 2
    rw [Complex.sub_im, Complex.sub_im, h, h, Complex.log_im, Complex.log_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  rw [e, abs_lt]
  rw [abs_le] at a1 a2
  constructor <;> linarith

/-- `e^(2l) = η / ((1 - x)(1 - η² x))` -/
theorem exp_lg {m : ℕ} {x : ℂ} (hx : x ∈ Kd m) : Complex.exp (lg m x) * Complex.exp (lg m x) * ((1 - x) * (1 - eta m ^ 2 * x)) = eta m := by
  obtain ⟨h1, h2⟩ := Kd_re hx
  have n1 : (1 - x) ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have n2 : (1 - eta m ^ 2 * x) ≠ 0 := fun h => by rw [h] at h2; simp at h2
  have e : lg m x + lg m x = (th m : ℂ) * Complex.I - Complex.log (1 - x) - Complex.log (1 - eta m ^ 2 * x) := by unfold lg; push_cast; ring
  rw [← Complex.exp_add, e, Complex.exp_sub, Complex.exp_sub, Complex.exp_log n1, Complex.exp_log n2, ← eta_eq]
  field_simp

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "δ" => dd (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

local notation "𝔻" => Metric.ball (0 : ℂ) 1

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

include r hω

omit r hω in
/-- the point `N(x) = e^(l(x)) [x]` -/
noncomputable def Nn (χ : Bicolouring cs) (w b : B) (ω : B → B →₀ ℝ) (x : ℂ) : B → ℂ := Complex.exp (lg χ.order x) • br χ w b ω x

/-- `X Y = 1/(4 sin² θ)` at `N(x)` -/
theorem Nn_prod {x : ℂ} (hx : x ∈ Kd χ.order) : Xc M b (Nn χ w b ω x) * Xc M w (Nn χ w b ω x) = ((1 / (2 * Real.sin ϑ) ^ 2 : ℝ) : ℂ) := by
  have hd := dd_ne (hm3 r)
  have hs := (sin_pos (hm3 r)).ne'
  have h1 := exp_lg hx
  have hη0 := mul_inv_cancel₀ (eta_ne χ.order)
  unfold Nn
  rw [map_smul, map_smul, X_br r hω, Y_br r hω, smul_eq_mul, smul_eq_mul]
  have h2 : Complex.exp (lg χ.order x) * ((η * x - η⁻¹) / δ) * (Complex.exp (lg χ.order x) * ((1 - x) / δ)) = -1 / (δ * δ) := by
    have h3 : η * x - η⁻¹ = -η⁻¹ * (1 - η ^ 2 * x) := by linear_combination (-(η * x)) * hη0
    rw [h3]
    have h4 : Complex.exp (lg χ.order x) * (-η⁻¹ * (1 - η ^ 2 * x) / δ) * (Complex.exp (lg χ.order x) * ((1 - x) / δ)) =
        -η⁻¹ * (Complex.exp (lg χ.order x) * Complex.exp (lg χ.order x) * ((1 - x) * (1 - η ^ 2 * x))) / (δ * δ) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_mul_div_comm]; congr 1; ring
    rw [h4, h1, neg_mul, inv_mul_cancel₀ (eta_ne _)]
  rw [h2, dd_eq]
  have hsc : ((Real.sin ϑ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [show (((2 * Real.sin ϑ : ℝ) : ℂ) * Complex.I * (((2 * Real.sin ϑ : ℝ) : ℂ) * Complex.I)) = -(((2 * Real.sin ϑ) ^ 2 : ℝ) : ℂ) by push_cast; linear_combination (4 * (Complex.sin (ϑ : ℂ)) ^ 2) * hI]
  rw [neg_div_neg_eq]; push_cast; rfl

/-- `Im(Y conj X) < 0` inside the disc -/
theorem br_im {x : ℂ} (hx : ‖x‖ < 1) : (Xc M w (br χ w b ω x)).im * (Xc M b (br χ w b ω x)).re - (Xc M w (br χ w b ω x)).re * (Xc M b (br χ w b ω x)).im < 0 := by
  have hs := sin_pos (hm3 r)
  have h1 : zpL χ w b (br χ w b ω x) = 1 := by rw [br, zp_pq r hω]
  have h2 : zmL χ w b (br χ w b ω x) = x := by rw [br, zm_pq r hω]
  rw [zp_app] at h1
  rw [zm_app] at h2
  set X := Xc M b (br χ w b ω x)
  set Y := Xc M w (br χ w b ω x)
  have h3 : Complex.normSq (X + η⁻¹ * Y) < Complex.normSq (X + η * Y) := by
    rw [h1, h2, Complex.normSq_one, Complex.normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
  rw [Complex.normSq_apply, Complex.normSq_apply] at h3
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, eta_re, eta_imm, etai_re, etai_im] at h3
  have h4 : 4 * Real.sin ϑ * (Y.im * X.re - Y.re * X.im) < 0 := by nlinarith
  by_contra hc
  push Not at hc
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hs.le) hc
  linarith

omit r hω in
theorem im_scale (e X Y : ℂ) : (e * Y).im * (e * X).re - (e * Y).re * (e * X).im = Complex.normSq e * (Y.im * X.re - Y.re * X.im) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring

omit r hω in
/-- two complex numbers with a positive product -/
theorem pos_prod {P Q : ℂ} {c : ℝ} (hc : 0 < c) (h : P * Q = (c : ℂ)) : (P.im * P.re ≠ 0 ∨ Q.im * P.re - Q.re * P.im = 0) ∧ (0 < P.re → 0 < Q.re) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [Complex.mul_re, Complex.ofReal_re] at h1
  rw [Complex.mul_im, Complex.ofReal_im] at h2
  have h3 : Q.re * (P.re ^ 2 + P.im ^ 2) = c * P.re := by linear_combination P.re * h1 + P.im * h2
  have h4 : Q.im * (P.re ^ 2 + P.im ^ 2) = -c * P.im := by linear_combination (-P.im) * h1 + P.re * h2
  have h5 : 0 < P.re ^ 2 + P.im ^ 2 := by
    rcases eq_or_lt_of_le (add_nonneg (sq_nonneg P.re) (sq_nonneg P.im)) with h0 | h0
    · rw [← h0, mul_zero] at h3 h4
      have a : P.re = 0 := (mul_eq_zero.1 h3.symm).resolve_left hc.ne'
      have b : P.im = 0 := (mul_eq_zero.1 h4.symm).resolve_left (neg_ne_zero.2 hc.ne')
      rw [a, b] at h1; simp at h1; exact absurd h1.symm hc.ne'
    · exact h0
  constructor
  · by_cases h6 : P.im * P.re = 0
    · right
      have : (Q.im * P.re - Q.re * P.im) * (P.re ^ 2 + P.im ^ 2) = 0 := by linear_combination P.re * h4 - P.im * h3 - (2 * c) * h6
      exact (mul_eq_zero.1 this).resolve_right h5.ne'
    · exact Or.inl h6
  · intro h6
    have := mul_pos hc h6
    rw [← h3] at this
    exact pos_of_mul_pos_left this h5.le

omit r hω in
theorem br_contN : ContinuousOn (Nn χ w b ω) (Kd χ.order) := (Complex.continuous_exp.comp_continuousOn (lg_cont _)).smul br_cont.continuousOn

/-- **the lift of the open disc is in the tube** -/
theorem Nn_tube {x : ℂ} (hx : ‖x‖ < 1) : Nn χ w b ω x ∈ tube M := by
  have hs := sin_pos (hm3 r)
  have hc : 0 < 1 / (2 * Real.sin ϑ) ^ 2 := by positivity
  have hne : ∀ x, ‖x‖ < 1 → (Xc M b (Nn χ w b ω x)).re ≠ 0 := fun x hx h0 => by
    have h1 := (pos_prod hc (Nn_prod r hω (ball_Kd hx))).1
    rcases h1 with h1 | h1
    · exact h1 (by rw [h0, mul_zero])
    · unfold Nn at h1
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, im_scale] at h1
      have h2 := br_im r hω hx
      have h3 : 0 < Complex.normSq (Complex.exp (lg χ.order x)) := Complex.normSq_pos.2 (Complex.exp_ne_zero _)
      have := mul_neg_of_pos_of_neg h3 h2
      linarith
  have hcont : ContinuousOn (fun x => (Xc M b (Nn χ w b ω x)).re) 𝔻 :=
    Complex.continuous_re.comp_continuousOn ((Xc M b).continuous.comp_continuousOn (br_contN.mono fun x hx => ball_Kd (by simpa using hx)))
  have h0 : 0 < (Xc M b (Nn χ w b ω 0)).re := by
    have h1 : lg χ.order 0 = ((ϑ / 2 : ℝ) : ℂ) * Complex.I := by unfold lg; simp
    unfold Nn
    rw [map_smul, X_br r hω, h1, mul_zero, zero_sub, smul_eq_mul, ← mul_div_assoc, re_dd, mul_neg, etai_eq, ← Complex.exp_add]
    have h2 : ((ϑ / 2 : ℝ) : ℂ) * Complex.I + ((-ϑ : ℝ) : ℂ) * Complex.I = ((-(ϑ / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2, Complex.neg_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
    have h3 : 0 < Real.sin (ϑ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [th_pos (hm3 r)]) (by linarith [th_lt (hm3 r), Real.pi_pos])
    positivity
  have hpos : 0 < (Xc M b (Nn χ w b ω x)).re := by
    by_contra hc'
    push Not at hc'
    have hpre : IsPreconnected 𝔻 := (convex_ball (0 : ℂ) 1).isPreconnected
    have h1 := hpre.intermediate_value (a := x) (b := 0) (by simpa using hx) (by simp) hcont
    obtain ⟨y, hy, hy0⟩ := h1 ⟨hc', h0.le⟩
    exact hne y (by simpa using hy) hy0
  exact (mem_tube r).2 ⟨hpos, (pos_prod hc (Nn_prod r hω (ball_Kd hx))).2 hpos⟩

omit r hω in
theorem bp_Kd (r : R2 χ w b) (hω : F8.IsFundamentalWeights M ω) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 ϑ) : bp φ ∈ Kd χ.order := by
  have h1 := xph_pos r ⟨hφ.1.le, hφ.2.le⟩
  have h2 := br_bp r hω φ
  have hη0 := mul_inv_cancel₀ (eta_ne χ.order)
  have hx : Xc M b (br χ w b ω (bp φ)) ≠ 0 := by
    rw [h2, map_smul, xph, X_vec r hω]; exact smul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (h1.1 hφ.2).ne')
  have hy : Xc M w (br χ w b ω (bp φ)) ≠ 0 := by
    rw [h2, map_smul, xph, Y_vec r hω]; exact smul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (h1.2 hφ.1).ne')
  rw [X_br r hω] at hx
  rw [Y_br r hω] at hy
  refine ⟨(bp_norm φ).le, fun h => hy ?_, fun h => hx ?_⟩
  · rw [h, sub_self, zero_div]
  · have : η * bp φ - η⁻¹ = 0 := by linear_combination η⁻¹ * h - (η * bp φ) * hη0
    rw [this, zero_div]

/-- **the lift of the first arc is in the open chamber** -/
theorem Nn_arc {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 ϑ) : ∃ P Q : ℝ, 0 < P ∧ 0 < Q ∧ P * Q = 1 / (2 * Real.sin ϑ) ^ 2 ∧ Nn χ w b ω (bp φ) = vec w b ω P Q := by
  have hs := sin_pos (hm3 r)
  have hc : 0 < 1 / (2 * Real.sin ϑ) ^ 2 := by positivity
  have hK := bp_Kd r hω hφ
  have h1 := Nn_prod r hω hK
  have h2 := xph_pos r ⟨hφ.1.le, hφ.2.le⟩
  have hX := h2.1 hφ.2
  have hY := h2.2 hφ.1
  have h3 : 0 ≤ (Xc M b (Nn χ w b ω (bp φ))).re := by
    have := ball_ne (bp_norm φ).le
    have h4 : Tendsto (fun x => (Xc M b (Nn χ w b ω x)).re) (𝓝[𝔻] (bp φ)) (𝓝 (Xc M b (Nn χ w b ω (bp φ))).re) :=
      ((Complex.continuous_re.comp (Xc M b).continuous).continuousAt.tendsto.comp (br_contN _ hK)).mono_left (nhdsWithin_mono _ fun x hx => ball_Kd (by simpa using hx))
    refine ge_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using ((mem_tube r).1 (Nn_tube r hω (by simpa using hx))).1.le
  set P := Xc M b (Nn χ w b ω (bp φ)) with hP
  set Q := Xc M w (Nn χ w b ω (bp φ)) with hQ
  have h5 : Q * ((Real.sin (ϑ - φ) / Real.sin ϑ : ℝ) : ℂ) = P * ((Real.sin φ / Real.sin ϑ : ℝ) : ℂ) := by
    rw [hP, hQ, Nn, br_bp r hω, xph, map_smul, map_smul, map_smul, map_smul, X_vec r hω, Y_vec r hω]; simp only [smul_eq_mul]; ring
  set A := Real.sin (ϑ - φ) / Real.sin ϑ
  set D := Real.sin φ / Real.sin ϑ
  set c := 1 / (2 * Real.sin ϑ) ^ 2
  have h6 : P * P * (D : ℂ) = ((c * A : ℝ) : ℂ) := by push_cast; rw [← h1]; linear_combination (-P) * h5
  have h7 := congrArg Complex.re h6
  have h8 := congrArg Complex.im h6
  rw [Complex.re_mul_ofReal, Complex.mul_re, Complex.ofReal_re] at h7
  rw [Complex.im_mul_ofReal, Complex.mul_im, Complex.ofReal_im] at h8
  have h9 : P.re * P.im = 0 := by
    have : (P.re * P.im) * (2 * D) = 0 := by linear_combination h8
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have hcA : 0 < c * A := mul_pos hc hX
  have h10 : P.re ≠ 0 := fun h0 => by
    rw [h0] at h7
    have : -(P.im * P.im * D) = c * A := by linear_combination h7
    nlinarith [mul_nonneg (mul_self_nonneg P.im) hY.le]
  have h11 : P.im = 0 := (mul_eq_zero.1 h9).resolve_left h10
  have h12 : 0 < P.re := lt_of_le_of_ne h3 (Ne.symm h10)
  have hPr : P = (P.re : ℂ) := Complex.ext rfl (by rw [h11, Complex.ofReal_im])
  have hQr : Q = ((c / P.re : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff (by exact_mod_cast h10), ← hPr, mul_comm]; exact h1
  refine ⟨P.re, c / P.re, h12, div_pos hc h12, mul_div_cancel₀ _ h10, ?_⟩
  rw [← hPr, ← hQr]; exact (vec_eq r hω _).symm

end Two

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "δ" => dd (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

local notation "𝔻" => Metric.ball (0 : ℂ) 1

/-- the data of the disc, with their relation to the edge basis -/
structure Dat (χ : Bicolouring cs) (w b : B) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (C₀ C₁ : ℂ → ℂ) (u v : ℝ → ℝ) : Prop where
  H : Disc χ.order C₀ C₁ u v
  S : DiscS χ.order C₀ C₁ u v
  E : ∀ x, ‖x‖ < 1 → br χ w b ω x ∈ tube M → qB χ.order C₀ C₁ x = p b (br χ w b ω x) ∧ qW χ.order C₀ C₁ x = Complex.I * p w (br χ w b ω x)
  V : ∀ φ ∈ Set.Icc 0 (th χ.order), p b (xph χ w b ω φ) = (u φ : ℂ) ∧ p w (xph χ w b ω φ) = (v φ : ℂ)

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

variable {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include r hω hp

theorem dat_ex : ∃ (C₀ C₁ : ℂ → ℂ) (u v : ℝ → ℝ), Dat χ w b ω p C₀ C₁ u v := by
  obtain ⟨Φ₀, Φ₁, C₀, C₁, u, v, H, h0, h1, hC, hT, hv⟩ := disc_ex r hω hp
  have hd := dd_ne (hm3 r)
  refine ⟨C₀, C₁, u, v, H, discS r hω hp H hC hT hv, fun x hx hx' => ?_, hv⟩
  have t1 := hT _ hx' (br_mem r hω hx)
  have t2 := hC _ hx
  constructor
  · unfold qB; rw [t2.1, t2.2, t1.1, t1.2, div_eq_iff hd]; unfold dd
    have hη0 := mul_inv_cancel₀ (eta_ne χ.order)
    ring
  · unfold qW; rw [t2.1, t2.2, t1.1, t1.2, div_eq_iff hd]; unfold dd; ring

omit hp in
/-- some point of the disc is in the tube -/
theorem ex_tube : ∃ x : ℂ, ‖x‖ < 1 ∧ br χ w b ω x ∈ tube M := by
  have hs := sin_pos (hm3 r)
  have h1 : ∀ᶠ x in 𝓝[𝔻] (1 : ℂ), -Real.sin ϑ < (η * x).im := by
    have h2 : Continuous fun x : ℂ => (η * x).im := by fun_prop
    refine (h2.continuousAt.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    show -Real.sin ϑ < (η * 1).im; rw [mul_one, eta_imm]; linarith
  have h2 := path_one r hω (-1) (Or.inr rfl)
  obtain ⟨ε, e1, e2, e3⟩ := ((h2.eventually h1).and ((h2.eventually self_mem_nhdsWithin).and self_mem_nhdsWithin)).exists
  refine ⟨(1 - ε : ℂ) + ((-1) * ε : ℝ) * Complex.I, by simpa using e2, (br_tube r hω).2 ⟨e1, ?_⟩⟩
  have e4 : (0 : ℝ) < ε := e3
  simpa using e4

variable {C₀ C₁ : ℂ → ℂ} {u v : ℝ → ℝ} (T : Dat χ w b ω p C₀ C₁ u v)

include T

local notation "qw" => qW (Bicolouring.order χ) C₀ C₁

local notation "qb" => qB (Bicolouring.order χ) C₀ C₁

/-- **the flat coordinates at the lifted points of the open disc** -/
theorem tr_disc {x : ℂ} (hx : ‖x‖ < 1) : p b (Nn χ w b ω x) = Complex.exp (kap χ * lg χ.order x) * qb x ∧ Complex.I * p w (Nn χ w b ω x) = Complex.exp (kap χ * lg χ.order x) * qw x := by
  have hbr : Differentiable ℂ (br χ w b ω) := by
    have : br χ w b ω = fun x => pq χ w b ω 1 0 + x • pq χ w b ω 0 1 := funext br_aff
    rw [this]; fun_prop
  have hN : DifferentiableOn ℂ (Nn χ w b ω) 𝔻 := (lg_diff χ.order).cexp.smul hbr.differentiableOn
  have hP : ∀ j, DifferentiableOn ℂ (fun x => p j (Nn χ w b ω x)) 𝔻 := fun j x hx =>
    (((hp.1 j).1 _ (Nn_tube r hω (by simpa using hx))).1.differentiableAt).comp_differentiableWithinAt x (hN x hx)
  have hE : DifferentiableOn ℂ (fun x => Complex.exp (kap χ * lg χ.order x)) 𝔻 := ((lg_diff χ.order).const_mul (kap χ)).cexp
  have hB : DifferentiableOn ℂ qb 𝔻 := ((T.H.d1.const_mul η).sub (T.H.d0.const_mul η⁻¹)).div_const _
  have hW : DifferentiableOn ℂ qw 𝔻 := (T.H.d0.sub T.H.d1).div_const _
  obtain ⟨x₀, h0, h1⟩ := ex_tube r hω
  have hn : ∀ᶠ x in 𝓝 x₀, ‖x‖ < 1 ∧ br χ w b ω x ∈ tube M :=
    ((continuous_norm.continuousAt.eventually (gt_mem_nhds h0))).and (br_cont.continuousAt.eventually ((good_tube cs χ r.irr).1.mem_nhds h1))
  have key : ∀ x, ‖x‖ < 1 → br χ w b ω x ∈ tube M → ∀ j, p j (Nn χ w b ω x) = Complex.exp (kap χ * lg χ.order x) * p j (br χ w b ω x) := fun x a c j =>
    hom_tube (hp.1 j).1 c (Nn_tube r hω a) (lg_im (hm3 r) (ball_Kd a))
  have hpre : IsPreconnected 𝔻 := (convex_ball (0 : ℂ) 1).isPreconnected
  have hx' : x ∈ 𝔻 := by simpa using hx
  have h0' : x₀ ∈ 𝔻 := by simpa using h0
  constructor
  · refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((hP b).analyticOnNhd Metric.isOpen_ball) ((hE.mul hB).analyticOnNhd Metric.isOpen_ball) hpre h0' ?_ hx'
    filter_upwards [hn] with y ⟨a, c⟩
    show p b (Nn χ w b ω y) = _ * qb y
    rw [key y a c, (T.E y a c).1]
  · refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (((hP w).const_mul Complex.I).analyticOnNhd Metric.isOpen_ball) ((hE.mul hW).analyticOnNhd Metric.isOpen_ball) hpre h0' ?_ hx'
    filter_upwards [hn] with y ⟨a, c⟩
    show Complex.I * p w (Nn χ w b ω y) = _ * qw y
    rw [key y a c, (T.E y a c).2]; ring

/-- the flat coordinates at the lifted points of the first arc -/
theorem tr_arc {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 ϑ) : p b (Nn χ w b ω (bp φ)) = Complex.exp (kap χ * lg χ.order (bp φ)) * qb (bp φ) ∧
    Complex.I * p w (Nn χ w b ω (bp φ)) = Complex.exp (kap χ * lg χ.order (bp φ)) * qw (bp φ) := by
  have hφ' : φ ∈ Set.Icc 0 ϑ := ⟨hφ.1.le, hφ.2.le⟩
  have h1 : |(-φ)| < Real.pi / 2 := by rw [abs_neg, abs_of_pos hφ.1]; linarith [hφ.2, th_lt (hm3 r)]
  have hbT : br χ w b ω (bp φ) ∈ tube M := by
    rw [br_bp r hω]; exact vec_op r hω ((xph_pos r hφ').1 hφ.2) ((xph_pos r hφ').2 hφ.1) h1
  obtain ⟨P, Q, hP, hQ, -, hN⟩ := Nn_arc r hω hφ
  have hNT : Nn χ w b ω (bp φ) ∈ tube M := by
    rw [hN, mem_tube r, X_vec r hω, Y_vec r hω]; exact ⟨by simpa using hP, by simpa using hQ⟩
  have key : ∀ j, p j (Nn χ w b ω (bp φ)) = Complex.exp (kap χ * lg χ.order (bp φ)) * p j (br χ w b ω (bp φ)) := fun j =>
    hom_tube (hp.1 j).1 hbT hNT (lg_im (hm3 r) (bp_Kd r hω hφ))
  have a4 := xph_nn r hφ'
  have a5 : ∀ j, p j (br χ w b ω (bp φ)) = Complex.exp (((-(((χ.order : ℝ) + 2) / 2 * φ) : ℝ) : ℂ) * Complex.I) * p j (xph χ w b ω φ) := fun j => by
    rw [br_bp r hω, xph, hom_real r hω (hp.1 j) a4.1 a4.2 h1]
    congr 2; unfold kap; push_cast; ring
  have a6 := q_arc T.H ⟨hφ.1.le, hφ.2⟩
  rw [key, key, a5, a5, (T.V φ hφ').1, (T.V φ hφ').2, a6.1, a6.2]
  exact ⟨rfl, by ring⟩

/-- two points of the chamber with one value of `X Y` and one ratio are equal -/
theorem real_uniq {P Q P' Q' y : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hP' : 0 < P') (hQ' : 0 < Q') (h : P * Q = P' * Q') (h1 : p w (vec w b ω P Q) = (y : ℂ) * p b (vec w b ω P Q))
    (h2 : p w (vec w b ω P' Q') = (y : ℂ) * p b (vec w b ω P' Q')) : P = P' ∧ Q = Q' := by
  have key : ∀ {P Q : ℝ}, 0 < P → 0 < Q → p w (vec w b ω P Q) = (y : ℂ) * p b (vec w b ω P Q) → gr w b ω p (Q / P) = y := fun {P Q} hP hQ h => by
    have ht : 0 < Q / P := div_pos hQ hP
    have e : vec w b ω P Q = (P : ℂ) • vec w b ω 1 ((Q / P : ℝ) : ℂ) := by
      rw [vec_smul, mul_one]; congr 1; push_cast; rw [mul_div_cancel₀ _ (by exact_mod_cast hP.ne')]
    have hT : vec w b ω P Q ∈ tube M := by rw [mem_tube r, X_vec r hω, Y_vec r hω]; exact ⟨by simpa using hP, by simpa using hQ⟩
    have h3 := ratio_hom r hω hp (line_tube r hω (t := ((Q / P : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; exact ht)) hT e (by exact_mod_cast hP.ne') (by rw [Complex.arg_ofReal_of_nonneg hP.le]; exact Real.pi_pos.ne)
    obtain ⟨U, V, a1, a2, a3, -⟩ := line_real r hω hp ht.le
    obtain ⟨U', V', b1, b2, -, -, b5, -⟩ := p_real r hω hp hP.le hQ.le
    have hg : gr w b ω p (Q / P) = V / U := by unfold gr Gr; rw [a1, a2, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [h, a1, a2, b1] at h3
    have h4 : y * U' * U = U' * V := by exact_mod_cast h3
    rw [hg, div_eq_iff a3.ne']
    exact mul_left_cancel₀ (b5 hP).ne' (by linear_combination -h4)
  have h3 := (gr_mono r hω hp).1.injOn (Set.mem_Ici.2 (div_pos hQ hP).le) (Set.mem_Ici.2 (div_pos hQ' hP').le) ((key hP hQ h1).trans (key hP' hQ' h2).symm)
  rw [div_eq_div_iff hP.ne' hP'.ne'] at h3
  have h4 : P ^ 2 = P' ^ 2 := by
    have : Q * (P ^ 2 - P' ^ 2) = 0 := by linear_combination P * h - P' * h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hQ.ne')
  have h5 : P = P' := by rwa [pow_left_inj₀ hP.le hP'.le two_ne_zero] at h4
  exact ⟨h5, by rw [← h5] at h; exact mul_left_cancel₀ hP.ne' h⟩

end Two

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

theorem neg_inv_im (u : ℂ) : (-1 / u).im = u.im / Complex.normSq u := by rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]

theorem neg_inv_re (u : ℂ) : (-1 / u).re = -u.re / Complex.normSq u := by rw [neg_div, one_div, Complex.neg_re, Complex.inv_re, neg_div]

/-- the closed second quadrant part `Re u ≤ 0 < Im u` -/
def Q2c : Set ℂ := {u | u.re ≤ 0 ∧ 0 < u.im}

theorem Q2c_inv {u : ℂ} (h : u ∈ Q2c) : -1 / u ∈ Omc := by
  have h0 : u ≠ 0 := fun h1 => by rw [h1] at h; exact lt_irrefl _ h.2
  refine ⟨div_ne_zero (neg_ne_zero.2 one_ne_zero) h0, Or.inl ?_⟩
  rw [neg_inv_re]; exact div_nonneg (neg_nonneg.2 h.1) (Complex.normSq_nonneg _)

theorem slit_cover : Complex.slitPlane ⊆ Omc ∪ Q2c := fun u hu => by
  by_cases h : 0 ≤ u.re ∨ u.im < 0
  · exact Or.inl ⟨Complex.slitPlane_ne_zero hu, h⟩
  · push Not at h
    refine Or.inr ⟨h.1.le, lt_of_le_of_ne h.2 fun h1 => ?_⟩
    rcases hu with h2 | h2
    · linarith [h.1]
    · exact h2 h1.symm

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "δ" => dd (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

/-- The map `n` with its properties: values in the tube, the ratio of the flat coordinates at `n(u)` is `u`, the swap symmetry, the representation by the disc for `Im u < 0` with the rotation symmetry, and the isotropic point. -/
structure NMap (χ : Bicolouring cs) (w b : B) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (n : ℂ → B → ℂ) (xi A : ℂ → ℂ) : Prop where
  cont : ContinuousOn n Complex.slitPlane
  tube : ∀ u ∈ Complex.slitPlane, n u ∈ OBEDGE.tube M
  ratio : ∀ u ∈ Complex.slitPlane, p b (n u) ≠ 0 ∧ Complex.I * p w (n u) = u * p b (n u)
  swap : ∀ u : ℂ, 0 < u.im → n (-1 / u) = sg w b (n u)
  real : ∀ y : ℝ, 0 < y → ∃ U : ℝ, 0 < U ∧ p b (n (Complex.I * y)) = U
  xic : ContinuousOn xi {u | u.im < 0}
  low : ∀ u : ℂ, u.im < 0 → ‖xi u‖ < 1 ∧ n u = Nn χ w b ω (xi u) ∧ p b (n u) = Complex.exp (kap χ * lg χ.order (xi u)) * A u ∧
    xi u = (eta χ.order)⁻¹ ^ 2 * xi (-1 / (u + cc χ.order)) ∧ A u = -(eta χ.order)⁻¹ * ((-1 / (u + cc χ.order)) * A (-1 / (u + cc χ.order)))
  centre : xi (-eta χ.order) = 0
  iso : ∀ u ∈ Complex.slitPlane, zpL χ w b (n u) * zmL χ w b (n u) = 0 → u = -eta χ.order

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

variable {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include r hω hp

theorem nmap_ex : ∃ n xi A, NMap χ w b ω p n xi A := by
  classical
  obtain ⟨C₀, C₁, u, v, T⟩ := dat_ex r hω hp
  obtain ⟨xi, xc, hx⟩ := xi_ex T.H T.S
  have hη0 := mul_inv_cancel₀ (eta_ne χ.order)
  have hs := sin_pos (hm3 r)
  have K : ∀ z ∈ Omc, xi z ∈ Kd χ.order := fun z hz => by
    by_cases h : z ∈ Om
    · exact ball_Kd ((hx z hz).2.2.2.2.1 h)
    · obtain ⟨φ, h1, h2, -⟩ := (hx z hz).2.2.2.2.2 h
      rw [h2]; exact bp_Kd r hω h1
  have TR : ∀ z ∈ Omc, p b (Nn χ w b ω (xi z)) = Complex.exp (kap χ * lg χ.order (xi z)) * qB χ.order C₀ C₁ (xi z) ∧
      Complex.I * p w (Nn χ w b ω (xi z)) = Complex.exp (kap χ * lg χ.order (xi z)) * qW χ.order C₀ C₁ (xi z) := fun z hz => by
    by_cases h : z ∈ Om
    · exact tr_disc r hω hp T ((hx z hz).2.2.2.2.1 h)
    · obtain ⟨φ, h1, h2, -⟩ := (hx z hz).2.2.2.2.2 h
      rw [h2]; exact tr_arc r hω hp T h1
  have TB : ∀ z ∈ Omc, Nn χ w b ω (xi z) ∈ OBEDGE.tube M := fun z hz => by
    by_cases h : z ∈ Om
    · exact Nn_tube r hω ((hx z hz).2.2.2.2.1 h)
    · obtain ⟨φ, h1, h2, -⟩ := (hx z hz).2.2.2.2.2 h
      obtain ⟨P, Q, hP, hQ, -, hN⟩ := Nn_arc r hω h1
      rw [h2, hN, mem_tube r, X_vec r hω, Y_vec r hω]; exact ⟨by simpa using hP, by simpa using hQ⟩
  have RT : ∀ z ∈ Omc, p b (Nn χ w b ω (xi z)) ≠ 0 ∧ Complex.I * p w (Nn χ w b ω (xi z)) = z * p b (Nn χ w b ω (xi z)) := fun z hz => by
    obtain ⟨t1, t2⟩ := TR z hz
    refine ⟨by rw [t1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hx z hz).2.2.1, ?_⟩
    rw [t2, t1, (hx z hz).2.1]; ring
  have AG : ∀ z : ℂ, z.re = 0 → 0 < z.im → sg w b (Nn χ w b ω (xi (-1 / z))) = Nn χ w b ω (xi z) := fun z h1 h2 => by
    have h0 : z ≠ 0 := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    have hz : z ∈ Omc := ⟨h0, Or.inl h1.ge⟩
    have hz' : -1 / z ∈ Omc := Q2c_inv ⟨h1.le, h2⟩
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 h0
    have n1 : z ∉ Om := fun h => by rcases h with h | h <;> linarith
    have n2 : -1 / z ∉ Om := fun h => by
      rcases h with h | h
      · rw [neg_inv_re, h1] at h; simp at h
      · rw [neg_inv_im] at h; exact absurd (div_pos h2 hns) (not_lt.2 h.le)
    obtain ⟨φ, a1, a2, -⟩ := (hx z hz).2.2.2.2.2 n1
    obtain ⟨φ', b1, b2, -⟩ := (hx _ hz').2.2.2.2.2 n2
    obtain ⟨P, Q, c1, c2, c3, c4⟩ := Nn_arc r hω a1
    obtain ⟨P', Q', d1, d2, d3, d4⟩ := Nn_arc r hω b1
    have e1 := (RT z hz).2
    have e2 := (RT _ hz').2
    rw [a2, c4] at e1
    rw [b2, d4] at e2
    rw [a2, b2, c4, d4, sg_vec r hω]
    have hzi : z = Complex.I * (z.im : ℂ) := by rw [mul_comm]; exact Complex.ext (by simp [h1]) (by simp)
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hcl : vec w b ω P' Q' ∈ closure (OBEDGE.tube M) := subset_closure ((mem_tube r).2 (by rw [X_vec r hω, Y_vec r hω]; exact ⟨by simpa using d1, by simpa using d2⟩))
    have s1 := p_sg r hω hp hcl
    have s2 := p_sg' r hω hp hcl
    rw [sg_vec r hω] at s1 s2
    have g1 : p w (vec w b ω P Q) = (z.im : ℂ) * p b (vec w b ω P Q) := by
      apply mul_left_cancel₀ Complex.I_ne_zero; rw [e1]; nth_rewrite 1 [hzi]; ring
    have g2 : p w (vec w b ω Q' P') = (z.im : ℂ) * p b (vec w b ω Q' P') := by
      rw [s1, s2]
      have hz2 : z * (-1 / z) = -1 := mul_div_cancel₀ _ h0
      have : z * (Complex.I * p w (vec w b ω P' Q')) = -p b (vec w b ω P' Q') := by rw [e2, ← mul_assoc, hz2]; ring
      rw [hzi] at this
      linear_combination this - ((z.im : ℂ) * p w (vec w b ω P' Q')) * hI
    obtain ⟨f1, f2⟩ := real_uniq r hω hp T d2 d1 c1 c2 (by rw [mul_comm, d3, c3]) g2 g1
    rw [f1, f2]
  let n : ℂ → B → ℂ := fun z => if z ∈ Omc then Nn χ w b ω (xi z) else sg w b (Nn χ w b ω (xi (-1 / z)))
  have nA : ∀ z ∈ Omc, n z = Nn χ w b ω (xi z) := fun z hz => ite_eq_left hz
  have nB : ∀ z ∈ Q2c, n z = sg w b (Nn χ w b ω (xi (-1 / z))) := fun z hz => by
    by_cases h : z ∈ Omc
    · rw [nA z h]
      have h1 : z.re = 0 := le_antisymm hz.1 (h.2.resolve_right (not_lt.2 hz.2.le))
      exact (AG z h1 hz.2).symm
    · exact ite_eq_right h
  have cN : ContinuousOn (fun z => Nn χ w b ω (xi z)) Omc := (br_contN (χ := χ) (w := w) (b := b) (ω := ω)).comp xc K
  have cA : ContinuousOn n Omc := cN.congr nA
  have cB : ContinuousOn n Q2c := by
    have h1 : ContinuousOn (fun z : ℂ => -1 / z) Q2c := continuousOn_const.div continuousOn_id fun z hz h => by rw [h] at hz; exact lt_irrefl _ hz.2
    exact ((sg w b).continuous.comp_continuousOn (cN.comp h1 fun z hz => Q2c_inv hz)).congr nB
  have clA : IsClosed ({z : ℂ | 0 ≤ z.re} ∪ {z | z.im ≤ 0}) := (isClosed_le continuous_const Complex.continuous_re).union (isClosed_le Complex.continuous_im continuous_const)
  have clB : IsClosed ({z : ℂ | z.re ≤ 0} ∩ {z | 0 ≤ z.im}) := (isClosed_le Complex.continuous_re continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have hcont : ContinuousOn n Complex.slitPlane := by
    intro z hz
    refine ContinuousWithinAt.mono ?_ slit_cover
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : z ∈ Omc
      · exact cA z h
      · refine continuousWithinAt_of_notMem_closure fun h1 => h ?_
        have h2 := closure_minimal (fun y (hy : y ∈ Omc) => (hy.2.imp id le_of_lt : y ∈ {z : ℂ | 0 ≤ z.re} ∪ {z | z.im ≤ 0})) clA h1
        refine ⟨Complex.slitPlane_ne_zero hz, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · rcases hz with h3 | h3
          · exact Or.inl h3.le
          · exact Or.inr (lt_of_le_of_ne h2 h3)
    · by_cases h : z ∈ Q2c
      · exact cB z h
      · refine continuousWithinAt_of_notMem_closure fun h1 => h ?_
        have h2 := closure_minimal (fun y (hy : y ∈ Q2c) => (⟨hy.1, hy.2.le⟩ : y ∈ {z : ℂ | z.re ≤ 0} ∩ {z | 0 ≤ z.im})) clB h1
        refine ⟨h2.1, lt_of_le_of_ne h2.2 fun h3 => ?_⟩
        rcases hz with h4 | h4
        · exact absurd h2.1 (not_le.2 h4)
        · exact h4 h3.symm
  have lowOm : ∀ z : ℂ, z.im < 0 → z ∈ Om ∧ z ∈ Omc := fun z hz => ⟨Or.inr hz, Om_sub (Or.inr hz)⟩
  have hrat : ∀ z ∈ Complex.slitPlane, p b (n z) ≠ 0 ∧ Complex.I * p w (n z) = z * p b (n z) := fun z hz => by
    rcases slit_cover hz with h | h
    · rw [nA z h]; exact RT z h
    · rw [nB z h]
      have h0 := Complex.slitPlane_ne_zero hz
      have h1 := Q2c_inv h
      obtain ⟨a1, a2⟩ := RT _ h1
      have hcl := subset_closure (TB _ h1)
      rw [p_sg r hω hp hcl, p_sg' r hω hp hcl]
      have hz2 : z * (-1 / z) = -1 := mul_div_cancel₀ _ h0
      constructor
      · intro h2; rw [h2, mul_zero] at a2
        exact (mul_ne_zero h1.1 a1) a2.symm
      · have a3 : z * (Complex.I * p w (Nn χ w b ω (xi (-1 / z)))) = -p b (Nn χ w b ω (xi (-1 / z))) := by rw [a2, ← mul_assoc, hz2]; ring
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination Complex.I * a3 - (z * p w (Nn χ w b ω (xi (-1 / z)))) * hI
  have hC : ∀ z ∈ Omc, xi z = 0 → z = -η := fun z hz h => by
    have a := hx z hz
    rw [h] at a
    have h1 := C1_q (C₀ := C₀) (C₁ := C₁) (hm3 r) 0
    rw [T.H.z1, a.2.1] at h1
    have h2 : (1 + η⁻¹ * z) * qB χ.order C₀ C₁ 0 = 0 := by linear_combination -h1
    have h3 := (mul_eq_zero.1 h2).resolve_right a.2.2.1
    linear_combination η * h3 - z * hη0
  refine ⟨n, xi, fun z => qB χ.order C₀ C₁ (xi z), ⟨hcont, fun z hz => ?_, hrat, fun z hz => ?_, fun y hy => ?_, xc.mono fun z hz => (lowOm z hz).2, fun z hz => ?_, ?_, fun z hz h => ?_⟩⟩
  · rcases slit_cover hz with h | h
    · rw [nA z h]; exact TB z h
    · rw [nB z h]; exact (sg_tube r).2 (TB _ (Q2c_inv h))
  ·
    have h0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ hz
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 h0
    rcases le_total z.re 0 with h | h
    · rw [nB z ⟨h, hz⟩, sg_sg, nA _ (Q2c_inv ⟨h, hz⟩)]
    · have h1 : -1 / z ∈ Q2c := ⟨by rw [neg_inv_re]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h) hns.le, by rw [neg_inv_im]; exact div_pos hz hns⟩
      rw [nB _ h1, nA z ⟨h0, Or.inl h⟩]
      congr 3
      field_simp
  ·
    have h1 : Complex.I * (y : ℂ) ∈ Omc := ⟨mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy.ne'), Or.inl (by simp)⟩
    have h2 : Complex.I * (y : ℂ) ∉ Om := fun h => by
      rcases h with h | h
      · simp at h
      · simp at h; linarith
    obtain ⟨φ, a1, a2, -⟩ := (hx _ h1).2.2.2.2.2 h2
    obtain ⟨P, Q, c1, c2, c3, c4⟩ := Nn_arc r hω a1
    obtain ⟨U, V, b1, b2, -, -, b5, -⟩ := p_real r hω hp c1.le c2.le
    exact ⟨U, b5 c1, by rw [nA _ h1, a2, c4, b1]⟩
  ·
    obtain ⟨h1, h2⟩ := lowOm z hz
    have hcc : ((cc χ.order : ℝ) : ℂ) = η + η⁻¹ := eta_cc _
    have him : (z + cc χ.order).im = z.im := by simp
    have hne : z + cc χ.order ≠ 0 := fun h => by rw [h] at him; simp at him; linarith
    have hg : (-1 / (z + cc χ.order)).im < 0 := by rw [neg_inv_im, him]; exact div_neg_of_neg_of_pos hz (Complex.normSq_pos.2 hne)
    obtain ⟨g1, g2⟩ := lowOm _ hg
    obtain ⟨k1, k2, -⟩ := hx _ g2
    set x' := xi (-1 / (z + cc χ.order)) with hx'
    have R0 := T.H.r0 x' k1
    have R1 := T.H.r1 x' k1
    have hd := dd_ne (hm3 r)
    have q1 : qB χ.order C₀ C₁ (η⁻¹ ^ 2 * x') = -η⁻¹ * qW χ.order C₀ C₁ x' := by
      unfold qB qW; rw [R0, R1, div_eq_iff hd, ← mul_div_assoc, div_mul_cancel₀ _ hd]
      linear_combination (η⁻¹ * C₁ x') * hη0
    have q2 : qW χ.order C₀ C₁ (η⁻¹ ^ 2 * x') = η⁻¹ * (qB χ.order C₀ C₁ x' + cc χ.order * qW χ.order C₀ C₁ x') := by
      unfold qB qW; rw [R0, R1, hcc, div_eq_iff hd, ← mul_div_assoc, ← add_div, ← mul_div_assoc, div_mul_cancel₀ _ hd]
      linear_combination (-(C₀ x')) * hη0
    have e1 : xi z = η⁻¹ ^ 2 * x' := by
      refine ((hx z h2).2.2.2.1 _ (by rw [norm_mul, q_norm, one_mul]; exact k1) ?_).symm
      rw [q1, q2, k2]
      field_simp
      ring
    refine ⟨(hx z h2).2.2.2.2.1 h1, nA z h2, by rw [nA z h2]; exact (TR z h2).1, e1, ?_⟩
    show qB χ.order C₀ C₁ (xi z) = _
    rw [e1, q1, k2]
  ·
    have h1 : (-η).im < 0 := by rw [Complex.neg_im, eta_imm]; linarith
    refine ((hx _ (lowOm _ h1).2).2.2.2.1 0 (by simp) ?_).symm
    have h2 := C1_q (C₀ := C₀) (C₁ := C₁) (hm3 r) 0
    rw [T.H.z1] at h2
    linear_combination (-η) * h2 - (qW χ.order C₀ C₁ 0) * hη0
  ·
    have key : ∀ x, zpL χ w b (Nn χ w b ω x) * zmL χ w b (Nn χ w b ω x) = 0 → x = 0 := fun x h => by
      unfold Nn at h
      rw [map_smul, map_smul, br, zp_pq r hω, zm_pq r hω, smul_eq_mul, smul_eq_mul, mul_one] at h
      have h3 := Complex.exp_ne_zero (lg χ.order x)
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left h3)).resolve_left h3
    rcases slit_cover hz with h1 | h1
    · rw [nA z h1] at h; exact hC z h1 (key _ h)
    · exfalso
      rw [nB z h1] at h
      have h2 : ∀ y : B → ℂ, zpL χ w b (sg w b y) * zmL χ w b (sg w b y) = zpL χ w b y * zmL χ w b y := fun y => by
        rw [zp_app, zm_app, zp_app, zm_app, X_sg r, Y_sg r]
        linear_combination (Xc M b y ^ 2 - Xc M w y ^ 2) * hη0
      rw [h2] at h
      have h3 := hC _ (Q2c_inv h1) (key _ h)
      have h4 := congrArg Complex.im h3
      rw [neg_inv_im, Complex.neg_im, eta_imm] at h4
      have h0 := Complex.slitPlane_ne_zero hz
      have := div_pos h1.2 (Complex.normSq_pos.2 h0)
      linarith

end Two

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

/-- two continuous logarithms of one function on a connected set that agree at one point are equal -/
theorem log_uniq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f g : X → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) (h : ∀ x ∈ S, Complex.exp (f x) = Complex.exp (g x))
    {a : X} (ha : a ∈ S) (hfg : f a = g a) : Set.EqOn f g S :=
  Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hS hf hg (fun x hx => Subtype.ext (h x hx)) ha hfg

/-- a continuous function without zeros on the slit plane has a continuous logarithm -/
theorem log_ex {g : ℂ → ℂ} (hg : ContinuousOn g Complex.slitPlane) (h0 : ∀ u ∈ Complex.slitPlane, g u ≠ 0) {a l : ℂ} (ha : a ∈ Complex.slitPlane) (hl : Complex.exp l = g a) :
    ∃ La : ℂ → ℂ, ContinuousOn La Complex.slitPlane ∧ (∀ u ∈ Complex.slitPlane, Complex.exp (La u) = g u) ∧ La a = l := by
  classical
  have hsc : StarConvex ℝ (1 : ℂ) Complex.slitPlane := Complex.starConvex_one_slitPlane
  have : ContractibleSpace Complex.slitPlane := hsc.contractibleSpace ⟨1, Complex.one_mem_slitPlane⟩
  have : LocallyPathConnectedSpace Complex.slitPlane := Complex.isOpen_slitPlane.locallyPathConnectedSpace
  let f : C(Complex.slitPlane, {z : ℂ // z ≠ 0}) := ⟨fun u => ⟨g u.1, h0 u.1 u.2⟩, (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩
  obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f ⟨a, ha⟩ l (Subtype.ext hl)
  have hd : ∀ u : Complex.slitPlane, (fun u : ℂ => if h : u ∈ Complex.slitPlane then F ⟨u, h⟩ else 0) u.1 = F u := fun u => dite_eq_left u.2
  refine ⟨fun u => if h : u ∈ Complex.slitPlane then F ⟨u, h⟩ else 0, ?_, fun u hu => ?_, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (F.continuous.congr fun u => (hd u).symm)
  · rw [hd ⟨u, hu⟩]; exact congrArg Subtype.val (congrFun hF2 ⟨u, hu⟩)
  · rw [hd ⟨a, ha⟩]; exact hF1

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "δ" => dd (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

/-- `La` is the continuous logarithm of `p_b ∘ n` that is real at `u = i` -/
structure LogN (w b : B) (p : B → (B → ℂ) → ℂ) (n : ℂ → B → ℂ) (La : ℂ → ℂ) : Prop where
  cont : ContinuousOn La Complex.slitPlane
  exp : ∀ u ∈ Complex.slitPlane, Complex.exp (La u) = p b (n u)
  real : (La Complex.I).im = 0

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

variable {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

variable {n : ℂ → B → ℂ} {xi A : ℂ → ℂ} (N : NMap χ w b ω p n xi A)

include r hω hp N

theorem logn_ex : ∃ La, LogN w b p n La := by
  obtain ⟨U, hU, hU'⟩ := N.real 1 one_pos
  rw [Complex.ofReal_one, mul_one] at hU'
  have hc : ContinuousOn (fun u => p b (n u)) Complex.slitPlane := fun u hu =>
    ((hp.1 b).1 _ (N.tube u hu)).1.continuousAt.comp_continuousWithinAt (N.cont u hu)
  obtain ⟨La, h1, h2, h3⟩ := log_ex hc (fun u hu => (N.ratio u hu).1) (a := Complex.I) (l := ((Real.log U : ℝ) : ℂ)) (Or.inr (by simp)) (by
    show _ = p b (n Complex.I); rw [hU', ← Complex.ofReal_exp, Real.exp_log hU])
  exact ⟨La, h1, h2, by rw [h3, Complex.ofReal_im]⟩

variable {La : ℂ → ℂ} (L : LogN w b p n La)

include L

end Two

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube)

open REDUCE (TFrame frame_scale sol_scale)

open CLMAXI (IsFrame rv rv_emb)

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem reg_smul {c : ℂ} (hc : c ≠ 0) {z : B → ℂ} (hz : z ∈ LINEZ.RegC cs) : c • z ∈ LINEZ.RegC cs := fun u hu => by
  rw [map_smul]; exact smul_ne_zero hc (hz u hu)

theorem reg_open : IsOpen (LINEZ.RegC cs) := by
  have : LINEZ.RegC cs = Set.range (rv cs) := by
    ext z
    constructor
    · intro hz
      obtain ⟨e, he⟩ := (vcH cs).surjective z
      have he' : vc cs e = z := he
      exact ⟨⟨e, (LINEZ.regC_iff cs e).1 (by rw [he']; exact hz)⟩, he'⟩
    · rintro ⟨e, rfl⟩; exact (LINEZ.regC_iff cs _).2 e.2
  rw [this]; exact rv_emb.isOpen_range

theorem lif_contR (e₀ : Reg cs) {z : B → ℂ} (hz : z ∈ LINEZ.RegC cs) : ContinuousAt (lif cs e₀) z := by
  rw [rv_emb.isInducing.continuousAt_iff]
  refine continuousAt_id.congr ?_
  filter_upwards [reg_open.mem_nhds hz] with y hy
  exact (lif_vc cs e₀ hy).symm

/-- `n` solutions near `z` with independent gradients at `z` -/
def Fr (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : (B → ℂ) → B → ℂ) (z : B → ℂ) : Prop := (∀ i, IsSol cs χ (fun z => g z i) z) ∧ (fderiv ℂ g z).IsInvertible

theorem fr_lif (e₀ : Reg cs) {g : (B → ℂ) → B → ℂ} {z : B → ℂ} (hz : z ∈ LINEZ.RegC cs) : IsFrame cs χ g (lif cs e₀ z) ↔ Fr cs χ g z := by
  unfold IsFrame Fr; rw [lif_vc cs e₀ hz]

end Gen

end CLRK2HOL

end

section

open Topology Filter

namespace CLRK2HOL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH

open REDUCE (TFrame HP)

open COVERTUBE (IsTube0 OneFibre)

open FANCHAR (Lists)

/-- two nodes with a bond at least 3 are an irreducible diagram -/
theorem irr_two {B : Type} {M : CoxeterMatrix B} {a b : B} (hab : a ≠ b) (hall : ∀ i, i = a ∨ i = b) (h3 : 3 ≤ M a b) : IsIrreducible M := by
  have hadj : (F16.coxeterGraph M).Adj a b := ⟨hab, by omega⟩
  have hne : Nonempty B := ⟨a⟩
  refine ⟨hne, ⟨fun i j => ?_⟩⟩
  rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

theorem card_of {B : Type} [Fintype B] [DecidableEq B] {a b : B} (hab : a ≠ b) (hall : ∀ i, i = a ∨ i = b) : Fintype.card B = 2 := by
  have h : (Finset.univ : Finset B) = {a, b} := Finset.ext fun i => by simpa using hall i
  rw [← Finset.card_univ, h, Finset.card_pair hab]

end CLRK2HOL

end
