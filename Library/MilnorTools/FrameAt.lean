/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TwoOfCos

@[expose] public section

/-!
# The base lift near an end

HAND PROOF. Let `col` be a colour. Near a point of the open face of the chamber where the root forms
of the colour `col` vanish, a normal form of the solutions is given: coordinates `Φ` in which the
edge basis is a function `Vt` of parameters `t`, with `Φ = ψ(t)` and `ψ` exponential in the `t_k` of
the colour `col`. (1) Local inverse. `Φ` has an analytic inverse `g` near a point of the face
(`inv_ex`), and at `g(ψ(t))` the functions of the normal form are a frame with the values `Vt(t)`
(`frame_at`). (2) The formula (`lift_eq`). Let `x(v, s)` be the base lift over the strip, `v > 0`,
and `w_j = v_j/c_j` the values scaled by the constants of the lift. In `ψ(εs + log w)` the number
`εs + log w_j` stands at the nodes of the colour `col` only; at the other nodes the entry is `w_j`.
Near the face, for `s = iθ` with `|θ| < (m+1)π/2`, we have `x(v, s) = e^(νs/κ) g(ψ(εs + log w))`,
with `(ν, ε) = (0, 1)` for one colour and `(1, -1)` for the other. Both sides are lifts of the same
family over a convex set. For real `s` both are real chamber points with the same values, so they
are equal there, and by the uniqueness of lifts they are equal everywhere. (3) Arguments (`arg_z`).
At the point `F(w, θ) = g(ψ(iθ + log w))` the simple root form of a node of the colour `col` has the
argument `δ + θ/(m+1)`, and at the other nodes the argument `δ`, with `|δ|` as small as we want. The
point `F(w, θ)` is continuous also at values `w_j = 0` of the colour `col`, where the root form is
0. `core` collects (2) and (3). (4) The end (`unitProof_END`). Let `a = πm/(2(m+1))` and `e =
πm/(2κ)`; then `e ≤ a` because `m + 1 ≤ κ`. Along the segment from 0 to the centre `± iπm/2` of the
strip, the angle of each simple root form, also after the additional turns that the statement
permits, is at most `a + |δ|` (`ang_bd`, `ang_bd2`; the cases of the colour and the sign). For `|δ|
< π/(4(m+1))` this is less than `π/2`. So the root forms have positive real part and stay in the
fixed sector of the statement. By the continuity of `F` the lift at the centre has a limit when some
values of the colour `col` go to 0; there the root forms of these nodes are 0, and the others have
positive real part.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. In `UNIT_END` the level `m` is odd, and the real form, the base lift and its normal
data are hypotheses.
-/


set_option maxHeartbeats 1000000

section

open Topology Filter

namespace ENDSEC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open OBEDGE (tube re2c oCh cCh)

open SOLM (IsSolm)

open ORTHM (IsFramem IsEdgeBasism)

open HREALM (EBm)

open CLORTH (PP)

open CLENDS (Vt Kc Face al mem_Kc Face_al inv_of_ker vc_ker)

open ENDSM

section Loc

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

variable (N : NFm cs χ m c p d u H)

include N

/-- the local inverse of `Φ` at a point of the open face, with a given neighbourhood -/
theorem inv_ex (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) (E : EBm cs χ m ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ c) {U : Set (B → ℂ)} (hU : U ∈ 𝓝 (re2c x₀)) :
    ∃ (O : Set (B → ℂ)) (g : (B → ℂ) → B → ℂ) (ε : ℝ), 0 < ε ∧ IsOpen O ∧ (fun j => ((PP p x₀ j : ℝ) : ℂ)) ∈ O ∧
      (∀ y ∈ O, AnalyticAt ℂ g y ∧ g y ∈ CLENDS.Gd cs χ c u ∧ g y ∈ U ∧ Phm χ m c d u H (g y) = y) ∧
      ∀ x ∈ cCh M, (∀ j, |PP p x j - PP p x₀ j| < ε) → re2c x ∈ CLENDS.Gd cs χ c u ∧ g (Phm χ m c d u H (re2c x)) = re2c x := by
  have hG := face_Gd cs χ c N hm hM hω E hx
  obtain ⟨e, he, hs, ha⟩ := CLORTH.loc_inv (ph_an cs χ c N hG) (ph_inv cs χ c N hm hM hω E hx)
  have hsy : e.symm (Phm χ m c d u H (re2c x₀)) = re2c x₀ := by rw [← he]; exact e.left_inv hs
  have hGn := (ENDSM.isOpen_Gd cs χ c N).mem_nhds hG
  have hO : ∀ᶠ y in 𝓝 (Phm χ m c d u H (re2c x₀)), y ∈ e.target ∧ AnalyticAt ℂ e.symm y ∧ e.symm y ∈ CLENDS.Gd cs χ c u ∧ e.symm y ∈ U :=
    Filter.Eventually.and (e.open_target.mem_nhds (by rw [← he]; exact e.map_source hs)) (ha.eventually_analyticAt.and (Filter.Eventually.and (ha.continuousAt.eventually (by rw [hsy]; exact hGn)) (ha.continuousAt.eventually (by rw [hsy]; exact hU))))
  obtain ⟨O, hO1, hO2, hO3⟩ := eventually_nhds_iff.1 hO
  have h2 : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
  obtain ⟨ε₂, hε₂, h3⟩ := PP_near cs χ hm hM hω hp hx.1 (h2.continuousAt.preimage_mem_nhds (Filter.inter_mem hGn (e.open_source.mem_nhds hs)))
  refine ⟨O, e.symm, ε₂, hε₂, hO2, by rw [← ph_face cs χ c N hm hM hω hp E hx]; exact hO3, fun y hy => ?_, fun x hxc h => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hO1 y hy
    exact ⟨a2, a3, a4, by rw [← he]; exact e.right_inv a1⟩
  · have h4 := h3 x hxc h
    exact ⟨h4.1, by rw [← he]; exact e.left_inv h4.2⟩

/-- the frame at a parameter `t` -/
theorem frame_at (E : EBm cs χ m ω p q) {O : Set (B → ℂ)} (oO : IsOpen O) {g : (B → ℂ) → B → ℂ} (hg : ∀ y ∈ O, AnalyticAt ℂ g y ∧ g y ∈ CLENDS.Gd cs χ c u ∧ Phm χ m c d u H (g y) = y) {t : B → ℂ} (ht : psm χ m c d t ∈ O)
    {e : Reg cs} (he : vc cs e.1 = g (psm χ m c d t)) :
    IsFramem cs χ m (Fgm χ m c d u H t) e ∧ ∀ᶠ t' in 𝓝 t, Fgm χ m c d u H t (g (psm χ m c d t')) = Vt χ c t' := by
  have cps : ContinuousAt (psm χ m c d) t := (ps_an cs χ c t).continuousAt
  obtain ⟨g1, g2, g3⟩ := hg _ ht
  have hZ : AnalyticAt ℂ (fun t => g (psm χ m c d t)) t := g1.comp (ps_an cs χ c t)
  have hsq : ∀ k ∈ Kc χ c, Phm χ m c d u H (g (psm χ m c d t)) k ^ (m + 1) = Complex.exp (t k) := fun k hk => by rw [g3, ps_pw cs χ c hk]
  have hev : ∀ᶠ t' in 𝓝 t, Fgm χ m c d u H t (g (psm χ m c d t')) = Vt χ c t' := by
    have h4 : ∀ᶠ t' in 𝓝 t, ∀ k ∈ Kc χ c, |(t' k - t k).im| < Real.pi := (Filter.eventually_all_finset (Kc χ c)).2 fun k hk => by
      have h5 : ContinuousAt (fun t' : B → ℂ => |(t' k - t k).im|) t := (Complex.continuous_im.comp ((continuous_apply k).sub continuous_const)).abs.continuousAt
      exact h5.eventually_lt continuousAt_const (by simp [Real.pi_pos])
    filter_upwards [h4, cps.eventually (oO.mem_nhds ht)] with t' h5 h6
    exact fg_ps cs χ c (hg _ h6).2.2 h5
  refine ⟨⟨fun i => ?_, ?_⟩, hev⟩
  · rw [he]; exact fg_sol cs χ c N E g2 hsq i
  · rw [he]
    have hfa : AnalyticAt ℂ (Fgm χ m c d u H t) (g (psm χ m c d t)) := by
      have h4 := (ph_near cs χ c N g2 hsq).self_of_nhds
      exact fg_an cs χ c N h4.1 h4.2
    have h4 : (fderiv ℂ (Fgm χ m c d u H t) (g (psm χ m c d t))).comp (fderiv ℂ (fun t => g (psm χ m c d t)) t) = fderiv ℂ (Vt χ c) t := by
      rw [← fderiv_comp t hfa.differentiableAt hZ.differentiableAt]
      exact Filter.EventuallyEq.fderiv_eq hev
    obtain ⟨L, hL⟩ := inv_of_ker (L := fderiv ℂ (fun t => g (psm χ m c d t)) t) fun w hw => (vc_ker cs χ c (t := t)).2 (by rw [← h4, ContinuousLinearMap.comp_apply, hw, map_zero])
    refine inv_of_ker fun w hw => ?_
    have h5 : fderiv ℂ (fun t => g (psm χ m c d t)) t (L.symm w) = w := by rw [← hL]; exact L.apply_symm_apply w
    have h6 : L.symm w = 0 := (vc_ker cs χ c (t := t)).2 (by rw [← h4, ContinuousLinearMap.comp_apply, h5, hw])
    rw [← h5, h6, map_zero]

/-- the values of the edge basis at a point of the tube with `Φ = ψ(t)` -/
theorem val_at {z t : B → ℂ} (hG : z ∈ CLENDS.Gd cs χ c u) (hP : Phm χ m c d u H z = psm χ m c d t) (hz : z ∈ tube M) (ht : ∀ k ∈ Kc χ c, |(t k).im| < ((m : ℝ) + 1) * Real.pi) (j : B) : p j z = Vt χ c t j := by
  have h10 : ∀ k ∈ Kc χ c, p k z = Complex.exp (t k) := fun k hk => by rw [N.pk k hk _ hz, ← ps_pw cs χ c (d := d) hk, ← hP, ph_pw cs χ c N hG hk]
  by_cases hj : j ∈ Kc χ c
  · rw [h10 j hj]; exact (ite_eq_left ((mem_Kc cs χ c).1 hj)).symm
  · rw [ph_pi cs χ c N hG hz hj, hP, ps_out cs χ c hj, sub_add, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k hk => ?_, sub_zero]
    · exact (ite_eq_right fun h => hj ((mem_Kc cs χ c).2 h)).symm
    · have h12 : (1 / ((m : ℂ) + 1) * t k).im = (t k).im / ((m : ℝ) + 1) := by
        rw [show 1 / ((m : ℂ) + 1) * t k = ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * t k by push_cast; ring, Complex.im_ofReal_mul]; ring
      have h13 : |(t k).im / ((m : ℝ) + 1)| < Real.pi := by
        have p1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [abs_div, abs_of_pos p1, div_lt_iff₀ p1, mul_comm]; exact ht k hk
      rw [abs_lt] at h13
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [← ph_log cs χ c N hG hz hk, hP, ps_in cs χ c hk, Complex.log_exp (by rw [h12]; linarith [Real.pi_pos]) (by rw [h12]; linarith [Real.pi_pos]), h10 k hk]; field_simp; ring

/-- the root form of a node of the colour `c`, from its coordinate `Φ_k = r e^(iβ)` -/
theorem arg_in {z : B → ℂ} (hG : z ∈ CLENDS.Gd cs χ c u) {k : B} (hk : k ∈ Kc χ c) {r β : ℝ} (hP : Phm χ m c d u H z k = (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) :
    al M k z = ((r * Real.exp (-(Real.log ‖u k z‖ / ((m : ℝ) + 1))) : ℝ) : ℂ) * Complex.exp (((-((u k z).arg / ((m : ℝ) + 1)) + β : ℝ) : ℂ) * Complex.I) := by
  rw [ph_in cs χ c hk] at hP
  have h1 : al M k z = (r : ℂ) * Complex.exp ((β : ℂ) * Complex.I) * Complex.exp (-(1 / ((m : ℂ) + 1) * Complex.log (u k z))) := by
    rw [← hP, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rw [h1, show Complex.log (u k z) = ((Real.log ‖u k z‖ : ℝ) : ℂ) + (((u k z).arg : ℝ) : ℂ) * Complex.I from rfl]
  push_cast
  rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; ring

end Loc

end ENDSEC

end

section

open Topology Filter

namespace ENDSEC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open OBEDGE (tube re2c oCh cCh)

open SOLM (IsSolm)

open ORTHM (IsFramem IsEdgeBasism)

open HREALM (EBm)

open CLORTH (PP)

open CLENDS (Vt Kc Face al mem_Kc Face_al inv_of_ker vc_ker sc_ex)

open JOINM

open CLBASE (Sp)

open ENDSM

open ODDPLAN (FamS Strip Orth IsLiftOn)

section Par

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (c : Bool) (d : B → B → ℝ)

/-- the coordinates `Φ` at the values `w ≥ 0` and the angle `θ` of the nodes of the colour `c` -/
noncomputable def pz (w : B → ℝ) (θ : ℝ) : B → ℂ := fun j =>
  if j ∈ Kc χ c then ((w j ^ (1 / ((m : ℝ) + 1)) : ℝ) : ℂ) * Complex.exp (((θ / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
  else (w j : ℂ) - ∑ k ∈ Kc χ c, ((d k j / (((m : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * (((w k * Real.log (w k) : ℝ) : ℂ) + ((w k * θ : ℝ) : ℂ) * Complex.I))

theorem pz_cont : Continuous fun a : (B → ℝ) × ℝ => pz χ m c d a.1 a.2 := by
  refine continuous_pi fun j => ?_
  have h1 : ∀ k, Continuous fun a : (B → ℝ) × ℝ => a.1 k := fun k => (continuous_apply k).comp continuous_fst
  have h2 : Continuous fun a : (B → ℝ) × ℝ => Complex.exp ((a.2 : ℂ) * Complex.I) := by fun_prop
  unfold pz
  by_cases hj : j ∈ Kc χ c
  · simp only [hj, ite_true]
    exact (Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (by positivity)).comp (h1 j))).mul (by fun_prop)
  · simp only [hj, ite_false]
    exact (Complex.continuous_ofReal.comp (h1 j)).sub (continuous_finsetSum _ fun k _ => continuous_const.mul (h2.mul ((Complex.continuous_ofReal.comp (Real.continuous_mul_log.comp (h1 k))).add ((Complex.continuous_ofReal.comp ((h1 k).mul continuous_snd)).mul continuous_const))))

theorem pz_zero {w : B → ℝ} (hw : ∀ k ∈ Kc χ c, w k = 0) (θ : ℝ) : pz χ m c d w θ = fun j => (w j : ℂ) := by
  funext j; unfold pz; split_ifs with hj
  · rw [hw j hj, Real.zero_rpow (by positivity)]; simp
  · rw [Finset.sum_eq_zero fun k hk => by rw [hw k hk]; simp, sub_zero]

theorem pz_ps {w : B → ℝ} (hw : ∀ k ∈ Kc χ c, 0 < w k) (θ : ℝ) : pz χ m c d w θ = psm χ m c d fun j => if χ.colour j = c then ((Real.log (w j) : ℝ) : ℂ) + (θ : ℂ) * Complex.I else (w j : ℂ) := by
  funext j
  by_cases hj : j ∈ Kc χ c
  · rw [ps_in cs χ c hj]; unfold pz; rw [ite_eq_left hj, ite_eq_left ((mem_Kc cs χ c).1 hj), Real.rpow_def_of_pos (hw j hj)]; push_cast; rw [← Complex.exp_add]; congr 1; ring
  · rw [ps_out cs χ c hj]; unfold pz; rw [ite_eq_right hj, ite_eq_right fun h => hj ((mem_Kc cs χ c).2 h)]
    congr 1; refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left ((mem_Kc cs χ c).1 hk), Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hw k hk)]; push_cast; ring

/-- the values `ψ(t)` stay in an open set `O` for all angles, if the values at the nodes of the colour `c` are small -/
theorem box_ex {w₀ : B → ℝ} (h0 : ∀ k ∈ Kc χ c, w₀ k = 0) {O : Set (B → ℂ)} (oO : IsOpen O) (hO : (fun j => (w₀ j : ℂ)) ∈ O) (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ w : B → ℝ, (∀ j, |w j - w₀ j| < η) → ∀ θ ∈ Set.Icc (-A) A, pz χ m c d w θ ∈ O := by
  have h1 : ∀ᶠ w in 𝓝 w₀, ∀ θ ∈ Set.Icc (-A) A, pz χ m c d w θ ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    have h2 : pz χ m c d w₀ θ ∈ O := by rw [pz_zero χ m c d h0]; exact hO
    exact ((pz_cont χ m c d).tendsto (w₀, θ)).eventually (oO.mem_nhds h2)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨η, hη, fun w hw => h2 ((dist_pi_lt_iff hη).2 fun j => by rw [Real.dist_eq]; exact hw j)⟩

theorem tc_pz (ε : ℝ) {w : B → ℝ} (hw : ∀ j, 0 < w j) (s : ℂ) : psm χ m c d (Tc χ c ε (w, s)) = pz χ m c d (fun j => if χ.colour j = c then Real.exp (ε * s.re) * w j else w j) (ε * s.im) := by
  rw [pz_ps]
  · congr 1; funext j; simp only [Tc]; split_ifs with h
    · rw [Real.log_mul (Real.exp_pos _).ne' (hw j).ne', Real.log_exp]; apply Complex.ext <;> simp
    · rfl
  · intro k hk; simp only [(mem_Kc cs χ c).1 hk, ite_true]; exact mul_pos (Real.exp_pos _) (hw k)

/-- the family, from the parameters at the colour `c` -/
theorem fam_c {ν ε : ℝ} (h : (c = true ∧ ν = 0 ∧ ε = 1) ∨ (c = false ∧ ν = 1 ∧ ε = -1)) {w : B → ℝ} (hw : ∀ j, 0 < w j) (s : ℂ) (j : B) : Complex.exp (ν * s) * Vt χ c (Tc χ c ε (w, s)) j = FamS χ (w, s) j := by
  unfold Vt Tc FamS
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · by_cases hj : χ.colour j = true
    · simp only [hj, ite_true]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hw j)]; simp
    · simp only [hj, ite_false]; simp
  · by_cases hj : χ.colour j = true
    · simp only [hj, ite_true, Bool.true_eq_false, ite_false]; simp
    · have hj' : χ.colour j = false := by simpa using hj
      simp only [hj', ite_true, Bool.false_eq_true, ite_false]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hw j), ← mul_assoc, ← Complex.exp_add]; simp

end Par

section Spr

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)

include χ in
theorem sp_diag {D : B → ℂ} (hD : ∀ j, D j ≠ 0) (v : B → ℝ) : Sp (fun v : B → ℝ => fun j => D j * (v j : ℂ)) v := by
  intro T hT w
  let L : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.pi fun j => D j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j
  let L' : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.pi fun j => (D j)⁻¹ • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j
  have hL : ∀ y j, L y j = D j * y j := fun y j => rfl
  have hL' : ∀ y j, L' y j = (D j)⁻¹ * y j := fun y j => rfl
  have e1 : ∀ y, L (L' y) = y := fun y => by funext j; rw [hL, hL', ← mul_assoc, mul_inv_cancel₀ (hD j), one_mul]
  have e2 : ∀ y, L' (L y) = y := fun y => by funext j; rw [hL', hL, ← mul_assoc, inv_mul_cancel₀ (hD j), one_mul]
  have eq : ∀ v' : B → ℝ, CLJOIN.Qb χ (v', (1 : ℂ)) = fun j => (v' j : ℂ) := fun v' => by funext j; unfold CLJOIN.Qb; simp
  have h1 := CLBASE.sp_v (χ := χ) (one_ne_zero (α := ℂ)) v (L'.comp (T.comp L)) (by
    filter_upwards [hT] with v' hv'
    rw [eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have : L (fun j => (v' j : ℂ)) = fun j => D j * (v' j : ℂ) := rfl
    rw [this, hv', ← this, e2])
  have h2 := h1 (L' w)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1] at h2
  have h3 := congrArg L h2
  rwa [e1, e1] at h3

/-- the family `c_j⁻¹ FamS(v, s)_j` spreads at each point -/
theorem sp_fam {cc : B → ℝ} (hc : ∀ j, 0 < cc j) (a : (B → ℝ) × ℂ) : Sp (fun a j => ((cc j : ℂ))⁻¹ * FamS χ a j) a := by
  refine BASEM.sp_comp (q := fun a j => ((cc j : ℂ))⁻¹ * FamS χ a j) (f := fun v : B → ℝ => (v, a.2)) (z := a.1) (by fun_prop) ?_
  have h := sp_diag χ (D := fun j => ((cc j : ℂ))⁻¹ * (if χ.colour j = true then Complex.exp a.2 else 1)) (fun j => mul_ne_zero (inv_ne_zero (by exact_mod_cast (hc j).ne')) (by split_ifs; exacts [Complex.exp_ne_zero _, one_ne_zero])) a.1
  have e : ((fun a j => ((cc j : ℂ))⁻¹ * FamS χ a j) ∘ fun v : B → ℝ => (v, a.2)) = fun v : B → ℝ => fun j => ((cc j : ℂ))⁻¹ * (if χ.colour j = true then Complex.exp a.2 else 1) * (v j : ℂ) := by
    funext v j
    show ((cc j : ℂ))⁻¹ * FamS χ (v, a.2) j = _
    unfold FamS; split_ifs <;> simp [mul_assoc]
  rw [e]; exact h

end Spr

end ENDSEC

end

section

open Topology Filter

namespace ENDSEC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open OBEDGE (tube re2c oCh cCh)

open SOLM (IsSolm)

open ORTHM (IsFramem IsEdgeBasism)

open HREALM (EBm)

open CLORTH (PP)

open CLENDS (Vt Kc Face al mem_Kc Face_al inv_of_ker vc_ker sc_ex)

open JOINM

open CLBASE (Sp)

open ENDSM

open ODDPLAN (FamS Strip Orth IsLiftOn)

section Lift

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) {m : ℕ}

theorem sp_slice {cc : B → ℝ} (hc : ∀ j, 0 < cc j) (v : B → ℝ) (s : ℂ) : Sp ((fun (a : (B → ℝ) × ℂ) j => ((cc j : ℂ))⁻¹ * FamS χ a j) ∘ fun v : B → ℝ => (v, s)) v := by
  have h := sp_diag χ (D := fun j => ((cc j : ℂ))⁻¹ * (if χ.colour j = true then Complex.exp s else 1)) (fun j => mul_ne_zero (inv_ne_zero (by exact_mod_cast (hc j).ne')) (by split_ifs; exacts [Complex.exp_ne_zero _, one_ne_zero])) v
  have e : ((fun (a : (B → ℝ) × ℂ) j => ((cc j : ℂ))⁻¹ * FamS χ a j) ∘ fun v : B → ℝ => (v, s)) = fun v : B → ℝ => fun j => ((cc j : ℂ))⁻¹ * (if χ.colour j = true then Complex.exp s else 1) * (v j : ℂ) := by
    funext v j
    show ((cc j : ℂ))⁻¹ * FamS χ (v, s) j = _
    unfold FamS; split_ifs <;> simp [mul_assoc]
  rw [e]; exact h

theorem cvx {x y w r t t' : ℝ} (hx : |x - w| < r) (hy : |y - w| < r) (ht : 0 ≤ t) (ht' : 0 ≤ t') (h : t + t' = 1) : |t * x + t' * y - w| < r := by
  have := (convex_ball w r) (Metric.mem_ball.2 (show dist x w < r by rwa [Real.dist_eq])) (Metric.mem_ball.2 (show dist y w < r by rwa [Real.dist_eq])) ht ht' h
  rwa [Metric.mem_ball, Real.dist_eq, smul_eq_mul, smul_eq_mul] at this

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

variable (N : NFm cs χ m c p d u H)

include N

/-- **the base lift near an end, in the normal form**: `x(v, s) = e^(ν s/κ) g(ψ(ε s + log w))`, `w = v/c` -/
theorem lift_eq (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) (E : EBm cs χ m ω p q) {cc : B → ℝ} (hc : ∀ j, 0 < cc j) {x : (B → ℝ) × ℂ → Reg cs}
    (hx : IsLiftOn cs χ m (FamS χ) (Orth B ×ˢ Strip m) x) (hr : ∀ v ∈ Orth B, ∀ s : ℝ, ∃ y ∈ oCh M, vc cs (x (v, (s : ℂ))).1 = re2c y ∧ ∀ j, (cc j : ℂ) * p j (re2c y) = FamS χ (v, (s : ℂ)) j)
    {w₀ : B → ℝ} (h0 : ∀ k ∈ Kc χ c, w₀ k = 0) {O : Set (B → ℂ)} {g : (B → ℂ) → B → ℂ} {ε₂ : ℝ} (oO : IsOpen O) (hg : ∀ y ∈ O, AnalyticAt ℂ g y ∧ g y ∈ CLENDS.Gd cs χ c u ∧ Phm χ m c d u H (g y) = y)
    (hre : ∀ x ∈ cCh M, (∀ j, |PP p x j - w₀ j| < ε₂) → re2c x ∈ CLENDS.Gd cs χ c u ∧ g (Phm χ m c d u H (re2c x)) = re2c x)
    {η : ℝ} (hη : 0 < η) (hηε : η ≤ ε₂) (hbox : ∀ w : B → ℝ, (∀ j, |w j - w₀ j| < η) → ∀ θ ∈ Set.Icc (-(((m : ℝ) + 1) * Real.pi / 2)) (((m : ℝ) + 1) * Real.pi / 2), pz χ m c d w θ ∈ O)
    {ν ε : ℝ} (hνε : (c = true ∧ ν = 0 ∧ ε = 1) ∨ (c = false ∧ ν = 1 ∧ ε = -1))
    {v : B → ℝ} (hv : v ∈ Orth B) (hvw : ∀ j, |(cc j)⁻¹ * v j - w₀ j| < η / 2) {s : ℂ} (hs : s.re = 0) (hs' : |s.im| < ((m : ℝ) + 1) * Real.pi / 2) :
    vc cs (x (v, s)).1 = Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * (ν * s)) • g (psm χ m c d (Tc χ c ε (fun j => (cc j)⁻¹ * v j, s))) := by
  classical
  have p0 := Real.pi_pos
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hε : |ε| = 1 := by rcases hνε with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] <;> norm_num
  let wv : (B → ℝ) → B → ℝ := fun v j => (cc j)⁻¹ * v j
  have wvc : Continuous wv := continuous_pi fun j => continuous_const.mul (continuous_apply j)
  have wvp : ∀ v : B → ℝ, (∀ j, 0 < v j) → ∀ j, 0 < wv v j := fun v h j => mul_pos (inv_pos.2 (hc j)) (h j)
  let S : Set ((B → ℝ) × ℂ) := {a | (∀ j, 0 < a.1 j ∧ |wv a.1 j - w₀ j| < η / 2) ∧ |a.2.re| < Real.log 2 ∧ |a.2.im| < ((m : ℝ) + 1) * Real.pi / 2}
  have oS : IsOpen S := by
    have e : S = (⋂ j, {a : (B → ℝ) × ℂ | 0 < a.1 j ∧ |wv a.1 j - w₀ j| < η / 2}) ∩ {a | |a.2.re| < Real.log 2 ∧ |a.2.im| < ((m : ℝ) + 1) * Real.pi / 2} := by ext a; simp [S]
    rw [e]
    refine (isOpen_iInter_of_finite fun j => ?_).inter ?_
    · have a1 : IsOpen {a : (B → ℝ) × ℂ | 0 < a.1 j} := isOpen_lt continuous_const ((continuous_apply j).comp continuous_fst)
      have a2 : Continuous fun a : (B → ℝ) × ℂ => |wv a.1 j - w₀ j| := (((continuous_apply j).comp (wvc.comp continuous_fst)).sub continuous_const).abs
      exact a1.inter (isOpen_lt a2 continuous_const)
    · have a1 : IsOpen {a : (B → ℝ) × ℂ | |a.2.re| < Real.log 2} := isOpen_lt (by fun_prop) continuous_const
      have a2 : IsOpen {a : (B → ℝ) × ℂ | |a.2.im| < ((m : ℝ) + 1) * Real.pi / 2} := isOpen_lt (by fun_prop) continuous_const
      exact a1.inter a2
  have cS : Convex ℝ S := by
    intro a ha b hb t t' ht ht' htt
    refine ⟨fun j => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (convex_Ioi (0 : ℝ)) (ha.1 j).1 (hb.1 j).1 ht ht' htt
    · have := cvx (ha.1 j).2 (hb.1 j).2 ht ht' htt
      have e : wv (t • a + t' • b).1 j = t * wv a.1 j + t' * wv b.1 j := by show (cc j)⁻¹ * (t * a.1 j + t' * b.1 j) = t * ((cc j)⁻¹ * a.1 j) + t' * ((cc j)⁻¹ * b.1 j); ring
      rwa [e]
    · have := cvx (w := 0) (by simpa using ha.2.1) (by simpa using hb.2.1) ht ht' htt
      have e : (t • a + t' • b).2.re = t * a.2.re + t' * b.2.re := by simp
      rw [e]; simpa using this
    · have := cvx (w := 0) (by simpa using ha.2.2) (by simpa using hb.2.2) ht ht' htt
      have e : (t • a + t' • b).2.im = t * a.2.im + t' * b.2.im := by simp
      rw [e]; simpa using this
  have hT : ∀ a ∈ S, psm χ m c d (Tc χ c ε (wv a.1, a.2)) ∈ O := fun a ha => by
    rw [tc_pz χ m c d ε (wvp _ fun j => (ha.1 j).1)]
    refine hbox _ (fun j => ?_) _ ?_
    · split_ifs with hj
      · have h1 := (ha.1 j).2
        rw [h0 j ((mem_Kc cs χ c).2 hj), sub_zero] at h1 ⊢
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h2 : Real.exp (ε * a.2.re) < 2 := by
          rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
          refine Real.exp_lt_exp.2 ((le_abs_self _).trans_lt ?_)
          rw [abs_mul, hε, one_mul]; exact ha.2.1
        have h3 := abs_nonneg (wv a.1 j)
        have h4 := Real.exp_pos (ε * a.2.re)
        nlinarith
      · linarith [(ha.1 j).2]
    · refine abs_le.1 ?_
      rw [abs_mul, hε, one_mul]; exact ha.2.2.le
  have hreg : ∀ t : B → ℂ, psm χ m c d t ∈ O → ∃ e : Reg cs, vc cs e.1 = g (psm χ m c d t) := fun t ht =>
    CLRFUNIQ.reg_of cs (gd_reg cs χ c N (hg _ ht).2.1 fun k hk => by rw [(hg _ ht).2.2, ps_in cs χ c hk]; exact Complex.exp_ne_zero _)
  let X : (B → ℂ) → Reg cs := fun t => if ht : psm χ m c d t ∈ O then (hreg t ht).choose else x (v, s)
  have hX : ∀ t, psm χ m c d t ∈ O → vc cs (X t).1 = g (psm χ m c d t) := fun t ht => by
    show vc cs (dite _ _ _ : Reg cs).1 = _
    rw [dite_eq_left ht]; exact (hreg t ht).choose_spec
  choose sc hsc using sc_ex cs
  let r : ℂ := 2 / ((m : ℂ) * (χ.order : ℂ) + 2)
  let P : (B → ℝ) × ℂ → B → ℂ := fun a => Tc χ c ε (wv a.1, a.2)
  let Y : (B → ℝ) × ℂ → Reg cs := fun a => sc (r * (ν * a.2)) (X (P a))
  have hY : ∀ a, vc cs (Y a).1 = Complex.exp (r * (ν * a.2)) • vc cs (X (P a)).1 := fun a => hsc _ _
  have Pc : ∀ a ∈ S, ContinuousAt P a := fun a ha =>
    ContinuousAt.comp (g := Tc χ c ε) (f := fun a : (B → ℝ) × ℂ => (wv a.1, a.2)) (Tc_cont cs χ c ε (wvp _ fun j => (ha.1 j).1)) ((wvc.comp continuous_fst).prodMk continuous_snd).continuousAt
  have XPc : ∀ a ∈ S, ContinuousAt (fun a => vc cs (X (P a)).1) a := fun a ha => by
    have h1 : ContinuousAt (fun a => g (psm χ m c d (P a))) a :=
      ContinuousAt.comp (g := g) (f := fun a => psm χ m c d (P a)) (hg _ (hT a ha)).1.continuousAt (ContinuousAt.comp (g := psm χ m c d) (f := P) (ps_an cs χ c _).continuousAt (Pc a ha))
    refine h1.congr ?_
    filter_upwards [oS.mem_nhds ha] with a' ha'
    exact (hX _ (hT a' ha')).symm
  have LY : LO cs χ m (fun a j => ((cc j : ℂ))⁻¹ * FamS χ a j) S Y := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · refine (CLJOIN.vc_emb cs).continuousWithinAt_iff.2 (ContinuousAt.continuousWithinAt ?_)
      show ContinuousAt (fun a => vc cs (Y a).1) a
      simp only [hY]
      exact (continuousAt_const.mul (continuousAt_const.mul continuousAt_snd)).cexp.smul (XPc a ha)
    · obtain ⟨hf, hev⟩ := frame_at cs χ c N E oO hg (hT a ha) (e := X (P a)) (hX _ (hT a ha))
      refine ⟨fun z => sm (Complex.exp (ν * a.2)) (Complex.exp_ne_zero _) (Fgm χ m c d u H (P a) (Complex.exp (-(r * (ν * a.2))) • z)), frame_scale (by rw [hY, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]) hf _, ?_⟩
      have h8 : Tendsto (fun a' : (B → ℝ) × ℂ => ((ν : ℂ) * a'.2 - ν * a.2, vc cs (X (P a')).1)) (𝓝 a) (𝓝 (0, vc cs (X (P a)).1)) := by
        have a1 : ContinuousAt (fun a' : (B → ℝ) × ℂ => (ν : ℂ) * a'.2 - ν * a.2) a := (continuousAt_const.mul continuousAt_snd).sub continuousAt_const
        have a3 : Tendsto (fun a' : (B → ℝ) × ℂ => ((ν : ℂ) * a'.2 - ν * a.2, vc cs (X (P a')).1)) (𝓝 a) (𝓝 ((ν : ℂ) * a.2 - ν * a.2, vc cs (X (P a)).1)) := a1.prodMk (XPc a ha)
        rwa [sub_self] at a3
      filter_upwards [(Pc a ha).eventually hev, oS.mem_nhds ha, h8.eventually (hom_ev hf)] with a' h6 h7 h9
      rw [hY, smul_smul, ← Complex.exp_add, show -(r * (ν * a.2)) + r * (ν * a'.2) = 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * (ν * a'.2 - ν * a.2) by
        show -(2 / ((m : ℂ) * (χ.order : ℂ) + 2) * (ν * a.2)) + 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * (ν * a'.2) = _; ring]
      rw [h9, hX _ (hT a' h7), h6, sm_apply, smul_smul, ← Complex.exp_add, add_sub_cancel]
      funext j
      rw [Pi.smul_apply, smul_eq_mul]
      refine (fam_c χ c hνε (wvp _ fun j => (h7.1 j).1) a'.2 j).trans ?_
      unfold FamS; split_ifs
      · show _ * (((cc j)⁻¹ * a'.1 j : ℝ) : ℂ) = _; push_cast; ring
      · show (((cc j)⁻¹ * a'.1 j : ℝ) : ℂ) = _; push_cast; ring
  have Lx : LO cs χ m (fun a j => ((cc j : ℂ))⁻¹ * FamS χ a j) S x := by
    have hx' : LO cs χ m (FamS χ) (Orth B ×ˢ Strip m) x := hx
    exact (BASEM.lo_diag hx' (d := fun j => ((cc j : ℂ))⁻¹) fun j => inv_ne_zero (by exact_mod_cast (hc j).ne')).mono fun a ha => ⟨fun j => (ha.1 j).1, ha.2.2⟩
  have hv0 : ((v, (0 : ℂ)) : (B → ℝ) × ℂ) ∈ S := ⟨fun j => ⟨hv j, hvw j⟩, by simpa using hl2, by simp; positivity⟩
  have hvs : ((v, s) : (B → ℝ) × ℂ) ∈ S := ⟨fun j => ⟨hv j, hvw j⟩, by rw [hs]; simpa using hl2, hs'⟩
  have he : ∀ᶠ v' in 𝓝 v, x (v', (0 : ℂ)) = Y (v', (0 : ℂ)) := by
    have hf : ContinuousAt (fun v : B → ℝ => (v, (0 : ℂ))) v := by fun_prop
    filter_upwards [hf.eventually (oS.mem_nhds hv0)] with v' hv'
    obtain ⟨y, y1, y2, y3⟩ := hr v' (fun j => (hv'.1 j).1) 0
    have hyc : y ∈ cCh M := fun j => (y1 j).le
    have e1 : ∀ j, PP p y j = wv v' j := fun j => by
      have h1 := y3 j
      rw [ORTHM.edge_real cs hm hM hω hp hyc j] at h1
      have h2 : FamS χ (v', ((0 : ℝ) : ℂ)) j = (v' j : ℂ) := by unfold FamS; split_ifs <;> simp
      rw [h2] at h1
      have h3 : cc j * PP p y j = v' j := by exact_mod_cast h1
      show _ = (cc j)⁻¹ * v' j
      rw [← h3, ← mul_assoc, inv_mul_cancel₀ (hc j).ne', one_mul]
    obtain ⟨k1, k2⟩ := hre y hyc fun j => by rw [e1]; linarith [(hv'.1 j).2]
    rw [ph_ch cs χ c N hm hM hω hp E y1 k1] at k2
    have e2 : (fun j => if j ∈ Kc χ c then ((Real.log (PP p y j) : ℝ) : ℂ) else ((PP p y j : ℝ) : ℂ)) = P (v', 0) := by
      funext j; show _ = Tc χ c ε (wv v', 0) j; simp only [Tc, mem_Kc cs χ c, e1]; split_ifs <;> simp
    rw [e2] at k2
    refine CLJOIN.vc_inj cs ?_
    have y2' : vc cs (x (v', (0 : ℂ))).1 = re2c y := by have := y2; rwa [Complex.ofReal_zero] at this
    rw [hY, hX _ (hT _ hv'), k2, y2']; simp
  have hS : Sh cs χ m (fun a j => ((cc j : ℂ))⁻¹ * FamS χ a j) x Y (v, 0) := LO.sub hM oS oS Lx LY (f := fun v : B → ℝ => (v, (0 : ℂ))) (z := v) (by fun_prop) hv0 hv0 (sp_slice χ hc v 0) he
  have h9 := LO.uniq hM oS cS.isPreconnected (fun a _ => sp_fam χ hc a) Lx LY hv0 hS (v, s) hvs
  rw [h9, hY, hX _ (hT _ hvs)]

end Lift

end ENDSEC

end

section

open Topology Filter

namespace ENDSEC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open OBEDGE (tube re2c oCh cCh)

open SOLM (IsSolm)

open ORTHM (IsFramem IsEdgeBasism)

open HREALM (EBm)

open CLORTH (PP)

open CLENDS (Vt Kc Face al mem_Kc Face_al inv_of_ker vc_ker sc_ex)

open JOINM

open CLBASE (Sp)

open ENDSM

open ODDPLAN (FamS Strip Orth IsLiftOn)

/-- a complex number with the argument `β`, `|β| ≤ μ < π/2`, is in the sector of `tan μ` -/
theorem sec_of {z : ℂ} {ρ β μ : ℝ} (hρ : 0 < ρ) (h : z = (ρ : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) (hβ : |β| ≤ μ) (hμ : μ < Real.pi / 2) : 0 < z.re ∧ |z.im| ≤ Real.tan μ * z.re := by
  have p0 := Real.pi_pos
  have h0 := abs_nonneg β
  have hc : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hμ⟩
  have hb : 0 < Real.cos |β| := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : z.re = ρ * Real.cos |β| := by rw [h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_abs]
  have e2 : |z.im| = ρ * Real.sin |β| := by
    rw [h, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_pos hρ, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
  have h1 : 0 ≤ Real.sin (μ - |β|) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at h1
  refine ⟨by rw [e1]; exact mul_pos hρ hb, ?_⟩
  rw [e1, e2, Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

/-- the bound of the angles -/
theorem ang_bd {a e t φ : ℝ} (he : 0 ≤ e) (hea : e ≤ a) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hφ : 0 ≤ φ) {b : Bool} (hb : φ ≤ if b then e else 0) {ν ε τ : ℝ} (hν : (ν = 0 ∧ ε = 1) ∨ (ν = 1 ∧ ε = -1)) (hτ : τ = 0 ∨ τ = 1)
    {sg : ℝ} (hsg : sg = if b then -1 else 1) : |φ + ν * (sg * t * e) + τ * (ε * (sg * t * a))| ≤ a := by
  have h1 := mul_nonneg ht he
  have h2 := mul_nonneg ht (he.trans hea)
  have h3 := mul_nonneg (sub_nonneg.2 ht1) he
  have h4 := mul_nonneg (sub_nonneg.2 ht1) (he.trans hea)
  have h5 := mul_nonneg ht (sub_nonneg.2 hea)
  have h6 := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hea)
  rw [abs_le]
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hb hsg
    rcases hν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hτ with rfl | rfl <;> rw [hsg] <;> constructor <;> nlinarith
  · simp only [ite_true] at hb hsg
    rcases hν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hτ with rfl | rfl <;> rw [hsg] <;> constructor <;> nlinarith

section Arg

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

variable (N : NFm cs χ m c p d u H)

include N

theorem nb_ex (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EBm cs χ m ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ c) {ε₀ : ℝ} (hε : 0 < ε₀) :
    ∀ᶠ z in 𝓝 (re2c x₀ : B → ℂ), (∀ i, i ∉ Kc χ c → al M i z ≠ 0 ∧ |(al M i z).arg| < ε₀) ∧ ∀ k ∈ Kc χ c, |(u k z).arg| < ε₀ := by
  have hG := face_Gd cs χ c N hm hM hω E hx
  refine Filter.Eventually.and (Filter.eventually_all.2 fun i => ?_) ((Filter.eventually_all_finset (Kc χ c)).2 fun k hk => ?_)
  · by_cases hi : i ∈ Kc χ c
    · exact Filter.Eventually.of_forall fun z h => absurd hi h
    · have h1 : al M i (re2c x₀) = ((OBEDGE.prR M (simpleRoot i) x₀ : ℝ) : ℂ) := OBEDGE.pr_re2c _ _
      have h2 : 0 < OBEDGE.prR M (simpleRoot i) x₀ := lt_of_le_of_ne (hx.1 i) fun h => hi ((mem_Kc cs χ c).2 ((hx.2 i).1 h.symm))
      have h3 : al M i (re2c x₀) ∈ Complex.slitPlane := by rw [h1]; exact Or.inl (by simpa using h2)
      have c1 : ContinuousAt (fun z => al M i z) (re2c x₀) := (al M i).continuous.continuousAt
      have h4 : (al M i (re2c x₀)).arg = 0 := by rw [h1]; exact Complex.arg_ofReal_of_nonneg h2.le
      have c2 : ContinuousAt (fun z => |(al M i z).arg|) (re2c x₀) := (ContinuousAt.comp (g := Complex.arg) (f := fun z => al M i z) (Complex.continuousAt_arg h3) c1).abs
      filter_upwards [c1.eventually_ne (Complex.slitPlane_ne_zero h3), c2.eventually_lt continuousAt_const (by rw [h4, abs_zero]; exact hε)] with z a1 a2 _
      exact ⟨a1, a2⟩
  · have h1 : (u k (re2c x₀)).im = 0 := u_real cs χ c N E hk hG.1
    have h2 := hG.2 k hk
    have h3 : u k (re2c x₀) ∈ Complex.slitPlane := Or.inl h2
    have h4 : (u k (re2c x₀)).arg = 0 := by
      have : u k (re2c x₀) = (((u k (re2c x₀)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1])
      rw [this]; exact Complex.arg_ofReal_of_nonneg h2.le
    have c2 : ContinuousAt (fun z => |(u k z).arg|) (re2c x₀) := (ContinuousAt.comp (g := Complex.arg) (f := fun z => u k z) (Complex.continuousAt_arg h3) (N.ua k hk _ hG.1).continuousAt).abs
    exact c2.eventually_lt continuousAt_const (by rw [h4, abs_zero]; exact hε)

/-- **the arguments of the root forms** at `z = g(pz w θ)` -/
theorem arg_z {ε₀ : ℝ} {z : B → ℂ} (hG : z ∈ CLENDS.Gd cs χ c u) (hU : (∀ i, i ∉ Kc χ c → al M i z ≠ 0 ∧ |(al M i z).arg| < ε₀) ∧ ∀ k ∈ Kc χ c, |(u k z).arg| < ε₀) {w : B → ℝ} (hw : ∀ k ∈ Kc χ c, 0 ≤ w k) {θ : ℝ} (hP : Phm χ m c d u H z = pz χ m c d w θ) (j : B) :
    ∃ ρ δ : ℝ, 0 ≤ ρ ∧ |δ| < ε₀ ∧ al M j z = (ρ : ℂ) * Complex.exp (((δ + (if χ.colour j = c then 1 else 0) * (θ / ((m : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) ∧ ((χ.colour j ≠ c ∨ 0 < w j) → 0 < ρ) ∧ (χ.colour j = c → w j = 0 → ρ = 0) := by
  have p1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases hj : j ∈ Kc χ c
  · have hj' := (mem_Kc cs χ c).1 hj
    have h1 := congrFun hP j
    have h2 : pz χ m c d w θ j = ((w j ^ (1 / ((m : ℝ) + 1)) : ℝ) : ℂ) * Complex.exp (((θ / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) := ite_eq_left hj
    rw [h2] at h1
    refine ⟨w j ^ (1 / ((m : ℝ) + 1)) * Real.exp (-(Real.log ‖u j z‖ / ((m : ℝ) + 1))), -((u j z).arg / ((m : ℝ) + 1)), mul_nonneg (Real.rpow_nonneg (hw j hj) _) (Real.exp_pos _).le, ?_, ?_, ?_, ?_⟩
    · rw [abs_neg, abs_div, abs_of_pos p1]
      exact (div_le_self (abs_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).trans_lt (hU.2 j hj)
    · rw [ite_eq_left hj', one_mul]; exact arg_in cs χ c N hG hj h1
    · intro h
      exact mul_pos (Real.rpow_pos_of_pos (h.resolve_left fun h => h hj') _) (Real.exp_pos _)
    · intro _ h; rw [h, Real.zero_rpow (by positivity), zero_mul]
  · have hj' : χ.colour j ≠ c := fun h => hj ((mem_Kc cs χ c).2 h)
    obtain ⟨h1, h2⟩ := hU.1 j hj
    refine ⟨‖al M j z‖, (al M j z).arg, norm_nonneg _, h2, ?_, fun _ => norm_pos_iff.2 h1, fun h => absurd h hj'⟩
    rw [ite_eq_right hj', zero_mul, add_zero]; exact (Complex.norm_mul_exp_arg_mul_I _).symm

end Arg

end ENDSEC

end

section

open Topology Filter

namespace ENDSEC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open OBEDGE (tube re2c oCh cCh)

open ORTHM (IsFramem IsEdgeBasism)

open HREALM (EBm IsRealFormm)

open CLORTH (PP)

open CLENDS (Vt Kc Face al mem_Kc)

open ENDSM

open ODDPLAN (FamS Strip Orth IsLiftOn IsSt centre)

open RSTART (KK SecA kap Good BD sgc)

open VROT (lam)

/-- the bound of the angles on the arc from `F` to its turned point -/
theorem ang_bd2 {a e t t' : ℝ} (he : 0 ≤ e) (hea : e ≤ a) (ht : 0 ≤ t) (ht1 : t ≤ 1) (h0 : 0 ≤ t') (h1 : t' ≤ 1) {ν ε τ : ℝ} (hν : (ν = 0 ∧ ε = 1) ∨ (ν = 1 ∧ ε = -1)) (hτ : τ = 0 ∨ τ = 1)
    {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) : |t' * (ν * (sg * t * e)) + τ * (ε * (sg * t * a))| ≤ a := by
  have k1 := mul_nonneg ht he
  have k2 := mul_nonneg ht (he.trans hea)
  have k3 := mul_nonneg (sub_nonneg.2 ht1) (he.trans hea)
  have k4 := mul_nonneg ht (sub_nonneg.2 hea)
  have k5 := mul_nonneg h0 k1
  have k6 := mul_nonneg (sub_nonneg.2 h1) k1
  rw [abs_le]
  rcases hν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hτ with rfl | rfl <;> rcases hsg with rfl | rfl <;> constructor <;> nlinarith

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ}

theorem kap_c : (((m : ℂ) * (χ.order : ℂ) + 2) / 2) = ((kap χ m : ℝ) : ℂ) := by unfold RSTART.kap; push_cast; ring

theorem kap_ge (hM : IsIrreducible M) : (m : ℝ) + 1 ≤ kap χ m := by
  have h : (2 : ℝ) ≤ χ.order := by exact_mod_cast SGINST.two_le_order cs χ hM
  have h0 : (0 : ℝ) ≤ m := m.cast_nonneg
  unfold RSTART.kap; nlinarith

/-- **the normal form of the base lift near an end**: near the values `w₀` (`0` at the colour `col`) there is one continuous `F(w, θ)`, `w ≥ 0`, with the root forms `ρ_j e^(i(δ_j + [col] θ/(m+1)))`, and `x(v, iθ) = e^(iνθ/κ) F(v/c, εθ)` with the values of the family -/
theorem core (hM : IsIrreducible M) (ho : Odd m) {st : B → B} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {b : Bool} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {d : B → B → ℝ} {x : (B → ℝ) × ℂ → Reg cs}
    (D : BD cs χ st m R Hb b ω q c d x) (col : Bool) {v₁ : B → ℝ} (hv₁ : v₁ ∈ Orth B) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (w₀ : B → ℝ) (η ν ε : ℝ) (F : (B → ℝ) → ℝ → B → ℂ), 0 < η ∧ ((ν = 0 ∧ ε = 1) ∨ (ν = 1 ∧ ε = -1)) ∧ (∀ j, w₀ j = if χ.colour j = col then 0 else (c j)⁻¹ * v₁ j) ∧
      (∀ w : B → ℝ, (∀ j, |w j - w₀ j| < η) → (∀ j, 0 ≤ w j) → ∀ θ ∈ Set.Icc (-(((m : ℝ) + 1) * Real.pi / 2)) (((m : ℝ) + 1) * Real.pi / 2), ContinuousAt (fun w => F w θ) w ∧
        ∀ j, ∃ ρ δ : ℝ, 0 ≤ ρ ∧ |δ| < ε₀ ∧ al M j (F w θ) = (ρ : ℂ) * Complex.exp (((δ + (if χ.colour j = col then 1 else 0) * (θ / ((m : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) ∧ ((χ.colour j ≠ col ∨ 0 < w j) → 0 < ρ) ∧ (χ.colour j = col → w j = 0 → ρ = 0)) ∧
      ∀ v ∈ Orth B, (∀ j, |(c j)⁻¹ * v j - w₀ j| < η / 2) → ∀ θ : ℝ, |θ| < ((m : ℝ) + 1) * Real.pi / 2 →
        vc cs (x (v, (θ : ℂ) * Complex.I)).1 = Complex.exp (((ν * θ / kap χ m : ℝ) : ℂ) * Complex.I) • F (fun j => (c j)⁻¹ * v j) (ε * θ) ∧
        ((∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (((t * (ν * θ / kap χ m) : ℝ) : ℂ) * Complex.I) • F (fun j => (c j)⁻¹ * v j) (ε * θ) ∈ tube M) → ∀ j, (c j : ℂ) * q j (vc cs (x (v, (θ : ℂ) * Complex.I)).1) = FamS χ (v, (θ : ℂ) * Complex.I) j) := by
  have hm : 1 ≤ m := ho.pos
  have p0 := Real.pi_pos
  have p1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have k0 : 0 < kap χ m := p1.trans_le (kap_ge χ hM)
  obtain ⟨q₀, d₀, E, T⟩ := half_o cs χ hm ho hM D.wt D.edge
  obtain ⟨u, H, N⟩ := nf_ex cs χ col ho hM D.wt E T
  obtain ⟨x₀, hx, hPx⟩ := face_ex cs χ col hm hM D.wt D.edge (v := fun j => (c j)⁻¹ * v₁ j) fun j => mul_pos (inv_pos.2 (D.pos j)) (hv₁ j)
  obtain ⟨O, g, ε₂, hε₂, oO, hO, hg, hre⟩ := inv_ex cs χ col N hm hM D.wt D.edge E hx (nb_ex χ col N hm hM D.wt E hx hε₀)
  have h0 : ∀ k ∈ Kc χ col, PP q x₀ k = 0 := fun k hk => by rw [hPx]; exact ite_eq_left hk
  obtain ⟨η', hη', hbox⟩ := box_ex χ m col d₀ h0 oO hO (((m : ℝ) + 1) * Real.pi / 2)
  obtain ⟨ν, ε, hνε⟩ : ∃ ν ε : ℝ, (col = true ∧ ν = 0 ∧ ε = 1) ∨ (col = false ∧ ν = 1 ∧ ε = -1) := by
    cases col
    · exact ⟨1, -1, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl, rfl⟩⟩
  have hν : (ν = 0 ∧ ε = 1) ∨ (ν = 1 ∧ ε = -1) := hνε.imp And.right And.right
  have hε : |ε| = 1 := by rcases hν with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
  have hη : 0 < min η' ε₂ := lt_min hη' hε₂
  have hηm : min η' ε₂ ≤ η' := min_le_left _ _
  refine ⟨PP q x₀, min η' ε₂, ν, ε, fun w θ => g (pz χ m col d₀ w θ), hη, hν, fun j => ?_, fun w hw hw0 θ hθ => ?_, fun v hv hvw θ hθ => ?_⟩
  · rw [hPx]; simp only [mem_Kc cs χ col]
  · have hP := hbox w (fun j => (hw j).trans_le hηm) θ hθ
    obtain ⟨a1, a2, a3, a4⟩ := hg _ hP
    refine ⟨ContinuousAt.comp (g := g) (f := fun w => pz χ m col d₀ w θ) a1.continuousAt (((pz_cont χ m col d₀).comp (continuous_id.prodMk continuous_const)).continuousAt), fun j => ?_⟩
    exact arg_z χ col N a2 a3 (fun k _ => hw0 k) a4 j
  · have wp : ∀ j, 0 < (c j)⁻¹ * v j := fun j => mul_pos (inv_pos.2 (D.pos j)) (hv j)
    have hre0 : ((θ : ℂ) * Complex.I).re = 0 := by simp
    have him : ((θ : ℂ) * Complex.I).im = θ := by simp
    have e1 := lift_eq χ col N hm hM D.wt D.edge E D.pos D.lift D.real h0 oO (fun y hy => ⟨(hg y hy).1, (hg y hy).2.1, (hg y hy).2.2.2⟩) hre hη (min_le_right _ _) (fun w hw => hbox w fun j => (hw j).trans_le hηm) hνε hv hvw hre0 (by rw [him]; exact hθ)
    have e2 : psm χ m col d₀ (Tc χ col ε (fun j => (c j)⁻¹ * v j, (θ : ℂ) * Complex.I)) = pz χ m col d₀ (fun j => (c j)⁻¹ * v j) (ε * θ) := by
      rw [tc_pz χ m col d₀ ε wp, hre0, him]; congr 1; funext j; simp
    have e3 : Complex.exp (2 / ((m : ℂ) * (χ.order : ℂ) + 2) * (ν * ((θ : ℂ) * Complex.I))) = Complex.exp (((ν * θ / kap χ m : ℝ) : ℂ) * Complex.I) := by
      have : (2 / ((m : ℂ) * (χ.order : ℂ) + 2)) = ((kap χ m : ℝ) : ℂ)⁻¹ := by rw [← kap_c, inv_div]
      rw [this]; congr 1; push_cast; ring
    rw [e2, e3] at e1
    refine ⟨e1, fun harc j => ?_⟩
    have hP := hbox (fun j => (c j)⁻¹ * v j) (fun j => (hvw j).trans (by linarith)) (ε * θ) (abs_le.1 (by rw [abs_mul, hε, one_mul]; exact hθ.le))
    obtain ⟨-, a2, -, a4⟩ := hg _ hP
    have hz : g (pz χ m col d₀ (fun j => (c j)⁻¹ * v j) (ε * θ)) ∈ tube M := by have := harc 0 ⟨le_rfl, zero_le_one⟩; simpa using this
    have hv1 : q j (g (pz χ m col d₀ (fun j => (c j)⁻¹ * v j) (ε * θ))) = Vt χ col (Tc χ col ε (fun j => (c j)⁻¹ * v j, (θ : ℂ) * Complex.I)) j := by
      refine val_at cs χ col N a2 (by rw [a4, e2]) hz (fun k hk => ?_) j
      have : (Tc χ col ε (fun j => (c j)⁻¹ * v j, (θ : ℂ) * Complex.I) k).im = ε * θ := by unfold ENDSM.Tc; rw [ite_eq_left ((mem_Kc cs χ col).1 hk), Complex.add_im, Complex.im_ofReal_mul, him, Complex.ofReal_im, add_zero]
      rw [this, abs_mul, hε, one_mul]; refine hθ.trans ?_; nlinarith
    have hC : Complex.exp (((ν * θ / kap χ m : ℝ) : ℂ) * Complex.I) = lam χ m (ν * ((θ : ℂ) * Complex.I)) := by unfold VROT.lam; rw [kap_c]; congr 1; push_cast; ring
    have hq := VROT.hom_arc (cs := cs) (χ := χ) (m := m) (q := q j) (fun z hz => (D.edge.1 j).1 z hz) (C := ν * ((θ : ℂ) * Complex.I)) (y := g (pz χ m col d₀ (fun j => (c j)⁻¹ * v j) (ε * θ))) fun t ht => by
      have h := harc t ht
      have e : ((t * (ν * θ / kap χ m) : ℝ) : ℂ) * Complex.I = (t : ℂ) * (ν * ((θ : ℂ) * Complex.I) / (((m : ℂ) * (χ.order : ℂ) + 2) / 2)) := by rw [kap_c]; push_cast; ring
      rwa [e] at h
    have hcj : (c j : ℂ) ≠ 0 := by exact_mod_cast (D.pos j).ne'
    rw [e1, hC, hq, hv1, fam_c χ col hνε wp]
    unfold ODDPLAN.FamS; split_ifs
    · push_cast; field_simp
    · push_cast; field_simp

end Core

end ENDSEC

end

section

open Topology Filter

namespace ENDSEC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open OBEDGE (tube re2c oCh cCh)

open CLENDS (al)

open ODDPLAN (FamS Strip Orth IsLiftOn IsSt centre)

open RSTART (KK SecA kap Good BD sgc)

/-- the centre `s σ` is `iθ`, `θ = ± s πm/2` -/
theorem sgc_eq (m : ℕ) (b : Bool) (s : ℝ) : (s : ℂ) * sgc m b = (((if b then -1 else 1) * s * (Real.pi * m / 2) : ℝ) : ℂ) * Complex.I := by
  unfold RSTART.sgc ODDPLAN.centre
  cases b
  · simp only [Bool.false_eq_true, ite_false]; push_cast; ring
  · simp only [ite_true]; push_cast; ring

theorem unitProof_END : RSTART.UNIT_END := by
  intro B W _ _ M _ _ cs hM χ m ho st hst R Hb b ω q c d x hR D col v₁ hv₁
  have p0 := Real.pi_pos
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have p1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have kge := kap_ge χ (m := m) hM
  have k0 : 0 < kap χ m := p1.trans_le kge
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.pi * m / 2 / ((m : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.pi * m / 2 / kap χ m := ⟨_, rfl⟩
  obtain ⟨ε₀, hε⟩ : ∃ ε₀ : ℝ, ε₀ = Real.pi / (4 * ((m : ℝ) + 1)) := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := by rw [hε]; positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hea : e ≤ a := by rw [he, ha]; exact div_le_div_of_nonneg_left (by positivity) p1 kge
  have ha0 := he0.trans hea
  have hμ : a + ε₀ = (2 * (m : ℝ) + 1) * Real.pi / (4 * ((m : ℝ) + 1)) := by rw [ha, hε]; field_simp; ring
  have hμ' : a + ε₀ < Real.pi / 2 := by rw [hμ, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hKK : KK m = Real.tan (a + ε₀) := by rw [hμ]; rfl
  obtain ⟨w₀, η, ν, ε, F, hη, hν, hw₀, h1, h2⟩ := core χ hM ho D col hv₁ hε₀
  have hεa : |ε| = 1 := by rcases hν with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
  obtain ⟨r, hr, hrc⟩ : ∃ r : ℝ, 0 < r ∧ ∀ j, r ≤ c j * (η / 2) := by
    obtain ⟨⟨i⟩, -⟩ := id hM
    haveI : Nonempty B := ⟨i⟩
    obtain ⟨j, hj⟩ := Finite.exists_min fun j => c j * (η / 2)
    exact ⟨_, mul_pos (D.pos j) (by positivity), hj⟩
  have key : ∀ w : B → ℝ, (∀ j, |w j - w₀ j| < η) → (∀ j, 0 ≤ w j) → ∀ θ' ∈ Set.Icc (-(((m : ℝ) + 1) * Real.pi / 2)) (((m : ℝ) + 1) * Real.pi / 2), ∀ ψ : ℝ, (∀ τ : ℝ, (τ = 0 ∨ τ = 1) → |ψ + τ * (θ' / ((m : ℝ) + 1))| ≤ a) → ∀ j,
      ((χ.colour j ≠ col ∨ 0 < w j) → 0 < (pr M (simpleRoot j) (Complex.exp ((ψ : ℂ) * Complex.I) • F w θ')).re ∧ |(pr M (simpleRoot j) (Complex.exp ((ψ : ℂ) * Complex.I) • F w θ')).im| ≤ KK m * (pr M (simpleRoot j) (Complex.exp ((ψ : ℂ) * Complex.I) • F w θ')).re) ∧
      (χ.colour j = col → w j = 0 → pr M (simpleRoot j) (Complex.exp ((ψ : ℂ) * Complex.I) • F w θ') = 0) := by
    intro w hw hw0 θ' hθ' ψ hψ j
    obtain ⟨ρ, δ, k1, k2, k3, k4, k5⟩ := (h1 w hw hw0 θ' hθ').2 j
    have k3' : pr M (simpleRoot j) (F w θ') = (ρ : ℂ) * Complex.exp (((δ + (if χ.colour j = col then 1 else 0) * (θ' / ((m : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) := k3
    have e1 : pr M (simpleRoot j) (Complex.exp ((ψ : ℂ) * Complex.I) • F w θ') = (ρ : ℂ) * Complex.exp (((δ + (ψ + (if χ.colour j = col then 1 else 0) * (θ' / ((m : ℝ) + 1))) : ℝ) : ℂ) * Complex.I) := by
      rw [map_smul, smul_eq_mul, k3', mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    refine ⟨fun h => ?_, fun h h' => by rw [e1, k5 h h', Complex.ofReal_zero, zero_mul]⟩
    rw [hKK]
    refine sec_of (k4 h) e1 ?_ hμ'
    have h3 := hψ (if χ.colour j = col then 1 else 0) (by split_ifs; exacts [Or.inr rfl, Or.inl rfl])
    calc _ ≤ |δ| + |ψ + (if χ.colour j = col then 1 else 0) * (θ' / ((m : ℝ) + 1))| := abs_add_le _ _
      _ ≤ a + ε₀ := by linarith
  have hsg : (if b then (-1 : ℝ) else 1) = 1 ∨ (if b then (-1 : ℝ) else 1) = -1 := by cases b <;> simp
  have hsga : |(if b then (-1 : ℝ) else 1)| = 1 := by cases b <;> simp
  let Θ : ℝ → ℝ := fun s => (if b then -1 else 1) * s * (Real.pi * m / 2)
  have hΘ : ∀ s ∈ Set.Icc (0 : ℝ) 1, |Θ s| < ((m : ℝ) + 1) * Real.pi / 2 := fun s hs => by
    show |(if b then (-1 : ℝ) else 1) * s * (Real.pi * m / 2)| < _
    rw [abs_mul, abs_mul, hsga, one_mul, abs_of_nonneg hs.1, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi * m / 2)]
    have := mul_le_mul_of_nonneg_right hs.2 (by positivity : (0 : ℝ) ≤ Real.pi * m / 2)
    nlinarith
  have hΘε : ∀ s ∈ Set.Icc (0 : ℝ) 1, ε * Θ s ∈ Set.Icc (-(((m : ℝ) + 1) * Real.pi / 2)) (((m : ℝ) + 1) * Real.pi / 2) := fun s hs => abs_le.1 (by rw [abs_mul, hεa, one_mul]; exact (hΘ s hs).le)
  have eκ : ∀ s, ν * Θ s / kap χ m = ν * ((if b then -1 else 1) * s * e) := fun s => by rw [he]; show ν * ((if b then -1 else 1) * s * (Real.pi * m / 2)) / kap χ m = _; ring
  have em : ∀ s, ε * Θ s / ((m : ℝ) + 1) = ε * ((if b then -1 else 1) * s * a) := fun s => by rw [ha]; show ε * ((if b then -1 else 1) * s * (Real.pi * m / 2)) / ((m : ℝ) + 1) = _; ring
  let wv : (B → ℝ) → B → ℝ := fun v j => (c j)⁻¹ * v j
  have wvc : Continuous wv := continuous_pi fun j => continuous_const.mul (continuous_apply j)
  refine ⟨r, hr, fun v₀ hv0 hv0' => ?_⟩
  have hwn : ∀ j, 0 ≤ wv v₀ j := fun j => mul_nonneg (inv_nonneg.2 (D.pos j).le) (by
    by_cases hj : χ.colour j = col
    · exact (hv0' j hj).1
    · rw [hv0 j hj]; exact (hv₁ j).le)
  have hw0 : ∀ j, |wv v₀ j - w₀ j| < η / 2 := fun j => by
    rw [hw₀]; split_ifs with hj
    · rw [sub_zero, abs_of_nonneg (hwn j)]
      show (c j)⁻¹ * v₀ j < η / 2
      rw [inv_mul_lt_iff₀ (D.pos j)]; exact (hv0' j hj).2.trans_le (hrc j)
    · show |(c j)⁻¹ * v₀ j - _| < _
      rw [hv0 j hj, sub_self, abs_zero]; positivity
  have hw1 : ∀ j, |wv v₀ j - w₀ j| < η := fun j => (hw0 j).trans (by linarith)
  have hev : ∀ᶠ v in 𝓝[Orth B] v₀, v ∈ Orth B ∧ ∀ j, |wv v j - w₀ j| < η / 2 := by
    refine Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Filter.eventually_all.2 fun j => ?_))
    have c1 : Continuous fun v : B → ℝ => |wv v j - w₀ j| := (((continuous_apply j).comp wvc).sub continuous_const).abs
    exact c1.continuousAt.eventually_lt continuousAt_const (hw0 j)
  refine ⟨?_, Complex.exp (((ν * Θ 1 / kap χ m : ℝ) : ℂ) * Complex.I) • F (wv v₀) (ε * Θ 1), ?_, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · filter_upwards [hev] with v hv φ hφ0 hφ
    refine ⟨hv.1, fun s hs => ?_⟩
    have wn : ∀ j, 0 < wv v j := fun j => mul_pos (inv_pos.2 (D.pos j)) (hv.1 j)
    have w1 : ∀ j, |wv v j - w₀ j| < η := fun j => (hv.2 j).trans (by linarith)
    obtain ⟨e1, e2⟩ := h2 v hv.1 hv.2 (Θ s) (hΘ s hs)
    have e0 : (s : ℂ) * sgc m b = ((Θ s : ℝ) : ℂ) * Complex.I := sgc_eq m b s
    rw [e0]
    refine ⟨fun j => ?_, fun j => ?_, e2 fun t ht j => ?_⟩
    · rw [e1]
      refine (key (wv v) w1 (fun j => (wn j).le) (ε * Θ s) (hΘε s hs) _ (fun τ hτ => ?_) j).1 (Or.inr (wn j))
      rw [eκ, em]
      have := ang_bd2 he0 hea hs.1 hs.2 zero_le_one le_rfl hν hτ hsg
      rwa [one_mul] at this
    · rw [e1, smul_smul, ← Complex.exp_add, show (φ : ℂ) * Complex.I + ((ν * Θ s / kap χ m : ℝ) : ℂ) * Complex.I = ((φ + ν * Θ s / kap χ m : ℝ) : ℂ) * Complex.I by push_cast; ring]
      refine (key (wv v) w1 (fun j => (wn j).le) (ε * Θ s) (hΘε s hs) _ (fun τ hτ => ?_) j).1 (Or.inr (wn j))
      rw [eκ, em]
      exact ang_bd he0 hea hs.1 hs.2 hφ0 (by rw [he]; exact hφ) hν hτ rfl
    · refine ((key (wv v) w1 (fun j => (wn j).le) (ε * Θ s) (hΘε s hs) _ (fun τ hτ => ?_) j).1 (Or.inr (wn j))).1
      rw [eκ, em]
      exact ang_bd2 he0 hea hs.1 hs.2 ht.1 ht.2 hν hτ hsg
  · have c0 : ContinuousAt (fun v : B → ℝ => F (wv v) (ε * Θ 1)) v₀ :=
      ContinuousAt.comp (g := fun w => F w (ε * Θ 1)) (f := wv) (h1 (wv v₀) hw1 hwn _ (hΘε 1 ⟨zero_le_one, le_rfl⟩)).1 wvc.continuousAt
    have c1 : ContinuousAt (fun v : B → ℝ => Complex.exp (((ν * Θ 1 / kap χ m : ℝ) : ℂ) * Complex.I) • F (wv v) (ε * Θ 1)) v₀ :=
      ContinuousAt.smul (f := fun _ : B → ℝ => Complex.exp (((ν * Θ 1 / kap χ m : ℝ) : ℂ) * Complex.I)) (g := fun v : B → ℝ => F (wv v) (ε * Θ 1)) continuousAt_const c0
    refine Tendsto.congr' ?_ (c1.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hev] with v hv
    have e0 : sgc m b = ((Θ 1 : ℝ) : ℂ) * Complex.I := by have := sgc_eq m b 1; rwa [Complex.ofReal_one, one_mul] at this
    rw [e0]; exact (h2 v hv.1 hv.2 (Θ 1) (hΘ 1 ⟨zero_le_one, le_rfl⟩)).1.symm
  · by_cases hj : χ.colour j = col
    · refine (key (wv v₀) hw1 hwn _ (hΘε 1 ⟨zero_le_one, le_rfl⟩) _ (fun τ hτ => ?_) j).2 hj (by show (c j)⁻¹ * v₀ j = 0; rw [h, mul_zero])
      rw [eκ, em]
      have := ang_bd2 he0 hea zero_le_one le_rfl zero_le_one le_rfl hν hτ hsg
      rwa [one_mul] at this
    · have := hv₁ j; rw [← hv0 j hj, h] at this; exact absurd this (lt_irrefl _)
  · refine ((key (wv v₀) hw1 hwn _ (hΘε 1 ⟨zero_le_one, le_rfl⟩) _ (fun τ hτ => ?_) j).1 (Or.inr (mul_pos (inv_pos.2 (D.pos j)) h))).1
    rw [eκ, em]
    have := ang_bd2 he0 hea zero_le_one le_rfl zero_le_one le_rfl hν hτ hsg
    rwa [one_mul] at this

end ENDSEC

end
