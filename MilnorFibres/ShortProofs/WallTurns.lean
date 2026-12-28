/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.WallCompare
import MilnorFibres.ShortProofs.WallRankTwo

/-!
# Lemma 3.2, step: the reduction of the half turns to one component

HAND PROOF. Keep the notation of the comparison file. Let `j ∈ K` and let `T_j p_l = p_l + a p_j`.
(1) Take `ζ` in a compact path in the region of the half turn of `W_K` and `r` small. Then `z + rζ` runs in the region `D_j` of the half turn of `W`, since the roots that are not `0` at `z` keep a positive real part, and by the differential and the factors `u_b` the image `π_K(z + rζ)` runs in the region `D'_j` of `W_K`. `π_K` commutes with `s_j`.
(2) `num_same`: for `l ∈ K` continue `p_l = A_l p'_l ∘ π_K` along this path. The left side ends in `p_l + a p_j`, the right side in `A_l (p'_l + a' p'_j) ∘ π_K`, and `p_j = A_j p'_j ∘ π_K`. As `p'_j` is not `0`, `a A_j = A_l a'`.
(3) `num_diff`: for `l` in another component `K'` the reflection `s_j` acts trivially on `π_{K'}`, so the continuation of `p_l = A_l p'_l ∘ π_{K'}` ends in itself, and `a = 0`. QED

FIDELITY STATEMENT. A support file of Lemma 3.2. `IsTurnm cs χ m s j f g` says that `g` is the continuation of `f` by the half turn through `H_j` in the direction `s = ±1`. `T : St …` are the data at `z`; `P c` are the components. No published theorem is a hypothesis.
-/
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
namespace MilnorFibres.WallTurns
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSLINK (em pcs pchi Comps)
open SOLM (IsSolm)
open CLSOL (RR mem_RR)
open CLHREAL (wC PR mem_PR Dj mem_Dj isOpen_Dj convex_Dj noM_Dj lc ptt wa wa_eq)
open HREALM (EBm IsTurnm)
open OBEDGE (tube re2c cCh oCh prR pr_re2c isOpen_tube convex_tube)
open Z3Flat
open LINKM (Pts)
open MilnorFibres.WallLocal MilnorFibres.WallCompare
attribute [local instance] FUSSLINK.setFin
local notation "gf" => F16.CoxeterMatrix.geometricForm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem small {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Set E} (hK : IsCompact K) (z : E) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ζ ∈ K, z + (r : ℂ) • ζ ∈ Metric.ball z ρ := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hR0 : 0 < |R| + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ρ / (|R| + 1) by positivity)] with r hr ζ hζ
  have hζR : ‖ζ‖ < |R| + 1 := lt_of_le_of_lt ((hR ζ hζ).trans (le_abs_self R)) (by linarith)
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  calc r * ‖ζ‖ ≤ r * (|R| + 1) := mul_le_mul_of_nonneg_left hζR.le hr.1.le
    _ < ρ := (lt_div_iff₀ hR0).1 hr.2

theorem seg_cpt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

theorem seg_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z x y : E} {r : ℝ} {w : E} (hw : w ∈ segment ℝ (z + (r : ℂ) • x) (z + (r : ℂ) • y)) : ∃ ζ ∈ segment ℝ x y, w = z + (r : ℂ) • ζ := by
  rw [segment_eq_image'] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  refine ⟨x + t • (y - x), by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩, ?_⟩
  simp only [Complex.coe_smul]
  module

theorem tendsto_z {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (z ζ : E) : Tendsto (fun r : ℝ => z + (r : ℂ) • ζ) (𝓝[>] 0) (𝓝 z) := by
  have h : Continuous fun r : ℝ => z + (r : ℂ) • ζ := by fun_prop
  have h2 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using h2

theorem wC_one (cs : CoxeterSystem M W) (z : B → ℂ) : wC cs 1 z = z := ext_simple cs fun i => by
  rw [CLHREAL.pr_wC, inv_one, map_one]; rfl

/-- the parts of a simple reflection in the components -/
theorem pts_simple {N : Finset B} {n : ℕ} {P : Fin n → Set B} (hP : Comps M N P) {c : Fin n} (j : P c) : Pts (P := P) cs (cs.simple j.1) fun d => open Classical in if h : d = c then (pcs cs (P d)).simple ⟨j.1, h ▸ j.2⟩ else 1 := fun d x => by
  classical
  have h1 : ∀ i, em (P d) (simpleRoot i) = simpleRoot i.1 := FUSSLINK.em_simple
  by_cases h : d = c
  · subst h
    simp only [↓reduceDIte]
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply]
    have h2 : gf M (simpleRoot j.1) (em (P d) x) = gf (F13.restrictMatrix M (P d)) (simpleRoot j) x := by rw [← h1, FUSSLINK.em_form]
    rw [h2]
    show _ = Finsupp.mapDomain Subtype.val _
    rw [sub_eq_add_neg, sub_eq_add_neg, Finsupp.mapDomain_add, ← neg_smul, ← neg_smul, Finsupp.mapDomain_smul, ← h1]
  · simp only [dif_neg h]
    rw [map_one, F16.Glue.geometricRepresentation_simple_apply]
    have h2 : gf M (simpleRoot j.1) (em (P d) x) = 0 := hP.orth_simple (Ne.symm h) j.2 x
    rw [h2]; simp

section Main
variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {N : Finset B} {n : ℕ} {P : Fin n → Set B} {π : ∀ c, (B → ℂ) → P c → ℂ}
variable {ω' : ∀ c, P c → P c →₀ ℝ} {p' : ∀ c, P c → (P c → ℂ) → ℂ} {q' : ∀ c, P c → (P c → ℝ) → ℝ}
local notation "ζ₀" => (cv (∑ k ∈ N, ω k) : B → ℂ)

theorem z_val (hω : F8.IsFundamentalWeights M ω) (k : B) : pr M (simpleRoot k) (cv (∑ k ∈ N, ω k)) = ((if k ∈ N then 1 else 0 : ℝ) : ℂ) := by
  rw [CLHREAL.pr_cv, map_sum, Finset.sum_congr rfl fun i _ => CLBOUND.wt_val hω k i, Finset.sum_ite_eq]

theorem z_im (hω : F8.IsFundamentalWeights M ω) (b : B →₀ ℝ) : (pr M b (cv (∑ k ∈ N, ω k))).im = 0 := by rw [CLHREAL.pr_cv, Complex.ofReal_im]

theorem z_re (hω : F8.IsFundamentalWeights M ω) {b : B →₀ ℝ} (hb : b ∈ PR cs) : 0 ≤ (pr M b (cv (∑ k ∈ N, ω k))).re := by
  rw [CLHREAL.pr_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.re_ofReal_mul, z_val hω, Complex.ofReal_re]
  exact mul_nonneg (((mem_PR cs).1 hb).2 i) (by split_ifs <;> norm_num)

/-- the tube and the regions `D_j` contain `z + r ζ` with `ζ` -/
theorem z_tube (hω : F8.IsFundamentalWeights M ω) {r : ℝ} (hr : 0 < r) {ζ : B → ℂ} (h : ζ ∈ tube M) : ζ₀ + (r : ℂ) • ζ ∈ tube M := fun k => by
  rw [map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, z_val hω, Complex.ofReal_re]
  have := mul_pos hr (h k)
  split_ifs <;> linarith

theorem z_Dj (hω : F8.IsFundamentalWeights M ω) {r : ℝ} (hr : 0 < r) {s : ℝ} {j : B} {ζ : B → ℂ} (h : ζ ∈ Dj cs s j) : ζ₀ + (r : ℂ) • ζ ∈ Dj cs s j := by
  rw [mem_Dj] at h ⊢
  refine ⟨fun b hb hne => ?_, ?_⟩
  · rw [map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    exact add_pos_of_nonneg_of_pos (z_re hω hb) (mul_pos hr (h.1 b hb hne))
  · rw [map_add, map_smul, Complex.add_im, smul_eq_mul, Complex.im_ofReal_mul, z_im hω, zero_add]
    have := mul_pos hr h.2; nlinarith

theorem tube_cone {r : ℝ} (hr : 0 < r) {y : B → ℂ} (h : ((r : ℂ))⁻¹ • y ∈ tube M) : y ∈ tube M := fun k => by
  have h1 := h k
  rw [map_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at h1
  exact (pos_iff_pos_of_mul_pos h1).1 (inv_pos.2 hr)

theorem Dj_cone {r : ℝ} (hr : 0 < r) {s : ℝ} {j : B} {y : B → ℂ} (h : ((r : ℂ))⁻¹ • y ∈ Dj cs s j) : y ∈ Dj cs s j := by
  rw [mem_Dj] at h ⊢
  have hr' := inv_pos.2 hr
  refine ⟨fun b hb hne => ?_, ?_⟩
  · have h1 := h.1 b hb hne
    rw [map_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 hr'
  · have h1 := h.2
    rw [map_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.im_ofReal_mul, mul_left_comm] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 hr'

theorem prL_tube (K : Set B) {ζ : B → ℂ} (h : ζ ∈ tube M) : CXV.prL cs K ζ ∈ tube (F13.restrictMatrix M K) := fun i => by rw [prL_simple]; exact h i.1

theorem prL_Dj (K : Set B) {s : ℝ} (j : K) {ζ : B → ℂ} (h : ζ ∈ Dj cs s j.1) : CXV.prL cs K ζ ∈ Dj (pcs cs K) s j := by
  rw [mem_Dj] at h ⊢
  refine ⟨fun b hb hne => ?_, by rw [prL_simple]; exact h.2⟩
  rw [CXV.proj_pr (CXV.prL_spec cs K)]
  obtain ⟨h1, h2⟩ := (mem_PR _).1 hb
  refine h.1 _ ((mem_PR cs).2 ⟨(mem_RR cs).1 (CXV.em_RR cs ((mem_RR _).2 h1)), fun i => ?_⟩) fun h3 => hne ?_
  · by_cases hi : i ∈ K
    · have : em K b i = b (⟨i, hi⟩ : K) := FUSSLINK.em_at b ⟨i, hi⟩
      rw [this]; exact h2 _
    · have : em K b i = 0 := FUSSLINK.em_off b hi
      rw [this]
  · rw [← FUSSLINK.em_simple] at h3
    exact Finsupp.mapDomain_injective Subtype.val_injective h3

variable (T : St cs χ m ω p q N P π ω' p' q')
include T

/-- the comparison of `loc` in each direction `ζ` of the tube -/
theorem loc_c {c : Fin n} {l : P c} {A : ℝ} (hA : ∀ᶠ x in 𝓝 ζ₀, ∀ x' : B → ℝ, x = re2c x' → x' ∈ oCh M → p l.1 =ᶠ[𝓝 x] fun y => (A : ℂ) * p' c l (π c y)) {ζ : B → ℂ} (hζ : ζ ∈ tube M) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ζ₀ + (r : ℂ) • ζ ∈ tube M ∧ ContinuousAt (π c) (ζ₀ + (r : ℂ) • ζ) ∧ π c (ζ₀ + (r : ℂ) • ζ) ∈ tube (F13.restrictMatrix M (P c)) ∧ p l.1 =ᶠ[𝓝 (ζ₀ + (r : ℂ) • ζ)] fun y => (A : ℂ) * p' c l (π c y) := by
  obtain ⟨v, hv⟩ := CLHREAL.rho_ex cs
  have hv' : cv v ∈ tube M := fun k => by rw [CLHREAL.pr_cv, hv]; simp
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((T.D c).cont.and (T.D c).pull)
  have hK : ∀ ξ ∈ segment ℝ (cv v) ζ, ξ ∈ tube M := fun ξ h => convex_tube.segment_subset hv' hζ h
  filter_upwards [small (seg_cpt (cv v) ζ) ζ₀ hρ, into (T.D c).der (T.D c).zero (seg_cpt (cv v) ζ) isOpen_tube fun ξ h => prL_tube (cs := cs) (P c) (hK ξ h), self_mem_nhdsWithin, (X_lim ω N v).eventually hA] with r a1 a2 a3 a4
  have a3 : 0 < r := a3
  let G : Set (B → ℂ) := {x | x ∈ Metric.ball ζ₀ ρ ∧ x ∈ tube M ∧ π c x ∈ tube (F13.restrictMatrix M (P c))}
  have hGo : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx.1, isOpen_tube.mem_nhds hx.2.1, (hb x hx.1).1.eventually (isOpen_tube.mem_nhds hx.2.2)] with y a1 a2 a3 using ⟨a1, a2, a3⟩
  have hin : ∀ ξ ∈ segment ℝ (cv v) ζ, ζ₀ + (r : ℂ) • ξ ∈ G := fun ξ h => ⟨a1 ξ h, z_tube T.hω a3 (hK ξ h), tube_cone a3 (a2 ξ h)⟩
  have h1 := hin ζ (right_mem_segment ℝ _ _)
  refine ⟨h1.2.1, (hb _ h1.1).1, h1.2.2, ?_⟩
  refine seg_eq hGo (fun x hx => ((T.E.bv l.1).1 x hx.2.1).1) (fun x hx => analyticAt_const.mul ((hb x hx.1).2 (nm_iff.1 (OBEDGE.noMirror_tube cs) x hx.2.1) _ (((T.E' c).bv l).1 _ hx.2.2)).1) (x := ζ₀ + (r : ℂ) • cv v) (fun w hw => ?_) ?_
  · obtain ⟨ξ, hξ, rfl⟩ := seg_map hw
    exact hin ξ hξ
  · have := a4 _ rfl (X_oCh T.hω N hv a3)
    rwa [re_X] at this

/-- **transport of a half turn through `D_j`** to a component -/
theorem turn_core {d : Fin n} {l : P d} {A : ℝ} (hA : ∀ᶠ x in 𝓝 ζ₀, ∀ x' : B → ℝ, x = re2c x' → x' ∈ oCh M → p l.1 =ᶠ[𝓝 x] fun y => (A : ℂ) * p' d l (π d y))
    {j : B} (hj : j ∉ N) {s : ℝ} (hs : s = 1 ∨ s = -1) {g : (B → ℂ) → ℂ} (h : IsTurnm cs χ m s j (p l.1) g)
    {O : Set (P d → ℂ)} (hO : IsOpen O) (hcone : ∀ r : ℝ, 0 < r → ∀ y, ((r : ℂ))⁻¹ • y ∈ O → y ∈ O) (hin : ∀ ζ ∈ Dj cs s j, CXV.prL cs (P d) ζ ∈ O)
    {F' : (P d → ℂ) → ℂ} (hF' : ∀ y ∈ O, IsSolm (pcs cs (P d)) (pchi χ (P d)) m F' y) (he : ∀ y ∈ tube (F13.restrictMatrix M (P d)), y ∈ O → F' y = p' d l y) :
    ∃ ζ ∈ tube M, ∀ᶠ r : ℝ in 𝓝[>] 0, π d (ζ₀ + (r : ℂ) • wC cs (cs.simple j) ζ) ∈ O ∧ ContinuousAt (π d) (ζ₀ + (r : ℂ) • wC cs (cs.simple j) ζ) ∧ wC cs (cs.simple j) (ζ₀ + (r : ℂ) • ζ) = ζ₀ + (r : ℂ) • wC cs (cs.simple j) ζ ∧
      ∀ᶠ y in 𝓝 (ζ₀ + (r : ℂ) • ζ), g y = A * F' (π d (wC cs (cs.simple j) y)) := by
  obtain ⟨v, hv⟩ := CLHREAL.rho_ex cs
  obtain ⟨F, f1, f2, f3⟩ := h
  have b1 := CLHREAL.pt_tube hs hv (s • v) (M := M)
  have b2 := CLHREAL.pt_Dj cs hs hv (j := j)
  have b3 := CLHREAL.pt_tube hs hv (s • F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) v) (M := M)
  have b4 : wC cs (cs.simple j) (ptt v (s • F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) v)) ∈ Dj cs s j := CLHREAL.pt_pre cs hs hv
  set ξ₀ := ptt v (s • v)
  set ζ := ptt v (s • F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) v)
  refine ⟨ζ, b3, ?_⟩
  have hz0 : wC cs (cs.simple j) ζ₀ = ζ₀ := HREALM.wall_fix cs (by rw [z_val T.hω, ite_eq_right hj, Complex.ofReal_zero])
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((T.D d).cont.and (T.D d).pull)
  have hK : ∀ ξ ∈ segment ℝ ξ₀ (wC cs (cs.simple j) ζ), ξ ∈ Dj cs s j := fun ξ h => (convex_Dj cs s j).segment_subset b2 b4 h
  filter_upwards [small (seg_cpt ξ₀ (wC cs (cs.simple j) ζ)) ζ₀ hρ, into (T.D d).der (T.D d).zero (seg_cpt ξ₀ (wC cs (cs.simple j) ζ)) hO fun ξ h => hin ξ (hK ξ h), self_mem_nhdsWithin, loc_c T hA b1] with r a1 a2 a3 a4
  have a3 : 0 < r := a3
  let G : Set (B → ℂ) := {x | x ∈ Metric.ball ζ₀ ρ ∧ x ∈ Dj cs s j ∧ π d x ∈ O}
  have hGo : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx.1, (isOpen_Dj cs s j).mem_nhds hx.2.1, (hb x hx.1).1.eventually (hO.mem_nhds hx.2.2)] with y a1 a2 a3 using ⟨a1, a2, a3⟩
  have hGin : ∀ ξ ∈ segment ℝ ξ₀ (wC cs (cs.simple j) ζ), ζ₀ + (r : ℂ) • ξ ∈ G := fun ξ h => ⟨a1 ξ h, z_Dj T.hω a3 (hK ξ h), hcone r a3 _ (a2 ξ h)⟩
  have h0 := hGin ξ₀ (left_mem_segment ℝ _ _)
  have h1 := hGin _ (right_mem_segment ℝ ξ₀ (wC cs (cs.simple j) ζ))
  have hw : wC cs (cs.simple j) (ζ₀ + (r : ℂ) • ζ) = ζ₀ + (r : ℂ) • wC cs (cs.simple j) ζ := by rw [map_add, map_smul, hz0]
  refine ⟨h1.2.2, (hb _ h1.1).1, hw, ?_⟩
  have h2 : F =ᶠ[𝓝 (ζ₀ + (r : ℂ) • wC cs (cs.simple j) ζ)] fun y => (A : ℂ) * F' (π d y) := by
    refine seg_eq hGo (fun x hx => (f1 x hx.2.1).1) (fun x hx => analyticAt_const.mul ((hb x hx.1).2 (nm_iff.1 (noM_Dj cs s j) x hx.2.1) _ (hF' _ hx.2.2)).1) (x := ζ₀ + (r : ℂ) • ξ₀) (fun w hw => ?_) ?_
    · obtain ⟨ξ, hξ, rfl⟩ := seg_map hw
      exact hGin ξ hξ
    · filter_upwards [a4.2.2.2, isOpen_tube.mem_nhds a4.1, hGo.mem_nhds h0, a4.2.1.eventually (isOpen_tube.mem_nhds a4.2.2.1)] with y c1 c2 c3 c4
      show F y = A * F' (π d y)
      rw [f2 y c2 c3.2.1, c1, he _ c4 c3.2.2]
  rw [← hw] at h2 h1
  filter_upwards [(wC cs (cs.simple j)).continuous.continuousAt.eventually h2, isOpen_tube.mem_nhds (z_tube (N := N) T.hω a3 b3), (wC cs (cs.simple j)).continuous.continuousAt.eventually ((isOpen_Dj cs s j).mem_nhds h1.2.1)] with y c1 c2 c3
  rw [f3 y c2 (by rw [wa_eq]; exact c3), wa_eq, c1]

/-- a multiple of `p_j` that is zero near one point of the tube is zero -/
theorem zero_of {j : B} {a : ℂ} {x : B → ℂ} (hx : x ∈ tube M) (h : ∀ᶠ y in 𝓝 x, a * p j y = 0) : a = 0 := by
  refine HREALM.EBm.ne cs T.E T.hM T.hω (j := j) fun z hz => ?_
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := fun y => a * p j y) (g := fun _ => 0) (fun z hz => analyticAt_const.mul ((T.E.bv j).1 z hz).1) (fun _ _ => analyticAt_const) convex_tube.isPreconnected hx h hz

/-- **one component**: the numbers of the half turns are those of the component, up to positive factors -/
theorem num_same {c : Fin n} (j l : P c) {s : ℝ} (hs : s = 1 ∨ s = -1) {a a' : ℂ} (h : IsTurnm cs χ m s j.1 (p l.1) fun z => p l.1 z + a * p j.1 z)
    (h' : IsTurnm (pcs cs (P c)) (pchi χ (P c)) m s j (p' c l) fun z => p' c l z + a' * p' c j z) {A A' : ℝ} (hA' : 0 < A')
    (hA : ∀ᶠ x in 𝓝 ζ₀, ∀ x' : B → ℝ, x = re2c x' → x' ∈ oCh M → p l.1 =ᶠ[𝓝 x] fun y => (A : ℂ) * p' c l (π c y))
    (hA2 : ∀ᶠ x in 𝓝 ζ₀, ∀ x' : B → ℝ, x = re2c x' → x' ∈ oCh M → p j.1 =ᶠ[𝓝 x] fun y => (A' : ℂ) * p' c j (π c y)) : a * A' = A * a' := by
  classical
  have hjN : j.1 ∉ N := (T.hP.cover j.1).2 ⟨c, j.2⟩
  obtain ⟨F', f1, f2, f3⟩ := h'
  obtain ⟨ζ, hζ, h1⟩ := turn_core T hA hjN hs h (isOpen_Dj (pcs cs (P c)) s j) (fun r hr y hy => Dj_cone hr hy) (fun ζ hζ => prL_Dj (P c) j hζ) f1 f2
  have hz0 : wC cs (cs.simple j.1) ζ₀ = ζ₀ := HREALM.wall_fix cs (by rw [z_val T.hω, ite_eq_right hjN, Complex.ofReal_zero])
  have heq := T.eqv (cs.simple j.1) (fun d => if h : d = c then (pcs cs (P d)).simple ⟨j.1, h ▸ j.2⟩ else 1) hz0 (pts_simple T.hP j)
  have heq' := (tendsto_z ζ₀ ζ).eventually heq.eventually_nhds
  obtain ⟨r, ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩, ⟨b1, b2, b3, b4⟩, ⟨-, -, -, c4⟩⟩ := ((h1.and (heq'.and self_mem_nhdsWithin)).and ((loc_c T hA hζ).and (loc_c T hA2 hζ))).exists
  have hz : a - A / A' * a' = 0 := by
    refine zero_of T (j := j.1) b1 ?_
    rw [← a3] at a1 a2
    filter_upwards [a4, a5, b4, c4, b2.eventually (isOpen_tube.mem_nhds b3), ((a2.comp (wC cs (cs.simple j.1)).continuous.continuousAt).eventually ((isOpen_Dj _ s j).mem_nhds a1))] with y d1 d2 d3 d4 d5 d6
    have d7 := d2 c
    rw [dif_pos rfl] at d7
    have d6 : π c (wC cs (cs.simple j.1) y) ∈ Dj (pcs cs (P c)) s j := d6
    rw [d7] at d1 d6
    have d8 := f3 _ d5 (by rw [wa_eq]; exact d6)
    rw [wa_eq] at d8
    rw [← d8, d3] at d1
    rw [d4] at d1 ⊢
    have : (A' : ℂ) ≠ 0 := by exact_mod_cast hA'.ne'
    field_simp
    linear_combination d1
  have : (A' : ℂ) ≠ 0 := by exact_mod_cast hA'.ne'
  field_simp at hz
  linear_combination hz

/-- **two components**: the half turn is trivial -/
theorem num_diff {c d : Fin n} (hcd : d ≠ c) (j : P c) (l : P d) {s : ℝ} (hs : s = 1 ∨ s = -1) {a : ℂ} (h : IsTurnm cs χ m s j.1 (p l.1) fun z => p l.1 z + a * p j.1 z) : a = 0 := by
  classical
  have hjN : j.1 ∉ N := (T.hP.cover j.1).2 ⟨c, j.2⟩
  obtain ⟨A, -, hA⟩ := T.loc d l
  have hDt : ∀ ζ ∈ Dj cs s j.1, CXV.prL cs (P d) ζ ∈ tube (F13.restrictMatrix M (P d)) := fun ζ hζ i => by
    rw [prL_simple]
    refine ((mem_Dj cs).1 hζ).1 _ (CLHREAL.simple_PR cs i.1) fun h => ?_
    have h2 : i.1 = j.1 := Finsupp.single_left_injective one_ne_zero h
    exact Set.disjoint_left.1 (T.hP.disj d c hcd) i.2 (h2 ▸ j.2)
  obtain ⟨ζ, hζ, h1⟩ := turn_core T hA hjN hs h isOpen_tube (fun r hr y hy => tube_cone hr hy) hDt ((T.E' d).bv l).1 (fun _ _ _ => rfl)
  have hz0 : wC cs (cs.simple j.1) ζ₀ = ζ₀ := HREALM.wall_fix cs (by rw [z_val T.hω, ite_eq_right hjN, Complex.ofReal_zero])
  have heq := T.eqv (cs.simple j.1) (fun d => if h : d = c then (pcs cs (P d)).simple ⟨j.1, h ▸ j.2⟩ else 1) hz0 (pts_simple T.hP j)
  have heq' := (tendsto_z ζ₀ ζ).eventually heq.eventually_nhds
  obtain ⟨r, ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩, ⟨b1, b2, b3, b4⟩⟩ := ((h1.and (heq'.and self_mem_nhdsWithin)).and (loc_c T hA hζ)).exists
  refine zero_of T (j := j.1) b1 ?_
  filter_upwards [a4, a5, b4] with y d1 d2 d3
  have d7 := d2 d
  rw [dif_neg hcd, wC_one] at d7
  rw [d7, d3] at d1
  linear_combination d1
end Main
end MilnorFibres.WallTurns
#print axioms MilnorFibres.WallTurns.num_same
#print axioms MilnorFibres.WallTurns.num_diff
