/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Extra.Bouq
public import Library.MilnorTools.AngOfPos
public import Library.MilnorTools.HopfGeTwo
public import Library.MilnorTools.InnerSmulSmul
public import Library.MilnorTools.HeqOfHomotopic

@[expose] public section

/-!
# Fixed planes at odd level: the logarithm on the faces and the count of the faces

HAND PROOF. Let `K` be the part of a fixed plane over the complex, a cone with a retraction `ρ`, and let `D = m h + 2`. (1) On the open faces of the plane, that
is, on the components of the complement of the multiples of `K`, a logarithm is chosen; on the circles through `K` the branches are joined by a weighted mean
(`sm`, `sm_cont`). `form2`: if there are at most `D` faces (`AtMost`), and each face contains a point whose line is kept by each group element that keeps the
face (`LineFix`), then there is a homogeneous invariant function of degree `D` with a continuous argument on `K`. The faces are permuted by the group, and one
representative is chosen in each orbit. (2) `lineFix`: let a group element that is not a scalar keep a face. It has two eigenlines in the plane, and exactly one
of them is in the face. The proof compares continuous logarithms of the linear forms that vanish on the lines: with none of the lines in the face (`atleast`),
or with both (`atmost`), the two different eigenvalues give a contradiction. A count of fixed points of a finite group then gives one line for the whole
stabilizer. (3) `atMost_of_rank`: more than `D` faces would give `D` functions without zero on `K` such that no nontrivial product of integer powers has a
continuous logarithm. (4) `glog`: this cannot occur. `K` is a deformation of a finite connected graph with a free action of the cyclic group `C` of order `D`,
and `V - E = |C| (2 - D)`. The conditions for a logarithm are a linear system over `ℤ` with more unknowns than equations, one equation for each orbit of edges
and one for the base point; so there is a nontrivial solution. (5) `planerank` supplies the graph and the count, from the wedge of spheres (`chi_w`).
`oddplanes` puts (1) to (4) together.

FIDELITY. Support file. It states no printed result of the paper.
-/

set_option autoImplicit false


section

noncomputable section

namespace Fr1Pl

open Topology Filter Set

/-- a continuous function without zero on the plane has a continuous logarithm -/
theorem clog {φ : ℂ → ℂ} (hφ : Continuous φ) (h0 : ∀ t, φ t ≠ 0) : ∃ h : ℂ → ℂ, Continuous h ∧ ∀ t, φ t = Complex.exp (h t) := by
  let F : C(ℂ, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨φ t, h0 t⟩, hφ.subtype_mk _⟩
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 (Complex.log (φ 0)) (Subtype.ext (Complex.exp_log (h0 0)))
  exact ⟨G, G.continuous, fun t => (congrArg Subtype.val (congrFun hG t)).symm⟩

/-- two continuous logarithms of one function on a preconnected set differ by a constant -/
theorem log_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b) (h : ∀ x, Complex.exp (a x) = Complex.exp (b x)) (x y : X) : a x - b x = a y - b y := by
  choose k hk using fun x => Complex.exp_eq_exp_iff_exists_int.1 (h x)
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hc : Continuous k := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    have : ((↑) : ℤ → ℝ) ∘ k = fun x => ((a x - b x) / (2 * Real.pi * Complex.I)).re := funext fun x => by
      change (k x : ℝ) = _
      have : (a x - b x) / (2 * Real.pi * Complex.I) = ((k x : ℝ) : ℂ) := by rw [hk x, add_sub_cancel_left, mul_div_assoc, div_self hp, mul_one]; push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp ((ha.sub hb).div_const _)
  have := PreconnectedSpace.constant inferInstance hc (x := x) (y := y)
  rw [hk x, hk y, this, add_sub_cancel_left, add_sub_cancel_left]

/-- `φ` is a power of `t - t₀` times a continuous function that is not 0 at `t₀` -/
def LZ (φ : ℂ → ℂ) (t₀ : ℂ) : Prop := ∃ (n : ℕ) (c : ℂ → ℂ), ContinuousAt c t₀ ∧ c t₀ ≠ 0 ∧ ∀ᶠ t in 𝓝 t₀, φ t = (t - t₀) ^ n * c t

theorem LZ.punct {φ : ℂ → ℂ} {t₀ : ℂ} (h : LZ φ t₀) : ∀ᶠ t in 𝓝[≠] t₀, φ t ≠ 0 := by
  obtain ⟨n, c, hc, h0, h⟩ := h
  have h1 := (hc.eventually_ne h0).filter_mono (nhdsWithin_le_nhds (s := {t₀}ᶜ))
  filter_upwards [h1, h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t a b d
  rw [b]; exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 d)) a

/-- a continuous function with finitely many zeros, each of finite order, is a polynomial times a continuous function without zero -/
theorem fact (Z : Finset ℂ) : ∀ φ : ℂ → ℂ, Continuous φ → (∀ t, φ t = 0 → t ∈ Z) → (∀ t, LZ φ t) →
    ∃ (n : ℂ → ℕ) (w : ℂ → ℂ), Continuous w ∧ (∀ t, w t ≠ 0) ∧ ∀ t, φ t = (∏ i ∈ Z, (t - i) ^ n i) * w t := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact fun φ hφ h0 _ => ⟨fun _ => 0, φ, hφ, fun t h => absurd (h0 t h) (Finset.notMem_empty t), fun t => by simp⟩
  | insert a Z ha ih =>
    intro φ hφ h0 hl
    obtain ⟨n, c, hc, hc0, hn⟩ := hl a
    let ψ : ℂ → ℂ := fun t => if t = a then c a else φ t / (t - a) ^ n
    have ψa : ψ a = c a := if_pos rfl
    have ψn : ∀ t, t ≠ a → ψ t = φ t / (t - a) ^ n := fun t h => if_neg h
    have e1 : ∀ᶠ t in 𝓝 a, ψ t = c t := by
      filter_upwards [hn] with t ht
      by_cases h : t = a
      · rw [h, ψa]
      · rw [ψn t h, ht, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 h))]
    have e2 : ∀ t, t ≠ a → ∀ᶠ s in 𝓝 t, ψ s = φ s / (s - a) ^ n := fun t h => by
      filter_upwards [isOpen_ne.mem_nhds h] with s hs using ψn s hs
    have hψ : Continuous ψ := continuous_iff_continuousAt.2 fun t => by
      by_cases h : t = a
      · subst h; exact hc.congr (e1.mono fun _ h => h.symm)
      · refine ContinuousAt.congr ?_ ((e2 t h).mono fun _ h => h.symm)
        exact hφ.continuousAt.div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 h))
    obtain ⟨k, w, hw, w0, hk⟩ := ih ψ hψ (fun t ht => by
        have h : t ≠ a := fun h => hc0 (by rw [← ψa, ← h]; exact ht)
        rw [ψn t h] at ht
        have h1 := (div_eq_zero_iff.1 ht).resolve_right (pow_ne_zero _ (sub_ne_zero.2 h))
        exact (Finset.mem_insert.1 (h0 t h1)).resolve_left h) (fun t => by
        by_cases h : t = a
        · subst h
          exact ⟨0, ψ, hψ.continuousAt, by rw [ψa]; exact hc0, Eventually.of_forall fun s => by simp⟩
        · obtain ⟨n', c', a1, a2, a3⟩ := hl t
          refine ⟨n', fun s => c' s / (s - a) ^ n, a1.div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 h)), div_ne_zero a2 (pow_ne_zero _ (sub_ne_zero.2 h)), ?_⟩
          filter_upwards [a3, e2 t h] with s b1 b2
          rw [b2, b1]; ring)
    refine ⟨fun i => if i = a then n else k i, w, hw, w0, fun t => ?_⟩
    rw [Finset.prod_insert ha]
    simp only [if_pos]
    have e3 : ∏ i ∈ Z, (t - i) ^ (if i = a then n else k i) = ∏ i ∈ Z, (t - i) ^ k i := Finset.prod_congr rfl fun i hi => by
      rw [if_neg]; rintro rfl; exact ha hi
    rw [e3, mul_assoc, ← hk t]
    by_cases h : t = a
    · rw [h, ψa]
      have := hn.self_of_nhds
      rw [this]
    · rw [ψn t h, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 h))]

/-- **the plane form in one chart.** `φ` is the restriction to the line `(1, t)` of a function of degree `D` on `ℂ² - 0`, `φ₂` the restriction to `(s, 1)`, not 0 at `s = 0`. Then the zeros give a polynomial of degree exactly `D`, and the quotient has a continuous logarithm on the whole projective line. -/
theorem chart {D : ℕ} {φ φ₂ : ℂ → ℂ} (hφ : Continuous φ) (hφ₂ : Continuous φ₂) (h : ∀ s, s ≠ 0 → φ₂ s = s ^ D * φ s⁻¹) (h0 : φ₂ 0 ≠ 0) (hl : ∀ t, LZ φ t) :
    ∃ (Z : Finset ℂ) (n : ℂ → ℕ) (H H₂ : ℂ → ℂ) (ε : ℝ), ∑ i ∈ Z, n i = D ∧ Continuous H ∧ Continuous H₂ ∧ 0 < ε ∧ (∀ t, φ t = (∏ i ∈ Z, (t - i) ^ n i) * Complex.exp (H t)) ∧
      φ₂ 0 = Complex.exp (H₂ 0) ∧ ∀ s, s ≠ 0 → ‖s‖ ≤ ε → H s⁻¹ = H₂ s := by
  classical
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (hφ₂.continuousAt.eventually_ne h0)
  have big : ∀ t, φ t = 0 → t ∈ Metric.closedBall (0 : ℂ) δ⁻¹ := fun t ht => by
    rw [mem_closedBall_zero_iff]
    by_contra h1
    push Not at h1
    have t0 : t ≠ 0 := fun h2 => by rw [h2, norm_zero] at h1; exact absurd h1 (not_lt.2 (inv_pos.2 δ0).le)
    refine hδ t⁻¹ ?_ ?_
    · rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ δ0 h1
    · rw [h _ (inv_ne_zero t0), inv_inv, ht, mul_zero]
  have fin : {t | φ t = 0}.Finite := by
    by_contra hinf
    obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall (0 : ℂ) δ⁻¹) big
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx ((hl x).punct.mono fun _ h => h)
  obtain ⟨n, w, hw, w0, hn⟩ := fact fin.toFinset φ hφ (fun t ht => fin.mem_toFinset.2 ht) hl
  set Z := fin.toFinset
  set d := ∑ i ∈ Z, n i
  let P₂ : ℂ → ℂ := fun s => ∏ i ∈ Z, (1 - i * s) ^ n i
  have cP₂ : Continuous P₂ := continuous_finsetProd _ fun i _ => by fun_prop
  have P₂0 : P₂ 0 = 1 := by simp [P₂]
  have hP : ∀ s, s ≠ 0 → s ^ d * ∏ i ∈ Z, (s⁻¹ - i) ^ n i = P₂ s := fun s hs => by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow, mul_sub, mul_inv_cancel₀ hs, mul_comm s i]
  obtain ⟨δ', δ'0, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 (cP₂.continuousAt.eventually_ne (by rw [P₂0]; exact one_ne_zero : P₂ 0 ≠ 0))
  let ε : ℝ := min δ δ' / 2
  have ε0 : 0 < ε := half_pos (lt_min δ0 δ'0)
  let r : ℂ → ℂ := fun s => ((ε / max ε ‖s‖ : ℝ) : ℂ) * s
  have hm : ∀ s : ℂ, 0 < max ε ‖s‖ := fun s => lt_max_of_lt_left ε0
  have cr : Continuous r := (Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.max continuous_norm) fun s => (hm s).ne')).mul continuous_id
  have r1 : ∀ s, ‖r s‖ ≤ ε := fun s => by
    change ‖_ * s‖ ≤ ε
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ε0.le (hm s).le), div_mul_eq_mul_div, div_le_iff₀ (hm s)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) ε0.le
  have r2 : ∀ s, ‖s‖ ≤ ε → r s = s := fun s hs => by
    change ((ε / max ε ‖s‖ : ℝ) : ℂ) * s = s
    rw [max_eq_left hs, div_self ε0.ne', Complex.ofReal_one, one_mul]
  have εδ : ε < δ := by have := min_le_left δ δ'; have := lt_min δ0 δ'0; change min δ δ' / 2 < δ; linarith
  have εδ' : ε < δ' := by have := min_le_right δ δ'; have := lt_min δ0 δ'0; change min δ δ' / 2 < δ'; linarith
  have n1 : ∀ s, φ₂ (r s) ≠ 0 := fun s => hδ _ (by rw [mem_ball_zero_iff]; exact (r1 s).trans_lt εδ)
  have n2 : ∀ s, P₂ (r s) ≠ 0 := fun s => hδ' _ (by rw [mem_ball_zero_iff]; exact (r1 s).trans_lt εδ')
  obtain ⟨A, cA, hA⟩ := clog hw w0
  obtain ⟨A₂, cA₂, hA₂⟩ := clog (φ := fun s => φ₂ (r s) / P₂ (r s)) ((hφ₂.comp cr).div (cP₂.comp cr) n2) fun s => div_ne_zero (n1 s) (n2 s)
  have key : ∀ s, s ≠ 0 → ‖s‖ ≤ ε → s ^ D * Complex.exp (A s⁻¹) = s ^ d * Complex.exp (A₂ s) := fun s hs hs' => by
    rw [← hA, ← hA₂, r2 s hs']
    have h1 := h s hs
    have h2 : P₂ s ≠ 0 := by rw [← r2 s hs']; exact n2 s
    rw [hn, ← mul_assoc] at h1
    have h3 := hP s hs
    field_simp
    rw [h1, ← h3]; ring
  let S : Set ℂ := {z | z.re ≤ Real.log ε}
  haveI : PreconnectedSpace S := Subtype.preconnectedSpace ((convex_halfSpace_re_le _).isPreconnected)
  let a : S → ℂ := fun z => (D : ℂ) * z.1 + A (Complex.exp z.1)⁻¹
  let b : S → ℂ := fun z => (d : ℂ) * z.1 + A₂ (Complex.exp z.1)
  have ca : Continuous a := (continuous_const.mul continuous_subtype_val).add (cA.comp ((Complex.continuous_exp.comp continuous_subtype_val).inv₀ fun z => Complex.exp_ne_zero _))
  have cb : Continuous b := (continuous_const.mul continuous_subtype_val).add (cA₂.comp (Complex.continuous_exp.comp continuous_subtype_val))
  have nS : ∀ z ∈ S, ‖Complex.exp z‖ ≤ ε := fun z hz => by
    rw [Complex.norm_exp, ← Real.exp_log ε0]; exact Real.exp_le_exp.2 hz
  have hab : ∀ z, Complex.exp (a z) = Complex.exp (b z) := fun z => by
    have h1 := key _ (Complex.exp_ne_zero z.1) (nS z.1 z.2)
    change Complex.exp ((D : ℂ) * z.1 + _) = Complex.exp ((d : ℂ) * z.1 + _)
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]; exact h1
  have hc := log_const ca cb hab
  have hz0 : ((Real.log ε : ℝ) : ℂ) ∈ S := by change (((Real.log ε : ℝ) : ℂ)).re ≤ _; rw [Complex.ofReal_re]
  have hz1 : ((Real.log ε : ℝ) : ℂ) + 2 * Real.pi * Complex.I ∈ S := by change (((Real.log ε : ℝ) : ℂ) + 2 * Real.pi * Complex.I).re ≤ _; simp
  have hdD : d = D := by
    have h1 := hc ⟨_, hz1⟩ ⟨_, hz0⟩
    change ((D : ℂ) * (((Real.log ε : ℝ) : ℂ) + 2 * Real.pi * Complex.I) + A (Complex.exp (((Real.log ε : ℝ) : ℂ) + 2 * Real.pi * Complex.I))⁻¹) - ((d : ℂ) * (((Real.log ε : ℝ) : ℂ) + 2 * Real.pi * Complex.I) + A₂ (Complex.exp (((Real.log ε : ℝ) : ℂ) + 2 * Real.pi * Complex.I))) =
      ((D : ℂ) * ((Real.log ε : ℝ) : ℂ) + A (Complex.exp ((Real.log ε : ℝ) : ℂ))⁻¹) - ((d : ℂ) * ((Real.log ε : ℝ) : ℂ) + A₂ (Complex.exp ((Real.log ε : ℝ) : ℂ))) at h1
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one] at h1
    have h2 : (2 * Real.pi * Complex.I : ℂ) * ((D : ℂ) - d) = 0 := by linear_combination h1
    have h3 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left Complex.two_pi_I_ne_zero)
    exact_mod_cast h3.symm
  let c : ℂ := a ⟨_, hz0⟩ - b ⟨_, hz0⟩
  have c1 : Complex.exp c = 1 := by change Complex.exp (_ - _) = 1; rw [Complex.exp_sub, hab, div_self (Complex.exp_ne_zero _)]
  refine ⟨Z, n, A, fun s => A₂ s + c, ε, hdD, cA, cA₂.add continuous_const, ε0, fun t => by rw [← hA]; exact hn t, ?_, fun s hs hs' => ?_⟩
  · have h1 := hA₂ 0
    have h2 : r 0 = 0 := r2 0 (by rw [norm_zero]; exact ε0.le)
    simp only [h2, P₂0, div_one] at h1
    rw [h1, Complex.exp_add, c1, mul_one]
  · have hs2 : Complex.log s ∈ S := by
      change (Complex.log s).re ≤ _; rw [Complex.log_re]; exact Real.log_le_log (norm_pos_iff.2 hs) hs'
    have h1 := hc ⟨_, hs2⟩ ⟨_, hz0⟩
    change ((D : ℂ) * Complex.log s + A (Complex.exp (Complex.log s))⁻¹) - ((d : ℂ) * Complex.log s + A₂ (Complex.exp (Complex.log s))) = c at h1
    rw [Complex.exp_log hs, hdD] at h1
    linear_combination h1

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- near each of its zeros `x ≠ 0` the function `G` is a continuous function without zero times a holomorphic function that is not locally 0 -/
def HolZ (G : V → ℂ) : Prop := ∀ x, x ≠ 0 → G x = 0 → ∃ a v : V → ℂ, ContinuousAt a x ∧ a x ≠ 0 ∧ AnalyticAt ℂ v x ∧ (∀ᶠ y in 𝓝 x, G y = a y * v y) ∧ ¬ ∀ᶠ y in 𝓝 x, v y = 0

theorem HolZ.not_zero {G : V → ℂ} (h : HolZ G) {x : V} (hx : x ≠ 0) : ¬ ∀ᶠ y in 𝓝 x, G y = 0 := fun h0 => by
  obtain ⟨a, v, ca, a0, -, e, hv⟩ := h x hx h0.self_of_nhds
  refine hv ?_
  filter_upwards [h0, e, ca.eventually_ne a0] with y h1 h2 h3
  rw [h1] at h2; exact (mul_eq_zero.1 h2.symm).resolve_left h3

/-- coordinates of a plane with a given first vector -/
theorem coords (h2 : Module.finrank ℂ V = 2) {q1 : V} (h : q1 ≠ 0) : ∃ (q0 : V) (L : V ≃ₗ[ℂ] (Fin 2 → ℂ)), (∀ y, y = L y 0 • q1 + L y 1 • q0) ∧ L q1 0 = 1 ∧ L q1 1 = 0 ∧ L q0 0 = 0 ∧ L q0 1 = 1 := by
  obtain ⟨q0, hq⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℂ) (by rw [h2]; norm_num) h
  let b := basisOfLinearIndependentOfCardEqFinrank hq (by rw [h2]; rfl)
  have b0 : b 0 = q1 := by simp [b]
  have b1 : b 1 = q0 := by simp [b]
  refine ⟨q0, b.equivFun, fun y => ?_, ?_, ?_, ?_, ?_⟩
  · have := b.sum_equivFun y
    rw [Fin.sum_univ_two, b0, b1] at this; exact this.symm
  all_goals first | rw [← b0] | rw [← b1]
  all_goals simp [Module.Basis.equivFun_apply]

theorem plane (h2 : Module.finrank ℂ V = 2) {D : ℕ} {G : V → ℂ} (cG : ContinuousOn G {0}ᶜ) (hom : ∀ c : ℂ, c ≠ 0 → ∀ x, x ≠ 0 → G (c • x) = c ^ D * G x) (hz : HolZ G) :
    ∃ g H : V → ℂ, PolF D g ∧ ContinuousOn H {0}ᶜ ∧ (∀ c : ℂ, c ≠ 0 → ∀ x, H (c • x) = H x) ∧ (∀ x, x ≠ 0 → G x = g x * Complex.exp (H x)) ∧ ∃ x, x ≠ 0 ∧ g x ≠ 0 := by
  classical
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [h2]; norm_num)
  have cG' : ∀ x, x ≠ 0 → ContinuousAt G x := fun x hx => cG.continuousAt (isOpen_compl_singleton.mem_nhds hx)
  obtain ⟨q1, hq1, hG1⟩ : ∃ q1 : V, q1 ≠ 0 ∧ G q1 ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    by_contra h
    push Not at h
    exact hz.not_zero hx (by filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy using h y hy)
  obtain ⟨q0, L, hL, l1, l2, l3, l4⟩ := coords h2 hq1
  have cL : Continuous L := LinearMap.continuous_of_finiteDimensional L.toLinearMap
  have cL0 : Continuous fun y => L y 0 := (continuous_apply 0).comp cL
  have cL1 : Continuous fun y => L y 1 := (continuous_apply 1).comp cL
  have n0 : ∀ t : ℂ, q0 + t • q1 ≠ 0 := fun t h => by
    have := congrFun (congrArg L h) 1
    simp [l2, l4] at this
  have n1 : ∀ s : ℂ, q1 + s • q0 ≠ 0 := fun s h => by
    have := congrFun (congrArg L h) 0
    simp [l1, l3] at this
  have a0 : Continuous fun t : ℂ => q0 + t • q1 := by fun_prop
  have a1 : Continuous fun s : ℂ => q1 + s • q0 := by fun_prop
  let φ : ℂ → ℂ := fun t => G (q0 + t • q1)
  let φ₂ : ℂ → ℂ := fun s => G (q1 + s • q0)
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun t : ℂ => q0 + t • q1) (cG' _ (n0 t)) a0.continuousAt
  have cφ₂ : Continuous φ₂ := continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun s : ℂ => q1 + s • q0) (cG' _ (n1 t)) a1.continuousAt
  have pt : ∀ y : V, L y 1 ≠ 0 → y = L y 1 • (q0 + (L y 0 / L y 1) • q1) := fun y hy => by
    conv_lhs => rw [hL y]
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hy, add_comm]
  have Gy : ∀ y : V, L y 1 ≠ 0 → G y = L y 1 ^ D * φ (L y 0 / L y 1) := fun y hy => by
    conv_lhs => rw [pt y hy]
    exact hom _ hy _ (n0 _)
  have hl : ∀ t, LZ φ t := fun t => by
    by_cases h0 : φ t = 0
    · obtain ⟨a, v, ca, ha0, av, e, hv⟩ := hz _ (n0 t) h0
      have av1 : AnalyticAt ℂ (fun s : ℂ => v (q0 + s • q1)) t := by
        have h1 : AnalyticAt ℂ (fun s : ℂ => q0 + s • q1) t := by fun_prop
        exact AnalyticAt.comp (g := v) (f := fun s : ℂ => q0 + s • q1) av h1
      have nz : ¬ ∀ᶠ s in 𝓝 t, v (q0 + s • q1) = 0 := fun h1 => by
        have h3 : ∀ᶠ s in 𝓝 t, φ s = 0 := by
          filter_upwards [h1, a0.continuousAt.eventually e] with s b1 b2
          change G _ = 0; rw [b2, b1, mul_zero]
        refine hz.not_zero (n0 t) ?_
        have k1 : L (q0 + t • q1) 1 = 1 := by simp [l2, l4]
        have k0 : L (q0 + t • q1) 0 = t := by simp [l1, l3]
        have h4 : ContinuousAt (fun y => L y 0 / L y 1) (q0 + t • q1) := cL0.continuousAt.div cL1.continuousAt (by rw [k1]; exact one_ne_zero)
        have h5 : Tendsto (fun y => L y 0 / L y 1) (𝓝 (q0 + t • q1)) (𝓝 t) := by
          have := h4.tendsto; rwa [k1, k0, div_one] at this
        filter_upwards [h5.eventually h3, cL1.continuousAt.eventually_ne (by rw [k1]; exact one_ne_zero)] with y b1 b2
        rw [Gy y b2, b1, mul_zero]
      obtain ⟨n, c, ac, c0, hc⟩ := av1.exists_eventuallyEq_pow_smul_nonzero_iff.2 nz
      refine ⟨n, fun s => a (q0 + s • q1) * c s, (ContinuousAt.comp (f := fun s : ℂ => q0 + s • q1) ca a0.continuousAt).mul ac.continuousAt, mul_ne_zero ha0 c0, ?_⟩
      filter_upwards [hc, a0.continuousAt.eventually e] with s b1 b2
      change G _ = _; rw [b2, b1, smul_eq_mul]; ring
    · exact ⟨0, φ, cφ.continuousAt, h0, Eventually.of_forall fun s => by rw [pow_zero, one_mul]⟩
  have q2 : φ₂ 0 = G q1 := by change G (q1 + (0 : ℂ) • q0) = _; rw [zero_smul, add_zero]
  obtain ⟨Z, n, H1, H2, ε, hd, cH1, cH2, ε0, e1, e2, e3⟩ := chart (D := D) cφ cφ₂ (fun s hs => by
      change G _ = _ * G _
      rw [← hom s hs _ (n0 _), smul_add, smul_smul, mul_inv_cancel₀ hs, one_smul, add_comm]) (by rw [q2]; exact hG1) hl
  let p : MvPolynomial (Fin 2) ℂ := ∏ i ∈ Z, (MvPolynomial.X 0 - MvPolynomial.C i * MvPolynomial.X 1) ^ n i
  have hp : p.IsHomogeneous D := by
    rw [← hd]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_
    have h1 : (MvPolynomial.X 0 - MvPolynomial.C i * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := by
      refine (MvPolynomial.isHomogeneous_X _ _).sub ?_
      have := (MvPolynomial.isHomogeneous_C (Fin 2) i).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))
      rwa [zero_add] at this
    simpa using h1.pow (n i)
  let g : V → ℂ := fun y => MvPolynomial.eval (L y) p
  have hg : ∀ y, g y = ∏ i ∈ Z, (L y 0 - i * L y 1) ^ n i := fun y => by simp [g, p, map_prod]
  let H : V → ℂ := fun y => if L y 1 = 0 then H2 0 else H1 (L y 0 / L y 1)
  have H0 : ∀ y, L y 1 = 0 → H y = H2 0 := fun y h => if_pos h
  have Hn : ∀ y, L y 1 ≠ 0 → H y = H1 (L y 0 / L y 1) := fun y h => if_neg h
  have y0 : ∀ y, y ≠ 0 → L y 1 = 0 → L y 0 ≠ 0 := fun y hy h h' => hy (by rw [hL y, h, h', zero_smul, zero_smul, add_zero])
  have rel : ∀ y, y ≠ 0 → G y = g y * Complex.exp (H y) := fun y hy => by
    by_cases h : L y 1 = 0
    · rw [H0 y h, ← e2, q2, hg]
      have h3 : y = L y 0 • q1 := by conv_lhs => rw [hL y, h, zero_smul, add_zero]
      have h4 : G y = L y 0 ^ D * G q1 := by
        conv_lhs => rw [h3]
        exact hom _ (y0 y hy h) _ hq1
      rw [h4, ← hd, h, ← Finset.prod_pow_eq_pow_sum]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [mul_zero, sub_zero]
    · rw [Hn y h, Gy y h, e1, ← mul_assoc, hg]
      congr 1
      rw [← hd, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow, mul_sub, mul_div_cancel₀ _ h, mul_comm (L y 1) i]
  refine ⟨g, H, PolF.mk' hp L.toLinearMap, fun y hy => ContinuousAt.continuousWithinAt ?_, fun c hc y => ?_, rel, q1, hq1, fun h => hG1 (by rw [rel q1 hq1, h, zero_mul])⟩
  · by_cases h : L y 1 = 0
    · have hb := y0 y hy h
      have h3 : ContinuousAt (fun y => H2 (L y 1 / L y 0)) y := cH2.continuousAt.comp (f := fun y => L y 1 / L y 0) (cL1.continuousAt.div cL0.continuousAt hb)
      refine h3.congr ?_
      have h4 : ContinuousAt (fun y => ‖L y 1 / L y 0‖) y := (cL1.continuousAt.div cL0.continuousAt hb).norm
      have h5 : ∀ᶠ y' in 𝓝 y, ‖L y' 1 / L y' 0‖ < ε := h4.eventually (gt_mem_nhds (by change ‖L y 1 / L y 0‖ < ε; rw [h, zero_div, norm_zero]; exact ε0))
      filter_upwards [h5, cL0.continuousAt.eventually_ne hb] with y' b1 b2
      by_cases h6 : L y' 1 = 0
      · rw [H0 y' h6, h6, zero_div]
      · rw [Hn y' h6, ← e3 _ (div_ne_zero h6 b2) b1.le, inv_div]
    · have h3 : ContinuousAt (fun y => H1 (L y 0 / L y 1)) y := cH1.continuousAt.comp (f := fun y => L y 0 / L y 1) (cL0.continuousAt.div cL1.continuousAt h)
      refine h3.congr ?_
      filter_upwards [cL1.continuousAt.eventually_ne h] with y' b using (Hn y' b).symm
  · have k : ∀ i, L (c • y) i = c * L y i := fun i => by rw [map_smul]; rfl
    by_cases h : L y 1 = 0
    · rw [H0 y h, H0 _ (by rw [k, h, mul_zero])]
    · rw [Hn y h, Hn _ (by rw [k]; exact mul_ne_zero hc h), k, k, mul_div_mul_left _ _ hc]

/-- a continuous quotient of degree 0 of two forms of one degree is constant -/
theorem ratio (h2 : Module.finrank ℂ V = 2) {D : ℕ} {g g' R : V → ℂ} (hg : IsF D g) (hg' : IsF D g') (cR : ContinuousOn R {0}ᶜ) (hR : ∀ c : ℂ, c ≠ 0 → ∀ x, x ≠ 0 → R (c • x) = R x)
    (h : ∀ x, x ≠ 0 → g' x = R x * g x) (h0 : ∃ x, x ≠ 0 ∧ g x ≠ 0) : ∃ χ : ℂ, ∀ x, x ≠ 0 → R x = χ := by
  obtain ⟨q1, hq1, hG1⟩ := h0
  obtain ⟨q0, L, hL, l1, l2, l3, l4⟩ := coords h2 hq1
  have cR' : ∀ x, x ≠ 0 → ContinuousAt R x := fun x hx => cR.continuousAt (isOpen_compl_singleton.mem_nhds hx)
  have n0 : ∀ t : ℂ, q0 + t • q1 ≠ 0 := fun t h => by
    have := congrFun (congrArg L h) 1
    simp [l2, l4] at this
  have a0 : Continuous fun t : ℂ => q0 + t • q1 := by fun_prop
  have a1 : Continuous fun s : ℂ => q1 + s • q0 := by fun_prop
  have da : Differentiable ℂ fun t : ℂ => q0 + t • q1 := by fun_prop
  let ψ : ℂ → ℂ := fun t => R (q0 + t • q1)
  have cψ : Continuous ψ := continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun t : ℂ => q0 + t • q1) (cR' _ (n0 t)) a0.continuousAt
  let u : ℂ → ℂ := fun t => g (q0 + t • q1)
  let u' : ℂ → ℂ := fun t => g' (q0 + t • q1)
  have du : Differentiable ℂ u := (hg.cd.differentiable one_ne_zero).comp da
  have du' : Differentiable ℂ u' := (hg'.cd.differentiable one_ne_zero).comp da
  have inv0 : Tendsto (fun t : ℂ => q1 + t⁻¹ • q0) (cocompact ℂ) (𝓝 q1) := by
    have h1 : Tendsto (fun s : ℂ => q1 + s • q0) (𝓝 0) (𝓝 (q1 + (0 : ℂ) • q0)) := a1.continuousAt
    rw [zero_smul, add_zero] at h1
    have h2 : Tendsto (fun t : ℂ => t⁻¹) (cocompact ℂ) (𝓝 0) := by rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
    exact h1.comp h2
  have flip : ∀ t : ℂ, t ≠ 0 → q0 + t • q1 = t • (q1 + t⁻¹ • q0) := fun t ht => by rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]
  have ne0 : ∀ᶠ t in cocompact ℂ, t ≠ (0 : ℂ) := by
    have := (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    filter_upwards [this] with t ht using ht
  obtain ⟨t1, ht1⟩ : ∃ t, u t ≠ 0 := by
    have h1 : ∀ᶠ t in cocompact ℂ, g (q1 + t⁻¹ • q0) ≠ 0 := (hg.cd.continuous.continuousAt.tendsto.comp inv0).eventually_ne hG1
    obtain ⟨t, ht, ht'⟩ := (h1.and ne0).exists
    exact ⟨t, by change g _ ≠ 0; rw [flip t ht', hg.hom]; exact mul_ne_zero (pow_ne_zero _ ht') ht⟩
  have nz : ∀ t, ∀ᶠ s in 𝓝[≠] t, u s ≠ 0 := fun t => by
    have han : AnalyticOnNhd ℂ u univ := fun s _ => du.analyticAt s
    rcases (han t trivial).eventually_eq_zero_or_eventually_ne_zero with h3 | h3
    · exact absurd (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h3 (mem_univ t1)) ht1
    · exact h3
  have dψ : Differentiable ℂ ψ := fun t => (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (by
    filter_upwards [nz t] with s hs
    refine (du'.differentiableAt.div du.differentiableAt hs).congr_of_eventuallyEq ?_
    filter_upwards [du.continuous.continuousAt.eventually_ne hs] with s' hs'
    change ψ s' = g' _ / g _
    rw [h _ (n0 s'), mul_div_cancel_right₀ _ hs']) cψ.continuousAt).differentiableAt
  have lim : Tendsto ψ (cocompact ℂ) (𝓝 (R q1)) := by
    refine ((cR' q1 hq1).tendsto.comp inv0).congr' ?_
    filter_upwards [ne0] with t ht
    have n1 : q1 + t⁻¹ • q0 ≠ 0 := fun h => n0 t (by rw [flip t ht, h, smul_zero])
    change R _ = R _
    rw [flip t ht, hR t ht _ n1]
  have hc := dψ.eq_const_of_tendsto_cocompact lim
  refine ⟨R q1, fun y hy => ?_⟩
  by_cases h3 : L y 1 = 0
  · have h4 : y = L y 0 • q1 := by conv_lhs => rw [hL y, h3, zero_smul, add_zero]
    have h5 : L y 0 ≠ 0 := fun h5 => hy (by rw [h4, h5, zero_smul])
    rw [h4]; exact hR _ h5 _ hq1
  · have h4 : y = L y 1 • (q0 + (L y 0 / L y 1) • q1) := by
      conv_lhs => rw [hL y]
      rw [smul_add, smul_smul, mul_div_cancel₀ _ h3, add_comm]
    rw [h4, hR _ h3 _ (n0 _)]; exact congrFun hc _

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- a cone `K` with a retraction `ρ` of the space, whose zeros are `η K` and 0, `η^D = -1` -/
structure PC (D : ℕ) (K : Set V) (ρ : V → V) (η : ℂ) : Prop where
  D0 : D ≠ 0
  K0 : ∀ x ∈ K, x ≠ 0
  Kcl : IsClosed (insert 0 K)
  Kr : ∀ r : ℝ, 0 < r → ∀ x ∈ K, (r : ℂ) • x ∈ K
  Kpc : IsPreconnected K
  Kmu : ∀ u : ℂ, u ^ D = 1 → ∀ x ∈ K, u • x ∈ K
  circ : ∀ x ∈ K, ∀ u : ℂ, ‖u‖ = 1 → u • x ∈ K → u ^ D = 1
  ρc : Continuous ρ
  ρmu : ∀ u : ℂ, u ^ D = 1 → ∀ x, ρ (u • x) = u • ρ x
  ρid : ∀ x ∈ K, ρ x = x
  ρm : ∀ x, ρ x ≠ 0 → ρ x ∈ K
  ρ0 : ∀ x, x ≠ 0 → ρ x = 0 → ∃ y ∈ K, x = η • y
  ρη : ∀ y ∈ K, ρ (η • y) = 0
  hη : η ^ D = -1
  nη : ‖η‖ = 1

/-- logarithm on an open convex set -/
theorem clogS {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X} (hS : IsOpen S) (hc : Convex ℝ S) (hn : S.Nonempty) {φ : S → ℂ} (hφ : Continuous φ) (h0 : ∀ t, φ t ≠ 0) :
    ∃ h : S → ℂ, Continuous h ∧ ∀ t, φ t = Complex.exp (h t) := by
  haveI : ContractibleSpace S := hc.contractibleSpace hn
  haveI : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  obtain ⟨p, hp⟩ := hn
  let F : C(S, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨φ t, h0 t⟩, hφ.subtype_mk _⟩
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F ⟨p, hp⟩ (Complex.log (φ ⟨p, hp⟩)) (Subtype.ext (Complex.exp_log (h0 _)))
  exact ⟨G, G.continuous, fun t => (congrArg Subtype.val (congrFun hG t)).symm⟩

theorem clogE {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {φ : X → ℂ} (hφ : Continuous φ) (h0 : ∀ t, φ t ≠ 0) : ∃ h : X → ℂ, Continuous h ∧ ∀ t, φ t = Complex.exp (h t) := by
  obtain ⟨h, h1, h2⟩ := clogS (S := (univ : Set X)) isOpen_univ convex_univ ⟨0, trivial⟩ (φ := fun t => φ t.1) (hφ.comp continuous_subtype_val) fun t => h0 t.1
  exact ⟨fun t => h ⟨t, trivial⟩, h1.comp (continuous_id.subtype_mk _), fun t => h2 ⟨t, trivial⟩⟩

def e (τ : ℝ) : ℂ := Complex.exp (τ * Complex.I)

theorem e_c : Continuous e := by unfold e; fun_prop

theorem e_add (a b : ℝ) : e (a + b) = e a * e b := by unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_n (a : ℝ) : ‖e a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem e_ne (a : ℝ) : e a ≠ 0 := Complex.exp_ne_zero _

theorem e_0 : e 0 = 1 := by simp [e]

variable {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ}

/-- the period `2π/D` -/
def Pd (D : ℕ) : ℝ := 2 * Real.pi / D

theorem Pd_pos (hD : D ≠ 0) : 0 < Pd D := div_pos (by positivity) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hD))

theorem e_pow (a : ℝ) (n : ℕ) : e a ^ n = e (n * a) := by unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem e_P (hD : D ≠ 0) : e (Pd D) ^ D = 1 := by
  have : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  rw [e_pow, show (D : ℝ) * Pd D = 2 * Real.pi by unfold Pd; field_simp]
  unfold e; push_cast; exact Complex.exp_two_pi_mul_I

theorem e_half (hD : D ≠ 0) : e (Pd D / 2) ^ D = -1 := by
  have : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  rw [e_pow, show (D : ℝ) * (Pd D / 2) = Real.pi by unfold Pd; field_simp]
  exact Complex.exp_pi_mul_I

theorem nm_ne {x : V} (h : x ≠ 0) : nm x ≠ 0 := fun h' => by have := nm_norm h; rw [h', norm_zero] at this; exact zero_ne_one this

theorem nm_c (x : V) : nm x = ((‖x‖⁻¹ : ℝ) : ℂ) • x := (Complex.coe_smul _ _).symm

/-- the retraction along the circle through `x` -/
def rr' (ρ : V → V) (x : V) (τ : ℝ) : V := ρ (e τ • nm x)

variable (h : PC D K ρ η)

include h

theorem rr'_P (x : V) (τ : ℝ) : rr' ρ x (τ + Pd D) = e (Pd D) • rr' ρ x τ := by
  unfold rr'; rw [add_comm, e_add, mul_smul, h.ρmu _ (e_P h.D0)]

theorem rr'_c : Continuous fun p : {x : V // x ≠ 0} × ℝ => rr' ρ p.1.1 p.2 :=
  h.ρc.comp ((e_c.comp continuous_snd).smul ((nm_cont continuous_subtype_val fun x => x.2).comp continuous_fst))

theorem K_nm {x : V} (hx : x ∈ K) : nm x ∈ K := by rw [nm_c]; exact h.Kr _ (inv_pos.2 (norm_pos_iff.2 (h.K0 x hx))) x hx

/-- in the open half period around a point of `K` the retraction is not 0 -/
theorem near_K {y : V} (hy : y ∈ K) {τ : ℝ} (h1 : -(Pd D / 2) < τ) (h2 : τ < Pd D / 2) : ρ (e τ • y) ≠ 0 := fun h0 => by
  obtain ⟨k, hk, hk'⟩ := h.ρ0 _ (smul_ne_zero (e_ne _) (h.K0 y hy)) h0
  have e1 : ((e (-τ)) * η) • k = y := by rw [mul_smul, ← hk', smul_smul, ← e_add, neg_add_cancel, e_0, one_smul]
  have e2 := h.circ k hk ((e (-τ)) * η) (by rw [norm_mul, e_n, h.nη, one_mul]) (by rw [e1]; exact hy)
  rw [mul_pow, h.hη, e_pow] at e2
  have e3 : e (D * -τ) = -1 := by linear_combination -e2
  have hD : (0 : ℝ) < D := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.D0)
  have hP : (D : ℝ) * (Pd D / 2) = Real.pi := by unfold Pd; field_simp
  have e4 := congrArg Complex.arg e3
  unfold e at e4
  rw [Complex.arg_exp_mul_I, Complex.arg_neg_one, (toIocMod_eq_self _).2 ⟨by nlinarith, by nlinarith⟩] at e4
  nlinarith

theorem at_half {y : V} (hy : y ∈ K) : ρ (e (Pd D / 2) • y) = 0 := by
  have e1 : (e (Pd D / 2) * η⁻¹) ^ D = 1 := by rw [mul_pow, inv_pow, e_half h.D0, h.hη]; norm_num
  have η0 : η ≠ 0 := fun h0 => by have := h.nη; rw [h0, norm_zero] at this; exact zero_ne_one this
  have e2 : e (Pd D / 2) • y = η • ((e (Pd D / 2) * η⁻¹) • y) := by rw [smul_smul]; congr 1; field_simp
  rw [e2]; exact h.ρη _ (h.Kmu _ e1 y hy)

theorem some_ne {x : V} (hx : x ≠ 0) : ∃ τ, rr' ρ x τ ≠ 0 := by
  by_contra h0
  push Not at h0
  obtain ⟨y, hy, e1⟩ := h.ρ0 _ (smul_ne_zero (e_ne _) (nm_ne hx)) (h0 0)
  rw [e_0, one_smul] at e1
  have h1 := h0 (-(Pd D / 2) / 2)
  obtain ⟨y', hy', e2⟩ := h.ρ0 _ (smul_ne_zero (e_ne _) (nm_ne hx)) h1
  have η0 : η ≠ 0 := fun h0 => by have := h.nη; rw [h0, norm_zero] at this; exact zero_ne_one this
  have e3 : e (-(Pd D / 2) / 2) • y = y' := by
    rw [e1, smul_comm] at e2; exact (smul_right_injective V η0) e2
  have hP := Pd_pos h.D0
  have h5 := h.circ y hy _ (e_n _) (by rw [e3]; exact hy')
  have h6 : e (-(Pd D / 2) / 2) ^ D * e (-(Pd D / 2) / 2) ^ D * e (Pd D / 2) ^ D = 1 := by
    rw [← mul_pow, ← mul_pow, ← e_add, ← e_add, show -(Pd D / 2) / 2 + -(Pd D / 2) / 2 + Pd D / 2 = 0 by ring, e_0, one_pow]
  rw [h5, e_half h.D0] at h6; norm_num at h6

/-- the mean of the norm -/
def mm (D : ℕ) (ρ : V → V) (x : V) : ℝ := (∫ τ in (0 : ℝ)..Pd D, ‖rr' ρ x τ‖) / Pd D

/-- the weight -/
def om (D : ℕ) (ρ : V → V) (x : V) (τ : ℝ) : ℝ := max 0 (‖rr' ρ x τ‖ - mm D ρ x / 2)

omit h in
theorem per_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {P : ℝ} (hf : ∀ τ, f (τ + P) = f τ) (a b : ℝ) : ∫ τ in a..a + P, f τ = ∫ τ in b..b + P, f τ :=
  Function.Periodic.intervalIntegral_add_eq (f := f) hf a b

theorem nr_P (x : V) (τ : ℝ) : ‖rr' ρ x (τ + Pd D)‖ = ‖rr' ρ x τ‖ := by rw [rr'_P h, norm_smul, e_n, one_mul]

theorem om_P (x : V) (τ : ℝ) : om D ρ x (τ + Pd D) = om D ρ x τ := by unfold om; rw [nr_P h]

theorem mm_c : Continuous fun x : {x : V // x ≠ 0} => mm D ρ x.1 := by
  unfold mm
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (x : {x : V // x ≠ 0}) τ => ‖rr' ρ x.1 τ‖) (rr'_c h).norm 0 (Pd D)).div_const _

theorem om_c : Continuous fun p : {x : V // x ≠ 0} × ℝ => om D ρ p.1.1 p.2 :=
  continuous_const.max ((rr'_c h).norm.sub (((mm_c h).comp continuous_fst).div_const _))

theorem rr'_cx {x : V} (hx : x ≠ 0) : Continuous (rr' ρ x) := (rr'_c h).comp (Continuous.prodMk (continuous_const (y := (⟨x, hx⟩ : {x : V // x ≠ 0}))) continuous_id)

theorem om_cx {x : V} (hx : x ≠ 0) : Continuous (om D ρ x) := (om_c h).comp (Continuous.prodMk (continuous_const (y := (⟨x, hx⟩ : {x : V // x ≠ 0}))) continuous_id)

theorem mm_pos {x : V} (hx : x ≠ 0) : 0 < mm D ρ x := by
  have hP := Pd_pos h.D0
  refine div_pos ?_ hP
  obtain ⟨τ, hτ⟩ := some_ne h hx
  rw [show Pd D = 0 + Pd D by ring, per_int (nr_P h x) 0 τ]
  exact intervalIntegral.integral_pos (by linarith) (rr'_cx h hx).norm.continuousOn (fun _ _ => norm_nonneg _) ⟨τ, ⟨le_rfl, by linarith⟩, norm_pos_iff.2 hτ⟩

theorem om_supp {x : V} (hx : x ≠ 0) {τ : ℝ} (h0 : rr' ρ x τ = 0) : ∀ᶠ t in 𝓝 τ, om D ρ x t = 0 := by
  have h1 : ∀ᶠ t in 𝓝 τ, ‖rr' ρ x t‖ < mm D ρ x / 2 := (rr'_cx h hx).norm.continuousAt.eventually (gt_mem_nhds (by change ‖rr' ρ x τ‖ < _; rw [h0, norm_zero]; exact half_pos (mm_pos h hx)))
  filter_upwards [h1] with t ht using max_eq_left (by linarith)

theorem om_int {x : V} (hx : x ≠ 0) (a : ℝ) : 0 < ∫ τ in a..a + Pd D, om D ρ x τ := by
  have hP := Pd_pos h.D0
  have h1 : ∫ τ in a..a + Pd D, (‖rr' ρ x τ‖ - mm D ρ x / 2) ≤ ∫ τ in a..a + Pd D, om D ρ x τ :=
    intervalIntegral.integral_mono_on (by linarith) (((rr'_cx h hx).norm.sub continuous_const).intervalIntegrable _ _) ((om_cx h hx).intervalIntegrable _ _) fun τ _ => le_max_right _ _
  refine lt_of_lt_of_le ?_ h1
  rw [intervalIntegral.integral_sub ((rr'_cx h hx).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, per_int (nr_P h x) a 0, zero_add]
  have h2 : ∫ τ in (0 : ℝ)..Pd D, ‖rr' ρ x τ‖ = mm D ρ x * Pd D := by unfold mm; field_simp
  rw [h2, smul_eq_mul]
  have := mul_pos (mm_pos h hx) hP
  nlinarith

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ}

/-- a periodic logarithm of `l` along the retracted circle, up to `J` turns -/
def Br (D : ℕ) (ρ : V → V) (l : V →ₗ[ℂ] ℂ) (J : ℤ) (x : V) (ℓ : ℝ → ℂ) : Prop :=
  (∀ τ, ℓ (τ + Pd D) = ℓ τ) ∧ ∀ τ, rr' ρ x τ ≠ 0 → ContinuousAt ℓ τ ∧ l (rr' ρ x τ) = Complex.exp (ℓ τ + J * (τ * Complex.I))

/-- the circle through `x` meets the regular set in one arc for each period, or it is regular -/
def Gd (D : ℕ) (ρ : V → V) (x : V) : Prop := ∃ σ : ℝ, (∀ τ, σ - Pd D / 2 < τ → τ < σ + Pd D / 2 → rr' ρ x τ ≠ 0) ∧ (rr' ρ x (σ + Pd D / 2) ≠ 0 → ∀ τ, rr' ρ x τ ≠ 0)

theorem exp_int {c : ℂ} (h : Complex.exp c = 1) : ∃ k : ℤ, c = k * (2 * Real.pi * Complex.I) := Complex.exp_eq_one_iff.1 h

theorem diff_const {S : Set ℝ} (hS : IsPreconnected S) (hne : S.Nonempty) {f g : ℝ → ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) (he : ∀ τ ∈ S, Complex.exp (f τ) = Complex.exp (g τ)) : ∃ k : ℤ, ∀ τ ∈ S, f τ = g τ + k * (2 * Real.pi * Complex.I) := by
  haveI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  obtain ⟨p, hp⟩ := hne
  have h1 := log_const (X := S) (a := fun x => f x.1) (b := fun x => g x.1) (continuousOn_iff_continuous_domRestrict.1 hf) (continuousOn_iff_continuous_domRestrict.1 hg) fun x => he x.1 x.2
  obtain ⟨k, hk⟩ := exp_int (c := f p - g p) (by rw [Complex.exp_sub, he p hp, div_self (Complex.exp_ne_zero _)])
  exact ⟨k, fun τ hτ => by rw [← hk, ← h1 ⟨τ, hτ⟩ ⟨p, hp⟩]; ring⟩

variable (h : PC D K ρ η) {l : V →ₗ[ℂ] ℂ} {J : ℤ}

include h

theorem Br.uniq {x : V} (hg : Gd D ρ x) {ℓ ℓ' : ℝ → ℂ} (h1 : Br D ρ l J x ℓ) (h2 : Br D ρ l J x ℓ') : ∃ k : ℤ, ∀ τ, rr' ρ x τ ≠ 0 → ℓ τ = ℓ' τ + k * (2 * Real.pi * Complex.I) := by
  have hP := Pd_pos h.D0
  have key : ∀ S : Set ℝ, IsPreconnected S → S.Nonempty → (∀ τ ∈ S, rr' ρ x τ ≠ 0) → ∃ k : ℤ, ∀ τ ∈ S, ℓ τ = ℓ' τ + k * (2 * Real.pi * Complex.I) := fun S hS hn hr =>
    diff_const hS hn (fun τ hτ => (h1.2 τ (hr τ hτ)).1.continuousWithinAt) (fun τ hτ => (h2.2 τ (hr τ hτ)).1.continuousWithinAt) fun τ hτ => by
      have a := (h1.2 τ (hr τ hτ)).2; have b := (h2.2 τ (hr τ hτ)).2
      rw [a, Complex.exp_add, Complex.exp_add] at b
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) b
  obtain ⟨σ, hs1, hs2⟩ := hg
  by_cases hall : ∀ τ, rr' ρ x τ ≠ 0
  · obtain ⟨k, hk⟩ := key univ isPreconnected_univ ⟨0, trivial⟩ fun τ _ => hall τ
    exact ⟨k, fun τ _ => hk τ trivial⟩
  · have h0 : rr' ρ x (σ + Pd D / 2) = 0 := by by_contra h0; exact hall (hs2 h0)
    obtain ⟨k, hk⟩ := key (Ioo (σ - Pd D / 2) (σ + Pd D / 2)) isPreconnected_Ioo ⟨σ, by constructor <;> linarith⟩ fun τ hτ => hs1 τ hτ.1 hτ.2
    refine ⟨k, fun τ hτ => ?_⟩
    obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ioc hP τ (σ - Pd D / 2)
    have p1 : ℓ (τ - n • Pd D) = ℓ τ := Function.Periodic.sub_zsmul_eq (f := ℓ) h1.1 n
    have p2 : ℓ' (τ - n • Pd D) = ℓ' τ := Function.Periodic.sub_zsmul_eq (f := ℓ') h2.1 n
    have p3 : ‖rr' ρ x (τ - n • Pd D)‖ = ‖rr' ρ x τ‖ := Function.Periodic.sub_zsmul_eq (f := fun τ => ‖rr' ρ x τ‖) (nr_P h x) n
    rw [← p1, ← p2]
    refine hk _ ⟨hn.1, lt_of_le_of_ne (by linarith [hn.2]) fun h4 => ?_⟩
    rw [h4, h0, norm_zero] at p3
    exact hτ (norm_eq_zero.1 p3.symm)

/-- the weighted mean of a branch -/
def mn (D : ℕ) (ρ : V → V) (ℓ : ℝ → ℂ) (x : V) : ℂ := (∫ τ in (0 : ℝ)..Pd D, (om D ρ x τ : ℂ) * ℓ τ) / ((∫ τ in (0 : ℝ)..Pd D, om D ρ x τ : ℝ) : ℂ)

/-- the homogeneous function of degree `J` given by the mean -/
def sm (D : ℕ) (ρ : V → V) (l : V →ₗ[ℂ] ℂ) (J : ℤ) (x : V) : ℂ := by
  classical exact if hx : ∃ ℓ, Br D ρ l J x ℓ then (‖x‖ : ℂ) ^ J * Complex.exp (mn D ρ hx.choose x) else 1

theorem omB_c {x : V} (hx : x ≠ 0) {ℓ : ℝ → ℂ} (h1 : Br D ρ l J x ℓ) : Continuous fun τ => (om D ρ x τ : ℂ) * ℓ τ := continuous_iff_continuousAt.2 fun τ => by
  by_cases h0 : rr' ρ x τ = 0
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [om_supp h hx h0] with t ht
    rw [ht, Complex.ofReal_zero, zero_mul]
  · exact (Complex.continuous_ofReal.comp (om_cx h hx)).continuousAt.mul (h1.2 τ h0).1

theorem om_z {x : V} (hx : x ≠ 0) {τ : ℝ} (h0 : rr' ρ x τ = 0) : om D ρ x τ = 0 := (om_supp h hx h0).self_of_nhds

theorem mn_eq {x : V} (hx : x ≠ 0) {ℓ : ℝ → ℂ} (h1 : Br D ρ l J x ℓ) (a : ℝ) : mn D ρ ℓ x = (∫ τ in a..a + Pd D, (om D ρ x τ : ℂ) * ℓ τ) / ((∫ τ in a..a + Pd D, om D ρ x τ : ℝ) : ℂ) := by
  unfold mn
  rw [show Pd D = 0 + Pd D by ring, per_int (f := fun τ => (om D ρ x τ : ℂ) * ℓ τ) (fun τ => by rw [om_P h, h1.1]) 0 a, per_int (om_P h x) 0 a, zero_add]

theorem mean_add {x : V} (hx : x ≠ 0) {f g : ℝ → ℂ} {a : ℝ} {c : ℂ} (hg : Continuous fun τ => (om D ρ x τ : ℂ) * g τ) (hf : ∀ τ ∈ Icc a (a + Pd D), om D ρ x τ ≠ 0 → f τ = g τ + c) :
    (∫ τ in a..a + Pd D, (om D ρ x τ : ℂ) * f τ) / ((∫ τ in a..a + Pd D, om D ρ x τ : ℝ) : ℂ) = (∫ τ in a..a + Pd D, (om D ρ x τ : ℂ) * g τ) / ((∫ τ in a..a + Pd D, om D ρ x τ : ℝ) : ℂ) + c := by
  have hP := Pd_pos h.D0
  have e1 : ∫ τ in a..a + Pd D, (om D ρ x τ : ℂ) * f τ = ∫ τ in a..a + Pd D, ((om D ρ x τ : ℂ) * g τ + (om D ρ x τ : ℂ) * c) := intervalIntegral.integral_congr fun τ hτ => by
    rw [uIcc_of_le (by linarith)] at hτ
    change (om D ρ x τ : ℂ) * f τ = (om D ρ x τ : ℂ) * g τ + (om D ρ x τ : ℂ) * c
    by_cases h0 : om D ρ x τ = 0
    · rw [h0]; simp
    · rw [hf τ hτ h0]; ring
  have cm : Continuous fun τ => (om D ρ x τ : ℂ) * c := (Complex.continuous_ofReal.comp (om_cx h hx)).mul continuous_const
  rw [e1, intervalIntegral.integral_add (hg.intervalIntegrable _ _) (cm.intervalIntegrable _ _), intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  have := (Complex.ofReal_ne_zero.2 (om_int h hx a).ne')
  field_simp

theorem om_r {x : V} (hx : x ≠ 0) {τ : ℝ} (h0 : om D ρ x τ ≠ 0) : rr' ρ x τ ≠ 0 := fun h1 => h0 (om_z h hx h1)

theorem sm_eq {x : V} (hx : x ≠ 0) (hg : Gd D ρ x) {ℓ : ℝ → ℂ} (h1 : Br D ρ l J x ℓ) : sm D ρ l J x = (‖x‖ : ℂ) ^ J * Complex.exp (mn D ρ ℓ x) := by
  have hx' : ∃ ℓ, Br D ρ l J x ℓ := ⟨ℓ, h1⟩
  unfold sm
  rw [dif_pos hx']
  obtain ⟨k, hk⟩ := Br.uniq h hg hx'.choose_spec h1
  have e1 : mn D ρ hx'.choose x = mn D ρ ℓ x + k * (2 * Real.pi * Complex.I) := by
    rw [mn_eq h hx hx'.choose_spec 0, mn_eq h hx h1 0]
    exact mean_add h hx (omB_c h hx h1) fun τ _ h0 => hk τ (om_r h hx h0)
  rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem sm_ne {x : V} (hx : x ≠ 0) : sm D ρ l J x ≠ 0 := by
  unfold sm
  split_ifs
  · exact mul_ne_zero (zpow_ne_zero _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx))) (Complex.exp_ne_zero _)
  · exact one_ne_zero

omit h in
theorem nm_cs {c : ℂ} (hc : c ≠ 0) (x : V) : nm (c • x) = e c.arg • nm x := by
  rw [nm_c, nm_c, smul_smul, smul_smul]
  congr 1
  have h1 : c = (‖c‖ : ℂ) * e c.arg := (Complex.norm_mul_exp_arg_mul_I c).symm
  have h2 : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  rw [norm_smul, mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  conv_lhs => rw [h1]
  simp only [norm_mul, Complex.norm_real, norm_norm, e_n, mul_one]
  field_simp

omit h in
theorem rr'_cs {c : ℂ} (hc : c ≠ 0) (x : V) (τ : ℝ) : rr' ρ (c • x) τ = rr' ρ x (τ + c.arg) := by
  unfold rr'; rw [nm_cs hc, smul_smul, ← e_add]

theorem mm_cs {c : ℂ} (hc : c ≠ 0) (x : V) : mm D ρ (c • x) = mm D ρ x := by
  unfold mm
  congr 1
  simp only [rr'_cs hc]
  rw [intervalIntegral.integral_comp_add_right (f := fun τ => ‖rr' ρ x τ‖), zero_add, add_comm (Pd D), per_int (nr_P h x) _ 0, zero_add]

theorem om_cs {c : ℂ} (hc : c ≠ 0) (x : V) (τ : ℝ) : om D ρ (c • x) τ = om D ρ x (τ + c.arg) := by unfold om; rw [mm_cs h hc, rr'_cs hc]

omit h in
theorem Gd.cs {x : V} (hg : Gd D ρ x) {c : ℂ} (hc : c ≠ 0) : Gd D ρ (c • x) := by
  obtain ⟨σ, h1, h2⟩ := hg
  refine ⟨σ - c.arg, fun τ a b => ?_, fun h3 τ => ?_⟩
  · rw [rr'_cs hc]; exact h1 _ (by linarith) (by linarith)
  · rw [rr'_cs hc]; rw [rr'_cs hc, show σ - c.arg + Pd D / 2 + c.arg = σ + Pd D / 2 by ring] at h3; exact h2 h3 _

omit h in
theorem Br.cs {x : V} {ℓ : ℝ → ℂ} (h1 : Br D ρ l J x ℓ) {c : ℂ} (hc : c ≠ 0) : Br D ρ l J (c • x) fun τ => ℓ (τ + c.arg) + J * (c.arg * Complex.I) := by
  refine ⟨fun τ => by change ℓ (τ + Pd D + c.arg) + _ = ℓ (τ + c.arg) + _; rw [show τ + Pd D + c.arg = τ + c.arg + Pd D by ring, h1.1], fun τ hτ => ?_⟩
  rw [rr'_cs hc] at hτ
  obtain ⟨a, b⟩ := h1.2 _ hτ
  refine ⟨(ContinuousAt.comp (f := fun τ : ℝ => τ + c.arg) a (by fun_prop)).add continuousAt_const, ?_⟩
  rw [rr'_cs hc, b]; congr 1; push_cast; ring

/-- the mean is homogeneous of degree `J` -/
theorem sm_hom {x : V} (hx : x ≠ 0) (hg : Gd D ρ x) (hb : ∃ ℓ, Br D ρ l J x ℓ) {c : ℂ} (hc : c ≠ 0) : sm D ρ l J (c • x) = c ^ J * sm D ρ l J x := by
  obtain ⟨ℓ, h1⟩ := hb
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  rw [sm_eq h hcx (hg.cs hc) (h1.cs hc), sm_eq h hx hg h1]
  have e1 : mn D ρ (fun τ => ℓ (τ + c.arg) + J * (c.arg * Complex.I)) (c • x) = mn D ρ ℓ x + J * (c.arg * Complex.I) := by
    rw [mn_eq h hcx (h1.cs hc) 0]
    have h2 : Continuous fun τ => (om D ρ (c • x) τ : ℂ) * ℓ (τ + c.arg) := by
      have : (fun τ => (om D ρ (c • x) τ : ℂ) * ℓ (τ + c.arg)) = (fun τ => (om D ρ x τ : ℂ) * ℓ τ) ∘ fun τ => τ + c.arg := funext fun τ => by simp only [Function.comp, om_cs h hc]
      rw [this]; exact (omB_c h hx h1).comp (by fun_prop)
    rw [mean_add h hcx h2 fun τ _ _ => rfl]
    congr 1
    simp only [om_cs h hc]
    rw [intervalIntegral.integral_comp_add_right (f := fun τ => (om D ρ x τ : ℂ) * ℓ τ), intervalIntegral.integral_comp_add_right (f := fun τ => om D ρ x τ), zero_add, zero_add, add_comm (Pd D), ← mn_eq h hx h1]
  have h3 : c ^ J = (‖c‖ : ℂ) ^ J * Complex.exp (J * (c.arg * Complex.I)) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
    rw [mul_zpow, ← Complex.exp_int_mul]
  rw [e1, norm_smul, Complex.ofReal_mul, mul_zpow, Complex.exp_add, h3]; ring

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

open scoped unitInterval

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ}

variable (h : PC D K ρ η) {l : V →ₗ[ℂ] ℂ} {J : ℤ}

include h

theorem box {x0 : V} (hx0 : x0 ≠ 0) {sg : ℝ} (h1 : ∀ τ, sg - Pd D / 2 < τ → τ < sg + Pd D / 2 → rr' ρ x0 τ ≠ 0) (h2 : rr' ρ x0 (sg + Pd D / 2) ≠ 0 → ∀ τ, rr' ρ x0 τ ≠ 0) : ∃ A a b δ : ℝ, sg ∈ Icc a b ∧ A ≤ a ∧ a < b ∧ b ≤ A + Pd D ∧ 0 < δ ∧ ∀ x : V, ‖x - x0‖ ≤ δ → x ≠ 0 ∧ (∀ τ ∈ Icc a b, rr' ρ x τ ≠ 0) ∧ ∀ τ ∈ Icc A (A + Pd D), τ ∉ Icc a b → om D ρ x τ = 0 := by
  have hP := Pd_pos h.D0
  let X := {x : V // x ≠ 0}
  let z : X := ⟨x0, hx0⟩
  have tube : ∀ a b : ℝ, (∀ τ ∈ Icc a b, rr' ρ x0 τ ≠ 0) → ∀ᶠ x : X in 𝓝 z, ∀ τ ∈ Icc a b, rr' ρ x.1 τ ≠ 0 := fun a b hr =>
    isCompact_Icc.eventually_forall_of_forall_eventually (P := fun (x : X) τ => rr' ρ x.1 τ ≠ 0) fun τ hτ => (rr'_c h).continuousAt.eventually_ne (hr τ hτ)
  have ends : ∀ t : ℝ, rr' ρ x0 t = 0 → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : X in 𝓝 z, ∀ τ, |τ - t| < ε → om D ρ x.1 τ = 0 := fun t ht => by
    have c1 : Continuous fun p : X × ℝ => mm D ρ p.1.1 / 2 := ((mm_c h).comp continuous_fst).div_const _
    have h1 : ∀ᶠ p : X × ℝ in 𝓝 (z, t), ‖rr' ρ p.1.1 p.2‖ < mm D ρ p.1.1 / 2 := (rr'_c h).norm.continuousAt.eventually_lt c1.continuousAt (by change ‖rr' ρ x0 t‖ < mm D ρ x0 / 2; rw [ht, norm_zero]; exact half_pos (mm_pos h hx0))
    obtain ⟨ε, ε0, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ε, ε0, ?_⟩
    filter_upwards [Metric.ball_mem_nhds z ε0] with x hx τ hτ
    have h3 := h2 (y := (x, τ)) (by rw [Prod.dist_eq]; exact max_lt hx (by rw [Real.dist_eq]; exact hτ))
    exact max_eq_left (by simp only at h3; linarith)
  have fin : ∀ p : X → Prop, (∀ᶠ x in 𝓝 z, p x) → ∃ δ : ℝ, 0 < δ ∧ ∀ x : V, ‖x - x0‖ ≤ δ → ∃ hx : x ≠ 0, p ⟨x, hx⟩ := fun p hp => by
    obtain ⟨ε, ε0, h1⟩ := Metric.eventually_nhds_iff.1 hp
    have hn := norm_pos_iff.2 hx0
    refine ⟨min ε ‖x0‖ / 2, half_pos (lt_min ε0 hn), fun x hx => ?_⟩
    have a1 := min_le_left ε ‖x0‖; have a2 := min_le_right ε ‖x0‖; have a3 := lt_min ε0 hn
    have h2 : x ≠ 0 := fun h2 => by rw [h2, zero_sub, norm_neg] at hx; linarith
    exact ⟨h2, h1 (y := ⟨x, h2⟩) (by change dist x x0 < ε; rw [dist_eq_norm]; linarith)⟩
  by_cases hall : rr' ρ x0 (sg + Pd D / 2) ≠ 0
  · obtain ⟨δ, δ0, hδ⟩ := fin _ (tube (sg - Pd D / 2) (sg - Pd D / 2 + Pd D) fun τ _ => h2 hall τ)
    refine ⟨sg - Pd D / 2, sg - Pd D / 2, sg - Pd D / 2 + Pd D, δ, ⟨by linarith, by linarith⟩, le_rfl, by linarith, le_rfl, δ0, fun x hx => ?_⟩
    obtain ⟨a1, a2⟩ := hδ x hx
    exact ⟨a1, a2, fun τ a3 a4 => absurd a3 a4⟩
  · push Not at hall
    have h3 : rr' ρ x0 (sg - Pd D / 2) = 0 := by
      have := rr'_P h x0 (sg - Pd D / 2)
      rw [show sg - Pd D / 2 + Pd D = sg + Pd D / 2 by ring, hall] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (e_ne _)
    obtain ⟨ε1, p1, q1⟩ := ends _ h3
    obtain ⟨ε2, p2, q2⟩ := ends _ hall
    let ε := min (min ε1 ε2) (Pd D / 2) / 2
    have hm := lt_min (lt_min p1 p2) (half_pos hP)
    have ε0 : 0 < ε := half_pos hm
    have b1 : ε < ε1 := by have := (min_le_left (min ε1 ε2) (Pd D / 2)).trans (min_le_left _ _); change _ / 2 < _; linarith
    have b2 : ε < ε2 := by have := (min_le_left (min ε1 ε2) (Pd D / 2)).trans (min_le_right _ _); change _ / 2 < _; linarith
    have b3 : ε < Pd D / 2 := by have := min_le_right (min ε1 ε2) (Pd D / 2); change _ / 2 < _; linarith
    obtain ⟨δ, δ0, hδ⟩ := fin _ ((tube (sg - Pd D / 2 + ε) (sg + Pd D / 2 - ε) fun τ hτ => h1 τ (by linarith [hτ.1]) (by linarith [hτ.2])).and (q1.and q2))
    refine ⟨sg - Pd D / 2, sg - Pd D / 2 + ε, sg + Pd D / 2 - ε, δ, ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith, δ0, fun x hx => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := hδ x hx
    refine ⟨a1, a2, fun τ a5 a6 => ?_⟩
    rcases lt_or_ge τ (sg - Pd D / 2 + ε) with c1 | c1
    · exact a3 τ (by rw [abs_lt]; constructor <;> linarith [a5.1])
    · have c2 : sg + Pd D / 2 - ε < τ := by by_contra c2; exact a6 ⟨c1, not_lt.1 c2⟩
      exact a4 τ (by rw [abs_lt]; constructor <;> linarith [a5.2])

/-- near a point the branches are one continuous function up to multiples of `2πi` -/
theorem loc (hl : ∀ x ∈ K, l x ≠ 0) {x0 : V} (hx0 : x0 ≠ 0) {sg : ℝ} (h1 : ∀ τ, sg - Pd D / 2 < τ → τ < sg + Pd D / 2 → rr' ρ x0 τ ≠ 0) (h2 : rr' ρ x0 (sg + Pd D / 2) ≠ 0 → ∀ τ, rr' ρ x0 τ ≠ 0) :
    ∃ (δ : ℝ) (Q G : V → ℂ), 0 < δ ∧ Continuous Q ∧ Continuous G ∧ ∀ x, ‖x - x0‖ ≤ δ → x ≠ 0 → Gd D ρ x → ∀ ℓ, Br D ρ l J x ℓ → ∃ k : ℤ, mn D ρ ℓ x = Q x + k * (2 * Real.pi * Complex.I) ∧ ℓ sg = G x + k * (2 * Real.pi * Complex.I) := by
  have hP := Pd_pos h.D0
  obtain ⟨A, a, b, δ, h0, h1, h2, h3, δ0, hb⟩ := box h hx0 h1 h2
  have hm : ∀ y : V, 0 < max δ ‖y - x0‖ := fun y => lt_max_of_lt_left δ0
  let R : V → V := fun y => x0 + (δ / max δ ‖y - x0‖) • (y - x0)
  have cR : Continuous R := continuous_const.add ((continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm) fun y => (hm y).ne').smul (continuous_id.sub continuous_const))
  have R1 : ∀ y, ‖R y - x0‖ ≤ δ := fun y => by
    change ‖x0 + _ - x0‖ ≤ δ
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg δ0.le (hm y).le), div_mul_eq_mul_div, div_le_iff₀ (hm y)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) δ0.le
  have R2 : ∀ y, ‖y - x0‖ ≤ δ → R y = y := fun y hy => by
    change x0 + (δ / max δ ‖y - x0‖) • (y - x0) = y
    rw [max_eq_left hy, div_self δ0.ne', one_smul, add_sub_cancel]
  let R' : V → {x : V // x ≠ 0} := fun y => ⟨R y, (hb _ (R1 y)).1⟩
  have cR' : Continuous R' := cR.subtype_mk _
  let pj : ℝ → ℝ := fun t => max a (min b t)
  have cpj : Continuous pj := by fun_prop
  have pj1 : ∀ t, pj t ∈ Icc a b := fun t => ⟨le_max_left _ _, max_le h2.le (min_le_left _ _)⟩
  have pj2 : ∀ t ∈ Icc a b, pj t = t := fun t ht => by change max a (min b t) = t; rw [min_eq_right ht.2, max_eq_right ht.1]
  have cl : Continuous l := LinearMap.continuous_of_finiteDimensional l
  obtain ⟨Λ, cΛ, hΛ⟩ := clogE (X := V × ℝ) (φ := fun p => l (rr' ρ (R p.1) (pj p.2))) (cl.comp ((rr'_c h).comp ((cR'.comp continuous_fst).prodMk (cpj.comp continuous_snd))))
    fun p => hl _ (h.ρm _ ((hb _ (R1 p.1)).2.1 _ (pj1 p.2)))
  let g : V → ℝ → ℂ := fun y τ => Λ (y, τ) - J * (τ * Complex.I)
  have cg : Continuous fun p : V × ℝ => g p.1 p.2 := by
    change Continuous fun p : V × ℝ => Λ (p.1, p.2) - J * (p.2 * Complex.I)
    exact cΛ.sub (by fun_prop)
  have com : Continuous fun p : V × ℝ => om D ρ (R p.1) p.2 := (om_c h).comp ((cR'.comp continuous_fst).prodMk continuous_snd)
  let F : V → ℂ := fun y => ((∫ τ in A..A + Pd D, (om D ρ (R y) τ : ℂ) * g y τ) / ((∫ τ in A..A + Pd D, om D ρ (R y) τ : ℝ) : ℂ))
  have cF : Continuous F := by
    refine Continuous.div ?_ ?_ fun y => Complex.ofReal_ne_zero.2 (om_int h (hb _ (R1 y)).1 A).ne'
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y τ => (om D ρ (R y) τ : ℂ) * g y τ) ((Complex.continuous_ofReal.comp com).mul cg) A _
    · exact Complex.continuous_ofReal.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y τ => om D ρ (R y) τ) com A _)
  refine ⟨δ, F, fun y => g y sg, δ0, cF, cg.comp (continuous_id.prodMk continuous_const), fun x hx x00 hg ℓ hB => ?_⟩
  · skip
    have hr := (hb x hx).2.1
    have cgx : Continuous (g x) := cg.comp (Continuous.prodMk (continuous_const (y := x)) continuous_id)
    obtain ⟨k, hk⟩ := diff_const (S := Icc a b) isPreconnected_Icc ⟨a, le_rfl, h2.le⟩ (f := ℓ) (g := g x) (fun τ hτ => (hB.2 τ (hr τ hτ)).1.continuousWithinAt) cgx.continuousOn fun τ hτ => by
      have e1 := (hB.2 τ (hr τ hτ)).2
      have e2 := hΛ (x, τ)
      simp only [R2 x hx, pj2 τ hτ] at e2
      change _ = Complex.exp (Λ (x, τ) - J * (τ * Complex.I))
      rw [Complex.exp_sub, ← e2, e1, Complex.exp_add, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
    refine ⟨k, ?_, hk sg h0⟩
    rw [mn_eq h x00 hB A, mean_add h x00 (g := g x) (c := k * (2 * Real.pi * Complex.I)) ((Complex.continuous_ofReal.comp (om_cx h x00)).mul cgx) fun τ hτ h0 => hk τ (by
      by_contra h4; exact h0 ((hb x hx).2.2 τ hτ h4))]
    change _ = (_ / _) + _
    rw [R2 x hx]

/-- **the mean is continuous** where there are branches -/
theorem sm_cont (hl : ∀ x ∈ K, l x ≠ 0) {S : Set V} (hS : ∀ x ∈ S, x ≠ 0 ∧ Gd D ρ x ∧ ∃ ℓ, Br D ρ l J x ℓ) : ContinuousOn (sm D ρ l J) S := fun x0 hx0 => by
  obtain ⟨sg, h1, h2⟩ := (hS x0 hx0).2.1
  obtain ⟨δ, F, G, δ0, cF, -, hb⟩ := loc (J := J) h hl (hS x0 hx0).1 h1 h2
  have key : ∀ x ∈ S, ‖x - x0‖ ≤ δ → sm D ρ l J x = (‖x‖ : ℂ) ^ J * Complex.exp (F x) := fun x hxS hx => by
    obtain ⟨x00, hg, ℓ, hB⟩ := hS x hxS
    obtain ⟨k, hk, -⟩ := hb x hx x00 hg ℓ hB
    rw [sm_eq h x00 hg hB, hk, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have c1 : ContinuousAt (fun x : V => (‖x‖ : ℂ) ^ J * Complex.exp (F x)) x0 :=
    ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.zpow₀ J (Or.inl (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hS x0 hx0).1)))).mul (Complex.continuous_exp.comp cF).continuousAt
  refine c1.continuousWithinAt.congr_of_eventuallyEq ?_ (key x0 hx0 (by rw [sub_self, norm_zero]; exact δ0.le))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x0 δ0)] with x hx hx'
  exact key x hx (by rw [← dist_eq_norm]; exact hx')

theorem rr'_z (x : V) (τ : ℝ) (n : ℤ) : rr' ρ x (τ + n * Pd D) = e (n * Pd D) • rr' ρ x τ := by
  have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.D0
  unfold rr'
  rw [add_comm, e_add, mul_smul, h.ρmu]
  rw [e_pow, show (D : ℝ) * (n * Pd D) = n * (2 * Real.pi) by unfold Pd; field_simp]
  unfold e
  rw [show (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = n * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- a point of `K` is good and has a branch for each `J ≡ 1 mod D` -/
theorem br_K (hl : ∀ x ∈ K, l x ≠ 0) {y : V} (hy : y ∈ K) (q : ℤ) : ((∀ τ, (0 : ℝ) - Pd D / 2 < τ → τ < 0 + Pd D / 2 → rr' ρ y τ ≠ 0) ∧ (rr' ρ y (0 + Pd D / 2) ≠ 0 → ∀ τ, rr' ρ y τ ≠ 0)) ∧ ∃ ℓ, Br D ρ l (1 + D * q) y ℓ := by
  have hP := Pd_pos h.D0
  have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.D0
  have hn := K_nm h hy
  have r1 : ∀ τ, -(Pd D / 2) < τ → τ < Pd D / 2 → rr' ρ y τ ≠ 0 := fun τ => near_K h hn
  have r2 : rr' ρ y (Pd D / 2) = 0 := at_half h hn
  refine ⟨⟨fun τ a b => r1 τ (by linarith) (by linarith), fun h0 => absurd (by rw [zero_add]; exact r2) h0⟩, ?_⟩
  let S : Set ℝ := Ioo (-(Pd D / 2)) (Pd D / 2)
  have cl : Continuous l := LinearMap.continuous_of_finiteDimensional l
  obtain ⟨lm, c0, e0⟩ := clogS (S := S) isOpen_Ioo (convex_Ioo _ _) ⟨0, by constructor <;> linarith⟩ (φ := fun t => l (rr' ρ y t.1)) (cl.comp ((rr'_cx h (h.K0 y hy)).comp continuous_subtype_val)) fun t => hl _ (h.ρm _ (r1 _ t.2.1 t.2.2))
  classical
  let lam : ℝ → ℂ := fun τ => if ht : τ ∈ S then lm ⟨τ, ht⟩ else 0
  have clam : ∀ τ ∈ S, ContinuousAt lam τ := fun τ hτ => by
    have : ContinuousOn lam S := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert c0 using 1
      funext t; exact dif_pos t.2
    exact this.continuousAt (isOpen_Ioo.mem_nhds hτ)
  let rp : ℝ → ℝ := toIocMod hP (-(Pd D / 2))
  refine ⟨fun τ => lam (rp τ) - ((1 + D * q : ℤ) : ℂ) * (rp τ * Complex.I), fun τ => by simp only [rp, toIocMod_add_right], fun τ hτ => ?_⟩
  let n : ℤ := toIocDiv hP (-(Pd D / 2)) τ
  have hn' : rp τ = τ - n * Pd D := by change toIocMod _ _ _ = _; rw [toIocMod, zsmul_eq_mul]
  have hτ' : τ = rp τ + n * Pd D := by rw [hn']; ring
  have hmem := toIocMod_mem_Ioc hP (-(Pd D / 2)) τ
  have r3 : rr' ρ y (rp τ) ≠ 0 := fun h0 => hτ (by rw [hτ', rr'_z h, h0, smul_zero])
  have hS : rp τ ∈ S := ⟨hmem.1, lt_of_le_of_ne (by have := hmem.2; change rp τ ≤ _ at this; linarith) fun h4 => r3 (by rw [h4]; exact r2)⟩
  constructor
  · have c1 : ContinuousAt (fun t : ℝ => lam (t - n * Pd D) - ((1 + D * q : ℤ) : ℂ) * (((t - n * Pd D : ℝ) : ℂ) * Complex.I)) τ :=
      (ContinuousAt.comp (f := fun t : ℝ => t - n * Pd D) (clam _ (by rw [← hn']; exact hS)) (by fun_prop)).sub (by fun_prop)
    refine c1.congr ?_
    have c2 : ∀ᶠ t in 𝓝 τ, t - n * Pd D ∈ S := (show ContinuousAt (fun t : ℝ => t - n * Pd D) τ by fun_prop).eventually (isOpen_Ioo.mem_nhds (by change τ - n * Pd D ∈ S; rw [← hn']; exact hS))
    filter_upwards [c2] with t ht
    have : rp t = t - n * Pd D := by
      change toIocMod _ _ _ = _
      rw [toIocMod_eq_iff]
      exact ⟨⟨ht.1, by linarith [ht.2]⟩, n, by rw [zsmul_eq_mul]; ring⟩
    rw [this]
  · have e1 := e0 ⟨rp τ, hS⟩
    simp only at e1
    have e2 : lam (rp τ) = lm ⟨rp τ, hS⟩ := dif_pos hS
    conv_lhs => rw [hτ', rr'_z h, map_smul, e1, smul_eq_mul]
    change _ = Complex.exp (lam (rp τ) - _ + _)
    rw [e2]
    have e3 : lm ⟨rp τ, hS⟩ - ((1 + D * q : ℤ) : ℂ) * (rp τ * Complex.I) + ((1 + D * q : ℤ) : ℂ) * (τ * Complex.I) = ((n * Pd D : ℝ) : ℂ) * Complex.I + lm ⟨rp τ, hS⟩ + ((q * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.D0
      have : (τ : ℂ) = (rp τ : ℂ) + n * (Pd D : ℂ) := by exact_mod_cast hτ'
      rw [this]
      unfold Pd; push_cast; field_simp; ring
    rw [e3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]; rfl

/-- on a connected set where the circles are regular there is one `J ≡ 1 mod D` with branches -/
theorem br_U (hl : ∀ x ∈ K, l x ≠ 0) {S : Set V} (hS : IsPreconnected S) (hr : ∀ x ∈ S, x ≠ 0 ∧ ∀ τ, rr' ρ x τ ≠ 0) : ∃ q : ℤ, ∀ x ∈ S, Gd D ρ x ∧ ∃ ℓ, Br D ρ l (1 + D * q) x ℓ := by
  have hP := Pd_pos h.D0
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.D0
  rcases S.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · exact ⟨0, fun x hx => by rw [h0] at hx; exact absurd hx (notMem_empty x)⟩
  haveI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have cl : Continuous l := LinearMap.continuous_of_finiteDimensional l
  have lr : ∀ (x : S) τ, l (rr' ρ x.1 τ) ≠ 0 := fun x τ => hl _ (h.ρm _ ((hr x.1 x.2).2 τ))
  have cc : Continuous fun p : S × ℝ => l (rr' ρ p.1.1 p.2) := cl.comp ((rr'_c h).comp (((continuous_subtype_val.subtype_mk fun x : S => (hr x.1 x.2).1).comp continuous_fst).prodMk continuous_snd))
  let H : C(I × S, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨l (rr' ρ p.2.1 (p.1.1 * Pd D)) / l (rr' ρ p.2.1 0), div_ne_zero (lr _ _) (lr _ _)⟩,
    ((cc.comp (continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).div (cc.comp (continuous_snd.prodMk continuous_const)) fun p => lr _ _).subtype_mk _⟩
  let f0 : C(S, ℂ) := ContinuousMap.const _ 0
  have H0 : ∀ x : S, H (0, x) = ⟨_, (f0 x).exp_ne_zero⟩ := fun x => Subtype.ext (by
    change l (rr' ρ x.1 ((0 : ℝ) * Pd D)) / l (rr' ρ x.1 0) = Complex.exp 0
    rw [zero_mul, div_self (lr x 0), Complex.exp_zero])
  let L := Complex.isCoveringMap_exp.liftHomotopy H f0 H0
  have hL : ∀ (t : I) (x : S), Complex.exp (L (t, x)) = l (rr' ρ x.1 (t.1 * Pd D)) / l (rr' ρ x.1 0) := fun t x => congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f0 H0) (t, x))
  have hL0 : ∀ x : S, L (0, x) = 0 := fun x => Complex.isCoveringMap_exp.liftHomotopy_zero H f0 H0 x
  have hL1 : ∀ x : S, Complex.exp (L (1, x)) = Complex.exp (Pd D * Complex.I) := fun x => by
    rw [hL]
    change l (rr' ρ x.1 ((1 : ℝ) * Pd D)) / _ = _
    rw [one_mul, show Pd D = 0 + Pd D by ring, rr'_P h, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ (lr x 0), zero_add]; rfl
  have hc := log_const (X := S) (a := fun x => L (1, x)) (b := fun _ => (Pd D * Complex.I : ℂ)) (L.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const hL1
  obtain ⟨k, hk⟩ := exp_int (c := L (1, ⟨p, hp⟩) - Pd D * Complex.I) (by rw [Complex.exp_sub, hL1, div_self (Complex.exp_ne_zero _)])
  refine ⟨k, fun x hx => ⟨⟨0, fun τ _ _ => (hr x hx).2 τ, fun _ => (hr x hx).2⟩, ?_⟩⟩
  obtain ⟨α, cα, hα⟩ := clogE (X := ℝ) (φ := fun τ => l (rr' ρ x τ)) (cl.comp (rr'_cx h (hr x hx).1)) fun τ => lr ⟨x, hx⟩ τ
  have s1 : ∀ τ, α (τ + Pd D) - (α τ + Pd D * Complex.I) = α (0 + Pd D) - (α 0 + Pd D * Complex.I) := fun τ => log_const (a := fun τ => α (τ + Pd D)) (b := fun τ => α τ + Pd D * Complex.I) (cα.comp (by fun_prop)) (cα.add continuous_const) (fun τ => by
    rw [← hα, rr'_P h, map_smul, hα, Complex.exp_add, smul_eq_mul, mul_comm]; rfl) τ 0
  have s2 : α (0 + Pd D) - α 0 = L (1, ⟨x, hx⟩) := by
    have := log_const (X := I) (a := fun t => α (t.1 * Pd D) - α 0) (b := fun t => L (t, ⟨x, hx⟩)) ((cα.comp (continuous_subtype_val.mul continuous_const)).sub continuous_const) (L.continuous.comp (continuous_id.prodMk continuous_const)) (fun t => by
      rw [hL, Complex.exp_sub, ← hα, ← hα]) 1 0
    rw [hL0] at this
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, one_mul, zero_mul, sub_self] at this
    rw [zero_add]; linear_combination this
  have s3 := hc ⟨x, hx⟩ ⟨p, hp⟩
  refine ⟨fun τ => α τ - ((1 + D * k : ℤ) : ℂ) * (τ * Complex.I), fun τ => ?_, fun τ _ => ⟨cα.continuousAt.sub (by fun_prop), by rw [hα, sub_add_cancel]⟩⟩
  have s4 : α (τ + Pd D) = α τ + Pd D * Complex.I + k * (2 * Real.pi * Complex.I) := by linear_combination s1 τ + s2 + s3 + hk
  change α (τ + Pd D) - _ = α τ - _
  rw [s4]
  unfold Pd; push_cast; field_simp; ring

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- a binary form without zero off the origin has degree 0 -/
theorem noz (h2 : Module.finrank ℂ V = 2) {n : ℕ} {g : V → ℂ} (hg : IsF n g) (h0 : ∀ x, x ≠ 0 → g x ≠ 0) : n = 0 := by
  by_contra hn
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [h2]; norm_num)
  obtain ⟨q1, hq1⟩ := exists_ne (0 : V)
  obtain ⟨q0, L, hL, l1, l2, l3, l4⟩ := coords h2 hq1
  have n0 : ∀ t : ℂ, q0 + t • q1 ≠ 0 := fun t h => by
    have := congrFun (congrArg L h) 1
    simp [l2, l4] at this
  have a1 : Continuous fun s : ℂ => q1 + s • q0 := by fun_prop
  have da : Differentiable ℂ fun t : ℂ => q0 + t • q1 := by fun_prop
  have dp : Differentiable ℂ fun t : ℂ => (g (q0 + t • q1))⁻¹ := fun t => ((hg.cd.differentiable one_ne_zero).comp da t).inv (h0 _ (n0 t))
  have i0 : Tendsto (fun t : ℂ => t⁻¹) (cocompact ℂ) (𝓝 0) := by rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
  have inv0 : Tendsto (fun t : ℂ => q1 + t⁻¹ • q0) (cocompact ℂ) (𝓝 q1) := by
    have h1 : Tendsto (fun s : ℂ => q1 + s • q0) (𝓝 0) (𝓝 (q1 + (0 : ℂ) • q0)) := a1.continuousAt
    rw [zero_smul, add_zero] at h1
    exact h1.comp i0
  have ne0 : ∀ᶠ t in cocompact ℂ, t ≠ (0 : ℂ) := by
    have := (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    filter_upwards [this] with t ht using ht
  have lim : Tendsto (fun t : ℂ => (g (q0 + t • q1))⁻¹) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℂ => (t⁻¹) ^ n * (g (q1 + t⁻¹ • q0))⁻¹) (cocompact ℂ) (𝓝 (0 ^ n * (g q1)⁻¹)) := (i0.pow n).mul ((hg.cd.continuous.continuousAt.tendsto.comp inv0).inv₀ (h0 q1 hq1))
    rw [zero_pow hn, zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [ne0] with t ht
    have : q0 + t • q1 = t • (q1 + t⁻¹ • q0) := by rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]
    rw [this, hg.hom, mul_inv, inv_pow]
  have hc := congrFun (dp.eq_const_of_tendsto_cocompact lim) 0
  exact inv_ne_zero (h0 _ (n0 0)) hc

theorem isF_one : IsF 0 (fun _ : V => (1 : ℂ)) := ⟨contDiff_const, fun c x => by simp⟩

/-- **a continuous function without zero off the origin, homogeneous of an integer degree, has degree 0 and a logarithm** -/
theorem nv (h2 : Module.finrank ℂ V = 2) {J : ℤ} {R : V → ℂ} (cR : ContinuousOn R {0}ᶜ) (h0 : ∀ x, x ≠ 0 → R x ≠ 0) (hom : ∀ c : ℂ, c ≠ 0 → ∀ x, x ≠ 0 → R (c • x) = c ^ J * R x) :
    J = 0 ∧ ∃ H : V → ℂ, ContinuousOn H {0}ᶜ ∧ ∀ x, x ≠ 0 → R x = Complex.exp (H x) := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [h2]; norm_num)
  have key : ∀ (n : ℕ) (R : V → ℂ), ContinuousOn R {0}ᶜ → (∀ x, x ≠ 0 → R x ≠ 0) → (∀ c : ℂ, c ≠ 0 → ∀ x, x ≠ 0 → R (c • x) = c ^ n * R x) → n = 0 ∧ ∃ H : V → ℂ, ContinuousOn H {0}ᶜ ∧ ∀ x, x ≠ 0 → R x = Complex.exp (H x) := fun n R cR h0 hom => by
    obtain ⟨g, H, hg, cH, H0, rel, hx⟩ := plane h2 cR hom fun x hx h => absurd h (h0 x hx)
    have g0 : ∀ x, x ≠ 0 → g x ≠ 0 := fun x hx h => h0 x hx (by rw [rel x hx, h, zero_mul])
    have hn := noz h2 hg.isF g0
    subst hn
    obtain ⟨χ, hχ⟩ := ratio h2 (R := g) isF_one hg.isF hg.isF.cd.continuous.continuousOn (fun c hc x _ => by rw [hg.isF.hom, pow_zero, one_mul]) (fun x _ => by rw [mul_one]) (by obtain ⟨x, hx⟩ := exists_ne (0 : V); exact ⟨x, hx, one_ne_zero⟩)
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have χ0 : χ ≠ 0 := by rw [← hχ x hx]; exact g0 x hx
    exact ⟨rfl, fun x => Complex.log χ + H x, continuousOn_const.add cH, fun x hx => by rw [rel x hx, hχ x hx, Complex.exp_add, Complex.exp_log χ0]⟩
  rcases Int.eq_nat_or_neg J with ⟨n, rfl | rfl⟩
  · obtain ⟨a, b⟩ := key n R cR h0 fun c hc x hx => by rw [hom c hc x hx, zpow_natCast]
    exact ⟨by rw [a]; rfl, b⟩
  · obtain ⟨a, H, b1, b2⟩ := key n (fun x => (R x)⁻¹) (cR.inv₀ h0) (fun x hx => inv_ne_zero (h0 x hx)) fun c hc x hx => by rw [hom c hc x hx, zpow_neg, zpow_natCast, mul_inv, inv_inv]
    exact ⟨by rw [a]; rfl, fun x => -H x, b1.neg, fun x hx => by rw [Complex.exp_neg, ← b2 x hx, inv_inv]⟩

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- the complex cone over `K` -/
def CK (K : Set V) : Set V := {x | ∃ c : ℂ, c ≠ 0 ∧ c • x ∈ K}

def Ex (K C : Set V) (J : ℤ) (u : V → ℂ) : Prop := ∃ s : V → ℂ, ContinuousOn s (C ∪ CK K) ∧ (∀ x ∈ C ∪ CK K, s x ≠ 0) ∧ (∀ c : ℂ, c ≠ 0 → ∀ x ∈ C ∪ CK K, s (c • x) = c ^ J * s x) ∧ ∀ x ∈ K, ‖x‖ = 1 → s x = u x

variable {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ}

variable (h : PC D K ρ η) {l : V →ₗ[ℂ] ℂ} {J : ℤ}

@[reducible] def pact (V : Type) [NormedAddCommGroup V] : DistribMulAction PUnit.{1} V where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

include h

/-- a continuous function on `K` with one value on each circle extends to a continuous function of degree 0 -/
theorem ext0 {f : V → ℂ} (hf : ContinuousOn f K) (hu : ∀ x ∈ K, ∀ u : ℂ, ‖u‖ = 1 → u • x ∈ K → f (u • x) = f x) :
    ∃ H : V → ℂ, ContinuousOn H {0}ᶜ ∧ (∀ c : ℂ, c ≠ 0 → ∀ x, x ≠ 0 → H (c • x) = H x) ∧ ∀ x ∈ K, ‖x‖ = 1 → H x = f x := by
  classical
  letI := pact V
  haveI : SMulCommClass PUnit.{1} ℂ V := ⟨fun _ _ _ => rfl⟩
  haveI : ContinuousConstSMul PUnit.{1} V := ⟨fun _ => continuous_id⟩
  let K' : SubMulAction PUnit.{1} V := ⟨K, fun _ _ hx => hx⟩
  have cf : Continuous fun x : K' => f x.1 := continuousOn_iff_continuous_domRestrict.1 hf
  have E : ∀ g : ℂ → ℝ, Continuous g → ∃ θ : C({z : V // z ≠ 0}, ℝ), (∀ x (hx : x ∈ K), θ ⟨x, h.K0 x hx⟩ = g (f x)) ∧ ∀ u z, θ (MILROT.cE u z) = θ z := fun g hg => by
    obtain ⟨θ, a, b, -⟩ := MILROT.ang_ext K' h.K0 h.Kcl ⟨fun x => g (f x.1), hg.comp cf⟩ (fun _ _ => rfl) fun x u hu' hx => congrArg g (hu x.1 x.2 u hu' hx)
    exact ⟨θ, fun x hx => a ⟨x, hx⟩, b⟩
  obtain ⟨θ, a1, a2⟩ := E Complex.re Complex.continuous_re
  obtain ⟨θ', b1, b2⟩ := E Complex.im Complex.continuous_im
  let N : {z : V // z ≠ 0} → {z : V // z ≠ 0} := fun z => ⟨nm z.1, nm_ne z.2⟩
  have cN : Continuous N := (nm_cont continuous_subtype_val fun z => z.2).subtype_mk _
  let F : {z : V // z ≠ 0} → ℂ := fun z => (θ (N z) : ℂ) + (θ' (N z) : ℂ) * Complex.I
  have cF : Continuous F := (Complex.continuous_ofReal.comp (θ.continuous.comp cN)).add ((Complex.continuous_ofReal.comp (θ'.continuous.comp cN)).mul continuous_const)
  let H : V → ℂ := fun x => if hx : x ≠ 0 then F ⟨x, hx⟩ else 0
  have Hx : ∀ x (hx : x ≠ 0), H x = F ⟨x, hx⟩ := fun x hx => dif_pos hx
  refine ⟨H, ?_, fun c hc x hx => ?_, fun x hx hn => ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2 ((cF.comp (continuous_subtype_val.subtype_mk fun z : ({0}ᶜ : Set V) => z.2)).congr fun z => (Hx z.1 z.2).symm)
  · rw [Hx x hx, Hx _ (smul_ne_zero hc hx)]
    have e1 : N ⟨c • x, smul_ne_zero hc hx⟩ = MILROT.cE (Circle.exp c.arg) (N ⟨x, hx⟩) := Subtype.ext (by
      change nm (c • x) = ((Circle.exp c.arg : Circle) : ℂ) • nm x
      rw [nm_cs hc, Circle.coe_exp]; rfl)
    change (θ _ : ℂ) + (θ' _ : ℂ) * Complex.I = _
    rw [e1, a2, b2]
  · rw [Hx x (h.K0 x hx)]
    have e1 : N ⟨x, h.K0 x hx⟩ = ⟨x, h.K0 x hx⟩ := Subtype.ext (nm_one hn)
    change (θ (N _) : ℂ) + (θ' (N _) : ℂ) * Complex.I = _
    rw [e1, a1 x hx, b1 x hx, Complex.re_add_im]

/-- the difference of the mean and the value at the point -/
def dl (D : ℕ) (ρ : V → V) (l : V →ₗ[ℂ] ℂ) (J : ℤ) (x : V) : ℂ := by
  classical exact if hx : ∃ ℓ, Br D ρ l J x ℓ then mn D ρ hx.choose x - hx.choose 0 else 0

theorem dl_eq {x : V} (hx : x ≠ 0) (hg : Gd D ρ x) (h0 : rr' ρ x 0 ≠ 0) {ℓ : ℝ → ℂ} (h1 : Br D ρ l J x ℓ) : dl D ρ l J x = mn D ρ ℓ x - ℓ 0 := by
  have hx' : ∃ ℓ, Br D ρ l J x ℓ := ⟨ℓ, h1⟩
  unfold dl
  rw [dif_pos hx']
  obtain ⟨k, hk⟩ := Br.uniq h hg hx'.choose_spec h1
  have e1 : mn D ρ hx'.choose x = mn D ρ ℓ x + k * (2 * Real.pi * Complex.I) := by
    rw [mn_eq h hx hx'.choose_spec 0, mn_eq h hx h1 0]
    exact mean_add h hx (omB_c h hx h1) fun τ _ h0 => hk τ (om_r h hx h0)
  rw [e1, hk 0 h0]; ring

theorem mn_cs {x : V} (hx : x ≠ 0) {ℓ : ℝ → ℂ} (h1 : Br D ρ l J x ℓ) {c : ℂ} (hc : c ≠ 0) : mn D ρ (fun τ => ℓ (τ + c.arg) + J * (c.arg * Complex.I)) (c • x) = mn D ρ ℓ x + J * (c.arg * Complex.I) := by
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  rw [mn_eq h hcx (h1.cs hc) 0]
  have h2 : Continuous fun τ => (om D ρ (c • x) τ : ℂ) * ℓ (τ + c.arg) := by
    have : (fun τ => (om D ρ (c • x) τ : ℂ) * ℓ (τ + c.arg)) = (fun τ => (om D ρ x τ : ℂ) * ℓ τ) ∘ fun τ => τ + c.arg := funext fun τ => by simp only [Function.comp, om_cs h hc]
    rw [this]; exact (omB_c h hx h1).comp (by fun_prop)
  rw [mean_add h hcx h2 fun τ _ _ => rfl]
  congr 1
  simp only [om_cs h hc]
  rw [intervalIntegral.integral_comp_add_right (f := fun τ => (om D ρ x τ : ℂ) * ℓ τ), intervalIntegral.integral_comp_add_right (f := fun τ => om D ρ x τ), zero_add, zero_add, add_comm (Pd D), ← mn_eq h hx h1]

theorem gK {y : V} (hy : y ∈ K) (hl : ∀ x ∈ K, l x ≠ 0) : Gd D ρ y := by obtain ⟨⟨a, b⟩, -⟩ := br_K h hl hy 0; exact ⟨0, a, b⟩

theorem rK {y : V} (hy : y ∈ K) : rr' ρ y 0 = nm y := by unfold rr'; rw [e_0, one_smul, h.ρid _ (K_nm h hy)]

theorem dl_cont (hl : ∀ x ∈ K, l x ≠ 0) (q : ℤ) : ContinuousOn (dl D ρ l (1 + D * q)) K := fun x0 hx0 => by
  obtain ⟨⟨a1, a2⟩, -⟩ := br_K h hl hx0 q
  obtain ⟨δ, F, G, δ0, cF, cG, hb⟩ := loc (J := 1 + D * q) h hl (h.K0 x0 hx0) a1 a2
  have key : ∀ x ∈ K, ‖x - x0‖ ≤ δ → dl D ρ l (1 + D * q) x = F x - G x := fun x hxS hx => by
    obtain ⟨-, ℓ, hB⟩ := br_K h hl hxS q
    obtain ⟨k, hk, hk'⟩ := hb x hx (h.K0 x hxS) (gK h hxS hl) ℓ hB
    rw [dl_eq h (h.K0 x hxS) (gK h hxS hl) (by rw [rK h hxS]; exact nm_ne (h.K0 x hxS)) hB, hk, hk']; ring
  refine (cF.sub cG).continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (key x0 hx0 (by rw [sub_self, norm_zero]; exact δ0.le))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x0 δ0)] with x hx hx'
  exact key x hx (by rw [← dist_eq_norm]; exact hx')

theorem dl_mu (hl : ∀ x ∈ K, l x ≠ 0) (q : ℤ) : ∀ x ∈ K, ∀ u : ℂ, ‖u‖ = 1 → u • x ∈ K → dl D ρ l (1 + D * q) (u • x) = dl D ρ l (1 + D * q) x := fun x hx u hu hux => by
  have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.D0
  have u0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  obtain ⟨-, ℓ, hB⟩ := br_K h hl hx q
  rw [dl_eq h (h.K0 _ hux) (gK h hux hl) (by rw [rK h hux]; exact nm_ne (h.K0 _ hux)) (hB.cs u0), dl_eq h (h.K0 x hx) (gK h hx hl) (by rw [rK h hx]; exact nm_ne (h.K0 x hx)) hB, mn_cs h (h.K0 x hx) hB u0]
  have hp := h.circ x hx u hu hux
  have e1 : u = e u.arg := by have := Complex.norm_mul_exp_arg_mul_I u; rw [hu, Complex.ofReal_one, one_mul] at this; exact this.symm
  rw [e1, e_pow] at hp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hp
  have e2 : u.arg = 0 + n • Pd D := by
    have h3 : (((D : ℝ) * u.arg : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := mul_right_cancel₀ Complex.I_ne_zero (by rw [hn]; push_cast; ring)
    have h4 : (D : ℝ) * u.arg = n * (2 * Real.pi) := by exact_mod_cast h3
    rw [zero_add, zsmul_eq_mul]; unfold Pd; field_simp; linarith
  have e3 : ℓ (0 + u.arg) = ℓ 0 := by
    rw [zero_add]; conv_lhs => rw [e2]
    exact (Function.Periodic.zsmul (f := ℓ) hB.1 n) 0
  rw [e3]; ring

/-- **the form `l` on `K` extends over each set with branches** -/
theorem ex_of (hl : ∀ x ∈ K, l x ≠ 0) {C : Set V} {q : ℤ} (hC : ∀ x ∈ C, x ≠ 0 ∧ Gd D ρ x ∧ ∃ ℓ, Br D ρ l (1 + D * q) x ℓ) : Ex K C (1 + D * q) l := by
  have hS : ∀ x ∈ C ∪ CK K, x ≠ 0 ∧ Gd D ρ x ∧ ∃ ℓ, Br D ρ l (1 + D * q) x ℓ := by
    rintro x (hx | ⟨c, hc, hx⟩)
    · exact hC x hx
    · have e1 : c⁻¹ • c • x = x := inv_smul_smul₀ hc x
      obtain ⟨-, ℓ, hB⟩ := br_K h hl hx q
      have := h.K0 _ hx
      refine ⟨fun h0 => this (by rw [h0, smul_zero]), ?_, ?_⟩
      · rw [← e1]; exact (gK h hx hl).cs (inv_ne_zero hc)
      · rw [← e1]; exact ⟨_, hB.cs (inv_ne_zero hc)⟩
  obtain ⟨H, cH, H0, HK⟩ := ext0 h (dl_cont h hl q) (dl_mu h hl q)
  refine ⟨fun x => sm D ρ l (1 + D * q) x * Complex.exp (-H x), (sm_cont h hl hS).mul (Complex.continuous_exp.comp_continuousOn (cH.mono fun x hx => (hS x hx).1).neg), fun x hx => mul_ne_zero (sm_ne h (hS x hx).1) (Complex.exp_ne_zero _), fun c hc x hx => ?_, fun x hx hn => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hS x hx
    simp only
    rw [sm_hom h a1 a2 a3 hc, H0 c hc x a1, mul_assoc]
  · obtain ⟨-, ℓ, hB⟩ := br_K h hl hx q
    have x0 := h.K0 x hx
    have r0 : rr' ρ x 0 ≠ 0 := by rw [rK h hx]; exact nm_ne x0
    simp only
    rw [HK x hx hn, sm_eq h x0 (gK h hx hl) hB, dl_eq h x0 (gK h hx hl) r0 hB, hn, Complex.ofReal_one, one_zpow, one_mul, ← Complex.exp_add]
    have e1 := (hB.2 0 r0).2
    rw [rK h hx, nm_one hn] at e1
    rw [e1]; congr 1; push_cast; ring

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {K C : Set V} {J J' : ℤ} {u u' : V → ℂ}

theorem CK_c {x : V} (hx : x ∈ CK K) {c : ℂ} (hc : c ≠ 0) : c • x ∈ CK K := by
  obtain ⟨d, hd, h⟩ := hx
  exact ⟨d * c⁻¹, mul_ne_zero hd (inv_ne_zero hc), by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]; exact h⟩

theorem Ex.mul (a : Ex K C J u) (b : Ex K C J' u') : Ex K C (J + J') fun x => u x * u' x := by
  obtain ⟨s, a1, a2, a3, a4⟩ := a; obtain ⟨t, b1, b2, b3, b4⟩ := b
  exact ⟨fun x => s x * t x, a1.mul b1, fun x hx => mul_ne_zero (a2 x hx) (b2 x hx), fun c hc x hx => by simp only; rw [a3 c hc x hx, b3 c hc x hx, zpow_add₀ hc]; ring, fun x hx hn => by simp only; rw [a4 x hx hn, b4 x hx hn]⟩

theorem Ex.zpow (a : Ex K C J u) (n : ℤ) : Ex K C (J * n) fun x => u x ^ n := by
  obtain ⟨s, a1, a2, a3, a4⟩ := a
  exact ⟨fun x => s x ^ n, a1.zpow₀ n fun x hx => Or.inl (a2 x hx), fun x hx => zpow_ne_zero _ (a2 x hx), fun c hc x hx => by simp only; rw [a3 c hc x hx, mul_zpow, zpow_mul], fun x hx hn => by simp only; rw [a4 x hx hn]⟩

theorem Ex.one : Ex K C 0 fun _ => 1 := ⟨fun _ => 1, continuousOn_const, fun _ _ => one_ne_zero, fun c _ x _ => by simp, fun _ _ _ => rfl⟩

theorem Ex.prod {ι : Type} (S : Finset ι) {J : ι → ℤ} {u : ι → V → ℂ} (a : ∀ i ∈ S, Ex K C (J i) (u i)) : Ex K C (∑ i ∈ S, J i) fun x => ∏ i ∈ S, u i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Ex.one (K := K) (C := C)
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (a i (Finset.mem_insert_self _ _)).mul (ih fun j hj => a j (Finset.mem_insert_of_mem hj))

/-- a linear form without zero on `C ∪ CK` -/
theorem ex_lin {l : V →ₗ[ℂ] ℂ} (h : ∀ x ∈ C ∪ CK K, l x ≠ 0) : Ex K C 1 l :=
  ⟨l, (LinearMap.continuous_of_finiteDimensional l).continuousOn, h, fun c _ x _ => by rw [map_smul, zpow_one]; rfl, fun _ _ _ => rfl⟩

/-- the extension on `CK` is determined -/
theorem Ex.det {s t : V → ℂ} (Kr : ∀ r : ℝ, 0 < r → ∀ x ∈ K, (r : ℂ) • x ∈ K) (K0 : ∀ x ∈ K, x ≠ 0)
    (hs : ∀ c : ℂ, c ≠ 0 → ∀ x ∈ CK K, s (c • x) = c ^ J * s x) (ht : ∀ c : ℂ, c ≠ 0 → ∀ x ∈ CK K, t (c • x) = c ^ J * t x) (e : ∀ x ∈ K, ‖x‖ = 1 → s x = t x) : ∀ x ∈ CK K, s x = t x := by
  rintro x ⟨c, hc, hx⟩
  have hn : (0 : ℝ) < ‖c • x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (K0 _ hx))
  let d : ℂ := ((‖c • x‖⁻¹ : ℝ) : ℂ) * c
  have hd : d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hn.ne') hc
  have e1 : d • x = nm (c • x) := by rw [nm_c, smul_smul]
  have e2 := e (d • x) (by rw [e1, nm_c]; exact Kr _ hn _ hx) (by rw [e1]; exact nm_norm (K0 _ hx))
  rw [hs d hd x ⟨c, hc, hx⟩, ht d hd x ⟨c, hc, hx⟩] at e2
  exact mul_left_cancel₀ (zpow_ne_zero _ hd) e2

/-- **GLUING.** The plane without 0 is covered by `CK` and finitely many disjoint open cones; if `u` extends over each cone with one degree `J`, then `J = 0` and `u` has a logarithm -/
theorem glue (h2 : Module.finrank ℂ V = 2) (Kr : ∀ r : ℝ, 0 < r → ∀ x ∈ K, (r : ℂ) • x ∈ K) (K0 : ∀ x ∈ K, x ≠ 0) {ι : Type} [Finite ι] {C : ι → Set V} (Co : ∀ i, IsOpen (C i)) (Cc : ∀ i, ∀ c : ℂ, c ≠ 0 → ∀ x ∈ C i, c • x ∈ C i)
    (C0 : ∀ i, ∀ x ∈ C i, x ≠ 0 ∧ x ∉ CK K) (Cd : ∀ i j x, x ∈ C i → x ∈ C j → i = j) (cov : ∀ x : V, x ≠ 0 → x ∈ CK K ∨ ∃ i, x ∈ C i)
    (he : Ex K ∅ J u) (h : ∀ i, Ex K (C i) J u) : J = 0 ∧ ∃ H : V → ℂ, ContinuousOn H {0}ᶜ ∧ ∀ x ∈ K, ‖x‖ = 1 → u x = Complex.exp (H x) := by
  classical
  obtain ⟨s0, a1, a2, a3, a4⟩ := he
  choose s b1 b2 b3 b4 using h
  rw [empty_union] at a1 a2 a3
  have CKn : ∀ x ∈ CK K, x ≠ 0 := by
    rintro x ⟨c, hc, hx⟩ h0; exact K0 _ hx (by rw [h0, smul_zero])
  have agree : ∀ i, ∀ x ∈ CK K, s i x = s0 x := fun i => Ex.det Kr K0 (fun c hc x hx => b3 i c hc x (Or.inr hx)) a3 fun x hx hn => by rw [a4 x hx hn, b4 i x hx hn]
  let R : V → ℂ := fun x => if hx : ∃ i, x ∈ C i then s hx.choose x else s0 x
  have Ri : ∀ i, ∀ x ∈ C i, R x = s i x := fun i x hx => by
    have hx' : ∃ i, x ∈ C i := ⟨i, hx⟩
    change (if hx : ∃ i, x ∈ C i then s hx.choose x else s0 x) = _
    rw [dif_pos hx', Cd _ _ x hx'.choose_spec hx]
  have R0 : ∀ x ∈ CK K, R x = s0 x := fun x hx => dif_neg fun ⟨i, hi⟩ => (C0 i x hi).2 hx
  have RW : ∀ i, ∀ x ∈ C i ∪ CK K, R x = s i x := fun i x hx => by
    rcases hx with hx | hx
    · exact Ri i x hx
    · rw [R0 x hx, agree i x hx]
  have cR : ContinuousOn R {0}ᶜ := fun x hx => by
    rcases cov x hx with hk | ⟨i, hi⟩
    · have hsub : ({0}ᶜ : Set V) ⊆ CK K ∪ ⋃ i, (C i ∪ CK K) := fun y hy => by
        rcases cov y hy with h1 | ⟨i, h1⟩
        · exact Or.inl h1
        · exact Or.inr (mem_iUnion.2 ⟨i, Or.inl h1⟩)
      refine ContinuousWithinAt.mono (ContinuousWithinAt.union ?_ ?_) hsub
      · exact (a1 x hk).congr (fun y hy => R0 y hy) (R0 x hk)
      · change Tendsto R (𝓝[⋃ i, (C i ∪ CK K)] x) _
        rw [nhdsWithin_iUnion]
        exact tendsto_iSup.2 fun i => (b1 i x (Or.inr hk)).congr (fun y hy => RW i y hy) (RW i x (Or.inr hk))
    · have h1 : ContinuousAt (s i) x := ((b1 i).mono subset_union_left).continuousAt ((Co i).mem_nhds hi)
      exact (h1.congr (by filter_upwards [(Co i).mem_nhds hi] with y hy using (Ri i y hy).symm)).continuousWithinAt
  obtain ⟨j0, H, cH, hH⟩ := nv h2 (J := J) cR (fun x hx => by
      rcases cov x hx with hk | ⟨i, hi⟩
      · rw [R0 x hk]; exact a2 x hk
      · rw [Ri i x hi]; exact b2 i x (Or.inl hi)) fun c hc x hx => by
      rcases cov x hx with hk | ⟨i, hi⟩
      · rw [R0 x hk, R0 _ (CK_c hk hc)]; exact a3 c hc x hk
      · rw [Ri i x hi, Ri i _ (Cc i c hc x hi)]; exact b3 i c hc x (Or.inl hi)
  exact ⟨j0, H, cH, fun x hx hn => by rw [← hH x (K0 x hx), R0 x ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩, a4 x hx hn]⟩

/-- the power `l^n` of a form with all its zeros in the cone `C` extends over `C` with the degree `n` only for `n = 0` -/
theorem star0 (h2 : Module.finrank ℂ V = 2) (Kr : ∀ r : ℝ, 0 < r → ∀ x ∈ K, (r : ℂ) • x ∈ K) (K0 : ∀ x ∈ K, x ≠ 0) {C : Set V} (Co : IsOpen C) (Cc : ∀ c : ℂ, c ≠ 0 → ∀ x ∈ C, c • x ∈ C)
    (Cn : ∀ x ∈ C, x ≠ 0 ∧ x ∉ CK K) (Oo : IsOpen {x : V | x ≠ 0 ∧ x ∉ C ∪ CK K}) {l : V →ₗ[ℂ] ℂ} (hl : ∀ x, x ≠ 0 → x ∉ C → l x ≠ 0) {n : ℤ} (h : Ex K C n fun x => l x ^ n) : n = 0 := by
  classical
  obtain ⟨s, b1, b2, b3, b4⟩ := h
  have CKn : ∀ x ∈ CK K, x ≠ 0 := by
    rintro x ⟨c, hc, hx⟩ h0; exact K0 _ hx (by rw [h0, smul_zero])
  have cl : Continuous l := LinearMap.continuous_of_finiteDimensional l
  have lh : ∀ (c : ℂ) x, l (c • x) ^ n = c ^ n * l x ^ n := fun c x => by rw [map_smul, smul_eq_mul, mul_zpow]
  have agree : ∀ x ∈ CK K, s x = l x ^ n := Ex.det Kr K0 (fun c hc x hx => b3 c hc x (Or.inr hx)) (fun c hc x hx => lh c x) b4
  let R : V → ℂ := fun x => if x ∈ C then s x else l x ^ n
  have R1 : ∀ x ∈ C, R x = s x := fun x hx => if_pos hx
  have R2 : ∀ x, x ∉ C → R x = l x ^ n := fun x hx => if_neg hx
  have RW : ∀ x ∈ C ∪ CK K, R x = s x := fun x hx => by
    rcases hx with hx | hx
    · exact R1 x hx
    · rw [R2 x fun h => (Cn x h).2 hx, agree x hx]
  refine (nv h2 (J := n) (R := R) (fun x hx => ?_) (fun x hx => ?_) fun c hc x hx => ?_).1
  · have cln : x ∉ C → ContinuousAt (fun x => l x ^ n) x := fun h => cl.continuousAt.zpow₀ n (Or.inl (hl x hx h))
    by_cases h1 : x ∈ C
    · have h3 : ContinuousAt s x := (b1.mono subset_union_left).continuousAt (Co.mem_nhds h1)
      exact (h3.congr (by filter_upwards [Co.mem_nhds h1] with y hy using (R1 y hy).symm)).continuousWithinAt
    · by_cases h4 : x ∈ CK K
      · have hsub : ({0}ᶜ : Set V) ⊆ (C ∪ CK K) ∪ Cᶜ := fun y _ => by
          by_cases h5 : y ∈ C
          · exact Or.inl (Or.inl h5)
          · exact Or.inr h5
        refine ContinuousWithinAt.mono (ContinuousWithinAt.union ?_ ?_) hsub
        · exact (b1 x (Or.inr h4)).congr RW (RW x (Or.inr h4))
        · exact (cln h1).continuousWithinAt.congr (fun y hy => R2 y hy) (R2 x h1)
      · have h5 : x ∈ {x : V | x ≠ 0 ∧ x ∉ C ∪ CK K} := ⟨hx, fun h => h.elim h1 h4⟩
        exact ((cln h1).congr (by filter_upwards [Oo.mem_nhds h5] with y hy using (R2 y fun h => hy.2 (Or.inl h)).symm)).continuousWithinAt
  · by_cases h1 : x ∈ C
    · rw [R1 x h1]; exact b2 x (Or.inl h1)
    · rw [R2 x h1]; exact zpow_ne_zero _ (hl x hx h1)
  · by_cases h1 : x ∈ C
    · rw [R1 x h1, R1 _ (Cc c hc x h1)]; exact b3 c hc x (Or.inl h1)
    · rw [R2 x h1, R2 _ fun h => h1 (by have := Cc c⁻¹ (inv_ne_zero hc) _ h; rwa [inv_smul_smul₀ hc] at this)]; exact lh c x

/-- **THE INDEX COUNT.** Finitely many disjoint open cones `C i` cover the plane without `CK`; `l i` is a linear form with its zeros in `C i`; `l i` extends over `C i` with a degree `1 + D q i`. If there are at most `D` cones, then the product of the `l i` has a logarithm on `K`, and there are exactly `D` cones -/
theorem count (h2 : Module.finrank ℂ V = 2) {D : ℕ} (hD : D ≠ 0) (Kr : ∀ r : ℝ, 0 < r → ∀ x ∈ K, (r : ℂ) • x ∈ K) (K0 : ∀ x ∈ K, x ≠ 0) {ι : Type} [Fintype ι] {C : ι → Set V} (Co : ∀ i, IsOpen (C i)) (Cc : ∀ i, ∀ c : ℂ, c ≠ 0 → ∀ x ∈ C i, c • x ∈ C i)
    (C0 : ∀ i, ∀ x ∈ C i, x ≠ 0 ∧ x ∉ CK K) (Cd : ∀ i j x, x ∈ C i → x ∈ C j → i = j) (cov : ∀ x : V, x ≠ 0 → x ∈ CK K ∨ ∃ i, x ∈ C i)
    (l : ι → V →ₗ[ℂ] ℂ) (hl : ∀ i x, x ≠ 0 → x ∉ C i → l i x ≠ 0) (q : ι → ℤ) (hq : ∀ i, Ex K (C i) (1 + D * q i) (l i)) (he : Ex K ∅ D fun _ => 1) (hcard : Fintype.card ι ≤ D) :
    Fintype.card ι = D ∧ (∀ i, q i = -1) ∧ ∃ H : V → ℂ, ContinuousOn H {0}ᶜ ∧ ∀ x ∈ K, ‖x‖ = 1 → ∏ i, l i x = Complex.exp (H x) := by
  classical
  have CKn : ∀ x ∈ CK K, x ≠ 0 := by
    rintro x ⟨c, hc, hx⟩ h0; exact K0 _ hx (by rw [h0, smul_zero])
  have q0 : ∀ i, q i ≠ 0 := fun i h0 => by
    have h1 := hq i
    rw [h0, mul_zero, add_zero] at h1
    refine one_ne_zero (star0 h2 Kr K0 (Co i) (Cc i) (C0 i) ?_ (hl i) (n := 1) (by simpa using h1))
    have : {x : V | x ≠ 0 ∧ x ∉ C i ∪ CK K} = ⋃ j ∈ {j | j ≠ i}, C j := by
      ext x; simp only [mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨a, b⟩
        rcases cov x a with c | ⟨j, c⟩
        · exact absurd (Or.inr c) b
        · exact ⟨j, fun e => b (Or.inl (e ▸ c)), c⟩
      · rintro ⟨j, a, b⟩
        exact ⟨(C0 j x b).1, fun c => c.elim (fun c => a (Cd _ _ x b c)) (C0 j x b).2⟩
    rw [this]; exact isOpen_biUnion fun j _ => Co j
  let n : ι → ℤ := fun i => ∏ j ∈ Finset.univ.erase i, q j
  let c : ℤ := ∏ i, q i
  have nq : ∀ i, q i * n i = c := fun i => Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have ext1 : ∀ i j, i ≠ j → Ex K (C i) 1 (l j) := fun i j hij => ex_lin fun x hx => by
    rcases hx with hx | hx
    · exact hl j x (C0 i x hx).1 fun h => hij (Cd _ _ x hx h)
    · exact hl j x (CKn x hx) fun h => (C0 j x h).2 hx
  have ex1 : ∀ i, Ex K (C i) (∑ j, n j + D * c) fun x => ∏ j, l j x ^ n j := fun i => by
    have h1 := Ex.prod (K := K) (C := C i) Finset.univ (J := fun j => (if j = i then 1 + D * q i else 1) * n j) (u := fun j x => l j x ^ n j) fun j _ => by
      by_cases hij : j = i
      · subst hij; simpa using (hq j).zpow (n j)
      · simpa [hij] using (ext1 i j (Ne.symm hij)).zpow (n j)
    have h3 : ∑ j, (if j = i then 1 + D * q i else 1) * n j = ∑ j, n j + D * c := by
      have : ∀ j, (if j = i then 1 + (D : ℤ) * q i else 1) * n j = n j + if j = i then D * c else 0 := fun j => by
        split_ifs with h
        · rw [h, ← nq i]; ring
        · ring
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i fun _ => (D : ℤ) * c, if_pos (Finset.mem_univ i)]
    rwa [h3] at h1
  have exe : Ex K ∅ (∑ j, n j + D * c) fun x => ∏ j, l j x ^ n j := by
    have h1 := Ex.prod (K := K) (C := ∅) Finset.univ (J := fun j => 1 * n j) (u := fun j x => l j x ^ n j) fun j _ => (ex_lin fun x hx => by
      rcases hx with hx | hx
      · exact absurd hx (notMem_empty x)
      · exact hl j x (CKn x hx) fun h => (C0 j x h).2 hx).zpow (n j)
    have h2 := h1.mul (he.zpow c)
    simpa using h2
  obtain ⟨hJ, H, cH, hH⟩ := glue h2 Kr K0 Co Cc C0 Cd cov exe ex1
  have c0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => q0 i
  have hs : ∑ i, (1 + (q i : ℚ)⁻¹) = Fintype.card ι - D := by
    rw [Finset.sum_add_distrib]
    have e1 : ∀ i, (q i : ℚ)⁻¹ = n i / c := fun i => by
      have a : (q i : ℚ) ≠ 0 := Int.cast_ne_zero.2 (q0 i)
      have b : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 c0
      have d : (q i : ℚ) * n i = c := by exact_mod_cast nq i
      field_simp; linarith
    have e2 : (∑ i, (n i : ℚ)) = -(D * c) := by
      have : ((∑ j, n j + D * c : ℤ) : ℚ) = 0 := by rw [hJ]; rfl
      push_cast at this; linarith
    have b : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 c0
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.sum_div, e2]
    simp; field_simp; ring
  have pos : ∀ i, (0 : ℚ) ≤ 1 + (q i : ℚ)⁻¹ := fun i => by
    have a : (1 : ℚ) ≤ |(q i : ℚ)| := by exact_mod_cast Int.one_le_abs (q0 i)
    have b : |(q i : ℚ)⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ a
    linarith [(abs_le.1 b).1]
  have hc' : (Fintype.card ι : ℚ) ≤ D := by exact_mod_cast hcard
  have z : ∑ i, (1 + (q i : ℚ)⁻¹) = 0 := le_antisymm (by rw [hs]; linarith) (Finset.sum_nonneg fun i _ => pos i)
  have q1 : ∀ i, q i = -1 := fun i => by
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => pos i).1 z i (Finset.mem_univ i)
    have b : (q i : ℚ) ≠ 0 := Int.cast_ne_zero.2 (q0 i)
    have d : (q i : ℚ) = -1 := by field_simp at a; linarith
    exact_mod_cast d
  refine ⟨by have : (Fintype.card ι : ℚ) = D := by linarith
             exact_mod_cast this, q1, ?_⟩
  have n1 : ∀ i, n i = -c := fun i => by have := nq i; rw [q1 i] at this; linarith
  have c1 : c = 1 ∨ c = -1 := by
    refine Int.isUnit_iff.1 ?_
    exact Finset.prod_induction q IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i _ => by rw [q1 i]; exact isUnit_one.neg
  rcases c1 with c1 | c1
  · refine ⟨fun x => -H x, cH.neg, fun x hx hn => ?_⟩
    have a := hH x hx hn
    simp only [n1, c1, zpow_neg, zpow_one, Finset.prod_inv_distrib] at a
    rw [Complex.exp_neg, ← a, inv_inv]
  · refine ⟨H, cH, fun x hx hn => ?_⟩
    have a := hH x hx hn
    simp only [n1, c1, neg_neg, zpow_one] at a
    exact a

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ}

theorem exD (h : PC D K ρ η) : Ex K ∅ D fun _ => 1 := by
  classical
  let X := {x : V // x ∈ CK K}
  have X0 : ∀ x : X, x.1 ≠ 0 := by
    rintro ⟨x, c, hc, hx⟩ h0
    exact h.K0 _ hx (by change x = 0 at h0; rw [h0, smul_zero])
  have ex : ∀ x : X, ∃ u : Circle, (u : ℂ) • nm x.1 ∈ K := by
    rintro ⟨x, c, hc, hx⟩
    refine ⟨Circle.exp c.arg, ?_⟩
    have := K_nm h hx
    rw [nm_cs hc] at this
    rw [Circle.coe_exp]; exact this
  choose u hu using ex
  have un : ∀ (x : X) (v : Circle), (v : ℂ) • nm x.1 ∈ K → v ^ D = u x ^ D := fun x v hv => by
    have h1 := h.circ _ (hu x) ((v * (u x)⁻¹ : Circle) : ℂ) (Circle.norm_coe _) (by
      rw [smul_smul, ← Circle.coe_mul, inv_mul_cancel_right]; exact hv)
    have h2 : (v * (u x)⁻¹) ^ D = 1 := Circle.ext (by rw [Circle.coe_pow]; exact h1)
    rw [mul_pow, inv_pow, mul_inv_eq_one] at h2; exact h2
  have cu : Continuous fun x : X => u x ^ D := by
    refine continuous_of_isClosed_graph ?_
    have cN : Continuous fun x : X => nm x.1 := nm_cont continuous_subtype_val X0
    have h1 : IsClosed {p : (X × Circle) × Circle | (p.2 : ℂ) • nm p.1.1.1 ∈ insert 0 K ∧ p.2 ^ D = p.1.2} := by
      have k1 : Continuous fun p : (X × Circle) × Circle => (p.2 : ℂ) • nm p.1.1.1 := (continuous_subtype_val.comp continuous_snd).smul (cN.comp (continuous_fst.comp continuous_fst))
      have k2 : IsClosed ((fun p : (X × Circle) × Circle => (p.2 : ℂ) • nm p.1.1.1) ⁻¹' insert 0 K) := h.Kcl.preimage k1
      have k3 : IsClosed {p : (X × Circle) × Circle | p.2 ^ D = p.1.2} := isClosed_eq (continuous_snd.pow D) (continuous_snd.comp continuous_fst)
      exact k2.inter k3
    convert isClosedMap_fst_of_compactSpace _ h1 using 1
    ext ⟨x, w⟩
    simp only [Function.graph, mem_setOf_eq, mem_image, Prod.exists]
    constructor
    · intro hx; exact ⟨x, w, u x, ⟨Or.inr (hu x), hx⟩, rfl⟩
    · rintro ⟨x', w', v, ⟨a, b⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rcases a with a | a
      · exact absurd a (smul_ne_zero (Circle.coe_ne_zero v) (nm_ne (X0 x')))
      · rw [← b]; exact (un x' v a).symm
  let s : V → ℂ := fun x => if hx : x ∈ CK K then (‖x‖ : ℂ) ^ (D : ℤ) * ((u ⟨x, hx⟩ ^ D : Circle) : ℂ)⁻¹ else 1
  have sx : ∀ x (hx : x ∈ CK K), s x = (‖x‖ : ℂ) ^ (D : ℤ) * ((u ⟨x, hx⟩ ^ D : Circle) : ℂ)⁻¹ := fun x hx => dif_pos hx
  refine ⟨s, ?_, fun x hx => ?_, fun c hc x hx => ?_, fun x hx hn => ?_⟩
  · rw [empty_union]
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have c1 : Continuous fun x : X => (‖x.1‖ : ℂ) ^ (D : ℤ) * ((u x ^ D : Circle) : ℂ)⁻¹ := by
      refine Continuous.mul ?_ ((continuous_subtype_val.comp cu).inv₀ fun x => Circle.coe_ne_zero _)
      simp only [zpow_natCast]
      exact (Complex.continuous_ofReal.comp continuous_subtype_val.norm).pow D
    exact c1.congr fun x => (sx x.1 x.2).symm
  · rw [empty_union] at hx; rw [sx x hx]
    exact mul_ne_zero (zpow_ne_zero _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (X0 ⟨x, hx⟩)))) (inv_ne_zero (Circle.coe_ne_zero _))
  · rw [empty_union] at hx
    have hcx := CK_c hx hc
    rw [sx x hx, sx _ hcx]
    have h1 := un ⟨x, hx⟩ (u ⟨c • x, hcx⟩ * Circle.exp c.arg) (by
      rw [Circle.coe_mul, mul_smul, Circle.coe_exp]
      have := hu ⟨c • x, hcx⟩
      rw [nm_cs hc] at this; exact this)
    have h2 : ((u ⟨x, hx⟩ ^ D : Circle) : ℂ) = ((u ⟨c • x, hcx⟩ ^ D : Circle) : ℂ) * e c.arg ^ D := by
      rw [← h1, mul_pow, Circle.coe_mul]; congr 1
    have h3 : c ^ (D : ℤ) = (‖c‖ : ℂ) ^ (D : ℤ) * e c.arg ^ D := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
      rw [mul_zpow, zpow_natCast (Complex.exp _)]; rfl
    rw [h2, h3, norm_smul, Complex.ofReal_mul, mul_zpow]
    have h4 : e c.arg ^ D ≠ 0 := pow_ne_zero _ (e_ne _)
    have h5 : ((u ⟨c • x, hcx⟩ ^ D : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    field_simp
  · have hx' : x ∈ CK K := ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩
    rw [sx x hx', hn, Complex.ofReal_one, one_zpow, one_mul]
    have h1 := un ⟨x, hx'⟩ 1 (by rw [Circle.coe_one, one_smul]; change nm x ∈ K; rw [nm_one hn]; exact hx)
    rw [← h1, one_pow, Circle.coe_one, inv_one]

/-- **THE FORM FROM THE FACES.** If the plane without `CK` is a union of at most `D` disjoint open connected cones, and there is one line in each cone such that the group permutes these lines, then the product of their linear forms is an invariant form of degree `D` with an angle function on `K` -/
theorem form (h : PC D K ρ η) (h2 : Module.finrank ℂ V = 2) {N : Type} [Group N] [Finite N] [DistribMulAction N V] [UA N V] (Kn : ∀ (n : N), ∀ x ∈ K, n • x ∈ K) (Kne : K.Nonempty)
    {ι : Type} [Fintype ι] {C : ι → Set V} (Co : ∀ i, IsOpen (C i)) (Cc : ∀ i, ∀ c : ℂ, c ≠ 0 → ∀ x ∈ C i, c • x ∈ C i) (C0 : ∀ i, ∀ x ∈ C i, x ≠ 0 ∧ x ∉ CK K) (Cd : ∀ i j x, x ∈ C i → x ∈ C j → i = j)
    (cov : ∀ x : V, x ≠ 0 → x ∈ CK K ∨ ∃ i, x ∈ C i) (Cp : ∀ i, IsPreconnected (C i)) (hcard : Fintype.card ι ≤ D) (z : ι → V) (hz : ∀ i, z i ∈ C i) (π : N → ι → ι) (hπ : ∀ n i, ∃ a : ℂ, a ≠ 0 ∧ n • z i = a • z (π n i)) :
    ∃ g th, Iv N g ∧ PolF D g ∧ ContinuousOn th K ∧ ∀ x ∈ K, g x ≠ 0 ∧ g x = (‖g x‖ : ℂ) * Complex.exp (((th x : ℝ) : ℂ) * Complex.I) := by
  classical
  have E : ∀ i, ∃ (q0 : V) (l : V →ₗ[ℂ] ℂ), (∀ y, ∃ b : ℂ, y = b • z i + l y • q0) ∧ l (z i) = 0 := fun i => by
    obtain ⟨q0, L, hL, -, l2, -, -⟩ := coords h2 (C0 i _ (hz i)).1
    exact ⟨q0, (LinearMap.proj 1).comp L.toLinearMap, fun y => ⟨L y 0, hL y⟩, l2⟩
  choose q0 l hl1 hl2 using E
  have CKn : ∀ x ∈ CK K, x ≠ 0 := by
    rintro x ⟨c, hc, hx⟩ h0; exact h.K0 _ hx (by rw [h0, smul_zero])
  have hl : ∀ i x, x ≠ 0 → x ∉ C i → l i x ≠ 0 := fun i x hx hxC h0 => by
    obtain ⟨b, hb⟩ := hl1 i x
    rw [h0, zero_smul, add_zero] at hb
    have b0 : b ≠ 0 := fun h => hx (by rw [hb, h, zero_smul])
    exact hxC (by rw [hb]; exact Cc i b b0 _ (hz i))
  have Kk : ∀ x ∈ K, x ∈ CK K := fun x hx => ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩
  have hlK : ∀ i, ∀ x ∈ K, l i x ≠ 0 := fun i x hx => hl i x (h.K0 x hx) fun h' => (C0 i x h').2 (Kk x hx)
  have η0 : η ≠ 0 := fun h0 => by have := h.nη; rw [h0, norm_zero] at this; exact zero_ne_one this
  have reg : ∀ i, ∀ x ∈ C i, x ≠ 0 ∧ ∀ τ, rr' ρ x τ ≠ 0 := fun i x hx => ⟨(C0 i x hx).1, fun τ h0 => by
    have hx0 := (C0 i x hx).1
    obtain ⟨y, hy, e1⟩ := h.ρ0 _ (smul_ne_zero (e_ne _) (nm_ne hx0)) h0
    refine (C0 i x hx).2 ⟨η⁻¹ * e τ * ((‖x‖⁻¹ : ℝ) : ℂ), mul_ne_zero (mul_ne_zero (inv_ne_zero η0) (e_ne _)) (Complex.ofReal_ne_zero.2 (inv_pos.2 (norm_pos_iff.2 hx0)).ne'), ?_⟩
    rw [mul_smul, ← nm_c, mul_smul, e1, inv_smul_smul₀ η0]; exact hy⟩
  have Q : ∀ i, ∃ q : ℤ, Ex K (C i) (1 + D * q) (l i) := fun i => by
    obtain ⟨q, hq⟩ := br_U h (hlK i) (Cp i) (reg i)
    exact ⟨q, ex_of h (hlK i) fun x hx => ⟨(C0 i x hx).1, (hq x hx).1, (hq x hx).2⟩⟩
  choose q hq using Q
  obtain ⟨cd, -, H, cH, hH⟩ := count h2 h.D0 h.Kr h.K0 Co Cc C0 Cd cov l hl q hq (exD h) hcard
  let g : V → ℂ := fun x => ∏ i, l i x
  have hg : PolF D g := by
    let L : V ≃ₗ[ℂ] (Fin 2 → ℂ) := (Module.finBasisOfFinrankEq ℂ V h2).equivFun
    let p : MvPolynomial (Fin 2) ℂ := ∏ i, (MvPolynomial.C (l i (L.symm (Pi.single 0 1))) * MvPolynomial.X 0 + MvPolynomial.C (l i (L.symm (Pi.single 1 1))) * MvPolynomial.X 1)
    have hp : p.IsHomogeneous D := by
      have := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset ι) (fun i => MvPolynomial.C (l i (L.symm (Pi.single 0 1))) * MvPolynomial.X 0 + MvPolynomial.C (l i (L.symm (Pi.single 1 1))) * MvPolynomial.X (1 : Fin 2)) (fun _ => 1) fun i _ => by
        have a := (MvPolynomial.isHomogeneous_C (Fin 2) (l i (L.symm (Pi.single 0 1)))).mul (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2))
        have b := (MvPolynomial.isHomogeneous_C (Fin 2) (l i (L.symm (Pi.single 1 1)))).mul (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))
        rw [zero_add] at a b
        exact a.add b
      rwa [Finset.sum_const, Finset.card_univ, cd, smul_eq_mul, mul_one] at this
    have := PolF.mk' (E := V) hp L.toLinearMap
    convert this using 2 with x
    simp only [p, map_prod, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, g]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e1 : x = L x 0 • L.symm (Pi.single 0 1) + L x 1 • L.symm (Pi.single 1 1) := L.injective (by
      rw [map_add, map_smul, map_smul, L.apply_symm_apply, L.apply_symm_apply]
      funext j; fin_cases j <;> simp)
    conv_lhs => rw [e1]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (L x 1)]; rfl
  have g0 : ∀ x ∈ K, g x ≠ 0 := fun x hx => Finset.prod_ne_zero_iff.2 fun i _ => hlK i x hx
  let th : V → ℝ := fun x => (H (nm x)).im
  have cth : ContinuousOn th K := Complex.continuous_im.comp_continuousOn (cH.comp (fun x hx => ((nm_cont (A := {x : V // x ≠ 0}) continuous_subtype_val fun z => z.2) |> continuousOn_iff_continuous_domRestrict.2 : ContinuousOn nm {x : V | x ≠ 0}).mono (fun x hx => h.K0 x hx) x hx) fun x hx => nm_ne (h.K0 x hx))
  have ath : ∀ x ∈ K, g x = (‖g x‖ : ℂ) * Complex.exp (((th x : ℝ) : ℂ) * Complex.I) := fun x hx => by
    have x0 := h.K0 x hx
    have a := hH _ (K_nm h hx) (nm_norm x0)
    change g (nm x) = _ at a
    have b : g x = ((‖x‖ ^ D : ℝ) : ℂ) * g (nm x) := by
      conv_lhs => rw [show x = (‖x‖ : ℂ) • nm x by rw [nm_c, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 x0), Complex.ofReal_one, one_smul]]
      rw [hg.isF.hom]; push_cast; rfl
    have c : ‖g x‖ = ‖x‖ ^ D * Real.exp (H (nm x)).re := by rw [b, norm_mul, a, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [c, b, a, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, Complex.re_add_im]
  have inj : ∀ n, Function.Injective (π n) := fun n i j hij => by
    obtain ⟨a, a0, ha⟩ := hπ n i
    obtain ⟨b, b0, hb⟩ := hπ n j
    have e1 : n • z i = n • ((a * b⁻¹) • z j) := by rw [UA.comm, hb, ha, hij, smul_smul, mul_assoc, inv_mul_cancel₀ b0, mul_one]
    have e2 := (MulAction.injective n) e1
    exact Cd i j (z i) (hz i) (by rw [e2]; exact Cc j _ (mul_ne_zero a0 (inv_ne_zero b0)) _ (hz j))
  have semi : ∀ n : N, ∃ χ : ℂ, ∀ x, g (n • x) = χ * g x := fun n => by
    refine ⟨∏ i, l (π n i) (n • q0 i), fun x => ?_⟩
    have e1 : g (n • x) = ∏ i, l (π n i) (n • x) := (Function.Bijective.prod_comp (Finite.injective_iff_bijective.1 (inj n)) fun i => l i (n • x)).symm
    rw [e1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ := hl1 i x
    obtain ⟨a, a0, ha⟩ := hπ n i
    conv_lhs => rw [hb]
    rw [smul_add, UA.comm n b, UA.comm n (l i x), ha, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, hl2, smul_zero, smul_zero, zero_add, smul_eq_mul, mul_comm]
  haveI : PreconnectedSpace K := Subtype.preconnectedSpace h.Kpc
  obtain ⟨k0, hk0⟩ := Kne
  have inv1 : ∀ (n : N) x, g (n • x) = g x := fun n x => by
    obtain ⟨χ, hχ⟩ := semi n
    have pw : ∀ (k : ℕ) x, g (n ^ k • x) = χ ^ k * g x := fun k => by
      induction k with
      | zero => intro x; rw [pow_zero, one_smul, pow_zero, one_mul]
      | succ k ih => intro x; rw [pow_succ, mul_smul, ih, hχ, pow_succ]; ring
    have χ0 : χ ≠ 0 := fun h0 => g0 _ (Kn n _ hk0) (by rw [hχ, h0, zero_mul])
    have cn : Continuous fun x : V => n • x := LinearMap.continuous_of_finiteDimensional ({ toFun := fun x => n • x, map_add' := fun x y => smul_add n x y, map_smul' := fun c x => UA.comm n c x } : V →ₗ[ℂ] V)
    have ct : Continuous fun x : K => th x.1 := continuousOn_iff_continuous_domRestrict.1 cth
    have ct' : Continuous fun x : K => th (n • x.1) := ct.comp ((cn.comp continuous_subtype_val).subtype_mk fun x => Kn n _ x.2)
    have h3 := log_const (X := K) (a := fun x => ((th (n • x.1) : ℝ) : ℂ) * Complex.I) (b := fun x => ((th x.1 : ℝ) : ℂ) * Complex.I + ((χ.arg : ℝ) : ℂ) * Complex.I) ((Complex.continuous_ofReal.comp ct').mul continuous_const) (((Complex.continuous_ofReal.comp ct).mul continuous_const).add continuous_const) (fun x => by
      have a := ath _ (Kn n _ x.2)
      rw [hχ, norm_mul, ath x.1 x.2] at a
      have b : (‖g x.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (g0 _ x.2))
      have c : (‖χ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 χ0)
      have d := Complex.norm_mul_exp_arg_mul_I χ
      rw [← ath x.1 x.2] at a
      have a' : χ * ((‖g x.1‖ : ℂ) * Complex.exp (((th x.1 : ℝ) : ℂ) * Complex.I)) = ((‖χ‖ * ‖g x.1‖ : ℝ) : ℂ) * Complex.exp (((th (n • x.1) : ℝ) : ℂ) * Complex.I) := by rw [← ath x.1 x.2]; exact a
      rw [← d, Complex.ofReal_mul] at a'
      simp only [norm_mul, Complex.norm_real, norm_norm, Complex.norm_exp_ofReal_mul_I, mul_one] at a'
      rw [Complex.exp_add]
      refine mul_left_cancel₀ (mul_ne_zero c b) ?_
      rw [← a']; ring)
    let c : ℝ := th (n • k0) - th k0
    have hc : ∀ x ∈ K, th (n • x) = th x + c := fun x hx => by
      have a := h3 ⟨x, hx⟩ ⟨k0, hk0⟩
      have b : (((th (n • x) - th x : ℝ)) : ℂ) = ((c : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        push_cast [c]; linear_combination a
      have := Complex.ofReal_injective b; linarith
    have hk : ∀ k : ℕ, n ^ k • k0 ∈ K ∧ th (n ^ k • k0) = th k0 + k * c := fun k => by
      induction k with
      | zero => rw [pow_zero, one_smul]; exact ⟨hk0, by simp⟩
      | succ k ih => rw [pow_succ', mul_smul]; exact ⟨Kn n _ ih.1, by rw [hc _ ih.1, ih.2]; push_cast; ring⟩
    have o0 : orderOf n ≠ 0 := (orderOf_pos n).ne'
    have c0 : c = 0 := by
      have a := (hk (orderOf n)).2
      rw [pow_orderOf_eq_one, one_smul] at a
      have b : (orderOf n : ℝ) * c = 0 := by linarith
      exact (mul_eq_zero.1 b).resolve_left (Nat.cast_ne_zero.2 o0)
    have χ1 : χ = (‖χ‖ : ℂ) := by
      have a := ath _ (Kn n _ hk0)
      rw [hc _ hk0, c0, add_zero, hχ, norm_mul, Complex.ofReal_mul, mul_assoc, ← ath _ hk0] at a
      exact mul_right_cancel₀ (g0 _ hk0) a
    have χp : ‖χ‖ ^ orderOf n = 1 := by
      have a := pw (orderOf n) k0
      rw [pow_orderOf_eq_one, one_smul] at a
      have b : χ ^ orderOf n = 1 := mul_right_cancel₀ (g0 _ hk0) (by rw [← a, one_mul])
      rw [← norm_pow, b, norm_one]
    have χ2 : ‖χ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) o0).1 χp
    rw [hχ, χ1, χ2, Complex.ofReal_one, one_mul]
  exact ⟨g, th, ⟨inv1⟩, hg, cth, fun x hx => ⟨g0 x hx, ath x hx⟩⟩

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

open scoped Pointwise

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ}

/-- the complement of the complex cone over `K`, without 0. Its components are the (open) faces -/
def Uc (K : Set V) : Set V := {x | x ≠ 0 ∧ x ∉ CK K}

/-- there are at most `D` faces: of any `D + 1` points two are in one face -/
def AtMost (D : ℕ) (K : Set V) : Prop := ∀ s : Finset V, (∀ x ∈ s, x ∈ Uc K) → (∀ x ∈ s, ∀ y ∈ s, y ∈ connectedComponentIn (Uc K) x → x = y) → s.card ≤ D

/-- the stabiliser of a face keeps a line in this face -/
def LineFix (N : Type) [Group N] [DistribMulAction N V] (K : Set V) : Prop := ∀ x ∈ Uc K, ∃ z ∈ connectedComponentIn (Uc K) x, ∀ n : N, n • z ∈ connectedComponentIn (Uc K) x → ∃ a : ℂ, a ≠ 0 ∧ n • z = a • z

theorem Uc_open (h : PC D K ρ η) : IsOpen (Uc K) := by
  have k1 : Continuous fun p : V × Circle => (p.2 : ℂ) • p.1 := (continuous_subtype_val.comp continuous_snd).smul continuous_fst
  have k2 := isClosedMap_fst_of_compactSpace _ (h.Kcl.preimage k1)
  rw [← isClosed_compl_iff]
  convert k2 using 1
  ext x
  simp only [mem_compl_iff, Uc, mem_setOf_eq, mem_image, mem_preimage, Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · intro hx
    by_cases x0 : x = 0
    · exact ⟨1, Or.inl (by rw [x0, smul_zero])⟩
    · have : x ∈ CK K := by by_contra h1; exact hx ⟨x0, h1⟩
      obtain ⟨c, hc, h1⟩ := this
      refine ⟨Circle.exp c.arg, Or.inr ?_⟩
      have hp : (0 : ℝ) < ‖c‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hc)
      have h2 := h.Kr _ hp _ h1
      have h3 : ((‖c‖⁻¹ : ℝ) : ℂ) • c • x = ((Circle.exp c.arg : Circle) : ℂ) • x := by
        rw [smul_smul]; congr 1
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
        rw [Circle.coe_exp, ← mul_assoc]
        have : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
        simp [this]
      rwa [h3] at h2
  · rintro ⟨u, h1⟩ ⟨x0, hx⟩
    rcases h1 with h1 | h1
    · exact smul_ne_zero (Circle.coe_ne_zero u) x0 h1
    · exact hx ⟨u, Circle.coe_ne_zero u, h1⟩

theorem Uc_c {x : V} (hx : x ∈ Uc K) {c : ℂ} (hc : c ≠ 0) : c • x ∈ Uc K :=
  ⟨smul_ne_zero hc hx.1, fun h => hx.2 (by have := CK_c h (inv_ne_zero hc); rwa [inv_smul_smul₀ hc] at this)⟩

theorem comp_c {x y : V} (hy : y ∈ connectedComponentIn (Uc K) x) {c : ℂ} (hc : c ≠ 0) : c • y ∈ connectedComponentIn (Uc K) x := by
  have hyU : y ∈ Uc K := connectedComponentIn_subset _ _ hy
  have h1 : IsPreconnected ({0}ᶜ : Set ℂ) := (isConnected_compl_singleton_of_one_lt_rank (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected
  have h2 : IsPreconnected ((fun c : ℂ => c • y) '' {0}ᶜ) := h1.image _ (by fun_prop)
  have h3 := h2.subset_connectedComponentIn (F := Uc K) (x := y) ⟨1, one_ne_zero, one_smul ℂ y⟩ (by rintro _ ⟨c, hc, rfl⟩; exact Uc_c hyU hc)
  rw [connectedComponentIn_eq hy]
  exact h3 ⟨c, hc, rfl⟩

/-- **THE FORM FROM THE TWO FACTS ON THE FACES** -/
theorem form2 (h : PC D K ρ η) (h2 : Module.finrank ℂ V = 2) {N : Type} [Group N] [Finite N] [DistribMulAction N V] [UA N V] (Kn : ∀ (n : N), ∀ x ∈ K, n • x ∈ K) (Kne : K.Nonempty)
    (hF : AtMost D K) (hL : LineFix N K) :
    ∃ g th, Iv N g ∧ PolF D g ∧ ContinuousOn th K ∧ ∀ x ∈ K, g x ≠ 0 ∧ g x = (‖g x‖ : ℂ) * Complex.exp (((th x : ℝ) : ℂ) * Complex.I) := by
  classical
  have oU := Uc_open h
  have cn : ∀ n : N, Continuous fun x : V => n • x := fun n => LinearMap.continuous_of_finiteDimensional ({ toFun := fun x => n • x, map_add' := fun x y => smul_add n x y, map_smul' := fun c x => UA.comm n c x } : V →ₗ[ℂ] V)
  let ι := {C : Set V // ∃ x ∈ Uc K, C = connectedComponentIn (Uc K) x}
  have pt : ∀ i : ι, ∃ x, x ∈ Uc K ∧ i.1 = connectedComponentIn (Uc K) x := fun i => i.2
  choose p p1 p2 using pt
  have pin : ∀ i, p i ∈ i.1 := fun i => by
    have := mem_connectedComponentIn (p1 i); rwa [← p2 i] at this
  have pinj : ∀ i j, p j ∈ i.1 → i = j := fun i j hj => Subtype.ext (by
    rw [p2 i] at hj; rw [p2 i, p2 j]; exact connectedComponentIn_eq hj)
  have bd : ∀ t : Finset ι, t.card ≤ D := fun t => by
    rw [← Finset.card_image_of_injective t (f := p) fun i j hij => pinj i j (by rw [← hij]; exact pin i)]
    refine hF _ (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact p1 i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      rw [← p2 i] at hxy; rw [pinj i j hxy]
  haveI : Finite ι := by
    by_contra hi
    haveI : Infinite ι := not_finite_iff_infinite.1 hi
    obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq ι (D + 1)
    have := bd t; omega
  letI : Fintype ι := Fintype.ofFinite ι
  have nCK : ∀ (n : N) x, x ∈ CK K → n • x ∈ CK K := by
    rintro n x ⟨c, hc, hx⟩; exact ⟨c, hc, by rw [← UA.comm]; exact Kn n _ hx⟩
  have nU : ∀ (n : N) x, x ∈ Uc K → n • x ∈ Uc K := fun n x hx => ⟨fun h0 => hx.1 (by have := congrArg (n⁻¹ • ·) h0; simpa using this), fun h1 => hx.2 (by have := nCK n⁻¹ _ h1; rwa [inv_smul_smul] at this)⟩
  have nC1 : ∀ (n : N) x, x ∈ Uc K → n • connectedComponentIn (Uc K) x ⊆ connectedComponentIn (Uc K) (n • x) := fun n x hx => by
    refine (isPreconnected_connectedComponentIn.image (fun y => n • y) (cn n).continuousOn).subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; exact nU n y (connectedComponentIn_subset _ _ hy)
  have nC : ∀ (n : N) x, x ∈ Uc K → n • connectedComponentIn (Uc K) x = connectedComponentIn (Uc K) (n • x) := fun n x hx => by
    refine (nC1 n x hx).antisymm ?_
    have := nC1 n⁻¹ _ (nU n x hx)
    rw [inv_smul_smul] at this
    exact Set.subset_smul_set_iff.2 this
  let ac : N → ι → ι := fun n i => ⟨n • i.1, n • p i, nU n _ (p1 i), by rw [← nC n _ (p1 i), ← p2 i]⟩
  have ln : ∀ i : ι, ∃ z ∈ i.1, ∀ n : N, n • z ∈ i.1 → ∃ a : ℂ, a ≠ 0 ∧ n • z = a • z := fun i => by
    have := hL _ (p1 i); rwa [← p2 i] at this
  choose z0 z1 z2 using ln
  let R0 : ι → Set V := fun i => (Quotient.mk (MulAction.orbitRel N (Set V)) i.1).out
  have hR : ∀ i : ι, ∃ n : N, n • R0 i = i.1 := fun i => by
    have h1 : (MulAction.orbitRel N (Set V)).r i.1 (R0 i) := (MulAction.orbitRel N (Set V)).symm (Quotient.mk_out (s := MulAction.orbitRel N (Set V)) i.1)
    exact MulAction.orbitRel_apply.1 h1
  choose m hm using hR
  let R : ι → ι := fun i => ⟨R0 i, by
    have h1 : R0 i = (ac (m i)⁻¹ i).1 := by change _ = (m i)⁻¹ • i.1; rw [← hm i, inv_smul_smul]
    rw [h1]; exact (ac (m i)⁻¹ i).2⟩
  have Ra : ∀ n i, R (ac n i) = R i := fun n i => Subtype.ext (by
    change (Quotient.mk (MulAction.orbitRel N (Set V)) (n • i.1)).out = (Quotient.mk (MulAction.orbitRel N (Set V)) i.1).out
    rw [show Quotient.mk (MulAction.orbitRel N (Set V)) (n • i.1) = Quotient.mk (MulAction.orbitRel N (Set V)) i.1 from Quotient.sound (MulAction.orbitRel_apply.2 ⟨n, rfl⟩)])
  refine form h h2 Kn Kne (C := fun i : ι => i.1) (fun i => ?_) (fun i c hc x hx => ?_) (fun i x hx => ?_) (fun i j x hi hj => ?_) (fun x hx => ?_) (fun i => ?_) (bd Finset.univ) (fun i => m i • z0 (R i)) (fun i => ?_) ac fun n i => ?_
  · change IsOpen i.1; rw [p2 i]; exact oU.connectedComponentIn
  · change _ ∈ i.1; change _ ∈ i.1 at hx; rw [p2 i] at hx ⊢; exact comp_c hx hc
  · change _ ∈ i.1 at hx; rw [p2 i] at hx; exact connectedComponentIn_subset _ _ hx
  · refine Subtype.ext ?_
    change _ ∈ i.1 at hi; change _ ∈ j.1 at hj
    rw [p2 i] at hi ⊢; rw [p2 j] at hj ⊢; rw [connectedComponentIn_eq hi, connectedComponentIn_eq hj]
  · by_cases h1 : x ∈ CK K
    · exact Or.inl h1
    · exact Or.inr ⟨⟨_, x, ⟨hx, h1⟩, rfl⟩, mem_connectedComponentIn ⟨hx, h1⟩⟩
  · change IsPreconnected i.1; rw [p2 i]; exact isPreconnected_connectedComponentIn
  · have h1 : m i • z0 (R i) ∈ m i • R0 i := Set.smul_mem_smul_set (z1 (R i))
    rw [hm i] at h1; exact h1
  · have e1 : ((m (ac n i))⁻¹ * n * m i) • z0 (R i) ∈ (R i).1 := by
      have h1 : ((m (ac n i))⁻¹ * n * m i) • z0 (R i) ∈ ((m (ac n i))⁻¹ * n * m i) • R0 i := Set.smul_mem_smul_set (z1 (R i))
      have h3 : ((m (ac n i))⁻¹ * n * m i) • R0 i = R0 i := by
        rw [mul_smul, mul_smul, hm i]
        change (m (ac n i))⁻¹ • (ac n i).1 = _
        conv_lhs => rw [← hm (ac n i)]
        rw [inv_smul_smul]; exact congrArg Subtype.val (Ra n i)
      rw [h3] at h1; exact h1
    obtain ⟨a, a0, ha⟩ := z2 (R i) _ e1
    refine ⟨a, a0, ?_⟩
    change n • m i • z0 (R i) = a • m (ac n i) • z0 (R (ac n i))
    rw [Ra, ← UA.comm, ← ha, smul_smul, smul_smul]; congr 1; group

end

end Fr1Pl

end

end

section

namespace Fr1Pl

open Topology Filter Set

/-- **COUNT OF FIXED POINTS.** A finite group acts on a finite set; `Z` acts trivially, each other element has exactly one fixed point, and each point is fixed by an element not in `Z`. Then there is a common fixed point. -/
theorem burn {S Y : Type} [Group S] [Finite S] [MulAction S Y] [Finite Y] [Nonempty Y] (Z : Subgroup S) (hZ : ∀ s ∈ Z, ∀ y : Y, s • y = y) (hu : ∀ s, s ∉ Z → ∃ y : Y, s • y = y ∧ ∀ y', s • y' = y' → y' = y)
    (hy : ∀ y : Y, ∃ s, s ∉ Z ∧ s • y = y) : ∃ y : Y, ∀ s : S, s • y = y := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype Y := Fintype.ofFinite Y
  let z := Nat.card Z
  let P := Fintype.card S
  let y := Fintype.card Y
  have z0 : 0 < z := Nat.card_pos
  have hzc : (Finset.univ.filter fun s : S => s ∈ Z).card = z := by
    change _ = Nat.card Z
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 : ∑ s : S, Fintype.card (MulAction.fixedBy Y s) = z * y + (Finset.univ.filter fun s : S => ¬ s ∈ Z).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : S => s ∈ Z)]
    congr 1
    · rw [Finset.sum_congr rfl fun s hs => show Fintype.card (MulAction.fixedBy Y s) = y from ?_, Finset.sum_const, hzc, smul_eq_mul]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun x => hZ s (Finset.mem_filter.1 hs).2 x)
    · rw [Finset.sum_congr rfl fun s hs => show Fintype.card (MulAction.fixedBy Y s) = 1 from ?_, Finset.sum_const, smul_eq_mul, mul_one]
      obtain ⟨x, hx, hx'⟩ := hu s (Finset.mem_filter.1 hs).2
      exact Fintype.card_eq_one_iff.2 ⟨⟨x, hx⟩, fun w => Subtype.ext (hx' _ w.2)⟩
  have a2 : z + (Finset.univ.filter fun s : S => ¬ s ∈ Z).card = P := by
    rw [← hzc]; exact Finset.card_filter_add_card_filter_not _
  have a3 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group S Y
  have a4 : ∑ s : S, Fintype.card (MulAction.fixedBy Y s) = ∑ x : Y, Nat.card (MulAction.stabilizer S x) := by
    have e1 : ∀ s : S, Fintype.card (MulAction.fixedBy Y s) = ∑ x : Y, if s • x = x then 1 else 0 := fun s => by
      rw [Finset.sum_boole, Fintype.card_subtype]; rfl
    have e2 : ∀ x : Y, Nat.card (MulAction.stabilizer S x) = ∑ s : S, if s • x = x then 1 else 0 := fun x => by
      rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    rw [Finset.sum_congr rfl fun s _ => e1 s, Finset.sum_congr rfl fun x _ => e2 x, Finset.sum_comm]
  have a5 : ∀ x : Y, 2 * z ≤ Nat.card (MulAction.stabilizer S x) := fun x => by
    have le : Z ≤ MulAction.stabilizer S x := fun s hs => hZ s hs x
    obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le le
    have c0 : c ≠ 0 := fun h => by rw [h, mul_zero] at hc; exact Nat.card_pos.ne' hc
    have c1 : c ≠ 1 := fun h => by
      rw [h, mul_one] at hc
      obtain ⟨s, hs, hs'⟩ := hy x
      have := Subgroup.eq_of_le_of_card_ge le hc.le
      exact hs (by rw [this]; exact hs')
    rw [hc, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a6 : y * (2 * z) ≤ ∑ s : S, Fintype.card (MulAction.fixedBy Y s) := by
    rw [a4]
    calc y * (2 * z) = ∑ _x : Y, 2 * z := by rw [Finset.sum_const, smul_eq_mul]; rfl
      _ ≤ _ := Finset.sum_le_sum fun x _ => a5 x
  have y0 : 0 < y := Fintype.card_pos
  let r := Fintype.card (Quotient (MulAction.orbitRel S Y))
  have a3' : ∑ s : S, Fintype.card (MulAction.fixedBy Y s) = r * P := a3
  have r0 : 0 < r := by
    haveI : Nonempty (Quotient (MulAction.orbitRel S Y)) := ⟨Quotient.mk _ (Classical.arbitrary Y)⟩
    exact Fintype.card_pos
  have r1 : r = 1 := by
    by_contra h
    have h2 : 2 * P ≤ r * P := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have y1 : y = 1 := by
    rw [r1, one_mul] at a3'
    have : z * y = z * 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left z0 this
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 y1
  exact ⟨x, fun s => hx _⟩

end Fr1Pl

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

open scoped unitInterval

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable (L : V ≃ₗ[ℂ] (Fin 2 → ℂ))

/-- the determinant of two vectors -/
def wd (z : V) : V →ₗ[ℂ] ℂ := (L z 0) • ((LinearMap.proj 1).comp L.toLinearMap) - (L z 1) • ((LinearMap.proj 0).comp L.toLinearMap)

theorem wd_ap (z x : V) : wd L z x = L z 0 * L x 1 - L z 1 * L x 0 := by simp [wd]

theorem wd_self (z : V) : wd L z z = 0 := by rw [wd_ap]; ring

theorem wd_sw (z x : V) : wd L z x = -wd L x z := by rw [wd_ap, wd_ap]; ring

theorem wd_dep {z x : V} (hx : x ≠ 0) (h : wd L z x = 0) : ∃ c : ℂ, z = c • x := by
  rw [wd_ap] at h
  by_cases h0 : L x 0 = 0
  · have h1 : L x 1 ≠ 0 := fun h1 => hx (L.injective (by rw [map_zero]; funext j; fin_cases j; exacts [h0, h1]))
    refine ⟨L z 1 / L x 1, L.injective ?_⟩
    rw [map_smul]; funext j; fin_cases j
    · have : L z 0 * L x 1 = 0 := by rw [h0, mul_zero, sub_zero] at h; exact h
      change L z 0 = L z 1 / L x 1 * L x 0
      rw [h0, mul_zero]; exact (mul_eq_zero.1 this).resolve_right h1
    · change L z 1 = L z 1 / L x 1 * L x 1; field_simp
  · refine ⟨L z 0 / L x 0, L.injective ?_⟩
    rw [map_smul]; funext j; fin_cases j
    · change L z 0 = L z 0 / L x 0 * L x 0; field_simp
    · change L z 1 = L z 0 / L x 0 * L x 1; field_simp; linear_combination -h

theorem cramer (z z' x : V) : wd L z z' • x = wd L x z' • z + wd L z x • z' := L.injective (by
  rw [map_smul, map_add, map_smul, map_smul]; funext j
  simp only [wd_ap, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  fin_cases j
  · change _ * L x 0 = _ * L z 0 + _ * L z' 0; ring
  · change _ * L x 1 = _ * L z 1 + _ * L z' 1; ring)

theorem wd_s {N : Type} [Group N] [DistribMulAction N V] [UA N V] {z z' : V} (h0 : wd L z z' ≠ 0) (n : N) {a b : ℂ} (ha : n • z = a • z) (hb : n • z' = b • z') (x : V) : wd L z (n • x) = b * wd L z x := by
  have h := congrArg (fun y => wd L z (n • y)) (cramer L z z' x)
  simp only [smul_add] at h
  rw [UA.comm, UA.comm, UA.comm, ha, hb, map_add] at h
  simp only [map_smul, smul_eq_mul, wd_self, mul_zero, zero_add] at h
  exact mul_left_cancel₀ h0 (by rw [h]; ring)

theorem wd_c : Continuous fun p : V × V => wd L p.1 p.2 := by
  have c : Continuous L := LinearMap.continuous_of_finiteDimensional L.toLinearMap
  have c' : ∀ i, Continuous fun x => L x i := fun i => (continuous_apply i).comp c
  simp only [wd_ap]
  exact (((c' 0).comp continuous_fst).mul ((c' 1).comp continuous_snd)).sub (((c' 1).comp continuous_fst).mul ((c' 0).comp continuous_snd))

/-- a function with a logarithm on a connected stable set cannot be multiplied by a number other than 1 -/
theorem nolog {N : Type} [Group N] [Finite N] [DistribMulAction N V] [UA N V] {A : Set V} (hA : IsPreconnected A) (hne : A.Nonempty) (n : N) (hn : ∀ x ∈ A, n • x ∈ A) {h : V → ℂ} (ch : ContinuousOn h A) {μ : ℂ}
    (hμ : ∀ x ∈ A, Complex.exp (h (n • x)) = μ * Complex.exp (h x)) : μ = 1 := by
  obtain ⟨k0, hk0⟩ := hne
  have μ0 : μ ≠ 0 := fun h0 => Complex.exp_ne_zero _ (by have := hμ _ hk0; rwa [h0, zero_mul] at this)
  haveI : PreconnectedSpace A := Subtype.preconnectedSpace hA
  have cn : Continuous fun x : V => n • x := LinearMap.continuous_of_finiteDimensional ({ toFun := fun x => n • x, map_add' := fun x y => smul_add n x y, map_smul' := fun c x => UA.comm n c x } : V →ₗ[ℂ] V)
  have ct : Continuous fun x : A => h x.1 := continuousOn_iff_continuous_domRestrict.1 ch
  have ct' : Continuous fun x : A => h (n • x.1) := ct.comp ((cn.comp continuous_subtype_val).subtype_mk fun x => hn _ x.2)
  have h3 := log_const (X := A) (a := fun x => h (n • x.1)) (b := fun x => h x.1 + Complex.log μ) ct' (ct.add continuous_const) fun x => by rw [hμ x.1 x.2, Complex.exp_add, Complex.exp_log μ0, mul_comm]
  let c : ℂ := h (n • k0) - h k0
  have hc : ∀ x ∈ A, h (n • x) = h x + c := fun x hx => by
    have a := h3 ⟨x, hx⟩ ⟨k0, hk0⟩
    simp only at a
    change _ = h x + (h (n • k0) - h k0); linear_combination a
  have hk : ∀ k : ℕ, n ^ k • k0 ∈ A ∧ h (n ^ k • k0) = h k0 + k * c := fun k => by
    induction k with
    | zero => rw [pow_zero, one_smul]; exact ⟨hk0, by simp⟩
    | succ k ih => rw [pow_succ', mul_smul]; exact ⟨hn _ ih.1, by rw [hc _ ih.1, ih.2]; push_cast; ring⟩
  have o0 : orderOf n ≠ 0 := (orderOf_pos n).ne'
  have c0 : c = 0 := by
    have a := (hk (orderOf n)).2
    rw [pow_orderOf_eq_one, one_smul] at a
    have b : (orderOf n : ℂ) * c = 0 := by linear_combination -a
    exact (mul_eq_zero.1 b).resolve_left (Nat.cast_ne_zero.2 o0)
  have := hμ _ hk0
  rw [hc _ hk0, c0, add_zero] at this
  exact (mul_right_cancel₀ (Complex.exp_ne_zero _) (by rw [one_mul]; exact this)).symm

/-- if `z` and `z'` are joined by a path that avoids the lines of the points of `C`, then `ω(z',·)/ω(z,·)` has a logarithm on `C` -/
theorem hlog {C : Set V} {z z' : V} (hj : JoinedIn {y | ∀ x ∈ C, wd L y x ≠ 0} z z') : ∃ h : V → ℂ, ContinuousOn h C ∧ ∀ x ∈ C, wd L z' x = Complex.exp (h x) * wd L z x := by
  classical
  obtain ⟨γ, hγ⟩ := hj
  have hz : ∀ x ∈ C, wd L z x ≠ 0 := by have := hγ 0; rwa [γ.source] at this
  have c1 : Continuous fun p : I × C => wd L (γ p.1) p.2.1 := (wd_c L).comp ((γ.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have c2 : Continuous fun p : I × C => wd L z p.2.1 := (wd_c L).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  let F : C(I × C, {w : ℂ // w ≠ 0}) := ⟨fun p => ⟨wd L (γ p.1) p.2.1 / wd L z p.2.1, div_ne_zero (hγ p.1 _ p.2.2) (hz _ p.2.2)⟩, (c1.div c2 fun p => hz _ p.2.2).subtype_mk _⟩
  let f : C(C, ℂ) := ⟨fun _ => 0, continuous_const⟩
  have H0 : ∀ a : C, F (0, a) = (⟨Complex.exp (f a), Complex.exp_ne_zero _⟩ : {w : ℂ // w ≠ 0}) := fun a => Subtype.ext (by
    change wd L (γ 0) a.1 / wd L z a.1 = Complex.exp 0
    rw [γ.source, div_self (hz _ a.2), Complex.exp_zero])
  let G := Complex.isCoveringMap_exp.liftHomotopy F f H0
  have hG : ∀ p, Complex.exp (G p) = wd L (γ p.1) p.2.1 / wd L z p.2.1 := fun p => congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts F f H0) p)
  let h : V → ℂ := fun x => if hx : x ∈ C then G (1, ⟨x, hx⟩) else 0
  have hx' : ∀ x (hx : x ∈ C), h x = G (1, ⟨x, hx⟩) := fun x hx => dif_pos hx
  refine ⟨h, ?_, fun x hx => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have c3 : Continuous fun x : C => G (1, x) := G.continuous.comp (continuous_const.prodMk continuous_id)
    exact c3.congr fun x => (hx' x.1 x.2).symm
  · rw [hx' x hx, hG, γ.target]; exact (div_mul_cancel₀ _ (hz x hx)).symm

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

open scoped Pointwise

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ}

/-- the way from a face to the cone: the first point outside the face -/
theorem exitp (h : PC D K ρ η) (Kne : K.Nonempty) {q : V} (hq : q ∈ Uc K) : ∃ w ∈ CK K, segment ℝ q w ⊆ insert w (connectedComponentIn (Uc K) q) := by
  obtain ⟨k, hk⟩ := Kne
  have k0 := h.K0 k hk
  have oC : IsOpen (connectedComponentIn (Uc K) q) := (Uc_open h).connectedComponentIn
  let γ : ℝ → V := fun t => (1 - t) • q + t • k
  have cγ : Continuous γ := by fun_prop
  have kC : k ∉ connectedComponentIn (Uc K) q := fun hc => (connectedComponentIn_subset _ _ hc).2 ⟨1, one_ne_zero, by rw [one_smul]; exact hk⟩
  let T : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (connectedComponentIn (Uc K) q)ᶜ
  have cT : IsCompact T := isCompact_Icc.inter_right (oC.isClosed_compl.preimage cγ)
  have T1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by change γ 1 ∉ _; simpa [γ] using kC⟩
  have hT := cT.sInf_mem ⟨1, T1⟩
  set t0 := sInf T with ht0
  obtain ⟨⟨t00, t01⟩, hw⟩ := hT
  have lo : ∀ t, 0 ≤ t → t < t0 → γ t ∈ connectedComponentIn (Uc K) q := fun t h1 h2 => by
    by_contra h3; exact absurd (csInf_le cT.bddBelow (show t ∈ T from ⟨⟨h1, h2.le.trans t01⟩, h3⟩)) (not_le.2 h2)
  have tp : 0 < t0 := lt_of_le_of_ne t00 fun h0 => hw (by rw [← h0]; simpa [γ] using mem_connectedComponentIn hq)
  have w0 : γ t0 ≠ 0 := fun h0 => by
    have e1 : (1 - t0) • q = -(t0 • k) := eq_neg_of_add_eq_zero_left h0
    have c0 : 1 - t0 ≠ 0 := fun h1 => by
      rw [h1, zero_smul, eq_comm, neg_eq_zero] at e1; exact smul_ne_zero tp.ne' k0 e1
    refine hq.2 ⟨((-(1 - t0) / t0 : ℝ) : ℂ), Complex.ofReal_ne_zero.2 (div_ne_zero (neg_ne_zero.2 c0) tp.ne'), ?_⟩
    have e2 : ((-(1 - t0) / t0 : ℝ) : ℂ) • q = k := by
      rw [Complex.coe_smul, neg_div, neg_smul, div_eq_inv_mul, mul_smul, e1, smul_neg, neg_neg, inv_smul_smul₀ tp.ne']
    rw [e2]; exact hk
  refine ⟨γ t0, ?_, ?_⟩
  · by_contra hck
    have wU : γ t0 ∈ Uc K := ⟨w0, hck⟩
    have o2 : IsOpen (γ ⁻¹' connectedComponentIn (Uc K) (γ t0)) := (Uc_open h).connectedComponentIn.preimage cγ
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (o2.mem_nhds (mem_connectedComponentIn wU)) ⟨0, tp⟩
    have hm : max l 0 < t0 := max_lt hl tp
    have a1 := le_max_left l 0
    have a2 := le_max_right l 0
    have b1 := hsub (show (max l 0 + t0) / 2 ∈ Ioc l t0 from ⟨by linarith, by linarith⟩)
    have b2 := lo ((max l 0 + t0) / 2) (by linarith) (by linarith)
    refine hw ?_
    rw [connectedComponentIn_eq b2, ← connectedComponentIn_eq b1]; exact mem_connectedComponentIn wU
  · rintro y ⟨a, b, ha, hb, hab, rfl⟩
    have e1 : a • q + b • γ t0 = γ (b * t0) := by
      obtain rfl : a = 1 - b := by linarith
      simp only [γ]; rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]; congr 2; ring
    rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with h1 | h1
    · left; rw [e1, h1, one_mul]
    · right; rw [e1]; exact lo _ (mul_nonneg hb t00) (by nlinarith)

variable (L : V ≃ₗ[ℂ] (Fin 2 → ℂ))

theorem wd_out {x0 y : V} (y0 : y ≠ 0) (hy : y ∉ connectedComponentIn (Uc K) x0) : ∀ x ∈ connectedComponentIn (Uc K) x0, wd L y x ≠ 0 := fun x hx h0 => by
  obtain ⟨c, rfl⟩ := wd_dep L (connectedComponentIn_subset _ _ hx).1 h0
  exact hy (comp_c hx fun hc => y0 (by rw [hc, zero_smul]))

/-- the complement of a face, without 0, is path connected -/
theorem joinK (h : PC D K ρ η) (Kp : IsPathConnected K) {k : V} (hk : k ∈ K) {x0 : V} {y : V} (y0 : y ≠ 0) (hy : y ∉ connectedComponentIn (Uc K) x0) : JoinedIn {y | y ≠ 0 ∧ y ∉ connectedComponentIn (Uc K) x0} y k := by
  have ck : ∀ w ∈ CK K, JoinedIn {y | y ≠ 0 ∧ y ∉ connectedComponentIn (Uc K) x0} w k := by
    rintro w ⟨c, hc, hw⟩
    have w0 : w ≠ 0 := fun h0 => h.K0 _ hw (by rw [h0, smul_zero])
    have hsub : CK K ⊆ {y | y ≠ 0 ∧ y ∉ connectedComponentIn (Uc K) x0} := by
      rintro v ⟨d, hd, hv⟩
      exact ⟨fun h0 => h.K0 _ hv (by rw [h0, smul_zero]), fun h1 => (connectedComponentIn_subset _ _ h1).2 ⟨d, hd, hv⟩⟩
    have p1 : IsPathConnected ({0}ᶜ : Set ℂ) := isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
    have p2 : IsPathConnected ((fun d : ℂ => d • w) '' {0}ᶜ) := p1.image (by fun_prop)
    have j1 := (p2.joinedIn w ⟨1, one_ne_zero, one_smul ℂ w⟩ (c • w) ⟨c, hc, rfl⟩).mono (V := CK K) (by rintro _ ⟨d, hd, rfl⟩; exact CK_c ⟨c, hc, hw⟩ hd)
    have j2 := (Kp.joinedIn (c • w) hw k hk).mono (V := CK K) fun v hv => ⟨1, one_ne_zero, by rw [one_smul]; exact hv⟩
    exact (j1.trans j2).mono hsub
  by_cases hc : y ∈ CK K
  · exact ck y hc
  · obtain ⟨w, hw, hs⟩ := exitp h ⟨k, hk⟩ (show y ∈ Uc K from ⟨y0, hc⟩)
    refine JoinedIn.trans (JoinedIn.of_segment_subset (hs.trans ?_)) (ck w hw)
    rintro v (rfl | hv)
    · exact (ck v hw).source_mem
    · exact ⟨(connectedComponentIn_subset _ _ hv).1, fun h1 => hy (by rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq hv]; exact mem_connectedComponentIn ⟨y0, hc⟩)⟩

variable {N : Type} [Group N] [Finite N] [DistribMulAction N V] [UA N V]

theorem two_log {A : Set V} (hA : IsPreconnected A) (hne : A.Nonempty) (n : N) (hn : ∀ x ∈ A, n • x ∈ A) {z z' : V} (h0 : wd L z z' ≠ 0) (z0 : z' ≠ 0) {a b : ℂ} (ha : n • z = a • z) (hb : n • z' = b • z') (hab : a ≠ b)
    (hz : ∀ x ∈ A, wd L z x ≠ 0) {f : V → ℂ} (cf : ContinuousOn f A) (hf : ∀ x ∈ A, wd L z' x = Complex.exp (f x) * wd L z x) : False := by
  have b0 : b ≠ 0 := fun h => z0 (by
    have h5 : n • z' = 0 := by rw [hb, h, zero_smul]
    exact (MulAction.injective n) (by change n • z' = n • (0 : V); rw [h5, smul_zero]))
  have := nolog hA hne n hn cf (μ := a / b) fun x hx => by
    have e1 := hf _ (hn x hx)
    rw [wd_s L h0 n ha hb, wd_s L (by rw [wd_sw]; exact neg_ne_zero.2 h0) n hb ha, hf x hx] at e1
    have h1 := hz x hx
    have : (a * Complex.exp (f x)) * wd L z x = (Complex.exp (f (n • x)) * b) * wd L z x := by linear_combination e1
    have := mul_right_cancel₀ h1 this
    field_simp; linear_combination -this
  exact hab ((div_eq_one_iff_eq b0).1 this)

/-- at least one of the two lines of `n` is in the face -/
theorem atleast (h : PC D K ρ η) (Kp : IsPathConnected K) {x0 : V} (hx0 : x0 ∈ Uc K) (n : N) (hn : ∀ x ∈ connectedComponentIn (Uc K) x0, n • x ∈ connectedComponentIn (Uc K) x0) {z z' : V} (h0 : wd L z z' ≠ 0) (z0 : z ≠ 0) (z0' : z' ≠ 0)
    {a b : ℂ} (ha : n • z = a • z) (hb : n • z' = b • z') (hab : a ≠ b) : z ∈ connectedComponentIn (Uc K) x0 ∨ z' ∈ connectedComponentIn (Uc K) x0 := by
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ := Kp.nonempty
  have j := ((joinK h Kp hk z0 hc.1).trans (joinK h Kp hk z0' hc.2).symm).mono (V := {y | ∀ x ∈ connectedComponentIn (Uc K) x0, wd L y x ≠ 0}) fun y hy => wd_out L hy.1 hy.2
  obtain ⟨f, cf, hf⟩ := hlog L j
  exact two_log L isPreconnected_connectedComponentIn ⟨x0, mem_connectedComponentIn hx0⟩ n hn h0 z0' ha hb hab (wd_out L z0 hc.1) cf hf

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

open scoped Pointwise

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ} (L : V ≃ₗ[ℂ] (Fin 2 → ℂ))

/-- two points of one face: the quotient of their forms has a logarithm on `K` -/
theorem samef (h : PC D K ρ η) (h2 : Module.finrank ℂ V = 2) (hF : AtMost D K) {x0 z z' : V} (hz : z ∈ connectedComponentIn (Uc K) x0) (hz' : z' ∈ connectedComponentIn (Uc K) x0) (hx0 : x0 ∈ Uc K) :
    ∃ H : V → ℂ, ContinuousOn H {0}ᶜ ∧ ∀ x ∈ K, ‖x‖ = 1 → wd L z' x * (wd L z x) ^ (-1 : ℤ) = Complex.exp (H x) := by
  classical
  have oU := Uc_open h
  let ι := {C : Set V // ∃ x ∈ Uc K, C = connectedComponentIn (Uc K) x}
  have pt : ∀ i : ι, ∃ x, x ∈ Uc K ∧ i.1 = connectedComponentIn (Uc K) x := fun i => i.2
  choose p p1 p2 using pt
  have pin : ∀ i, p i ∈ i.1 := fun i => by
    have := mem_connectedComponentIn (p1 i); rwa [← p2 i] at this
  have pinj : ∀ i j, p j ∈ i.1 → i = j := fun i j hj => Subtype.ext (by
    rw [p2 i] at hj; rw [p2 i, p2 j]; exact connectedComponentIn_eq hj)
  have bd : ∀ t : Finset ι, t.card ≤ D := fun t => by
    rw [← Finset.card_image_of_injective t (f := p) fun i j hij => pinj i j (by rw [← hij]; exact pin i)]
    refine hF _ (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact p1 i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      rw [← p2 i] at hxy; rw [pinj i j hxy]
  haveI : Finite ι := by
    by_contra hi
    haveI : Infinite ι := not_finite_iff_infinite.1 hi
    obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq ι (D + 1)
    have := bd t; omega
  letI : Fintype ι := Fintype.ofFinite ι
  have Co : ∀ i : ι, IsOpen i.1 := fun i => by rw [p2 i]; exact oU.connectedComponentIn
  have Cc : ∀ i : ι, ∀ c : ℂ, c ≠ 0 → ∀ x ∈ i.1, c • x ∈ i.1 := fun i c hc x hx => by rw [p2 i] at hx ⊢; exact comp_c hx hc
  have C0 : ∀ i : ι, ∀ x ∈ i.1, x ≠ 0 ∧ x ∉ CK K := fun i x hx => by rw [p2 i] at hx; exact connectedComponentIn_subset _ _ hx
  have Cd : ∀ (i j : ι) x, x ∈ i.1 → x ∈ j.1 → i = j := fun i j x hi hj => Subtype.ext (by
    rw [p2 i] at hi ⊢; rw [p2 j] at hj ⊢; rw [connectedComponentIn_eq hi, connectedComponentIn_eq hj])
  have cov : ∀ x : V, x ≠ 0 → x ∈ CK K ∨ ∃ i : ι, x ∈ i.1 := fun x hx => by
    by_cases h1 : x ∈ CK K
    · exact Or.inl h1
    · exact Or.inr ⟨⟨_, x, ⟨hx, h1⟩, rfl⟩, mem_connectedComponentIn ⟨hx, h1⟩⟩
  have η0 : η ≠ 0 := fun h0 => by have := h.nη; rw [h0, norm_zero] at this; exact zero_ne_one this
  have reg : ∀ i : ι, ∀ x ∈ i.1, x ≠ 0 ∧ ∀ τ, rr' ρ x τ ≠ 0 := fun i x hx => ⟨(C0 i x hx).1, fun τ h0 => by
    have hx0 := (C0 i x hx).1
    obtain ⟨y, hy, e1⟩ := h.ρ0 _ (smul_ne_zero (e_ne _) (nm_ne hx0)) h0
    refine (C0 i x hx).2 ⟨η⁻¹ * e τ * ((‖x‖⁻¹ : ℝ) : ℂ), mul_ne_zero (mul_ne_zero (inv_ne_zero η0) (e_ne _)) (Complex.ofReal_ne_zero.2 (inv_pos.2 (norm_pos_iff.2 hx0)).ne'), ?_⟩
    rw [mul_smul, ← nm_c, mul_smul, e1, inv_smul_smul₀ η0]; exact hy⟩
  have CKn : ∀ x ∈ CK K, x ≠ 0 := by
    rintro x ⟨c, hc, hx⟩ h0; exact h.K0 _ hx (by rw [h0, smul_zero])
  have Kk : ∀ x ∈ K, x ∈ CK K := fun x hx => ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩
  have wl : ∀ (i : ι) (w : V), w ∈ i.1 → ∀ x, x ≠ 0 → x ∉ i.1 → wd L w x ≠ 0 := fun i w hw x hx hxC h0 => by
    obtain ⟨c, rfl⟩ := wd_dep L hx h0
    have c0 : c ≠ 0 := fun hc => (C0 i _ hw).1 (by rw [hc, zero_smul])
    exact hxC (by have := Cc i c⁻¹ (inv_ne_zero c0) _ hw; rwa [inv_smul_smul₀ c0] at this)
  have pm : ∀ zz : ι → V, (∀ i, zz i ∈ i.1) → ∀ i, Ex K i.1 (1 + D * (-1 : ℤ)) (wd L (zz i)) := fun zz hzz => by
    have hl : ∀ i x, x ≠ 0 → x ∉ i.1 → wd L (zz i) x ≠ 0 := fun i => wl i _ (hzz i)
    have hlK : ∀ i, ∀ x ∈ K, wd L (zz i) x ≠ 0 := fun i x hx => hl i x (h.K0 x hx) fun h' => (C0 i x h').2 (Kk x hx)
    have Q : ∀ i : ι, ∃ q : ℤ, Ex K i.1 (1 + D * q) (wd L (zz i)) := fun i => by
      obtain ⟨q, hq⟩ := br_U h (hlK i) (show IsPreconnected i.1 by rw [p2 i]; exact isPreconnected_connectedComponentIn) (reg i)
      exact ⟨q, ex_of h (hlK i) fun x hx => ⟨(C0 i x hx).1, (hq x hx).1, (hq x hx).2⟩⟩
    choose q hq using Q
    obtain ⟨-, q1, -⟩ := count h2 h.D0 h.Kr h.K0 Co Cc C0 Cd cov (fun i => wd L (zz i)) hl q hq (exD h) (bd Finset.univ)
    intro i; rw [← q1 i]; exact hq i
  let i0 : ι := ⟨connectedComponentIn (Uc K) x0, x0, hx0, rfl⟩
  have up : ∀ w ∈ i0.1, Ex K i0.1 (1 + D * (-1 : ℤ)) (wd L w) := fun w hw => by
    have := pm (Function.update p i0 w) (fun i => by
      by_cases hi : i = i0
      · subst hi; rw [Function.update_self]; exact hw
      · rw [Function.update_of_ne hi]; exact pin i) i0
    rwa [Function.update_self] at this
  have lin : ∀ w ∈ i0.1, ∀ C : Set V, (∀ x ∈ C, x ≠ 0 ∧ x ∉ i0.1) → Ex K C 1 (wd L w) := fun w hw C hC => ex_lin fun x hx => by
    rcases hx with hx | hx
    · exact wl i0 w hw x (hC x hx).1 (hC x hx).2
    · exact wl i0 w hw x (CKn x hx) fun h' => (C0 i0 x h').2 hx
  obtain ⟨-, H, cH, hH⟩ := glue (J := 0) (u := fun x => wd L z' x * (wd L z x) ^ (-1 : ℤ)) h2 h.Kr h.K0 Co Cc C0 Cd cov (by
      have := (lin z' hz' ∅ fun x hx => absurd hx (notMem_empty x)).mul ((lin z hz ∅ fun x hx => absurd hx (notMem_empty x)).zpow (-1))
      simpa using this) fun i => by
      by_cases hi : i = i0
      · subst hi
        have := (up z' hz').mul ((up z hz).zpow (-1))
        rwa [show (1 + (D : ℤ) * (-1)) + (1 + D * (-1)) * (-1) = 0 by ring] at this
      · have hC : ∀ x ∈ i.1, x ≠ 0 ∧ x ∉ i0.1 := fun x hx => ⟨(C0 i x hx).1, fun h' => hi (Cd _ _ x hx h')⟩
        have := (lin z' hz' i.1 hC).mul ((lin z hz i.1 hC).zpow (-1))
        simpa using this
  exact ⟨H, cH, hH⟩

variable {N : Type} [Group N] [Finite N] [DistribMulAction N V] [UA N V]

/-- at most one of the two lines of `n` is in the face -/
theorem atmost (h : PC D K ρ η) (h2 : Module.finrank ℂ V = 2) (hF : AtMost D K) (Kn : ∀ (n : N), ∀ x ∈ K, n • x ∈ K) (Kne : K.Nonempty) {x0 z z' : V} (hx0 : x0 ∈ Uc K) (hz : z ∈ connectedComponentIn (Uc K) x0) (hz' : z' ∈ connectedComponentIn (Uc K) x0)
    (n : N) (h0 : wd L z z' ≠ 0) {a b : ℂ} (ha : n • z = a • z) (hb : n • z' = b • z') (hab : a ≠ b) : False := by
  obtain ⟨H, cH, hH⟩ := samef L h h2 hF hz hz' hx0
  have wK : ∀ w ∈ connectedComponentIn (Uc K) x0, ∀ x ∈ K, wd L w x ≠ 0 := fun w hw x hx h0 => by
    obtain ⟨c, rfl⟩ := wd_dep L (h.K0 x hx) h0
    have c0 : c ≠ 0 := fun hc => (connectedComponentIn_subset _ _ hw).1 (by rw [hc, zero_smul])
    exact (connectedComponentIn_subset _ _ hw).2 (CK_c ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩ c0)
  have cn : ContinuousOn (nm : V → V) K := (continuousOn_iff_continuous_domRestrict.2 (nm_cont (A := {x : V // x ≠ 0}) continuous_subtype_val fun z => z.2) : ContinuousOn nm {x : V | x ≠ 0}).mono fun x hx => h.K0 x hx
  refine two_log L h.Kpc Kne n (Kn n) h0 (connectedComponentIn_subset _ _ hz').1 ha hb hab (wK z hz) (f := fun x => H (nm x)) (cH.comp cn fun x hx => nm_ne (h.K0 x hx)) fun x hx => ?_
  have e1 := hH _ (K_nm h hx) (nm_norm (h.K0 x hx))
  have h1 := wK z hz x hx
  have r0 : ((‖x‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_pos.2 (norm_pos_iff.2 (h.K0 x hx))).ne'
  rw [← e1, nm_c, map_smul, map_smul, smul_eq_mul, smul_eq_mul, zpow_neg_one]
  revert r0
  generalize ((‖x‖⁻¹ : ℝ) : ℂ) = r
  intro r0
  field_simp

/-- an element of a finite group that is not a scalar has two lines with different numbers -/
theorem eig (n : N) (hn : ¬ ∃ a : ℂ, ∀ v : V, n • v = a • v) : ∃ (z z' : V) (a b : ℂ), z ≠ 0 ∧ z' ≠ 0 ∧ wd L z z' ≠ 0 ∧ n • z = a • z ∧ n • z' = b • z' ∧ a ≠ b := by
  have h2 : Module.finrank ℂ V = 2 := by rw [L.finrank_eq]; simp
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [h2]; norm_num)
  let f : V →ₗ[ℂ] V := { toFun := fun x => n • x, map_add' := fun x y => smul_add n x y, map_smul' := fun c x => UA.comm n c x }
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f
  obtain ⟨z, hz⟩ := ha.exists_hasEigenvector
  have z0 : z ≠ 0 := hz.2
  have hz1 : n • z = a • z := hz.apply_eq_smul
  obtain ⟨y, Lz, hLz, l1, l2, l3, l4⟩ := coords h2 z0
  let c : ℂ := Lz (n • y) 0
  let b : ℂ := Lz (n • y) 1
  have hy : n • y = c • z + b • y := hLz (n • y)
  have wzy : ∀ t : ℂ, wd L z (y + t • z) ≠ 0 := fun t h0 => by
    have y0 : y + t • z ≠ 0 := fun h => by have := congrFun (congrArg Lz h) 1; simp [l2, l4] at this
    obtain ⟨d, hd⟩ := wd_dep L y0 h0
    have h1 := congrFun (congrArg Lz hd) 1
    have h3 := congrFun (congrArg Lz hd) 0
    simp [l1, l2, l3, l4] at h1 h3
    rw [← h1, zero_mul] at h3; exact one_ne_zero h3
  have hab : a ≠ b := fun hab => by
    have pk : ∀ k : ℕ, n ^ k • y = (k * a ^ (k - 1) * c) • z + a ^ k • y := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, ih, smul_add, UA.comm, UA.comm, hz1, hy, ← hab, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        congr 2
        · rcases k with _ | k
          · simp
          · simp only [Nat.add_sub_cancel]; push_cast; ring
    have p1 := pk (orderOf n)
    rw [pow_orderOf_eq_one, one_smul] at p1
    have q1 := congrFun (congrArg Lz p1) 1
    have q0 := congrFun (congrArg Lz p1) 0
    simp [l1, l2, l3, l4] at q0 q1
    have o0 : orderOf n ≠ 0 := (orderOf_pos n).ne'
    have a0 : a ≠ 0 := fun h => by rw [h, zero_pow o0] at q1; exact zero_ne_one q1.symm
    have c0 : c = 0 := by
      rcases q0 with (q | q) | q
      · exact absurd (orderOf_eq_zero_iff.2 q) o0
      · exact absurd q.1 a0
      · exact q
    exact hn ⟨a, fun v => by rw [hLz v, smul_add, UA.comm, UA.comm, hz1, hy, c0, zero_smul, zero_add, ← hab, smul_add, smul_comm a, smul_comm a]⟩
  have d0 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  refine ⟨z, y + (c / (b - a)) • z, a, b, z0, fun h => ?_, wzy _, hz1, ?_, hab⟩
  · have := congrFun (congrArg Lz h) 1; simp [l2, l4] at this
  · rw [smul_add, UA.comm, hz1, hy, smul_add, smul_smul, smul_smul, add_comm (c • z), add_assoc, ← add_smul]; congr 2; field_simp; ring

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

open scoped Pointwise

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ}

variable {N : Type} [Group N] [Finite N] [DistribMulAction N V] [UA N V]

/-- the line of `z`, without 0 -/
def ray (z : V) : Set V := {y | ∃ c : ℂ, c ≠ 0 ∧ y = c • z}

theorem ray_self (z : V) : z ∈ ray z := ⟨1, one_ne_zero, (one_smul ℂ z).symm⟩

theorem ray_eq {z w : V} {c : ℂ} (hc : c ≠ 0) (h : z = c • w) : ray z = ray w := by
  ext y; constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨d * c, mul_ne_zero hd hc, by rw [h, smul_smul]⟩
  · rintro ⟨d, hd, rfl⟩; exact ⟨d * c⁻¹, mul_ne_zero hd (inv_ne_zero hc), by rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

theorem ray_n (n : N) (z : V) : n • ray z = ray (n • z) := by
  ext y; constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨d, hd, UA.comm n d z⟩
  · rintro ⟨d, hd, rfl⟩; exact ⟨d • z, ⟨d, hd, rfl⟩, UA.comm n d z⟩

/-- **THE STABILISER OF A FACE KEEPS A LINE IN THE FACE** -/
theorem lineFix (h : PC D K ρ η) (h2 : Module.finrank ℂ V = 2) (hF : AtMost D K) (Kn : ∀ (n : N), ∀ x ∈ K, n • x ∈ K) (Kp : IsPathConnected K) : LineFix N K := by
  classical
  intro x0 hx0
  let L : V ≃ₗ[ℂ] (Fin 2 → ℂ) := (Module.finBasisOfFinrankEq ℂ V h2).equivFun
  have Kne := Kp.nonempty
  have cn : ∀ n : N, Continuous fun x : V => n • x := fun n => LinearMap.continuous_of_finiteDimensional ({ toFun := fun x => n • x, map_add' := fun x y => smul_add n x y, map_smul' := fun c x => UA.comm n c x } : V →ₗ[ℂ] V)
  have nCK : ∀ (n : N) x, x ∈ CK K → n • x ∈ CK K := by
    rintro n x ⟨c, hc, hx⟩; exact ⟨c, hc, by rw [← UA.comm]; exact Kn n _ hx⟩
  have nU : ∀ (n : N) x, x ∈ Uc K → n • x ∈ Uc K := fun n x hx => ⟨fun h0 => hx.1 (by have := congrArg (n⁻¹ • ·) h0; simpa using this), fun h1 => hx.2 (by have := nCK n⁻¹ _ h1; rwa [inv_smul_smul] at this)⟩
  have CU : ∀ x ∈ connectedComponentIn (Uc K) x0, x ∈ Uc K := fun x hx => connectedComponentIn_subset _ _ hx
  have keep : ∀ (n : N) (z : V), z ∈ connectedComponentIn (Uc K) x0 → n • z ∈ connectedComponentIn (Uc K) x0 → ∀ x ∈ connectedComponentIn (Uc K) x0, n • x ∈ connectedComponentIn (Uc K) x0 := fun n z hz hnz x hx => by
    have h1 := (isPreconnected_connectedComponentIn (x := x0) (F := Uc K)).image (fun y => n • y) (cn n).continuousOn
    have h3 := h1.subset_connectedComponentIn (F := Uc K) ⟨z, hz, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact nU n y (CU y hy))
    rw [connectedComponentIn_eq hnz]; exact h3 ⟨x, hx, rfl⟩
  let S : Subgroup N :=
    { carrier := {n | ∀ x ∈ connectedComponentIn (Uc K) x0, n • x ∈ connectedComponentIn (Uc K) x0}
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_smul]; exact ha _ (hb x hx)
      one_mem' := fun x hx => by rw [one_smul]; exact hx
      inv_mem' := fun {n} hn x hx => by
        have e1 : n⁻¹ = n ^ (orderOf n - 1) := by
          rw [eq_comm, eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel (orderOf_pos n), pow_orderOf_eq_one]
        have e2 : ∀ k : ℕ, n ^ k • x ∈ connectedComponentIn (Uc K) x0 := fun k => by
          induction k with
          | zero => rw [pow_zero, one_smul]; exact hx
          | succ k ih => rw [pow_succ', mul_smul]; exact hn _ ih
        rw [e1]; exact e2 _ }
  have Sc : ∀ (s : S), ∀ x ∈ connectedComponentIn (Uc K) x0, (s : N) • x ∈ connectedComponentIn (Uc K) x0 := fun s => s.2
  obtain ⟨v0, hv0⟩ : ∃ v : V, v ≠ 0 := ⟨x0, hx0.1⟩
  have nz : ∀ (n : N) (v : V), v ≠ 0 → n • v ≠ 0 := fun n v hv h0 => hv ((MulAction.injective n) (by change n • v = n • (0 : V); rw [h0, smul_zero]))
  let Z : Subgroup S :=
    { carrier := {s | ∃ a : ℂ, ∀ v : V, (s : N) • v = a • v}
      mul_mem' := by rintro s t ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a * b, fun v => by rw [Subgroup.coe_mul, mul_smul, hb, ha, smul_smul]⟩
      one_mem' := ⟨1, fun v => by rw [Subgroup.coe_one, one_smul, one_smul]⟩
      inv_mem' := by
        rintro s ⟨a, ha⟩
        have a0 : a ≠ 0 := fun h0 => nz s v0 hv0 (by rw [ha, h0, zero_smul])
        exact ⟨a⁻¹, fun v => by rw [Subgroup.coe_inv, inv_smul_eq_iff, ha, smul_inv_smul₀ a0]⟩ }
  have same : ∀ (s : S), s ∉ Z → ∀ z ∈ connectedComponentIn (Uc K) x0, ∀ w ∈ connectedComponentIn (Uc K) x0, ∀ c d : ℂ, (s : N) • z = c • z → (s : N) • w = d • w → ray z = ray w := fun s hs z hz w hw c d hc hd => by
    by_cases h0 : wd L z w = 0
    · obtain ⟨e, he⟩ := wd_dep L (CU w hw).1 h0
      exact ray_eq (fun h1 => (CU z hz).1 (by rw [he, h1, zero_smul])) he
    · by_cases hcd : c = d
      · exact absurd ⟨c, fun v => by
          have h1 := congrArg (fun y => (s : N) • y) (cramer L z w v)
          simp only [smul_add] at h1
          rw [UA.comm, UA.comm, UA.comm, hc, hd, ← hcd, smul_comm _ c, smul_comm _ c, ← smul_add, ← cramer L z w v, smul_comm c] at h1
          exact smul_right_injective V h0 h1⟩ hs
      · exact (atmost L h h2 hF Kn Kne hx0 hz hw (s : N) h0 hc hd hcd).elim
  by_cases hall : ∀ s : S, s ∈ Z
  · refine ⟨x0, mem_connectedComponentIn hx0, fun n hn => ?_⟩
    obtain ⟨a, ha⟩ := hall ⟨n, keep n x0 (mem_connectedComponentIn hx0) hn⟩
    exact ⟨a, fun h0 => nz n x0 hx0.1 (by have := ha x0; rw [h0, zero_smul] at this; exact this), ha x0⟩
  push Not at hall
  obtain ⟨s1, hs1⟩ := hall
  let Y : Set (Set V) := {P | ∃ z ∈ connectedComponentIn (Uc K) x0, P = ray z ∧ ∃ s : S, s ∉ Z ∧ ∃ c : ℂ, (s : N) • z = c • z}
  have ex1 : ∀ s : S, s ∉ Z → ∃ z ∈ connectedComponentIn (Uc K) x0, ∃ c : ℂ, (s : N) • z = c • z := fun s hs => by
    obtain ⟨z, z', a, b, z0, z0', h0, ha, hb, hab⟩ := eig L (s : N) hs
    rcases atleast L h Kp hx0 (s : N) (Sc s) h0 z0 z0' ha hb hab with h1 | h1
    · exact ⟨z, h1, a, ha⟩
    · exact ⟨z', h1, b, hb⟩
  have cz : ∀ s t : S, t ∉ Z → s * t * s⁻¹ ∉ Z := by
    rintro s t ht ⟨a, ha⟩
    refine ht ⟨a, fun v => ?_⟩
    have := ha ((s : N) • v)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul, mul_smul, ← UA.comm] at this
    exact (MulAction.injective (s : N)) this
  have stab : ∀ (s : S) (P : Set V), P ∈ Y → (s : N) • P ∈ Y := by
    rintro s _ ⟨z, hz, rfl, t, ht, c, hc⟩
    refine ⟨(s : N) • z, Sc s z hz, ray_n _ _, s * t * s⁻¹, cz s t ht, c, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul, mul_smul, hc, UA.comm]
  letI : MulAction S Y :=
    { smul := fun s y => ⟨(s : N) • y.1, stab s y.1 y.2⟩
      one_smul := fun y => Subtype.ext (one_smul N y.1)
      mul_smul := fun s t y => Subtype.ext (mul_smul (s : N) (t : N) y.1) }
  have sv : ∀ (s : S) (y : Y), (s • y).1 = (s : N) • y.1 := fun _ _ => rfl
  have fx : ∀ (s : S) (z : V), (s : N) • ray z = ray z → ∃ c : ℂ, c ≠ 0 ∧ (s : N) • z = c • z := fun s z hs => by
    rw [ray_n] at hs
    have : (s : N) • z ∈ ray z := by rw [← hs]; exact ray_self _
    exact this
  have fx' : ∀ (s : S) (z : V) (c : ℂ), z ≠ 0 → (s : N) • z = c • z → (s : N) • ray z = ray z := fun s z c z0 hc => by
    rw [ray_n]; exact ray_eq (fun h0 => nz s z z0 (by rw [hc, h0, zero_smul])) hc
  have hu : ∀ s : S, s ∉ Z → ∃ y : Y, s • y = y ∧ ∀ y' : Y, s • y' = y' → y' = y := fun s hs => by
    obtain ⟨z, hz, c, hc⟩ := ex1 s hs
    refine ⟨⟨ray z, z, hz, rfl, s, hs, c, hc⟩, Subtype.ext (fx' s z c (CU z hz).1 hc), ?_⟩
    rintro ⟨_, w, hw, rfl, hw'⟩ he
    obtain ⟨d, -, hd⟩ := fx s w (congrArg Subtype.val he)
    exact Subtype.ext (same s hs w hw z hz d c hd hc)
  have hy : ∀ y : Y, ∃ s : S, s ∉ Z ∧ s • y = y := by
    rintro ⟨_, z, hz, rfl, s, hs, c, hc⟩
    exact ⟨s, hs, Subtype.ext (fx' s z c (CU z hz).1 hc)⟩
  haveI : Nonempty Y := by obtain ⟨y, -⟩ := hu s1 hs1; exact ⟨y⟩
  haveI : Finite Y := by
    choose g g1 g2 using hy
    refine Finite.of_injective g fun y y' hyy => ?_
    obtain ⟨w, -, hw⟩ := hu (g y) (g1 y)
    rw [hw y (g2 y), hw y' (by rw [hyy]; exact g2 y')]
  obtain ⟨⟨_, z, hz, rfl, h9⟩, hfix⟩ := burn Z (by
    rintro s ⟨a, ha⟩ ⟨_, z, hz, rfl, h'⟩
    exact Subtype.ext (fx' s z a (CU z hz).1 (ha z))) hu hy
  refine ⟨z, hz, fun n hn => ?_⟩
  exact fx ⟨n, keep n z hz hn⟩ z (congrArg Subtype.val (hfix ⟨n, keep n z hz hn⟩))

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open Topology Filter Set N3RATL

section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {D : ℕ} {K : Set V} {ρ : V → V} {η : ℂ}

/-- **the rank bound**: of `D` functions on `K/μ_D` without zero, a nontrivial product of powers has a logarithm on `K/μ_D` (the rank of `H¹(K/μ_D; ℤ)` is at most `D - 1`) -/
def RankLt (D : ℕ) (K : Set V) : Prop := ∀ u : Fin D → V → ℂ, (∀ i, ContinuousOn (u i) K) → (∀ i, ∀ x ∈ K, u i x ≠ 0) → (∀ i, ∀ c : ℂ, c ^ D = 1 → ∀ x ∈ K, u i (c • x) = u i x) →
  ∃ n : Fin D → ℤ, n ≠ 0 ∧ ∃ H : V → ℂ, ContinuousOn H K ∧ (∀ c : ℂ, c ^ D = 1 → ∀ x ∈ K, H (c • x) = H x) ∧ ∀ x ∈ K, ∏ i, u i x ^ n i = Complex.exp (H x)

theorem Ex.congr {C : Set V} {J : ℤ} {u u' : V → ℂ} (a : Ex K C J u) (h : ∀ x ∈ K, u x = u' x) : Ex K C J u' := by
  obtain ⟨s, a1, a2, a3, a4⟩ := a; exact ⟨s, a1, a2, a3, fun x hx hn => by rw [a4 x hx hn, h x hx]⟩

/-- **at most `D` faces, from the rank bound** -/
theorem atMost_of_rank (h : PC D K ρ η) (h2 : Module.finrank ℂ V = 2) (hR : RankLt D K) : AtMost D K := by
  classical
  intro s hs hd
  by_contra hc
  push Not at hc
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show D + 1 ≤ s.card from hc)
  let L : V ≃ₗ[ℂ] (Fin 2 → ℂ) := (Module.finBasisOfFinrankEq ℂ V h2).equivFun
  let q := (t.equivFinOfCardEq ht).symm
  let p : Fin (D + 1) → V := fun i => (q i).1
  have pU : ∀ i, p i ∈ Uc K := fun i => hs _ (hts (q i).2)
  have pj : ∀ i j, p j ∈ connectedComponentIn (Uc K) (p i) → i = j := fun i j hij => q.injective (Subtype.ext (hd _ (hts (q i).2) _ (hts (q j).2) hij))
  let C : Fin (D + 1) → Set V := fun i => connectedComponentIn (Uc K) (p i)
  have CU : ∀ i, ∀ x ∈ C i, x ∈ Uc K := fun i x hx => connectedComponentIn_subset _ _ hx
  have Cd : ∀ i j x, x ∈ C i → x ∈ C j → i = j := fun i j x hi hj => pj i j (by
    rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hj]; exact mem_connectedComponentIn (pU j))
  have CKn : ∀ x ∈ CK K, x ≠ 0 := by
    rintro x ⟨c, hc, hx⟩ h0; exact h.K0 _ hx (by rw [h0, smul_zero])
  have Kk : ∀ x ∈ K, x ∈ CK K := fun x hx => ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩
  let l : Fin (D + 1) → V →ₗ[ℂ] ℂ := fun i => wd L (p i)
  have hl : ∀ i x, x ≠ 0 → x ∉ C i → l i x ≠ 0 := fun i x hx hxC h0 => by
    obtain ⟨c, hc⟩ := wd_dep L hx h0
    have c0 : c ≠ 0 := fun h => (pU i).1 (by rw [hc, h, zero_smul])
    exact hxC (by have := comp_c (mem_connectedComponentIn (pU i)) (inv_ne_zero c0); rw [show p i = c • x from hc, inv_smul_smul₀ c0, ← hc] at this; exact this)
  have hlK : ∀ i, ∀ x ∈ K, l i x ≠ 0 := fun i x hx => hl i x (h.K0 x hx) fun h' => (CU i x h').2 (Kk x hx)
  have cl : ∀ i, Continuous (l i) := fun i => LinearMap.continuous_of_finiteDimensional _
  let u : Fin D → V → ℂ := fun i x => l i.succ x * (l 0 x) ^ (-1 : ℤ)
  obtain ⟨n, n0, H, cH, Hm, hH⟩ := hR u (fun i => (cl _).continuousOn.mul ((cl 0).continuousOn.zpow₀ _ fun x hx => Or.inl (hlK 0 x hx))) (fun i x hx => mul_ne_zero (hlK _ x hx) (zpow_ne_zero _ (hlK 0 x hx))) fun i c hc x hx => by
    have c0 : c ≠ 0 := fun h0 => by rw [h0, zero_pow h.D0] at hc; exact zero_ne_one hc
    simp only [u, map_smul, smul_eq_mul, zpow_neg_one, mul_inv]
    field_simp
  obtain ⟨j, hj⟩ := Function.ne_iff.1 n0
  obtain ⟨H', cH', H0', HK'⟩ := ext0 h cH fun x hx c hc hcx => Hm c (h.circ x hx c hc hcx) x hx
  have lin : ∀ i, i ≠ j.succ → Ex K (C j.succ) 1 (l i) := fun i hi => ex_lin fun x hx => by
    rcases hx with hx | hx
    · exact hl i x (CU _ x hx).1 fun h' => hi (Cd _ _ x h' hx)
    · exact hl i x (CKn x hx) fun h' => (CU i x h').2 hx
  have CC : ∀ x ∈ C j.succ ∪ CK K, x ≠ 0 := fun x hx => hx.elim (fun h' => (CU _ x h').1) (CKn x)
  have w : Ex K (C j.succ) 0 fun x => ∏ i, u i x ^ n i := by
    refine ⟨fun x => Complex.exp (H' x), Complex.continuous_exp.comp_continuousOn (cH'.mono fun x hx => CC x hx), fun x _ => Complex.exp_ne_zero _, fun c hc x hx => by simp only; rw [H0' c hc x (CC x hx), zpow_zero, one_mul], fun x hx hn => ?_⟩
    simp only
    rw [HK' x hx hn, ← hH x hx]
  have rest : Ex K (C j.succ) 0 fun x => ∏ i ∈ Finset.univ.erase j, u i x ^ n i := by
    have := Ex.prod (K := K) (C := C j.succ) (Finset.univ.erase j) (J := fun _ => 0) (u := fun i x => u i x ^ n i) fun i hi => by
      have := ((lin i.succ fun h' => Finset.ne_of_mem_erase hi (Fin.succ_injective _ h')).mul ((lin 0 (Fin.succ_ne_zero j).symm).zpow (-1))).zpow (n i)
      have e : (1 + 1 * (-1 : ℤ)) * n i = 0 := by ring
      rw [e] at this; exact this
    simpa using this
  have fin : Ex K (C j.succ) (n j) fun x => l j.succ x ^ n j := by
    have h1 := (w.mul (rest.zpow (-1))).mul ((lin 0 (Fin.succ_ne_zero j).symm).zpow (n j))
    have h3 := h1.congr (u' := fun x => l j.succ x ^ n j) fun x hx => by
      have r0 : ∏ i ∈ Finset.univ.erase j, u i x ^ n i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (mul_ne_zero (hlK _ x hx) (zpow_ne_zero _ (hlK 0 x hx)))
      have a0 := hlK 0 x hx
      rw [← Finset.mul_prod_erase Finset.univ (fun i => u i x ^ n i) (Finset.mem_univ j), zpow_neg_one, mul_inv_cancel_right₀ r0, ← mul_zpow]
      congr 1
      change l j.succ x * (l 0 x) ^ (-1 : ℤ) * l 0 x = _
      rw [zpow_neg_one, inv_mul_cancel_right₀ a0]
    simpa using h3
  refine hj (star0 h2 h.Kr h.K0 (Uc_open h).connectedComponentIn (fun c hc x hx => comp_c hx hc) (fun x hx => CU _ x hx) ?_ (hl j.succ) fin)
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨x0, hx⟩
  have xU : x ∈ Uc K := ⟨x0, fun h' => hx (Or.inr h')⟩
  refine ⟨connectedComponentIn (Uc K) x, fun y hy => ⟨(connectedComponentIn_subset _ _ hy).1, ?_⟩, (Uc_open h).connectedComponentIn, mem_connectedComponentIn xU⟩
  rintro (h' | h')
  · exact hx (Or.inl (by change x ∈ connectedComponentIn (Uc K) (p j.succ); rw [connectedComponentIn_eq h', ← connectedComponentIn_eq hy]; exact mem_connectedComponentIn xU))
  · exact (connectedComponentIn_subset _ _ hy).2 h'

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Filter Fr1M

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hst hm2 hH in
/-- the retraction is 0 on the second copy of the cone -/
theorem rr_eta {y : B → ℂ} (hy : y ∈ SETCMP.KC cs χ st m Φ') : MILROT.rr χ st m Φ' (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • y) = 0 := by
  classical
  obtain ⟨-, A, hA, lam, hl, he⟩ := (mem_KC χ hH _).1 hy
  have e0 : (kap cs).symm (Ps Φ' y) = ∑ a ∈ A, lam a • VIII11M.rv χ m false a := (tv cs).injective he
  have e1 : (kap cs).symm (Ps Φ' (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • y)) = ∑ a ∈ A, (0 : ℝ) • VIII11M.rv χ m false a + ∑ a ∈ A, lam a • VIII11M.rv χ m true a := by
    rw [Ps_eta χ hH, LinearEquiv.symm_apply_eq, show Ps Φ' y = kap cs ((kap cs).symm (Ps Φ' y)) from (LinearEquiv.apply_symm_apply _ _).symm, ← kap_ze, e0, map_sum]
    congr 1
    simp only [zero_smul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ze_1 χ (fcs_vtx χ hA ha)]
  unfold MILROT.rr
  rw [e1, rt_sum hM χ hm2 hst ((MP hM χ hm2 hst).self ((mem_Fs hM χ (by omega) hst).2 hA)) (fun _ => 0) lam (fun _ _ => le_rfl) fun a _ => hl a]
  simp only [zero_smul, Finset.sum_const_zero, map_zero]
  rw [Homeomorph.symm_apply_eq, Ps_zero χ hH]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

variable {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : IsVC (χ := χ) (m := m) L) (H : Subgroup (GD χ m))

/-- the points of the period cone, without 0, in the fixed space of `H` -/
def Kp (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E) (H : Subgroup (GD χ m)) : Set (EH E H) := {x | co cs L x.1 ∈ SETCMP.KC cs χ st m Φ'}

variable (A : GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : IsFull A) [GInv (GD χ m) (KA A)]

include hA hL hM hm2 hst hH in
theorem pc_inst (h2 : 2 ≤ dm E H) : (Kp cs χ st m Φ' L H).Nonempty ∧ IsPathConnected (Kp cs χ st m Φ' L H) ∧ (∀ (q : Nq H), ∀ x ∈ Kp cs χ st m Φ' L H, q • x ∈ Kp cs χ st m Φ' L H) ∧
    ∃ ρ : EH E H → EH E H, PC (m * χ.order + 2) (Kp cs χ st m Φ' L H) ρ (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) := by
  have hDz : m * χ.order + 2 ≠ 0 := by omega
  let D := m * χ.order + 2
  let K := KH hL hM hm2 hst hH H
  have EX := X_KH hL hM hm2 hst hH H A hA
  have R := cpf_recD hL A hA hM hm2
  have co0 : ∀ {x : E}, x ≠ 0 → co cs L x ≠ 0 := fun hx h => hx ((map_eq_zero_iff _ (co cs L).injective).1 h)
  have hpc : PathConnectedSpace K := by
    have w := R.wed H (by omega)
    obtain ⟨w⟩ := w
    obtain ⟨u⟩ := GEq.he EX
    exact preconn_of_wedge (by omega) ⟨u.symm.trans w⟩
  have hηD : Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) ^ D = -1 := by
    change _ ^ (m * χ.order + 2) = _
    rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1
    have : ((m : ℂ) * (χ.order : ℕ) + 2) ≠ 0 := by exact_mod_cast hDz
    push_cast; field_simp
  have ρm0 : ∀ x : EH E H, rE cs χ st m Φ' L x.1 ∈ EH E H := fun x g hg => by
    rw [← rE_G hL hM hm2 hst hH, x.2 g hg]
  have KN : ∀ (q : Nq H), ∀ x ∈ Kp cs χ st m Φ' L H, q • x ∈ Kp cs χ st m Φ' L H := fun q x hx => K.smul_mem q hx
  have mu : ∀ u : ℂ, u ^ D = 1 → ∃ q : Nq H, ∀ x : EH E H, q • x = u • x := fun u hu => by
    obtain ⟨z, h1, h3⟩ := mu_ex hL hu
    exact ⟨QuotientGroup.mk ⟨z, by rw [Subgroup.mem_normalizer_iff]; intro h; rw [h3, mul_inv_cancel_right]⟩, fun x => Subtype.ext (h1 x.1)⟩
  have ρG : ∀ (q : Nq H) (x : EH E H), (⟨rE cs χ st m Φ' L (q • x).1, ρm0 _⟩ : EH E H) = q • (⟨rE cs χ st m Φ' L x.1, ρm0 x⟩ : EH E H) := fun q x => by
    induction q using QuotientGroup.induction_on with
    | _ n => exact Subtype.ext (rE_G hL hM hm2 hst hH n.1 x.1)
  have ne : (Kp cs χ st m Φ' L H).Nonempty := by obtain ⟨k⟩ := hpc.nonempty; exact ⟨k.1, k.2⟩
  refine ⟨ne, isPathConnected_iff_pathConnectedSpace.2 hpc, KN, fun x => ⟨rE cs χ st m Φ' L x.1, ρm0 x⟩, ?_⟩
  refine { D0 := hDz, K0 := ?_, Kcl := ?_, Kr := ?_, Kpc := ?_, Kmu := ?_, circ := ?_, ρc := ?_, ρmu := ?_, ρid := ?_, ρm := ?_, ρ0 := ?_, ρη := ?_, hη := hηD, nη := Complex.norm_exp_ofReal_mul_I _ }
  · intro z hz h
    have h1 := ((mem_KC χ hH _).1 (show co cs L z.1 ∈ SETCMP.KC cs χ st m Φ' from hz)).1
    exact h1 (by rw [h]; exact map_zero _)
  · have e : insert 0 (Kp cs χ st m Φ' L H) = (fun x : EH E H => co cs L x.1) ⁻¹' insert 0 (SETCMP.KC cs χ st m Φ') := by
      ext x; constructor
      · rintro (rfl | h)
        · exact Or.inl (map_zero _)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Subtype.ext ((map_eq_zero_iff _ (co cs L).injective).1 h))
        · exact Or.inr h
    rw [e]; exact (KC_closed hM χ hm2 hst hH).preimage ((co_c L).comp continuous_subtype_val)
  · intro r hr z hz
    have e1 : co cs L ((r : ℂ) • z.1) = (r : ℂ) • co cs L z.1 := by rw [Complex.coe_smul, map_smul, ← Complex.coe_smul]
    change co cs L ((r : ℂ) • z.1) ∈ SETCMP.KC cs χ st m Φ'
    rw [e1]; exact KC_real hM χ hm2 hst hH hr hz
  · have h1 : IsPreconnected (range (Subtype.val : K → EH E H)) := isPreconnected_range continuous_subtype_val
    have h3 : range (Subtype.val : K → EH E H) = Kp cs χ st m Φ' L H := Subtype.range_coe
    rwa [h3] at h1
  · intro u hu x hx
    obtain ⟨q, hq⟩ := mu u hu
    rw [← hq]; exact KN q x hx
  · intro z hz u hu h
    have h1 : u • co cs L z.1 ∈ SETCMP.KC cs χ st m Φ' := by rw [← co_unit L hu]; exact h
    exact circ hM χ hm2 hst hH hz hu h1
  · exact ((rE_c hM hm2 hst).comp continuous_subtype_val).subtype_mk _
  · intro u hu x
    obtain ⟨q, hq⟩ := mu u hu
    rw [← hq, ← hq]; exact ρG q x
  · intro z hz
    exact Subtype.ext ((co cs L).injective (by rw [co_rE]; exact rr_id hM χ hm2 hst hH hz))
  · intro z hz
    change co cs L (rE cs χ st m Φ' L z.1) ∈ SETCMP.KC cs χ st m Φ'
    rw [co_rE]; refine rr_mem hM χ hm2 hst hH ?_
    rw [← co_rE]; exact co0 fun h => hz (Subtype.ext h)
  · intro z hz h
    have h1 : MILROT.rr χ st m Φ' (co cs L z.1) = 0 := by rw [← co_rE]; exact (congrArg (co cs L) (congrArg Subtype.val h)).trans (map_zero _)
    obtain ⟨y, hy, e⟩ := rr_zero hM χ hm2 hst hH (co0 fun h => hz (Subtype.ext h)) h1
    have n0 : Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have e1 : z.1 = Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • (co cs L).symm y := (co cs L).injective (by
      rw [co_exp, LinearEquiv.apply_symm_apply]; exact e)
    refine ⟨(Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I))⁻¹ • z, ?_, (smul_inv_smul₀ n0 z).symm⟩
    change co cs L ((Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I))⁻¹ • z.1) ∈ SETCMP.KC cs χ st m Φ'
    rw [e1, inv_smul_smul₀ n0, LinearEquiv.apply_symm_apply]; exact hy
  · intro y hy
    refine Subtype.ext ((co cs L).injective ?_)
    change co cs L (rE cs χ st m Φ' L (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • y.1)) = co cs L 0
    rw [co_rE, co_exp, map_zero]; exact rr_eta hM hm2 hst hH hy

end

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pl

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Filter Fr1M

/-- **PLANEFACES**: at each fixed plane `E^H` the complement of the complex cone `ℂ^* K` over the period cone, without 0, has at most `D = mh + 2` components. For each period map `Φ'` with the clauses of the period theorem. -/
def PLANEFACES : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → Odd m →
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ H : Subgroup (GD χ m), Cl H → ds H = 2 →
      ∀ (st : B → B) (Φ' : VC cs ≃ₜ VC cs), (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → EXTENDM.IsHolForm cs χ st m Φ' →
        AtMost (m * χ.order + 2) (Kp cs χ st m Φ' L H)

/-- **PLANEANG from the bound on the number of faces** -/
theorem planeang_of_faces (h1 : PLANEFACES) : PLANEANG := by
  intro B W _ _ _ _ M cs hI χ m hm ho E _ _ _ _ _ L hL f _ hf nd H hcl hd
  letI : Quiver.{0} B := ⟨fun _ _ => Empty⟩
  haveI : (i j : B) → Fintype (i ⟶ j) := fun _ _ => (inferInstance : Fintype Empty)
  obtain ⟨st, hst⟩ := ENDN.st_ex (cs := cs) hI χ
  obtain ⟨Φ', hH, -⟩ := SETCMP.setcmp.{0} cs hI χ m ho hm st hst
  obtain ⟨A, hA⟩ := exists_act cs χ m hI (show 1 ≤ m by omega)
  haveI : GInv (GD χ m) (KA A) := ginv A hA hI (by omega)
  have hdm : dm E H = 2 := (dm_eq hL H).trans hd
  obtain ⟨ne, Kpc, KN, ρ, hP⟩ := pc_inst hI hm hst hH hL H A hA hdm.ge
  obtain ⟨g, th, ig, hg, cth, hth⟩ := form2 hP hdm KN ne (h1 B W M cs hI χ m hm ho E L hL H hcl hd st Φ' hst hH) (lineFix hP hdm (h1 B W M cs hI χ m hm ho E L hL H hcl hd st Φ' hst hH) KN Kpc)
  exact ⟨st, Φ', hst, hH, g, ig, th, hg, cth, hth⟩

theorem oddplanes_of_faces (h1 : PLANEFACES) : Fr1G3.ODDPLANES := Fr1M.oddplanes_of (planeang_of_faces h1)

/-- **PLANERANK** (proved below: `Fr1Pr.planerank`): for each period map `Φ'` with the clauses of the period theorem and each fixed plane `E^H`, `K` = the period cone in `E^H` without 0, `D = mh + 2`: of `D` continuous functions without zero on `K`, constant on the orbits of
`μ_D`, a nontrivial product of integer powers has a continuous logarithm that is constant on the orbits of `μ_D`; that is, the rank of `H¹(K/μ_D; ℤ)` is at most `D - 1` (this last reading is not a Lean sentence). -/
def PLANERANK : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → Odd m →
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ H : Subgroup (GD χ m), Cl H → ds H = 2 →
      ∀ (st : B → B) (Φ' : VC cs ≃ₜ VC cs), (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → EXTENDM.IsHolForm cs χ st m Φ' →
        RankLt (m * χ.order + 2) (Kp cs χ st m Φ' L H)

/-- at most `D` faces, from the rank bound -/
theorem faces_of_rank (h1 : PLANERANK) : PLANEFACES := by
  intro B W _ _ _ _ M cs hI χ m hm ho E _ _ _ _ _ L hL H hcl hd st Φ' hst hH
  obtain ⟨A, hA⟩ := exists_act cs χ m hI (show 1 ≤ m by omega)
  haveI : GInv (GD χ m) (KA A) := ginv A hA hI (by omega)
  have hdm : dm E H = 2 := (dm_eq hL H).trans hd
  obtain ⟨-, -, -, ρ, hP⟩ := pc_inst hI hm hst hH hL H A hA hdm.ge
  exact atMost_of_rank hP hdm (h1 B W M cs hI χ m hm ho E L hL H hcl hd st Φ' hst hH)

theorem oddplanes_of_rank (h1 : PLANERANK) : Fr1G3.ODDPLANES := oddplanes_of_faces (faces_of_rank h1)

end Fr1Pl

end

end

section

noncomputable section

namespace Fr1Pr

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT N3REC

open scoped unitInterval

theorem lift1 (φ : I → ℂ) (cφ : Continuous φ) (n0 : ∀ t, φ t ≠ 0) : ∃ (w : ℤ) (h : I → ℂ), Continuous h ∧ (∀ t, φ t = Complex.exp (h t)) ∧ h 0 = Complex.log (φ 0) ∧ h 1 = Complex.log (φ 1) + w * (2 * Real.pi * Complex.I) := by
  obtain ⟨h, ch, hh⟩ := Fr1Pl.clogE (X := ℝ) (φ := fun x => φ (projIcc 0 1 zero_le_one x)) (cφ.comp continuous_projIcc) fun t => n0 _
  have h1 : ∀ t : I, φ t = Complex.exp (h t) := fun t => by rw [← hh, projIcc_val]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((h1 0).symm.trans (Complex.exp_log (n0 0)).symm)
  obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((h1 1).symm.trans (Complex.exp_log (n0 1)).symm)
  refine ⟨l - k, fun t => h t - k * (2 * Real.pi * Complex.I), (ch.comp continuous_subtype_val).sub continuous_const, fun t => ?_, ?_, ?_⟩
  · rw [h1, Complex.exp_eq_exp_iff_exists_int]; exact ⟨k, by ring⟩
  · change h ((0 : I) : ℝ) - _ = _; rw [hk]; ring
  · change h ((1 : I) : ℝ) - _ = _; rw [hl]; push_cast; ring

variable {C : Type} [Group C] [_root_.Finite C] {Z : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] [RelCWComplex.Finite (univ : Set Z)]

theorem pt_inj {c c' : cell (univ : Set Z) 0} (h : map 0 c 0 = map 0 c' 0) : c = c' := by
  by_contra hne
  have := disjoint_openCell_of_ne (C := (univ : Set Z)) (n := 0) (m := 0) (i := c) (j := c') (fun h2 => by
    rw [Sigma.mk.injEq] at h2; exact hne (eq_of_heq h2.2))
  exact Set.disjoint_left.1 this ⟨0, mem_ball_self one_pos, rfl⟩ ⟨0, mem_ball_self one_pos, h.symm⟩

theorem pt_edge {c : cell (univ : Set Z) 0} {e : cell (univ : Set Z) 1} {y : Fin 1 → ℝ} (hy : y ∈ closedBall (0 : Fin 1 → ℝ) 1) (h : map 0 c 0 = map 1 e y) : y ∈ sphere (0 : Fin 1 → ℝ) 1 := by
  by_contra hne
  have hb : y ∈ ball (0 : Fin 1 → ℝ) 1 := by
    rw [mem_ball]; rw [mem_sphere] at hne; exact lt_of_le_of_ne (mem_closedBall.1 hy) hne
  have := disjoint_openCell_of_ne (C := (univ : Set Z)) (n := 0) (m := 1) (i := c) (j := e) (fun h2 => by
    have := congrArg Sigma.fst h2; exact absurd this (by norm_num))
  exact Set.disjoint_left.1 this ⟨0, mem_ball_self one_pos, rfl⟩ ⟨y, hb, h.symm⟩

theorem vtx {x : Z} (hx : x ∈ Sk (univ : Set Z) 1) : ∃ c : cell (univ : Set Z) 0, map 0 c 0 = x := by
  obtain hx | ⟨j, y, hy, rfl⟩ := CellAct.sk_cases 0 x hx
  · rw [CellAct.sk_zero] at hx; exact hx.elim
  · exact ⟨j, by rw [Subsingleton.elim y 0]⟩

theorem mem_b (t : I) : (fun _ => 2 * (t : ℝ) - 1) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [t.2.1, t.2.2]

theorem ew_at (e : cell (univ : Set Z) 1) (t : I) : ew e t = map 1 e (fun _ => 2 * (t : ℝ) - 1) := rfl

/-- extension of a logarithm from the vertices to the graph -/
theorem ext_log (hd : ∀ n ≥ 2, IsEmpty (cell (univ : Set Z) n)) (P : Z → ℂ) (g : cell (univ : Set Z) 0 → ℂ) (hg : ∀ c, Complex.exp (g c) = P (map 0 c 0))
    (he : ∀ e : cell (univ : Set Z) 1, ∃ h : I → ℂ, Continuous h ∧ (∀ t, Complex.exp (h t) = P (ew e t)) ∧ (∀ c, map 0 c 0 = map 1 e (fun _ => -1) → h 0 = g c) ∧ ∀ c, map 0 c 0 = map 1 e (fun _ => 1) → h 1 = g c) :
    ∃ H : Z → ℂ, Continuous H ∧ (∀ x, Complex.exp (H x) = P x) ∧ ∀ c, H (map 0 c 0) = g c := by
  classical
  let _ : MulAction Unit Z := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul Unit Z := ⟨fun _ => continuous_id⟩
  let _ : MulAction Unit ℂ := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul Unit ℂ := ⟨fun _ => continuous_id⟩
  let a : ECA Unit (∅ : Set Z) := ⟨fun _ _ c => c, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ h => h⟩
  obtain ⟨F, -, -, hF⟩ := a.ece (T := ℂ) (fun x t => Complex.exp t = P x ∧ ∀ c, map 0 c 0 = x → t = g c) (fun _ _ _ h => h) (fun _ => 0) continuousOn_const (fun _ _ _ => rfl) (fun _ h => h.elim) 2
    (sub_skel (C := (univ : Set Z)) 2 hd) (by
      intro n j F cF _ hQ _
      match n, j with
      | 0, j =>
        refine ⟨fun _ => g j, continuousOn_const, fun y hy => ?_, fun y hy => ⟨fun _ _ => rfl, ?_, fun c hc => ?_⟩⟩
        · rw [mem_sphere, Subsingleton.elim y 0, dist_self] at hy; exact absurd hy zero_ne_one
        · rw [Subsingleton.elim y 0]; exact hg j
        · rw [Subsingleton.elim y 0] at hc; rw [pt_inj hc]
      | 1, j =>
        obtain ⟨h, ch, h1, h2, h3⟩ := he j
        have hs : ∀ y ∈ sphere (0 : Fin 1 → ℝ) 1, h (pr1 y) = F (map 1 j y) := fun y hy => by
          have hk := N3LAT.cell_sph 1 j hy
          obtain ⟨c, hc⟩ := vtx hk
          rw [(hQ _ hk).2 c hc]
          obtain ⟨rfl, e⟩ | ⟨rfl, e⟩ := s1_cases hy
          · rw [e]; exact h2 c hc
          · rw [e]; exact h3 c hc
        refine ⟨fun y => h (pr1 y), (ch.comp pr1_c).continuousOn, hs, fun y hy => ⟨fun _ _ => rfl, ?_, fun c hc => ?_⟩⟩
        · simp only; rw [h1, ew_pr j hy]
        · have hy' := pt_edge hy hc
          simp only
          rw [hs y hy']; exact (hQ _ (N3LAT.cell_sph 1 j hy')).2 c hc
      | n + 2, j => exact ((hd (n + 2) (by omega)).false j).elim)
  exact ⟨F, F.continuous, fun x => (hF x).1, fun c => (hF _).2 c rfl⟩

/-- **The count on a finite connected graph with a free action of a finite group `C`**: `V - E = |C| (2 - D)`. Of `D` continuous functions without zero, constant on the orbits, a nontrivial product of integer powers has a continuous logarithm. -/
theorem glog [PreconnectedSpace Z] [Nonempty Z] (hd : ∀ n ≥ 2, IsEmpty (cell (univ : Set Z) n)) (tr : C → Z → Z) (sm : ∀ n, C → cell (univ : Set Z) n → cell (univ : Set Z) n)
    (one : ∀ n c, sm n 1 c = c) (mul : ∀ n g g' c, sm n (g * g') c = sm n g (sm n g' c)) (free : ∀ n g c, sm n g c = c → g = 1)
    (map_sm : ∀ n g e, ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, map n (sm n g e) y = tr g (map n e y)) {D : ℕ}
    (hχ : Nat.card (cell (univ : Set Z) 0) + Nat.card C * D = Nat.card (cell (univ : Set Z) 1) + Nat.card C * 2)
    (v : Fin D → Z → ℂ) (cv : ∀ i, Continuous (v i)) (v0 : ∀ i x, v i x ≠ 0) (vi : ∀ i g x, v i (tr g x) = v i x) :
    ∃ n : Fin D → ℤ, n ≠ 0 ∧ ∃ H : Z → ℂ, Continuous H ∧ ∀ x, ∏ i, v i x ^ n i = Complex.exp (H x) := by
  classical
  have f0 : ∀ n, _root_.Finite (cell (univ : Set Z) n) := fun n => FiniteType.finite_cell (C := (univ : Set Z)) n
  obtain ⟨P, r, r1, r2, r3⟩ := orb_reps (sm 0) (one 0) (mul 0) (free 0)
  obtain ⟨M, s, s1, s2, s3⟩ := orb_reps (sm 1) (one 1) (mul 1) (free 1)
  have hPM : P + D = M + 2 := by
    rw [← r3, ← s3, ← Nat.mul_add, ← Nat.mul_add] at hχ
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hχ
  choose γ idx hidx using r1
  have idx_sm : ∀ g c, idx (sm 0 g c) = idx c := fun g c => (r2 (γ (sm 0 g c)) (g * γ c) _ _ (by rw [hidx, mul, hidx])).2
  have idx_r : ∀ p, idx (r p) = p := fun p => (r2 (γ (r p)) 1 _ _ (by rw [hidx, one])).2
  have sp : ∀ y : Fin 1 → ℝ, y ∈ sphere (0 : Fin 1 → ℝ) 1 → ∀ e : cell (univ : Set Z) 1, ∃ c : cell (univ : Set Z) 0, map 0 c 0 = map 1 e y := fun y hy e => vtx (N3LAT.cell_sph 1 e hy)
  have m1 : (fun _ => (-1 : ℝ)) ∈ sphere (0 : Fin 1 → ℝ) 1 := by rw [mem_sphere_zero_iff_norm, pi_norm_const]; norm_num
  have p1 : (fun _ => (1 : ℝ)) ∈ sphere (0 : Fin 1 → ℝ) 1 := by rw [mem_sphere_zero_iff_norm, pi_norm_const]; norm_num
  choose st hst using sp _ m1
  choose en hen using sp _ p1
  have st_sm : ∀ g e, st (sm 1 g e) = sm 0 g (st e) := fun g e => pt_inj (by
    rw [hst, map_sm 1 g e _ (sphere_subset_closedBall m1), map_sm 0 g _ _ (mem_closedBall_self zero_le_one), hst])
  have en_sm : ∀ g e, en (sm 1 g e) = sm 0 g (en e) := fun g e => pt_inj (by
    rw [hen, map_sm 1 g e _ (sphere_subset_closedBall p1), map_sm 0 g _ _ (mem_closedBall_self zero_le_one), hen])
  choose! w h ch hh h0 h1 using lift1
  let φ : Fin D → cell (univ : Set Z) 1 → I → ℂ := fun i e t => v i (ew e t)
  have cφ : ∀ i e, Continuous (φ i e) := fun i e => (cv i).comp (ew e).continuous
  have nφ : ∀ i e t, φ i e t ≠ 0 := fun i e t => v0 _ _
  have φ_sm : ∀ i g e, φ i (sm 1 g e) = φ i e := fun i g e => funext fun t => by
    change v i (ew _ t) = v i (ew _ t)
    rw [ew_at, map_sm 1 g e _ (mem_b t), vi, ew_at]
  obtain ⟨c0⟩ : Nonempty (cell (univ : Set Z) 0) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty Z)
    have hz := sub_skel (C := (univ : Set Z)) 2 hd (mem_univ z)
    obtain hz | ⟨j, y, hy, rfl⟩ := CellAct.sk_cases 1 z hz
    · obtain ⟨c, -⟩ := vtx hz; exact ⟨c⟩
    · exact ⟨st j⟩
  let Φ : (Fin D ⊕ Fin P → ℤ) →ₗ[ℤ] (Fin M ⊕ Unit → ℤ) := LinearMap.pi (Sum.elim
    (fun j => ∑ i, w (φ i (s j)) • (LinearMap.proj (Sum.inl i) : (Fin D ⊕ Fin P → ℤ) →ₗ[ℤ] ℤ) + LinearMap.proj (Sum.inr (idx (st (s j)))) - LinearMap.proj (Sum.inr (idx (en (s j)))))
    fun _ => LinearMap.proj (Sum.inr (idx c0)))
  obtain ⟨x, hx, x0⟩ : ∃ x, Φ x = 0 ∧ x ≠ 0 := by
    by_contra hc
    push Not at hc
    have := card_le_of_injective ℤ Φ ((injective_iff_map_eq_zero Φ).2 hc)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at this
    omega
  have hx1 : ∀ j, ∑ i, w (φ i (s j)) * x (Sum.inl i) + x (Sum.inr (idx (st (s j)))) - x (Sum.inr (idx (en (s j)))) = 0 := fun j => by
    have := congrFun hx (Sum.inl j)
    simpa [Φ, LinearMap.sum_apply] using this
  have hx2 : x (Sum.inr (idx c0)) = 0 := by
    have := congrFun hx (Sum.inr ())
    simpa [Φ] using this
  have hx3 : ∀ e, ∑ i, w (φ i e) * x (Sum.inl i) + x (Sum.inr (idx (st e))) - x (Sum.inr (idx (en e))) = 0 := fun e => by
    obtain ⟨g, j, rfl⟩ := s1 e
    simp only [φ_sm, st_sm, en_sm, idx_sm]; exact hx1 j
  let n : Fin D → ℤ := fun i => x (Sum.inl i)
  let g : cell (univ : Set Z) 0 → ℂ := fun c => ∑ i, (n i : ℂ) * Complex.log (v i (map 0 c 0)) + (x (Sum.inr (idx c)) : ℂ) * (2 * Real.pi * Complex.I)
  have ek : ∀ k : ℤ, Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := fun k => Complex.exp_int_mul_two_pi_mul_I k
  obtain ⟨H, cH, H1, H2⟩ := ext_log hd (fun z => ∏ i, v i z ^ n i) g (fun c => by
      change Complex.exp (_ + _) = _
      rw [Complex.exp_add, ek, mul_one, Complex.exp_sum]
      exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, Complex.exp_log (v0 _ _)]) (fun e => by
    refine ⟨fun t => ∑ i, (n i : ℂ) * h (φ i e) t + (x (Sum.inr (idx (st e))) : ℂ) * (2 * Real.pi * Complex.I),
      (continuous_finsetSum _ fun i _ => continuous_const.mul (ch _ (cφ i e) (nφ i e))).add continuous_const, fun t => ?_, fun c hc => ?_, fun c hc => ?_⟩
    · rw [Complex.exp_add, ek, mul_one, Complex.exp_sum]
      exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, ← hh _ (cφ i e) (nφ i e)]
    · obtain rfl : c = st e := pt_inj (hc.trans (hst e).symm)
      refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
      rw [h0 _ (cφ i e) (nφ i e), hc]; change _ * Complex.log (v i (ew e 0)) = _; rw [(ew e).source]
    · obtain rfl : c = en e := pt_inj (hc.trans (hen e).symm)
      have e1 : ∀ i, h (φ i e) 1 = Complex.log (v i (map 0 (en e) 0)) + w (φ i e) * (2 * Real.pi * Complex.I) := fun i => by
        rw [h1 _ (cφ i e) (nφ i e), hc]; change Complex.log (v i (ew e 1)) + _ = _; rw [(ew e).target]
      have e2 : ((∑ i, w (φ i e) * x (Sum.inl i) + x (Sum.inr (idx (st e))) : ℤ) : ℂ) = (x (Sum.inr (idx (en e))) : ℤ) := by
        congr 1; have := hx3 e; omega
      push_cast at e2
      change _ = ∑ i, (n i : ℂ) * Complex.log (v i (map 0 (en e) 0)) + (x (Sum.inr (idx (en e))) : ℂ) * (2 * Real.pi * Complex.I)
      rw [← e2]
      simp only [e1, mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by simp only [n]; ring)
  refine ⟨n, fun n0 => x0 ?_, H, cH, fun z => (H1 z).symm⟩
  have hc : ∀ z, Complex.exp (H z) = Complex.exp ((fun _ : Z => (0 : ℂ)) z) := fun z => by
    rw [H1]; simp [n0]
  have hz : ∀ c, x (Sum.inr (idx c)) = 0 := fun c => by
    have e1 := Fr1Pl.log_const cH continuous_const hc (map 0 c 0) (map 0 c0 0)
    simp only [H2, g, n0, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, hx2, sub_zero] at e1
    have e3 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    exact_mod_cast (mul_eq_zero.1 e1).resolve_right e3
  funext q
  rcases q with i | p
  · exact congrFun n0 i
  · rw [← idx_r p]; exact hz _

end Fr1Pr

end

end

section

noncomputable section

namespace Fr1Pr

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT N3REC

open scoped unitInterval

/-- a finite graph that is equivalent to a wedge of `r` circles has `V - E = 1 - r` -/
theorem chi_w {Z : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] [RelCWComplex.Finite (univ : Set Z)] (hd : ∀ n ≥ 2, IsEmpty (cell (univ : Set Z) n)) {r : ℕ} (e : Z ≃ₕ Wdg r 1) :
    Nat.card (cell (univ : Set Z) 0) + r = Nat.card (cell (univ : Set Z) 1) + 1 := by
  let dim : Fin r → ℕ := fun _ => 1
  let _ : T2Space (Wdg r 1) := TopCat.t2Space_sphereWedge dim
  let _ : CWComplex (univ : Set (Wdg r 1)) := TopCat.sphereWedgeCWComplex dim
  have E0 : cell (univ : Set (Wdg r 1)) 0 = (PUnit ⊕ {j : Fin r // dim j = 0}) := rfl
  have E1 : ∀ n, cell (univ : Set (Wdg r 1)) (n + 1) = {j : Fin r // dim j = n + 1} := fun n => rfl
  have hd' : ∀ n ≥ 2, IsEmpty (cell (univ : Set (Wdg r 1)) n) := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [E1]; exact ⟨fun j => by have := j.2; simp only [dim] at this; omega⟩
  have fi : ∀ n, _root_.Finite (cell (univ : Set (Wdg r 1)) n) := fun n => by
    rcases n with _ | n
    · rw [E0]; infer_instance
    · rw [E1]; infer_instance
  have : RelCWComplex.Finite (univ : Set (Wdg r 1)) :=
    { eventually_isEmpty_cell := by filter_upwards [Filter.eventually_ge_atTop 2] with n hn using hd' n hn
      finite_cell := fi }
  have h := chi_eq e hd hd'
  have c0 : Nat.card (cell (univ : Set (Wdg r 1)) 0) = 1 := by
    rw [E0]
    have : IsEmpty {j : Fin r // dim j = 0} := ⟨fun j => by have := j.2; simp [dim] at this⟩
    rw [Nat.card_sum, Nat.card_of_isEmpty (α := {j : Fin r // dim j = 0})]; simp
  have c1 : Nat.card (cell (univ : Set (Wdg r 1)) 1) = r := by
    rw [E1]; rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun j => rfl), Nat.card_fin]
  rw [c0, c1] at h
  omega

end Fr1Pr

end

end

section

noncomputable section

namespace Fr1Pr

open Set Topology Function

open scoped unitInterval

/-- **Transport of a logarithm**: `K` is a homotopy retract of `Z` by `f : Z → K`, `f' : K → Z`; a function `P` without zero on `K` with a logarithm on `Z` has a logarithm on `K` -/
theorem carry {K Z : Type} [TopologicalSpace K] [TopologicalSpace Z] (f : C(Z, K)) (f' : C(K, Z)) (h : (f.comp f').Homotopic (ContinuousMap.id K)) {P : K → ℂ} (cP : Continuous P) (n0 : ∀ x, P x ≠ 0)
    {H : Z → ℂ} (cH : Continuous H) (hH : ∀ z, P (f z) = Complex.exp (H z)) : ∃ H' : K → ℂ, Continuous H' ∧ ∀ x, P x = Complex.exp (H' x) := by
  obtain ⟨T⟩ := h
  let Q : C(I × K, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨P (T p), n0 _⟩, (cP.comp T.continuous).subtype_mk _⟩
  let H0 : C(K, ℂ) := ⟨fun x => H (f' x), cH.comp f'.continuous⟩
  have e0 : ∀ x, Q (0, x) = (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (H0 x) := fun x => Subtype.ext (by
    change P (T (0, x)) = Complex.exp (H (f' x)); rw [T.apply_zero, ← hH]; rfl)
  let R := Complex.isCoveringMap_exp.liftHomotopy Q H0 e0
  refine ⟨fun x => R (1, x), R.continuous.comp (by fun_prop), fun x => ?_⟩
  have h1 := congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts Q H0 e0) (1, x))
  have h2 : Complex.exp (R (1, x)) = P (T (1, x)) := h1
  rw [h2, T.apply_one]; rfl

/-- on a connected set that `μ_D` keeps, a logarithm of an invariant function is invariant -/
theorem inv_log {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {K : Set V} (hK : IsPreconnected K) {D : ℕ} (hD : D ≠ 0) (Km : ∀ u : ℂ, u ^ D = 1 → ∀ x ∈ K, u • x ∈ K) {H : V → ℂ} (cH : ContinuousOn H K)
    {c : ℂ} (hc : c ^ D = 1) (he : ∀ x ∈ K, Complex.exp (H (c • x)) = Complex.exp (H x)) : ∀ x ∈ K, H (c • x) = H x := by
  intro x hx
  have := isPreconnected_iff_preconnectedSpace.1 hK
  have h1 : ∀ y ∈ K, H (c • y) - H y = H (c • x) - H x := fun y hy =>
    Fr1Pl.log_const (X := K) (a := fun z => H (c • z.1)) (b := fun z => H z.1) (cH.comp_continuous (continuous_subtype_val.const_smul c) fun z => Km c hc _ z.2) (cH.comp_continuous continuous_subtype_val fun z => z.2) (fun z => he _ z.2) ⟨y, hy⟩ ⟨x, hx⟩
  have h2 : ∀ k : ℕ, H (c ^ k • x) = H x + k * (H (c • x) - H x) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 := h1 (c ^ k • x) (Km _ (by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow]) x hx)
      rw [pow_succ', mul_smul]; push_cast; linear_combination h3 + ih
  have h4 := h2 D
  rw [hc, one_smul] at h4
  have h5 : (D : ℂ) * (H (c • x) - H x) = 0 := by linear_combination -h4
  exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (Nat.cast_ne_zero.2 hD))

/-- **The rank bound from a graph**: `Z` maps to `K` and back with `f f'` homotopic to the identity, and the powers of `μ_D`-invariant functions have a relation on `Z` -/
theorem rank_of {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {K : Set V} (hK : IsPreconnected K) {D : ℕ} (hD : D ≠ 0) (Km : ∀ u : ℂ, u ^ D = 1 → ∀ x ∈ K, u • x ∈ K)
    {Z : Type} [TopologicalSpace Z] (f : C(Z, K)) (f' : C(K, Z)) (h : (f.comp f').Homotopic (ContinuousMap.id K))
    (hZ : ∀ u : Fin D → V → ℂ, (∀ i, ContinuousOn (u i) K) → (∀ i, ∀ x ∈ K, u i x ≠ 0) → (∀ i, ∀ c : ℂ, c ^ D = 1 → ∀ x ∈ K, u i (c • x) = u i x) →
      ∃ n : Fin D → ℤ, n ≠ 0 ∧ ∃ H : Z → ℂ, Continuous H ∧ ∀ z, ∏ i, u i (f z).1 ^ n i = Complex.exp (H z)) : Fr1Pl.RankLt D K := by
  classical
  intro u cu u0 ui
  obtain ⟨n, n0, H, cH, hH⟩ := hZ u cu u0 ui
  obtain ⟨H', cH', h1⟩ := carry f f' h (P := fun x : K => ∏ i, u i x.1 ^ n i) (continuous_finsetProd _ fun i _ => ((cu i).comp_continuous continuous_subtype_val fun x => x.2).zpow₀ _ fun x => Or.inl (u0 i _ x.2))
    (fun x => Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (u0 i _ x.2)) cH hH
  let F : V → ℂ := fun x => if hx : x ∈ K then H' ⟨x, hx⟩ else 0
  have hF : ∀ x (hx : x ∈ K), F x = H' ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have cF : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]; exact cH'.congr fun x => (hF x.1 x.2).symm
  have h2 : ∀ x ∈ K, ∏ i, u i x ^ n i = Complex.exp (F x) := fun x hx => by rw [hF x hx]; exact h1 ⟨x, hx⟩
  exact ⟨n, n0, F, cF, fun c hc => inv_log hK hD Km cF hc fun x hx => by
    rw [← h2 x hx, ← h2 _ (Km c hc x hx)]; exact Finset.prod_congr rfl fun i _ => by rw [ui i c hc x hx], h2⟩

end Fr1Pr

end

end

section

noncomputable section

namespace Fr1Pr

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Filter Fr1M Fr1Pl

open Topology.RelCWComplex

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ}

/-- the group `μ_D` in `N(H)/H` -/
def qh (H : Subgroup (GD χ m)) : Multiplicative (ZMod (dg χ m)) →* Nq H :=
  (QuotientGroup.mk' (H.subgroupOf (Nm H))).comp
    { toFun := fun k => ⟨((1, k) : GD χ m), by
        rw [Subgroup.mem_normalizer_iff]; intro h
        have e : ((1, k) : GD χ m) * h = h * (1, k) := Prod.ext (by change 1 * h.1 = h.1 * 1; rw [one_mul, mul_one]) (mul_comm _ _)
        rw [e, mul_inv_cancel_right]⟩
      map_one' := rfl
      map_mul' := fun k k' => Subtype.ext (Prod.ext (one_mul 1).symm rfl) }

theorem sc_eq (k : ℕ) : Fr1G3.sc χ m k = Complex.exp (2 * Real.pi * Complex.I / ((m * χ.order + 2 : ℕ) : ℂ)) ^ k := by
  rw [← Complex.exp_nat_mul]; unfold Fr1G3.sc; congr 1; push_cast; ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

variable {L : ROTHOM.VC B ≃ₗ[ℂ] E}

theorem qh_smul (hL : IsVC (χ := χ) (m := m) L) (H : Subgroup (GD χ m)) (k : Multiplicative (ZMod (dg χ m))) (x : EH E H) : qh H k • x = (Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ • x := Subtype.ext (hL.z k x.1)

end

set_option maxHeartbeats 1000000 in
/-- **PLANERANK**: at each fixed plane the rank of `H¹(K/μ_D; ℤ)` is at most `D - 1` -/
theorem planerank : PLANERANK := by
  classical
  intro B W _ _ _ _ M cs hI χ m hm ho E _ _ _ _ _ L hL H hcl hd st Φ' hst hH
  obtain ⟨A, hA⟩ := exists_act cs χ m hI (show 1 ≤ m by omega)
  haveI : GInv (GD χ m) (KA A) := ginv A hA hI (by omega)
  have hdm : dm E H = 2 := (dm_eq hL H).trans hd
  obtain ⟨-, -, -, ρ, hP⟩ := pc_inst hI hm hst hH hL H A hA hdm.ge
  have R := cpf_recD hL A hA hI hm
  obtain ⟨f, f', ef, -, -, h2⟩ := X_KH hL hI hm hst hH H A hA
  obtain ⟨w⟩ := R.wed H (by omega)
  rw [hdm] at w
  have pc : PathConnectedSpace (Fx H (Xc A)) := preconn_of_wedge le_rfl ⟨w⟩
  have dX : ∀ n ≥ 2, IsEmpty (@cell (Fx H (Xc A)) _ (univ : Set (Fx H (Xc A))) ∅ (@CWComplex.instRelCWComplex _ _ _ (cwF (rlN (GD χ m) (KA A)) H)) n) := fun n hn => ⟨fun e => by have := R.dim H n (upc _ H e).1 (upc _ H e).2; omega⟩
  let _ : CWComplex (univ : Set (Fx H (Xc A))) := cwF (rlN (GD χ m) (KA A)) H
  have fA : RelCWComplex.Finite (univ : Set (Fx H (Xc A))) := finF (rlN (GD χ m) (KA A)) H
  let cA : N3LAT.NCW (Nq H) (Fx H (Xc A)) := ncwF (rlN (GD χ m) (KA A)) H
  have chi := chi_w dX w
  have cC : Nat.card (Multiplicative (ZMod (dg χ m))) = m * χ.order + 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have pr := Complex.isPrimitiveRoot_exp (m * χ.order + 2) (by omega)
  refine rank_of hP.Kpc hP.D0 hP.Kmu (Z := Fx H (Xc A)) f f' h2.hom fun u cu u0 ui => ?_
  refine glog (C := Multiplicative (ZMod (dg χ m))) dX (fun k z => qh H k • z) (fun n k c => (cA.act n).smul (qh H k) c) (fun n c => ?_) (fun n g g' c => ?_) (fun n k c hc => ?_)
    (fun n k e y hy => cA.map_act n (qh H k) e y hy) ?_ (fun i z => u i (f z).1) (fun i => (cu i).comp_continuous (continuous_subtype_val.comp f.continuous) fun z => (f z).2) (fun i z => u0 i _ (f z).2) fun i k z => ?_
  · simp only [map_one]; exact (cA.act n).one_smul c
  · simp only [map_mul]; exact (cA.act n).mul_smul _ _ c
  · have h3 : qh H k • (map n c 0 : Fx H (Xc A)) = map n c 0 := by
      rw [← cA.map_act n (qh H k) c 0 (Metric.mem_closedBall_self zero_le_one)]
      exact congrArg (fun e => map n e (0 : Fin n → ℝ)) hc
    have h4 : qh H k • (f (map n c 0)).1 = (f (map n c 0)).1 := by
      have := ef (qh H k) (map n c 0); rw [h3] at this; exact (congrArg Subtype.val this).symm
    rw [qh_smul hL] at h4
    have h5 : (f (map n c 0)).1 ≠ 0 := hP.K0 _ (f _).2
    have h6 : (Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ = 1 := by
      by_contra h7
      have h8 : ((Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ - 1) • (f (map n c 0)).1 = 0 := by rw [sub_smul, one_smul, h4, sub_self]
      exact (smul_eq_zero.1 h8).elim (fun h => h7 (sub_eq_zero.1 h)) h5
    rw [inv_eq_one, sc_eq, pr.pow_eq_one_iff_dvd] at h6
    have h7 : (Multiplicative.toAdd k).val = 0 := Nat.eq_zero_of_dvd_of_lt h6 (ZMod.val_lt _)
    exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).1 h7)
  · rw [cC]
    nlinarith [chi]
  · change u i (f (qh H k • z)).1 = _
    rw [ef]
    change u i (qh H k • (f z).1) = _
    rw [qh_smul hL]
    exact ui i _ (by rw [inv_pow, sc_eq, pow_right_comm, pr.pow_eq_one, one_pow, inv_one]) _ (f z).2

/-- **ODDPLANES**, no hypothesis -/
theorem oddplanes : Fr1G3.ODDPLANES := oddplanes_of_rank planerank

end Fr1Pr

end

end
