/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LiftEqOfPreconnected
public import Library.MilnorTools.ExpSmulSmul

@[expose] public section

/-!
# The disc lemma for flat maps

HAND PROOF. A flat map takes an open set of `ℂ^B` to the orbit space of the regular part; locally it
is the inverse of a frame of solutions. The flat maps are given near a real point `r₀` in directions
`y`: at the points `r + i t y'` with `r` near `r₀`, `y'` near `y` and small `t > 0`. (1) Discs. For
a real polynomial `p` there is a family of holomorphic discs `A(s, z)` with real part `p(1 - s (1 -
cos θ))` on the circle, constant for `s = 0` (`poly_disc`). (2) Weights. If 0 is a convex
combination of values of a path `γ`, then some positive weight `ρ` and a small constant `w` make the
mean of `ρ (γ - w)` over the circle zero (`weight_ex`; bump functions at the times of the
combination). With polynomial approximation this gives a continuous family of discs `A(τ, ·)`, `0 ≤
τ ≤ 1`, with these properties: the boundary values have real part near positive multiples of values
of `γ`, the disc is constant for `τ = 0`, and the centre is 0 for `τ = 1` (`discs`). (3) Lifts. `W`
acts freely on the regular part, so its orbit map is a covering. A continuous lift of a flat map is
a flat lift, and a flat lift gives a flat map (`lift_of_flat`, `flat_of_lift`). (4) One path
(`disc_path`). Let flat maps be given near the values of `γ`, which agree for near times. Attach to
each point `p` near `r₀` the discs `p + iηA(τ, z)`. Their boundaries lie where the flat maps are
given; lift the boundary values, a homotopy, through the covering. The continuity theorem extends
the lift from the boundaries to the full discs for all `τ`. For `τ = 1` the centre is `p`, and its
value defines a flat map `F` on a full ball at `r₀`. By uniqueness `F` is the given map near the end
of the path. (5) A chain (`disc_chain`). Let `K_0, ..., K_m` be open convex sets of directions with
flat maps `f_i`, let `f_i` and `f_(i+1)` agree near a common point, and let 0 be in the convex hull
of the union. Write 0 as a finite convex combination of points of these sets. Go from set to set by
segments, through all these points (`Reach`), and apply (4). The flat map `F` that results agrees
with `f_0`, and then with each `f_i`: on one convex set the set of points near which `F = f_i` is
open and closed, and the common points carry the equality to the next set.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The hypothesis is that `W` is finite and irreducible.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLDISC

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLCROSS

/-- `Om` is a cone: `a • y ∈ Om` for all `y ∈ Om` and all real `a > 0` -/
def PosCone {B : Type*} (Om : Set (B → ℝ)) : Prop := ∀ a : ℝ, 0 < a → ∀ y ∈ Om, a • y ∈ Om

/-- the one-sided piece of the ball of radius `ε` around the real point `r`: all `w ∈ ℂ^n` with `|w - r| < ε` (maximum norm) and `Im w ∈ Om` -/
def OneSide {B : Type} [Fintype B] (Om : Set (B → ℝ)) (r : B → ℝ) (ε : ℝ) : Set (B → ℂ) := {w | ‖w - cx r 0‖ < ε ∧ (fun j => (w j).im) ∈ Om}

noncomputable def Nr {B : Type} [Fintype B] (r₀ y₀ : B → ℝ) : Filter (B → ℂ) := Filter.map (fun q : (B → ℝ) × (B → ℝ) × ℝ => cx q.1 (q.2.2 • q.2.1)) (𝓝 r₀ ×ˢ (𝓝 y₀ ×ˢ 𝓝[>] (0 : ℝ)))

def Disc {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (r₀ : B → ℝ) (m : ℕ) (K : ℕ → Set (B → ℝ)) (D : ℕ → Set (B → ℂ)) (f : ℕ → (B → ℂ) → Orb cs),
    (∀ i ≤ m, IsOpen (K i) ∧ Convex ℝ (K i) ∧ IsOpen (D i) ∧ FlatOn cs χ (f i) (D i) ∧ ∀ y ∈ K i, ∀ᶠ w in Nr r₀ y, w ∈ D i) →
    (∀ i < m, ∃ y ∈ K i ∩ K (i + 1), ∀ᶠ w in Nr r₀ y, f i w = f (i + 1) w) →
    (0 : B → ℝ) ∈ convexHull ℝ (⋃ i ∈ Set.Iic m, K i) →
    ∃ (N : Set (B → ℂ)) (F : (B → ℂ) → Orb cs), IsOpen N ∧ cx r₀ 0 ∈ N ∧ FlatOn cs χ F N ∧ ∀ i ≤ m, ∀ y ∈ K i, ∀ᶠ w in Nr r₀ y, F w = f i w

def UNIT_CLDISC : Prop :=
  (∀ (B : Type) [Fintype B] (Om : Set (B → ℝ)), IsOpen Om → IsPreconnected Om → PosCone Om → (0 : B → ℝ) ∈ convexHull ℝ Om →
    ∃ P : B → Polynomial ℝ, (∀ t ∈ Set.Icc (-1 : ℝ) 1, (fun j => (P j).eval t) ∈ Om) ∧ ∀ j, ∫ θ in (0 : ℝ)..2 * Real.pi, (P j).eval (Real.cos θ) = 0) ∧
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ Om : Set (B → ℝ), IsOpen Om → IsPreconnected Om → PosCone Om → (0 : B → ℝ) ∈ convexHull ℝ Om →
      (∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ (r : B → ℝ) (ε : ℝ), 0 < ε → ∀ f : (B → ℂ) → Orb cs, FlatOn cs χ f (OneSide Om r ε) →
        ∃ F : (B → ℂ) → Orb cs, FlatOn cs χ F {w | ‖w - cx r 0‖ < κ * ε} ∧ ∀ w ∈ OneSide Om r (κ * ε), F w = f w) ∧
      ∀ (R : Set (B → ℝ)) (D : Set (B → ℂ)) (f : (B → ℂ) → Orb cs), (∀ r ∈ R, ∃ ε > 0, OneSide Om r ε ⊆ D) → FlatOn cs χ f D →
        ∃ (N : Set (B → ℂ)) (F : (B → ℂ) → Orb cs), IsOpen N ∧ (∀ r ∈ R, cx r 0 ∈ N) ∧ FlatOn cs χ F N ∧ ∀ w ∈ N, (fun j => (w j).im) ∈ Om → w ∈ D ∧ F w = f w) ∧
    Disc cs χ

end CLDISC

namespace CLDISC

section Part1

open Topology Filter Set Real

section Mean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- the mean value `(2π)⁻¹ ∫ g(cos θ) dθ`, written as a circle average -/
noncomputable def mn (g : ℝ → E) : E := circleAverage (fun z : ℂ => g z.re) 0 1

theorem ci {g : ℝ → E} (hg : Continuous g) : CircleIntegrable (fun z : ℂ => g z.re) 0 1 :=
  (hg.comp Complex.continuous_re).continuousOn.circleIntegrable zero_le_one

theorem re_mem {z : ℂ} (h : ‖z‖ = 1) : z.re ∈ Icc (-1 : ℝ) 1 := abs_le.1 (h ▸ Complex.abs_re_le_norm z)

theorem sph {z : ℂ} (h : z ∈ Metric.sphere (0 : ℂ) |1|) : ‖z‖ = 1 := by simpa using h

theorem mn_eq (g : ℝ → E) : mn g = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, g (cos θ) := by
  rw [mn, circleAverage_def]
  congr 2
  funext θ
  congr 1
  simp [circleMap, Complex.exp_re]

theorem mn_add {g h : ℝ → E} (hg : Continuous g) (hh : Continuous h) : mn (fun t => g t + h t) = mn g + mn h := circleAverage_fun_add (ci hg) (ci hh)

theorem mn_smul (a : ℝ) (g : ℝ → E) : mn (fun t => a • g t) = a • mn g := circleAverage_fun_smul

theorem mn_const [CompleteSpace E] (a : E) : mn (fun _ => a) = a := circleAverage_const a 0 1

theorem mn_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → E} (hg : ∀ i ∈ s, Continuous (g i)) : mn (fun t => ∑ i ∈ s, g i t) = ∑ i ∈ s, mn (g i) :=
  circleAverage_fun_sum (f := fun i (z : ℂ) => g i z.re) fun i hi => ci (hg i hi)

theorem mn_comp [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F) {g : ℝ → E} (hg : Continuous g) : mn (fun t => L (g t)) = L (mn g) := L.circleAverage_comp_comm (ci hg)

theorem mn_norm {g : ℝ → E} (hg : Continuous g) {C : ℝ} (h : ∀ t ∈ Icc (-1 : ℝ) 1, ‖g t‖ ≤ C) : ‖mn g‖ ≤ C :=
  norm_circleAverage_le_circleAverage_norm.trans (circleAverage_mono_on_of_le_circle (ci hg.norm) fun z hz => h _ (re_mem (sph hz)))

theorem mn_mono {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) (H : ∀ t ∈ Icc (-1 : ℝ) 1, g t ≤ h t) : mn g ≤ mn h :=
  circleAverage_mono (ci hg) (ci hh) fun z hz => H _ (re_mem (sph hz))

theorem mn_pos {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (h1 : 0 < g t) : 0 < mn g := by
  rw [mn_eq, smul_eq_mul]
  refine mul_pos (by positivity) (intervalIntegral.integral_pos two_pi_pos (hg.comp continuous_cos).continuousOn (fun θ _ => h0 _) ⟨arccos t, ⟨arccos_nonneg t, (arccos_le_pi t).trans (by linarith [pi_pos])⟩, ?_⟩)
  rwa [cos_arccos ht.1 ht.2]

end Mean

section Poly

open Polynomial

noncomputable def HH (k : ℕ) (z : ℂ) : ℂ := (2⁻¹ : ℂ) ^ k * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * z ^ (((2 * j : ℕ) : ℤ) - k).natAbs

theorem HH_re (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : (HH k z).re = z.re ^ k := by
  have h0 : z * (starRingEnd ℂ) z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have h1 : ((z.re : ℂ)) = 2⁻¹ * (z + (starRingEnd ℂ) z) := by rw [Complex.add_conj]; push_cast; ring
  have h2 : ((z.re ^ k : ℝ) : ℂ) = (2⁻¹ : ℂ) ^ k * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (z ^ j * (starRingEnd ℂ) z ^ (k - j)) := by
    rw [Complex.ofReal_pow, h1, mul_pow, add_pow]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (2⁻¹ : ℂ) ^ k = ((2⁻¹ ^ k : ℝ) : ℂ) := by push_cast; rfl
  have h4 : z.re ^ k = (((z.re ^ k : ℝ) : ℂ)).re := (Complex.ofReal_re _).symm
  rw [h4, h2, HH, h3, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h5 : ((k.choose j : ℕ) : ℂ) = ((k.choose j : ℝ) : ℂ) := by push_cast; rfl
  rw [h5, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  congr 1
  rcases le_total k (2 * j) with h | h
  · obtain ⟨m, hm⟩ : ∃ m, j = (k - j) + m := ⟨j - (k - j), by omega⟩
    have h6 : (((2 * j : ℕ) : ℤ) - k).natAbs = m := by omega
    have h7 : z ^ j * (starRingEnd ℂ) z ^ (k - j) = z ^ m := by
      conv_lhs => rw [show z ^ j = z ^ ((k - j) + m) from congrArg _ hm]
      rw [pow_add, mul_right_comm, ← mul_pow, h0, one_pow, one_mul]
    rw [h6, h7]
  · obtain ⟨m, hm⟩ : ∃ m, k - j = j + m := ⟨k - j - j, by omega⟩
    have h6 : (((2 * j : ℕ) : ℤ) - k).natAbs = m := by omega
    have h7 : z ^ j * (starRingEnd ℂ) z ^ (k - j) = (starRingEnd ℂ) (z ^ m) := by
      rw [hm, pow_add, ← mul_assoc, ← mul_pow, h0, one_pow, one_mul, map_pow]
    rw [h6, h7, Complex.conj_re]

theorem HH_diff (k : ℕ) : Differentiable ℂ (HH k) := by unfold HH; fun_prop

theorem HH_zero (z : ℂ) : HH 0 z = 1 := by simp [HH]

theorem HH_im (k : ℕ) : (HH k 0).im = 0 := by
  have : HH k 0 = (((2⁻¹ : ℝ) ^ k * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (0 : ℝ) ^ (((2 * j : ℕ) : ℤ) - k).natAbs : ℝ) : ℂ) := by
    unfold HH; push_cast; rfl
  rw [this, Complex.ofReal_im]

theorem poly_disc (p : ℝ[X]) : ∃ A : ℝ × ℂ → ℂ, Continuous A ∧ (∀ s, Differentiable ℂ fun z => A (s, z)) ∧ (∀ s z, ‖z‖ = 1 → (A (s, z)).re = p.eval (1 - s * (1 - z.re))) ∧
    (∀ z, A (0, z) = A (0, 0)) ∧ ∀ s, A (s, 0) = ((mn fun t => p.eval (1 - s * (1 - t)) : ℝ) : ℂ) := by
  let A : ℝ × ℂ → ℂ := fun q => ∑ m ∈ Finset.range (p.natDegree + 1), (p.coeff m : ℂ) * ∑ k ∈ Finset.range (m + 1), ((q.1 ^ k * (1 - q.1) ^ (m - k) * (m.choose k : ℝ) : ℝ) : ℂ) * HH k q.2
  have hA : ∀ s, Differentiable ℂ fun z => A (s, z) := fun s => by
    have h := HH_diff
    simp only [A]; fun_prop
  have hre : ∀ s z, ‖z‖ = 1 → (A (s, z)).re = p.eval (1 - s * (1 - z.re)) := fun s z hz => by
    simp only [A]
    rw [Complex.re_sum, Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    rw [show 1 - s * (1 - z.re) = s * z.re + (1 - s) by ring, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_ofReal_mul, HH_re k hz, mul_pow]; ring
  refine ⟨A, ?_, hA, hre, ?_, fun s => ?_⟩
  · have h : ∀ k, Continuous (HH k) := fun k => (HH_diff k).continuous
    simp only [A]; fun_prop
  · intro z
    simp only [A]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [HH_zero, HH_zero]
    · simp [hk.ne']
  · apply Complex.ext
    · have h1 : circleAverage (fun z => A (s, z)) 0 1 = A (s, 0) := (hA s).diffContOnCl.circleAverage
      rw [Complex.ofReal_re, ← h1, ← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm (hA s).continuous.continuousOn.circleIntegrable']
      exact circleAverage_congr_sphere fun z hz => hre s z (sph hz)
    · rw [Complex.ofReal_im]
      simp only [A]
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [Complex.im_ofReal_mul, Complex.im_sum, Finset.sum_eq_zero, mul_zero]
      intro k _
      rw [Complex.im_ofReal_mul, HH_im, mul_zero]

end Poly

end Part1

section Part2

open Topology Filter Set Real

section Path

variable {B : Type*} [Fintype B] {Om : Set (B → ℝ)}

/-- the open cone over the ball of radius `d` around `y` -/
def Cb (y : B → ℝ) (d : ℝ) : Set (B → ℝ) := {v | ∃ l : ℝ, 0 < l ∧ ‖l • v - y‖ < d}

theorem mem_Cb {y v : B → ℝ} {d κ : ℝ} (hκ : 0 < κ) (hv : ‖v‖ < d) : κ • (y + v) ∈ Cb y d :=
  ⟨κ⁻¹, inv_pos.2 hκ, by rwa [smul_smul, inv_mul_cancel₀ hκ.ne', one_smul, add_sub_cancel_left]⟩

theorem Cb_cone (y : B → ℝ) (d : ℝ) : PosCone (Cb y d) := fun a ha v ⟨l, hl, h⟩ => ⟨l * a⁻¹, by positivity, by rwa [smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]⟩

theorem Cb_open' {γ : ℝ → B → ℝ} (hγ : Continuous γ) (d : ℝ) : IsOpen {q : ℝ × (B → ℝ) | q.2 ∈ Cb (γ q.1) d} := by
  have h : {q : ℝ × (B → ℝ) | q.2 ∈ Cb (γ q.1) d} = ⋃ l ∈ Ioi (0 : ℝ), {q : ℝ × (B → ℝ) | ‖l • q.2 - γ q.1‖ < d} := by
    ext q; simp [Cb]
  rw [h]
  exact isOpen_biUnion fun l _ => isOpen_lt (by fun_prop) continuous_const

theorem Cb_open (y : B → ℝ) (d : ℝ) : IsOpen (Cb y d) := (Cb_open' (γ := fun _ => y) continuous_const d).preimage (Continuous.prodMk_right (0 : ℝ))

theorem Cb_conn (y : B → ℝ) (d : ℝ) : IsPreconnected (Cb y d) := by
  have h : Cb y d = (fun q : ℝ × (B → ℝ) => q.1 • q.2) '' (Ioi 0 ×ˢ Metric.ball y d) := by
    ext v
    constructor
    · rintro ⟨l, hl, h⟩
      exact ⟨(l⁻¹, l • v), ⟨inv_pos.2 hl, by rwa [Metric.mem_ball, dist_eq_norm]⟩, by show l⁻¹ • l • v = v; rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]⟩
    · rintro ⟨⟨a, x⟩, ⟨ha, hx⟩, rfl⟩
      have ha' : (0 : ℝ) < a := ha
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact ⟨a⁻¹, inv_pos.2 ha', by show ‖a⁻¹ • a • x - y‖ < d; rwa [smul_smul, inv_mul_cancel₀ ha'.ne', one_smul]⟩
  rw [h]
  exact (isPreconnected_Ioi.prod (convex_ball y d).isPreconnected).image _ (by fun_prop)

theorem Cb_mono {y y' : B → ℝ} {d d' : ℝ} (h : ‖y - y'‖ + d ≤ d') : Cb y d ⊆ Cb y' d' := fun v ⟨l, hl, hv⟩ => ⟨l, hl, by
  have : l • v - y' = (l • v - y) + (y - y') := by abel
  rw [this]
  calc _ ≤ _ := norm_add_le _ _
    _ < d' := by linarith⟩

theorem self_Cb (y : B → ℝ) {d : ℝ} (hd : 0 < d) : y ∈ Cb y d := ⟨1, one_pos, by simpa using hd⟩

/-- weights: a positive weight `ρ` and a small vector `w` such that `ρ (γ - w)` has mean value 0 -/
theorem weight_ex {γ : ℝ → B → ℝ} (hγ : Continuous γ) (hb : ∃ C : ℝ, ∀ s, ‖γ s‖ ≤ C) {ι : Type} {T : Finset ι} {l t : ι → ℝ} (h1 : ∀ i ∈ T, 0 ≤ l i) (h2 : ∑ i ∈ T, l i = 1) (h3 : ∀ i ∈ T, t i ∈ Icc (-1 : ℝ) 1)
    (h4 : ∑ i ∈ T, l i • γ (t i) = 0) {d : ℝ} (hd : 0 < d) : ∃ (ρ : ℝ → ℝ) (w : B → ℝ), Continuous ρ ∧ (∀ s, 0 < ρ s) ∧ ‖w‖ < d ∧ mn (fun s => ρ s • (γ s - w)) = 0 := by
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ s, ‖γ s‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb
    exact ⟨max C 1, by positivity, fun s => (hC s).trans (le_max_left _ _)⟩
  set om := d / 4 with hom
  have hom0 : 0 < om := by positivity
  let g : ι → ℝ → ℝ := fun i s => max (om - ‖γ s - γ (t i)‖) 0
  have hg : ∀ i, Continuous (g i) := fun i => by simp only [g]; fun_prop
  have hg0 : ∀ i s, 0 ≤ g i s := fun i s => le_max_right _ _
  have hgp : ∀ i ∈ T, 0 < mn (g i) := fun i hi => mn_pos (hg i) (hg0 i) (h3 i hi) (by simp [g, hom0])
  let ps : ι → ℝ → ℝ := fun i s => (mn (g i))⁻¹ * g i s
  have hps : ∀ i, Continuous (ps i) := fun i => continuous_const.mul (hg i)
  have hps0 : ∀ i ∈ T, ∀ s, 0 ≤ ps i s := fun i hi s => mul_nonneg (inv_nonneg.2 (hgp i hi).le) (hg0 i s)
  have hps1 : ∀ i ∈ T, mn (ps i) = 1 := fun i hi => by
    have := mn_smul (mn (g i))⁻¹ (g i)
    simp only [smul_eq_mul] at this
    exact this.trans (inv_mul_cancel₀ (hgp i hi).ne')
  have hap : ∀ i ∈ T, ‖mn (fun s => ps i s • γ s) - γ (t i)‖ ≤ om := fun i hi => by
    have e1 : mn (fun s => ps i s • γ s) = mn (fun s => ps i s • (γ s - γ (t i))) + γ (t i) := by
      have e2 : mn (fun s => ps i s • γ (t i)) = γ (t i) := by
        have := mn_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (γ (t i))) (hps i)
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at this
        rw [this, hps1 i hi, one_smul]
      have c1 : Continuous fun s => ps i s • (γ s - γ (t i)) := (hps i).smul (hγ.sub continuous_const)
      have c2 : Continuous fun s => ps i s • γ (t i) := (hps i).smul continuous_const
      refine Eq.trans ?_ ((mn_add c1 c2).trans (congrArg _ e2))
      congr 1; funext s; rw [← smul_add, sub_add_cancel]
    rw [e1, add_sub_cancel_right]
    have e3 : ‖mn (fun s => ps i s • (γ s - γ (t i)))‖ ≤ mn (fun s => ps i s * om) := by
      refine norm_circleAverage_le_circleAverage_norm.trans (mn_mono ((hps i).smul (hγ.sub continuous_const)).norm ((hps i).mul continuous_const) fun s _ => ?_)
      show ‖ps i s • (γ s - γ (t i))‖ ≤ ps i s * om
      rw [norm_smul, Real.norm_of_nonneg (hps0 i hi s)]
      rcases le_total ‖γ s - γ (t i)‖ om with h | h
      · exact mul_le_mul_of_nonneg_left h (hps0 i hi s)
      · have : ps i s = 0 := by simp only [ps, g]; rw [max_eq_right (by linarith), mul_zero]
        rw [this, zero_mul, zero_mul]
    refine e3.trans (le_of_eq ?_)
    have e4 := mn_smul om (ps i)
    simp only [smul_eq_mul] at e4
    simp only [mul_comm _ om]
    rw [e4, hps1 i hi, mul_one]
  set de := d / (4 * C) with hde
  have hde0 : 0 < de := by positivity
  let ρ : ℝ → ℝ := fun s => de + ∑ i ∈ T, l i * ps i s
  have hρ : Continuous ρ := by simp only [ρ]; fun_prop
  have hρ0 : ∀ s, 0 < ρ s := fun s => add_pos_of_pos_of_nonneg hde0 (Finset.sum_nonneg fun i hi => mul_nonneg (h1 i hi) (hps0 i hi s))
  have hρ1 : mn ρ = de + 1 := by
    simp only [ρ]
    have c1 : ∀ i ∈ T, Continuous fun s => l i * ps i s := fun i _ => continuous_const.mul (hps i)
    rw [mn_add continuous_const (by fun_prop), mn_const, mn_sum _ c1]
    congr 1
    rw [← h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := mn_smul (l i) (ps i)
    simp only [smul_eq_mul] at this
    rw [this, hps1 i hi, mul_one]
  set v := mn (fun s => ρ s • γ s) with hv
  have hv1 : v = de • mn γ + ∑ i ∈ T, l i • mn (fun s => ps i s • γ s) := by
    have e1 : (fun s => ρ s • γ s) = fun s => de • γ s + ∑ i ∈ T, l i • (ps i s • γ s) := by
      funext s; simp only [ρ]; rw [add_smul, Finset.sum_smul]; simp only [mul_smul]
    have c1 : Continuous fun s => de • γ s := hγ.const_smul de
    have c2 : ∀ i ∈ T, Continuous fun s => l i • (ps i s • γ s) := fun i _ => ((hps i).smul hγ).const_smul (l i)
    rw [hv, e1, mn_add c1 (continuous_finsetSum _ c2), mn_smul, mn_sum _ c2]
    simp only [mn_smul]
  have hv2 : ‖v‖ ≤ d / 2 := by
    have e1 : v = de • mn γ + ∑ i ∈ T, l i • (mn (fun s => ps i s • γ s) - γ (t i)) := by
      rw [hv1]; simp only [smul_sub]; rw [Finset.sum_sub_distrib, h4, sub_zero]
    rw [e1]
    have e2 : ‖de • mn γ‖ ≤ d / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hde0.le]
      calc de * ‖mn γ‖ ≤ de * C := mul_le_mul_of_nonneg_left (mn_norm hγ fun s _ => hC s) hde0.le
        _ = d / 4 := by rw [hde]; field_simp
    have e3 : ‖∑ i ∈ T, l i • (mn (fun s => ps i s • γ s) - γ (t i))‖ ≤ d / 4 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ T, ‖l i • (mn (fun s => ps i s • γ s) - γ (t i))‖ ≤ ∑ i ∈ T, l i * om := Finset.sum_le_sum fun i hi => by
            rw [norm_smul, Real.norm_of_nonneg (h1 i hi)]; exact mul_le_mul_of_nonneg_left (hap i hi) (h1 i hi)
        _ = d / 4 := by rw [← Finset.sum_mul, h2, one_mul]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ d / 2 := by linarith
  refine ⟨ρ, (de + 1)⁻¹ • v, hρ, hρ0, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (de + 1)⁻¹ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) (norm_nonneg _)
      _ < d := by linarith
  · have e1 : (fun s => ρ s • (γ s - (de + 1)⁻¹ • v)) = fun s => ρ s • γ s + ρ s • (-((de + 1)⁻¹ • v)) := by funext s; rw [← smul_add, sub_eq_add_neg]
    have e2 : mn (fun s => ρ s • (-((de + 1)⁻¹ • v))) = -v := by
      have := mn_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (-((de + 1)⁻¹ • v))) hρ
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at this
      rw [this, hρ1, smul_neg, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    have c1 : Continuous fun s => ρ s • γ s := hρ.smul hγ
    have c2 : Continuous fun s => ρ s • (-((de + 1)⁻¹ • v)) := hρ.smul continuous_const
    rw [e1, mn_add c1 c2, e2, ← hv, add_neg_cancel]

end Path

end Part2

section Part3

open Topology Filter Set Real

section Fam

open Polynomial

variable {B : Type*} [Fintype B] {Om : Set (B → ℝ)}

theorem mn_apply {g : ℝ → B → ℝ} (hg : Continuous g) (j : B) : mn g j = mn fun t => g t j := (mn_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : B => ℝ) j) hg).symm

theorem poly_cont (P : B → ℝ[X]) : Continuous fun t j => (P j).eval t := continuous_pi fun j => (P j).continuous

/-- polynomial approximation of a path in `ℝ^n` -/
theorem poly_near {g : ℝ → B → ℝ} (hg : Continuous g) {e : ℝ} (he : 0 < e) : ∃ P : B → ℝ[X], ∀ t ∈ Icc (-1 : ℝ) 1, ‖(fun j => (P j).eval t) - g t‖ ≤ e := by
  choose P hP using fun j => exists_polynomial_near_of_continuousOn (-1) 1 (fun t => g t j) ((continuous_apply j).comp hg).continuousOn e he
  exact ⟨P, fun t ht => (pi_norm_le_iff_of_nonneg he.le).2 fun j => (hP j t ht).le⟩

/-- **PART A, with the data for the discs**, along a path `γ` that is constant for `t ≥ 0` and has 0 as a convex combination of its values: two polynomial paths `P₁`, `P₂` such that all paths `(1-σ) P₁ + σ P₂` are at the time `t` in the cone over the ball
of radius `d` around `γ(t)`, the mean value of `P₁(1 - s(1-t))` is in the cone over the ball around `γ(0)` for all `s`, and the mean value of `P₂` is 0 -/
theorem two_paths {γ : ℝ → B → ℝ} (hγ : Continuous γ) (hb : ∃ C : ℝ, ∀ s, ‖γ s‖ ≤ C) (hcon : ∀ t, 0 ≤ t → γ t = γ 0) {ι : Type} {T : Finset ι} {l t : ι → ℝ} (h1 : ∀ i ∈ T, 0 ≤ l i) (h2 : ∑ i ∈ T, l i = 1)
    (h3 : ∀ i ∈ T, t i ∈ Icc (-1 : ℝ) 1) (h4 : ∑ i ∈ T, l i • γ (t i) = 0) {d : ℝ} (hd : 0 < d) :
    ∃ P₁ P₂ : B → ℝ[X], (∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (fun j => (1 - σ) * (P₁ j).eval t + σ * (P₂ j).eval t) ∈ Cb (γ t) d) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (fun j => mn fun t => (P₁ j).eval (1 - s * (1 - t))) ∈ Cb (γ 0) d) ∧ ∀ j, (mn fun t => (P₂ j).eval t) = 0 := by
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ s, ‖γ s‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb
    exact ⟨max C 1, by positivity, fun s => (hC s).trans (le_max_left _ _)⟩
  obtain ⟨ρ, w, hρ, hρ0, hw, hρw⟩ := weight_ex hγ hb h1 h2 h3 h4 hd
  let pl : ℝ → ℝ := fun t => max t 0
  have hpl : Continuous pl := by simp only [pl]; fun_prop
  have hpl0 : ∀ t, 0 ≤ pl t := fun t => le_max_right _ _
  have hm0 : 0 < mn pl := mn_pos hpl hpl0 (t := 1) ⟨by norm_num, le_rfl⟩ (by simp [pl])
  set R := 2 * (C + 1) / (mn pl * d) with hR
  have hR0 : 0 < R := by positivity
  let g₁ : ℝ → B → ℝ := fun s => (1 + R * pl s) • γ s
  let g₂ : ℝ → B → ℝ := fun s => ρ s • (γ s - w)
  have hg₁ : Continuous g₁ := by simp only [g₁]; fun_prop
  have hg₂ : Continuous g₂ := by simp only [g₂]; fun_prop
  let G : ℝ × ℝ → B → ℝ := fun q => (1 - q.1) • g₁ q.2 + q.1 • g₂ q.2
  have hG : Continuous G := by simp only [G]; fun_prop
  have hmix : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t, G (σ, t) ∈ Cb (γ t) d := fun σ hσ t => by
    set κ := (1 - σ) * (1 + R * pl t) + σ * ρ t with hκ
    have a1 : 0 < 1 + R * pl t := by have := hpl0 t; positivity
    have a2 : 0 ≤ (1 - σ) * (1 + R * pl t) := mul_nonneg (by linarith [hσ.2]) a1.le
    have a3 : 0 ≤ σ * ρ t := mul_nonneg hσ.1 (hρ0 t).le
    have hκ0 : 0 < κ := by
      rcases hσ.1.eq_or_lt with h | h
      · rw [hκ, ← h]; simpa using a1
      · exact add_pos_of_nonneg_of_pos a2 (mul_pos h (hρ0 t))
    have e1 : G (σ, t) = κ • (γ t - (σ * ρ t / κ) • w) := by
      have : κ * (σ * ρ t / κ) = σ * ρ t := mul_div_cancel₀ _ hκ0.ne'
      rw [smul_sub, smul_smul, this]
      simp only [G, g₁, g₂, hκ]; module
    rw [e1]
    rw [sub_eq_add_neg]
    refine mem_Cb hκ0 ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg a3 hκ0.le)]
    calc _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ((div_le_one hκ0).2 (by linarith)) (norm_nonneg _)
      _ < d := by linarith
  have hG' : Continuous fun q : ℝ × ℝ => (q.2, G q) := continuous_snd.prodMk hG
  obtain ⟨ε, hε, hε'⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) |>.image hG').exists_thickening_subset_open (Cb_open' hγ d) (by
    rintro _ ⟨⟨σ, t⟩, ⟨h5, h6⟩, rfl⟩; exact hmix σ h5 t)
  have hεO : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ y, ‖y - G (σ, t)‖ < ε → y ∈ Cb (γ t) d := fun σ hσ t ht y h => by
    refine @hε' (t, y) (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ (⟨hσ, ht⟩ : (σ, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), ?_⟩)
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_lt hε h
  set e := min (ε / 3) 1 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ ε / 3 := min_le_left _ _
  obtain ⟨P₁, hP₁⟩ := poly_near hg₁ he0
  obtain ⟨P₃, hP₃⟩ := poly_near hg₂ he0
  let v : B → ℝ := mn fun t j => (P₃ j).eval t
  have hv : ‖v‖ ≤ e := by
    have e1 : v = mn fun t => (fun j => (P₃ j).eval t) - g₂ t := by
      have c1 : Continuous fun t => (fun j => (P₃ j).eval t) - g₂ t := (poly_cont P₃).sub hg₂
      have := mn_add c1 hg₂
      simp only [sub_add_cancel] at this
      show mn _ = _
      rw [this, show mn g₂ = 0 from hρw, add_zero]
    rw [e1]
    exact mn_norm ((poly_cont P₃).sub hg₂) hP₃
  refine ⟨P₁, fun j => P₃ j - Polynomial.C (v j), fun σ hσ t ht => ?_, fun s hs' => ?_, fun j => ?_⟩
  · refine hεO σ hσ t ht _ ?_
    have e1 : (fun j => (1 - σ) * (P₁ j).eval t + σ * (P₃ j - Polynomial.C (v j)).eval t) - G (σ, t) = (1 - σ) • ((fun j => (P₁ j).eval t) - g₁ t) + σ • (((fun j => (P₃ j).eval t) - g₂ t) - v) := by
      funext j
      simp only [G, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_sub, Polynomial.eval_C]; ring
    rw [e1]
    have e2 : ‖(1 - σ) • ((fun j => (P₁ j).eval t) - g₁ t)‖ ≤ (1 - σ) * e := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hσ.2])]; exact mul_le_mul_of_nonneg_left (hP₁ t ht) (by linarith [hσ.2])
    have e3 : ‖σ • (((fun j => (P₃ j).eval t) - g₂ t) - v)‖ ≤ σ * (2 * e) := by
      rw [norm_smul, Real.norm_of_nonneg hσ.1]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hP₃ t ht])) hσ.1
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ (1 - σ) * e + σ * (2 * e) := add_le_add e2 e3
      _ < ε := by nlinarith [hσ.1, hσ.2]
  ·
    let u : ℝ → ℝ := fun t => 1 - s * (1 - t)
    have hu : Continuous u := by simp only [u]; fun_prop
    have hu1 : ∀ t ∈ Icc (-1 : ℝ) 1, u t ∈ Icc (-1 : ℝ) 1 := fun t ht => ⟨by simp only [u]; nlinarith [hs'.1, hs'.2, ht.1, ht.2], by simp only [u]; nlinarith [hs'.1, ht.2]⟩
    have hu2 : ∀ t ∈ Icc (-1 : ℝ) 1, pl t ≤ pl (u t) := fun t ht => max_le_max (by simp only [u]; nlinarith [hs'.1, hs'.2, ht.2]) le_rfl
    let r : ℝ → B → ℝ := fun t => γ (u t) + ((fun j => (P₁ j).eval (u t)) - g₁ (u t))
    have hr : Continuous r := (hγ.comp hu).add (((poly_cont P₁).comp hu).sub (hg₁.comp hu))
    have hr1 : ‖mn r‖ ≤ C + 1 := mn_norm hr fun t ht => (norm_add_le _ _).trans (add_le_add (hC _) ((hP₁ _ (hu1 t ht)).trans (min_le_right _ _)))
    have hplu : Continuous fun t => pl (u t) := hpl.comp hu
    set κ := R * mn (fun t => pl (u t)) with hκ
    have hκ1 : 2 * (C + 1) / d ≤ κ := by
      have a1 : 2 * (C + 1) / d = R * mn pl := by rw [hR]; field_simp
      rw [a1]; exact mul_le_mul_of_nonneg_left (mn_mono hpl hplu hu2) hR0.le
    have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ1
    have e1 : (fun j => mn fun t => (P₁ j).eval (1 - s * (1 - t))) = κ • (γ 0 + κ⁻¹ • mn r) := by
      have c1 : Continuous fun t => (R * pl (u t)) • γ 0 := by fun_prop
      have a1 : (fun t j => (P₁ j).eval (u t)) = fun t => (R * pl (u t)) • γ 0 + r t := by
        funext t
        have a2 : (R * pl (u t)) • γ (u t) = (R * pl (u t)) • γ 0 := by
          rcases le_total 0 (u t) with h | h
          · rw [hcon _ h]
          · rw [show pl (u t) = 0 from max_eq_right h]; simp
        rw [← a2]; simp only [r, g₁]; module
      have a3 : mn (fun t => (R * pl (u t)) • γ 0) = κ • γ 0 := by
        have b1 := mn_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (γ 0)) (g := fun t => R * pl (u t)) (by fun_prop)
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at b1
        have b2 := mn_smul R fun t => pl (u t)
        simp only [smul_eq_mul] at b2
        rw [b1, b2]
      have a4 : (fun j => mn fun t => (P₁ j).eval (1 - s * (1 - t))) = mn fun t j => (P₁ j).eval (u t) := by
        funext j; exact (mn_apply ((poly_cont P₁).comp hu) j).symm
      rw [a4, a1, mn_add c1 hr, a3, smul_add, smul_smul, mul_inv_cancel₀ hκ0.ne', one_smul]
    rw [e1]
    refine mem_Cb hκ0 ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hκ0.le)]
    calc κ⁻¹ * ‖mn r‖ ≤ κ⁻¹ * (C + 1) := mul_le_mul_of_nonneg_left hr1 (inv_nonneg.2 hκ0.le)
      _ < d := by
        rw [inv_mul_lt_iff₀ hκ0]
        have := (div_le_iff₀ hd).1 hκ1
        linarith
  · have e1 : (fun t => (P₃ j - Polynomial.C (v j)).eval t) = fun t => (P₃ j).eval t + (-(v j)) := by funext t; simp [sub_eq_add_neg]
    rw [e1, mn_add (P₃ j).continuous continuous_const, mn_const, ← mn_apply (poly_cont P₃) j]
    exact add_neg_cancel _

/-- **THE FAMILY OF DISCS** `A(τ, ·)`, `0 ≤ τ ≤ 1`, along the path `γ`: at a boundary point `z` the disc belongs to the time `U(τ, z)` of the path, and the real part of `A(τ, z)` is in the cone over the ball around `γ(U(τ, z))`; the disc for `τ = 0` is one point and belongs to the time 1;
the centre is a real point of the cone over the ball around `γ(1)` for `τ < 1` and 0 for `τ = 1` -/
theorem discs {γ : ℝ → B → ℝ} (hγ : Continuous γ) (hb : ∃ C : ℝ, ∀ s, ‖γ s‖ ≤ C) (hcon : ∀ t, 0 ≤ t → γ t = γ 0) {ι : Type} {T : Finset ι} {l t : ι → ℝ} (h1 : ∀ i ∈ T, 0 ≤ l i) (h2 : ∑ i ∈ T, l i = 1)
    (h3 : ∀ i ∈ T, t i ∈ Icc (-1 : ℝ) 1) (h4 : ∑ i ∈ T, l i • γ (t i) = 0) {d : ℝ} (hd : 0 < d) :
    ∃ (A : ℝ × ℂ → B → ℂ) (U : ℝ × ℂ → ℝ), Continuous A ∧ Continuous U ∧ (∀ τ, Differentiable ℂ fun z => A (τ, z)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → U (τ, z) ∈ Icc (-1 : ℝ) 1 ∧ (fun j => (A (τ, z) j).re) ∈ Cb (γ (U (τ, z))) d) ∧ (∀ z, U (0, z) = 1) ∧
      (∀ z, A (0, z) = A (0, 0)) ∧ (∀ τ ∈ Ico (0 : ℝ) 1, ∃ y ∈ Cb (γ 1) d, A (τ, 0) = fun j => (y j : ℂ)) ∧ A (1, 0) = 0 := by
  have h01 : γ 1 = γ 0 := hcon 1 zero_le_one
  obtain ⟨P₁, P₂, h1, h2, h3⟩ := two_paths hγ hb hcon h1 h2 h3 h4 hd
  rw [← h01] at h2
  choose A₁ a1 a2 a3 a4 a5 using fun j => poly_disc (P₁ j)
  choose A₂ b1 b2 b3 b4 b5 using fun j => poly_disc (P₂ j)
  let s : ℝ → ℝ := fun τ => min (2 * τ) 1
  let σ : ℝ → ℝ := fun τ => max (2 * τ - 1) 0
  have hs' : Continuous s := by simp only [s]; fun_prop
  have hσ' : Continuous σ := by simp only [σ]; fun_prop
  have hs1 : ∀ τ ∈ Icc (0 : ℝ) 1, s τ ∈ Icc (0 : ℝ) 1 := fun τ h => ⟨le_min (by linarith [h.1]) zero_le_one, min_le_right _ _⟩
  have hσ1 : ∀ τ ∈ Icc (0 : ℝ) 1, σ τ ∈ Icc (0 : ℝ) 1 := fun τ h => ⟨le_max_right _ _, max_le (by linarith [h.2]) zero_le_one⟩
  let A : ℝ × ℂ → B → ℂ := fun q j => ((1 - σ q.1 : ℝ) : ℂ) * A₁ j (s q.1, q.2) + ((σ q.1 : ℝ) : ℂ) * A₂ j (s q.1, q.2)
  have hA0 : ∀ τ j, A (τ, 0) j = (((1 - σ τ) * (mn fun t => (P₁ j).eval (1 - s τ * (1 - t))) + σ τ * (mn fun t => (P₂ j).eval (1 - s τ * (1 - t))) : ℝ) : ℂ) := fun τ j => by
    simp only [A]; rw [a5, b5]; push_cast; rfl
  have hhalf : ∀ τ, 1 / 2 ≤ τ → ∀ j, (mn fun t => (P₂ j).eval (1 - s τ * (1 - t))) = 0 := fun τ h j => by
    have : s τ = 1 := min_eq_right (by linarith)
    rw [this, ← h3 j]; congr 1; funext t; congr 1; ring
  refine ⟨A, fun q => 1 - s q.1 * (1 - q.2.re), ?_, by fun_prop, fun τ => ?_, fun τ hτ z hz => ?_, fun z => by simp [s], fun z => ?_, fun τ hτ => ?_, ?_⟩
  · refine continuous_pi fun j => ?_
    have := a1 j; have := b1 j
    simp only [A]; fun_prop
  · refine differentiable_pi.2 fun j => ?_
    exact Differentiable.fun_add ((a2 j (s τ)).const_mul ((1 - σ τ : ℝ) : ℂ)) ((b2 j (s τ)).const_mul ((σ τ : ℝ) : ℂ))
  · have hu : 1 - s τ * (1 - z.re) ∈ Icc (-1 : ℝ) 1 := by
      have h4 := hs1 τ hτ
      have h5 := re_mem hz
      exact ⟨by nlinarith [h4.1, h4.2, h5.1, h5.2], by nlinarith [h4.1, h5.2]⟩
    refine ⟨hu, ?_⟩
    have h6 : (fun j => (A (τ, z) j).re) = fun j => (1 - σ τ) * (P₁ j).eval (1 - s τ * (1 - z.re)) + σ τ * (P₂ j).eval (1 - s τ * (1 - z.re)) := funext fun j => ?_
    · rw [h6]; exact h1 (σ τ) (hσ1 τ hτ) _ hu
    simp only [A]
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, a3 j _ z hz, b3 j _ z hz]
  · funext j
    have e1 : s 0 = 0 := by simp [s]
    simp only [A]
    rw [e1, a4 j z, b4 j z]
  · rcases le_total τ (1 / 2) with h | h
    · refine ⟨_, h2 (s τ) (hs1 τ ⟨hτ.1, hτ.2.le⟩), ?_⟩
      funext j
      rw [hA0, show σ τ = 0 from max_eq_right (by linarith)]
      simp
    · refine ⟨_, Cb_cone _ _ (1 - σ τ) ?_ _ (h2 (s τ) (hs1 τ ⟨hτ.1, hτ.2.le⟩)), ?_⟩
      · have : σ τ = 2 * τ - 1 := max_eq_left (by linarith)
        rw [this]; linarith [hτ.2]
      · funext j
        rw [hA0, hhalf τ h j]
        simp
  · funext j
    rw [hA0, hhalf 1 (by norm_num) j, show σ 1 = 1 from (max_eq_left (by norm_num)).trans (by norm_num)]
    simp

end Fam

end Part3

section Part4

open Topology Filter Set

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open REDUCE (TFrame)

open CLCROSS (FlatOn)

open CLMAXI (IsFrame rv rv_emb ev_iff frame_inv frame_an frame_ev)

open CLJOIN (IsRLift IsLift IsFlatStr FrW)

section Flat

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {f f' : (B → ℂ) → Orb cs} {p : B → ℂ} {e : Reg cs} {g g' : (B → ℂ) → B → ℂ}

/-- `W` carries frames to frames -/
theorem frame_smul (w : W) (h : IsFrame cs χ g (w • e)) : IsFrame cs χ (fun z => g (CLHREAL.wC cs w z)) e := by
  have h0 : vc cs (w • e).1 = CLHREAL.wC cs w (vc cs e.1) := (CLHREAL.wC_vc cs w e.1).symm
  have h1 := frame_an h
  obtain ⟨h2, a, ha⟩ := h
  rw [h0] at h1 ha
  refine ⟨fun i => CLHREAL.sol_act cs χ w (f := fun z => g z i) (by rw [← h0]; exact h2 i), ?_⟩
  let L : (B → ℂ) ≃L[ℂ] (B → ℂ) := ContinuousLinearEquiv.equivOfInverse (CLHREAL.wC cs w) (CLHREAL.wC cs w⁻¹) (CLHREAL.wC_inv cs w) (CLHREAL.wC_inv' cs w)
  refine ⟨L.trans a, ?_⟩
  have h3 : HasFDerivAt (fun z => g (CLHREAL.wC cs w z)) (fderiv ℂ g (CLHREAL.wC cs w (vc cs e.1)) ∘L CLHREAL.wC cs w) (vc cs e.1) :=
    h1.differentiableAt.hasFDerivAt.comp _ (CLHREAL.wC cs w).hasFDerivAt
  rw [h3.fderiv, ← ha]; rfl

/-- a frame for one lift of the value gives a frame for each lift -/
theorem tframe_all (h : TFrame cs χ f p e g) {e₁ : Reg cs} (h₁ : f p = oc cs e₁) : ∃ g₁, TFrame cs χ f p e₁ g₁ := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨w, hw⟩ := (oc_eq cs).1 (h1.symm.trans h₁)
  have hw' : e = w • e₁ := Subtype.ext hw.symm
  subst hw'
  refine ⟨fun z => g (CLHREAL.wC cs w z), h₁, frame_smul w h2, ?_⟩
  have h4 : Tendsto (fun q : (B → ℂ) × Reg cs => (q.1, w • q.2)) (𝓝 (p, e₁)) (𝓝 (p, w • e₁)) :=
    (continuous_fst.prodMk ((continuous_const_smul w).comp continuous_snd)).tendsto (p, e₁)
  filter_upwards [h4.eventually h3] with q h5 h6
  have h7 : oc cs (w • q.2) = oc cs q.2 := (oc_eq cs).2 ⟨w, rfl⟩
  have h8 := h5 (h6.trans h7.symm)
  rwa [show vc cs (w • q.2).1 = CLHREAL.wC cs w (vc cs q.2.1) from (CLHREAL.wC_vc cs w q.2.1).symm] at h8

theorem tframe_ev (h : TFrame cs χ f p e g) : ∀ᶠ q : (B → ℂ) × Reg cs in 𝓝 (p, e), f q.1 = oc cs q.2 → TFrame cs χ f q.1 q.2 g := by
  filter_upwards [h.2.2.eventually_nhds, (continuous_snd.tendsto (p, e)).eventually (frame_ev h.2.1)] with q h1 h2 h3
  exact ⟨h3, h2, h1⟩

theorem tframe_val (h : TFrame cs χ f p e g) : g (vc cs e.1) = p := h.2.2.self_of_nhds h.1

theorem vc_cont : Continuous fun e : Reg cs => vc cs e.1 := (rv_emb (cs := cs)).continuous

/-- the frame is the local inverse of the map: `f(g(e')) = [e']` near `e` -/
theorem tframe_inv (h : TFrame cs χ f p e g) (hc : ContinuousAt f p) : ∀ᶠ e' : Reg cs in 𝓝 e, f (g (vc cs e'.1)) = oc cs e' := by
  have h0 := tframe_val h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨H, hH1, hH2⟩ := frame_inv h2
  rw [nhds_prod_eq, eventually_prod_iff] at h3
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := h3
  have hU : ∀ᶠ e' in 𝓝 e, p2 e' ∧ rv cs e' ∈ H.source := hp2.and (ev_iff.2 (H.open_source.mem_nhds hH1))
  have h4 : ∀ᶠ u in 𝓝 (oc cs e), ∃ e', (p2 e' ∧ rv cs e' ∈ H.source) ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds hU
  have h5 : ∀ᶠ p' in 𝓝 p, p1 p' ∧ ∃ e', (p2 e' ∧ rv cs e' ∈ H.source) ∧ oc cs e' = f p' := hp1.and (hc.eventually (by rw [h1]; exact h4))
  have h6 : Tendsto (fun e' : Reg cs => g (vc cs e'.1)) (𝓝 e) (𝓝 p) := by
    have := (frame_an h2).continuousAt.tendsto.comp (vc_cont.tendsto e)
    rwa [h0] at this
  filter_upwards [hU, h6.eventually h5] with e' h7 h8
  obtain ⟨h9, e'', h10, h11⟩ := h8
  have h12 : g (vc cs e''.1) = g (vc cs e'.1) := hp h9 h10.1 h11.symm
  have h13 : e'' = e' := rv_emb.injective (H.injOn h10.2 h7.2 (by rw [hH2, hH2]; exact h12))
  rw [← h11, h13]

/-- the germ of the frame is unique -/
theorem tframe_germ (h : TFrame cs χ f p e g) (h' : TFrame cs χ f p e g') (hc : ContinuousAt f p) : g =ᶠ[𝓝 (vc cs e.1)] g' := by
  refine ev_iff.1 ?_
  have h6 : Tendsto (fun e' : Reg cs => (g (vc cs e'.1), e')) (𝓝 e) (𝓝 (p, e)) := by
    have := (frame_an h.2.1).continuousAt.tendsto.comp (vc_cont.tendsto e)
    rw [tframe_val h] at this
    exact this.prodMk_nhds tendsto_id
  filter_upwards [tframe_inv h hc, h6.eventually h'.2.2] with e' h1 h2
  exact (h2 h1).symm

open Classical in
/-- the derivative of the frame of `f` at the lift `e` of `f(p)` -/
noncomputable def Fd (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : (B → ℂ) → Orb cs) (p : B → ℂ) (e : Reg cs) : (B → ℂ) →L[ℂ] (B → ℂ) :=
  if h : ∃ g, TFrame cs χ f p e g then fderiv ℂ h.choose (vc cs e.1) else 0

theorem Fd_eq (h : TFrame cs χ f p e g) (hc : ContinuousAt f p) : Fd cs χ f p e = fderiv ℂ g (vc cs e.1) := by
  have h1 : ∃ g, TFrame cs χ f p e g := ⟨g, h⟩
  rw [Fd, dite_eq_left h1]
  exact (tframe_germ h1.choose_spec h hc).fderiv_eq

/-- a continuous lift of `f ∘ Q` is a flat lift of `Q`, with the derivatives of the frames of `f` -/
theorem lift_of_flat {D : Set (B → ℂ)} (hD : IsOpen D) (hf : FlatOn cs χ f D) {P : Type*} [TopologicalSpace P] {Q : P → B → ℂ} {S : Set P} {x : P → Reg cs} (hQ : ContinuousOn Q S) (hQD : ∀ q ∈ S, Q q ∈ D)
    (hx : ContinuousOn x S) (h : ∀ q ∈ S, f (Q q) = oc cs (x q)) : IsRLift cs χ Q S x fun q => Fd cs χ f (Q q) (x q) := fun q hq => by
  obtain ⟨g, hg⟩ := hf.2 _ (hQD q hq) _ (h q hq)
  refine ⟨hx q hq, g, hg.2.1, ?_⟩
  have h1 : Tendsto (fun q' => (Q q', x q')) (𝓝[S] q) (𝓝 (Q q, x q)) := (hQ q hq).tendsto.prodMk_nhds (hx q hq).tendsto
  filter_upwards [h1.eventually hg.2.2, h1.eventually (tframe_ev hg), self_mem_nhdsWithin] with q' h2 h3 h4
  exact ⟨h2 (h q' h4), (Fd_eq (h3 (h q' h4)) (hf.1.continuousAt (hD.mem_nhds (hQD q' h4)))).symm⟩

/-- two frames with the same derivative at one point have the same germ -/
theorem frame_eq_fd (hM : IsIrreducible M) (h : IsFrame cs χ g e) (h' : IsFrame cs χ g' e) (hd : fderiv ℂ g (vc cs e.1) = fderiv ℂ g' (vc cs e.1)) : g =ᶠ[𝓝 (vc cs e.1)] g' := by
  have h0 := (CLJOIN.frW_iff cs χ e g).2 h
  have h0' := (CLJOIN.frW_iff cs χ e g').2 h'
  obtain ⟨g₀, hg₀⟩ := (CLJOIN.flatW cs χ hM).2 _ ((CLJOIN.flatW cs χ hM).1 _ _ h0)
  obtain ⟨-, h1, h2, h3⟩ := hg₀.self_of_nhds
  obtain ⟨T, hT⟩ := (h3 g).1 h0
  obtain ⟨T', hT'⟩ := (h3 g').1 h0'
  have h4 : ∀ T : (B → ℂ) ≃L[ℂ] (B → ℂ), fderiv ℂ (fun w => T (g₀ w)) (vc cs e.1) = (T : (B → ℂ) →L[ℂ] (B → ℂ)) ∘L fderiv ℂ g₀ (vc cs e.1) := fun T =>
    ((T : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp _ h1.differentiableAt.hasFDerivAt).fderiv
  rw [hT.fderiv_eq, hT'.fderiv_eq, h4, h4] at hd
  have h5 : T = T' := ContinuousLinearEquiv.coe_injective (CLJOIN.equiv_ext h2 hd)
  subst h5
  exact hT.trans hT'.symm

/-- two flat maps with the same frame at one point are equal near this point -/
theorem germ_eq (h : TFrame cs χ f p e g) (h' : TFrame cs χ f' p e g') (hc : ContinuousAt f p) (hc' : ContinuousAt f' p) (hg : g =ᶠ[𝓝 (vc cs e.1)] g') : f =ᶠ[𝓝 p] f' := by
  obtain ⟨H, hH1, hH2⟩ := frame_inv h.2.1
  have h1 : map g (𝓝 (vc cs e.1)) = 𝓝 p := by
    have := H.map_nhds_eq hH1
    rw [show (H : (B → ℂ) → B → ℂ) = g from funext hH2, tframe_val h] at this
    exact this
  rw [EventuallyEq, ← h1, eventually_map]
  have h2 : ∀ᶠ e' : Reg cs in 𝓝 e, f (g (rv cs e')) = f' (g (rv cs e')) := by
    filter_upwards [tframe_inv h hc, tframe_inv h' hc', (ev_iff (p := fun z => g z = g' z)).2 hg] with e' h3 h4 h5
    rw [show g (rv cs e') = g (vc cs e'.1) from rfl, h3, show g (vc cs e'.1) = g' (vc cs e'.1) from h5, h4]
  exact ev_iff.1 h2

/-- a flat lift `X` of `Q` gives a flat map on an open set `O` along a section `ψ` of `Q` -/
theorem flat_of_lift (hM : IsIrreducible M) {P : Type*} [TopologicalSpace P] {Q : P → B → ℂ} {S : Set P} {X : P → Reg cs} {N : P → (B → ℂ) →L[ℂ] (B → ℂ)} (h : IsRLift cs χ Q S X N) {O : Set (B → ℂ)} (hO : IsOpen O)
    {ψ : (B → ℂ) → P} (hψ : ContinuousOn ψ O) (hψS : ∀ p ∈ O, ψ p ∈ S) (hψQ : ∀ p ∈ O, Q (ψ p) = p) :
    FlatOn cs χ (fun p => oc cs (X (ψ p))) O ∧ ∀ p ∈ O, ∃ g, TFrame cs χ (fun p => oc cs (X (ψ p))) p (X (ψ p)) g ∧ fderiv ℂ g (vc cs (X (ψ p)).1) = N (ψ p) ∧ ∀ᶠ q in 𝓝[S] (ψ p), g (vc cs (X q).1) = Q q := by
  have hXc : ContinuousOn (fun p => X (ψ p)) O := fun p hp => (h _ (hψS p hp)).1.comp (hψ p hp) hψS
  have hmain : ∀ p ∈ O, ∃ g, TFrame cs χ (fun p => oc cs (X (ψ p))) p (X (ψ p)) g ∧ fderiv ℂ g (vc cs (X (ψ p)).1) = N (ψ p) ∧ ∀ᶠ q in 𝓝[S] (ψ p), g (vc cs (X q).1) = Q q := fun p hp => by
    obtain ⟨-, g, hg, h1⟩ := h _ (hψS p hp)
    refine ⟨g, ⟨rfl, hg, ?_⟩, (h1.self_of_nhdsWithin (hψS p hp)).2, h1.mono fun _ h => h.1⟩
    obtain ⟨U, hU, hinj⟩ := CLCOVER.oc_inj (cs := cs) hM χ (X (ψ p))
    have h2 : ∀ᶠ p' in 𝓝 p, X (ψ p') ∈ U := (hXc.continuousAt (hO.mem_nhds hp)).eventually hU
    have h3 : ∀ᶠ p' in 𝓝 p, g (vc cs (X (ψ p')).1) = p' := by
      have h4 : Tendsto ψ (𝓝 p) (𝓝[S] ψ p) := by
        rw [← hO.nhdsWithin_eq hp]; exact (hψ p hp).tendsto_nhdsWithin hψS
      filter_upwards [h4.eventually h1, hO.mem_nhds hp] with p' h5 h6
      rw [h5.1, hψQ p' h6]
    have h7 : ∀ᶠ q : (B → ℂ) × Reg cs in 𝓝 (p, X (ψ p)), (X (ψ q.1) ∈ U ∧ g (vc cs (X (ψ q.1)).1) = q.1) ∧ q.2 ∈ U :=
      ((continuous_fst.tendsto (p, X (ψ p))).eventually (h2.and h3)).and ((continuous_snd.tendsto (p, X (ψ p))).eventually hU)
    filter_upwards [h7] with q h8 h9
    have h10 : X (ψ q.1) = q.2 := hinj h8.1.1 h8.2 h9
    rw [← h10]; exact h8.1.2
  refine ⟨⟨(oc_cont cs).comp_continuousOn hXc, fun p hp e he => ?_⟩, hmain⟩
  obtain ⟨g, hg, -⟩ := hmain p hp
  exact tframe_all hg he

end Flat

end Part4

section Part5

open Topology Filter Set

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open REDUCE (TFrame)

open CLCROSS (FlatOn)

open CLMAXI (IsFrame rv rv_emb ev_iff frame_inv frame_an frame_ev)

open CLJOIN (IsRLift IsLift IsFlatStr FrW Good)

section Conn

variable {B : Type} [Fintype B] {Om : Set (B → ℝ)}

/-- the imaginary part of a complex vector -/
def imv (p : B → ℂ) : B → ℝ := fun j => (p j).im

theorem imv_cont : Continuous (imv : (B → ℂ) → B → ℝ) := by unfold imv; fun_prop

/-- a real vector as a complex vector -/
def rcv (r : B → ℝ) : B → ℂ := fun j => (r j : ℂ)

theorem imv_le (r : B → ℝ) (p : B → ℂ) : ‖imv p‖ ≤ ‖p - rcv r‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
  have h1 : imv p j = ((p - rcv r) j).im := by simp [imv, rcv]
  rw [h1]
  exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm (p - rcv r) j)

/-- the one-sided piece `{p : |p - r| < ε, Im p ∈ Om}` -/
def Side (Om : Set (B → ℝ)) (r : B → ℝ) (ε : ℝ) : Set (B → ℂ) := {p | p ∈ Metric.ball (rcv r) ε ∧ imv p ∈ Om}

theorem side_open (ho : IsOpen Om) (r : B → ℝ) (ε : ℝ) : IsOpen (Side Om r ε) := Metric.isOpen_ball.inter (ho.preimage imv_cont)

theorem imv_smul (a : ℝ) (p : B → ℂ) : imv (a • p) = a • imv p := by funext j; simp [imv]

theorem imv_add_rcv (r : B → ℝ) (p : B → ℂ) : imv (rcv r + p) = imv p := by funext j; simp [imv, rcv]

theorem side_conn (hc : IsPreconnected Om) (hs : PosCone Om) (r : B → ℝ) {ε : ℝ} (hε : 0 < ε) : IsPreconnected (Side Om r ε) := by
  have h1 : IsPreconnected {z : B → ℂ | imv z ∈ Om} := by
    have h2 : {z : B → ℂ | imv z ∈ Om} = (fun q : (B → ℝ) × (B → ℝ) => fun j => (q.1 j : ℂ) + (q.2 j : ℂ) * Complex.I) '' (univ ×ˢ Om) := by
      ext z
      constructor
      · intro hz
        exact ⟨(fun j => (z j).re, imv z), ⟨mem_univ _, hz⟩, funext fun j => Complex.re_add_im (z j)⟩
      · rintro ⟨⟨a, y⟩, ⟨-, hy⟩, rfl⟩
        have : imv (fun j => (a j : ℂ) + (y j : ℂ) * Complex.I) = y := by funext j; simp [imv]
        show imv _ ∈ Om
        rw [this]; exact hy
    rw [h2]
    exact (isPreconnected_univ.prod hc).image _ (by fun_prop)
  let Ψ : (B → ℂ) → B → ℂ := fun z => rcv r + (ε / (1 + ‖z‖)) • z
  have hpos : ∀ z : B → ℂ, 0 < 1 + ‖z‖ := fun z => by positivity
  have hΨ : Continuous Ψ := by
    have : Continuous fun z : B → ℂ => ε / (1 + ‖z‖) := continuous_const.div (by fun_prop) fun z => (hpos z).ne'
    exact continuous_const.add (this.smul continuous_id)
  have h3 : Side Om r ε = Ψ '' {z | imv z ∈ Om} := by
    ext p
    constructor
    · rintro ⟨hp, hpi⟩
      rw [Metric.mem_ball, dist_eq_norm] at hp
      set u := p - rcv r with hu
      have hd : 0 < ε - ‖u‖ := by linarith
      refine ⟨(ε - ‖u‖)⁻¹ • u, ?_, ?_⟩
      · show imv _ ∈ Om
        rw [imv_smul]
        have : imv u = imv p := by rw [← imv_add_rcv r u, hu, add_sub_cancel]
        rw [this]; exact hs _ (inv_pos.2 hd) _ hpi
      · have h4 : 1 + ‖(ε - ‖u‖)⁻¹ • u‖ = ε / (ε - ‖u‖) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hd).le]; field_simp; ring
        show rcv r + (ε / (1 + ‖(ε - ‖u‖)⁻¹ • u‖)) • (ε - ‖u‖)⁻¹ • u = p
        rw [h4, smul_smul, div_div_cancel₀ hε.ne', mul_inv_cancel₀ hd.ne', one_smul, hu, add_sub_cancel]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        show ‖rcv r + _ - _‖ < ε
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_pos hε (hpos z)).le, div_mul_eq_mul_div, div_lt_iff₀ (hpos z)]
        nlinarith [norm_nonneg z]
      · show imv (rcv r + _) ∈ Om
        rw [imv_add_rcv, imv_smul]; exact hs _ (div_pos hε (hpos z)) _ hz
  rw [h3]
  exact h1.image _ hΨ.continuousOn

end Conn

section Disc

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the orbit map of the regular points is a covering map, because `W` is finite and acts freely -/
theorem oc_cov (hM : IsIrreducible M) (χ : Bicolouring cs) : IsCoveringMap (oc cs) := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget cs χ hM
  have hcov : IsQuotientCoveringMap (oc cs) W := by
    refine { toIsQuotientMap := (oc_quot cs).isQuotientMap, continuous_const_smul := fun g => continuous_const_smul g, apply_eq_iff_mem_orbit := fun {u v} => ?_, disjoint := fun e => ?_ }
    · rw [oc_eq]; exact ⟨fun ⟨g, h⟩ => ⟨g, Subtype.ext h⟩, fun ⟨g, h⟩ => ⟨g, congrArg Subtype.val h⟩⟩
    · obtain ⟨U, hU, hinj⟩ := CLCOVER.oc_inj (cs := cs) hM χ e
      refine ⟨U, hU, fun g ⟨u, ⟨w, hw, hwu⟩, hu⟩ => ?_⟩
      have h1 : g • w = w := by
        have h2 : g • w ∈ U := by rw [show g • w = u from hwu]; exact hu
        exact hinj h2 hw ((oc_eq cs).2 ⟨g, rfl⟩)
      exact (preimage_S cs χ hM hω hk hp w.1).2.1 w.2 g (congrArg Subtype.val h1)
  exact hcov.isCoveringMap

theorem rlift_comp {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P'] {Q : P → B → ℂ} {S : Set P} {x : P → Reg cs} {N : P → (B → ℂ) →L[ℂ] (B → ℂ)} (h : IsRLift cs χ Q S x N) {φ : P' → P} {S' : Set P'}
    (hφ : ContinuousOn φ S') (hm : MapsTo φ S' S) : IsRLift cs χ (fun q => Q (φ q)) S' (fun q => x (φ q)) (fun q => N (φ q)) := fun q hq => by
  obtain ⟨h1, g, hg, h2⟩ := h (φ q) (hm hq)
  exact ⟨h1.comp (hφ q hq) hm, g, hg, ((hφ q hq).tendsto_nhdsWithin hm).eventually h2⟩

/-- **A PATH WITH A FLAT MAP AT EACH TIME.** `γ` is a path in `ℝ^n`; for each time `u` in `[-1, 1]` the map `φ u` is flat on the piece `{p : |p - r| < ε, Im p in the cone over the ball of radius d around γ(u)}`, and for times `u'` near `u` the map `φ u'` is equal to `φ u` on this piece -/
def Fam (cs : CoxeterSystem M W) (χ : Bicolouring cs) (γ : ℝ → B → ℝ) (d : ℝ) (r : B → ℝ) (ε : ℝ) (φ : ℝ → (B → ℂ) → Orb cs) : Prop :=
  ∀ u ∈ Icc (-1 : ℝ) 1, FlatOn cs χ (φ u) (Side (Cb (γ u) d) r ε) ∧ ∀ᶠ u' in 𝓝 u, EqOn (φ u') (φ u) (Side (Cb (γ u) d) r ε)

section FamL

variable {γ : ℝ → B → ℝ} {d : ℝ} {r : B → ℝ} {ε : ℝ} {φ : ℝ → (B → ℂ) → Orb cs}

/-- near a point of the piece at the time `u` all maps `φ u'`, `u'` near `u`, have one germ -/
theorem fam_germ (h : Fam cs χ γ d r ε φ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) {p : B → ℂ} (hp : p ∈ Side (Cb (γ u) d) r ε) : ∀ᶠ q : ℝ × (B → ℂ) in 𝓝 (u, p), q.2 ∈ Side (Cb (γ u) d) r ε ∧ φ q.1 =ᶠ[𝓝 q.2] φ u := by
  have h1 := (side_open (Cb_open (γ u) d) r ε).mem_nhds hp
  filter_upwards [(continuous_fst.tendsto (u, p)).eventually (h u hu).2, (continuous_snd.tendsto (u, p)).eventually h1] with q h2 h3
  exact ⟨h3, h2.eventuallyEq_of_mem ((side_open (Cb_open (γ u) d) r ε).mem_nhds h3)⟩

theorem fam_cont (h : Fam cs χ γ d r ε φ) {P : Type*} [TopologicalSpace P] {S : Set P} {u : P → ℝ} {Q : P → B → ℂ} (hu : ContinuousOn u S) (hQ : ContinuousOn Q S) (hu1 : ∀ q ∈ S, u q ∈ Icc (-1 : ℝ) 1) (hQ1 : ∀ q ∈ S, Q q ∈ Side (Cb (γ (u q)) d) r ε) :
    ContinuousOn (fun q => φ (u q) (Q q)) S := fun q hq => by
  have h1 : Tendsto (fun q => (u q, Q q)) (𝓝[S] q) (𝓝 (u q, Q q)) := (hu q hq).tendsto.prodMk_nhds (hQ q hq).tendsto
  have h2 : ContinuousAt (φ (u q)) (Q q) := (h _ (hu1 q hq)).1.1.continuousAt ((side_open (Cb_open (γ (u q)) d) r ε).mem_nhds (hQ1 q hq))
  exact (h2.comp_continuousWithinAt (hQ q hq)).congr_of_eventuallyEq ((h1.eventually (fam_germ h (hu1 q hq) (hQ1 q hq))).mono fun q' h3 => h3.2.self_of_nhds) rfl

theorem tframe_congr {f f' : (B → ℂ) → Orb cs} {p : B → ℂ} {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : TFrame cs χ f p e g) (hE : f =ᶠ[𝓝 p] f') : TFrame cs χ f' p e g := by
  refine ⟨by rw [← hE.self_of_nhds]; exact h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2, (continuous_fst.tendsto (p, e)).eventually hE] with q h1 h2 h3
  exact h1 (h2.trans h3)

/-- the lift lemma for a family -/
theorem lift_of_fam (h : Fam cs χ γ d r ε φ) {P : Type*} [TopologicalSpace P] {S : Set P} {u : P → ℝ} {Q : P → B → ℂ} {x : P → Reg cs} (hu : ContinuousOn u S) (hQ : ContinuousOn Q S) (hu1 : ∀ q ∈ S, u q ∈ Icc (-1 : ℝ) 1)
    (hQ1 : ∀ q ∈ S, Q q ∈ Side (Cb (γ (u q)) d) r ε) (hx : ContinuousOn x S) (hf : ∀ q ∈ S, φ (u q) (Q q) = oc cs (x q)) : IsRLift cs χ Q S x fun q => Fd cs χ (φ (u q)) (Q q) (x q) := fun q hq => by
  obtain ⟨g, hg⟩ := (h _ (hu1 q hq)).1.2 _ (hQ1 q hq) _ (hf q hq)
  refine ⟨hx q hq, g, hg.2.1, ?_⟩
  have h1 : Tendsto (fun q' => (Q q', x q')) (𝓝[S] q) (𝓝 (Q q, x q)) := (hQ q hq).tendsto.prodMk_nhds (hx q hq).tendsto
  have h1' : Tendsto (fun q => (u q, Q q)) (𝓝[S] q) (𝓝 (u q, Q q)) := (hu q hq).tendsto.prodMk_nhds (hQ q hq).tendsto
  filter_upwards [h1.eventually hg.2.2, h1.eventually (tframe_ev hg), self_mem_nhdsWithin, h1'.eventually (fam_germ h (hu1 q hq) (hQ1 q hq))] with q' h2 h3 h4 h5
  have h6 : φ (u q) (Q q') = oc cs (x q') := h5.2.self_of_nhds.symm.trans (hf q' h4)
  have h7 : ContinuousAt (φ (u q')) (Q q') := (h _ (hu1 q' h4)).1.1.continuousAt ((side_open (Cb_open (γ (u q')) d) r ε).mem_nhds (hQ1 q' h4))
  exact ⟨h2 h6, (Fd_eq (tframe_congr (h3 h6) h5.2.symm) h7).symm⟩

end FamL

/-- **THE DISC LEMMA ALONG A PATH.** `γ` is a bounded path that is constant for `t ≥ 0` and has 0 as a convex combination of its values on `[-1, 1]`. There is `κ`, `0 < κ ≤ 1`, that depends only on `γ` and `d`, such that for each family `φ` of flat maps along `γ`
there is a flat map on the full ball `{p : |p - r| < κ ε}` that is equal to the map `φ 1` of the time 1 on the piece of this ball at the time 1. -/
theorem disc_path (hM : IsIrreducible M) (χ : Bicolouring cs) {γ : ℝ → B → ℝ} (hγ : Continuous γ) (hγb : ∃ C : ℝ, ∀ s, ‖γ s‖ ≤ C) (hcon : ∀ t, 0 ≤ t → γ t = γ 0) {ι : Type} {T : Finset ι} {l t : ι → ℝ} (h1 : ∀ i ∈ T, 0 ≤ l i) (h2 : ∑ i ∈ T, l i = 1)
    (h3 : ∀ i ∈ T, t i ∈ Icc (-1 : ℝ) 1) (h4 : ∑ i ∈ T, l i • γ (t i) = 0) {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ (r : B → ℝ) (ε : ℝ), 0 < ε → ∀ φ : ℝ → (B → ℂ) → Orb cs, Fam cs χ γ d r ε φ →
      ∃ F : (B → ℂ) → Orb cs, FlatOn cs χ F (Metric.ball (rcv r) (κ * ε)) ∧ EqOn F (φ 1) (Side (Cb (γ 1) d) r (κ * ε)) := by
  obtain ⟨A, U, hA, hU, hAd, hAb, hU0, hA0, hAc, hA1⟩ := discs hγ hγb hcon h1 h2 h3 h4 (half_pos hd)
  set Om := Cb (γ 1) d with hOm
  have ho : IsOpen Om := Cb_open _ _
  have hs : PosCone Om := Cb_cone _ _
  have hc : IsPreconnected Om := Cb_conn _ _
  have hreA : Continuous fun (q : ℝ × ℂ) (j : B) => (A q j).re := by fun_prop
  have hreU : Continuous fun q : ℝ × ℂ => (U q, fun j => (A q j).re) := hU.prodMk hreA
  obtain ⟨d', hd0, hd'⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_sphere (0 : ℂ) 1)).image hreU).exists_thickening_subset_open (Cb_open' hγ d) (by
    rintro _ ⟨⟨τ, z⟩, ⟨h1, h2⟩, rfl⟩
    exact Cb_mono (d := d / 2) (by rw [sub_self, norm_zero]; linarith) (hAb τ h1 z (by simpa using h2)).2)
  have hdO : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → ∀ y : B → ℝ, ‖y - fun j => (A (τ, z) j).re‖ < d' → y ∈ Cb (γ (U (τ, z))) d := fun τ hτ z hz y h => by
    refine @hd' (U (τ, z), y) (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ (⟨hτ, by simpa using hz⟩ : (τ, z) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1), ?_⟩)
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_lt hd0 h
  clear_value Om
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖A (τ, z)‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hA.continuousOn
    exact ⟨max C 1, by positivity, fun τ hτ z hz => (hC (τ, z) ⟨hτ, by simpa using hz⟩).trans (le_max_left _ _)⟩
  set κ := min (1 / 2) (d' / (4 * C)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ * (4 * C) ≤ d' := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨κ, hκ0, by linarith, fun r ε hε φ hφ => ?_⟩
  let f := φ 1
  have hf : FlatOn cs χ f (Side Om r ε) := by rw [hOm]; exact (hφ 1 ⟨by norm_num, le_rfl⟩).1
  set D := Side Om r ε with hD
  have hDo : IsOpen D := side_open ho r ε
  set η := ε / (2 * C) with hη
  have hη0 : 0 < η := by positivity
  have hηC : η * C = ε / 2 := by rw [hη]; field_simp
  set ρ := κ * ε with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ ε / 2 := by nlinarith
  let c₀ : B → ℂ := rcv r
  let w : (B → ℂ) → ℝ → ℂ → B → ℂ := fun p τ z => p + (η : ℂ) • Complex.I • A (τ, z)
  have hwc : Continuous fun q : (B → ℂ) × ℝ × ℂ => w q.1 q.2.1 q.2.2 := by simp only [w]; fun_prop
  have hw1 : ∀ p, p ∈ Metric.ball c₀ ρ → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → w p τ z ∈ Metric.ball c₀ ε := fun p hp τ hτ z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hp ⊢
    have h1 : w p τ z - c₀ = (p - c₀) + (η : ℂ) • Complex.I • A (τ, z) := by simp only [w]; module
    have h2 : ‖(η : ℂ) • Complex.I • A (τ, z)‖ ≤ η * C := by
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le]
      exact mul_le_mul_of_nonneg_left (hC τ hτ z hz) hη0.le
    rw [h1]
    calc _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith
  have himw : ∀ p τ z, imv (w p τ z) = imv p + η • fun j => (A (τ, z) j).re := fun p τ z => by
    funext j; simp [w, imv]
  have hw2 : ∀ p, p ∈ Metric.ball c₀ ρ → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → w p τ z ∈ Side (Cb (γ (U (τ, z))) d) r ε := fun p hp τ hτ z hz => by
    refine ⟨hw1 p hp τ hτ z hz.le, ?_⟩
    rw [himw]
    have h1 : imv p + η • (fun j => (A (τ, z) j).re) = η • ((fun j => (A (τ, z) j).re) + η⁻¹ • imv p) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hη0.ne', one_smul, add_comm]
    rw [h1]
    refine Cb_cone _ _ η hη0 _ (hdO τ hτ z hz _ ?_)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_pos.2 hη0).le, inv_mul_lt_iff₀ hη0]
    have h2 : ‖imv p‖ < ρ := (imv_le r p).trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hp)
    have h3 : ρ ≤ η * d' / 2 := by
      have : η * d' = ε * d' / (2 * C) := by rw [hη]; ring
      rw [this, hρ, div_div, le_div_iff₀ (by positivity)]
      nlinarith
    have : 0 < η * d' := by positivity
    linarith
  have : PreconnectedSpace ↥(Metric.ball c₀ ρ) := Subtype.preconnectedSpace (convex_ball c₀ ρ).isPreconnected
  have : PreconnectedSpace (↥(Metric.ball c₀ ρ) × unitInterval) := inferInstance
  let o : ↥(Metric.ball c₀ ρ) := ⟨c₀, Metric.mem_ball_self hρ0⟩
  let v₀ : (↥(Metric.ball c₀ ρ) × unitInterval) := (o, 0)
  let Q : (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ → B → ℂ := fun q => w q.1.1.1 q.1.2.1 q.2
  have hQc : Continuous Q := hwc.comp (show Continuous fun q : (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ => (q.1.1.1, q.1.2.1, q.2) by fun_prop)
  have hQD : ∀ (v : (↥(Metric.ball c₀ ρ) × unitInterval)) (z : ℂ), ‖z‖ = 1 → Q (v, z) ∈ Side (Cb (γ (U (v.2.1, z))) d) r ε := fun v z hz => hw2 _ v.1.2 _ v.2.2 z hz
  have hUI : ∀ (τ : unitInterval) (z : ℂ), ‖z‖ = 1 → U (τ.1, z) ∈ Icc (-1 : ℝ) 1 := fun τ z hz => (hAb τ.1 τ.2 z hz).1
  let q₀ : B → ℂ := w c₀ 0 0
  have hQ0 : ∀ z, Q (v₀, z) = q₀ := fun z => by show w c₀ 0 z = w c₀ 0 0; simp only [w]; rw [hA0 z]
  have hq0 : q₀ ∈ D := by
    have h1 := hQD v₀ 1 (by simp)
    rw [hQ0 1, show U ((v₀.2 : unitInterval).1, 1) = 1 from hU0 1, ← hOm] at h1
    exact h1
  obtain ⟨e₀, he₀⟩ := oc_surj cs (f q₀)
  have hfat : ∀ {p}, p ∈ D → ContinuousAt f p := fun hp => hf.1.continuousAt (hDo.mem_nhds hp)
  have hcov := oc_cov hM χ
  have hS1 : ∀ z : (Metric.sphere (0 : ℂ) 1), ‖z.1‖ = 1 := fun z => by simp
  have hcb : ∀ (t : unitInterval) (p : ↥(Metric.ball c₀ ρ)), c₀ + (t.1 : ℝ) • (p.1 - c₀) ∈ Metric.ball c₀ ρ := fun t p => by
    have hp := p.2
    rw [Metric.mem_ball, dist_eq_norm] at hp ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt hp
  have htt : ∀ t τ : unitInterval, t.1 * τ.1 ∈ Icc (0 : ℝ) 1 := fun t τ => (t * τ).2
  let H : C(unitInterval × ((↥(Metric.ball c₀ ρ) × unitInterval) × (Metric.sphere (0 : ℂ) 1)), Orb cs) := ⟨fun q => φ (U (q.1.1 * q.2.1.2.1, q.2.2.1)) (w (c₀ + (q.1.1 : ℝ) • (q.2.1.1.1 - c₀)) (q.1.1 * q.2.1.2.1) q.2.2.1),
    continuousOn_univ.1 (fam_cont hφ (hU.comp (show Continuous fun q : unitInterval × ((↥(Metric.ball c₀ ρ) × unitInterval) × (Metric.sphere (0 : ℂ) 1)) => (q.1.1 * q.2.1.2.1, q.2.2.1) by fun_prop)).continuousOn
      (hwc.comp (show Continuous fun q : unitInterval × ((↥(Metric.ball c₀ ρ) × unitInterval) × (Metric.sphere (0 : ℂ) 1)) => (c₀ + (q.1.1 : ℝ) • (q.2.1.1.1 - c₀), q.1.1 * q.2.1.2.1, q.2.2.1) by fun_prop)).continuousOn (fun q _ => (hAb _ (htt _ _) _ (hS1 _)).1) fun q _ => hw2 _ (hcb q.1 q.2.1.1) _ (htt _ _) _ (hS1 _))⟩
  have hH0 : ∀ a, H (0, a) = oc cs ((ContinuousMap.const ((↥(Metric.ball c₀ ρ) × unitInterval) × (Metric.sphere (0 : ℂ) 1)) e₀) a) := fun a => by
    show φ (U (0 * a.1.2.1, a.2.1)) (w (c₀ + ((0 : ℝ)) • (a.1.1.1 - c₀)) (0 * a.1.2.1) a.2.1) = oc cs e₀
    rw [he₀, zero_smul, add_zero, zero_mul, hU0]
    exact congrArg f (hQ0 a.2.1)
  let Lf := hcov.liftHomotopy H (ContinuousMap.const ((↥(Metric.ball c₀ ρ) × unitInterval) × (Metric.sphere (0 : ℂ) 1)) e₀) hH0
  have hLf : ∀ q, oc cs (Lf q) = H q := fun q => congrFun (hcov.liftHomotopy_lifts H _ hH0) q
  have hLf0 : ∀ a, Lf (0, a) = e₀ := fun a => hcov.liftHomotopy_zero H _ hH0 a
  classical
  let x : (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ → Reg cs := fun q => if h : q.2 ∈ (Metric.sphere (0 : ℂ) 1) then Lf (1, (q.1, ⟨q.2, h⟩)) else e₀
  have hxe : ∀ (v : (↥(Metric.ball c₀ ρ) × unitInterval)) (z : (Metric.sphere (0 : ℂ) 1)), x (v, z.1) = Lf (1, (v, z)) := fun v z => dite_eq_left z.2
  have hxc : ContinuousOn x (univ ×ˢ (Metric.sphere (0 : ℂ) 1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun q : (univ ×ˢ (Metric.sphere (0 : ℂ) 1) : Set ((↥(Metric.ball c₀ ρ) × unitInterval) × ℂ)) => Lf (1, (q.1.1, ⟨q.1.2, q.2.2⟩)) :=
      Lf.continuous.comp (show Continuous fun q : (univ ×ˢ (Metric.sphere (0 : ℂ) 1) : Set ((↥(Metric.ball c₀ ρ) × unitInterval) × ℂ)) => ((1 : unitInterval), (q.1.1, (⟨q.1.2, q.2.2⟩ : (Metric.sphere (0 : ℂ) 1)))) by fun_prop)
    exact h1.congr fun q => (hxe q.1.1 ⟨q.1.2, q.2.2⟩).symm
  have hxf : ∀ q ∈ (univ ×ˢ (Metric.sphere (0 : ℂ) 1) : Set ((↥(Metric.ball c₀ ρ) × unitInterval) × ℂ)), φ (U (q.1.2.1, q.2)) (Q q) = oc cs (x q) := by
    rintro ⟨v, z⟩ ⟨-, hz⟩
    rw [hxe v ⟨z, hz⟩, hLf]
    show φ (U (v.2.1, z)) (w v.1.1 v.2.1 z) = φ (U (1 * v.2.1, z)) (w (c₀ + ((1 : ℝ)) • (v.1.1 - c₀)) (1 * v.2.1) z)
    rw [one_smul, one_mul, add_sub_cancel]
  have hxv : ∀ z ∈ (Metric.sphere (0 : ℂ) 1), x (v₀, z) = e₀ := fun z hz => by
    rw [hxe v₀ ⟨z, hz⟩, ← hLf0 (v₀, ⟨z, hz⟩)]
    refine hcov.const_of_comp (g := fun t : unitInterval => Lf (t, (v₀, ⟨z, hz⟩))) (Lf.continuous.comp (show Continuous fun t : unitInterval => (t, (v₀, (⟨z, hz⟩ : (Metric.sphere (0 : ℂ) 1)))) by fun_prop)) (fun t t' => ?_) 1 0
    have h1 : ∀ t : unitInterval, oc cs (Lf (t, (v₀, ⟨z, hz⟩))) = f q₀ := fun t => by
      rw [hLf]
      show φ (U (t.1 * 0, z)) (w (c₀ + (t.1 : ℝ) • (c₀ - c₀)) (t.1 * 0) z) = f q₀
      rw [sub_self, smul_zero, add_zero, mul_zero, hU0]
      exact congrArg f (hQ0 z)
    rw [h1, h1]
  let N₀ : (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ → (B → ℂ) →L[ℂ] (B → ℂ) := fun q => Fd cs χ (φ (U (q.1.2.1, q.2))) (Q q) (x q)
  have hb : IsRLift cs χ Q (univ ×ˢ (Metric.sphere (0 : ℂ) 1)) x N₀ := lift_of_fam hφ (u := fun q : (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ => U (q.1.2.1, q.2)) (hU.comp (show Continuous fun q : (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ => (q.1.2.1, q.2) by fun_prop)).continuousOn hQc.continuousOn (fun q hq => hUI q.1.2 q.2 (by simpa using hq.2)) (fun q hq => hQD q.1 q.2 (by simpa using hq.2)) hxc hxf
  let Ω := Metric.ball (0 : ℂ) 1
  have hfr : frontier Ω = (Metric.sphere (0 : ℂ) 1) := frontier_ball (0 : ℂ) one_ne_zero
  have hcl : closure Ω = Metric.closedBall 0 1 := closure_ball (0 : ℂ) one_ne_zero
  have hcomp : IsCompact (closure Ω) := by rw [hcl]; exact isCompact_closedBall 0 1
  have hhol : ∀ v : (↥(Metric.ball c₀ ρ) × unitInterval), DifferentiableOn ℂ (fun l => Q (v, l)) Ω := fun v => by
    have h1 := hAd v.2.1
    have h2 : Differentiable ℂ fun l => Q (v, l) := Differentiable.fun_add (differentiable_const v.1.1) (Differentiable.fun_const_smul (Differentiable.fun_const_smul h1 Complex.I) (η : ℂ))
    exact h2.differentiableOn
  have hconst : IsRLift cs χ (fun l => Q (v₀, l)) (closure Ω) (fun _ => e₀) (fun _ => Fd cs χ f q₀ e₀) := by
    have h1 := lift_of_flat (S := closure Ω) (x := fun _ => e₀) hDo hf (Q := fun _ : ℂ => q₀) continuousOn_const (fun _ _ => hq0) continuousOn_const (fun _ _ => he₀.symm)
    have h2 : (fun l => Q (v₀, l)) = fun _ => q₀ := funext hQ0
    rw [h2]; exact h1
  obtain ⟨hgood, X, N, hX, hXb⟩ := CLJOIN.join1 (Q := Q) (x := fun q => vc cs (x q).1) (M := N₀) (CLJOIN.prodF_diff cs) (CLJOIN.flatW cs χ hM) Metric.isOpen_ball hcomp hQc.continuousOn hhol (by rw [hfr]; exact (CLJOIN.rlift_iff cs χ).1 hb)
  have hv0 : v₀ ∈ Good (FrW cs χ) Q Ω (fun q => vc cs (x q).1) N₀ := by
    refine ⟨fun _ => vc cs e₀.1, fun _ => Fd cs χ f q₀ e₀, (CLJOIN.rlift_iff cs χ).1 hconst, fun l hl => ?_⟩
    rw [hfr] at hl
    show vc cs e₀.1 = vc cs (x (v₀, l)).1 ∧ Fd cs χ f q₀ e₀ = Fd cs χ (φ (U (0, l))) (Q (v₀, l)) (x (v₀, l))
    rw [hxv l hl, hQ0, hU0]; exact ⟨rfl, rfl⟩
  rw [hgood.eq_univ ⟨v₀, hv0⟩, hcl] at hX
  rw [hgood.eq_univ ⟨v₀, hv0⟩, hfr] at hXb
  obtain ⟨X', hX1, hX2⟩ := CLJOIN.rlift_of cs χ hX e₀
  set S : Set ((↥(Metric.ball c₀ ρ) × unitInterval) × ℂ) := univ ×ˢ Metric.closedBall 0 1 with hS
  have hXx : ∀ v, ∀ z ∈ (Metric.sphere (0 : ℂ) 1), X' (v, z) = x (v, z) ∧ N (v, z) = N₀ (v, z) := fun v z hz =>
    ⟨CLJOIN.vc_inj cs ((hX1 (v, z) ⟨mem_univ _, Metric.sphere_subset_closedBall hz⟩).trans (hXb v (mem_univ _) z hz).1), (hXb v (mem_univ _) z hz).2⟩
  let ψ : (B → ℂ) → (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ := fun p => if h : p ∈ Metric.ball c₀ ρ then ((⟨p, h⟩, 1), 0) else (v₀, 0)
  have hψe : ∀ p (h : p ∈ Metric.ball c₀ ρ), ψ p = ((⟨p, h⟩, 1), 0) := fun p h => dite_eq_left h
  have hψc : ContinuousOn ψ (Metric.ball c₀ ρ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun q : Metric.ball c₀ ρ => (((q, 1), 0) : (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ) := by fun_prop
    exact h1.congr fun q => (hψe q.1 q.2).symm
  have hψS : ∀ p ∈ Metric.ball c₀ ρ, ψ p ∈ S := fun p hp => by rw [hψe p hp]; exact ⟨mem_univ _, by simp⟩
  have hψQ : ∀ p ∈ Metric.ball c₀ ρ, Q (ψ p) = p := fun p hp => by
    rw [hψe p hp]; show w p 1 0 = p; simp only [w]; rw [hA1]; simp
  obtain ⟨hF, hFr⟩ := flat_of_lift hM hX2 Metric.isOpen_ball hψc hψS hψQ
  refine ⟨fun p => oc cs (X' (ψ p)), hF, ?_⟩
  have hfirst : X' (v₀, 0) = e₀ ∧ N (v₀, 0) = Fd cs χ f q₀ e₀ := by
    have h1 := rlift_comp hX2 (φ := fun z : ℂ => (v₀, z)) (S' := Metric.closedBall 0 1) (by fun_prop) fun z hz => ⟨mem_univ _, hz⟩
    have h2 : (1 : ℂ) ∈ (Metric.sphere (0 : ℂ) 1) := by simp
    rw [hcl] at hconst
    refine CLJOIN.rlift_eq cs χ hM (convex_closedBall (0 : ℂ) 1).isPreconnected h1 hconst (Metric.sphere_subset_closedBall h2) ?_ ?_ 0 (by simp)
    · rw [(hXx v₀ 1 h2).1, hxv 1 h2]
    · rw [(hXx v₀ 1 h2).2]
      show Fd cs χ (φ (U (0, 1))) (Q (v₀, 1)) (x (v₀, 1)) = _
      rw [hQ0, hxv 1 h2, hU0]
  have hcen : ∀ τ : unitInterval, τ.1 < 1 → ∃ y ∈ Om, imv (Q ((o, τ), 0)) = η • y := fun τ hτ => by
    obtain ⟨y, hy', h1⟩ := hAc τ.1 ⟨τ.2.1, hτ⟩
    have hy : y ∈ Om := by rw [hOm]; exact Cb_mono (d := d / 2) (by rw [sub_self, norm_zero]; linarith) hy'
    refine ⟨y, hy, ?_⟩
    show imv (w c₀ τ.1 0) = _
    rw [himw, h1]
    funext j; simp [c₀, imv, rcv]
  have hcD : ∀ τ : unitInterval, τ.1 < 1 → Q ((o, τ), 0) ∈ D := fun τ hτ => by
    obtain ⟨y, hy, h1⟩ := hcen τ hτ
    exact ⟨hw1 c₀ (Metric.mem_ball_self hρ0) τ.1 τ.2 0 (by simp), by rw [h1]; exact hs η hη0 y hy⟩
  have hline : ∀ τ : unitInterval, τ.1 < 1 → f (Q ((o, τ), 0)) = oc cs (X' ((o, τ), 0)) ∧ N ((o, τ), 0) = Fd cs χ f (Q ((o, τ), 0)) (X' ((o, τ), 0)) := fun τ hτ => by
    let φ : unitInterval → (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ := fun t => ((o, t * τ), 0)
    have hφ : Continuous φ := by simp only [φ]; fun_prop
    have hφD : ∀ t, Q (φ t) ∈ D := fun t => hcD (t * τ) (lt_of_le_of_lt (mul_le_of_le_one_left τ.2.1 t.2.2) hτ)
    let γ : C(unitInterval, Orb cs) := ⟨fun t => f (Q (φ t)), hf.1.comp_continuous (hQc.comp hφ) hφD⟩
    have hφ0 : φ 0 = (v₀, 0) := by simp only [φ, zero_mul]; rfl
    have hφ1 : φ 1 = ((o, τ), 0) := by simp only [φ, one_mul]
    have hγ0 : γ 0 = oc cs e₀ := by
      show f (Q (φ 0)) = _
      rw [hφ0, hQ0, he₀]
    let x' := hcov.liftPath γ e₀ hγ0
    have hx' : ∀ t, f (Q (φ t)) = oc cs (x' t) := fun t => (congrFun (hcov.liftPath_lifts γ e₀ hγ0) t).symm
    have h1 := lift_of_flat (S := univ) hDo hf (hQc.comp hφ).continuousOn (fun t _ => hφD t) x'.continuous.continuousOn fun t _ => hx' t
    have h2 := rlift_comp hX2 (φ := φ) (S' := univ) hφ.continuousOn fun t _ => (⟨mem_univ _, by simp [φ]⟩ : φ t ∈ S)
    have h3 : x' 0 = e₀ := hcov.liftPath_zero γ e₀ hγ0
    obtain ⟨h4, h5⟩ := CLJOIN.rlift_eq cs χ hM isPreconnected_univ h2 h1 (mem_univ 0) (by rw [hφ0, hfirst.1, h3]) (by
      show N (φ 0) = Fd cs χ f (Q (φ 0)) (x' 0)
      rw [hφ0, hfirst.2, h3, hQ0]) 1 (mem_univ _)
    simp only [Function.comp, hφ1] at h4 h5
    have h6 := hx' 1
    rw [hφ1] at h6
    rw [h4]
    exact ⟨h6, h5⟩
  obtain ⟨p₁, hp1, hgerm⟩ : ∃ p₁ ∈ Side Om r ρ, f =ᶠ[𝓝 p₁] fun p => oc cs (X' (ψ p)) := by
    let v₁ : (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ := ((o, 1), 0)
    have hv1 : ψ c₀ = v₁ := hψe c₀ (Metric.mem_ball_self hρ0)
    obtain ⟨-, g, hg, h1⟩ := hX2 v₁ ⟨mem_univ _, by simp [v₁]⟩
    obtain ⟨G, hG1, hG2⟩ := frame_inv hg
    have h2 : ∀ᶠ q in 𝓝[S] v₁, rv cs (X' q) ∈ G.source ∧ g (rv cs (X' q)) = Q q ∧ fderiv ℂ g (rv cs (X' q)) = N q :=
      ((hX2 v₁ ⟨mem_univ _, by simp [v₁]⟩).1.eventually (ev_iff.2 (G.open_source.mem_nhds hG1))).and h1
    let ct : unitInterval → (↥(Metric.ball c₀ ρ) × unitInterval) × ℂ := fun τ => ((o, τ), 0)
    have hct : Continuous ct := by simp only [ct]; fun_prop
    have h3 : Tendsto ct (𝓝 1) (𝓝[S] v₁) := tendsto_nhdsWithin_iff.2 ⟨hct.tendsto 1, Eventually.of_forall fun τ => ⟨mem_univ _, by simp [ct]⟩⟩
    have h4 : Tendsto (fun τ => Q (ct τ)) (𝓝 1) (𝓝 c₀) := by
      have := (hQc.comp hct).tendsto 1
      have h5 : Q (ct 1) = c₀ := by rw [← hψQ c₀ (Metric.mem_ball_self hρ0), hv1]
      rwa [Function.comp, h5] at this
    have h6 : Tendsto ψ (𝓝 c₀) (𝓝[S] v₁) := by
      have h7 := (hψc c₀ (Metric.mem_ball_self hρ0)).tendsto_nhdsWithin (t := S) hψS
      rwa [Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hρ0), hv1] at h7
    have h8 : ∃ᶠ τ : unitInterval in 𝓝 1, τ.1 < 1 := by
      rw [frequently_iff_neBot]
      have h9 : (𝓝[<] (1 : unitInterval)).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 (closure_Iio' (⟨(0 : unitInterval), (zero_lt_one : (0 : unitInterval) < 1)⟩ : (Iio (1 : unitInterval)).Nonempty) ▸ (le_rfl : (1 : unitInterval) ≤ 1))
      exact h9
    obtain ⟨τ, h10, ⟨h11, h12, h12'⟩, ⟨h13, h14, h14'⟩, h15⟩ := (h8.and_eventually ((h3.eventually h2).and ((h4.eventually ((h6.eventually h2).and (Metric.ball_mem_nhds c₀ hρ0)))))).exists
    set p₁ := Q (ct τ) with hp1
    rw [hψQ p₁ h15] at h14
    have h16 : X' (ψ p₁) = X' (ct τ) := rv_emb.injective (G.injOn h13 h11 (by rw [hG2, hG2, h14, h12]))
    have h17 : N (ψ p₁) = N (ct τ) := by rw [← h14', ← h12', h16]
    have hpD : p₁ ∈ D := hcD τ h10
    obtain ⟨gF, hgF, h18, -⟩ := hFr p₁ h15
    obtain ⟨hl1, hl2⟩ := hline τ h10
    obtain ⟨gf, hgf⟩ := hf.2 p₁ hpD (X' (ct τ)) hl1
    rw [h16] at hgF h18
    refine ⟨p₁, ⟨h15, hpD.2⟩, germ_eq hgf hgF (hfat hpD) (hF.1.continuousAt (Metric.isOpen_ball.mem_nhds h15)) (frame_eq_fd hM hgf.2.1 hgF.2.1 ?_)⟩
    rw [h18, h17, show N (ct τ) = _ from hl2]
    exact (Fd_eq hgf (hfat hpD)).symm
  have hsub : Side Om r ρ ⊆ D := fun p hp => ⟨Metric.ball_subset_ball (by linarith) hp.1, hp.2⟩
  exact (CLCROSS.FlatOn.uniq hM (side_open ho r ρ) (side_conn hc hs r hρ0) (hf.mono hsub) (hF.mono fun p hp => hp.1) hp1 hgerm).symm

end Disc

end Part5

section Part6

open Topology Filter Set

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open REDUCE (TFrame)

open CLCROSS (FlatOn)

section Single

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem side_mono {Om Om' : Set (B → ℝ)} {r : B → ℝ} {ε ε' : ℝ} (h : Om ⊆ Om') (hε : ε ≤ ε') : Side Om r ε ⊆ Side Om' r ε' := fun p hp => ⟨Metric.ball_subset_ball hε hp.1, h hp.2⟩

theorem side_ne {Om : Set (B → ℝ)} (hs : PosCone Om) {y : B → ℝ} (hy : y ∈ Om) (r : B → ℝ) {ε : ℝ} (hε : 0 < ε) : (Side Om r ε).Nonempty := by
  set a := ε / (2 * (‖y‖ + 1)) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨rcv r + (a : ℂ) • Complex.I • rcv y, ?_, ?_⟩
  · have h1 : ‖rcv y‖ = ‖y‖ := by simp [Pi.norm_def, rcv]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le, h1, ha, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg y]
  · have : imv (rcv r + (a : ℂ) • Complex.I • rcv y) = a • y := by funext j; simp [imv, rcv]
    rw [this]; exact hs a ha0 y hy

/-- flat maps on a connected open set that are equal on an open part are equal -/
theorem uniq_part (hM : IsIrreducible M) {F f : (B → ℂ) → Orb cs} {O O' : Set (B → ℂ)} (hO : IsOpen O) (hc : IsPreconnected O) (hF : FlatOn cs χ F O) (hf : FlatOn cs χ f O) (hO' : IsOpen O') (hne : O'.Nonempty) (hs : O' ⊆ O) (h : EqOn F f O') : EqOn F f O := by
  obtain ⟨p, hp⟩ := hne
  exact CLCROSS.FlatOn.uniq hM hO hc hF hf (hs hp) (h.eventuallyEq_of_mem (hO'.mem_nhds hp))

/-- the real part of a complex vector -/
def rev (p : B → ℂ) : B → ℝ := fun j => (p j).re

theorem rev_le (r : B → ℝ) (p : B → ℂ) : ‖rev p - r‖ ≤ ‖p - rcv r‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
  have h1 : (rev p - r) j = ((p - rcv r) j).re := by simp [rev, rcv]
  rw [h1]
  exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm (p - rcv r) j)

end Single

section Chain

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem cx_rev (p : B → ℂ) : cx (rev p) (imv p) = p := by
  funext j; apply Complex.ext
  · rw [CLCROSS.cx_re]; rfl
  · rw [CLCROSS.cx_im]; rfl

theorem imv_cx (u v : B → ℝ) : imv (cx u v) = v := funext fun j => CLCROSS.cx_im u v j

theorem cx_zero (r : B → ℝ) : cx r 0 = rcv r := by
  funext j; apply Complex.ext
  · rw [CLCROSS.cx_re]; simp [rcv]
  · rw [CLCROSS.cx_im]; simp [rcv]

theorem cb_small (y : B → ℝ) {a : ℝ} (ha : 0 < a) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ v : B → ℝ, ‖v‖ < δ → v ∈ Cb y δ → ∃ (l : ℝ) (y' : B → ℝ), 0 < l ∧ l < a ∧ ‖y' - y‖ < a ∧ v = l • y' := by
  by_cases hy : y = 0
  · refine ⟨min a (a * a / 2), by positivity, min_le_left _ _, fun v hv _ => ⟨a / 2, (2 / a) • v, by positivity, by linarith, ?_, ?_⟩⟩
    · rw [hy, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ ha]
      linarith [hv.trans_le (min_le_right _ _)]
    · rw [smul_smul, show a / 2 * (2 / a) = 1 by field_simp, one_smul]
  · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    refine ⟨min (min a (‖y‖ / 2)) (a * ‖y‖ / 4), by positivity, (min_le_left _ _).trans (min_le_left _ _), fun v hv ⟨m, hm, hmv⟩ => ⟨m⁻¹, m • v, inv_pos.2 hm, ?_, ?_, ?_⟩⟩
    · have h1 : ‖m • v - y‖ < ‖y‖ / 2 := hmv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have h2 : ‖v‖ < a * ‖y‖ / 4 := hv.trans_le (min_le_right _ _)
      have h3 : ‖y‖ ≤ ‖m • v‖ + ‖m • v - y‖ := by
        have := norm_sub_le (m • v) (m • v - y)
        rwa [sub_sub_cancel] at this
      rw [norm_smul, Real.norm_of_nonneg hm.le] at h3
      have h4 : ‖y‖ / 2 < m * (a * ‖y‖ / 4) := lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left h2.le hm.le)
      have h5 : 1 < m * a := by nlinarith
      rw [inv_lt_iff_one_lt_mul₀ hm]; linarith
    · exact hmv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · rw [smul_smul, inv_mul_cancel₀ hm.ne', one_smul]

/-- `∀ᶠ w in Nr r₀ y` says: for one `δ > 0`, at all points `w` with `|w - r₀| < δ` and `Im w` in the cone over the ball of radius `δ` around `y` -/
theorem nr_iff {r₀ y : B → ℝ} {P : (B → ℂ) → Prop} : (∀ᶠ w in Nr r₀ y, P w) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Side (Cb y δ) r₀ δ, P w := by
  rw [Nr, eventually_map]
  constructor
  · intro h
    rw [eventually_prod_iff] at h
    obtain ⟨pa, ha, pb, hb, h1⟩ := h
    rw [eventually_prod_iff] at hb
    obtain ⟨pc, hc, pe, he, h2⟩ := hb
    obtain ⟨a₁, ha₁, h3⟩ := Metric.eventually_nhds_iff.1 ha
    obtain ⟨a₂, ha₂, h4⟩ := Metric.eventually_nhds_iff.1 hc
    obtain ⟨a₃, ha₃, h5⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 he
    have ha₃' : (0 : ℝ) < a₃ := ha₃
    obtain ⟨δ, hδ, hδa, h6⟩ := cb_small y (show 0 < min (min a₁ a₂) a₃ by positivity)
    refine ⟨δ, hδ, fun w ⟨hw, hwi⟩ => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    obtain ⟨l, y', hl, hla, hy', hly⟩ := h6 (imv w) ((imv_le r₀ w).trans_lt hw) hwi
    have h7 := h1 (x := rev w) (h3 (by rw [dist_eq_norm]; exact ((rev_le r₀ w).trans_lt hw).trans_le (hδa.trans ((min_le_left _ _).trans (min_le_left _ _))))) (y := (y', l))
      (h2 (h4 (by rw [dist_eq_norm]; exact hy'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))) (h5 ⟨hl, hla.trans_le (min_le_right _ _)⟩))
    rwa [← hly, cx_rev] at h7
  · rintro ⟨δ, hδ, h⟩
    have h1 : 𝓝 r₀ ×ˢ (𝓝 y ×ˢ 𝓝[>] (0 : ℝ)) ≤ 𝓝 (r₀, y, (0 : ℝ)) := by
      rw [nhds_prod_eq, nhds_prod_eq]; exact prod_mono le_rfl (prod_mono le_rfl nhdsWithin_le_nhds)
    have h2 : Continuous fun q : (B → ℝ) × (B → ℝ) × ℝ => cx q.1 (q.2.2 • q.2.1) := by
      have : (fun q : (B → ℝ) × (B → ℝ) × ℝ => cx q.1 (q.2.2 • q.2.1)) = fun q j => (q.1 j : ℂ) + ((q.2.2 * q.2.1 j : ℝ) : ℂ) * Complex.I := by
        funext q j; apply Complex.ext
        · rw [CLCROSS.cx_re]; simp
        · rw [CLCROSS.cx_im]; simp
      rw [this]; fun_prop
    have h3 := (h2.tendsto (r₀, y, (0 : ℝ))).mono_left h1
    simp only [zero_smul, cx_zero] at h3
    have h4 : ∀ᶠ q : (B → ℝ) × (B → ℝ) × ℝ in 𝓝 r₀ ×ˢ (𝓝 y ×ˢ 𝓝[>] (0 : ℝ)), q.2.1 ∈ Metric.ball y δ ∧ 0 < q.2.2 :=
      (tendsto_snd (f := 𝓝 r₀)).eventually ((tendsto_fst.eventually (Metric.ball_mem_nhds y hδ)).and (tendsto_snd.eventually self_mem_nhdsWithin))
    filter_upwards [h3.eventually (Metric.ball_mem_nhds _ hδ), h4] with q h5 h6
    refine h _ ⟨h5, q.2.2⁻¹, inv_pos.2 h6.2, ?_⟩
    rw [imv_cx, smul_smul, inv_mul_cancel₀ h6.2.ne', one_smul, ← dist_eq_norm]; exact h6.1

/-- a path with a flat map at each time, with a radius that may depend on the time -/
def PF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (r₀ : B → ℝ) (γ : ℝ → B → ℝ) (φ : ℝ → (B → ℂ) → Orb cs) : Prop :=
  Continuous γ ∧ ∀ u, ∃ δ : ℝ, 0 < δ ∧ FlatOn cs χ (φ u) (Side (Cb (γ u) δ) r₀ δ) ∧ ∀ᶠ u' in 𝓝 u, EqOn (φ u') (φ u) (Side (Cb (γ u) δ) r₀ δ)

theorem side_le {y : B → ℝ} {r₀ : B → ℝ} {δ δ' : ℝ} (h : δ ≤ δ') : Side (Cb y δ) r₀ δ ⊆ Side (Cb y δ') r₀ δ' := side_mono (Cb_mono (by rw [sub_self, norm_zero, zero_add]; exact h)) h

theorem PF.comp {r₀ : B → ℝ} {γ : ℝ → B → ℝ} {φ : ℝ → (B → ℂ) → Orb cs} (h : PF cs χ r₀ γ φ) {c : ℝ → ℝ} (hc : Continuous c) : PF cs χ r₀ (fun u => γ (c u)) (fun u => φ (c u)) :=
  ⟨h.1.comp hc, fun u => by obtain ⟨δ, h1, h2, h3⟩ := h.2 (c u); exact ⟨δ, h1, h2, hc.continuousAt.eventually h3⟩⟩

/-- on the times `[-1, 1]` one radius is enough -/
theorem PF.unif {r₀ : B → ℝ} {γ : ℝ → B → ℝ} {φ : ℝ → (B → ℂ) → Orb cs} (h : PF cs χ r₀ γ φ) : ∃ d : ℝ, 0 < d ∧ Fam cs χ γ d r₀ d φ := by
  let Gd : ℝ → ℝ → Prop := fun d u => FlatOn cs χ (φ u) (Side (Cb (γ u) d) r₀ d) ∧ ∀ᶠ u' in 𝓝 u, EqOn (φ u') (φ u) (Side (Cb (γ u) d) r₀ d)
  have hGd : ∀ {d d' u}, d' ≤ d → Gd d u → Gd d' u := fun hd h => ⟨h.1.mono (side_le hd), h.2.mono fun _ h => h.mono (side_le hd)⟩
  have h1 : ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Icc (-1 : ℝ) 1, Gd d u := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ d : ℝ, 0 < d ∧ ∀ u ∈ s, Gd d u) ⟨1, one_pos, fun u hu => absurd hu (by simp)⟩ (fun s t hst ⟨d, hd, h2⟩ => ⟨d, hd, fun u hu => h2 u (hst hu)⟩)
      (fun s t ⟨d, hd, h2⟩ ⟨d', hd', h3⟩ => ⟨min d d', lt_min hd hd', fun u hu => hu.elim (fun hu => hGd (min_le_left _ _) (h2 u hu)) fun hu => hGd (min_le_right _ _) (h3 u hu)⟩) fun u _ => ?_
    obtain ⟨δ, hδ, h2, h3⟩ := h.2 u
    have h4 : ∀ᶠ u' in 𝓝 u, ‖γ u' - γ u‖ < δ / 2 := by
      have := h.1.continuousAt.eventually (Metric.ball_mem_nhds (γ u) (half_pos hδ))
      exact this.mono fun u' h => by rw [← dist_eq_norm]; exact h
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (h4.and h3.eventually_nhds), δ / 2, half_pos hδ, fun u' ⟨h5, h6⟩ => ?_⟩
    have h7 : Side (Cb (γ u') (δ / 2)) r₀ (δ / 2) ⊆ Side (Cb (γ u) δ) r₀ δ := side_mono (Cb_mono (by linarith)) (by linarith)
    have h8 : EqOn (φ u') (φ u) (Side (Cb (γ u) δ) r₀ δ) := h6.self_of_nhds
    exact ⟨(h2.mono h7).congr (side_open (Cb_open _ _) _ _) (h8.mono h7), h6.mono fun u'' h9 => (h9.mono h7).trans (h8.mono h7).symm⟩
  obtain ⟨d, hd, h2⟩ := h1
  exact ⟨d, hd, h2⟩

/-- a path of flat maps that starts in `K₀` with `f₀`, meets all points of `Z` and ends at `y` with the map `f'` -/
def Reach (cs : CoxeterSystem M W) (χ : Bicolouring cs) (r₀ : B → ℝ) (K₀ : Set (B → ℝ)) (f₀ : (B → ℂ) → Orb cs) (Z : Set (B → ℝ)) (y : B → ℝ) (f' : (B → ℂ) → Orb cs) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → B → ℝ) (φ : ℝ → (B → ℂ) → Orb cs), 0 ≤ T ∧ PF cs χ r₀ γ φ ∧ (∀ u ≤ 0, γ u = γ 0) ∧ (∀ z ∈ Z, ∃ u ∈ Icc 0 T, γ u = z) ∧ γ T = y ∧
    (∃ δ : ℝ, 0 < δ ∧ EqOn (φ T) f' (Side (Cb y δ) r₀ δ)) ∧ γ 0 ∈ K₀ ∧ φ 0 = f₀

theorem Reach.step {r₀ : B → ℝ} {K₀ K : Set (B → ℝ)} {f₀ f : (B → ℂ) → Orb cs} {Z : Set (B → ℝ)} {y y' : B → ℝ} (h : Reach cs χ r₀ K₀ f₀ Z y f) (hK : Convex ℝ K) (hf : ∀ x ∈ K, ∃ δ : ℝ, 0 < δ ∧ FlatOn cs χ f (Side (Cb x δ) r₀ δ))
    (hy : y ∈ K) (hy' : y' ∈ K) : Reach cs χ r₀ K₀ f₀ (insert y' Z) y' f := by
  classical
  obtain ⟨T, γ, φ, hT, ⟨hγ, hφ⟩, h1, h2, h3, ⟨δ, hδ, h4⟩, h5, h6⟩ := h
  let β : ℝ → B → ℝ := fun u => y + min (max (u - T) 0) 1 • (y' - y)
  have hβ : Continuous β := by simp only [β]; fun_prop
  have hβK : ∀ u, β u ∈ K := fun u => hK.add_smul_sub_mem hy hy' ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hβT : β T = y := by simp [β]
  let γ' : ℝ → B → ℝ := fun u => if u ≤ T then γ u else β u
  let φ' : ℝ → (B → ℂ) → Orb cs := fun u => if u ≤ T then φ u else f
  have a1 : ∀ u ≤ T, γ' u = γ u ∧ φ' u = φ u := fun u hu => ⟨ite_eq_left hu, ite_eq_left hu⟩
  have a2 : ∀ u, T < u → γ' u = β u ∧ φ' u = f := fun u hu => ⟨ite_eq_right (not_le.2 hu), ite_eq_right (not_le.2 hu)⟩
  refine ⟨T + 1, γ', φ', by linarith, ⟨Continuous.if_le hγ hβ continuous_id continuous_const fun u hu => ?_, fun u => ?_⟩, fun u hu => ?_, ?_, ?_, ⟨1, one_pos, ?_⟩, ?_, ?_⟩
  · have hu' : u = T := hu
    rw [hu', h3, hβT]
  · rcases lt_trichotomy u T with hu | hu | hu
    · obtain ⟨δ', b1, b2, b3⟩ := hφ u
      rw [(a1 u hu.le).1, (a1 u hu.le).2]
      refine ⟨δ', b1, b2, ?_⟩
      filter_upwards [b3, eventually_lt_nhds hu] with u' b4 b5
      rw [(a1 u' b5.le).2]; exact b4
    · subst hu
      obtain ⟨δ', b1, b2, b3⟩ := hφ u
      rw [(a1 u le_rfl).1, (a1 u le_rfl).2]
      refine ⟨min δ δ', lt_min hδ b1, b2.mono (side_le (min_le_right _ _)), ?_⟩
      filter_upwards [b3] with u' b4
      rcases le_or_gt u' u with b5 | b5
      · rw [(a1 u' b5).2]; exact b4.mono (side_le (min_le_right _ _))
      · rw [(a2 u' b5).2, h3]; exact (h4.mono (side_le (min_le_left _ _))).symm
    · obtain ⟨δ', b1, b2⟩ := hf _ (hβK u)
      rw [(a2 u hu).1, (a2 u hu).2]
      refine ⟨δ', b1, b2, ?_⟩
      filter_upwards [eventually_gt_nhds hu] with u' b5
      rw [(a2 u' b5).2]; exact fun _ _ => rfl
  · rw [(a1 u (hu.trans hT)).1, (a1 0 hT).1, h1 u hu]
  · have b1 : γ' (T + 1) = y' := by rw [(a2 (T + 1) (by linarith)).1]; simp [β]
    rintro z (rfl | hz)
    · exact ⟨T + 1, ⟨by linarith, le_rfl⟩, b1⟩
    · obtain ⟨u, hu, b2⟩ := h2 z hz
      exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, by rw [(a1 u hu.2).1, b2]⟩
  · rw [(a2 (T + 1) (by linarith)).1]; simp [β]
  · rw [(a2 (T + 1) (by linarith)).2]; exact fun _ _ => rfl
  · rw [(a1 0 hT).1]; exact h5
  · rw [(a1 0 hT).2]; exact h6

theorem Reach.steps {r₀ : B → ℝ} {K₀ K : Set (B → ℝ)} {f₀ f : (B → ℂ) → Orb cs} {Z : Set (B → ℝ)} {y : B → ℝ} (h : Reach cs χ r₀ K₀ f₀ Z y f) (hK : Convex ℝ K) (hf : ∀ x ∈ K, ∃ δ : ℝ, 0 < δ ∧ FlatOn cs χ f (Side (Cb x δ) r₀ δ))
    (hy : y ∈ K) (Z' : Finset (B → ℝ)) : (∀ z ∈ Z', z ∈ K) → ∃ y' ∈ K, Reach cs χ r₀ K₀ f₀ (Z' ∪ Z) y' f := by
  classical
  induction Z' using Finset.induction_on with
  | empty => exact fun _ => ⟨y, hy, by simpa using h⟩
  | insert a s ha ih =>
    intro hZ
    obtain ⟨y₁, h1, h2⟩ := ih fun z hz => hZ z (Finset.mem_insert_of_mem hz)
    refine ⟨a, hZ a (Finset.mem_insert_self a s), ?_⟩
    rw [Finset.coe_insert, insert_union]
    exact h2.step hK hf h1 (hZ a (Finset.mem_insert_self a s))

theorem Reach.mono {r₀ : B → ℝ} {K₀ : Set (B → ℝ)} {f₀ f f' : (B → ℂ) → Orb cs} {Z Z' : Set (B → ℝ)} {y : B → ℝ} (h : Reach cs χ r₀ K₀ f₀ Z y f) (hZ : Z' ⊆ Z) (hf : ∃ δ : ℝ, 0 < δ ∧ EqOn f f' (Side (Cb y δ) r₀ δ)) : Reach cs χ r₀ K₀ f₀ Z' y f' := by
  obtain ⟨T, γ, φ, hT, hP, h1, h2, h3, ⟨δ, hδ, h4⟩, h5, h6⟩ := h
  obtain ⟨δ', hδ', h7⟩ := hf
  exact ⟨T, γ, φ, hT, hP, h1, fun z hz => h2 z (hZ hz), h3, ⟨min δ δ', lt_min hδ hδ', (h4.mono (side_le (min_le_left _ _))).trans (h7.mono (side_le (min_le_right _ _)))⟩, h5, h6⟩

/-- **THE CHAIN FORM OF THE DISC LEMMA** (the text of `CLBELT.Disc`) -/
theorem disc_chain (hM : IsIrreducible M) (r₀ : B → ℝ) (m : ℕ) (K : ℕ → Set (B → ℝ)) (D : ℕ → Set (B → ℂ)) (f : ℕ → (B → ℂ) → Orb cs)
    (hK : ∀ i ≤ m, IsOpen (K i) ∧ Convex ℝ (K i) ∧ IsOpen (D i) ∧ FlatOn cs χ (f i) (D i) ∧ ∀ y ∈ K i, ∀ᶠ w in Nr r₀ y, w ∈ D i)
    (hn : ∀ i < m, ∃ y ∈ K i ∩ K (i + 1), ∀ᶠ w in Nr r₀ y, f i w = f (i + 1) w)
    (h0 : (0 : B → ℝ) ∈ convexHull ℝ (⋃ i ∈ Set.Iic m, K i)) :
    ∃ (N : Set (B → ℂ)) (F : (B → ℂ) → Orb cs), IsOpen N ∧ cx r₀ 0 ∈ N ∧ FlatOn cs χ F N ∧ ∀ i ≤ m, ∀ y ∈ K i, ∀ᶠ w in Nr r₀ y, F w = f i w := by
  classical
  have hloc : ∀ i ≤ m, ∀ y ∈ K i, ∃ δ : ℝ, 0 < δ ∧ FlatOn cs χ (f i) (Side (Cb y δ) r₀ δ) := fun i hi y hy => by
    obtain ⟨δ, h1, h2⟩ := nr_iff.1 ((hK i hi).2.2.2.2 y hy)
    exact ⟨δ, h1, (hK i hi).2.2.2.1.mono h2⟩
  have hne : (K 0).Nonempty := by
    rcases Nat.eq_zero_or_pos m with h | h
    · by_contra h1
      rw [not_nonempty_iff_eq_empty] at h1
      have h2 : (⋃ i ∈ Set.Iic m, K i) = ∅ := by
        rw [h]; simp [h1]
      rw [h2, convexHull_empty] at h0
      exact h0
    · obtain ⟨y, hy, -⟩ := hn 0 h; exact ⟨y, hy.1⟩
  obtain ⟨y₀, hy₀⟩ := hne
  have hreach : ∀ j ≤ m, ∀ Z : Finset (B → ℝ), (∀ z ∈ Z, ∃ i ≤ j, z ∈ K i) → ∃ y ∈ K j, Reach cs χ r₀ (K 0) (f 0) Z y (f j) := by
    intro j
    induction j with
    | zero =>
      intro hj Z hZ
      have h1 : Reach cs χ r₀ (K 0) (f 0) ∅ y₀ (f 0) := by
        obtain ⟨δ, hδ, h1⟩ := hloc 0 hj y₀ hy₀
        exact ⟨0, fun _ => y₀, fun _ => f 0, le_rfl, ⟨continuous_const, fun u => ⟨δ, hδ, h1, Eventually.of_forall fun _ _ _ => rfl⟩⟩, fun _ _ => rfl, fun z hz => absurd hz (by simp), rfl, ⟨1, one_pos, fun _ _ => rfl⟩, hy₀, rfl⟩
      obtain ⟨y, hy, h2⟩ := h1.steps (hK 0 hj).2.1 (hloc 0 hj) hy₀ Z fun z hz => by
        obtain ⟨i, hi, h3⟩ := hZ z hz
        rwa [Nat.le_zero.1 hi] at h3
      exact ⟨y, hy, h2.mono (by simp) ⟨1, one_pos, fun _ _ => rfl⟩⟩
    | succ j ih =>
      intro hj Z hZ
      have hj' : j ≤ m := by omega
      obtain ⟨y, hy, h1⟩ := ih hj' (Z.filter fun z => ∃ i ≤ j, z ∈ K i) fun z hz => (Finset.mem_filter.1 hz).2
      obtain ⟨y₁, hy₁, h2⟩ := hn j (by omega)
      have h3 := (h1.step (hK j hj').2.1 (hloc j hj') hy hy₁.1).mono (subset_insert _ _) (f' := f (j + 1)) (nr_iff.1 h2)
      obtain ⟨y₂, hy₂, h4⟩ := h3.steps (hK (j + 1) hj).2.1 (hloc (j + 1) hj) hy₁.2 (Z.filter fun z => z ∈ K (j + 1)) fun z hz => (Finset.mem_filter.1 hz).2
      refine ⟨y₂, hy₂, h4.mono (fun z hz => ?_) ⟨1, one_pos, fun _ _ => rfl⟩⟩
      obtain ⟨i, hi, h5⟩ := hZ z hz
      rcases Nat.lt_or_ge i (j + 1) with h6 | h6
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hz, i, by omega, h5⟩))
      · have : i = j + 1 := by omega
        subst this
        exact Or.inl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hz, h5⟩))
  rw [convexHull_eq] at h0
  obtain ⟨ι, S, l, z, h1, h2, h3, h4⟩ := h0
  rw [Finset.centerMass_eq_of_sum_1 _ _ h2] at h4
  obtain ⟨y, hy, T, γ, φ, hT, hP, g1, g2, g3, -, g5, g6⟩ := hreach m le_rfl (S.image z) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    simpa using h3 i hi
  have g2' : ∀ i ∈ S, ∃ u ∈ Icc 0 T, γ u = z i := fun i hi => g2 _ (Finset.mem_coe.2 (Finset.mem_image_of_mem z hi))
  choose! u hu1 hu2 using g2'
  let c : ℝ → ℝ := fun t => (T + 1) * min (max (-t) 0) 1
  have hT1 : 0 < T + 1 := by linarith
  have hc : Continuous c := by simp only [c]; fun_prop
  have hc0 : ∀ t, 0 ≤ t → c t = 0 := fun t ht => by simp only [c]; rw [max_eq_right (by linarith), min_eq_left zero_le_one, mul_zero]
  have hcI : ∀ t, c t ∈ Icc 0 (T + 1) := fun t => by
    have b1 : 0 ≤ min (max (-t) 0) 1 := le_min (le_max_right _ _) zero_le_one
    exact ⟨mul_nonneg hT1.le b1, mul_le_of_le_one_right hT1.le (min_le_right _ _)⟩
  have hct : ∀ v ∈ Icc 0 T, c (-(v / (T + 1))) = v := fun v hv => by
    have b1 : 0 ≤ v / (T + 1) := div_nonneg hv.1 hT1.le
    have b2 : v / (T + 1) ≤ 1 := (div_le_one hT1).2 (by linarith [hv.2])
    simp only [c]; rw [neg_neg, max_eq_left b1, min_eq_left b2, mul_div_cancel₀ _ hT1.ne']
  have hPc := hP.comp hc
  obtain ⟨d, hd, hfam⟩ := hPc.unif
  have hbd : ∃ C : ℝ, ∀ s, ‖γ (c s)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn hP.1.continuousOn
    exact ⟨C, fun s => hC _ (hcI s)⟩
  obtain ⟨κ, hκ0, hκ1, H⟩ := disc_path hM χ (γ := fun t => γ (c t)) hPc.1 hbd (fun t ht => by show γ (c t) = γ (c 0); rw [hc0 t ht, hc0 0 le_rfl]) (T := S) (l := l) (t := fun i => -(u i / (T + 1))) h1 h2
    (fun i hi => by
      have b1 : 0 ≤ u i / (T + 1) := div_nonneg (hu1 i hi).1 hT1.le
      have b2 : u i / (T + 1) ≤ 1 := (div_le_one hT1).2 (by linarith [(hu1 i hi).2])
      exact ⟨by linarith, by linarith⟩)
    (by rw [← h4]; exact Finset.sum_congr rfl fun i hi => by show l i • γ (c _) = _; rw [hct _ (hu1 i hi), hu2 i hi]) hd
  obtain ⟨F, hF, hFf⟩ := H r₀ d hd _ hfam
  have e1 : φ (c 1) = f 0 := by rw [hc0 1 zero_le_one]; exact g6
  have e2 : γ (c 1) = γ 0 := by rw [hc0 1 zero_le_one]
  simp only [e1, e2] at hFf
  set ρ := κ * d with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρd : ρ ≤ d := mul_le_of_le_one_left hd.le hκ1
  have hprop : ∀ i ≤ m, ∀ y ∈ K i, ∀ y' ∈ K i, (∀ᶠ w in Nr r₀ y, F w = f i w) → ∀ᶠ w in Nr r₀ y', F w = f i w := fun i hi y hy y' hy' h => by
    have h5 := CLJOIN.const_of_loc (hK i hi).2.1.isPreconnected (f := fun y => ∀ᶠ w in Nr r₀ y, F w = f i w) (fun a ha => ?_) hy hy'
    · rwa [h5] at h
    obtain ⟨δ₀, hδ₀, h6⟩ := hloc i hi a ha
    set δ := min δ₀ ρ with hδ
    have hδ0 : 0 < δ := lt_min hδ₀ hρ0
    have hOo : IsOpen (Side (Cb a δ) r₀ δ) := side_open (Cb_open _ _) _ _
    have hOc : IsPreconnected (Side (Cb a δ) r₀ δ) := side_conn (Cb_conn _ _) (Cb_cone _ _) _ hδ0
    have hF1 : FlatOn cs χ F (Side (Cb a δ) r₀ δ) := hF.mono fun p hp => Metric.ball_subset_ball (min_le_right _ _) hp.1
    have hf1 : FlatOn cs χ (f i) (Side (Cb a δ) r₀ δ) := h6.mono (side_le (min_le_left _ _))
    have hkey : ∀ b, ‖b - a‖ < δ → ((∀ᶠ w in Nr r₀ b, F w = f i w) ↔ EqOn F (f i) (Side (Cb a δ) r₀ δ)) := fun b hb => by
      have b1 : ∀ δ' ≤ δ - ‖b - a‖, Side (Cb b δ') r₀ δ' ⊆ Side (Cb a δ) r₀ δ := fun δ' h => side_mono (Cb_mono (by linarith)) (by linarith [norm_nonneg (b - a)])
      constructor
      · intro h7
        obtain ⟨δ₁, hδ₁, h8⟩ := nr_iff.1 h7
        have hδ₂ : 0 < min δ₁ (δ - ‖b - a‖) := lt_min hδ₁ (by linarith)
        exact uniq_part hM hOo hOc hF1 hf1 (side_open (Cb_open b (min δ₁ (δ - ‖b - a‖))) r₀ (min δ₁ (δ - ‖b - a‖))) (side_ne (Cb_cone _ _) (self_Cb b hδ₂) r₀ hδ₂) (b1 _ (min_le_right _ _)) fun w hw => h8 w (side_le (min_le_left _ _) hw)
      · intro h7
        exact nr_iff.2 ⟨δ - ‖b - a‖, by linarith, fun w hw => h7 (b1 _ le_rfl hw)⟩
    have h9 : ∀ᶠ b in 𝓝[K i] a, ‖b - a‖ < δ := nhdsWithin_le_nhds (by
      filter_upwards [Metric.ball_mem_nhds a hδ0] with b hb; rwa [← dist_eq_norm])
    filter_upwards [h9] with b hb
    exact propext ((hkey b hb).trans (hkey a (by simpa using hδ0)).symm)
  refine ⟨Metric.ball (rcv r₀) ρ, F, Metric.isOpen_ball, by rw [cx_zero]; exact Metric.mem_ball_self hρ0, hF, fun i => ?_⟩
  induction i with
  | zero =>
    intro hi y hy
    exact hprop 0 hi (γ 0) g5 y hy (nr_iff.2 ⟨ρ, hρ0, fun w hw => hFf (side_mono (Cb_mono (by rw [sub_self, norm_zero, zero_add]; exact hρd)) le_rfl hw)⟩)
  | succ i ih =>
    intro hi y hy
    obtain ⟨y₁, hy₁, h5⟩ := hn i (by omega)
    refine hprop (i + 1) hi y₁ hy₁.2 y hy ?_
    filter_upwards [ih (by omega) y₁ hy₁.1, h5] with w h6 h7
    rw [h6, h7]

end Chain

end Part6

section Part7

open Topology Filter Set

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open REDUCE (TFrame)

open CLCROSS (FlatOn)

section Unit

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem disc_all (hM : IsIrreducible M) (χ : Bicolouring cs) : Disc cs χ := fun r₀ m K D f hK hn h0 => disc_chain hM r₀ m K D f hK hn h0

end Unit

end Part7

end CLDISC
