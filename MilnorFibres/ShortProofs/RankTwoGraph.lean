/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.RankTwoQuotient

/-!
# Example 1.3, fourth part: the graph on the sphere

From the paper on parking complexes and Milnor fibres of reflection groups. The claim: the set `|t⁴ + 2t| = |2t³ + 1|` is a graph with the 3 vertices `t³ = 1` and with 9 edges.

HAND PROOF. Let `r = |t| > 0` and `u = Re(t³)/r³ = cos 3θ`. Then `|t⁴ + 2t|² - |2t³ + 1|² = (r² - 1) r³ (G(r) + 4u)` with `G(r) = r³ + r⁻³ - 3(r + r⁻¹)` (`diff`). With `s = r + r⁻¹` we have `G = s³ - 6s`, so `G` is strictly increasing on `[1, ∞)`, from `G(1) = -4` to infinity, and `G(1/r) = G(r)`. Let `R(u)` be the number `≥ 1` with
`G(R(u)) = -4u`. It is a continuous function of `u ≤ 1`, and `R(u) = 1` if and only if `u = 1`. So the set is given by `r = 1`, `r = R(cos 3θ)` or `r = 1/R(cos 3θ)`. The three curves meet at the points with `r = 1`, `cos 3θ = 1`, the three solutions of `t³ = 1`. These points divide each curve into 3 arcs
`x ↦ ρ(cos 2πx) e^(2πi(k+x)/3)`, `0 ≤ x ≤ 1`, `ρ = 1, R, 1/R`, `k = 0, 1, 2`. Off the vertices the three radii are different, and the angle determines `k` and `x`; so the open arcs are disjoint.

FIDELITY. A graph with 3 vertices and 9 edges is stated as: there are 3 points with `t³ = 1`, and they are in the set; the 9 maps `gam e` are continuous and one-to-one on `[0, 1]`, their ends are vertices, and the points of the open arcs are not vertices; the open arcs are pairwise disjoint; the set is the union of the vertices and the open
arcs. The point `∞` is not on the graph, as the absolute values have there the ratio infinity. No other difference from the paper.

READER VERDICTS

* `graph`: SAME as its part of the printed statement 1.3: the set is a graph with the 3 vertices t^3 = 1 and 9 edges. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RankTwoGraph
open Topology Filter Set
open RankTwoQuotient (Zer mem_Zer)

/-- the set `|t⁴ + 2t| = |2t³ + 1|` -/
def Gam : Set ℂ := {t | ‖t ^ 4 + 2 * t‖ = ‖2 * t ^ 3 + 1‖}

/-! ### the radius -/

/-- `G(r) = r³ + r⁻³ - 3(r + r⁻¹)` -/
def G (r : ℝ) : ℝ := r ^ 3 + (r⁻¹) ^ 3 - 3 * (r + r⁻¹)
theorem G_one : G 1 = -4 := by unfold G; norm_num
theorem G_inv (r : ℝ) : G r⁻¹ = G r := by unfold G; rw [inv_inv]; ring
theorem G_mono : StrictMonoOn G (Ici 1) := by
  intro a ha b hb hab
  have ha : 1 ≤ a := ha
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have hs : ∀ r : ℝ, 0 < r → G r = (r + r⁻¹) ^ 3 - 6 * (r + r⁻¹) := fun r hr => by
    have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    unfold G; linear_combination (-3 * (r + r⁻¹)) * this
  have h2 : 2 ≤ a + a⁻¹ := by
    have : a + a⁻¹ - 2 = (a - 1) ^ 2 / a := by field_simp; ring
    have := div_nonneg (sq_nonneg (a - 1)) a0.le
    linarith
  have hlt : a + a⁻¹ < b + b⁻¹ := by
    have : b + b⁻¹ - (a + a⁻¹) = (b - a) * (a * b - 1) / (a * b) := by field_simp; ring
    have h1 : 0 < a * b - 1 := by nlinarith
    have := div_pos (mul_pos (sub_pos.2 hab) h1) (mul_pos a0 b0)
    linarith
  rw [hs a a0, hs b b0]
  set x := a + a⁻¹; set y := b + b⁻¹
  nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < y ^ 2 + x * y + x ^ 2 - 6 by nlinarith)]
theorem G_cont : ContinuousOn G (Ici 1) := by
  have h : ContinuousOn (fun r : ℝ => r⁻¹) (Ici 1) := continuousOn_inv₀.mono fun r (hr : 1 ≤ r) => by
    change r ≠ 0; linarith
  unfold G
  exact ((continuousOn_id.pow 3).add (h.pow 3)).sub (continuousOn_const.mul (continuousOn_id.add h))
theorem G_ge {r : ℝ} (hr : 1 ≤ r) : -4 ≤ G r := G_one ▸ G_mono.monotoneOn (mem_Ici.2 le_rfl) hr hr
/-- the function `G` from `[1, ∞)` to `[-4, ∞)` -/
def G' (r : Ici (1 : ℝ)) : Ici (-4 : ℝ) := ⟨G r.1, G_ge r.2⟩
theorem G'_mono : StrictMono G' := fun a b h => G_mono a.2 b.2 h
theorem G'_surj : Function.Surjective G' := fun ⟨y, hy⟩ => by
  have hy : -4 ≤ y := hy
  let b : ℝ := y + 6
  have hb : 1 ≤ b := by change 1 ≤ y + 6; linarith
  have h1 : y ≤ G b := by
    have h0 : 0 < b := by linarith
    have hi : 0 < b⁻¹ := inv_pos.2 h0
    have hi1 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
    have h2 : b ^ 3 ≥ 4 * b - 4 := by nlinarith [sq_nonneg (b - 2), sq_nonneg (b - 1), mul_nonneg (by linarith : (0 : ℝ) ≤ b) (sq_nonneg (b - 2))]
    have h3 : 0 < b⁻¹ ^ 3 := by positivity
    have : y = b - 6 := by change y = y + 6 - 6; ring
    by_cases h4 : b ≤ 2
    · have := G_ge hb
      linarith
    · unfold G
      nlinarith [mul_pos (by linarith : (0 : ℝ) < b - 2) h0, mul_pos (mul_pos (by linarith : (0 : ℝ) < b - 2) h0) h0]
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc hb (G_cont.mono Icc_subset_Ici_self) (show y ∈ Icc (G 1) (G b) from ⟨G_one ▸ hy, h1⟩)
  exact ⟨⟨r, hr.1⟩, Subtype.ext h⟩
def Gh : Ici (1 : ℝ) ≃ₜ Ici (-4 : ℝ) := (G'_mono.orderIsoOfSurjective _ G'_surj).toHomeomorph
/-- `R(u)` is the number `r ≥ 1` with `G(r) = -4u`, for `u ≤ 1` -/
def R (u : ℝ) : ℝ := (Gh.symm ⟨max (-4) (-4 * u), mem_Ici.2 (le_max_left _ _)⟩).1
theorem R_cont : Continuous R := by
  unfold R
  exact continuous_subtype_val.comp (Gh.symm.continuous.comp ((continuous_const.max (continuous_const.mul continuous_id)).subtype_mk _))
theorem R_ge (u : ℝ) : 1 ≤ R u := mem_Ici.1 (Gh.symm ⟨max (-4) (-4 * u), mem_Ici.2 (le_max_left _ _)⟩).2
theorem R_pos (u : ℝ) : 0 < R u := by linarith [R_ge u]
theorem G_R {u : ℝ} (hu : u ≤ 1) : G (R u) = -4 * u := by
  have h1 : Gh (Gh.symm ⟨max (-4) (-4 * u), mem_Ici.2 (le_max_left _ _)⟩) = _ := Gh.apply_symm_apply _
  have h2 : G (R u) = max (-4) (-4 * u) := congrArg Subtype.val h1
  rw [h2, max_eq_right (by linarith)]
theorem lt_R {u r : ℝ} (hu : u ≤ 1) (hr : 1 ≤ r) : r < R u ↔ G r + 4 * u < 0 := by
  rw [← G_mono.lt_iff_lt hr (R_ge u), G_R hu]; constructor <;> intro h <;> linarith
theorem R_lt {u r : ℝ} (hu : u ≤ 1) (hr : 1 ≤ r) : R u < r ↔ 0 < G r + 4 * u := by
  rw [← G_mono.lt_iff_lt (R_ge u) hr, G_R hu]; constructor <;> intro h <;> linarith
theorem R_eq {u r : ℝ} (hu : u ≤ 1) (hr : 1 ≤ r) : r = R u ↔ G r + 4 * u = 0 := by
  rw [← G_mono.eq_iff_eq hr (R_ge u), G_R hu]; constructor <;> intro h <;> linarith
theorem R_one {u : ℝ} (hu : u ≤ 1) : R u = 1 ↔ u = 1 := by
  rw [eq_comm, R_eq hu le_rfl, G_one]; constructor <;> intro h <;> linarith

/-! ### the equation in polar coordinates -/

/-- `u(t) = Re(t³)/|t|³`, the number `cos 3θ` -/
def uu (t : ℂ) : ℝ := (t ^ 3).re / ‖t‖ ^ 3
theorem uu_le (t : ℂ) : uu t ≤ 1 := by
  unfold uu
  refine div_le_one_of_le₀ ?_ (by positivity)
  rw [← norm_pow]; exact Complex.re_le_norm _
theorem uu_ge (t : ℂ) : -1 ≤ uu t := by
  unfold uu
  by_cases h : t = 0
  · rw [h]; norm_num
  · rw [le_div_iff₀ (by positivity), ← norm_pow]
    linarith [neg_abs_le (t ^ 3).re, Complex.abs_re_le_norm (t ^ 3)]
theorem uu_smul {r : ℝ} (hr : 0 < r) (t : ℂ) : uu (r * t) = uu t := by
  unfold uu
  rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow, mul_div_mul_left _ _ (pow_pos hr 3).ne']
theorem uu_cont {t : ℂ} (ht : t ≠ 0) : ContinuousAt uu t := by
  unfold uu
  exact ((Complex.continuous_re.comp (continuous_pow 3)).continuousAt).div (continuous_norm.pow 3).continuousAt (pow_ne_zero _ (norm_ne_zero_iff.2 ht))

theorem nsq (a : ℂ) : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
/-- the difference of the squares -/
theorem diff {t : ℂ} (ht : t ≠ 0) : ‖t ^ 4 + 2 * t‖ ^ 2 - ‖2 * t ^ 3 + 1‖ ^ 2 = (‖t‖ ^ 2 - 1) * ‖t‖ ^ 3 * (G ‖t‖ + 4 * uu t) := by
  have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  have h1 : ‖t ^ 4 + 2 * t‖ ^ 2 = ‖t‖ ^ 2 * (‖t‖ ^ 6 + 4 * (t ^ 3).re + 4) := by
    rw [show t ^ 4 + 2 * t = t * (t ^ 3 + 2) by ring, norm_mul, mul_pow, nsq (t ^ 3 + 2)]
    have : ‖t‖ ^ 6 = (t ^ 3).re ^ 2 + (t ^ 3).im ^ 2 := by rw [← nsq, norm_pow]; ring
    rw [this]; simp; ring_nf; tauto
  have h2 : ‖2 * t ^ 3 + 1‖ ^ 2 = 4 * ‖t‖ ^ 6 + 4 * (t ^ 3).re + 1 := by
    have : ‖t‖ ^ 6 = (t ^ 3).re ^ 2 + (t ^ 3).im ^ 2 := by rw [← nsq, norm_pow]; ring
    rw [nsq, this]; simp; ring
  rw [h1, h2]; unfold G uu
  field_simp; ring
theorem lt_iff {t : ℂ} (h1 : 1 < ‖t‖) : (‖t ^ 4 + 2 * t‖ < ‖2 * t ^ 3 + 1‖ ↔ G ‖t‖ + 4 * uu t < 0) := by
  have ht : t ≠ 0 := by rintro rfl; norm_num at h1
  have hp : 0 < (‖t‖ ^ 2 - 1) * ‖t‖ ^ 3 := mul_pos (by nlinarith) (by positivity)
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_neg, diff ht]
  exact ⟨fun h => by by_contra hn; exact absurd h (not_lt.2 (mul_nonneg hp.le (not_lt.1 hn))), fun h => mul_neg_of_pos_of_neg hp h⟩
theorem mem_Gam {t : ℂ} (ht : t ≠ 0) : t ∈ Gam ↔ ‖t‖ = 1 ∨ G ‖t‖ + 4 * uu t = 0 := by
  have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  change ‖_‖ = ‖_‖ ↔ _
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_eq_zero, diff ht, mul_eq_zero, mul_eq_zero, or_iff_left (pow_pos h0 3).ne']
  refine or_congr ?_ Iff.rfl
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num
theorem zero_nGam : (0 : ℂ) ∉ Gam := fun h => by
  have h : ‖(0 : ℂ) ^ 4 + 2 * 0‖ = ‖2 * (0 : ℂ) ^ 3 + 1‖ := h
  norm_num at h
/-- `M(t) = R(u(t))` -/
def Mm (t : ℂ) : ℝ := R (uu t)
theorem Mm_ge (t : ℂ) : 1 ≤ Mm t := R_ge _
theorem Mm_pos (t : ℂ) : 0 < Mm t := R_pos _
theorem Mm_smul {r : ℝ} (hr : 0 < r) (t : ℂ) : Mm (r * t) = Mm t := congrArg R (uu_smul hr t)
theorem Mm_cont {t : ℂ} (ht : t ≠ 0) : ContinuousAt Mm t := R_cont.continuousAt.comp (uu_cont ht)
theorem Mm_bdd : ∃ K : ℝ, ∀ t, Mm t ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn R_cont.continuousOn
  exact ⟨K, fun t => (le_abs_self _).trans (hK _ ⟨uu_ge t, uu_le t⟩)⟩

/-- the graph in polar coordinates: `|t|` is `1`, `M(t)` or `1/M(t)` -/
theorem mem_Gam' {t : ℂ} (ht : t ≠ 0) : t ∈ Gam ↔ ‖t‖ = 1 ∨ ‖t‖ = Mm t ∨ ‖t‖ = (Mm t)⁻¹ := by
  have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  rw [mem_Gam ht]
  refine or_congr Iff.rfl ?_
  rcases le_total 1 ‖t‖ with h | h
  · rw [← R_eq (uu_le t) h]
    refine ⟨Or.inl, ?_⟩
    rintro (h1 | h1)
    · exact h1
    · have h2 : (Mm t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Mm_ge t)
      have h3 : ‖t‖ = 1 := le_antisymm (h1 ▸ h2) h
      have h4 : Mm t = 1 := by rw [h3] at h1; exact inv_eq_one.1 h1.symm
      rw [h3]; exact h4.symm
  · rw [← G_inv, ← R_eq (uu_le t) ((one_le_inv₀ h0).2 h)]
    constructor
    · intro h1; right; rw [← inv_inv ‖t‖, h1]; rfl
    · rintro (h1 | h1)
      · have h3 : ‖t‖ = 1 := le_antisymm h (h1 ▸ Mm_ge t)
        rw [h3, inv_one, ← h3]; exact h1
      · rw [h1, inv_inv]; rfl

/-! ### the angle -/
open Complex (I)

/-- `E(x) = exp(2πi x/3)` -/
def E (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x / 3 : ℝ) * I)
theorem E_norm (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem E_ne (x : ℝ) : E x ≠ 0 := Complex.exp_ne_zero _
theorem E_cont : Continuous E := by unfold E; fun_prop
theorem E_cube (x : ℝ) : E x ^ 3 = Complex.exp ((2 * Real.pi * x : ℝ) * I) := by
  unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
theorem E_sub (x y : ℝ) : E x / E y = E (x - y) := by unfold E; rw [← Complex.exp_sub]; congr 1; push_cast; ring
theorem E_eq {x y : ℝ} : E x = E y ↔ ∃ n : ℤ, x = y + 3 * n := by
  unfold E
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ((x : ℝ) : ℂ) = ((y + 3 * n : ℝ) : ℂ) := by
      push_cast at h ⊢
      have h2 : (2 * Real.pi * I / 3 : ℂ) * (x - (y + 3 * n)) = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by simp [hp]))
    exact_mod_cast h1
  · rw [h]; push_cast; ring
theorem nrm {r : ℝ} (hr : 0 < r) (x : ℝ) : ‖(r : ℂ) * E x‖ = r := by rw [norm_mul, E_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
theorem uu_E {r : ℝ} (hr : 0 < r) (x : ℝ) : uu (r * E x) = Real.cos (2 * Real.pi * x) := by
  rw [uu_smul hr]; unfold uu
  rw [E_norm, E_cube, Complex.exp_ofReal_mul_I_re]; norm_num
theorem pol_inj {r r' x x' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : (r : ℂ) * E x = r' * E x') : r = r' ∧ ∃ n : ℤ, x = x' + 3 * n := by
  have h1 := congrArg norm h
  rw [nrm hr, nrm hr'] at h1
  subst h1
  exact ⟨rfl, E_eq.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h)⟩
/-- each `t ≠ 0` has an angle -/
theorem pol_ex {t : ℂ} (ht : t ≠ 0) : ∃ (k : Fin 3) (x : ℝ), 0 ≤ x ∧ x < 1 ∧ t = (‖t‖ : ℂ) * E ((k : ℕ) + x) := by
  let y : ℝ := 3 * (t.arg / (2 * Real.pi))
  have hy : t = (‖t‖ : ℂ) * E y := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I t]
    unfold E; congr 3
    refine congrArg Complex.ofReal ?_
    change t.arg = 2 * Real.pi * (3 * (t.arg / (2 * Real.pi))) / 3
    have := Real.pi_ne_zero
    field_simp
  let n : ℤ := ⌊y⌋
  refine ⟨⟨(n % 3).toNat, by omega⟩, Int.fract y, Int.fract_nonneg y, Int.fract_lt_one y, ?_⟩
  have h1 : E y = E (((n % 3).toNat : ℕ) + Int.fract y) := by
    refine E_eq.2 ⟨n / 3, ?_⟩
    have h2 : (((n % 3).toNat : ℕ) : ℤ) + 3 * (n / 3) = n := by omega
    have h3 : (((n % 3).toNat : ℕ) : ℝ) + 3 * ((n / 3 : ℤ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
    have h4 : (n : ℝ) + Int.fract y = y := Int.floor_add_fract y
    linarith
  rw [← h1]; exact hy
/-- the angle is unique -/
theorem ang_uniq {k k' : Fin 3} {x x' : ℝ} (hx : 0 < x) (hx1 : x < 1) (hx' : 0 ≤ x') (hx1' : x' < 1) {n : ℤ} (h : ((k : ℕ) : ℝ) + x = ((k' : ℕ) : ℝ) + x' + 3 * n) : k = k' ∧ x = x' := by
  have hk := k.2; have hk' := k'.2
  have h1 : (((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) - 3 * n : ℝ) = x' - x := by push_cast; linarith
  have h2 : (((((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) - 3 * n : ℤ)) : ℝ) = x' - x := by push_cast; push_cast at h1; linarith
  have h3 : ((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) - 3 * n = 0 := by
    have a : (((((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) - 3 * n : ℤ)) : ℝ) < 1 := by rw [h2]; linarith
    have b : (-1 : ℝ) < (((((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) - 3 * n : ℤ)) : ℝ) := by rw [h2]; linarith
    have a : ((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) - 3 * n < 1 := by exact_mod_cast a
    have b : -1 < ((k : ℕ) : ℤ) - ((k' : ℕ) : ℤ) - 3 * n := by exact_mod_cast b
    omega
  refine ⟨Fin.ext (by omega), ?_⟩
  rw [h3] at h2; push_cast at h2; linarith
theorem cos_one {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : Real.cos (2 * Real.pi * x) ≠ 1 := fun h => by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
  have hp := Real.pi_pos
  have h1 : (n : ℝ) = x := by
    have : (2 * Real.pi) * ((n : ℝ) - x) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have a : (0 : ℝ) < n := h1 ▸ hx
  have b : (n : ℝ) < 1 := h1 ▸ hx1
  have a : 0 < n := by exact_mod_cast a
  have b : n < 1 := by exact_mod_cast b
  omega
theorem Mm_E {r : ℝ} (hr : 0 < r) (x : ℝ) : Mm (r * E x) = R (Real.cos (2 * Real.pi * x)) := congrArg R (uu_E hr x)
theorem cube_one {r : ℝ} (hr : 0 < r) {x : ℝ} : ((r : ℂ) * E x) ^ 3 = 1 ↔ r = 1 ∧ Real.cos (2 * Real.pi * x) = 1 := by
  rw [mul_pow, E_cube]
  constructor
  · intro h
    have h1 := congrArg norm h
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_one] at h1
    have h2 : r = 1 := (pow_eq_one_iff_of_nonneg hr.le (by norm_num)).1 h1
    refine ⟨h2, ?_⟩
    rw [h2] at h
    have h3 := congrArg Complex.re h
    rw [Complex.ofReal_one, one_pow, one_mul, Complex.exp_ofReal_mul_I_re] at h3
    simpa using h3
  · rintro ⟨rfl, h⟩
    have h1 : Real.sin (2 * Real.pi * x) = 0 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * x); rw [h] at this; nlinarith
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h, h1]; simp

/-! ### the vertices and the arcs -/

/-- the radii `1`, `R` and `1/R` -/
def rad (j : Fin 3) (u : ℝ) : ℝ := ![1, R u, (R u)⁻¹] j
theorem rad_pos (j : Fin 3) (u : ℝ) : 0 < rad j u := by
  fin_cases j
  exacts [one_pos, R_pos u, inv_pos.2 (R_pos u)]
theorem rad_cont (j : Fin 3) : Continuous (rad j) := by
  fin_cases j
  exacts [continuous_const, R_cont, R_cont.inv₀ fun u => (R_pos u).ne']
theorem rad_one (j : Fin 3) : rad j 1 = 1 := by
  have h : R 1 = 1 := (R_one le_rfl).2 rfl
  fin_cases j
  · rfl
  · exact h
  · change (R 1)⁻¹ = 1; rw [h, inv_one]
theorem rad_inj {u : ℝ} (hu : u ≤ 1) (h1 : u ≠ 1) {j j' : Fin 3} (h : rad j u = rad j' u) : j = j' := by
  have a : 1 < R u := lt_of_le_of_ne (R_ge u) fun h => h1 ((R_one hu).1 h.symm)
  have b : (R u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ a
  fin_cases j <;> fin_cases j'
  · rfl
  · exact absurd (show (1 : ℝ) = R u from h) a.ne
  · exact absurd (show (1 : ℝ) = (R u)⁻¹ from h) b.ne'
  · exact absurd (show R u = (1 : ℝ) from h) a.ne'
  · rfl
  · exact absurd (show R u = (R u)⁻¹ from h) (b.trans a).ne'
  · exact absurd (show (R u)⁻¹ = (1 : ℝ) from h) b.ne
  · exact absurd (show (R u)⁻¹ = R u from h) (b.trans a).ne
  · rfl

/-- the arc with the radius `j` in the sector `k` -/
def gam (e : Fin 3 × Fin 3) (x : ℝ) : ℂ := (rad e.1 (Real.cos (2 * Real.pi * x)) : ℂ) * E ((e.2 : ℕ) + x)
theorem gam_cont (e : Fin 3 × Fin 3) : Continuous (gam e) := by
  unfold gam
  exact (Complex.continuous_ofReal.comp ((rad_cont _).comp (by fun_prop))).mul (E_cont.comp (by fun_prop))
theorem cos_nat (k : ℕ) (x : ℝ) : Real.cos (2 * Real.pi * (k + x)) = Real.cos (2 * Real.pi * x) := by
  rw [show 2 * Real.pi * ((k : ℝ) + x) = 2 * Real.pi * x + k * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]

theorem cos_le (x : ℝ) : Real.cos (2 * Real.pi * x) ≤ 1 := Real.cos_le_one _

/-- **the graph**: 3 vertices and 9 arcs -/
theorem graph :
    ({t : ℂ | t ^ 3 = 1}.ncard = 3 ∧ {t : ℂ | t ^ 3 = 1} ⊆ Gam) ∧
    (∀ e, Continuous (gam e) ∧ InjOn (gam e) (Icc 0 1) ∧ gam e 0 ^ 3 = 1 ∧ gam e 1 ^ 3 = 1 ∧ ∀ x ∈ Ioo (0 : ℝ) 1, gam e x ^ 3 ≠ 1) ∧
    (∀ e e', ∀ x ∈ Ioo (0 : ℝ) 1, ∀ x' ∈ Ioo (0 : ℝ) 1, gam e x = gam e' x' → e = e' ∧ x = x') ∧
    Gam = {t | t ^ 3 = 1} ∪ ⋃ e, gam e '' Ioo 0 1 := by
  have hV : ∀ t : ℂ, t ^ 3 = 1 → t ∈ Gam := fun t h => by
    change ‖_‖ = ‖_‖
    have h1 : ‖t‖ = 1 := by
      have := congrArg norm h; rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
    rw [show t ^ 4 + 2 * t = t * (t ^ 3 + 2) by ring, norm_mul, h, h1]; norm_num
  have hG : ∀ e, ∀ x ∈ Ioo (0 : ℝ) 1, gam e x ∈ Gam := fun e x hx => by
    have hp := rad_pos e.1 (Real.cos (2 * Real.pi * x))
    refine (mem_Gam' (mul_ne_zero (Complex.ofReal_ne_zero.2 hp.ne') (E_ne _))).2 ?_
    rw [nrm hp, Mm_E hp, cos_nat]
    obtain ⟨j, k⟩ := e
    fin_cases j
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  refine ⟨⟨RankTwoQuotient.cubes one_ne_zero, hV⟩, fun e => ⟨gam_cont e, fun x hx x' hx' h => ?_, ?_, ?_, fun x hx h => ?_⟩, fun e e' x hx x' hx' h => ?_, ?_⟩
  · obtain ⟨-, n, hn⟩ := pol_inj (rad_pos _ _) (rad_pos _ _) h
    have h1 : x - x' = 3 * n := by linarith
    have a : (n : ℝ) < 1 := by linarith [hx.2, hx'.1]
    have b : (-1 : ℝ) < n := by linarith [hx.1, hx'.2]
    have a : n < 1 := by exact_mod_cast a
    have b : -1 < n := by exact_mod_cast b
    have : n = 0 := by omega
    rw [this] at h1; push_cast at h1; linarith
  · have h1 : Real.cos (2 * Real.pi * 0) = 1 := by simp
    unfold gam
    exact (cube_one (rad_pos _ _)).2 ⟨by rw [h1, rad_one], by rw [cos_nat, h1]⟩
  · have h1 : Real.cos (2 * Real.pi * 1) = 1 := by simp
    unfold gam
    exact (cube_one (rad_pos _ _)).2 ⟨by rw [h1, rad_one], by rw [cos_nat, h1]⟩
  · have h1 := ((cube_one (rad_pos _ _)).1 h).2
    rw [cos_nat] at h1; exact cos_one hx.1 hx.2 h1
  · obtain ⟨h1, n, hn⟩ := pol_inj (rad_pos _ _) (rad_pos _ _) h
    obtain ⟨h2, h3⟩ := ang_uniq hx.1 hx.2 hx'.1.le hx'.2 hn
    subst h3
    exact ⟨Prod.ext (rad_inj (cos_le _) (cos_one hx.1 hx.2) h1) h2, rfl⟩
  · refine Subset.antisymm (fun t ht => ?_) (union_subset hV (iUnion_subset fun e => ?_))
    · have h0 : t ≠ 0 := by rintro rfl; exact zero_nGam ht
      obtain ⟨k, x, hx, hx1, e⟩ := pol_ex h0
      have hn := norm_pos_iff.2 h0
      have hM : Mm t = R (Real.cos (2 * Real.pi * x)) := by
        conv_lhs => rw [e]
        rw [Mm_E hn, cos_nat]
      rcases hx.eq_or_lt with h | h
      · left
        have h1 : Mm t = 1 := by rw [hM, ← h]; simp; exact (R_one le_rfl).2 rfl
        have h2 : ‖t‖ = 1 := by
          rcases (mem_Gam' h0).1 ht with h3 | h3 | h3
          · exact h3
          · rw [h3, h1]
          · rw [h3, h1, inv_one]
        change t ^ 3 = 1
        rw [e]; exact (cube_one hn).2 ⟨h2, by rw [cos_nat, ← h]; simp⟩
      · right
        have : ∃ j, ‖t‖ = rad j (Real.cos (2 * Real.pi * x)) := by
          rcases (mem_Gam' h0).1 ht with h3 | h3 | h3
          · exact ⟨0, h3⟩
          · exact ⟨1, h3.trans hM⟩
          · exact ⟨2, h3.trans (by rw [hM]; rfl)⟩
        obtain ⟨j, hj⟩ := this
        exact mem_iUnion.2 ⟨(j, k), x, ⟨h, hx1⟩, by unfold gam; rw [← hj]; exact e.symm⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hG e x hx
end MilnorFibres.RankTwoGraph
end
#print axioms MilnorFibres.RankTwoGraph.graph
