/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DetOneSubSmul
public import Library.ParkingComplex.Step79.Kit
public import Library.ParkingComplex.Step76.OneSheet
public import Library.ParkingComplex.Step80.Opt77

@[expose] public section

/-!
# Two cost functions, and the end of the angle interval

HAND PROOF.
1. (`slackG`) Let `v > 0` be the Perron vector of the matrix `(cos(π/m_ij))`, with the eigenvalue `cos(π/h)`. Let `g` satisfy `g(j-1) + g(j+1) = 2q g(j)` with `q ≥ cos(π/h)` and `g ≥ 0` on `1, …, h`. Give the root of the node `i` in the column `j` the cost `v_i g(j)`. The sum over the neighbours is `2 cos(π/h) v_i g(j) ≤ 2q v_i g(j)`. So the cost has nonnegative slack in each mesh relation.
2. (`g1_rec`, `g2_rec`, `two`) The functions `sin(jω)` and `sin(jω) + k sin((j-1)ω)` satisfy this recursion with `q = cos ω`. If `0 < ω < π/h` and `sin((h+1)ω) + k sin(hω) = 0`, the two costs have the values that the contraction argument needs at the first and the last column.
3. (`root_low`) Let `f(ω) = sin((h+1)ω) + k sin(hω)` with `k ≥ 0`. For `0 < ω < π/(h+1)` both terms are `≥ 0` and the first one is positive. So each zero of `f` in `(0, π/h)` is at least `π/(h+1)`.
4. (`ff_anti`) On `[π/(h+1), π/h)` both sines have their arguments in `[π/2, 3π/2]`, as `h ≥ 2`, and `sin` is strictly decreasing there. So `f` is strictly decreasing.
5. (`root_unique`) `f(π/(h+1)) ≥ 0` and `f(π/h) < 0`. So `f` has a zero in the interval, and only one by step 4.

FIDELITY. This is a support file. It states no printed result.
-/

namespace FUSSK

open Module SGAL FANCHAR

section Grow

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V} [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]

variable {T : Deck G} {lev : V → ℤ} {a b : ι → V} {Gm : Matrix ι ι ℝ} (hP : Gal.Pair T lev a b Gm)

variable {H : Type} [AddCommGroup H] [Module ℝ H] {bA bB : Basis (ι × ℤ) ℝ H} {sh : H →ₗ[ℝ] H}

variable (hd : Dat bA bB (fun i => lev (a i)) (fun j => lev (b j)) G.h sh)

variable (ρ : H →ₗ[ℝ] V) (hρA : ∀ i m, ρ (bA (i, m)) = T.f m (a i)) (hρB : ∀ j m, ρ (bB (j, m)) = T.f m (b j))

local notation "CC" => CL T (Finset.univ.image a) lev

local notation "DD" => CL T (Finset.univ.image b) lev

local notation "τA" => tm (fun i => lev (a i)) ((G.h : ℤ) + 2)

local notation "τB" => tm (fun j => lev (b j)) ((G.h : ℤ) + 2)

local notation "VVV" => VV bA bB (fun i => lev (a i)) (fun j => lev (b j)) G.h sh

variable {f0 f1 f2 : ℤ → ℤ → V → ℝ} {m0 δ0 Δ0 δ m k K0 : ℝ}

/-- the data of the two costs -/
structure Two (G : Gal V) (f0 f1 f2 : ℤ → ℤ → V → ℝ) (k m δ K0 : ℝ) : Prop where
  hk : 0 ≤ k
  hm : 0 ≤ m
  hδ : 0 < δ
  hK : 0 ≤ K0
  sl1 : ∀ t, G.Slack t (f1 t)
  sl2 : ∀ t, G.Slack t (f2 t)
  hi0 : ∀ t a, a ∈ G.Fr (t + G.h) → f2 t (t + G.h) a = 0
  lo0 : ∀ t a, a ∈ G.Fr t → f1 (t + 1) t a = 0
  e1 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f2 t s a + k * f2 (t - 1) s a ≤ m * f1 t s a
  e2 : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a + k * f1 (t + 1) s a ≤ f2 t s a
  lo : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → δ ≤ f1 t s a
  cmp : ∀ t s a, a ∈ G.Fr s → t ≤ s → s < t + G.h → f1 t s a ≤ K0 * f0 t s a

end Grow

end FUSSK

namespace FUSSK

open Finset SGINST

open F1 F16 F74

open HXT190 (gT frameB posSys)

section Costs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

local notation "V" => (B →₀ ℝ)

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the cost with the profile `g`: node weight times the value of `g` at the number of the column -/
noncomputable def cst (v : B → ℝ) (g : ℤ → ℝ) (t s : ℤ) (a : V) : ℝ := hgt cs χ v s a * g (s - t + 1)

theorem slackG {v : B → ℝ} (hv : ∀ i, 0 < v i) (hper : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / (χ.order : ℝ)) * v i)
    {g : ℤ → ℝ} {q : ℝ} (hg : ∀ j, g (j - 1) + g (j + 1) = 2 * q * g j) (hp : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order → 0 ≤ g j)
    (hq : Real.cos (Real.pi / (χ.order : ℝ)) ≤ q) (t : ℤ) : (gal cs χ hM).Slack t (cst cs χ v g t) := by
  classical
  intro s h3 h4 a ha
  rw [gal_h] at h4
  obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
  rw [gal_Fr, sum_Frm]
  have h1 : rt cs χ s i = -rt cs χ (s + 1) i := by rw [rt_succ cs χ s hi, neg_neg]
  set S := g (s - t + 2) with hS
  have hSnn : 0 ≤ S := hp _ (by omega) (by omega)
  have e1 : ∀ j ∈ univ.filter (fun j => χ.colour j = tc (s + 1)),
      (gal cs χ hM).B (rt cs χ s i) (rt cs χ (s + 1) j) * cst cs χ v g t (s + 1) (rt cs χ (s + 1) j)
        = 2 * S * (F9.cosMatrix M i j * v j) := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    have hij : i ≠ j := by
      rintro rfl; rw [hi, tc_succ] at hj'; revert hj'; cases tc s <;> decide
    have h5 : (gal cs χ hM).B (rt cs χ s i) (rt cs χ (s + 1) j) = 2 * F9.cosMatrix M i j := by
      change B2 M _ _ = _
      rw [h1, map_neg, LinearMap.neg_apply]
      unfold rt
      rw [B2_rep, B2_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot, F9.Plane.cosMatrix_apply,
        ite_eq_right hij]; ring
    rw [h5, cst, hgt_rt, show s + 1 - t + 1 = s - t + 2 by ring, ← hS]; ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
  have e2 : ∑ j ∈ univ.filter (fun j => χ.colour j = tc (s + 1)), F9.cosMatrix M i j * v j
      = Real.cos (Real.pi / (χ.order : ℝ)) * v i := by
    rw [← hper i]
    refine Finset.sum_subset (filter_subset _ _) fun j _ hj => ?_
    have hj' : χ.colour i = χ.colour j := by
      have : χ.colour j ≠ tc (s + 1) := fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [tc_succ] at this
      rw [hi]; revert this; cases χ.colour j <;> cases tc s <;> simp
    rw [F9.Plane.cosMatrix_eq_zero_of_colour_eq (F16.Glue.toF9 χ) hj', zero_mul]
  rw [e2]
  have e3 : cst cs χ v g t s (rt cs χ s i) + cst cs χ v g t (s + 2) ((gal cs χ hM).c (rt cs χ s i)) = v i * (2 * q * S) := by
    rw [gal_c, ← rt_two, cst, cst, hgt_rt, hgt_rt, ← mul_add, hS, ← hg]
    congr 3 <;> ring
  rw [e3]
  have := mul_le_mul_of_nonneg_right hq (mul_nonneg hSnn (hv i).le)
  nlinarith

/-- the profile of the first cost -/
noncomputable def g1 (ω : ℝ) (j : ℤ) : ℝ := Real.sin ((j : ℝ) * ω)

/-- the profile of the second cost -/
noncomputable def g2 (k ω : ℝ) (j : ℤ) : ℝ := Real.sin ((j : ℝ) * ω) + k * Real.sin (((j : ℝ) - 1) * ω)

theorem g1_rec (ω : ℝ) (j : ℤ) : g1 ω (j - 1) + g1 ω (j + 1) = 2 * Real.cos ω * g1 ω j := by
  unfold g1; push_cast; exact sin_mesh _ _

theorem g2_eq (k ω : ℝ) (j : ℤ) : g2 k ω j = g1 ω j + k * g1 ω (j - 1) := by unfold g2 g1; push_cast; rfl

theorem g2_rec (k ω : ℝ) (j : ℤ) : g2 k ω (j - 1) + g2 k ω (j + 1) = 2 * Real.cos ω * g2 k ω j := by
  have h1 := g1_rec ω j
  have h2 := g1_rec ω (j - 1)
  rw [sub_add_cancel] at h2
  rw [g2_eq, g2_eq, g2_eq, add_sub_cancel_right]
  linear_combination h1 + k * h2

include hM in
/-- the two costs have all properties of the contraction -/
theorem two {k ω : ℝ} (hk : 0 ≤ k) (h0 : 0 < ω) (h1 : ω < Real.pi / χ.order) (hr : Real.sin ((χ.order + 1) * ω) + k * Real.sin (χ.order * ω) = 0) :
    ∃ (v v' : B → ℝ) (m0 δ0 Δ0 δ K0 : ℝ), SGAL.Cost (gal cs χ hM) (clk cs χ v') m0 δ0 Δ0 ∧
      Two (gal cs χ hM) (clk cs χ v') (cst cs χ v (g1 ω)) (cst cs χ v (g2 k ω)) k (1 + k ^ 2 + 2 * k * Real.cos ω) δ K0 := by
  classical
  obtain ⟨v, hv, hper⟩ := perron cs χ hM
  have hclk := clock cs χ hM
  have : Nonempty B := hM.1
  have h2 : 2 ≤ χ.order := two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hhω : χ.order * ω < Real.pi := by rwa [lt_div_iff₀ (by linarith), mul_comm] at h1
  have hcos : Real.cos (Real.pi / (χ.order : ℝ)) ≤ Real.cos ω :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0.le (div_le_self hpi.le (by linarith)) h1.le
  have p1 : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order → 0 < g1 ω j := fun j a b => by
    have a' : (1 : ℝ) ≤ j := by exact_mod_cast a
    have b' : (j : ℝ) ≤ χ.order := by exact_mod_cast b
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have p2 : ∀ j : ℤ, 1 ≤ j → j ≤ χ.order → 0 ≤ g2 k ω j := fun j a b => by
    rw [g2_eq]
    refine add_nonneg (p1 j a b).le (mul_nonneg hk ?_)
    rcases eq_or_lt_of_le a with rfl | a
    · simp [g1]
    · exact (p1 _ (by omega) (by omega)).le
  obtain ⟨v', δ0, Δ0, hc⟩ := hclk
  have hs1 := slackG cs χ hM hv hper (g := g1 ω) (g1_rec ω) (fun j a b => (p1 j a b).le) hcos
  have hs2 := slackG cs χ hM hv hper (g := g2 k ω) (g2_rec k ω) p2 hcos
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image (univ : Finset B) v univ_nonempty
  obtain ⟨j0, hj0, hj1⟩ := Finset.exists_min_image (Finset.Icc (1 : ℤ) χ.order) (g1 ω) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Icc] at hj0
  have hj0p := p1 j0 hj0.1 hj0.2
  have hδ0 := hc.δpos
  have hsum : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => (hv i).le
  refine ⟨v, v', _, δ0, Δ0, v i0 * g1 ω j0, (∑ i, v i) / δ0, hc, ⟨hk, ?_, mul_pos (hv i0) hj0p, div_nonneg hsum hδ0.le, hs1, hs2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · nlinarith [Real.neg_one_le_cos ω, sq_nonneg (1 - k)]
  · intro t a _
    rw [cst, gal_h, show t + (χ.order : ℤ) - t + 1 = (χ.order : ℤ) + 1 by ring]
    unfold g2
    push_cast
    rw [add_sub_cancel_right, hr, mul_zero]
  · intro t a _
    rw [cst, show t - (t + 1) + 1 = 0 by ring]; simp [g1]
  · intro t s a _ _ _
    refine le_of_eq ?_
    unfold cst
    rw [show s - (t - 1) + 1 = (s - t + 1) + 1 by ring]
    generalize s - t + 1 = j
    have h3 := g1_rec ω j
    rw [g2_eq, g2_eq, add_sub_cancel_right]
    linear_combination (hgt cs χ v s a * k) * h3
  · intro t s a _ _ _
    refine le_of_eq ?_
    unfold cst
    rw [show s - (t + 1) + 1 = (s - t + 1) - 1 by ring, g2_eq]; ring
  · intro t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    rw [cst, hgt_rt]
    exact mul_le_mul (hi0 i (mem_univ i)) (hj1 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hj0p.le (hv i).le
  · intro t s a ha h3 h4
    have h5 := hc.lo t s a ha h3 h4
    rw [gal_h] at h4
    obtain ⟨i, hi, rfl⟩ := (mem_Frm cs χ).mp ha
    calc cst cs χ v (g1 ω) t s (rt cs χ s i) = v i * g1 ω (s - t + 1) := by rw [cst, hgt_rt]
      _ ≤ v i * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) (hv i).le
      _ = v i := mul_one _
      _ ≤ ∑ i, v i := Finset.single_le_sum (fun i _ => (hv i).le) (mem_univ i)
      _ = (∑ i, v i) / δ0 * δ0 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (div_nonneg hsum hδ0.le)

/-- the function whose zero is the end of the interval -/
noncomputable def ff (h : ℕ) (k ω : ℝ) : ℝ := Real.sin ((h + 1) * ω) + k * Real.sin (h * ω)

theorem root_low {h : ℕ} (h2 : 2 ≤ h) {k ω : ℝ} (hk : 0 ≤ k) (h0 : 0 < ω) (h1 : ω < Real.pi / h) (hr : ff h k ω = 0) : Real.pi / (h + 1) ≤ ω := by
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hhω : h * ω < Real.pi := by rwa [lt_div_iff₀ (by linarith), mul_comm] at h1
  by_contra hn
  rw [not_le, lt_div_iff₀ (by linarith)] at hn
  have p1 : 0 < Real.sin ((h + 1) * ω) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have p2 : 0 ≤ k * Real.sin (h * ω) := mul_nonneg hk (Real.sin_pos_of_pos_of_lt_pi (by positivity) hhω).le
  unfold ff at hr; linarith

theorem ff_anti {h : ℕ} (h2 : 2 ≤ h) {k u v : ℝ} (hk : 0 ≤ k) (h0 : Real.pi / (h + 1) ≤ u) (huv : u < v) (h1 : v < Real.pi / h) : ff h k v < ff h k u := by
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hpi := Real.pi_pos
  rw [div_le_iff₀ (by linarith)] at h0
  rw [lt_div_iff₀ (by linarith)] at h1
  have hu : 0 < u := by nlinarith
  have hv2 : v * 2 < Real.pi := by nlinarith
  have hu2 : u * h ≥ Real.pi / 2 := by nlinarith
  have s1 : ∀ y : ℝ, Real.sin y = -Real.sin (y - Real.pi) := fun y => by rw [Real.sin_sub_pi, neg_neg]
  have m1 : Real.sin ((h + 1) * u - Real.pi) < Real.sin ((h + 1) * v - Real.pi) :=
    Real.strictMonoOn_sin ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  have m2 : Real.sin (h * u - Real.pi) < Real.sin (h * v - Real.pi) :=
    Real.strictMonoOn_sin ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  unfold ff
  rw [s1 ((h + 1) * v), s1 (h * v), s1 ((h + 1) * u), s1 (h * u)]
  have := mul_le_mul_of_nonneg_left m2.le hk
  linarith

theorem root_unique {h : ℕ} (h2 : 2 ≤ h) {k : ℝ} (hk : 0 ≤ k) : ∃! ω, 0 < ω ∧ ω < Real.pi / h ∧ ff h k ω = 0 := by
  have h2r : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hle : Real.pi / (h + 1) ≤ Real.pi / h := div_le_div_of_nonneg_left hpi.le (by linarith) (by linarith)
  have a0 : 0 ≤ ff h k (Real.pi / (h + 1)) := by
    unfold ff
    rw [mul_div_cancel₀ _ (by linarith : (h : ℝ) + 1 ≠ 0), Real.sin_pi, zero_add]
    refine mul_nonneg hk (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have a1 : ff h k (Real.pi / h) < 0 := by
    unfold ff
    rw [add_mul, one_mul, mul_div_cancel₀ _ (by linarith : (h : ℝ) ≠ 0), Real.sin_pi, mul_zero, add_zero, add_comm, Real.sin_add_pi]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hpi (by linarith)))
  have hcont : ContinuousOn (ff h k) (Set.Icc (Real.pi / (h + 1)) (Real.pi / h)) := by unfold ff; fun_prop
  obtain ⟨ω, hω, hω0⟩ := intermediate_value_Icc' hle hcont ⟨a1.le, a0⟩
  have hne : ω ≠ Real.pi / h := fun h' => by rw [h'] at hω0; linarith
  refine ⟨ω, ⟨lt_of_lt_of_le (by positivity) hω.1, lt_of_le_of_ne hω.2 hne, hω0⟩, fun u ⟨u0, u1, u2⟩ => ?_⟩
  rcases lt_trichotomy u ω with h' | h' | h'
  · have := ff_anti h2 hk (root_low h2 hk u0 u1 u2) h' (lt_of_le_of_ne hω.2 hne); linarith
  · exact h'
  · have := ff_anti h2 hk hω.1 h' u1; linarith

end Costs

end FUSSK
