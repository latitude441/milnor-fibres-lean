/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ExactId
public import Library.MilnorTools.TorusMapMemPiSphere

@[expose] public section

/-!
# Flat fields for the root system of type `D`: existence, uniqueness and the pairing

HAND PROOF. For the roots `±e_a ± e_b` the file has the linear forms `ra i`, the vectors `rv i`, and the reflection `rs i j` of the root `j` in the root `i`. The rules `ra i (rv i) = 1`, `ra i (rv j) = ra j (rv i)`, `rs i (rs i j) = j` and the formulas of the reflection for `ra` and `rv` are checked in coordinates.
A field `Φ` is flat with the parameter `σ` if `d_ξ Φ = σ Ω_z(ξ) Φ`; here `Ω_z(ξ) W` has the coordinates `(m/2) ∑_(j≠k) ((ξ_k - ξ_j)/(z_k - z_j) (W_k - W_j) + (ξ_k + ξ_j)/(z_k + z_j) (W_k + W_j))`. `root_sum` writes `Ω` as a sum over the roots.
(1) Existence (`fl_exists`). On a convex open set of regular points, the operators `Ω_z(ξ)`, `Ω_z(η)` commute; this is the general theorem `CLSOL.Ac_comm` for a system of forms with the rules above. So the system is integrable, and `CLSOL.grad_ex` gives a solution with a given value at one point.
(2) The operator `Ω_z(ξ)` is symmetric for the pairing `(l, w) = ∑ l_k w_k` (`OmD_symm`). So for a flat field `L` with `-σ` and a flat field `Φ` with `σ`, the derivative of `(L, Φ)` along a segment is `0`, and the pairing is constant (`pair_const`).
(3) Uniqueness (`fl_unique`). Let `Φ`, `Ψ` agree at `z₀`. For a point `z` and a coordinate `k`, take a flat `L` for `-σ` with `L(z) = e_k`. By (2), `Φ_k(z) = (L, Φ)(z₀) = (L, Ψ)(z₀) = Ψ_k(z)`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open Metric Set Filter Topology

namespace DNPOS

variable {n : ℕ}

abbrev CV (n : ℕ) := Fin n → ℂ

/-- index of a root `ε e_a + δ e_b` -/
abbrev Rx (n : ℕ) := {q : Fin n × Fin n // q.1 ≠ q.2} × ℤˣ × ℤˣ

noncomputable def ra (i : Rx n) : CV n →L[ℂ] ℂ := ((i.2.1 : ℤ) : ℂ) • ContinuousLinearMap.proj i.1.1.1 + ((i.2.2 : ℤ) : ℂ) • ContinuousLinearMap.proj i.1.1.2

noncomputable def rv (i : Rx n) : CV n := (1 / 2 : ℂ) • (Pi.single i.1.1.1 ((i.2.1 : ℤ) : ℂ) + Pi.single i.1.1.2 ((i.2.2 : ℤ) : ℂ))

theorem ra_apply (i : Rx n) (x : CV n) : ra i x = ((i.2.1 : ℤ) : ℂ) * x i.1.1.1 + ((i.2.2 : ℤ) : ℂ) * x i.1.1.2 := by simp [ra]

theorem rv_apply (i : Rx n) (k : Fin n) : rv i k = (1 / 2 : ℂ) * ((if k = i.1.1.1 then ((i.2.1 : ℤ) : ℂ) else 0) + (if k = i.1.1.2 then ((i.2.2 : ℤ) : ℂ) else 0)) := by
  simp [rv, Pi.single_apply]

def rt (i : Rx n) (c : Fin n) : ℤˣ := if c = i.1.1.1 ∨ c = i.1.1.2 then -(i.2.1 * i.2.2) else 1

def rs (i j : Rx n) : Rx n :=
  (⟨(Equiv.swap i.1.1.1 i.1.1.2 j.1.1.1, Equiv.swap i.1.1.1 i.1.1.2 j.1.1.2), fun h => j.1.2 ((Equiv.swap _ _).injective h)⟩, rt i j.1.1.1 * j.2.1, rt i j.1.1.2 * j.2.2)

theorem rt_swap (i : Rx n) (c : Fin n) : rt i (Equiv.swap i.1.1.1 i.1.1.2 c) = rt i c := by
  unfold rt
  by_cases h1 : c = i.1.1.1
  · subst h1; simp
  by_cases h2 : c = i.1.1.2
  · subst h2; simp
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem rt_sq (i : Rx n) (c : Fin n) : rt i c * rt i c = 1 := Int.units_mul_self _

theorem rs_invol (i j : Rx n) : rs i (rs i j) = j := by
  obtain ⟨⟨⟨a, b⟩, h⟩, e, d⟩ := j
  unfold rs
  simp only [rt_swap, ← mul_assoc, rt_sq, one_mul, Equiv.swap_apply_self]

theorem usq (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem ra_rv (i j : Rx n) : ra i (rv j) = ra j (rv i) := by
  rw [ra_apply, ra_apply, rv_apply, rv_apply, rv_apply, rv_apply]
  have h1 : ∀ (p q : Fin n) (A B : ℂ), A * (if p = q then B else 0) = B * (if q = p then A else 0) := fun p q A B => by
    by_cases h : p = q
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]
  linear_combination (1 / 2 : ℂ) * (h1 i.1.1.1 j.1.1.1 ((i.2.1 : ℤ) : ℂ) ((j.2.1 : ℤ) : ℂ) + h1 i.1.1.1 j.1.1.2 ((i.2.1 : ℤ) : ℂ) ((j.2.2 : ℤ) : ℂ) +
    h1 i.1.1.2 j.1.1.1 ((i.2.2 : ℤ) : ℂ) ((j.2.1 : ℤ) : ℂ) + h1 i.1.1.2 j.1.1.2 ((i.2.2 : ℤ) : ℂ) ((j.2.2 : ℤ) : ℂ))

theorem ra_self (i : Rx n) : ra i (rv i) = 1 := by
  rw [ra_apply, rv_apply, rv_apply]
  have h := i.1.2
  simp only [if_true, if_neg h, if_neg (Ne.symm h)]
  linear_combination (1 / 2 : ℂ) * (usq i.2.1 + usq i.2.2)

/-- the reflection of one coordinate -/
theorem refl_coord (i : Rx n) (c : Fin n) (x : CV n) : ((rt i c : ℤ) : ℂ) * x (Equiv.swap i.1.1.1 i.1.1.2 c) = x c - 2 * rv i c * ra i x := by
  have h := i.1.2
  have u1 := usq i.2.1
  have u2 := usq i.2.2
  rw [rv_apply, ra_apply]
  by_cases h1 : c = i.1.1.1
  · subst h1
    simp only [rt, true_or, if_true, if_neg h, Equiv.swap_apply_left]
    push_cast
    linear_combination (x i.1.1.1) * u1
  by_cases h2 : c = i.1.1.2
  · subst h2
    simp only [rt, or_true, if_true, if_neg (Ne.symm h), Equiv.swap_apply_right]
    push_cast
    linear_combination (x i.1.1.2) * u2
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [rt, h1, h2]

theorem ra_rs (i j : Rx n) (x : CV n) : ra (rs i j) x = ra j x - 2 * ra j (rv i) * ra i x := by
  have h1 := refl_coord i j.1.1.1 x
  have h2 := refl_coord i j.1.1.2 x
  rw [ra_apply (rs i j), ra_apply j x, ra_apply j (rv i)]
  simp only [rs]
  push_cast
  linear_combination ((j.2.1 : ℤ) : ℂ) * h1 + ((j.2.2 : ℤ) : ℂ) * h2

theorem rv_rs (i j : Rx n) : rv (rs i j) = rv j - (2 * ra j (rv i)) • rv i := by
  funext k
  have key : ∀ (c : Fin n) (A : ℂ), (if k = Equiv.swap i.1.1.1 i.1.1.2 c then ((rt i c : ℤ) : ℂ) * A else 0) = (if k = c then A else 0) - 2 * (A * rv i c) * (2 * rv i k) := by
    intro c A
    have h3 := refl_coord i c (Pi.single k (1 : ℂ))
    have h4 : ra i (Pi.single k 1) = 2 * rv i k := by
      rw [ra_apply, rv_apply]
      simp only [Pi.single_apply, eq_comm (a := k)]
      split_ifs <;> ring
    rw [h4] at h3
    simp only [Pi.single_apply] at h3
    have h5 : (if k = Equiv.swap i.1.1.1 i.1.1.2 c then ((rt i c : ℤ) : ℂ) * A else 0) = ((rt i c : ℤ) : ℂ) * (if Equiv.swap i.1.1.1 i.1.1.2 c = k then 1 else 0) * A := by
      by_cases h : k = Equiv.swap i.1.1.1 i.1.1.2 c
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    rw [h5, h3]
    by_cases h : k = c
    · rw [if_pos h, if_pos h.symm]; ring
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  have h6 := key j.1.1.1 ((j.2.1 : ℤ) : ℂ)
  have h7 := key j.1.1.2 ((j.2.2 : ℤ) : ℂ)
  rw [rv_apply (rs i j)]
  show _ = rv j k - (2 * ra j (rv i)) * rv i k
  rw [rv_apply j k, ra_apply j (rv i)]
  simp only [rs]
  push_cast
  linear_combination (1 / 2 : ℂ) * (h6 + h7)

/-- a field with `dΦ = σ OmD Φ` on `U` -/
def IsFl (σ : ℂ) (m : ℕ) (Φ : CV n → CV n) (U : Set (CV n)) : Prop :=
  ∀ z ∈ U, ∀ k, ∃ D : CV n →L[ℂ] ℂ, HasFDerivAt (fun z => Φ z k) D z ∧ ∀ ξ, D ξ = σ * OmD m z ξ (Φ z) k

def RegS (n : ℕ) : Set (CV n) := {z | ∀ j k, j ≠ k → z k - z j ≠ 0 ∧ z k + z j ≠ 0}

theorem ra_ne {z : CV n} (hz : z ∈ RegS n) (i : Rx n) : ra i z ≠ 0 := by
  rw [ra_apply]
  obtain ⟨h1, h2⟩ := hz _ _ i.1.2
  rcases Int.units_eq_one_or i.2.1 with h | h <;> rcases Int.units_eq_one_or i.2.2 with h' | h' <;> rw [h, h'] <;> push_cast <;> intro h3
  · exact h2 (by linear_combination h3)
  · exact h1 (by linear_combination -h3)
  · exact h1 (by linear_combination h3)
  · exact h2 (by linear_combination -h3)

theorem sum_units (f : ℤˣ → ℂ) : ∑ u, f u = f 1 + f (-1) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]

theorem root_sum (m : ℕ) (z ξ W : CV n) (k : Fin n) :
    (m / 2 : ℂ) * ((1 / 2 : ℂ) * ∑ i : Rx n, ra i ξ * ra i (Pi.single k 1) / ra i z * ((1 / 2 : ℂ) * (((i.2.1 : ℤ) : ℂ) * W i.1.1.1 + ((i.2.2 : ℤ) : ℂ) * W i.1.1.2))) = OmD m z ξ W k := by
  classical
  let T : Fin n → Fin n → ℂ := fun a b => (ξ a - ξ b) / (z a - z b) * (W a - W b)
  let S : Fin n → Fin n → ℂ := fun a b => (ξ a + ξ b) / (z a + z b) * (W a + W b)
  let δ : Fin n → ℂ := fun a => if a = k then 1 else 0
  let G : Fin n × Fin n → ℂ := fun q => (δ q.1 + δ q.2) * S q.1 q.2 + (δ q.1 - δ q.2) * T q.1 q.2
  have h1 : ∑ i : Rx n, ra i ξ * ra i (Pi.single k 1) / ra i z * ((1 / 2 : ℂ) * (((i.2.1 : ℤ) : ℂ) * W i.1.1.1 + ((i.2.2 : ℤ) : ℂ) * W i.1.1.2))
      = ∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, G q.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [ra_apply, sum_units, Pi.single_apply, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul]
    simp only [G, S, T, δ]
    generalize (if q.1.1 = k then (1 : ℂ) else 0) = A
    generalize (if q.1.2 = k then (1 : ℂ) else 0) = B
    rw [show -1 * z q.1.1 + -1 * z q.1.2 = -(z q.1.1 + z q.1.2) by ring, show z q.1.1 + -1 * z q.1.2 = z q.1.1 - z q.1.2 by ring,
      show -1 * z q.1.1 + z q.1.2 = -(z q.1.1 - z q.1.2) by ring, div_neg, div_neg]
    ring
  have h2 : ∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, G q.1 = ∑ a, ∑ b, if a = b then 0 else G (a, b) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2) (by simp) G, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a = b <;> simp [h]
  have hS : ∀ a b, S a b = S b a := fun a b => by simp only [S]; rw [add_comm (ξ a), add_comm (z a), add_comm (W a)]
  have hT : ∀ a b, T b a = -T a b := fun a b => by
    have : (ξ a - ξ b) / (z a - z b) = (ξ b - ξ a) / (z b - z a) := by rw [← neg_sub (ξ b), ← neg_sub (z b), neg_div_neg_eq]
    simp only [T]; rw [this]; ring
  have h3 : ∑ a, ∑ b, (if a = b then 0 else G (a, b)) = ∑ a, ∑ b, 2 * (δ a * (if b = a then 0 else S a b + T a b)) := by
    refine sum_sym fun a b => ?_
    by_cases h : a = b
    · subst h; simp
    · simp only [G, if_neg h, if_neg (Ne.symm h)]
      rw [hS b a, hT a b]; ring
  rw [h1, h2, h3]
  have h4 : ∀ a, ∑ b, 2 * (δ a * (if b = a then 0 else S a b + T a b)) = if a = k then 2 * ∑ b, (if b = k then 0 else S k b + T k b) else 0 := fun a => by
    by_cases h : a = k
    · subst h; simp only [δ, if_true, one_mul]; rw [Finset.mul_sum]
    · simp [δ, h]
  simp only [h4]
  rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]
  unfold OmD
  rw [show (m / 2 : ℂ) * (1 / 2 * (2 * ∑ b, if b = k then 0 else S k b + T k b)) = (m / 2) * ∑ b, if b = k then 0 else S k b + T k b by ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b = k
  · simp [h]
  · simp only [if_neg h, S, T]; ring

/-- **Existence of flat fields** on a convex open set of regular points. -/
theorem fl_exists (σ : ℂ) (m : ℕ) {U : Set (CV n)} (hU : IsOpen U) (hc : Convex ℝ U) (hr : U ⊆ RegS n) {z₀ : CV n} (h0 : z₀ ∈ U) (w₀ : CV n) :
    ∃ Φ : CV n → CV n, Φ z₀ = w₀ ∧ IsFl σ m Φ U := by
  classical
  let P : Rx n → (CV n →L[ℂ] ℂ) →L[ℂ] (CV n →L[ℂ] ℂ) := fun i => (σ * (m / 2 : ℂ)) • CLSOL.Po ra rv i
  have hP : ∀ z ξ φ, CLSOL.Ac ra P z ξ φ = (σ * (m / 2 : ℂ)) • CLSOL.Ac ra (CLSOL.Po ra rv) z ξ φ := fun z ξ φ => by
    rw [CLSOL.Ac_ap, CLSOL.Ac_ap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P, ContinuousLinearMap.smul_apply]
    rw [smul_comm]
  let φ₀ : CV n →L[ℂ] ℂ := ∑ k, w₀ k • ContinuousLinearMap.proj k
  obtain ⟨Φ, h1, h2⟩ := CLSOL.grad_ex (ra (n := n)) P hU hc (fun z hz i => ra_ne (hr hz) i) (fun z hz x y φ => by
    rw [hP, hP, hP, hP, map_smul, map_smul, CLSOL.Ac_comm ra rv rs ra_self ra_rv rs_invol ra_rs rv_rs (fun i => ra_ne (hr hz) i)]) h0 φ₀
  refine ⟨fun z k => Φ z (Pi.single k 1), ?_, fun z hz k => ?_⟩
  · funext k; show Φ z₀ (Pi.single k 1) = _; rw [h1]; simp [φ₀, Pi.single_apply]
  · let ev : (CV n →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)
    refine ⟨ev.comp ((CLSOL.Ac ra P z).flip (Φ z)), ev.hasFDerivAt.comp z (h2 z hz), fun ξ => ?_⟩
    show CLSOL.Ac ra P z ξ (Φ z) (Pi.single k 1) = _
    rw [hP, ContinuousLinearMap.smul_apply, CLSOL.Ac_apply, ← root_sum, smul_eq_mul, mul_assoc]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [rv, map_smul, map_add, smul_eq_mul]
    have h5 : ∀ (a : Fin n) (c : ℂ), Φ z (Pi.single a c) = c * Φ z (Pi.single a 1) := fun a c => by
      rw [← smul_eq_mul, ← map_smul]; congr 1; funext j; simp [Pi.single_apply]
    rw [h5 _ ((i.2.1 : ℤ) : ℂ), h5 _ ((i.2.2 : ℤ) : ℂ)]

/-- the bilinear pairing -/
def bp (l w : CV n) : ℂ := ∑ k, l k * w k

/-- `OmD` is symmetric for the pairing -/
theorem OmD_symm (m : ℕ) (z ξ l w : CV n) : bp (OmD m z ξ l) w = bp l (OmD m z ξ w) := by
  unfold bp OmD
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine sum_sym fun i j => ?_
  by_cases h : i = j
  · subst h; simp
  · simp only [if_neg h, if_neg (Ne.symm h)]
    have h1 : (ξ j - ξ i) / (z j - z i) = (ξ i - ξ j) / (z i - z j) := by rw [← neg_sub (ξ i), ← neg_sub (z i), neg_div_neg_eq]
    rw [h1, add_comm (ξ j), add_comm (z j)]; ring

theorem IsFl.mono {σ : ℂ} {m : ℕ} {Φ : CV n → CV n} {U V : Set (CV n)} (H : IsFl σ m Φ U) (h : V ⊆ U) : IsFl σ m Φ V := fun z hz => H z (h hz)

theorem IsFl.cont {σ : ℂ} {m : ℕ} {Φ : CV n → CV n} {U : Set (CV n)} (H : IsFl σ m Φ U) {z : CV n} (hz : z ∈ U) : ContinuousAt Φ z :=
  continuousAt_pi.2 fun k => by obtain ⟨D, h, _⟩ := H z hz k; exact h.continuousAt

/-- derivative along a curve -/
theorem IsFl.along {σ : ℂ} {m : ℕ} {Φ : CV n → CV n} {U : Set (CV n)} (H : IsFl σ m Φ U) {γ : ℝ → CV n} {t : ℝ} {ξ : CV n} (hz : γ t ∈ U) (hγ : HasDerivAt γ ξ t) (k : Fin n) :
    HasDerivAt (fun t => Φ (γ t) k) (σ * OmD m (γ t) ξ (Φ (γ t)) k) t := by
  obtain ⟨D, h, h1⟩ := H (γ t) hz k
  have := (h.restrictScalars ℝ).comp_hasDerivAt t hγ
  rw [← h1 ξ]; exact this

theorem hasDerivAt_line (z z' : CV n) (t : ℝ) : HasDerivAt (fun t : ℝ => z + (t : ℂ) • (z' - z)) (z' - z) t := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).smul_const (z' - z)).const_add z
  simpa using h

theorem line_mem {U : Set (CV n)} (hc : Convex ℝ U) {z z' : CV n} (hz : z ∈ U) (hz' : z' ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z + (t : ℂ) • (z' - z) ∈ U := by
  have := hc.add_smul_sub_mem hz hz' ht
  have h2 : (t : ℂ) • (z' - z) = t • (z' - z) := by funext k; simp
  rwa [h2]

/-- **The pairing of a dual flat field and a flat field is constant.** -/
theorem pair_const {σ : ℂ} {m : ℕ} {L Φ : CV n → CV n} {U : Set (CV n)} (hc : Convex ℝ U) (hL : IsFl (-σ) m L U) (hΦ : IsFl σ m Φ U) {z z' : CV n} (hz : z ∈ U) (hz' : z' ∈ U) :
    bp (L z') (Φ z') = bp (L z) (Φ z) := by
  let γ : ℝ → CV n := fun t => z + (t : ℂ) • (z' - z)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht => line_mem hc hz hz' ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => bp (L (γ t)) (Φ (γ t))) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun t => bp (L (γ t)) (Φ (γ t))) (∑ k, ((-σ * OmD m (γ t) (z' - z) (L (γ t)) k) * Φ (γ t) k + L (γ t) k * (σ * OmD m (γ t) (z' - z) (Φ (γ t)) k))) t :=
      HasDerivAt.fun_sum fun k _ => (hL.along (hγ t ht) (hasDerivAt_line z z' t) k).mul (hΦ.along (hγ t ht) (hasDerivAt_line z z' t) k)
    convert h1 using 1
    have h2 := OmD_symm m (γ t) (z' - z) (L (γ t)) (Φ (γ t))
    unfold bp at h2
    rw [Finset.sum_add_distrib]
    have e1 : ∑ k, -σ * OmD m (γ t) (z' - z) (L (γ t)) k * Φ (γ t) k = -σ * ∑ k, OmD m (γ t) (z' - z) (L (γ t)) k * Φ (γ t) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, L (γ t) k * (σ * OmD m (γ t) (z' - z) (Φ (γ t)) k) = σ * ∑ k, L (γ t) k * OmD m (γ t) (z' - z) (Φ (γ t)) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, h2]; ring
  have h3 := constant_of_has_deriv_right_zero (f := fun t => bp (L (γ t)) (Φ (γ t))) (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simpa [γ] using h3

/-- **Uniqueness.** -/
theorem fl_unique {σ : ℂ} {m : ℕ} {Φ Ψ : CV n → CV n} {U : Set (CV n)} (hU : IsOpen U) (hc : Convex ℝ U) (hr : U ⊆ RegS n) (h1 : IsFl σ m Φ U) (h2 : IsFl σ m Ψ U)
    {z₀ : CV n} (h0 : z₀ ∈ U) (h : Φ z₀ = Ψ z₀) {z : CV n} (hz : z ∈ U) : Φ z = Ψ z := by
  classical
  funext k
  obtain ⟨L, h3, h4⟩ := fl_exists (-σ) m hU hc hr hz (Pi.single k 1)
  have h5 := pair_const hc h4 h1 h0 hz
  have h6 := pair_const hc h4 h2 h0 hz
  rw [h, ← h6, h3] at h5
  simpa [bp, Pi.single_apply] using h5

end DNPOS
