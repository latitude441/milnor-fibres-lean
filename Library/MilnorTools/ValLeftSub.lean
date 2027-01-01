/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.FactorOfSplitQuotient
public import Mathlib
public import Library.MilnorTools.FactorOfSplitQuotient
public import Library.MilnorTools.YUEqFixSub

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Zeros of the characteristic polynomial of a flat from the coefficients of the highest root

HAND PROOF. Let `m_i` be the coefficients of the highest root `β`, and let `χ_X` be the characteristic polynomial of the arrangement that is restricted to the flat `X`. (1) `highest`: a root of maximal height dominates all roots.
(2) `core`: let `t` be prime to all `m_i`. An integral functional `Y` is moved by reflections, and by translations by `t` times a coroot, to one with `Y_i ≥ 0` and `Y(β) ≤ t`: take a member of the orbit with the least invariant square sum, and among these the one with the greatest height. There, a root in the real span of the roots that are 0 modulo `t` is itself 0 modulo `t`, and `t` is at least a sum of marks.
(3) `chi_eq_card`: `χ_X(t)` is the number of the points of `(ℤ/t)^n` whose smallest flat is `X`. The points of a flat of dimension `d` are `t^d` (`count_flat`), and Möbius inversion gives the number. So `χ_X(t) ≥ 0`, and `χ_X(t) ≠ 0` only above the sums of marks of (2) (`bound_of_ne_zero`). So `χ_X` has zeros at the smaller `t` that are prime to the marks.
(4) `factor_of_zeros`: if a monic integral polynomial has all its zeros but one as given different integers, the last zero is an integer. (5) `few_ones`: if all marks are at most 2, all are 1 or at most three are 1. This is by the pairing of the highest root with the simple roots at each node. (6) `ap_all`: if the zeros of the full arrangement are in arithmetic progression, a count of the walls carries this to all flats.
So the zeros are `1, …, d` if all marks are 1 (`all_ones`), and `1, 3, …, 2d - 1` if all marks are at most 2 and at most one mark is 1 (`all_odd`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace L93Core

open Finset

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The value of the integral functional `Y` (given on the simple roots) at the vector with simple coordinates `v`. -/
def val (Y v : B → ℤ) : ℤ := ∑ i, v i * Y i

/-- A reduced crystallographic root system in simple coordinates: the roots, and the coroot of each root as a functional. -/
structure Datum (B : Type) [Fintype B] [DecidableEq B] where
  R : Finset (B → ℤ)
  cor : (B → ℤ) → (B → ℤ)
  simple_mem : ∀ i, Pi.single i 1 ∈ R
  refl_mem : ∀ β ∈ R, ∀ γ ∈ R, γ - val (cor β) γ • β ∈ R
  cor_self : ∀ β ∈ R, val (cor β) β = 2
  sign : ∀ β ∈ R, (∀ i, 0 ≤ β i) ∨ (∀ i, β i ≤ 0)
  reduced : ∀ i, ∀ k : ℤ, k • (Pi.single i 1 : B → ℤ) ∈ R → k = 1 ∨ k = -1

theorem val_sub (Y u v : B → ℤ) : val Y (u - v) = val Y u - val Y v := by
  simp only [val, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem val_smul (Y : B → ℤ) (k : ℤ) (v : B → ℤ) : val Y (k • v) = k * val Y v := by
  simp only [val, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem val_neg (Y v : B → ℤ) : val Y (-v) = - val Y v := by
  simp only [val, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem val_single (Y : B → ℤ) (i : B) : val Y (Pi.single i 1) = Y i := by
  simp [val, Pi.single_apply]

theorem val_left_sub (Y Z v : B → ℤ) (k : ℤ) : val (Y - k • Z) v = val Y v - k * val Z v := by
  simp only [val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Coordinates as real numbers. -/
def cst (v : B → ℤ) : B → ℝ := fun i => (v i : ℝ)

variable (Φ : Datum B)

theorem neg_mem {β : B → ℤ} (h : β ∈ Φ.R) : -β ∈ Φ.R := by
  have := Φ.refl_mem β h β h
  rw [Φ.cor_self β h] at this
  have h2 : β - (2 : ℤ) • β = -β := by rw [two_smul]; abel
  rwa [h2] at this

/-- The reflection of a root. -/
def rf (β γ : B → ℤ) : B → ℤ := γ - val (Φ.cor β) γ • β

theorem rf_mem {β γ : B → ℤ} (h : β ∈ Φ.R) (h' : γ ∈ Φ.R) : rf Φ β γ ∈ Φ.R := Φ.refl_mem β h γ h'

theorem rf_rf {β : B → ℤ} (h : β ∈ Φ.R) (γ : B → ℤ) : rf Φ β (rf Φ β γ) = γ := by
  unfold rf
  rw [val_sub, val_smul, Φ.cor_self β h]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem sum_rf {β : B → ℤ} (h : β ∈ Φ.R) (f : (B → ℤ) → ℤ) : ∑ γ ∈ Φ.R, f (rf Φ β γ) = ∑ γ ∈ Φ.R, f γ :=
  Finset.sum_nbij' (rf Φ β) (rf Φ β) (fun _ h' => rf_mem Φ h h') (fun _ h' => rf_mem Φ h h')
    (fun γ _ => rf_rf Φ h γ) (fun γ _ => rf_rf Φ h γ) (fun _ _ => rfl)

/-- The invariant square sum. -/
def En (Y : B → ℤ) : ℤ := ∑ γ ∈ Φ.R, (val Y γ) ^ 2

theorem En_nonneg (Y : B → ℤ) : 0 ≤ En Φ Y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem pair_sum {β : B → ℤ} (h : β ∈ Φ.R) (Y : B → ℤ) :
    2 * ∑ γ ∈ Φ.R, val Y γ * val (Φ.cor β) γ = val Y β * En Φ (Φ.cor β) := by
  have h1 := sum_rf Φ h (fun γ => val Y γ * val (Φ.cor β) γ)
  have h2 : ∀ γ, val Y (rf Φ β γ) * val (Φ.cor β) (rf Φ β γ) =
      - (val Y γ * val (Φ.cor β) γ) + val Y β * (val (Φ.cor β) γ) ^ 2 := by
    intro γ
    unfold rf
    rw [val_sub, val_smul, val_sub, val_smul, Φ.cor_self β h]
    ring
  simp only [h2, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at h1
  unfold En
  linarith

theorem En_cor_pos {β : B → ℤ} (h : β ∈ Φ.R) : 0 < En Φ (Φ.cor β) := by
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨β, h, ?_⟩
  rw [Φ.cor_self β h]; norm_num

/-- Translation by a multiple of a coroot. -/
theorem En_trans {β : B → ℤ} (h : β ∈ Φ.R) (Y : B → ℤ) (t : ℤ) :
    En Φ (Y - t • Φ.cor β) = En Φ Y + t * En Φ (Φ.cor β) * (t - val Y β) := by
  have h1 := pair_sum Φ h Y
  have h2 : En Φ (Y - t • Φ.cor β) =
      En Φ Y - t * (2 * ∑ γ ∈ Φ.R, val Y γ * val (Φ.cor β) γ) + t ^ 2 * En Φ (Φ.cor β) := by
    simp only [En, val_left_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun γ _ => by ring)
  rw [h2, h1]; ring

/-- The functional after a simple reflection. -/
def sr (i : B) (Y : B → ℤ) : B → ℤ := Y - Y i • Φ.cor (Pi.single i 1)

theorem val_sr (i : B) (Y γ : B → ℤ) : val (sr Φ i Y) γ = val Y (rf Φ (Pi.single i 1) γ) := by
  unfold sr rf
  rw [val_left_sub, val_sub, val_smul, val_single]
  ring

theorem En_sr (i : B) (Y : B → ℤ) : En Φ (sr Φ i Y) = En Φ Y := by
  unfold En
  simp only [val_sr]
  exact sum_rf Φ (Φ.simple_mem i) (fun γ => (val Y γ) ^ 2)

/-- The positive roots. -/
def pos : Finset (B → ℤ) := Φ.R.filter (fun β => ∀ i, 0 ≤ β i)

theorem pos_ne_neg {β : B → ℤ} (h : β ∈ Φ.R) (h1 : ∀ i, 0 ≤ β i) (h2 : ∀ i, β i ≤ 0) : False := by
  have h3 : β = 0 := funext (fun i => le_antisymm (h2 i) (h1 i))
  have h4 := Φ.cor_self β h
  rw [h3] at h4
  simp [val] at h4

/-- A simple reflection permutes the positive roots other than its own. -/
theorem rf_pos (i : B) {β : B → ℤ} (h : β ∈ (pos Φ).erase (Pi.single i 1)) :
    rf Φ (Pi.single i 1) β ∈ (pos Φ).erase (Pi.single i 1) := by
  obtain ⟨hne, h⟩ := Finset.mem_erase.mp h
  obtain ⟨hR, hp⟩ := Finset.mem_filter.mp h
  have hm := rf_mem Φ (Φ.simple_mem i) hR
  have hco : ∀ j, j ≠ i → rf Φ (Pi.single i 1) β j = β j := by
    intro j hj
    simp [rf, Pi.single_apply, hj]
  have hex : ∃ j, j ≠ i ∧ β j ≠ 0 := by
    by_contra! hc
    have h1 : β = β i • (Pi.single i 1 : B → ℤ) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hc j hj]
    rcases Φ.reduced i (β i) (h1 ▸ hR) with h2 | h2
    · rw [h2, one_smul] at h1; exact hne h1
    · have := hp i; omega
  obtain ⟨j, hj, hbj⟩ := hex
  have hjp : 0 < β j := lt_of_le_of_ne (hp j) (Ne.symm hbj)
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
  · intro he
    have := congrFun he j
    rw [hco j hj] at this
    simp [hj] at this
    exact hbj this
  · rcases Φ.sign _ hm with h1 | h1
    · exact h1
    · have := h1 j
      rw [hco j hj] at this
      omega

theorem single_pos (i : B) : (Pi.single i 1 : B → ℤ) ∈ pos Φ :=
  Finset.mem_filter.mpr ⟨Φ.simple_mem i, fun j => by by_cases h : j = i <;> simp [Pi.single_apply, h]⟩

/-- The sum of the values at the positive roots. -/
def Ht (Y : B → ℤ) : ℤ := ∑ β ∈ pos Φ, val Y β

theorem Ht_sr (i : B) (Y : B → ℤ) : Ht Φ (sr Φ i Y) = Ht Φ Y - 2 * Y i := by
  unfold Ht
  rw [← Finset.add_sum_erase _ _ (single_pos Φ i), ← Finset.add_sum_erase _ _ (single_pos Φ i)]
  have h1 : ∑ β ∈ (pos Φ).erase (Pi.single i 1), val (sr Φ i Y) β =
      ∑ β ∈ (pos Φ).erase (Pi.single i 1), val Y β := by
    simp only [val_sr]
    exact Finset.sum_nbij' (rf Φ (Pi.single i 1)) (rf Φ (Pi.single i 1)) (fun _ h => rf_pos Φ i h) (fun _ h => rf_pos Φ i h)
      (fun γ _ => rf_rf Φ (Φ.simple_mem i) γ) (fun γ _ => rf_rf Φ (Φ.simple_mem i) γ) (fun _ _ => rfl)
  rw [h1, val_sr]
  have h2 : rf Φ (Pi.single i 1) (Pi.single i 1) = -(Pi.single i 1 : B → ℤ) := by
    unfold rf
    rw [Φ.cor_self _ (Φ.simple_mem i), two_smul]; abel
  rw [h2, val_neg, val_single]
  ring

/-- The real span of the roots on which `Y` vanishes modulo `t`. -/
def SD (t : ℤ) (Y : B → ℤ) : Submodule ℝ (B → ℝ) := Submodule.span ℝ (cst '' {β | β ∈ Φ.R ∧ t ∣ val Y β})

/-- The bound by the marks: `r` is the rank of the roots that vanish. -/
def Bd (m : B → ℕ) (t : ℤ) (r : ℕ) : Prop :=
  (∃ S : Finset B, Fintype.card B ≤ S.card + r ∧ 1 + ∑ i ∈ S, (m i : ℤ) ≤ t) ∨
  (∃ S : Finset B, Fintype.card B + 1 ≤ S.card + r ∧ ∑ i ∈ S, (m i : ℤ) ≤ t)

/-- Closed roots, and the bound. -/
def PP (m : B → ℕ) (t : ℤ) (Y : B → ℤ) : Prop :=
  (∀ β ∈ Φ.R, cst β ∈ SD Φ t Y → t ∣ val Y β) ∧ Bd m t (Module.finrank ℝ (SD Φ t Y))

theorem Bd_mono {m : B → ℕ} {t : ℤ} {r r' : ℕ} (h : r ≤ r') (hb : Bd m t r) : Bd m t r' := by
  rcases hb with ⟨S, h1, h2⟩ | ⟨S, h1, h2⟩
  · exact Or.inl ⟨S, by omega, h2⟩
  · exact Or.inr ⟨S, by omega, h2⟩

theorem PP_trans {m : B → ℕ} {t : ℤ} {Y Z : B → ℤ} (h : PP Φ m t (Y - t • Z)) : PP Φ m t Y := by
  have h1 : ∀ β, t ∣ val (Y - t • Z) β ↔ t ∣ val Y β := by
    intro β
    rw [val_left_sub]
    exact (Int.dvd_iff_dvd_of_dvd_sub (by simp)).symm
  have h2 : SD Φ t (Y - t • Z) = SD Φ t Y := by simp only [SD, h1]
  obtain ⟨h3, h4⟩ := h
  rw [h2] at h3 h4
  exact ⟨fun β hb hs => (h1 β).mp (h3 β hb hs), h4⟩

/-- The simple reflection on real coordinates. -/
noncomputable def rR (i : B) : (B → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun v := v - (∑ j, v j * (Φ.cor (Pi.single i 1) j : ℝ)) • Pi.single i 1
  map_add' u v := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul]; abel
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply, smul_sub, smul_smul]

theorem rR_cst (i : B) (v : B → ℤ) : rR Φ i (cst v) = cst (rf Φ (Pi.single i 1) v) := by
  funext j
  simp only [rR, cst, rf, val, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
    Int.cast_mul, Int.cast_sum]
  by_cases h : j = i <;> simp [Pi.single_apply, h]

theorem PP_sr {m : B → ℕ} {t : ℤ} {Y : B → ℤ} (i : B) (h : PP Φ m t (sr Φ i Y)) : PP Φ m t Y := by
  have hs := Φ.simple_mem i
  have key : ∀ β ∈ Φ.R, t ∣ val Y β → t ∣ val (sr Φ i Y) (rf Φ (Pi.single i 1) β) := by
    intro β _ hd
    rwa [val_sr, rf_rf Φ hs]
  have key' : ∀ β ∈ Φ.R, t ∣ val (sr Φ i Y) β → t ∣ val Y (rf Φ (Pi.single i 1) β) := by
    intro β _ hd
    rwa [val_sr] at hd
  have hmap : (SD Φ t Y).map (rR Φ i) ≤ SD Φ t (sr Φ i Y) := by
    rw [SD, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, ⟨hb, hd⟩, rfl⟩, rfl⟩
    rw [rR_cst]
    exact Submodule.subset_span ⟨_, ⟨rf_mem Φ hs hb, key β hb hd⟩, rfl⟩
  have hmap' : SD Φ t (sr Φ i Y) ≤ (SD Φ t Y).map (rR Φ i) := by
    rw [SD, Submodule.span_le]
    rintro _ ⟨β, ⟨hb, hd⟩, rfl⟩
    refine ⟨cst (rf Φ (Pi.single i 1) β), Submodule.subset_span ⟨_, ⟨rf_mem Φ hs hb, key' β hb hd⟩, rfl⟩, ?_⟩
    rw [rR_cst, rf_rf Φ hs]
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun β hb hd => ?_, Bd_mono ?_ h2⟩
  · have h3 := h1 _ (rf_mem Φ hs hb) (by rw [← rR_cst]; exact hmap ⟨_, hd, rfl⟩)
    rwa [val_sr, rf_rf Φ hs] at h3
  · exact (Submodule.finrank_mono hmap').trans (Submodule.finrank_map_le _ _)

/-- The rank of the span of the simple coordinates outside `N`. -/
theorem finrank_out (N : Finset B) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j : {j // j ∉ N} => (Pi.single (j : B) 1 : B → ℝ)))) + N.card
      = Fintype.card B := by
  have h1 : LinearIndependent ℝ (fun j : {j // j ∉ N} => (Pi.single (j : B) 1 : B → ℝ)) := by
    have h := (Pi.basisFun ℝ B).linearIndependent.comp (fun j : {j // j ∉ N} => (j : B)) Subtype.val_injective
    convert h using 1
    funext j
    simp
  rw [finrank_span_eq_card h1]
  have := Fintype.card_subtype_compl (fun j : B => j ∈ N)
  rw [this, Fintype.card_coe]
  have := Finset.card_le_univ N
  omega

/-- A functional in the closed simplex has the property. -/
theorem PP_final {m : B → ℕ} {t : ℤ} (ht : 0 < t) (hm : (fun i => (m i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ m i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ m i) (hco : ∀ i, IsCoprime t (m i : ℤ)) {Y : B → ℤ} (hY : ∀ i, 0 ≤ Y i)
    (hle : ∀ β ∈ Φ.R, val Y β ≤ t) : PP Φ m t Y := by
  let N : Finset B := Finset.univ.filter (fun i => Y i ≠ 0)
  have mN (i : B) : i ∈ N ↔ Y i ≠ 0 := by simp [N]
  let h : ℤ := val Y (fun i => (m i : ℤ))
  have hh : h ≤ t := hle _ hm
  have sumN (v : B → ℤ) : val Y v = ∑ i ∈ N, v i * Y i := by
    unfold val
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : Y i = 0 := by by_contra hc; exact hi ((mN i).mpr hc)
    rw [this, mul_zero]
  have claimP : ∀ β ∈ Φ.R, (∀ i, 0 ≤ β i) → t ∣ val Y β → (∀ i ∈ N, β i = 0) ∨ (h = t ∧ ∀ i ∈ N, β i = m i) := by
    intro β hb hp hd
    have h0 : 0 ≤ val Y β := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hY i))
    have h1 := hle β hb
    obtain ⟨k, hk⟩ := hd
    have hk0 : 0 ≤ k := by by_contra hc; push Not at hc; nlinarith
    have hk1 : k ≤ 1 := by by_contra hc; push Not at hc; nlinarith
    have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl
    · left
      rw [mul_zero] at hk
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (hY i))).mp hk i (Finset.mem_univ i)
      rcases mul_eq_zero.mp this with h2 | h2
      · exact h2
      · exact absurd h2 ((mN i).mp hi)
    · right
      rw [mul_one] at hk
      have h2 : val Y ((fun i => (m i : ℤ)) - β) = h - t := by rw [val_sub, hk]
      have h3 : 0 ≤ val Y ((fun i => (m i : ℤ)) - β) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (by simp only [Pi.sub_apply]; linarith [hmax β hb i]) (hY i))
      have h4 : h = t := by omega
      refine ⟨h4, fun i hi => ?_⟩
      have h5 : val Y ((fun i => (m i : ℤ)) - β) = 0 := by omega
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg
        (by simp only [Pi.sub_apply]; linarith [hmax β hb i]) (hY i))).mp h5 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp this with h6 | h6
      · simp only [Pi.sub_apply] at h6; omega
      · exact absurd h6 ((mN i).mp hi)
  have claim : ∀ β ∈ Φ.R, t ∣ val Y β →
      (∀ i ∈ N, β i = 0) ∨ (h = t ∧ ∃ c : ℤ, ∀ i ∈ N, β i = c * m i) := by
    intro β hb hd
    rcases Φ.sign β hb with hp | hn
    · rcases claimP β hb hp hd with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, 1, fun i hi => by rw [h2 i hi, one_mul]⟩
    · rcases claimP (-β) (neg_mem Φ hb) (fun i => by simp only [Pi.neg_apply]; linarith [hn i])
        (by rw [val_neg]; exact (dvd_neg).mpr hd) with h1 | ⟨h1, h2⟩
      · exact Or.inl (fun i hi => by have := h1 i hi; simp only [Pi.neg_apply] at this; omega)
      · exact Or.inr ⟨h1, -1, fun i hi => by have := h2 i hi; simp only [Pi.neg_apply] at this; omega⟩
  let W0 := Submodule.span ℝ (Set.range (fun j : {j // j ∉ N} => (Pi.single (j : B) 1 : B → ℝ)))
  have hW0 : W0 ≤ SD Φ t Y := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨Pi.single (j : B) 1, ⟨Φ.simple_mem _, ?_⟩, ?_⟩
    · rw [val_single]
      have : Y j = 0 := by by_contra hc; exact j.2 ((mN _).mpr hc)
      rw [this]; exact dvd_zero t
    · funext k
      by_cases hk : k = j <;> simp [cst, Pi.single_apply, hk]
  have hfr : Module.finrank ℝ W0 + N.card = Fintype.card B := finrank_out N
  have hsumle : ∑ i ∈ N, (m i : ℤ) ≤ h := by
    change _ ≤ val Y _
    rw [sumN]
    apply Finset.sum_le_sum
    intro i hi
    have h1 : 1 ≤ Y i := by
      have := (mN i).mp hi; have := hY i; omega
    have h2 : (0 : ℤ) ≤ m i := by positivity
    nlinarith
  by_cases hht : h = t
  ·
    let U : Submodule ℝ (B → ℝ) :=
      { carrier := {v | ∀ i ∈ N, ∀ j ∈ N, v i * (m j : ℝ) = v j * (m i : ℝ)}
        add_mem' := by
          intro u v hu hv i hi j hj
          simp only [Pi.add_apply, add_mul, hu i hi j hj, hv i hi j hj]
        zero_mem' := by intro i _ j _; simp
        smul_mem' := by
          intro c v hv i hi j hj
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hv i hi j hj] }
    have hU : SD Φ t Y ≤ U := by
      rw [SD, Submodule.span_le]
      rintro _ ⟨β, ⟨hb, hd⟩, rfl⟩ i hi j hj
      rcases claim β hb hd with h1 | ⟨_, c, h1⟩
      · simp [cst, h1 i hi, h1 j hj]
      · simp only [cst, h1 i hi, h1 j hj]; push_cast; ring
    have hNne : N.Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      have : h = 0 := by change val Y _ = 0; rw [sumN, hc, Finset.sum_empty]
      omega
    obtain ⟨i, hi⟩ := hNne
    refine ⟨fun β hb hd => ?_, Or.inr ⟨N, ?_, by omega⟩⟩
    · have h1 := hU hd
      have h2 : val Y β * m i = β i * t := by
        have h3 : ∀ j ∈ N, β j * (m i : ℤ) = β i * (m j : ℤ) := by
          intro j hj
          have := h1 j hj i hi
          simp only [cst] at this
          exact_mod_cast this
        rw [← hht]
        change _ = β i * val Y _
        rw [sumN, sumN, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        linear_combination Y j * h3 j hj
      exact (hco i).dvd_of_dvd_mul_right (by rw [h2]; exact Dvd.intro_left _ rfl)
    · have hlt : W0 < SD Φ t Y := by
        refine lt_of_le_of_ne hW0 (fun he => ?_)
        have hmem : cst (fun i => (m i : ℤ)) ∈ SD Φ t Y :=
          Submodule.subset_span ⟨_, ⟨hm, by change t ∣ h; rw [hht]⟩, rfl⟩
        rw [← he] at hmem
        have hz : W0 ≤ LinearMap.ker (LinearMap.proj i : (B → ℝ) →ₗ[ℝ] ℝ) := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          have : i ≠ j := fun hc => j.2 (hc ▸ hi)
          simp [Pi.single_apply, this]
        have := hz hmem
        simp only [LinearMap.mem_ker, LinearMap.proj_apply, cst, Int.cast_natCast, Nat.cast_eq_zero] at this
        have := hmp i
        omega
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  · let U : Submodule ℝ (B → ℝ) :=
      { carrier := {v | ∀ i ∈ N, v i = 0}
        add_mem' := by intro u v hu hv i hi; simp [hu i hi, hv i hi]
        zero_mem' := by intro i _; rfl
        smul_mem' := by intro c v hv i hi; simp [hv i hi] }
    have hU : SD Φ t Y ≤ U := by
      rw [SD, Submodule.span_le]
      rintro _ ⟨β, ⟨hb, hd⟩, rfl⟩ i hi
      rcases claim β hb hd with h1 | ⟨h1, _⟩
      · simp [cst, h1 i hi]
      · exact absurd h1 hht
    refine ⟨fun β hb hd => ?_, Or.inl ⟨N, ?_, by omega⟩⟩
    · have h1 := hU hd
      have h2 : val Y β = 0 := by
        rw [sumN]
        apply Finset.sum_eq_zero
        intro i hi
        have := h1 i hi
        simp only [cst, Int.cast_eq_zero] at this
        rw [this, zero_mul]
      rw [h2]; exact dvd_zero t
    · have := Submodule.finrank_mono hW0
      omega

/-- **Core.** Each integral functional has the property, when `t` is prime to the coefficients of the highest root. -/
theorem core {m : B → ℕ} {t : ℤ} (ht : 0 < t) (hm : (fun i => (m i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ m i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ m i) (hco : ∀ i, IsCoprime t (m i : ℤ)) (Y₀ : B → ℤ) : PP Φ m t Y₀ := by
  let C : Set (B → ℤ) := {Y | PP Φ m t Y → PP Φ m t Y₀}
  have hC : Y₀ ∈ C := fun h => h
  let e : (B → ℤ) → ℕ := fun Y => (En Φ Y).toNat
  obtain ⟨Y₁, hY₁, hmin⟩ : ∃ Y₁ ∈ C, ∀ Y ∈ C, e Y₁ ≤ e Y := by
    obtain ⟨Y₁, h1, h2⟩ := WellFounded.has_min (measure e).wf C ⟨Y₀, hC⟩
    exact ⟨Y₁, h1, fun Y hY => not_lt.mp (h2 Y hY)⟩
  have hminE : ∀ Y ∈ C, En Φ Y₁ ≤ En Φ Y := by
    intro Y hY
    have := hmin Y hY
    have h1 := En_nonneg Φ Y₁
    have h2 := En_nonneg Φ Y
    simp only [e] at this
    omega
  have hle : ∀ Y ∈ C, En Φ Y = En Φ Y₁ → ∀ β ∈ Φ.R, val Y β ≤ t := by
    intro Y hY hE β hb
    by_contra hc
    push Not at hc
    have h1 : Y - t • Φ.cor β ∈ C := fun h => hY (PP_trans Φ h)
    have h2 := hminE _ h1
    rw [En_trans Φ hb, hE] at h2
    have h3 := En_cor_pos Φ hb
    have h4 : 0 < t * En Φ (Φ.cor β) := mul_pos ht h3
    nlinarith
  obtain ⟨M, ⟨Y₂, hY₂, hE₂, hM⟩, hmaxM⟩ :
      ∃ M : ℤ, (∃ Y ∈ C, En Φ Y = En Φ Y₁ ∧ Ht Φ Y = M) ∧
        ∀ z : ℤ, (∃ Y ∈ C, En Φ Y = En Φ Y₁ ∧ Ht Φ Y = z) → z ≤ M := by
    apply Int.exists_greatest_of_bdd
    · refine ⟨((pos Φ).card : ℤ) * t, ?_⟩
      rintro z ⟨Y, hY, hE, rfl⟩
      calc Ht Φ Y ≤ ∑ _β ∈ pos Φ, t := Finset.sum_le_sum (fun β hb => hle Y hY hE β (Finset.mem_filter.mp hb).1)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · exact ⟨_, Y₁, hY₁, rfl, rfl⟩
  apply hY₂
  refine PP_final Φ ht hm hmp hmax hco (fun i => ?_) (hle Y₂ hY₂ hE₂)
  have h1 := hmaxM (Ht Φ (sr Φ i Y₂)) ⟨sr Φ i Y₂, fun h => hY₂ (PP_sr Φ i h), by rw [En_sr, hE₂], rfl⟩
  rw [Ht_sr, hM] at h1
  omega

end L93Core

namespace L93Core

open Finset

variable {B : Type} [Fintype B] [DecidableEq B] (Φ : Datum B)

/-- The further facts used for the highest root. -/
structure Irr : Prop where
  sub_mem : ∀ β ∈ Φ.R, ∀ γ ∈ Φ.R, β ≠ γ → 0 < val (Φ.cor β) γ → β - γ ∈ Φ.R
  sgn : ∀ β ∈ Φ.R, ∀ γ ∈ Φ.R, 0 ≤ val (Φ.cor β) γ → 0 ≤ val (Φ.cor γ) β
  off : ∀ i j, i ≠ j → Φ.cor (Pi.single i 1) j ≤ 0
  conn : ∀ S : Finset B, S.Nonempty → S ≠ Finset.univ → ∃ i, i ∉ S ∧ ∃ j ∈ S, Φ.cor (Pi.single i 1) j < 0
  ne : Nonempty B

/-- The height. -/
def ht (β : B → ℤ) : ℤ := ∑ i, β i

variable {Φ}

theorem ht_sub (β γ : B → ℤ) : ht (β - γ) = ht β - ht γ := by simp [ht, Finset.sum_sub_distrib]

/-- A root that no simple root can raise is positive with full support. -/
theorem full (I : Irr Φ) {β : B → ℤ} (h : β ∈ Φ.R) (hd : ∀ i, 0 ≤ val (Φ.cor (Pi.single i 1)) β) : ∀ i, 1 ≤ β i := by
  have hd' : ∀ i, 0 ≤ Φ.cor β i := by
    intro i
    have := I.sgn _ (Φ.simple_mem i) _ h (hd i)
    rwa [val_single] at this
  have hp : ∀ i, 0 ≤ β i := by
    rcases Φ.sign β h with h1 | h1
    · exact h1
    · exfalso
      have h2 := Φ.cor_self β h
      have h3 : val (Φ.cor β) β ≤ 0 := Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (h1 i) (hd' i))
      omega
  let S : Finset B := Finset.univ.filter (fun i => β i ≠ 0)
  have hS : S.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have h0 : ∀ i, β i = 0 := by
      intro i
      by_contra hi
      have : i ∈ S := by simp [S, hi]
      rw [hc] at this; simp at this
    exact pos_ne_neg Φ h hp (fun i => (h0 i).le)
  have hU : S = Finset.univ := by
    by_contra hc
    obtain ⟨i, hi, j, hj, hn⟩ := I.conn S hS hc
    have hi0 : β i = 0 := by by_contra h1; exact hi (by simp [S, h1])
    have hj0 : 0 < β j := lt_of_le_of_ne (hp j) (Ne.symm (by simpa [S] using hj))
    have h1 : val (Φ.cor (Pi.single i 1)) β < 0 := by
      unfold val
      refine Finset.sum_neg' (fun k _ => ?_) ⟨j, Finset.mem_univ j, mul_neg_of_pos_of_neg hj0 hn⟩
      by_cases hk : k = i
      · rw [hk, hi0, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hp k) (I.off i k (Ne.symm hk))
    have := hd i
    omega
  intro i
  have : i ∈ S := by rw [hU]; exact Finset.mem_univ i
  have h1 : β i ≠ 0 := by simpa [S] using this
  have := hp i
  omega

/-- Raising by a simple root. -/
theorem raise {β : B → ℤ} (h : β ∈ Φ.R) {i : B} (hn : val (Φ.cor (Pi.single i 1)) β < 0) :
    ∃ γ ∈ Φ.R, (∀ j, β j ≤ γ j) ∧ ht β < ht γ := by
  refine ⟨_, Φ.refl_mem _ (Φ.simple_mem i) β h, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]
  · rw [ht_sub]
    have : ht (val (Φ.cor (Pi.single i 1)) β • (Pi.single i 1 : B → ℤ)) = val (Φ.cor (Pi.single i 1)) β := by
      simp [ht, ← Finset.mul_sum]
    omega

/-- **The highest root.** -/
theorem highest (I : Irr Φ) : ∃ m : B → ℕ, (fun i => (m i : ℤ)) ∈ Φ.R ∧ (∀ i, 1 ≤ m i) ∧ ∀ β ∈ Φ.R, ∀ i, β i ≤ m i := by
  obtain ⟨i₀⟩ := I.ne
  obtain ⟨θ, hθ, hmax⟩ := Finset.exists_max_image Φ.R ht ⟨_, Φ.simple_mem i₀⟩
  have hdθ : ∀ i, 0 ≤ val (Φ.cor (Pi.single i 1)) θ := by
    intro i
    by_contra hc
    obtain ⟨γ, h1, _, h2⟩ := raise hθ (not_le.mp hc)
    have := hmax γ h1
    omega
  have hfθ := full I hθ hdθ
  refine ⟨fun i => (θ i).toNat, ?_, fun i => ?_, ?_⟩
  · have : (fun i => (((θ i).toNat : ℕ) : ℤ)) = θ := funext (fun i => Int.toNat_of_nonneg (by have := hfθ i; omega))
    rw [this]; exact hθ
  · have := hfθ i; change 1 ≤ (θ i).toNat; omega
  intro β hβ i
  suffices h : ∀ i, β i ≤ θ i by
    have := h i; have := hfθ i; change β i ≤ (((θ i).toNat : ℕ) : ℤ); omega
  obtain ⟨β', hb', hmax'⟩ := Finset.exists_max_image (Φ.R.filter (fun γ => ∀ i, β i ≤ γ i)) ht
    ⟨β, Finset.mem_filter.mpr ⟨hβ, fun _ => le_rfl⟩⟩
  obtain ⟨hR, hge⟩ := Finset.mem_filter.mp hb'
  have hd' : ∀ i, 0 ≤ val (Φ.cor (Pi.single i 1)) β' := by
    intro i
    by_contra hc
    obtain ⟨γ, h1, h3, h2⟩ := raise hR (not_le.mp hc)
    have := hmax' γ (Finset.mem_filter.mpr ⟨h1, fun j => (hge j).trans (h3 j)⟩)
    omega
  have hf' := full I hR hd'
  by_cases he : β' = θ
  · rw [← he]; exact hge
  exfalso
  have hc' : ∀ i, 0 ≤ Φ.cor β' i := by
    intro i
    have := I.sgn _ (Φ.simple_mem i) _ hR (hd' i)
    rwa [val_single] at this
  have hpos : 0 < val (Φ.cor β') θ := by
    have h2 := Φ.cor_self β' hR
    have hex : ∃ i, 0 < Φ.cor β' i := by
      by_contra! hc
      have : val (Φ.cor β') β' = 0 := Finset.sum_eq_zero (fun i _ => by rw [le_antisymm (hc i) (hc' i), mul_zero])
      omega
    obtain ⟨i, hi⟩ := hex
    refine Finset.sum_pos' (fun j _ => mul_nonneg (by have := hfθ j; omega) (hc' j)) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_pos (by have := hfθ i; omega) hi
  have hs := I.sub_mem _ hR _ hθ he hpos
  rcases Φ.sign _ hs with h1 | h1
  · have h2 : 0 < ht (β' - θ) := by
      have h3 : 0 ≤ ht (β' - θ) := Finset.sum_nonneg (fun i _ => h1 i)
      rcases h3.lt_or_eq with h4 | h4
      · exact h4
      · exfalso
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h1 i)).mp h4.symm
        exact he (funext (fun i => by have := this i (Finset.mem_univ i); simp only [Pi.sub_apply] at this; omega))
    rw [ht_sub] at h2
    have := hmax β' hR
    omega
  · have hle : ∀ i, β' i ≤ θ i := fun i => by have := h1 i; simp only [Pi.sub_apply] at this; omega
    have h5 := hmax' θ (Finset.mem_filter.mpr ⟨hθ, fun j => (hge j).trans (hle j)⟩)
    have h6 : ht β' ≤ ht θ := Finset.sum_le_sum (fun i _ => hle i)
    have h7 : ∑ i, (θ i - β' i) = 0 := by
      rw [Finset.sum_sub_distrib]; unfold ht at h5 h6; omega
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by have := hle i; omega)).mp h7
    exact he (funext (fun i => by have := this i (Finset.mem_univ i); omega))

end L93Core

namespace L93Glue

open F1 F16 L93Core

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "Bf" => F16.CoxeterMatrix.geometricForm M

local notation "α" => F16.simpleRoot

/-- The vector with integer coordinates `c` in the scaled simple roots `s_i α_i`. -/
noncomputable def sv (s : B → ℝ) (c : B → ℤ) : B →₀ ℝ := ∑ i, ((c i : ℝ) * s i) • α i

omit [DecidableEq B] in
theorem sv_apply (s : B → ℝ) (c : B → ℤ) (j : B) : sv s c j = c j * s j := by
  have h := map_sum (Finsupp.lapply (R := ℝ) (M := ℝ) j) (fun i => ((c i : ℝ) * s i) • (α i : B →₀ ℝ)) Finset.univ
  change sv s c j = ∑ i, (((c i : ℝ) * s i) • (α i : B →₀ ℝ)) j at h
  rw [h]
  simp [F16.simpleRoot, Finsupp.single_apply]

omit [DecidableEq B] in
theorem sv_inj {s : B → ℝ} (hs : ∀ i, 0 < s i) {c d : B → ℤ} (h : sv s c = sv s d) : c = d := by
  funext j
  have h1 := DFunLike.congr_fun h j
  rw [sv_apply, sv_apply] at h1
  exact_mod_cast mul_right_cancel₀ (hs j).ne' h1

omit [DecidableEq B] in
theorem sv_sub (s : B → ℝ) (c d : B → ℤ) : sv s (c - d) = sv s c - sv s d := by
  ext j; simp only [Finsupp.sub_apply, sv_apply, Pi.sub_apply]; push_cast; ring

omit [DecidableEq B] in
theorem sv_smul (s : B → ℝ) (k : ℤ) (c : B → ℤ) : sv s (k • c) = (k : ℝ) • sv s c := by
  ext j; simp only [Finsupp.smul_apply, sv_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem sv_single (s : B → ℝ) (i : B) : sv s (Pi.single i 1) = s i • α i := by
  ext j
  rw [sv_apply]
  by_cases h : j = i
  · subst h; simp [F16.simpleRoot]
  · simp [F16.simpleRoot, h, Finsupp.single_apply, Ne.symm h]

/-- What the datum is: the roots are the scaled roots of the geometric representation, and the coroots are given by the form. -/
structure Model (s : B → ℝ) (Φ : Datum B) : Prop where
  pos : ∀ i, 0 < s i
  mem : ∀ c, c ∈ Φ.R ↔ ∃ (w : W) (i : B), sv s c = s i • σ w (α i)
  cor : ∀ c ∈ Φ.R, ∃ (w : W) (i : B), sv s c = s i • σ w (α i) ∧
    ∀ d, (val (Φ.cor c) d : ℝ) * s i = 2 * Bf (σ w (α i)) (sv s d)
  act : ∀ (w : W) (i : B), ∃ c : B → ℤ, sv s c = σ w (s i • α i)

omit [DecidableEq B] [DecidableEq W] in
theorem bf_sv (s : B → ℝ) (x : B →₀ ℝ) (z : B → ℤ) (t : ℝ) (h : ∀ j, 2 * Bf x (α j) * s j = z j * t) (d : B → ℤ) :
    (val z d : ℝ) * t = 2 * Bf x (sv s d) := by
  unfold sv val
  rw [map_sum, Finset.mul_sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_smul, smul_eq_mul]
  linear_combination (-(d j : ℝ)) * h j

/-- The lattice of the scaled simple roots is stable, from the integral pairings alone. -/
theorem act_exists {s : B → ℝ} (hint : ∀ i j, ∃ z : ℤ, 2 * Bf (α i) (α j) * s j = (z : ℝ) * s i) (w : W) :
    ∀ d : B → ℤ, ∃ c : B → ℤ, sv s c = σ w (sv s d) := by
  induction w using cs.simple_induction_left with
  | one => exact fun d => ⟨d, by rw [F16.Glue.geometricRepresentation_one_apply]⟩
  | mul_simple_left w k ih =>
    intro d
    obtain ⟨c, hc⟩ := ih d
    choose z hz using hint k
    refine ⟨c - val z c • Pi.single k 1, ?_⟩
    have h1 := bf_sv (M := M) s (α k) z (s k) hz c
    rw [F16.Glue.geometricRepresentation_mul_apply, ← hc, F16.Glue.geometricRepresentation_simple_apply, sv_sub, sv_smul,
      sv_single, smul_smul, h1]

/-- A given scaling with integral pairings and reduced root lines has a datum. -/
theorem model_at {s : B → ℝ} (hs : ∀ i, 0 < s i) (hW : ∀ (w v : W) (i j : B),
    (∃ z : ℤ, 2 * Bf (σ w (α i)) (σ v (α j)) * s j = (z : ℝ) * s i) ∧
    (∀ t : ℝ, t • (s i • σ w (α i)) = s j • σ v (α j) → t = 1 ∨ t = -1)) : ∃ Φ : Datum B, Model cs s Φ := by
  have hint : ∀ i j, ∃ z : ℤ, 2 * Bf (α i) (α j) * s j = (z : ℝ) * s i := by
    intro i j
    have := (hW 1 1 i j).1
    simpa only [F16.Glue.geometricRepresentation_one_apply] using this
  have hact := act_exists cs hint
  have hrc : ∀ p : W × B, ∃ c : B → ℤ, sv s c = s p.2 • σ p.1 (α p.2) := by
    intro p
    obtain ⟨c, hc⟩ := hact p.1 (Pi.single p.2 1)
    exact ⟨c, by rw [hc, sv_single, map_smul]⟩
  choose rc hrc using hrc
  let R : Finset (B → ℤ) := Finset.univ.image rc
  have hR : ∀ c, c ∈ R ↔ ∃ (w : W) (i : B), sv s c = s i • σ w (α i) := by
    intro c
    constructor
    · intro hc
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨p.1, p.2, hrc p⟩
    · rintro ⟨w, i, h⟩
      exact Finset.mem_image.mpr ⟨(w, i), Finset.mem_univ _, sv_inj hs ((hrc (w, i)).trans h.symm)⟩
  have hcz : ∀ (p : W × B) (j : B), ∃ z : ℤ, 2 * Bf (σ p.1 (α p.2)) (α j) * s j = (z : ℝ) * s p.2 := by
    intro p j
    have := (hW p.1 1 p.2 j).1
    simpa only [F16.Glue.geometricRepresentation_one_apply] using this
  choose cz hcz using hcz
  let cor : (B → ℤ) → (B → ℤ) := fun c => if h : ∃ p, rc p = c then cz h.choose else 0
  have hcor : ∀ c ∈ R, ∃ (w : W) (i : B), sv s c = s i • σ w (α i) ∧
      ∀ d, (val (cor c) d : ℝ) * s i = 2 * Bf (σ w (α i)) (sv s d) := by
    intro c hc
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hc
    have h : ∃ p, rc p = c := ⟨p, hp⟩
    refine ⟨h.choose.1, h.choose.2, ?_, fun d => ?_⟩
    · have h1 := hrc h.choose
      rwa [h.choose_spec] at h1
    · have h2 : cor c = cz h.choose := by simp only [cor]; rw [dite_eq_left h]
      rw [h2]
      exact bf_sv (M := M) s _ _ _ (hcz h.choose) d
  refine ⟨⟨R, cor, ?_, ?_, ?_, ?_, ?_⟩, ⟨hs, hR, hcor, ?_⟩⟩
  · intro i
    exact (hR _).mpr ⟨1, i, by rw [F16.Glue.geometricRepresentation_one_apply, sv_single]⟩
  · intro β hβ γ hγ
    obtain ⟨w, i, h1, h2⟩ := hcor β hβ
    obtain ⟨v, j, h3⟩ := (hR γ).mp hγ
    refine (hR _).mpr ⟨w * cs.simple i * w⁻¹ * v, j, ?_⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, ← map_smul, ← h3, F16.Glue.geometricRepresentation_conj_apply,
      ← h2 γ, sv_sub, sv_smul, h1, smul_smul]
  · intro β hβ
    obtain ⟨w, i, h1, h2⟩ := hcor β hβ
    have h3 := h2 β
    rw [h1, map_smul, F16.Glue.geometricForm_root_self, smul_eq_mul, mul_one] at h3
    exact_mod_cast mul_right_cancel₀ (hs i).ne' h3
  · intro β hβ
    obtain ⟨w, i, h1⟩ := (hR β).mp hβ
    obtain ⟨v, hv, h2⟩ := HXP2CFACEAux.root_sign' cs (γ := σ w (α i)) ⟨w, i, rfl⟩
    have h3 : ∀ j, (β j : ℝ) * s j = s i * (σ w (α i)) j := by
      intro j; rw [← sv_apply, h1]; rfl
    rcases h2 with h2 | h2
    · left; intro j
      have h4 := h3 j
      rw [h2] at h4
      have h5 : 0 ≤ (β j : ℝ) * s j := by rw [h4]; exact mul_nonneg (hs i).le (hv j)
      exact_mod_cast nonneg_of_mul_nonneg_left h5 (hs j)
    · right; intro j
      have h4 := h3 j
      rw [h2, Finsupp.neg_apply] at h4
      have h5 : (β j : ℝ) * s j ≤ 0 := by rw [h4]; have := mul_nonneg (hs i).le (hv j); linarith
      have h6 : (β j : ℝ) ≤ 0 := by
        by_contra hc
        have := mul_pos (not_le.mp hc) (hs j)
        linarith
      exact_mod_cast h6
  · intro i k hk
    obtain ⟨w, j, h1⟩ := (hR _).mp hk
    rw [sv_smul, sv_single] at h1
    have h2 := (hW 1 w i j).2 (k : ℝ) (by rw [F16.Glue.geometricRepresentation_one_apply]; exact h1)
    rcases h2 with h2 | h2
    · left; exact_mod_cast h2
    · right; exact_mod_cast h2
  · intro w i
    obtain ⟨c, hc⟩ := hact w (Pi.single i 1)
    exact ⟨c, by rw [hc, sv_single]⟩

theorem exists_model (h : P53G.WeylRoots cs) : ∃ (s : B → ℝ) (Φ : Datum B), Model cs s Φ := by
  obtain ⟨s, hs, hW⟩ := h
  exact ⟨s, model_at cs hs hW⟩

/-- If all scaled roots have integer coordinates, the pairings are integral and the root lines are reduced. -/
theorem model_of_integral {s : B → ℝ} (hs : ∀ i, 0 < s i) (hI : ∀ (w : W) (i : B), ∃ c : B → ℤ, sv s c = s i • σ w (α i)) :
    ∃ Φ : Datum B, Model cs s Φ := by
  refine model_at cs hs (fun w v i j => ⟨?_, fun t ht => ?_⟩)
  · obtain ⟨c, hc⟩ := hI (w⁻¹ * v) j
    obtain ⟨d, hd⟩ := hI (cs.simple i * (w⁻¹ * v)) j
    refine ⟨c i - d i, ?_⟩
    have h1 : Bf (σ w (α i)) (σ v (α j)) = Bf (α i) (σ (w⁻¹ * v) (α j)) := by
      have h := F16.Glue.geometricForm_geometricRepresentation cs w (α i) (σ (w⁻¹ * v) (α j))
      rwa [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_apply_inv_apply,
        ← F16.Glue.geometricRepresentation_mul_apply] at h
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, smul_sub, ← hc] at hd
    have h2 := DFunLike.congr_fun hd i
    rw [sv_apply, Finsupp.sub_apply, sv_apply] at h2
    simp only [Finsupp.smul_apply, smul_eq_mul, F16.simpleRoot, Finsupp.single_eq_same, mul_one] at h2
    rw [h1]
    push_cast
    simp only [F16.simpleRoot]
    linarith
  · obtain ⟨c, hc⟩ := hI (w⁻¹ * v) j
    obtain ⟨d, hd⟩ := hI (v⁻¹ * w) i
    have h1 : t = c i := by
      have h := congrArg (σ w⁻¹) ht
      rw [map_smul, map_smul, map_smul, F16.Glue.geometricRepresentation_inv_apply_apply,
        ← F16.Glue.geometricRepresentation_mul_apply, ← hc] at h
      have h2 := DFunLike.congr_fun h i
      rw [sv_apply] at h2
      simp only [Finsupp.smul_apply, smul_eq_mul, F16.simpleRoot, Finsupp.single_eq_same, mul_one] at h2
      exact mul_right_cancel₀ (hs i).ne' h2
    have h3 : t * d j = 1 := by
      have h := congrArg (σ v⁻¹) ht
      rw [map_smul, map_smul (σ v⁻¹) (s j), F16.Glue.geometricRepresentation_inv_apply_apply, map_smul,
        ← F16.Glue.geometricRepresentation_mul_apply, ← hd] at h
      have h2 := DFunLike.congr_fun h j
      simp only [Finsupp.smul_apply, sv_apply, smul_eq_mul, F16.simpleRoot, Finsupp.single_eq_same, mul_one] at h2
      apply mul_right_cancel₀ (hs j).ne'
      linarith
    rw [h1] at h3 ⊢
    have h4 : c i * d j = 1 := by exact_mod_cast h3
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with h5 | h5 <;> rw [h5]
    · left; norm_num
    · right; norm_num

end L93Glue

namespace L93Glue

open F1 F16 L93Core

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "Bf" => F16.CoxeterMatrix.geometricForm M

local notation "α" => F16.simpleRoot

omit [Fintype B] [DecidableEq B] in
theorem bf_off {i j : B} (h : i ≠ j) : Bf (α i) (α j) ≤ 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h1 : M i j ≠ 1 := M.off_diagonal i j h
  have : 0 ≤ Real.cos (Real.pi / M i j) := by
    by_cases h0 : M i j = 0
    · rw [h0]; simp
    · have h2 : (2 : ℝ) ≤ M i j := by exact_mod_cast (by omega : 2 ≤ M i j)
      apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      · have := Real.pi_pos; have : 0 ≤ Real.pi / M i j := by positivity
        linarith
      · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
  linarith

omit [Fintype B] [DecidableEq B] in
theorem bf_adj {i j : B} (h : i ≠ j) (hm : M i j ≠ 2) : Bf (α i) (α j) < 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h1 : M i j ≠ 1 := M.off_diagonal i j h
  have : 0 < Real.cos (Real.pi / M i j) := by
    by_cases h0 : M i j = 0
    · rw [h0]; simp
    · have h2 : (2 : ℝ) < M i j := by exact_mod_cast (by omega : 2 < M i j)
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have := Real.pi_pos; have : 0 ≤ Real.pi / M i j := by positivity
        linarith
      · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) h2
  linarith

variable {cs}

/-- Two roots with their scales: the two Cartan integers. -/
theorem cartan {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) :
    ∃ (x y : B →₀ ℝ) (a b : ℝ), 0 < a ∧ 0 < b ∧ sv s β = a • x ∧ sv s γ = b • y ∧ Bf x x = 1 ∧ Bf y y = 1 ∧
      (val (Φ.cor β) γ : ℝ) * a = 2 * b * Bf x y ∧ (val (Φ.cor γ) β : ℝ) * b = 2 * a * Bf x y := by
  obtain ⟨w, i, h1, h2⟩ := m.cor β hβ
  obtain ⟨v, j, h3, h4⟩ := m.cor γ hγ
  refine ⟨_, _, _, _, m.pos i, m.pos j, h1, h3, F16.Glue.geometricForm_root_self cs w i,
    F16.Glue.geometricForm_root_self cs v j, ?_, ?_⟩
  · rw [h2, h3, map_smul, smul_eq_mul]; ring
  · rw [h4, h1, map_smul, smul_eq_mul, F16.Glue.geometricForm_comm]; ring

theorem irr_of_model {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) (hirr : F16.IsIrreducible M) : Irr Φ := by
  have simp_cor : ∀ i j, ∃ a : ℝ, 0 < a ∧ (Φ.cor (Pi.single i 1) j : ℝ) = a * Bf (α i) (α j) := by
    intro i j
    obtain ⟨w, k, h1, h2⟩ := m.cor _ (Φ.simple_mem i)
    have h3 := h2 (Pi.single j 1)
    rw [val_single, sv_single, map_smul, smul_eq_mul] at h3
    rw [sv_single] at h1
    have hk := m.pos k
    have h4 : (F16.CoxeterSystem.geometricRepresentation cs w (α k) : B →₀ ℝ) = (s i / s k) • α i := by
      rw [div_eq_inv_mul, mul_smul, h1, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    rw [h4, map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
    refine ⟨2 * s j * (s i / s k) / s k, by have := m.pos i; have := m.pos j; positivity, ?_⟩
    field_simp at h3 ⊢
    linarith
  refine ⟨?_, ?_, ?_, ?_, hirr.1⟩
  · intro β hβ γ hγ hne hp
    obtain ⟨x, y, a, b, ha, hb, h1, h2, hx, hy, h3, h4⟩ := cartan m hβ hγ
    set p := val (Φ.cor β) γ with hpdef
    set q := val (Φ.cor γ) β with hqdef
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hc : 0 < Bf x y := by
      have : 0 < 2 * b * Bf x y := by rw [← h3]; positivity
      by_contra hcon
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * b) (not_lt.mp hcon)
      linarith
    have hqR : (0 : ℝ) < q := by
      have : 0 < (q : ℝ) * b := by rw [h4]; positivity
      exact pos_of_mul_pos_left this hb.le
    have hq : 0 < q := by exact_mod_cast hqR
    have hone : p = 1 ∨ q = 1 := by
      by_contra! hcon
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
      have hpq : (p : ℝ) * q = 4 * (Bf x y) ^ 2 := by
        have h5 : ((p : ℝ) * a) * (q * b) = (2 * b * Bf x y) * (2 * a * Bf x y) := by rw [h3, h4]
        have h6 : (a * b) * ((p : ℝ) * q) = (a * b) * (4 * (Bf x y) ^ 2) := by linear_combination h5
        exact mul_left_cancel₀ (by positivity) h6
      have hge : 1 ≤ Bf x y := by nlinarith
      have hxy : x = y := by
        by_contra hd
        have h5 := F16.Glue.geometricForm_pos cs (x - y) (sub_ne_zero.mpr hd)
        simp only [map_sub, LinearMap.sub_apply] at h5
        rw [hx, hy, F16.Glue.geometricForm_comm y x] at h5
        linarith
      subst hxy
      rw [hx, mul_one] at h3 h4
      have hab : a = b := by nlinarith
      apply hne
      apply sv_inj m.pos
      rw [h1, h2, hab]
    rcases hone with h5 | h5
    · have h6 := Φ.refl_mem β hβ γ hγ
      rw [← hpdef, h5, one_smul] at h6
      have := neg_mem Φ h6
      rwa [neg_sub] at this
    · have h6 := Φ.refl_mem γ hγ β hβ
      rwa [← hqdef, h5, one_smul] at h6
  · intro β hβ γ hγ hp
    obtain ⟨x, y, a, b, ha, hb, _, _, _, _, h3, h4⟩ := cartan m hβ hγ
    have h5 : 0 ≤ Bf x y := by
      have h6 : 0 ≤ 2 * b * Bf x y := by
        rw [← h3]; exact mul_nonneg (by exact_mod_cast hp) ha.le
      by_contra hcon
      have := mul_neg_of_pos_of_neg (by positivity : 0 < 2 * b) (not_le.mp hcon)
      linarith
    have h6 : 0 ≤ (val (Φ.cor γ) β : ℝ) * b := by rw [h4]; positivity
    exact_mod_cast nonneg_of_mul_nonneg_left h6 hb
  · intro i j hij
    obtain ⟨a, ha, h⟩ := simp_cor i j
    have := mul_nonpos_of_nonneg_of_nonpos ha.le (bf_off (M := M) hij)
    rw [← h] at this
    exact_mod_cast this
  · intro S ⟨a, ha⟩ hS
    obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
      by_contra! hc
      exact hS (Finset.eq_univ_iff_forall.mpr hc)
    obtain ⟨d, _, h1, h2⟩ := ((hirr.2.preconnected a b).some).exists_boundary_dart (S : Set B) ha hb
    have hadj : (SimpleGraph.fromRel fun i j => M i j ≠ 2).Adj d.fst d.snd := d.adj
    rw [SimpleGraph.fromRel_adj] at hadj
    obtain ⟨hne, hm⟩ := hadj
    have hm' : M d.snd d.fst ≠ 2 := by
      rcases hm with h | h
      · rwa [M.symmetric d.snd d.fst]
      · exact h
    obtain ⟨c, hc, h⟩ := simp_cor d.snd d.fst
    refine ⟨d.snd, h2, d.fst, h1, ?_⟩
    have := mul_neg_of_pos_of_neg hc (bf_adj (M := M) hne.symm hm')
    rw [← h] at this
    exact_mod_cast this

end L93Glue

namespace L93Glue

open F1 F16 L93Core

open Classical

open private powers_on_flats from Library.MilnorTools.FactorOfSplitQuotient

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "Bf" => F16.CoxeterMatrix.geometricForm M

local notation "α" => F16.simpleRoot

local notation "Λ" => P2FCS.YU cs

/-- Counting by smallest flat. -/
theorem chi_points {ι : Type} (P : Finset ι) (mf : ι → 𝒮) (hf : ∀ y ∈ P, P2T1.IsFlat cs (mf y)) (t : ℕ)
    (total : ∀ Z : 𝒮, P2T1.IsFlat cs Z → (P.filter (fun y => mf y ≤ Z)).card = t ^ Module.finrank ℝ Z)
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    P2T1.chiX cs μ X t = (P.filter (fun y => mf y = X)).card := by
  let F := (HXP1FLMAux.flats_finite cs).toFinset
  have fm {Z : 𝒮} : Z ∈ F ↔ P2T1.IsFlat cs Z := (HXP1FLMAux.flats_finite cs).mem_toFinset
  let down (Z : 𝒮) := F.filter (· ≤ Z)
  have dm (Z : 𝒮) {H : 𝒮} : H ∈ down Z ↔ P2T1.IsFlat cs H ∧ H ≤ Z := by
    simp only [down, Finset.mem_filter, fm]
  have tot {Z : 𝒮} (hZ : P2T1.IsFlat cs Z) :
      (t : ℤ) ^ Module.finrank ℝ Z = ∑ Y ∈ down Z, ((P.filter (fun y => mf y = Y)).card : ℤ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := mf) (s := P.filter (fun y => mf y ≤ Z)) (t := down Z)
      (fun y hy => (dm Z).mpr ⟨hf y (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩)
    rw [total Z hZ] at h1
    have h2 : ((t ^ Module.finrank ℝ Z : ℕ) : ℤ) = _ := congrArg (fun x : ℕ => (x : ℤ)) h1
    push_cast at h2
    rw [h2]
    apply Finset.sum_congr rfl
    intro Y hY
    obtain ⟨_, hl⟩ := (dm Z).mp hY
    congr 2
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h3, _⟩, h5⟩; exact ⟨h3, h5⟩
    · rintro ⟨h3, h4⟩; exact ⟨⟨h3, h4 ▸ hl⟩, h4⟩
  suffices main : ∀ m : ℕ, ∀ Z : 𝒮, P2T1.IsFlat cs Z → Module.finrank ℝ Z = m →
      P2T1.chiX cs μ Z t = (P.filter (fun y => mf y = Z)).card from main _ X hX rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Z hZ hd
    have h1 := powers_on_flats cs hμ (down Z) (dm Z) (t : ℤ) Z ((dm Z).mpr ⟨hZ, le_rfl⟩)
    rw [tot hZ] at h1
    have h2 : (∑ Y ∈ down Z, if Y ≤ Z then P2T1.chiX cs μ Y t else 0) = ∑ Y ∈ down Z, P2T1.chiX cs μ Y t :=
      Finset.sum_congr rfl (fun Y hY => ite_eq_left ((dm Z).mp hY).2)
    rw [h2] at h1
    have hZm : Z ∈ down Z := (dm Z).mpr ⟨hZ, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hZm, ← Finset.add_sum_erase _ _ hZm] at h1
    have h3 : ∑ Y ∈ (down Z).erase Z, ((P.filter (fun y => mf y = Y)).card : ℤ) =
        ∑ Y ∈ (down Z).erase Z, P2T1.chiX cs μ Y t := by
      apply Finset.sum_congr rfl
      intro Y hY
      obtain ⟨hne, hY'⟩ := Finset.mem_erase.mp hY
      obtain ⟨hf', hl⟩ := (dm Z).mp hY'
      have hlt : Module.finrank ℝ Y < m := by
        rw [← hd]; exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl hne)
      exact (ih _ hlt Y hf' rfl).symm
    rw [h3] at h1
    exact (add_right_cancel h1).symm

section points

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) (t : ℕ)

/-- The value in `ZMod t`. -/
def zv (y : B → ZMod t) (c : B → ℤ) : ZMod t := ∑ j, (c j : ZMod t) * y j

omit [DecidableEq B] in
theorem zv_sum (y : B → ZMod t) (d : B → ℤ) (A : B → B → ℤ) :
    zv t y (∑ i, d i • A i) = ∑ i, (d i : ZMod t) * zv t y (A i) := by
  simp only [zv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem zv_single (y : B → ZMod t) (i : B) : zv t y (Pi.single i 1) = y i := by
  unfold zv
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

/-- The roots that vanish on `Z`. -/
def KZ (M : CoxeterMatrix B) (s : B → ℝ) (Φ : Datum B) (Z : 𝒮) : Set (B → ℤ) :=
  {β | β ∈ Φ.R ∧ ∀ x ∈ Z, F16.CoxeterMatrix.geometricForm M (sv s β) x = 0}

include m in
theorem count_std [NeZero t] (J : Finset B) :
    (Finset.univ.filter (fun y : B → ZMod t => ∀ β ∈ KZ M s Φ (Λ J), zv t y β = 0)).card = t ^ J.card := by
  have h1 : (Finset.univ.filter (fun y : B → ZMod t => ∀ β ∈ KZ M s Φ (Λ J), zv t y β = 0)) =
      Fintype.piFinset (fun i => if i ∈ J then (Finset.univ : Finset (ZMod t)) else {0}) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ J
      · simp [hi]
      · have h2 := h (Pi.single i 1) ⟨Φ.simple_mem i, fun x hx => by
          rw [sv_single, map_smul, LinearMap.smul_apply, (HXP2CFACEAux.mem_YU cs J x).mp hx i hi, smul_zero]⟩
        rw [zv_single] at h2
        simp [hi, h2]
    · rintro h β ⟨_, hβ⟩
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ J
      · obtain ⟨p, hp⟩ := HXP2CFACEAux.exists_dual cs (fun k => if k = i then 1 else 0)
        have hpJ : p ∈ Λ J := by
          rw [HXP2CFACEAux.mem_YU]
          intro k hk
          rw [hp, ite_eq_right (fun hc => hk (by rw [hc]; exact hi))]
        have h3 := hβ p hpJ
        rw [sv, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i] at h3
        · rw [map_smul, LinearMap.smul_apply, hp, ite_eq_left rfl, smul_eq_mul, mul_one] at h3
          have h4 : β i = 0 := by
            rcases mul_eq_zero.mp h3 with h5 | h5
            · exact_mod_cast h5
            · exact absurd h5 (m.pos i).ne'
          rw [h4, Int.cast_zero, zero_mul]
        · intro k _ hk
          rw [map_smul, LinearMap.smul_apply, hp, ite_eq_right hk, smul_zero]
        · simp
      · have := h i
        simp only [hi, ite_false, Finset.mem_singleton] at this
        rw [this, mul_zero]
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ i, (if i ∈ J then (Finset.univ : Finset (ZMod t)) else {0}).card = if i ∈ J then t else 1 := by
    intro i; by_cases hi : i ∈ J <;> simp [hi, ZMod.card]
  simp only [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

include m in
theorem count_flat [NeZero t] {Z : 𝒮} (hZ : P2T1.IsFlat cs Z) :
    (Finset.univ.filter (fun y : B → ZMod t => ∀ β ∈ KZ M s Φ Z, zv t y β = 0)).card = t ^ Module.finrank ℝ Z := by
  obtain ⟨J, g, rfl⟩ := HXP53AAux.flat_is_translated_face cs hZ
  choose A hA using m.act
  let act (w : W) (d : B → ℤ) : B → ℤ := ∑ i, d i • A w i
  have svsum : ∀ (d : B → ℤ) (C : B → B → ℤ), sv s (∑ i, d i • C i) = ∑ i, (d i : ℝ) • sv s (C i) := by
    intro d C
    ext j
    have h := map_sum (Finsupp.lapply (R := ℝ) (M := ℝ) j) (fun i => (d i : ℝ) • sv s (C i)) Finset.univ
    change (∑ i, (d i : ℝ) • sv s (C i)) j = ∑ i, ((d i : ℝ) • sv s (C i)) j at h
    rw [h, sv_apply]
    simp only [Finsupp.smul_apply, sv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hact : ∀ w d, sv s (act w d) = σ w (sv s d) := by
    intro w d
    simp only [act]
    rw [svsum, sv, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hA, map_smul, map_smul, smul_smul]
  have hinv : ∀ w d, act w (act w⁻¹ d) = d := by
    intro w d
    apply sv_inj m.pos
    rw [hact, hact, F16.Glue.geometricRepresentation_apply_inv_apply]
  have hinv' : ∀ w d, act w⁻¹ (act w d) = d := by
    intro w d
    apply sv_inj m.pos
    rw [hact, hact, F16.Glue.geometricRepresentation_inv_apply_apply]
  have hroot : ∀ w, ∀ β ∈ Φ.R, act w β ∈ Φ.R := by
    intro w β hβ
    obtain ⟨v, i, h⟩ := (m.mem β).mp hβ
    exact (m.mem _).mpr ⟨w * v, i, by rw [hact, h, map_smul, F16.Glue.geometricRepresentation_mul_apply]⟩
  let tw (w : W) (y : B → ZMod t) : B → ZMod t := fun i => zv t y (A w i)
  have htw : ∀ w y d, zv t (tw w y) d = zv t y (act w d) := fun w y d => (zv_sum t y d (A w)).symm
  have hA1 : ∀ w i, A w i = act w (Pi.single i 1) := by
    intro w i
    apply sv_inj m.pos
    rw [hact, hA, sv_single]
  have htwinv : ∀ w y, tw w⁻¹ (tw w y) = y := by
    intro w y
    funext i
    change zv t (tw w y) (A w⁻¹ i) = y i
    rw [htw, hA1, hinv, zv_single]
  have htwinv' : ∀ w y, tw w (tw w⁻¹ y) = y := by
    intro w y
    funext i
    change zv t (tw w⁻¹ y) (A w i) = y i
    rw [htw, hA1, hinv', zv_single]
  have hK : ∀ β, β ∈ KZ M s Φ (Λ J) → act g β ∈ KZ M s Φ ((Λ J).map (σ g)) := by
    rintro β ⟨h1, h2⟩
    refine ⟨hroot g β h1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hact, F16.Glue.geometricForm_geometricRepresentation]
    exact h2 x hx
  have hK' : ∀ β, β ∈ KZ M s Φ ((Λ J).map (σ g)) → act g⁻¹ β ∈ KZ M s Φ (Λ J) := by
    rintro β ⟨h1, h2⟩
    refine ⟨hroot _ β h1, fun x hx => ?_⟩
    rw [hact, ← F16.Glue.geometricForm_geometricRepresentation cs g, F16.Glue.geometricRepresentation_apply_inv_apply]
    exact h2 _ ⟨x, hx, rfl⟩
  have hdim : Module.finrank ℝ ((Λ J).map (σ g)) = J.card := by
    have h1 : Function.Injective (σ g) := F16.Glue.geometricRepresentation_apply_injective cs g
    rw [← (Submodule.equivMapOfInjective (σ g) h1 (Λ J)).finrank_eq]
    exact P2DIMYU.unitProof_P2DIMYU B W M cs J
  rw [hdim, ← count_std m t J]
  refine Finset.card_nbij' (tw g) (tw g⁻¹) ?_ ?_ (fun y _ => htwinv g y) (fun y _ => htwinv' g y)
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    intro β hβ
    rw [htw]; exact hy _ (hK β hβ)
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    intro β hβ
    rw [htw]; exact hy _ (hK' β hβ)

end points

end L93Glue

namespace L93Glue

open F1 F16 L93Core

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "Bf" => F16.CoxeterMatrix.geometricForm M

local notation "α" => F16.simpleRoot

theorem bf_nondeg (cs : CoxeterSystem M W) : (F16.CoxeterMatrix.geometricForm M).Nondegenerate := by
  have h0 : ∀ v : B →₀ ℝ, (∀ w, Bf v w = 0) → v = 0 := by
    intro v hv
    by_contra hne
    exact (F16.Glue.geometricForm_pos cs v hne).ne' (hv v)
  first
  | exact h0
  | exact ⟨h0, fun v hv => h0 v (fun w => by rw [F16.Glue.geometricForm_comm]; exact hv w)⟩

theorem bf_refl : (F16.CoxeterMatrix.geometricForm M).IsRefl := fun x y h => by
  rw [F16.Glue.geometricForm_comm]; exact h

/-- The real coordinate map. -/
noncomputable def Tm (s : B → ℝ) : (B → ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun v := ∑ i, (v i * s i) • α i
  map_add' u v := by simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul, Finset.smul_sum, RingHom.id_apply]

omit [DecidableEq B] in
theorem Tm_cst (s : B → ℝ) (c : B → ℤ) : Tm s (cst c) = sv s c := rfl

omit [DecidableEq B] in
theorem Tm_apply (s : B → ℝ) (v : B → ℝ) (j : B) : Tm s v j = v j * s j := by
  have h := map_sum (Finsupp.lapply (R := ℝ) (M := ℝ) j) (fun i => (v i * s i) • (α i : B →₀ ℝ)) Finset.univ
  change Tm s v j = ∑ i, ((v i * s i) • (α i : B →₀ ℝ)) j at h
  rw [h]
  simp [F16.simpleRoot, Finsupp.single_apply]

omit [DecidableEq B] in
theorem Tm_inj {s : B → ℝ} (hs : ∀ i, 0 < s i) : Function.Injective (Tm s) := by
  intro u v h
  funext j
  have h1 := DFunLike.congr_fun h j
  rw [Tm_apply, Tm_apply] at h1
  exact mul_right_cancel₀ (hs j).ne' h1

section

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) (t : ℕ)

/-- The smallest flat of a point: the intersection of the mirrors of the roots that vanish modulo `t`. -/
noncomputable def mf (cs : CoxeterSystem M W) (s : B → ℝ) (Φ : Datum B) (t : ℕ) (y : B → ZMod t) : 𝒮 :=
  ⨅ r ∈ Finset.univ.filter (fun r : W => cs.IsReflection r ∧ ∃ β ∈ Φ.R, zv t y β = 0 ∧
    ∀ x, x ∈ PRINTBR.fixSp cs r ↔ F16.CoxeterMatrix.geometricForm M (sv s β) x = 0), PRINTBR.fixSp cs r

theorem mf_flat (y : B → ZMod t) : P2T1.IsFlat cs (mf cs s Φ t y) :=
  ⟨_, fun _ hr => (Finset.mem_filter.mp hr).2.1, rfl⟩

include m in
theorem root_mirror {β : B → ℤ} (h : β ∈ Φ.R) : ∃ r, cs.IsReflection r ∧
    ∀ x, x ∈ PRINTBR.fixSp cs r ↔ Bf (sv s β) x = 0 := by
  obtain ⟨w, i, h1⟩ := (m.mem β).mp h
  refine ⟨w * cs.simple i * w⁻¹, ⟨w, i, rfl⟩, fun x => ?_⟩
  rw [HXP2CFACEAux.mem_fixSp_conj, h1, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]
  simp [(m.pos i).ne']

include m in
theorem mirror_root {r : W} (h : cs.IsReflection r) : ∃ β ∈ Φ.R, ∀ x, x ∈ PRINTBR.fixSp cs r ↔ Bf (sv s β) x = 0 := by
  obtain ⟨w, i, rfl⟩ := h
  obtain ⟨c, hc⟩ := m.act w i
  refine ⟨c, (m.mem c).mpr ⟨w, i, by rw [hc, map_smul]⟩, fun x => ?_⟩
  rw [HXP2CFACEAux.mem_fixSp_conj, hc, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]
  simp [(m.pos i).ne']

include m in
theorem mem_mf (y : B → ZMod t) (x : B →₀ ℝ) :
    x ∈ mf cs s Φ t y ↔ ∀ β ∈ Φ.R, zv t y β = 0 → Bf (sv s β) x = 0 := by
  simp only [mf, Submodule.mem_iInf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h β hβ hz
    obtain ⟨r, h1, h2⟩ := root_mirror m hβ
    exact (h2 x).mp (h r ⟨h1, β, hβ, hz, h2⟩)
  · rintro h r ⟨_, β, hβ, hz, h2⟩
    exact (h2 x).mpr (h β hβ hz)

/-- The integer representative of a point. -/
def lift (y : B → ZMod t) : B → ℤ := fun i => ((y i).val : ℤ)

omit [DecidableEq B] in
theorem lift_dvd [NeZero t] (y : B → ZMod t) (β : B → ℤ) : (t : ℤ) ∣ val (lift t y) β ↔ zv t y β = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have : ((val (lift t y) β : ℤ) : ZMod t) = zv t y β := by
    simp only [val, zv, lift]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => by rw [ZMod.natCast_val, ZMod.cast_id])
  rw [this]

include m in
theorem mf_orth [NeZero t] (y : B → ZMod t) :
    mf cs s Φ t y = (F16.CoxeterMatrix.geometricForm M).orthogonal ((SD Φ t (lift t y)).map (Tm s)) := by
  ext x
  rw [mem_mf m, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h v hv
    have h1 : (SD Φ t (lift t y)).map (Tm s) ≤ LinearMap.ker ((F16.CoxeterMatrix.geometricForm M).flip x) := by
      rw [SD, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨β, ⟨hb, hd⟩, rfl⟩, rfl⟩
      rw [Tm_cst]
      exact h β hb ((lift_dvd t y β).mp hd)
    exact h1 hv
  · intro h β hβ hz
    exact h _ ⟨cst β, Submodule.subset_span ⟨β, ⟨hβ, (lift_dvd t y β).mpr hz⟩, rfl⟩, Tm_cst s β⟩

include m in
theorem mf_dim [NeZero t] (y : B → ZMod t) :
    Module.finrank ℝ (mf cs s Φ t y) + Module.finrank ℝ (SD Φ t (lift t y)) = Fintype.card B := by
  have h1 := LinearMap.BilinForm.finrank_orthogonal (bf_nondeg cs) ((SD Φ t (lift t y)).map (Tm s))
  rw [← mf_orth m, ← (Submodule.equivMapOfInjective (Tm s) (Tm_inj m.pos) (SD Φ t (lift t y))).finrank_eq,
    Module.finrank_finsupp_self] at h1
  have h2 := Submodule.finrank_le (SD Φ t (lift t y))
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

variable {mk : B → ℕ}

include m in
theorem mf_le [NeZero t] (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (hco : ∀ i, Nat.Coprime t (mk i)) (y : B → ZMod t) {Z : 𝒮}
    (hZ : P2T1.IsFlat cs Z) : mf cs s Φ t y ≤ Z ↔ ∀ β ∈ KZ M s Φ Z, zv t y β = 0 := by
  have ht : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  have hP := core Φ ht hm hmp hmax (fun i => Nat.isCoprime_iff_coprime.mpr (hco i)) (lift t y)
  constructor
  · rintro h β ⟨hβ, hb⟩
    rw [← lift_dvd]
    apply hP.1 β hβ
    have h1 : sv s β ∈ (F16.CoxeterMatrix.geometricForm M).orthogonal
        ((F16.CoxeterMatrix.geometricForm M).orthogonal ((SD Φ t (lift t y)).map (Tm s))) := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro x hx
      rw [← mf_orth m] at hx
      change Bf x (sv s β) = 0
      rw [F16.Glue.geometricForm_comm]
      exact hb x (h hx)
    rw [LinearMap.BilinForm.orthogonal_orthogonal (bf_nondeg cs) (bf_refl (M := M))] at h1
    obtain ⟨v, hv, h2⟩ := h1
    rw [← Tm_cst] at h2
    rwa [← Tm_inj m.pos h2]
  · intro h x hx
    obtain ⟨A, hA, rfl⟩ := hZ
    simp only [Submodule.mem_iInf]
    intro r hr
    obtain ⟨β, hβ, h1⟩ := mirror_root m (hA r hr)
    rw [h1]
    refine (mem_mf m t y x).mp hx β hβ (h β ⟨hβ, fun z hz => (h1 z).mp ?_⟩)
    simp only [Submodule.mem_iInf] at hz
    exact hz r hr

include m in
/-- **The point count.** -/
theorem chi_eq_card [NeZero t] (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (hco : ∀ i, Nat.Coprime t (mk i))
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    P2T1.chiX cs μ X t = (Finset.univ.filter (fun y : B → ZMod t => mf cs s Φ t y = X)).card := by
  refine chi_points (cs := cs) Finset.univ (mf cs s Φ t) (fun y _ => mf_flat t y) t (fun Z hZ => ?_) hμ hX
  simp only [mf_le m t hm hmp hmax hco _ hZ]
  exact count_flat m t hZ

include m in
/-- **The bound.** A point with smallest flat `X` needs the weight of `dim X + 1` marks, the mark one of the extra node included. -/
theorem bound_of_ne_zero [NeZero t] (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (hco : ∀ i, Nat.Coprime t (mk i))
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) (h : P2T1.chiX cs μ X t ≠ 0) :
    (∃ S : Finset B, Module.finrank ℝ X ≤ S.card ∧ 1 + ∑ i ∈ S, mk i ≤ t) ∨
    (∃ S : Finset B, Module.finrank ℝ X + 1 ≤ S.card ∧ ∑ i ∈ S, mk i ≤ t) := by
  rw [chi_eq_card m t hm hmp hmax hco hμ hX] at h
  have h1 : (Finset.univ.filter (fun y : B → ZMod t => mf cs s Φ t y = X)).Nonempty := by
    rw [← Finset.card_pos]; exact Nat.pos_of_ne_zero (by exact_mod_cast h)
  obtain ⟨y, hy⟩ := h1
  have hy' := (Finset.mem_filter.mp hy).2
  have ht : (0 : ℤ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  have hP := (core Φ ht hm hmp hmax (fun i => Nat.isCoprime_iff_coprime.mpr (hco i)) (lift t y)).2
  have hd := mf_dim m t y
  rw [hy'] at hd
  rcases hP with ⟨S, h2, h3⟩ | ⟨S, h2, h3⟩
  · exact Or.inl ⟨S, by omega, by exact_mod_cast h3⟩
  · exact Or.inr ⟨S, by omega, by exact_mod_cast h3⟩

end

end L93Glue

namespace L93Glue

open F1 F16 L93Core

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "α" => F16.simpleRoot

/-- The form in integer coordinates. -/
noncomputable def qf (M : CoxeterMatrix B) (s : B → ℝ) (g h : B → ℤ) : ℝ := F16.CoxeterMatrix.geometricForm M (sv s g) (sv s h)

omit [DecidableEq B] in
theorem qf_comm (s : B → ℝ) (g h : B → ℤ) : qf M s g h = qf M s h g := F16.Glue.geometricForm_comm _ _

omit [DecidableEq B] in
theorem qf_sub_left (s : B → ℝ) (g g' h : B → ℤ) : qf M s (g - g') h = qf M s g h - qf M s g' h := by
  simp only [qf, sv_sub, map_sub, LinearMap.sub_apply]

omit [DecidableEq B] in
theorem qf_sub_right (s : B → ℝ) (g h h' : B → ℤ) : qf M s g (h - h') = qf M s g h - qf M s g h' := by
  simp only [qf, sv_sub, map_sub]

theorem qf_expand (s : B → ℝ) (g h : B → ℤ) : qf M s g h = ∑ i, (g i : ℝ) * qf M s (Pi.single i 1) h := by
  simp only [qf, sv_single]
  conv_lhs => rw [sv]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]

section

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)

include m

theorem cor_form {β : B → ℤ} (h : β ∈ Φ.R) (d : B → ℤ) : (val (Φ.cor β) d : ℝ) * qf M s β β = 2 * qf M s β d := by
  obtain ⟨w, i, h1, h2⟩ := m.cor β h
  have h3 := h2 d
  simp only [qf]
  rw [h1]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_root_self, mul_one]
  linear_combination (s i) * h3

theorem qf_pos {β : B → ℤ} (h : β ∈ Φ.R) : 0 < qf M s β β := by
  obtain ⟨w, i, h1, _⟩ := m.cor β h
  simp only [qf]
  rw [h1]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_root_self, mul_one]
  exact mul_pos (m.pos i) (m.pos i)

/-- The length of a simple root. -/
theorem qf_two (g h : B → ℤ) :
    2 * qf M s g h = ∑ i, (g i : ℝ) * ((val (Φ.cor (Pi.single i 1)) h : ℝ) * qf M s (Pi.single i 1) (Pi.single i 1)) := by
  rw [qf_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [cor_form m (Φ.simple_mem i)]; ring

/-- The highest root has the length of a simple root. -/
theorem qf_len {β : B → ℤ} (h : β ∈ Φ.R) : ∃ k, qf M s β β = qf M s (Pi.single k 1) (Pi.single k 1) := by
  obtain ⟨w, i, h1, _⟩ := m.cor β h
  refine ⟨i, ?_⟩
  simp only [qf]
  rw [h1, sv_single]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_root_self]
  rw [F16.Glue.geometricForm_simpleRoot_self]

/-- The sum of all simple roots is not longer than any simple root. -/
theorem sum_short (I : Irr Φ) (r : B) : qf M s 1 1 ≤ qf M s (Pi.single r 1) (Pi.single r 1) := by
  let ind (S : Finset B) : B → ℤ := fun i => if i ∈ S then 1 else 0
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card B → ∃ S : Finset B, S.card = k ∧ S.Nonempty ∧
      qf M s (ind S) (ind S) ≤ qf M s (Pi.single r 1) (Pi.single r 1) by
    obtain ⟨S, h1, _, h2⟩ := h (Fintype.card B) (Fintype.card_pos_iff.mpr I.ne) le_rfl
    have h3 : S = Finset.univ := (Finset.card_eq_iff_eq_univ S).mp h1
    have h4 : ind S = 1 := by funext i; simp [ind, h3]
    rwa [h4] at h2
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    refine ⟨{r}, by simp, ⟨r, by simp⟩, le_of_eq ?_⟩
    have : ind {r} = Pi.single r 1 := by funext i; by_cases h : i = r <;> simp [ind, h]
    rw [this]
  | succ k _ ih =>
    intro hk'
    obtain ⟨S, h1, h2, h3⟩ := ih (by omega)
    have hU : S ≠ Finset.univ := by rintro rfl; rw [Finset.card_univ] at h1; omega
    obtain ⟨i, hi, j, hj, hn⟩ := I.conn S h2 hU
    refine ⟨insert i S, by rw [Finset.card_insert_of_notMem hi, h1], ⟨i, Finset.mem_insert_self _ _⟩, ?_⟩
    have h4 : ind (insert i S) = ind S - (-(Pi.single i 1 : B → ℤ)) := by
      funext x
      by_cases hx : x = i
      · subst hx; simp [ind, hi]
      · simp [ind, hx]
    have hv : val (Φ.cor (Pi.single i 1)) (ind S) ≤ -1 := by
      have : val (Φ.cor (Pi.single i 1)) (ind S) < 0 := by
        refine Finset.sum_neg' (fun x _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · by_cases hx : x ∈ S
          · have : i ≠ x := fun h => hi (h ▸ hx)
            simpa [ind, hx] using I.off i x this
          · simp [ind, hx]
        · simpa [ind, hj] using hn
      omega
    have h5 := cor_form m (Φ.simple_mem i) (ind S)
    have h6 := qf_pos m (Φ.simple_mem i)
    have h7 : (val (Φ.cor (Pi.single i 1)) (ind S) : ℝ) ≤ -1 := by exact_mod_cast hv
    have h8 : ∀ g h : B → ℤ, qf M s (-g) h = - qf M s g h := fun g h => by
      have := qf_sub_left (M := M) s 0 g h
      have h0 : qf M s 0 h = 0 := by have := qf_sub_left (M := M) s 0 0 h; simpa using this
      rwa [zero_sub, h0, zero_sub] at this
    have h9 : ∀ g h : B → ℤ, qf M s g (-h) = - qf M s g h := fun g h => by
      rw [qf_comm, h8, qf_comm]
    rw [h4, qf_sub_left, qf_sub_right, qf_sub_right]
    simp only [h8, h9]
    rw [qf_comm s (ind S) (Pi.single i 1)]
    nlinarith

theorem few_ones (I : Irr Φ) {mk : B → ℕ} (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (h2 : ∀ i, mk i ≤ 2) :
    (∀ i, mk i = 1) ∨ (Finset.univ.filter (fun i => mk i = 1)).card ≤ 3 := by
  by_cases hall : ∀ i, mk i = 1
  · exact Or.inl hall
  right
  obtain ⟨i₂, hi₂⟩ := not_forall.mp hall
  set θ : B → ℤ := fun i => (mk i : ℤ) with hθ
  let c (i j : B) : ℤ := Φ.cor (Pi.single i 1) j
  have cii : ∀ i, c i i = 2 := fun i => by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have hdom : ∀ i, 0 ≤ val (Φ.cor (Pi.single i 1)) θ := by
    intro i
    by_contra hc
    have h1 := hmax _ (Φ.refl_mem _ (Φ.simple_mem i) θ hm) i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
    change θ i - _ ≤ θ i at h1
    omega
  have hnb : ∀ i, mk i = 1 → ∃ j, mk j = 2 ∧ c i j < 0 := by
    let S : Finset B := Finset.univ.filter (fun i => mk i = 1 ∧ ¬ ∃ j, mk j = 2 ∧ c i j < 0)
    have hS : S = ∅ := by
      by_contra hne
      have hU : S ≠ Finset.univ := by
        intro h
        have : i₂ ∈ S := by rw [h]; exact Finset.mem_univ _
        exact hi₂ (Finset.mem_filter.mp this).2.1
      obtain ⟨i, hi, j, hj, hn⟩ := I.conn S (Finset.nonempty_iff_ne_empty.mpr hne) hU
      obtain ⟨_, hj1, hj2⟩ := Finset.mem_filter.mp hj
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      have hn' : c j i < 0 := by
        have h1 := I.off j i hij.symm
        rcases h1.lt_or_eq with h3 | h3
        · exact h3
        · exfalso
          have h4 := I.sgn _ (Φ.simple_mem j) _ (Φ.simple_mem i) (by rw [val_single, h3])
          rw [val_single] at h4
          omega
      have hi1 : mk i = 1 := by
        have := hmp i; have := h2 i
        by_contra hc
        exact hj2 ⟨i, by omega, hn'⟩
      obtain ⟨k, hk2, hk⟩ : ∃ k, mk k = 2 ∧ c i k < 0 := by
        by_contra hc
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hc⟩)
      have hik : i ≠ k := by rintro rfl; omega
      have hjk : j ≠ k := by rintro rfl; omega
      have h5 := hdom i
      have h6 : val (Φ.cor (Pi.single i 1)) θ ≤ θ i * c i i + (θ j * c i j + θ k * c i k) := by
        unfold val
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
        have hk' : k ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩⟩
        rw [← Finset.add_sum_erase _ _ hj', ← Finset.add_sum_erase _ _ hk']
        have : ∑ x ∈ ((Finset.univ.erase i).erase j).erase k, θ x * Φ.cor (Pi.single i 1) x ≤ 0 := by
          apply Finset.sum_nonpos
          intro x hx
          have hx' : i ≠ x := by
            rintro rfl; simp at hx
          exact mul_nonpos_of_nonneg_of_nonpos (by simp [hθ]) (I.off i x hx')
        simp only [c]
        linarith
      rw [cii] at h6
      simp only [hθ, hi1, hj1, hk2] at h6 h5
      push_cast at h6
      change c i j < 0 at hn
      omega
    intro i hi
    by_contra hc
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hc⟩
    rw [hS] at this; simp at this
  have hsplit : ∀ (i : B) (g : B → ℤ), val (Φ.cor (Pi.single i 1)) g = g i * 2 + ∑ x ∈ Finset.univ.erase i, g x * c i x := by
    intro i g
    unfold val
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    change g i * c i i + _ = _
    rw [cii]
  have hz : ∀ i, mk i = 1 → val (Φ.cor (Pi.single i 1)) θ = 0 := by
    intro i hi
    obtain ⟨j, hj, hn⟩ := hnb i hi
    have hij : i ≠ j := by rintro rfl; omega
    have h5 := hdom i
    have h6 : ∑ x ∈ Finset.univ.erase i, θ x * c i x ≤ -2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have : ∑ x ∈ (Finset.univ.erase i).erase j, θ x * c i x ≤ 0 := by
        apply Finset.sum_nonpos
        intro x hx
        have hx' : i ≠ x := by rintro rfl; simp at hx
        exact mul_nonpos_of_nonneg_of_nonpos (by simp [hθ]) (I.off i x hx')
      have h7 : θ j * c i j ≤ -2 := by
        simp only [hθ, hj]; push_cast; omega
      linarith
    rw [hsplit] at h5 ⊢
    have : θ i = 1 := by simp [hθ, hi]
    rw [this] at h5 ⊢
    omega
  have hP1 : ∀ i, mk i = 1 → 1 ≤ val (Φ.cor (Pi.single i 1)) (1 - θ) := by
    intro i hi
    obtain ⟨j, hj, hn⟩ := hnb i hi
    have hij : i ≠ j := by rintro rfl; omega
    rw [hsplit]
    have h1 : (1 - θ) i = 0 := by simp [hθ, hi]
    rw [h1, zero_mul, zero_add]
    have : 0 < ∑ x ∈ Finset.univ.erase i, (1 - θ) x * c i x := by
      refine Finset.sum_pos' (fun x hx => ?_) ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, ?_⟩
      · have hx' : i ≠ x := (Finset.mem_erase.mp hx).1.symm
        refine mul_nonneg_of_nonpos_of_nonpos ?_ (I.off i x hx')
        have := hmp x
        simp only [Pi.sub_apply, Pi.one_apply, hθ]; omega
      · refine mul_pos_of_neg_of_neg ?_ hn
        simp [hθ, hj]
    omega
  let ℓ : B → ℝ := fun i => qf M s (Pi.single i 1) (Pi.single i 1)
  have hℓ : ∀ i, 0 < ℓ i := fun i => qf_pos m (Φ.simple_mem i)
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ ℓ ⟨i₂, Finset.mem_univ _⟩
  obtain ⟨k, hk⟩ := qf_len m hm
  have hL : ℓ r ≤ qf M s θ θ := by rw [hk]; exact hr k (Finset.mem_univ k)
  have hc0 : ∀ i, 0 ≤ Φ.cor θ i := by
    intro i
    have := I.sgn _ (Φ.simple_mem i) _ hm (hdom i)
    rwa [val_single] at this
  have hc1 : 1 ≤ val (Φ.cor θ) 1 := by
    by_contra hcon
    have h3 : val (Φ.cor θ) 1 = ∑ i, Φ.cor θ i := by simp [val]
    have h4 : 0 ≤ ∑ i, Φ.cor θ i := Finset.sum_nonneg (fun i _ => hc0 i)
    have h5 : ∑ i, Φ.cor θ i = 0 := by omega
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hc0 i)).mp h5
    have h7 := Φ.cor_self θ hm
    have h8 : val (Φ.cor θ) θ = 0 := Finset.sum_eq_zero (fun i hi => by rw [h6 i hi, mul_zero])
    omega
  have hup : qf M s (1 - θ) (1 - θ) ≤ ℓ r := by
    have h3 := cor_form m hm 1
    have h4 := qf_pos m hm
    have h5 : (1 : ℝ) ≤ val (Φ.cor θ) 1 := by exact_mod_cast hc1
    have h6 := sum_short m I r
    rw [qf_sub_left, qf_sub_right, qf_sub_right, qf_comm s 1 θ]
    change _ ≤ qf M s (Pi.single r 1) (Pi.single r 1)
    nlinarith
  let O : Finset B := Finset.univ.filter (fun i => mk i = 1)
  let o : B → ℤ := fun i => if mk i = 1 then 1 else 0
  have ho : (1 - θ) = (o - θ) - (1 - θ) := by
    funext i
    have h3 := hmp i; have h4 := h2 i
    have h5 : mk i = 1 ∨ mk i = 2 := by omega
    rcases h5 with h5 | h5 <;> simp [o, hθ, h5]
  have hlow : (O.card : ℝ) * ℓ r + qf M s θ θ ≤ 4 * qf M s (1 - θ) (1 - θ) := by
    have h3 : 2 * qf M s (1 - θ) (1 - θ) = qf M s o (1 - θ) - qf M s θ (1 - θ) := by
      have h4 : qf M s (1 - θ) (1 - θ) = qf M s o (1 - θ) - qf M s θ (1 - θ) - qf M s (1 - θ) (1 - θ) := by
        conv_lhs => rw [ho]
        rw [qf_sub_left, qf_sub_left, ← ho]
      linarith
    have h4 : (O.card : ℝ) * ℓ r ≤ 2 * qf M s o (1 - θ) := by
      rw [qf_two m]
      calc (O.card : ℝ) * ℓ r = ∑ _i ∈ O, ℓ r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ O, (val (Φ.cor (Pi.single i 1)) (1 - θ) : ℝ) * ℓ i := by
          apply Finset.sum_le_sum
          intro i hi
          have h5 : (1 : ℝ) ≤ val (Φ.cor (Pi.single i 1)) (1 - θ) := by
            exact_mod_cast hP1 i (Finset.mem_filter.mp hi).2
          have := hr i (Finset.mem_univ i)
          have := hℓ i
          nlinarith
        _ = _ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hi : mk i = 1 <;> simp [o, hi, ℓ]
    have h5 : -(2 * qf M s θ (1 - θ)) = qf M s θ θ := by
      rw [qf_comm, qf_two m]
      have h6 := qf_two m θ θ
      have h7 : ∑ i, ((θ i : ℝ)) * ((val (Φ.cor (Pi.single i 1)) θ : ℝ) * qf M s (Pi.single i 1) (Pi.single i 1)) =
          2 * -(∑ i, (((1 - θ) i : ℤ) : ℝ) * ((val (Φ.cor (Pi.single i 1)) θ : ℝ) * qf M s (Pi.single i 1) (Pi.single i 1))) := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have h3 := hmp i; have h4 := h2 i
        have h5 : mk i = 1 ∨ mk i = 2 := by omega
        rcases h5 with h5 | h5
        · rw [hz i h5]; simp
        · simp only [Pi.sub_apply, Pi.one_apply, hθ, h5]; push_cast; ring
      linarith
    linarith
  have hfin : ((O.card : ℝ) + 1) * ℓ r ≤ 4 * ℓ r := by nlinarith
  have h9 : (O.card : ℝ) + 1 ≤ 4 := le_of_mul_le_mul_right hfin (hℓ r)
  have h10 : O.card + 1 ≤ 4 := by exact_mod_cast h9
  change O.card ≤ 3
  omega

end

end L93Glue

namespace L93Glue

open F1 F16 L93Core

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)

/-- `dim X - 1` different natural zeros are enough. -/
theorem factor_of_zeros {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (T : Finset ℕ) (hT : Module.finrank ℝ X ≤ T.card + 1) (h0 : ∀ t ∈ T, P2T1.chiX cs μ X t = 0) :
    ∃ e : Fin (Module.finrank ℝ X) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i, (t - (e i : ℤ)) := by
  by_cases hd : Module.finrank ℝ X ≤ 2
  · exact HXP53AAux.factor_low cs hμ hX hd
  have hne : X ≠ ⊥ := by rintro rfl; simp at hd
  obtain ⟨q, hq, hdeg, he⟩ := HXP53AAux.exists_monic_quotient cs hμ hX hne
  obtain ⟨T', hT', hc⟩ := Finset.exists_subset_card_eq (show Module.finrank ℝ X - 1 ≤ T.card by omega)
  let p : Polynomial ℤ := (Polynomial.X - Polynomial.C 1) * q
  have hp : p.Monic := (Polynomial.monic_X_sub_C 1).mul hq
  have hpd : p.natDegree = Module.finrank ℝ X := by
    rw [(Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_mul hq, Polynomial.natDegree_X_sub_C, hdeg]; omega
  have hpe : ∀ t : ℤ, p.eval t = P2T1.chiX cs μ X t := fun t => by rw [he]; simp [p]
  let u : Polynomial ℤ := ∏ t ∈ T', (Polynomial.X - Polynomial.C (t : ℤ))
  have hu : u.Monic := Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)
  have hud : u.natDegree = T'.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)]
    exact (Finset.sum_congr rfl (fun t _ => Polynomial.natDegree_X_sub_C _)).trans (by simp)
  have hdvd : u ∣ p := by
    have h1 : (T'.val.map (fun t : ℕ => (t : ℤ))) ≤ p.roots := by
      rw [Multiset.le_iff_subset (Multiset.Nodup.map (fun a b h => by exact_mod_cast h) T'.nodup)]
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hz
      rw [Polynomial.mem_roots hp.ne_zero]
      exact (hpe t).trans (h0 t (hT' ht))
    have h2 := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp.ne_zero _).mpr h1
    rw [Multiset.map_map] at h2
    exact h2
  obtain ⟨r, hr⟩ := hdvd
  have hrm : r.Monic := hu.of_mul_monic_left (hr ▸ hp)
  have hrd : r.natDegree = 1 := by
    have := hu.natDegree_mul hrm
    rw [← hr, hpd, hud] at this; omega
  have hr1 := hrm.eq_X_add_C hrd
  have hev : ∀ t : ℤ, P2T1.chiX cs μ X t = (t - (-(r.coeff 0))) * ∏ x ∈ T', (t - (x : ℤ)) := by
    intro t
    rw [← hpe, hr, hr1]
    simp only [u, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
    ring
  have hpos : 0 ≤ -(r.coeff 0) := by
    by_contra! hn
    exact HXP53AAux.chiX_ne_zero_of_neg cs hμ hX hn (by rw [hev, sub_self, zero_mul])
  have hf : Module.finrank ℝ X = T'.card + 1 := by omega
  rw [hf]
  refine ⟨Fin.cons (-(r.coeff 0)).toNat (fun i => ((T'.equivFin.symm i : T') : ℕ)), fun t => ?_⟩
  rw [hev, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Int.toNat_of_nonneg hpos]
  congr 1
  rw [← Finset.prod_coe_sort T' (fun x => t - (x : ℤ))]
  exact (Equiv.prod_comp T'.equivFin.symm (fun x : T' => t - ((x : ℕ) : ℤ))).symm

/-- The integers that the marks exclude in dimension `d`. -/
def Excl (mk : B → ℕ) (d t : ℕ) : Prop :=
  1 ≤ t ∧ (∀ i, Nat.Coprime t (mk i)) ∧ (∀ S : Finset B, d ≤ S.card → t < 1 + ∑ i ∈ S, mk i) ∧
    ∀ S : Finset B, d + 1 ≤ S.card → t < ∑ i ∈ S, mk i

section

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}

include m

theorem zero_of_excl (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    {t : ℕ} (h : Excl mk (Module.finrank ℝ X) t) : P2T1.chiX cs μ X t = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have : NeZero t := ⟨by omega⟩
  by_contra hc
  rcases bound_of_ne_zero m t hm hmp hmax h2 hμ hX hc with ⟨S, h5, h6⟩ | ⟨S, h5, h6⟩
  · have := h3 S h5; omega
  · have := h4 S h5; omega

/-- **ROOTS when every mark is at most two.** -/
theorem roots_of_le_two (I : Irr Φ) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (h2 : ∀ i, mk i ≤ 2)
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    ∃ e : Fin (Module.finrank ℝ X) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i, (t - (e i : ℤ)) := by
  by_cases hd : Module.finrank ℝ X ≤ 2
  · exact HXP53AAux.factor_low cs hμ hX hd
  set d := Module.finrank ℝ X with hdd
  rcases few_ones m I hm hmp hmax h2 with h1 | h1
  · refine factor_of_zeros hμ hX (Finset.Icc 1 (d - 1)) (by rw [Nat.card_Icc]; omega) (fun t ht => ?_)
    rw [Finset.mem_Icc] at ht
    refine zero_of_excl m hm hmp hmax hμ hX ⟨ht.1, fun i => by rw [h1]; exact Nat.coprime_one_right t, ?_, ?_⟩ <;>
    · intro S hS
      simp only [h1, Finset.sum_const, smul_eq_mul, mul_one]
      omega
  · have hsum : ∀ S : Finset B, 2 * S.card ≤ ∑ i ∈ S, mk i + 3 := by
      intro S
      have h3 : ∀ i ∈ S, 2 ≤ mk i + (if mk i = 1 then 1 else 0) := by
        intro i _
        have := hmp i
        split_ifs <;> omega
      have h4 := Finset.sum_le_sum h3
      rw [Finset.sum_const, Finset.sum_add_distrib, smul_eq_mul, ← Finset.card_filter] at h4
      have h5 : (S.filter (fun i => mk i = 1)).card ≤ 3 :=
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans h1
      omega
    refine factor_of_zeros hμ hX ((Finset.range (d - 1)).image (fun k => 2 * k + 1)) ?_ ?_
    · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]; omega
    · intro t ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_range] at hk
      refine zero_of_excl m hm hmp hmax hμ hX ⟨by omega, fun i => ?_, ?_, ?_⟩
      · have := hmp i; have := h2 i
        have h6 : mk i = 1 ∨ mk i = 2 := by omega
        rcases h6 with h6 | h6 <;> rw [h6]
        · exact Nat.coprime_one_right _
        · exact (Nat.coprime_two_right).mpr ⟨k, rfl⟩
      all_goals
        intro S hS
        have := hsum S
        omega

end

end L93Glue

namespace L93Glue

open F16 L93Core

open Classical

open private full_flat isFlat_inf_fix finrank_inf_fix from Library.MilnorTools.FactorOfSplitQuotient

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)

/-- `dim X - 1` known zeros leave one integer zero. -/
theorem one_left {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (f : ℕ → ℤ) (hf : Function.Injective f) {n : ℕ} (hn : n + 1 = Module.finrank ℝ X)
    (h0 : ∀ k < n, P2T1.chiX cs μ X (f k) = 0) :
    ∃ c : ℤ, ∀ t : ℤ, P2T1.chiX cs μ X t = (t - c) * ∏ k ∈ Finset.range n, (t - f k) := by
  have hne : X ≠ ⊥ := by rintro rfl; simp at hn
  obtain ⟨q, hq, hdeg, he⟩ := HXP53AAux.exists_monic_quotient cs hμ hX hne
  let p : Polynomial ℤ := (Polynomial.X - Polynomial.C 1) * q
  have hp : p.Monic := (Polynomial.monic_X_sub_C 1).mul hq
  have hpd : p.natDegree = n + 1 := by
    rw [(Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_mul hq, Polynomial.natDegree_X_sub_C, hdeg]; omega
  have hpe : ∀ t : ℤ, p.eval t = P2T1.chiX cs μ X t := fun t => by rw [he]; simp [p]
  let u : Polynomial ℤ := ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (f k))
  have hu : u.Monic := Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)
  have hud : u.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)]
    exact (Finset.sum_congr rfl (fun t _ => Polynomial.natDegree_X_sub_C _)).trans (by simp)
  have hdvd : u ∣ p := by
    have h1 : ((Finset.range n).val.map f) ≤ p.roots := by
      rw [Multiset.le_iff_subset (Multiset.Nodup.map hf (Finset.range n).nodup)]
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hz
      rw [Polynomial.mem_roots hp.ne_zero]
      exact (hpe _).trans (h0 t (Finset.mem_range.mp ht))
    have h2 := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp.ne_zero _).mpr h1
    rw [Multiset.map_map] at h2
    exact h2
  obtain ⟨r, hr⟩ := hdvd
  have hrm : r.Monic := hu.of_mul_monic_left (hr ▸ hp)
  have hrd : r.natDegree = 1 := by
    have := hu.natDegree_mul hrm
    rw [← hr, hpd, hud] at this; omega
  have hr1 := hrm.eq_X_add_C hrd
  refine ⟨-(r.coeff 0), fun t => ?_⟩
  rw [← hpe, hr, hr1]
  simp only [u, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
  ring

theorem mu_wall {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X H : 𝒮} (hX : P2T1.IsFlat cs X) (hH : H ∈ HXP53AAux.wallsOf cs X) :
    μ X H = -1 := by
  obtain ⟨h1, h2, h3⟩ := (HXP53AAux.mem_wallsOf cs).mp hH
  have hne : H ≠ X := by rintro rfl; omega
  have h4 := hμ.2 X H hX h1 h2 hne
  have h5 : ∀ {Z : 𝒮}, μ X Z ≠ 0 → ((P2T1.IsFlat cs Z ∧ H ≤ Z ∧ Z ≤ X) ↔ Z ∈ ({X, H} : Finset 𝒮)) := by
    intro Z _
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h6, h7⟩
      have h8 := Submodule.finrank_mono h6
      have h9 := Submodule.finrank_mono h7
      rcases (show Module.finrank ℝ Z = Module.finrank ℝ X ∨ Module.finrank ℝ Z = Module.finrank ℝ H by omega) with h | h
      · exact Or.inl (Submodule.eq_of_le_of_finrank_eq h7 h)
      · exact Or.inr (Submodule.eq_of_le_of_finrank_eq h6 h.symm).symm
    · rintro (rfl | rfl)
      · exact ⟨hX, h2, le_rfl⟩
      · exact ⟨h1, le_rfl, h2⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ h5, Finset.sum_pair hne.symm, hμ.1 X hX] at h4
  omega

/-- The number of walls is the sum of the zeros. -/
theorem card_walls {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) {d : ℕ}
    (hd : Module.finrank ℝ X = d + 1) (f : ℕ → ℤ) (h : ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ k ∈ Finset.range (d + 1), (t - f k)) :
    ((HXP53AAux.wallsOf cs X).card : ℤ) = ∑ k ∈ Finset.range (d + 1), f k := by
  have hfin : {Y : 𝒮 | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite := (HXP1FLMAux.flats_finite cs).subset (fun _ hY => hY.1)
  let p : Polynomial ℤ := ∑ Y ∈ hfin.toFinset, Polynomial.C (μ X Y) * Polynomial.X ^ Module.finrank ℝ Y
  let u : Polynomial ℤ := ∏ k ∈ Finset.range (d + 1), (Polynomial.X - Polynomial.C (f k))
  have hpu : p = u := by
    apply Polynomial.funext
    intro t
    have hsum : P2T1.chiX cs μ X t = ∑ Y ∈ hfin.toFinset, μ X Y * t ^ Module.finrank ℝ Y := by
      apply finsum_cond_eq_sum_of_cond_iff
      intro Y _
      exact hfin.mem_toFinset.symm
    simp only [p, u, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hsum, h]
  have hud : u.natDegree = d + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)]
    exact (Finset.sum_congr rfl (fun t _ => Polynomial.natDegree_X_sub_C _)).trans (by simp)
  have h1 : u.coeff d = -∑ k ∈ Finset.range (d + 1), f k := by
    have := Polynomial.prod_X_sub_C_nextCoeff (s := Finset.range (d + 1)) f
    rw [← this, Polynomial.nextCoeff_of_natDegree_pos (by change 0 < u.natDegree; omega)]
    change _ = u.coeff (u.natDegree - 1)
    rw [hud]; rfl
  have h2 : p.coeff d = -((HXP53AAux.wallsOf cs X).card : ℤ) := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have : HXP53AAux.wallsOf cs X = hfin.toFinset.filter (fun Y : 𝒮 => d = Module.finrank ℝ Y) := by
      ext Y
      rw [HXP53AAux.mem_wallsOf, Finset.mem_filter, hfin.mem_toFinset]
      constructor
      · rintro ⟨h3, h4, h5⟩; exact ⟨⟨h3, h4⟩, by omega⟩
      · rintro ⟨⟨h3, h4⟩, h5⟩; exact ⟨h3, h4, by omega⟩
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [← Finset.sum_neg_distrib]
    conv_rhs => rw [this]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun Y hY => ?_)
    split_ifs with h3
    · rw [mu_wall hμ hX (by rw [this]; exact Finset.mem_filter.mpr ⟨hY, h3⟩)]; simp
    · simp
  rw [hpu, h1] at h2
  linarith

theorem chi_zero_dim {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) (h : Module.finrank ℝ X = 0) (t : ℤ) :
    P2T1.chiX cs μ X t = 1 := by
  obtain ⟨e, he⟩ := HXP53AAux.factor_low cs hμ hX (by omega)
  rw [he]
  have : IsEmpty (Fin (Module.finrank ℝ X)) := by rw [h]; infer_instance
  exact Finset.prod_of_isEmpty _

/-- The step from a flat to its walls. -/
theorem ap_step (hirr : F16.IsIrreducible M) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {q : ℕ} (hq : 1 ≤ q)
    (hZ : ∀ X : 𝒮, P2T1.IsFlat cs X → ∀ k, k + 1 < Module.finrank ℝ X → P2T1.chiX cs μ X ((q * k + 1 : ℕ) : ℤ) = 0)
    (hP : ∀ X : 𝒮, P2T1.IsFlat cs X → 0 ≤ P2T1.chiX cs μ X ((q * (Module.finrank ℝ X - 1) + 1 : ℕ) : ℤ))
    {X H : 𝒮} (hX : P2T1.IsFlat cs X) (hH : H ∈ HXP53AAux.wallsOf cs X)
    (hXp : ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ k ∈ Finset.range (Module.finrank ℝ X), (t - ((q * k + 1 : ℕ) : ℤ))) :
    ∀ t : ℤ, P2T1.chiX cs μ H t = ∏ k ∈ Finset.range (Module.finrank ℝ H), (t - ((q * k + 1 : ℕ) : ℤ)) := by
  obtain ⟨hf, hle, hr⟩ := (HXP53AAux.mem_wallsOf cs).mp hH
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ H) with h0 | h0
  · intro t; rw [chi_zero_dim hμ hf h0, h0]; simp
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℝ H = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  have hd : Module.finrank ℝ X = e + 1 + 1 := by omega
  have hinj : Function.Injective (fun k : ℕ => ((q * k + 1 : ℕ) : ℤ)) := by
    intro a b h
    have h1 : q * a + 1 = q * b + 1 := Int.ofNat_inj.mp h
    exact Nat.eq_of_mul_eq_mul_left (by omega) (by omega : q * a = q * b)
  have hall : ∀ L ∈ HXP53AAux.wallsOf cs X, ∃ c : ℤ, c ≤ q * e + 1 ∧ ∀ t : ℤ, P2T1.chiX cs μ L t = (t - c) * ∏ k ∈ Finset.range e, (t - ((q * k + 1 : ℕ) : ℤ)) := by
    intro L hL
    obtain ⟨h1, h2, h3⟩ := (HXP53AAux.mem_wallsOf cs).mp hL
    obtain ⟨c, hc⟩ := one_left hμ h1 (fun k => ((q * k + 1 : ℕ) : ℤ)) hinj (n := e) (by omega) (fun k hk => hZ L h1 k (by omega))
    refine ⟨c, ?_, hc⟩
    have h4 := hP L h1
    rw [show Module.finrank ℝ L - 1 = e by omega, hc] at h4
    have h5 : 0 < ∏ k ∈ Finset.range e, (((q * e + 1 : ℕ) : ℤ) - ((q * k + 1 : ℕ) : ℤ)) := by
      apply Finset.prod_pos
      intro k hk
      have h6 := Finset.mem_range.mp hk
      have : q * k < q * e := Nat.mul_lt_mul_of_pos_left h6 (by omega)
      have h7 : ((q * k : ℕ) : ℤ) < ((q * e : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at h7 ⊢; linarith
    have h6 := nonneg_of_mul_nonneg_left h4 h5
    push_cast at h6; linarith
  choose! c hcle hc using hall
  obtain ⟨w, _, hrec⟩ := (HXP53AAux.wall_results cs hirr μ hμ).1 X hX
  have h1 := hrec (-1)
  let Q : ℤ := ∏ k ∈ Finset.range e, ((-1 : ℤ) - ((q * k + 1 : ℕ) : ℤ))
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => by
    have : (0 : ℤ) ≤ ((q * k + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    omega)
  have h2 : ∑ L ∈ HXP53AAux.wallsOf cs X, ((1 + ((-1 : ℤ) : ℝ)) * w L - 2) * (P2T1.chiX cs μ L (-1) : ℝ) =
      2 * (Q : ℝ) * ∑ L ∈ HXP53AAux.wallsOf cs X, (1 + (c L : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun L hL => ?_)
    rw [hc L hL]
    change _ * (((-1 - c L) * Q : ℤ) : ℝ) = _
    push_cast; ring
  have h3 : P2T1.chiX cs μ X (-1) = Q * ((q * e + 2) * (q * (e + 1) + 2)) := by
    rw [hXp, hd, Finset.prod_range_succ, Finset.prod_range_succ]
    change Q * _ * _ = _
    push_cast; ring
  rw [h2, h3, hd] at h1
  have h4 := card_walls hμ hX (d := e + 1) (by omega) (fun k => ((q * k + 1 : ℕ) : ℤ)) (by rw [← hd]; exact hXp)
  have h5 : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range (n + 1), ((q * k + 1 : ℕ) : ℤ) = (n + 1) * (q * n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have h6 := h5 (e + 1)
  rw [← h4] at h6
  have hsum : ∑ L ∈ HXP53AAux.wallsOf cs X, (1 + c L) = ∑ _L ∈ HXP53AAux.wallsOf cs X, ((q : ℤ) * e + 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have h7 : ((e : ℝ) + 1 + 1) * ((q * e + 2) * (q * (e + 1) + 2)) = 2 * ∑ L ∈ HXP53AAux.wallsOf cs X, (1 + (c L : ℝ)) := by
      have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
      apply mul_left_cancel₀ hQ'
      push_cast at h1
      linear_combination h1
    have h8 : ((e : ℤ) + 1 + 1) * ((q * e + 2) * (q * (e + 1) + 2)) = 2 * ∑ L ∈ HXP53AAux.wallsOf cs X, (1 + c L) := by exact_mod_cast h7
    push_cast at h6
    have h9 : 2 * ∑ L ∈ HXP53AAux.wallsOf cs X, (1 + c L) = 2 * (((HXP53AAux.wallsOf cs X).card : ℤ) * ((q : ℤ) * e + 2)) := by
      rw [← h8]; linear_combination (-(q * e + 2 : ℤ)) * h6
    linarith
  have h7 := (Finset.sum_eq_sum_iff_of_le (fun L hL => by have := hcle L hL; linarith)).mp hsum H hH
  intro t
  rw [hc H hH, he, Finset.prod_range_succ, mul_comm]
  congr 1
  push_cast; linarith

/-- **All flats.** Zeros in arithmetic progression at the full space give them at each flat. -/
theorem ap_all (hirr : F16.IsIrreducible M) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {q : ℕ} (hq : 1 ≤ q)
    (hZ : ∀ X : 𝒮, P2T1.IsFlat cs X → ∀ k, k + 1 < Module.finrank ℝ X → P2T1.chiX cs μ X ((q * k + 1 : ℕ) : ℤ) = 0)
    (hP : ∀ X : 𝒮, P2T1.IsFlat cs X → 0 ≤ P2T1.chiX cs μ X ((q * (Module.finrank ℝ X - 1) + 1 : ℕ) : ℤ))
    (hV : P2T1.chiX cs μ ⊤ ((q * (Fintype.card B - 1) + 1 : ℕ) : ℤ) = 0) {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ k ∈ Finset.range (Module.finrank ℝ X), (t - ((q * k + 1 : ℕ) : ℤ)) := by
  have hinj : Function.Injective (fun k : ℕ => ((q * k + 1 : ℕ) : ℤ)) := by
    intro a b h
    have h1 : q * a + 1 = q * b + 1 := Int.ofNat_inj.mp h
    exact Nat.eq_of_mul_eq_mul_left (by omega) (by omega : q * a = q * b)
  have hn : Module.finrank ℝ (⊤ : 𝒮) = Fintype.card B := by rw [finrank_top, Module.finrank_finsupp_self]
  have hB : 0 < Fintype.card B := by obtain ⟨i⟩ := hirr.1; exact Fintype.card_pos_iff.mpr ⟨i⟩
  have htop : ∀ t : ℤ, P2T1.chiX cs μ ⊤ t = ∏ k ∈ Finset.range (Module.finrank ℝ (⊤ : 𝒮)), (t - ((q * k + 1 : ℕ) : ℤ)) := by
    obtain ⟨n, hn'⟩ : ∃ n, Fintype.card B = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hB).symm⟩
    obtain ⟨c, hc⟩ := one_left hμ (full_flat cs) (fun k => ((q * k + 1 : ℕ) : ℤ)) hinj (n := n) (by omega)
      (fun k hk => hZ _ (full_flat cs) k (by omega))
    rw [hn', Nat.add_sub_cancel, hc] at hV
    have h1 : ∏ k ∈ Finset.range n, (((q * n + 1 : ℕ) : ℤ) - ((q * k + 1 : ℕ) : ℤ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun k hk h => ?_)
      have := hinj (sub_eq_zero.mp h)
      have := Finset.mem_range.mp hk
      omega
    have h2 := (mul_eq_zero.mp hV).resolve_right h1
    intro t
    rw [hc, hn, hn', Finset.prod_range_succ, mul_comm]
    congr 1
    linarith
  obtain ⟨A, hA, rfl⟩ := hX
  induction A using Finset.induction_on with
  | empty =>
    have hE : (⨅ t ∈ (∅ : Finset W), PRINTBR.fixSp cs t) = ⊤ := by simp
    rw [hE]; exact htop
  | insert r A hr ih =>
    have ih' := ih (fun t ht => hA t (Finset.mem_insert_of_mem ht))
    have hXf : P2T1.IsFlat cs (⨅ t ∈ A, PRINTBR.fixSp cs t) := ⟨A, fun t ht => hA t (Finset.mem_insert_of_mem ht), rfl⟩
    have hrr := hA r (Finset.mem_insert_self _ _)
    rw [Finset.iInf_insert, inf_comm]
    by_cases hcut : (⨅ t ∈ A, PRINTBR.fixSp cs t) ≤ PRINTBR.fixSp cs r
    · rw [inf_eq_left.mpr hcut]; exact ih'
    · exact ap_step hirr hμ hq hZ hP hXf ((HXP53AAux.mem_wallsOf cs).mpr
        ⟨isFlat_inf_fix cs hXf hrr, inf_le_left, finrank_inf_fix cs _ hrr hcut⟩) ih'

section

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}

include m

theorem nonneg_chi (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    {t : ℕ} (ht : 1 ≤ t) (h : ∀ i, Nat.Coprime t (mk i)) : 0 ≤ P2T1.chiX cs μ X t := by
  have : NeZero t := ⟨by omega⟩
  rw [chi_eq_card m t hm hmp hmax h hμ hX]
  exact Int.natCast_nonneg _

/-- All coefficients of the highest root are one: each flat of dimension `d` has the zeros `1, ..., d`. -/
theorem all_ones (hirr : F16.IsIrreducible M) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (h1 : ∀ i, mk i = 1) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ k ∈ Finset.range (Module.finrank ℝ X), (t - ((1 * k + 1 : ℕ) : ℤ)) := by
  have hmp : ∀ i, 1 ≤ mk i := fun i => (h1 i).ge
  have hB : 0 < Fintype.card B := by obtain ⟨i⟩ := hirr.1; exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hn : Module.finrank ℝ (⊤ : 𝒮) = Fintype.card B := by rw [finrank_top, Module.finrank_finsupp_self]
  refine ap_all hirr hμ le_rfl (fun Y hY k hk => ?_) (fun Y hY => ?_) ?_ hX
  · refine zero_of_excl m hm hmp hmax hμ hY ⟨by omega, fun i => by rw [h1]; exact Nat.coprime_one_right _, ?_, ?_⟩ <;>
    · intro S hS
      simp only [h1, Finset.sum_const, smul_eq_mul, mul_one]
      omega
  · exact nonneg_chi m hm hmp hmax hμ hY (by omega) (fun i => by rw [h1]; exact Nat.coprime_one_right _)
  · refine zero_of_excl m hm hmp hmax hμ (full_flat cs) ⟨by omega, fun i => by rw [h1]; exact Nat.coprime_one_right _, ?_, ?_⟩ <;>
    · intro S hS
      have := Finset.card_le_univ S
      rw [hn] at hS
      simp only [h1, Finset.sum_const, smul_eq_mul, mul_one]
      omega

/-- All coefficients are at most two and at most one of them is one: each flat of dimension `d` has the zeros `1, 3, ..., 2 d - 1`. -/
theorem all_odd (hirr : F16.IsIrreducible M) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (h2 : ∀ i, mk i ≤ 2) (h1 : (Finset.univ.filter (fun i => mk i = 1)).card ≤ 1)
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ k ∈ Finset.range (Module.finrank ℝ X), (t - ((2 * k + 1 : ℕ) : ℤ)) := by
  have hB : 0 < Fintype.card B := by obtain ⟨i⟩ := hirr.1; exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hn : Module.finrank ℝ (⊤ : 𝒮) = Fintype.card B := by rw [finrank_top, Module.finrank_finsupp_self]
  have hco : ∀ k i, Nat.Coprime (2 * k + 1) (mk i) := by
    intro k i
    have := hmp i; have := h2 i
    have h6 : mk i = 1 ∨ mk i = 2 := by omega
    rcases h6 with h6 | h6 <;> rw [h6]
    · exact Nat.coprime_one_right _
    · exact (Nat.coprime_two_right).mpr ⟨k, rfl⟩
  have hsum : ∀ S : Finset B, 2 * S.card ≤ ∑ i ∈ S, mk i + 1 := by
    intro S
    have h3 : ∀ i ∈ S, 2 ≤ mk i + (if mk i = 1 then 1 else 0) := by
      intro i _
      have := hmp i
      split_ifs <;> omega
    have h4 := Finset.sum_le_sum h3
    rw [Finset.sum_const, Finset.sum_add_distrib, smul_eq_mul, ← Finset.card_filter] at h4
    have h5 : (S.filter (fun i => mk i = 1)).card ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans h1
    omega
  refine ap_all hirr hμ (by omega) (fun Y hY k hk => ?_) (fun Y hY => ?_) ?_ hX
  · refine zero_of_excl m hm hmp hmax hμ hY ⟨by omega, hco k, ?_, ?_⟩ <;>
    · intro S hS
      have := hsum S
      omega
  · exact nonneg_chi m hm hmp hmax hμ hY (by omega) (hco _)
  · refine zero_of_excl m hm hmp hmax hμ (full_flat cs) ⟨by omega, hco _, ?_, ?_⟩ <;>
    · intro S hS
      have := hsum S
      have := Finset.card_le_univ S
      rw [hn] at hS
      omega

end

end L93Glue

namespace L93MARKS2

open F16

open Classical

/-- The integer vector `c` gives the root `w (α i)` in the scaling `s`: `∑ c_j s_j α_j = s_i w (α i)`. -/
def IsScaledRoot {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (s : B → ℝ) (c : B → ℤ) : Prop :=
  ∃ (w : W) (i : B), (∑ j, ((c j : ℝ) * s j) • F16.simpleRoot j : B →₀ ℝ) =
    s i • F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)

/-- The known values and the two product forms at one flat, for coefficients `m`. -/
def AtFlat {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (m : B → ℕ) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (X : Submodule ℝ (B →₀ ℝ)) : Prop :=
  (∀ t : ℕ, 1 ≤ t → (∀ i, Nat.Coprime t (m i)) → 0 ≤ P2T1.chiX cs μ X t ∧
    (P2T1.chiX cs μ X t ≠ 0 →
      (∃ S : Finset B, Module.finrank ℝ X ≤ S.card ∧ 1 + ∑ i ∈ S, m i ≤ t) ∨
      ∃ S : Finset B, Module.finrank ℝ X + 1 ≤ S.card ∧ ∑ i ∈ S, m i ≤ t)) ∧
  ((∀ i, m i ≤ 2) → ∃ e : Fin (Module.finrank ℝ X) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i, (t - (e i : ℤ))) ∧
  (∀ T : Finset ℕ, Module.finrank ℝ X ≤ T.card + 1 →
    (∀ t ∈ T, 1 ≤ t ∧ (∀ i, Nat.Coprime t (m i)) ∧
      (∀ S : Finset B, Module.finrank ℝ X ≤ S.card → t < 1 + ∑ i ∈ S, m i) ∧
      ∀ S : Finset B, Module.finrank ℝ X + 1 ≤ S.card → t < ∑ i ∈ S, m i) →
    ∃ e : Fin (Module.finrank ℝ X) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i, (t - (e i : ℤ))) ∧
  ((∀ i, m i = 1) →
    (∀ t : ℤ, P2T1.chiX cs μ X t = ∏ k ∈ Finset.range (Module.finrank ℝ X), (t - (k + 1 : ℤ))) ∧
    ∀ H ∈ HXP53AAux.wallsOf cs X, ∀ t : ℤ, P2T1.chiX cs μ X t =
      (t - (((HXP53AAux.wallsOf cs X).card : ℤ) - (HXP53AAux.wallsOf cs H).card)) * P2T1.chiX cs μ H t) ∧
  ((∀ i, m i ≤ 2) → (Finset.univ.filter (fun i => m i = 1)).card ≤ 1 →
    (∀ t : ℤ, P2T1.chiX cs μ X t = ∏ k ∈ Finset.range (Module.finrank ℝ X), (t - (2 * k + 1 : ℤ))) ∧
    ∀ H ∈ HXP53AAux.wallsOf cs X, ∀ t : ℤ, P2T1.chiX cs μ X t =
      (t - (((HXP53AAux.wallsOf cs X).card : ℤ) - (HXP53AAux.wallsOf cs H).card)) * P2T1.chiX cs μ H t)

/-- `s` is an integral scaling: it is positive, and EVERY scaled root `s_i w (α i)` has integer coordinates in the scaled simple roots `s_j α_j`. -/
def IsIntegralScaling {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (s : B → ℝ) : Prop :=
  (∀ i, 0 < s i) ∧ ∀ (w : W) (i : B), ∃ c : B → ℤ, (∑ j, ((c j : ℝ) * s j) • F16.simpleRoot j : B →₀ ℝ) =
    s i • F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)

/-- `m` is the coordinate vector of the highest root in the scaling `s`: it is a scaled root and it dominates each scaled root. -/
def IsHighest {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (s : B → ℝ) (m : B → ℕ) : Prop :=
  IsScaledRoot cs s (fun i => (m i : ℤ)) ∧ ∀ c, IsScaledRoot cs s c → ∀ i, c i ≤ m i

def UNIT_L93MARKS2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
    ((5 ≤ Fintype.card B ∨ ∀ i j, M i j ≤ 4) → ∃ s : B → ℝ, IsIntegralScaling cs s) ∧
    ∀ s : B → ℝ, IsIntegralScaling cs s → (∃ m : B → ℕ, IsHighest cs s m) ∧
      ∀ m : B → ℕ, IsHighest cs s m → (∀ i, 1 ≤ m i) ∧
        ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
        ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X → AtFlat cs m μ X

/-- Explicit zeros at a flat and its wall give the dividing cut with the count of walls. -/
theorem cut_of_zeros {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ) (f : ℕ → ℤ)
    (h : ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X → ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ k ∈ Finset.range (Module.finrank ℝ X), (t - f k))
    {X H : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hH : H ∈ HXP53AAux.wallsOf cs X) (t : ℤ) :
    P2T1.chiX cs μ X t = (t - (((HXP53AAux.wallsOf cs X).card : ℤ) - (HXP53AAux.wallsOf cs H).card)) * P2T1.chiX cs μ H t := by
  obtain ⟨h1, _, h3⟩ := (HXP53AAux.mem_wallsOf cs).mp hH
  have hc : ∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y → ((HXP53AAux.wallsOf cs Y).card : ℤ) = ∑ k ∈ Finset.range (Module.finrank ℝ Y), f k := by
    intro Y hY
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ Y) with h0 | h0
    · have : HXP53AAux.wallsOf cs Y = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro L hL
        have := ((HXP53AAux.mem_wallsOf cs).mp hL).2.2
        omega
      rw [this, h0]; simp
    · obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ Y = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
      rw [hn]
      exact L93Glue.card_walls hμ hY hn f (by rw [← hn]; exact h Y hY)
  rw [hc X hX, hc H h1, h X hX, h H h1, ← h3, Finset.prod_range_succ, Finset.sum_range_succ]
  ring

theorem unitProof_L93MARKS2 : UNIT_L93MARKS2 := by
  intro B W _ _ _ _ _ M cs hirr
  refine ⟨fun hb => ?_, fun s hs => ?_⟩
  · obtain ⟨s, Φ, hm⟩ := L93Glue.exists_model cs (hb.elim (P53G.high_rank cs hirr) (fun h => P53G.all_roots cs (P53F.integral_form_of_labels cs h)))
    refine ⟨s, hm.pos, fun w i => ?_⟩
    obtain ⟨c, hc⟩ := hm.act w i
    exact ⟨c, by rw [← map_smul]; exact hc⟩
  obtain ⟨Φ, hm⟩ := L93Glue.model_of_integral cs hs.1 hs.2
  have I := L93Glue.irr_of_model hm hirr
  refine ⟨?_, fun m hh => ?_⟩
  · obtain ⟨m, h1, _, h3⟩ := L93Core.highest I
    exact ⟨m, (hm.mem _).mp h1, fun c hc => h3 c ((hm.mem c).mpr hc)⟩
  have h1 : (fun i => (m i : ℤ)) ∈ Φ.R := (hm.mem _).mpr hh.1
  have h3 : ∀ β ∈ Φ.R, ∀ i, β i ≤ m i := fun β hβ => hh.2 β ((hm.mem β).mp hβ)
  have h2 : ∀ i, 1 ≤ m i := fun i => by
    have h := h3 _ (Φ.simple_mem i) i
    rw [Pi.single_eq_same] at h
    exact_mod_cast h
  refine ⟨h2, fun μ hμ X hX => ⟨fun t ht hco => ⟨?_, ?_⟩, fun h4 => ?_, fun T hT h4 => ?_, fun h4 => ?_, fun h4 h5 => ?_⟩⟩
  · exact L93Glue.nonneg_chi hm h1 h2 h3 hμ hX ht hco
  · have : NeZero t := ⟨by omega⟩
    exact L93Glue.bound_of_ne_zero hm t h1 h2 h3 hco hμ hX
  · exact L93Glue.roots_of_le_two hm I h1 h2 h3 h4 hμ hX
  · exact L93Glue.factor_of_zeros hμ hX T hT (fun t ht => L93Glue.zero_of_excl hm h1 h2 h3 hμ hX (h4 t ht))
  · have h6 : ∀ Y, P2T1.IsFlat cs Y → ∀ t : ℤ, P2T1.chiX cs μ Y t = ∏ k ∈ Finset.range (Module.finrank ℝ Y), (t - (k + 1 : ℤ)) := by
      intro Y hY t
      rw [L93Glue.all_ones hm hirr h1 h3 h4 hμ hY]
      exact Finset.prod_congr rfl (fun k _ => by push_cast; ring)
    exact ⟨h6 X hX, fun H hH t => cut_of_zeros cs hμ (fun k => (k + 1 : ℤ)) h6 hX hH t⟩
  · have h6 : ∀ Y, P2T1.IsFlat cs Y → ∀ t : ℤ, P2T1.chiX cs μ Y t = ∏ k ∈ Finset.range (Module.finrank ℝ Y), (t - (2 * k + 1 : ℤ)) := by
      intro Y hY t
      rw [L93Glue.all_odd hm hirr h1 h2 h3 h4 h5 hμ hY]
      exact Finset.prod_congr rfl (fun k _ => by push_cast; ring)
    exact ⟨h6 X hX, fun H hH t => cut_of_zeros cs hμ (fun k => (2 * k + 1 : ℤ)) h6 hX hH t⟩

end L93MARKS2
